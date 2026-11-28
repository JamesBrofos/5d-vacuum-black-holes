"""Count the Codex tokens spent in this repository during a time window.

Codex writes one JSON-lines log per session under ``~/.codex*/sessions``. Each
``token_count`` event in a log carries the session's cumulative usage so far.
Helper agents run in sessions of their own, so they have separate logs.

For every session, this script adds up the increase in cumulative usage
between consecutive events inside the window, counting only events recorded
while the session's working directory was inside this repository. A session
that was resumed here after starting elsewhere therefore contributes only the
tokens it spent here.

Example, for a run that started at 13:05 UTC::

    uv run python scripts/token_usage.py 2026-11-28T13:05
    uv run python scripts/token_usage.py 2026-11-28T13:05 --end 2026-11-28T15:40
"""

import argparse
import datetime as dt
import json
import pathlib

REPOSITORY = pathlib.Path(__file__).resolve().parent.parent
FIELDS = ("total_tokens", "cached_input_tokens", "input_tokens", "output_tokens")


def main() -> None:
    """Print token usage per session and in total for the requested window."""
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("start", type=parse_time, help="window start, in UTC")
    parser.add_argument("--end", type=parse_time, help="window end, in UTC (default: now)")
    args = parser.parse_args()
    end = args.end or dt.datetime.now(dt.UTC)

    totals = dict.fromkeys(FIELDS, 0)
    for path in session_logs(args.start):
        usage = session_usage(path, args.start, end)
        if usage["total_tokens"] == 0:
            continue
        print(f"{usage['total_tokens']:>13,}  {path.name}")
        for field in FIELDS:
            totals[field] += usage[field]

    uncached = totals["input_tokens"] - totals["cached_input_tokens"]
    print(f"{totals['total_tokens']:>13,}  total")
    print(f"{totals['cached_input_tokens']:>13,}  cached input (re-read context)")
    print(f"{uncached:>13,}  uncached input")
    print(f"{totals['output_tokens']:>13,}  output")


def parse_time(text: str) -> dt.datetime:
    """Read an ISO time, treating a time without an offset as UTC.

    :param text: a time such as ``2026-11-28T13:05`` or ``2026-11-28T13:05:00Z``
    :return: an aware datetime
    """
    time = dt.datetime.fromisoformat(text)
    return time if time.tzinfo else time.replace(tzinfo=dt.UTC)


def session_logs(start: dt.datetime) -> list[pathlib.Path]:
    """Find session logs that were written to at or after ``start``.

    :param start: the start of the window
    :return: paths of the candidate logs
    """
    logs = pathlib.Path.home().glob(".codex*/sessions/**/rollout-*.jsonl")
    return sorted(p for p in logs if p.stat().st_mtime >= start.timestamp())


def session_usage(path: pathlib.Path, start: dt.datetime, end: dt.datetime) -> dict[str, int]:
    """Add up one session's usage inside the window and this repository.

    :param path: the session log
    :param start: the start of the window
    :param end: the end of the window
    :return: token counts keyed by the names in ``FIELDS``
    """
    usage = dict.fromkeys(FIELDS, 0)
    previous = dict.fromkeys(FIELDS, 0)
    in_repository = False
    with path.open() as log:
        for line in log:
            try:
                record = json.loads(line)
            except json.JSONDecodeError:
                # A running session may have a partly written last line.
                continue
            payload = record.get("payload") or {}
            if record.get("type") in ("session_meta", "turn_context") and "cwd" in payload:
                in_repository = pathlib.Path(payload["cwd"]).is_relative_to(REPOSITORY)
            if payload.get("type") != "token_count" or not payload.get("info"):
                continue
            current = payload["info"]["total_token_usage"]
            current = {field: current.get(field, 0) for field in FIELDS}
            if in_repository and start < parse_time(record["timestamp"]) <= end:
                for field in FIELDS:
                    usage[field] += current[field] - previous[field]
            previous = current
    return usage


if __name__ == "__main__":
    main()
