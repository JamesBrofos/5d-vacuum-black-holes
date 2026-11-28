#!/bin/sh
# Build the Lean library, treating warnings (including `sorry`) as errors.
set -eu
cd "$(dirname "$0")"
PATH="$HOME/.elan/bin:$PATH"
export PATH

status=0
# lake build only checks modules reachable from the root, so every file must be imported.
for file in lean/VacuumBlackHoles/*.lean; do
    [ -e "$file" ] || continue
    module="VacuumBlackHoles.$(basename "$file" .lean)"
    if ! grep -qxF "import $module" lean/VacuumBlackHoles.lean; then
        echo "lean/VacuumBlackHoles.lean does not import $module" >&2
        status=1
    fi
done
if grep -nE '^[[:space:]]*axiom[[:space:]]' lean/VacuumBlackHoles/*.lean; then
    echo "Remove the axiom declarations listed above." >&2
    status=1
fi
[ "$status" -eq 0 ] || exit "$status"
lake build "$@"
