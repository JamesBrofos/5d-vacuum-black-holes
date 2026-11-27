#!/bin/sh
# Build the Lean library, treating warnings (including `sorry`) as errors.
set -eu
cd "$(dirname "$0")"
PATH="$HOME/.elan/bin:$PATH"
export PATH

status=0
# lake build only checks modules reachable from the root, so every file must be imported.
for file in lean/BlackLens/*.lean; do
    [ -e "$file" ] || continue
    module="BlackLens.$(basename "$file" .lean)"
    if ! grep -qxF "import $module" lean/BlackLens.lean; then
        echo "lean/BlackLens.lean does not import $module" >&2
        status=1
    fi
done
if grep -nE '^[[:space:]]*axiom[[:space:]]' lean/BlackLens/*.lean; then
    echo "Remove the axiom declarations listed above." >&2
    status=1
fi
[ "$status" -eq 0 ] || exit "$status"
lake build "$@"
