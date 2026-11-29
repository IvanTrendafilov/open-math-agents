#!/usr/bin/env bash
set -euo pipefail
proof_dir=$(cd "$(dirname "$0")" && pwd)
mathlib_project=${1:?"Pass the path to the pinned formal-conjectures checkout"}
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
cd "$mathlib_project"
lake env bash -eu -c '
  export LEAN_PATH="$2:$LEAN_PATH"
  lean -R "$1" -o "$2/PrimePowerResidues.olean" "$1/PrimePowerResidues.lean"
  lean -R "$1" "$1/FurtherResults.lean"
' _ "$proof_dir" "$build_dir"
