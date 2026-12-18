#!/usr/bin/env bash
# Decides whether the change from BASE to HEAD needs the build and tests.
#
#   .github/scripts/classify-changes.sh BASE [HEAD]
#
# Prints every changed path with its class, then `build=true` unless every changed path is
# documentation; appends the same line to $GITHUB_OUTPUT when it is set. This is the only list of
# what counts as documentation: the workflow has no path filter of its own, so the required check
# always reports. Anything not listed here, including a new kind of file, runs the build.
set -euo pipefail

base="$1"
head="${2:-HEAD}"

# --no-renames: a file moved out of src/ into docs/ must show its deletion from src/ too.
files="$(git diff --no-renames --name-only "$base" "$head")"

build=false
while IFS= read -r path; do
  [[ -n "$path" ]] || continue
  case "$path" in
    docs/nuget.md) echo "package readme: $path"; build=true ;;
    docs/* | *.md | LICENSE) echo "documentation: $path" ;;
    *) echo "needs the build: $path"; build=true ;;
  esac
done <<< "$files"

echo "build=$build"
if [[ -n "${GITHUB_OUTPUT:-}" ]]; then
  echo "build=$build" >> "$GITHUB_OUTPUT"
fi
