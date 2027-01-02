#!/usr/bin/env bash
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
#
# Diesis without this folder: takes the repository without proving/ into a new directory, looks for traces of it, builds, packs and tests.
#
#   bash proving/scripts/check-separate.sh fresh-directory [LeanVersion] [test filter]
set -euo pipefail
if (( $# < 1 || $# > 3 )); then sed -n '5,7p' "$0" >&2; exit 64; fi
source="$(cd "$(dirname "$0")/../.." && pwd)"
lean="${2:-4.36.0}"
mkdir -- "$1"
cd "$1"
tar -C "$source" --exclude=./.git --exclude=./proving --exclude=bin --exclude=obj --exclude=./artifacts -c . | tar -x
# What readers and releases see may name it, and what draws the pictures there and checks their numbers. So may our entries in the Lean Kernel Arena, because Largo is one,
# and the command that checks them. Other code, tests and scripts may not.
if grep -rnIE 'proving/|Diesis\.Proving|CodeProofs|CompiledCode|compiled-code|proved-tests|Diesis\.Samples|[Ll]argo|--claims|--prove|diesis --model' . \
    | grep -vE '^\./((README|AGENTS|CONTRIBUTING)\.md|llms\.txt|\.github/ISSUE_TEMPLATE/method-without-model\.md|docs/(changes|nuget)\.md|docs/images/draw\.py|scripts/(check|update)-reports\.py|arena/[^:/]+|scripts/(arena-ready|test_arena_ready)\.py|\.github/workflows/(proving|publish-count|publish-nuget|publish-reports)\.yml):'; then
    echo "Diesis names the framework in these places." >&2
    exit 1
fi
dotnet build Diesis.slnx -c Release -p:LeanVersion="$lean" -warnaserror --nologo -v:q
dotnet pack src/Diesis.Kernel -c Release -p:LeanVersion="$lean" -o packages --nologo -v:q
if [[ "$lean" != 4.36.0 ]]; then dotnet pack src/Diesis.Cli -c Release -p:LeanVersion="$lean" --no-build -o packages --nologo -v:q; fi
ls packages
dotnet test tests/Diesis.Tests -c Release -p:LeanVersion="$lean" --no-build --nologo ${3:+--filter "$3"}
