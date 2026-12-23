#!/bin/bash
# Checks the theorems listed in Axioms.lean, together with everything on which they depend, in two ways:
# with the kernel of Lean, starting from an empty environment, and with nanoda, an independent proof checker
# written in Rust. Both are part of the Lean toolchain. Takes about five minutes and 400 MB of disk space.
cd "$(dirname "$0")"; mkdir -p .lake/lc
theorems=$(sed -n 's/^#print axioms //p' Axioms.lean | tr -d '\r' | tr '\n' ' ')
bin=$(dirname "$(elan which lean | tr '\\' '/')")
lake env lean --run FreshCheck.lean Spread $theorems; echo "kernel of Lean: exit code $?"
lake env "$bin/leanexport" Spread -- $theorems > .lake/lc/export.ndjson; echo "export: exit code $?"
"$bin/nanoda_bin" nanoda.json; echo "nanoda: exit code $?"
