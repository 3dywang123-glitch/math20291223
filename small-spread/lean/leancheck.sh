#!/bin/bash
# Kernel check of all modules, two at a time (each needs about 3 GB of memory).
cd "$(dirname "$0")"; mkdir -p .lake/lc; rm -f .lake/lc/*.log
check() { s=$SECONDS; lake env leanchecker "$1" > ".lake/lc/$1.log" 2>&1; echo "$1 exit $? $((SECONDS-s))s"; }
export -f check
ls Spread/*.lean | sed 's/\.lean$//; s/\//./' | xargs -P 2 -I{} bash -c 'check {}'
