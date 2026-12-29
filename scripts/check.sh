#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake --wfail build
lake env lean -DwarningAsError=true tests/Axioms.lean
lake env lean -DwarningAsError=true tests/Replay.lean
lake env leanchecker Microscaling Main
python3 tests/reference.py
python3 tests/floating.py
python3 tests/binary32.py
python3 tests/int8.py
python3 tests/ggml.py
python3 tests/ggml_replay.py
lake env lean --trust=0 -DwarningAsError=true tests/Narrow.lean
python3 -S tests/narrow_replay.py
