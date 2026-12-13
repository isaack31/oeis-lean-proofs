#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -x .tools/lean/bin/lake ]; then
    export PATH="$PWD/.tools/lean/bin:$PATH"
fi
lean --version
lake build
lake env lean Audit.lean
python3 verify.py
python3 verify_extensions.py
python3 generate_sharp.py
python3 export_ranks.py
