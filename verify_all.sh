#!/usr/bin/env bash
# Root verification entry point for absorber-density-barriers.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--python-only | --lean-only] [--help]

Options:
  --python-only  Run all ten deterministic Python and C++17 verification suites.
  --lean-only    Run the 5-gate Lean 4.37.0 audit in lean/verify_all.sh.
  --help         Show this message.

With no flags, runs the deterministic verification suites followed by the Lean 4 audit.
EOF
}

RUN_PYTHON=1
RUN_LEAN=1

while [[ $# -gt 0 ]]; do
  case "$1" in
    --python-only)
      RUN_PYTHON=1
      RUN_LEAN=0
      ;;
    --lean-only)
      RUN_PYTHON=0
      RUN_LEAN=1
      ;;
    --help|-h)
      usage
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
  shift
done

if [[ "$RUN_PYTHON" -eq 1 ]]; then
  bash "$ROOT_DIR/verify/verify_all.sh"
fi

if [[ "$RUN_LEAN" -eq 1 ]]; then
  (cd "$ROOT_DIR/lean" && ./verify_all.sh)
fi
