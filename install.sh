#!/usr/bin/env bash
# dawnr's installer, for Linux (x86_64, arm64; Windows through WSL2) and macOS. The installer needs no root (a fresh
# Ubuntu may need `sudo apt install unzip bubblewrap` once, which it asks for); re-running resumes and skips what is
# already there. It installs Dawnr's tools, not model weights or an inference runtime. Configure a local or hosted
# provider after installation with `dawnr model add`; model files and provider accounts remain under the user's control.
#
#   ./install.sh [--home DIR] [--no-dafny]
# Each download is checked against the SHA-256 its publisher lists.
set -euo pipefail

REPO=$(cd "$(dirname "$0")" && pwd)
DAWNR_HOME=${DAWNR_HOME:-$HOME/.local/share/dawnr}
BIN_DIR=${BIN_DIR:-$HOME/.local/bin}
DAFNY_VERSION=4.11.0
DAFNY=1

while [ $# -gt 0 ]; do
  case $1 in
    --home)
      [ $# -ge 2 ] && [ -n "$2" ] || { printf 'install.sh: %s needs a value. See ./install.sh --help\n' "$1" >&2; exit 2; }
      DAWNR_HOME=$2
      shift 2;;
    --no-dafny) DAFNY=0; shift;;
    -h|--help) sed -n '2,/^set -euo/p' "$0" | grep '^#'; exit 0;;
    *) echo "install.sh: unknown option $1" >&2; exit 2;;
  esac
done

say() { printf '\033[1m%s\033[0m\n' "$*"; }
fail() { printf 'install.sh: %s\n' "$*" >&2; exit 1; }
sha256() { if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64; else shasum -a 256 "$1" | cut -c1-64; fi; }
fetch() {  # url dest [sha256]: resumable, fails on HTTP errors, and on a checksum that differs from the published one
  mkdir -p "$(dirname "$2")"
  if [ -s "$2" ] && [ ! -e "$2.part" ]; then
    if [ -z "${3:-}" ] || [ "$(sha256 "$2")" = "$3" ]; then echo "  have $(basename "$2")"; return 0; fi
    echo "  $(basename "$2") does not match its checksum; downloading it again"; rm -f "$2"
  fi
  echo "  downloading $(basename "$2")"
  if [ -t 1 ]; then QUIET=--progress-bar; else QUIET=-sS; fi       # a meter only on a terminal
  curl -L --fail --retry 3 --continue-at - $QUIET -o "$2.part" "$1" || return 1
  if [ -n "${3:-}" ] && [ "$(sha256 "$2.part")" != "$3" ]; then
    rm -f "$2.part"; echo "  $(basename "$2"): checksum mismatch, removed" >&2; return 1
  fi
  mv "$2.part" "$2"
}
# Published SHA-256s of the pinned downloads (GitHub's release digests), read 2026-10-02.
sum_of() {
  case $1 in
    dafny-4.11.0-x64-ubuntu-22.04.zip) echo a46a9ff7cdd720f7955854c78e95df13f4cfe6b80691b05f8654fe19e8267179;;
    dafny-4.11.0-arm64-macos-13.zip) echo c90c75e7d5db9c6ccbb7127840dfe43f0ac938b039a7ebed146d8ead383a572f;;
    dafny-4.11.0-x64-macos-13.zip) echo 5fc0de946c5b2fad33f16bd22a5b06f4fd0dfa7f6d770284237e3f1f3ca9f73d;;
    # pypdfium2 5.14.0, PyPI's own digests (pypi.org/pypi/pypdfium2/5.14.0/json), read 2026-10-05
    pypdfium2-5.14.0-py3-none-manylinux_2_17_x86_64.manylinux2014_x86_64.whl) echo 11f281613fa22313d9c7ab89947665e84eccf8ebe40e1198a84a88352305648d;;
    pypdfium2-5.14.0-py3-none-manylinux_2_17_aarch64.manylinux2014_aarch64.whl) echo f1b696e6901e16f114a2ec6332e5e3f8f5033a901614ead28499ab18ca6024f5;;
    pypdfium2-5.14.0-py3-none-macosx_13_0_arm64.whl) echo 2de384df66ba55fcaab0775f30f28ec1090af3dfa60276a07821efc96d993118;;
    pypdfium2-5.14.0-py3-none-macosx_13_0_x86_64.whl) echo e4e203ea9710fd00e5448edb6f1615dc8587035357f75f40b432dde0c33e8da1;;
  esac
}
# The PDF reader for a machine without poppler's pdftotext: PDFium through pypdfium2 (BSD-3-Clause or Apache-2.0, no
# dependencies; locallm/doc_read.py). Where on PyPI's file host each platform's wheel is, beside its checksum above.
PDFIUM_HOST=https://files.pythonhosted.org/packages
pdfium_of() {
  case $1 in
    Linux-x86_64) echo 4f/a3/c9cc797fc8bdfb8f37b9b0f8b9d02a5fc196b2015f408d53624cab5b0519/pypdfium2-5.14.0-py3-none-manylinux_2_17_x86_64.manylinux2014_x86_64.whl;;
    Linux-aarch64|Linux-arm64) echo 92/b4/0c31aa51887cd6cd032191dfe010a6d01ed43cf03204cfbd2184ebe4b715/pypdfium2-5.14.0-py3-none-manylinux_2_17_aarch64.manylinux2014_aarch64.whl;;
    Darwin-arm64) echo d1/ea/14673bc9d8b7beeaa1eb46e9951b22543edaf2a4676c586e3b1e032ff6ee/pypdfium2-5.14.0-py3-none-macosx_13_0_arm64.whl;;
    Darwin-x86_64) echo a6/11/b720097b01fa0874854f2f6669cbea4e4ea4e075769687714fac64d68964/pypdfium2-5.14.0-py3-none-macosx_13_0_x86_64.whl;;
  esac
}

say "Checking this machine"
OS=$(uname -s); ARCH=$(uname -m)
case "$OS-$ARCH" in
  Linux-x86_64) DAFNY_ASSET=dafny-$DAFNY_VERSION-x64-ubuntu-22.04.zip;;
  Linux-aarch64|Linux-arm64) DAFNY_ASSET="";;
  Darwin-arm64) DAFNY_ASSET=dafny-$DAFNY_VERSION-arm64-macos-13.zip;;
  Darwin-x86_64) DAFNY_ASSET=dafny-$DAFNY_VERSION-x64-macos-13.zip;;
  *) fail "no Dafny release for $OS $ARCH";;
esac
command -v curl >/dev/null || fail "curl is needed"
PY=$(command -v python3 || true)
[ -n "$PY" ] || fail "python3 (3.10 or newer) is needed"
"$PY" -c 'import sys; sys.exit(0 if sys.version_info >= (3, 10) else 1)' || fail "python3 is $("$PY" -V); 3.10 or newer is needed"
# what a fresh Ubuntu lacks, asked for before anything downloads
NEED=""
if [ "$OS" = Linux ]; then
  command -v bwrap >/dev/null || NEED="$NEED bubblewrap"     # the sandbox model-written Python runs in (WSL's 24.04 lacks it)
fi
[ "$DAFNY" = 0 ] || command -v unzip >/dev/null || NEED="$NEED unzip"
[ -z "$NEED" ] || fail "this machine lacks$NEED. On Ubuntu or Debian (WSL included) run:  sudo apt install$NEED
  and then ./install.sh again"
# dawnr runs model-written Python only in a sandbox; probed with the flags the jobs use (t/py_sandbox.py)
if ! WHY=$(cd "$REPO" && "$PY" -c 'import sys; sys.path.insert(0, "t"); import py_sandbox
ok = py_sandbox.available(); ok or print(py_sandbox.why_unavailable()); sys.exit(0 if ok else 1)'); then
  echo "  note: 'dawnr ask' will stop until this is fixed: $WHY"
fi
if [ "$OS" = Darwin ]; then
  echo "  note: on macOS model-written Python runs under Apple's Seatbelt (sandbox-exec) with Codex CLI's policies;"
  echo "        install and a first question pass on GitHub's Mac runner."
fi
echo "  $OS $ARCH, $("$PY" -V)"

say "Model providers"
echo "  Dawnr does not download model weights or an inference runtime."
echo "  Add a compatible local or hosted endpoint after installation with: dawnr model add"

if [ "$DAFNY" = 1 ]; then
  say "The first prover (Dafny $DAFNY_VERSION)"
  if [ -z "$DAFNY_ASSET" ]; then
    echo "  no Dafny release for $OS $ARCH; install it yourself (t/README.md)"
  elif [ -x "$DAWNR_HOME/provers/dafny/dafny" ]; then
    echo "  have Dafny"
  else
    command -v unzip >/dev/null || fail "unzip is needed for Dafny"
    fetch "https://github.com/dafny-lang/dafny/releases/download/v$DAFNY_VERSION/$DAFNY_ASSET" "$DAWNR_HOME/downloads/$DAFNY_ASSET" "$(sum_of "$DAFNY_ASSET")" \
      || fail "could not download Dafny"
    mkdir -p "$DAWNR_HOME/provers"; rm -rf "$DAWNR_HOME/provers/dafny"
    unzip -q "$DAWNR_HOME/downloads/$DAFNY_ASSET" -d "$DAWNR_HOME/provers"
  fi
  if [ -x "$DAWNR_HOME/provers/dafny/dafny" ]; then
    # Dafny is a .NET program, and .NET stops at start without the ICU library, which a fresh Ubuntu (WSL's included)
    # lacks. Its globalization-invariant mode needs no ICU and changes only culture-aware casing, sorting, normalization
    # and formatting (github.com/dotnet/runtime docs/design/features/globalization-invariant-mode.md); measured
    # 2026-10-03: the same 164 Dafny verdicts in both modes (82 tasks, real and twin: verified, refuted, unproved,
    # timeout). So it is turned on only where ICU is missing.
    INVARIANT=""
    if [ "$OS" = Linux ]; then
      LIBS=$(/sbin/ldconfig -p 2>/dev/null || ldconfig -p 2>/dev/null || true)
      [ -z "$LIBS" ] || grep -q 'libicuuc\.so' <<< "$LIBS" || INVARIANT=1
    fi
    V=$(env ${INVARIANT:+DOTNET_SYSTEM_GLOBALIZATION_INVARIANT=1} "$DAWNR_HOME/provers/dafny/dafny" --version 2>&1) \
      || fail "Dafny does not run on this machine: ${V%%$'\n'*}"
    NOTE=""; [ -z "$INVARIANT" ] || NOTE=" (no ICU library here, so it runs in the .NET invariant mode)"
    echo "  dafny ${V%%$'\n'*}$NOTE"
  fi
fi

say "The PDF reader"
# A wheel is a zip, so Python unpacks it and no pip is needed (a fresh Ubuntu has none). A machine that cannot have
# it (no download, an older macOS, a C library other than glibc) still reads PDFs where pdftotext is installed.
PDFIUM_AT=$(pdfium_of "$OS-$ARCH"); PDFIUM_WHL=${PDFIUM_AT##*/}
pdfium_runs() { PYTHONPATH="$DAWNR_HOME/pylib" "$PY" -c 'import pypdfium2; pypdfium2.PdfDocument.new()' >/dev/null 2>&1; }
if pdfium_runs; then
  echo "  have the PDF reader"
elif [ -n "$PDFIUM_AT" ] && fetch "$PDFIUM_HOST/$PDFIUM_AT" "$DAWNR_HOME/downloads/$PDFIUM_WHL" "$(sum_of "$PDFIUM_WHL")"; then
  rm -rf "$DAWNR_HOME/pylib.tmp"; mkdir -p "$DAWNR_HOME/pylib.tmp"
  "$PY" -m zipfile -e "$DAWNR_HOME/downloads/$PDFIUM_WHL" "$DAWNR_HOME/pylib.tmp" && rm -rf "$DAWNR_HOME/pylib" && mv "$DAWNR_HOME/pylib.tmp" "$DAWNR_HOME/pylib"
  if pdfium_runs; then echo "  PDFium ready"
  else echo "  note: the PDF reader does not run on this machine; PDFs are read where pdftotext is installed (poppler)"; fi
else
  echo "  note: no PDF reader was fetched; PDFs are read where pdftotext is installed (poppler)"
fi

say "The dawnr command"
mkdir -p "$BIN_DIR" "$DAWNR_HOME"
SETTINGS=()
[ -x "$DAWNR_HOME/provers/dafny/dafny" ] && SETTINGS+=(--dafny "$DAWNR_HOME/provers/dafny/dafny")
[ -n "${INVARIANT:-}" ] && SETTINGS+=(--invariant)
"$PY" "$REPO/locallm/install_runtime.py" write --repo "$REPO" --home "$DAWNR_HOME" --bin-dir "$BIN_DIR" \
  --python "$PY" "${SETTINGS[@]}"
echo "  $BIN_DIR/dawnr"
say "Installed. Check the setup:"
printf '  %q doctor\n' "$BIN_DIR/dawnr"
case ":$PATH:" in *":$BIN_DIR:"*) ;; *)
  echo "To use dawnr in this terminal:"
  printf '  export PATH=%q:"$PATH"\n' "$BIN_DIR";;
esac
echo 'Then open your project folder and try:'
echo '  dawnr model add my-model --url http://localhost:11434/v1 --model YOUR_MODEL_ID'
echo '  dawnr model use my-model'
echo '  dawnr do "Explain the structure of this project" --read-only'
echo '  dawnr help ask'
