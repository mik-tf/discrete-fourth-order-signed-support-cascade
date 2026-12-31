#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
SRC="$DIR/certify_fourth_order_cascade.c"
BUILD_DIR="${C99_BUILD_DIR:-$DIR/.c99_build}"
mkdir -p "$BUILD_DIR"

CC="${CC:-gcc}"
FLAGS="-std=c99 -Wall -Wextra -Werror -pedantic -ffp-contract=off -mno-fma -fno-builtin"
WITH_ASAN="${C99_WITH_ASAN:-1}"
if [ "$WITH_ASAN" = "1" ]; then
  SAN_FLAGS="-fsanitize=undefined,address -fno-sanitize-recover=all"
  SAN_LABEL="UBSan+ASan"
else
  SAN_FLAGS="-fsanitize=undefined -fno-sanitize-recover=all"
  SAN_LABEL="UBSan"
fi

"$CC" -O0 $FLAGS "$SRC" -o "$BUILD_DIR/cert_O0"
"$CC" -O2 $FLAGS "$SRC" -o "$BUILD_DIR/cert_O2"
"$CC" -O1 -g $FLAGS $SAN_FLAGS "$SRC" -o "$BUILD_DIR/cert_san"

echo "SAN_FLAGS=$SAN_FLAGS"

fma_count=$( (objdump -d "$BUILD_DIR/cert_O2" | grep -iE 'v?fn?m(add|sub)' || true) | wc -l | tr -d ' ' )
if [ "$fma_count" != "0" ]; then
  echo "FAIL: FMA=$fma_count (expected FMA=0)" >&2
  exit 1
fi
echo "FMA=0 (objdump -d cert_O2)"

"$BUILD_DIR/cert_O0" > "$BUILD_DIR/out_O0.txt"
"$BUILD_DIR/cert_O2" > "$BUILD_DIR/out_O2.txt"
"$BUILD_DIR/cert_san" > "$BUILD_DIR/out_san.txt"

sha_o0=$(sha256sum "$BUILD_DIR/out_O0.txt" | awk '{print $1}')
sha_o2=$(sha256sum "$BUILD_DIR/out_O2.txt" | awk '{print $1}')
sha_san=$(sha256sum "$BUILD_DIR/out_san.txt" | awk '{print $1}')

if [ "$sha_o0" != "$sha_o2" ] || [ "$sha_o0" != "$sha_san" ]; then
  echo "FAIL: compiler optimization output mismatch ($sha_o0 vs $sha_o2 vs $sha_san)" >&2
  exit 1
fi

echo "-O0 == -O2 == $SAN_LABEL (sha256=$sha_o0)"

for bin in cert_O0 cert_O2 cert_san; do
  control_exit=0
  "$BUILD_DIR/$bin" --selftest > "$BUILD_DIR/selftest_$bin.txt" || control_exit=$?
  [ "$control_exit" -eq 0 ] || exit 1
  if [ "$control_exit" -ne 0 ]; then
    echo "FAIL: $bin --selftest returned $control_exit" >&2
    exit 1
  fi
done

st_o0=$(sha256sum "$BUILD_DIR/selftest_cert_O0.txt" | awk '{print $1}')
st_o2=$(sha256sum "$BUILD_DIR/selftest_cert_O2.txt" | awk '{print $1}')
st_san=$(sha256sum "$BUILD_DIR/selftest_cert_san.txt" | awk '{print $1}')

if [ "$st_o0" != "$st_o2" ] || [ "$st_o0" != "$st_san" ]; then
  echo "FAIL: selftest output mismatch ($st_o0 vs $st_o2 vs $st_san)" >&2
  exit 1
fi

cat "$BUILD_DIR/out_O2.txt"
cat "$BUILD_DIR/selftest_cert_O2.txt"
echo "SELFTEST PARITY PASS (-O0 == -O2 == $SAN_LABEL, sha256=$st_o0)"
rm -f "$BUILD_DIR/cert_O0" "$BUILD_DIR/cert_O2" "$BUILD_DIR/cert_san" \
      "$BUILD_DIR/out_O0.txt" "$BUILD_DIR/out_O2.txt" "$BUILD_DIR/out_san.txt" \
      "$BUILD_DIR/selftest_cert_O0.txt" "$BUILD_DIR/selftest_cert_O2.txt" "$BUILD_DIR/selftest_cert_san.txt"
rmdir "$BUILD_DIR" 2>/dev/null || true
