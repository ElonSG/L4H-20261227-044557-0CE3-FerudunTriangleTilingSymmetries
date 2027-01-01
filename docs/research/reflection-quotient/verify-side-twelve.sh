#!/bin/sh
set -eu

mathlib_checkout=$1
lean_bin=$(cd "$mathlib_checkout" && lake env which lean)
lean_path=$(cd "$mathlib_checkout" && lake env printenv LEAN_PATH)
cd "$(dirname "$0")"
out=$(mktemp -d)
export LEAN_PATH="$out:$lean_path"

LC_ALL=C shasum -a 256 -c side-twelve-sources.sha256
(cd ../../../lean/targets/proposition &&
  "$lean_bin" --trust=0 -DwarningAsError=true -o "$out/Target.olean" Target.lean)
while IFS= read -r source; do
  module=${source%.lean}
  "$lean_bin" --trust=0 -DwarningAsError=true -o "$out/$module.olean" "$source"
done < side-twelve-source-files.txt
"$(dirname "$lean_bin")/leanchecker" -v ReflectionTwelveComplete
