#!/usr/bin/env bash
# Forbidden-construct scan of programme plan rule 2, shared by tools/verify.sh, the pre-commit
# hook (tools/hooks/pre-commit) and tools/prove_item.py.
#   tools/forbidden.sh FILE...
# Prints every hit as `file:line:text` and exits 1 if any file has one, 0 otherwise (also with
# no files). Forbidden: `sorry`, `admit`, `native_decide`, `axiom` declarations, `implemented_by`,
# `bv_decide` (it adds `_native` axioms; backticked mentions in doc comments are not uses),
# `maxHeartbeats` above 400000 (0 means unlimited, so it counts as above), and `unsafe` outside
# the elaborator code `ZesuExec/Sym/Tactic.lean` and `ZesuExec/Vc/` (matched on the path's tail,
# so a copy under another root, such as the hook's staged-content directory, is judged the same).
set -uo pipefail
[ $# -gt 0 ] || exit 0

hits=$(grep -HnE "\bsorry\b|\badmit\b|native_decide|^axiom |implemented_by" -- "$@")
bvd=$(grep -HnE '(^|[^`])\bbv_decide\b($|[^`])' -- "$@")
hb=$(grep -HnE 'maxHeartbeats[[:space:]]+[0-9_]+' -- "$@" | while IFS= read -r l; do
  for v in $(grep -oE 'maxHeartbeats[[:space:]]+[0-9_]+' <<<"$l" | grep -oE '[0-9_]+$' | tr -d _); do
    if [ "$v" -eq 0 ] || [ "$v" -gt 400000 ]; then echo "$l"; break; fi
  done
done)
unsafe=$(grep -l "unsafe" -- "$@" | grep -vE '(^|/)ZesuExec/Sym/Tactic\.lean$|(^|/)ZesuExec/Vc/')

out=""
for x in "$hits" "$bvd"; do [ -n "$x" ] && out="$out$x"$'\n'; done
[ -n "$hb" ] && out="${out}maxHeartbeats above 400000:"$'\n'"$hb"$'\n'
[ -n "$unsafe" ] && out="${out}unsafe outside ZesuExec/Sym/Tactic.lean and ZesuExec/Vc/:"$'\n'"$unsafe"$'\n'
[ -z "$out" ] && exit 0
printf '%s' "$out"
exit 1
