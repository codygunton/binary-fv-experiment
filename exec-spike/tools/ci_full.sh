#!/usr/bin/env bash
# Plan S38.8: background full build of a pushed `exec-spike` commit, from clean, in
# /home/cody/.cache/zesu-tmp/ci/wt. One at a time; a newer commit wins (an older run that finds a
# newer request when it starts exits). Result: /home/cody/.cache/zesu-tmp/ci/result-<sha>.txt
# (PASS/FAIL line, build.py output tail). Work never waits for it.
#   tools/ci_full.sh [commit]   (default: origin/exec-spike)
set -uo pipefail
CI=/home/cody/.cache/zesu-tmp/ci
WT=$CI/wt
mkdir -p "$CI"
cd "$(dirname "${BASH_SOURCE[0]}")/.."
git fetch -q origin exec-spike 2>/dev/null || true
SHA=$(git rev-parse "${1:-origin/exec-spike}")
echo "$SHA" > "$CI/wanted"
exec 9>"$CI/run.lock"
flock 9
[ "$(cat "$CI/wanted")" = "$SHA" ] || { echo "ci_full: $SHA superseded"; exit 0; }
if [ ! -d "$WT" ]; then
  git worktree add -q --detach "$WT" "$SHA"
  git -C "$WT" config --worktree core.hooksPath "$WT/exec-spike/tools/hooks"
else
  # build.py records measurements into map/build.json here; the CI tree keeps none of them
  git -C "$WT" checkout -q -f --detach "$SHA"
fi
cd "$WT/exec-spike"
rm -rf .lake/build
start=$(date +%s)
# A fixed grant just above the largest module's peak, so work never waits for this build.
if python3 tools/build.py --mem "${CI_MEM:-50}" > "$CI/log-$SHA.txt" 2>&1; then r=PASS; else r=FAIL; fi
end=$(date +%s)
{ echo "$r $SHA $((end - start)) s"; tail -20 "$CI/log-$SHA.txt"; } > "$CI/result-$SHA.txt"
head -1 "$CI/result-$SHA.txt"
