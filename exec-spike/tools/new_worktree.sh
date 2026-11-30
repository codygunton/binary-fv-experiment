#!/usr/bin/env bash
# Makes a subagent worktree (programme plan rule 10, S30.1 step 4).
#   tools/new_worktree.sh NAME BRANCH [BASE]
# Creates /home/cody/.cache/zesu-tmp/zmap/wt-NAME on BRANCH (a new branch from BASE, default
# exec-spike, unless BRANCH exists), copies W's exec-spike/.lake into it (reflinked where the file
# system allows) so the first build is incremental, and installs the pre-commit hook with
# `git config --worktree core.hooksPath <worktree>/exec-spike/tools/hooks`.
set -euo pipefail
[ $# -ge 2 ] && [ $# -le 3 ] || { echo "usage: tools/new_worktree.sh NAME BRANCH [BASE]" >&2; exit 2; }
name=$1 branch=$2 base=${3:-exec-spike}
W=/home/cody/binary-fv-experiment/.worktrees/exec-spike
wt=/home/cody/.cache/zesu-tmp/zmap/wt-$name
[ -e "$wt" ] && { echo "new_worktree: $wt exists" >&2; exit 1; }
[ "$(git -C "$W" config --bool extensions.worktreeConfig)" = true ] \
  || { echo "new_worktree: extensions.worktreeConfig is not enabled (plan S30.1 step 2)" >&2; exit 1; }

if git -C "$W" show-ref --verify --quiet "refs/heads/$branch"; then
  git -C "$W" worktree add "$wt" "$branch"
else
  git -C "$W" worktree add -b "$branch" "$wt" "$base"
fi
if [ -d "$W/exec-spike/.lake" ]; then
  cp -r --reflink=auto "$W/exec-spike/.lake" "$wt/exec-spike/.lake"
fi
git -C "$wt" config --worktree core.hooksPath "$wt/exec-spike/tools/hooks"
[ -x "$wt/exec-spike/tools/hooks/pre-commit" ] \
  || echo "new_worktree: warning: $wt/exec-spike/tools/hooks/pre-commit is missing on $branch" >&2
echo "$wt"
