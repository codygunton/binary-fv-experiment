#!/usr/bin/env bash
# Removes subagent worktrees under /home/cody/.cache/zesu-tmp/zmap/ whose HEAD is merged into
# exec-spike. Run after every merge (plan S38.8 merging). Uncommitted tracked changes are saved
# to /home/cody/.cache/zesu-tmp/patches/<name>.patch first. A worktree whose .lake is held open
# by a live process (an agent still working) is kept. Unmerged worktrees are listed, never touched.
#   tools/prune_worktrees.sh [-n]     (-n: list only)
set -euo pipefail
dry=${1:-}
W=/home/cody/binary-fv-experiment/.worktrees/exec-spike
P=/home/cody/.cache/zesu-tmp/patches
mkdir -p "$P"
for wt in /home/cody/.cache/zesu-tmp/zmap/wt-*; do
  [ -d "$wt" ] || continue
  name=$(basename "$wt")
  head=$(git -C "$wt" rev-parse HEAD 2>/dev/null) || continue
  size=$(du -sh "$wt" 2>/dev/null | cut -f1)
  if ! git -C "$W" merge-base --is-ancestor "$head" exec-spike; then
    echo "keep  $name ($size, unmerged)"; continue
  fi
  if [ -n "$(lsof -t +D "$wt/exec-spike/.lake" 2>/dev/null | head -1)" ]; then
    echo "keep  $name ($size, merged but in use)"; continue
  fi
  if [ "$dry" = -n ]; then echo "would remove $name ($size)"; continue; fi
  git -C "$wt" diff > "$P/$name.patch"
  [ -s "$P/$name.patch" ] || rm -f "$P/$name.patch"
  rm -rf "$wt/exec-spike/.lake"
  git -C "$W" worktree remove --force "$wt"
  echo "removed $name ($size)"
done
git -C "$W" worktree prune
df -h /home | tail -1
