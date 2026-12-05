#!/usr/bin/env bash
# Additional WSL hardening, around the unchanged official Lake Comparator.
# Linux home masks alone do not conceal /mnt/c/Users on WSL.
set -euo pipefail
runtime_dir="$1"
work_dir="$2"
shift 2
read_only_inputs=()
while [[ "${1-}" != "--" ]]; do
  if [[ $# -eq 0 || ! -f "$1" ]]; then
    printf '%s\n' 'Outer sandbox requires explicit existing read-only files followed by --.' >&2
    exit 2
  fi
  read_only_inputs+=(--ro-bind "$1" "$1")
  shift
done
shift
exec /usr/bin/bwrap \
  --ro-bind / / \
  --tmpfs /mnt \
  --tmpfs /home \
  --tmpfs /root \
  --tmpfs /run \
  --dir /run/user \
  --tmpfs /var \
  --tmpfs /tmp \
  --dir /tmp/home \
  --dev /dev \
  --proc /proc \
  --clearenv \
  --ro-bind "$runtime_dir" "$runtime_dir" \
  --ro-bind "$work_dir" "$work_dir" \
  "${read_only_inputs[@]}" \
  --setenv HOME /tmp/home \
  --setenv PATH "${runtime_dir}/bin:/usr/bin:/bin" \
  --setenv LEAN_ABORT_ON_PANIC 1 \
  --unshare-all \
  --die-with-parent \
  --new-session \
  --chdir "$work_dir" \
  -- "$@"
