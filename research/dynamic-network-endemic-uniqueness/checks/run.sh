#!/bin/bash
# Plain wrapper used by planted.sh. Put a memory limit in front here if you want one, for example: exec systemd-run --user --scope -q -p MemoryMax=3G "$@"
exec "$@"
