"""Linux-only wrapper for replay. Prevent creation of network sockets."""
import ctypes as ct
import errno
import os
import sys

sec = ct.CDLL("libseccomp.so.2")
sec.seccomp_init.restype = ct.c_void_p
ctx = ct.c_void_p(sec.seccomp_init(0x7fff0000))   # default allow
if not ctx.value:
    raise OSError("seccomp_init")
for name in (b'socket',b'connect'):
    num = sec.seccomp_syscall_resolve_name(name)
    if num < 0 or sec.seccomp_rule_add(ctx, 0x50000 | errno.EPERM, num, 0):
        raise OSError("seccomp_rule_add")
if sec.seccomp_load(ctx):
    raise OSError("seccomp_load")
os.execvp(sys.argv[1],sys.argv[1:])
