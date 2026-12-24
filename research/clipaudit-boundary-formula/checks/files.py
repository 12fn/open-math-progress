"""Where the programs find their files. This is the only code that the two sides share for input and output; it computes nothing.
CLIPAUDIT_DATA: folder with certificates and tables (default: data/ next to this file; NAME or NAME.xz is read).
CLIPAUDIT_OUT:  folder for everything that is written (default: build/out). CLIPAUDIT_BIN: folder with the compiled programs (default: build)."""
import lzma, math, os, sys
if not __debug__: sys.exit("run without -O")
HERE=os.path.dirname(os.path.abspath(__file__))
DATA=os.environ.get('CLIPAUDIT_DATA') or os.path.join(HERE,'data')
BIN=os.environ.get('CLIPAUDIT_BIN') or os.path.join(HERE,'build')
OUT=os.environ.get('CLIPAUDIT_OUT') or os.path.join(HERE,'build','out')
def data(name):
    f=os.path.join(DATA,name)
    return open(f) if os.path.exists(f) else lzma.open(f+'.xz','rt')
def out(name):
    os.makedirs(OUT,exist_ok=True); return os.path.join(OUT,name)
def exe(name): return os.path.join(BIN,name)
def num(s):
    """hexadecimal or decimal floating point number; nan and infinity are refused"""
    x=float.fromhex(s) if 'x' in s else float(s)
    if not math.isfinite(x): raise ValueError('not a finite number: '+s)
    return x
def upto(argv):
    """leading argument upto=N: only the blocks that start at n<=N are checked"""
    return (int(argv[1][5:]),argv[2:]) if argv[1:] and argv[1].startswith('upto=') else (10**6,argv[1:])
