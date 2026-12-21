"""Give each verifier a damaged certificate and require its specific rejection."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import gzip
import sys

def reject(args, reason, stdin=b''):
    result = run(args, input=stdin, capture_output=True)
    msg = (result.stdout + result.stderr).decode(errors='replace')
    if result.returncode <= 0 or reason not in msg:
        raise SystemExit(f"bad mutation result {args}, exit {result.returncode}\n{msg[-500:]}")
    print(f"rejected in {args[0]} ({reason})", flush=True)

with TemporaryDirectory(dir='.') as directory:
    tmp = Path(directory)/'bad.txt'
    original = Path('cert/34.txt').read_text()
    # A swap preserving block sizes, simplicity, replication, and the graph.
    tmp.write_text(original.replace('6 4 10 8\n7 5 11 9','7 4 10 8\n6 5 11 9'))
    reject([sys.executable, 'check.py', str(tmp), '34'], 'multiplicity at')
    tmp.write_text(original.replace('7 8\n4 9','7 9\n4 9'))
    reject([sys.executable, 'check.py', str(tmp), '34'], 'bad degree')
    cert = Path('cert/28.txt').read_text()
    tmp.write_text(cert.replace('100987 0','100986 0',1))
    reject(['./verify28',str(tmp)],'census mismatch')
    g = Path('cert/g7.txt').read_text().splitlines()
    g[1]=g[0]
    tmp.write_text('\n'.join(g)+'\n')
    reject(['./verify7',str(tmp)],'isomorphic entries')
    with gzip.open('cert/prices.gz','rb') as stream:
        first = stream.readline()
    if first.split()[0]!=b'252':
        raise ValueError('first dual record missing')
    bad = b'252'+b' 0'*252+b'\n'
    reject(['./verifyb','cert/bip.txt'],'prices do not separate',bad)
    b = Path('cert/bip.txt').read_text().splitlines()
    b[1]=b[0]
    tmp.write_text('\n'.join(b)+'\n')
    reject(['./verifyb',str(tmp)],'duplicate graph',first)
    # The same swap in the Lean data, checked directly by the kernel.
    lean = Path('lean/Order34.lean').read_text().replace('[6, 4, 10, 8]', '[7, 4, 10, 8]').replace('[7, 5, 11, 9]', '[6, 5, 11, 9]')
    badlean = Path(directory)/'Bad.lean'
    badlean.write_text(lean)
    reject(['lean','+'+Path('lean/lean-toolchain').read_text().strip(),'-j1',str(badlean)], 'false')
