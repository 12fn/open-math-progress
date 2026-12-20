"""Negative controls for the two certificate types. Never edit the originals."""
from pathlib import Path
import subprocess
import struct
import tempfile

four = Path('cert/four.bin')
five = Path('cert/five.txt')
raw = four.read_bytes()

def run(a,b,reason):
    result = subprocess.run(['work/check',a,b],text=True,capture_output=True)
    if reason is None:
        if result.returncode != 0 or not result.stdout.endswith('ACCEPT\n'):
            raise RuntimeError('positive control failed: '+result.stderr)
        print('accepted intact certificates')
    elif result.returncode != 1 or result.stderr.strip() != 'REJECT: '+reason:
        raise RuntimeError(f'expected rejection for {reason!r}, got {result}')
    else:
        print('correctly rejected:',reason)

def find_word(kind):
    for i,(x,) in enumerate(struct.iter_unpack('<I',raw)):
        if kind(x):
            return 4*i
    raise RuntimeError('test requires a node of this type')

def change(i,new):
    return raw[:i]+struct.pack('<I',new)+raw[i+4:]

with tempfile.TemporaryDirectory(dir='work') as tmp:
    run(four,five,None)
    path=Path(tmp)/'broken.bin'
    # Well-formed replacement data with false mathematical assertions.
    # 0x24e4 encodes the identity on both rows and colours.
    sym=find_word(lambda u:u%16==8)
    coll=find_word(lambda u:u%8!=0)
    for blob,msg in [
        (change(sym,16*0x24e4+8),'transformed prefix fails to increase'),
        (change(sym,8),'invalid transformation'),
        (change(coll,1),'different black counts'),
        (change(0,16),'wrong subtree size'),
        (raw[:-1],'short certificate'),
        (raw+b'!','trailing data or read error')]:
        path.write_bytes(blob)
        run(path,five,msg)
    q=five.read_text().split()
    q[-1]=q[0]
    bad=Path(tmp)/'broken.txt'
    bad.write_text(' '.join(q)+'\n')
    run(four,bad,'five rows have a collision')
