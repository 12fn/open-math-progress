"""Use only disposable copies inside the workspace. Run after the positive tests."""
import pathlib as pl
import sys
import subprocess
import tempfile

def reject(name,checker,content,*extra):
    with tempfile.TemporaryDirectory(dir='.') as td:
        path=pl.Path(td)/'bad.txt'
        path.write_text(content)
        result=subprocess.run([sys.executable, 'check/'+checker+'.py',str(path),*extra],
                              capture_output=True,text=True)
        if result.returncode==0:
            raise RuntimeError('accepted '+name)
        target={'matrix':'wrong distances','missing pencil case':'invalid certificate',
                'missing six-line orbit':'invalid certificate','row duplicate':'invalid certificate',
                'altered mask':'leaf verification failed','truncated stream':'leaf verification failed'}[name]
        if target not in result.stderr:
            raise RuntimeError('unexpected diagnostic: '+result.stderr)
        print('Rejected',name)
def main(exe):
    mat=pl.Path('cert/generator.txt').read_text()
    reject('matrix','code','0'*30+mat[30:])
    lines=pl.Path('cert/plane.txt').read_text().splitlines(keepends=True)
    reject('missing pencil case','plane',''.join(lines[3:]),exe)
    reject('missing six-line orbit','plane',''.join(lines[:-3]),exe)
    reject('row duplicate','plane',lines[0]+lines[1][:4]+lines[1][:3]+lines[1][7:]+''.join(lines[2:]),exe)
    reject('altered mask','plane',''.join(lines[:2])+f'{int(lines[2][:2],16)^1:02x}'+lines[2][2:]+''.join(lines[3:]),exe)
    reject('truncated stream','plane',''.join(lines[:2])+lines[2][2:]+''.join(lines[3:]),exe)
if __name__=='__main__':main(sys.argv[1])
