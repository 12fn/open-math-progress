"""Run the supplied stream suite, relocating its build directory into this audit."""
from pathlib import Path
import sys, os, tempfile
here=Path(__file__).resolve().parent
os.environ['TMPDIR']=str(here)
sys.path.insert(0,str(here.parent))
import streamtest
TD=tempfile.TemporaryDirectory
def local_dir(*args,**kwargs):
    kwargs['dir']=here
    return TD(*args,**kwargs)
streamtest.tempfile.TemporaryDirectory=local_dir
if __name__=='__main__':streamtest.main()
