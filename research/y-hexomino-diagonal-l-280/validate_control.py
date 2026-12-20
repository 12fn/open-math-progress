"""A false NO at the published size must fail in both computational engines."""
import subprocess
from verify import require,verify
from pathlib import Path

require(verify(Path('panel.txt').read_text())==(47,24,280),'panel')
def result(exe):
    return subprocess.check_output(['./'+exe,'24','47','30','9'],text=True,
                                   stderr=subprocess.DEVNULL).split()
top_and_bottom=result('second')
counts=result('rows')
require(len(counts)==39 and [counts[29],*counts[-2:]]==top_and_bottom
        and counts[-1]=='YES','positive control failed')
print('Both solvers accepted the published board with matching boundary counts.')
