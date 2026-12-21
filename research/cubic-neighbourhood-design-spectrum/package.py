"""Prepare the redistributable set of source, reference data and reports."""
from pathlib import Path
from io import BytesIO
from zipfile import ZipFile,ZIP_DEFLATED
files='''
README.md proof.md CONJECTURES.md ESCALATION.md PRIOR.md AUDIT.md REPLAY.md
run build buildvec from-source.sh replay.sh replay.py controls.sh recheck.sh
batches.py continue.py certify.py crosscheck.py positive.py
gen.cpp defs.hpp mass.cpp tally.cpp lower.hpp driver.hpp
exact.cpp ix.cpp skip.cpp sve.cpp index.txt sources.sha256
g5.log g6.log tally5.log tally6.log connected.log generation-check.log
control.log recheck.log positive.log skipbench.log veccheck.log
strat5 strat6 first-scalar.log cross.log finish.log smoke.log
sample.cpp orig.cpp stats.py
base/README.md base/proof.md base/audit-opus/refcheck.py base/audit-opus/AUDIT.md
base/search/gen7.cpp base/search/genb.cpp base/verify7.cpp base/verifyb.cpp
base/cover.hpp base/censusb.hpp base/check.py
base/cert/g7.txt base/cert/bip.txt base/cert/prices.gz base/cert/34.txt
base/lean/Order34.lean base/lean/lean-toolchain base/lean/faithfulness.md
'''.split()
def package(test=False):
 buffer=BytesIO()
 with ZipFile(buffer,'w',compression=ZIP_DEFLATED,compresslevel=9) as z:
  for name in files:
   if test and not Path(name).is_file():continue
   z.write(name,'spectrum/'+name)
 assert len(buffer.getbuffer())<5000000
 with ZipFile(buffer) as z:
  assert z.testzip() is None
  for item in z.namelist():
   assert z.read(item)==Path(item.split('/',1)[1]).read_bytes()
 print(len(z.namelist()),'files,',len(buffer.getbuffer()),'bytes')
 if not test:
  Path('spectrum.zip').write_bytes(buffer.getvalue())
if __name__=='__main__':package()
