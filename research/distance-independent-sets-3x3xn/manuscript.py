"""Check that the printed data are those used by the proof checkers."""
import json
from pathlib import Path
doc=Path('proof.md').read_text()
printed=json.loads(doc.split('```json\n')[1].split('```')[0])
if printed!=json.loads(Path('cert/small.json').read_text()):
    raise ValueError('coefficient appendix mismatch')
if json.loads(Path('cert/resultant.json').read_text()) != {
    'constant':256,'factors':[[[0,1],24],[[-1,1],34],[[1,1],10],[[1,0,2],4],[[2,1,16,8,1],2]]}:
    raise ValueError('factor table mismatch')
if json.loads(Path('cert/mod3.json').read_text())!=[54]:
    raise ValueError('modular certificate mismatch')
print('certificate data match the stated results')
