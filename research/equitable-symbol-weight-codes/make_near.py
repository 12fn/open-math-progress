from pathlib import Path
from build import framed
words=zip(*framed(48,'nearT48.json'))
Path('near53.txt').write_text(''.join(' '.join(map(str,w))+'\n' for w in words))
