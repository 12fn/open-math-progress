# Input: pdftotext -layout on arXiv 1512.08220v1. Lemmas 8.8 through 8.12.
import re
from pathlib import Path
p=Path('source.txt').read_text()
for n in range(5,10):
 part=p.split(f'Lemma 8.{n+3}:')[1].split(f'Lemma 8.{n+4}:')[0]
 for a,chunk in enumerate(re.split('a = [0-9]:',part)[1:]):
  q=re.findall(r'\((\d+), (\d+); (\d+), (\d+)\)',chunk)
  if (n,a)==(9,8):
   Path("prior/original9-8").write_text("".join(" ".join(x)+"\n" for x in q))
   continue
  Path(f'frames/{n}-{a}').write_text(''.join(' '.join(x)+'\n' for x in q))
