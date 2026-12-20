# Make search input by scanning lines in the published files.
from pathlib import Path
import re
for name in ['MinCost24','incumbent']:
    for line in Path(f'sources/{name}.xml').read_text().splitlines():
        if '<cost ' in line or '<ScheduledMatch ' in line:
            print(*re.findall(r'"(\d+)"',line))
