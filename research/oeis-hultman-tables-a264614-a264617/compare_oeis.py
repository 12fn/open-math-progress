"""Optional online provenance check. No files downloaded to disk."""
from pathlib import Path
from subprocess import check_output

for name,end in zip(("264614","264615","264616","264617"), (13,12,14,13)):
    rows = (Path("certificates")/f"A{name}.txt").read_text().splitlines()
    expected = []
    for n, line in enumerate(rows[:end],1):
        j,*xs = map(int,line.split())
        if n != j:
            raise ValueError("labels")
        expected.extend(xs)
    url = f"https://oeis.org/A{name}/b{name}.txt"
    text = check_output(["curl","-fsSL","--max-time","30",url],text=True)
    terms = [tuple(map(int,line.split())) for line in text.splitlines()
             if line.strip() and not line.lstrip().startswith("#")]
    if terms != list(enumerate(expected,1)):
        raise ValueError((url, len(terms), "b-file changed or wrong prefix"))
    print(f"A{name} through n={end}, {len(terms)} flattened terms match exactly, ending {terms[-1]}")
