"""Download the two files by Thomas Kindred that compare_labels.py needs.

They are not part of this folder. Each file is kept only if its SHA-256 matches.
"""
from hashlib import sha256
from pathlib import Path
from urllib.request import Request,urlopen
PREFIX='https://img1.wsimg.com/blobby/go/6a18e916-27eb-43f4-806c-817555f19271/downloads/'
FILES={
 'CrosscapNumbers_0_13.csv':('73a936c6-f459-4005-acca-b96a212bb0d3/CrosscapNumbers_0_13.csv',
  '04c678a751c615774d6f26fde5ebbc4b67bcf948935e3ff93dda8d3b16601ec0'),
 'DTcodes_13.csv':('a2a1f304-ed72-472f-bf3d-d215f37ef912/DTcodes_13.csv',
  '5223c56455a290dbf46f5c1c6bdbc144a677c11872a9d7f4c98a10df8dca6cb5')}
D=Path(__file__).resolve().parent/'downloaded'
D.mkdir(exist_ok=True)
for name,(path,digest) in FILES.items():
    f=D/name
    data=f.read_bytes() if f.exists() else urlopen(
        Request(PREFIX+path,headers={'User-Agent':'Mozilla/5.0'}),timeout=60).read()
    if sha256(data).hexdigest()!=digest:
        raise SystemExit(name+': the checksum differs, so the file has changed. Nothing was saved.')
    f.write_bytes(data)
    print(name,len(data),'bytes, checksum matches')
