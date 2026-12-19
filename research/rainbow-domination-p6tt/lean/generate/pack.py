from base64 import b64encode
from pathlib import Path
import zlib
for p in sorted(Path('data').iterdir()):
    print(p.name, b64encode(zlib.compress(p.read_bytes(), 9)).decode())
