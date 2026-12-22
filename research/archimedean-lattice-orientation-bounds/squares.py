# Generate auxiliary square free-strip certificates in a separate namespace.
import json,subprocess,sys
from make import best
for w in range(1,10):
    f='data/r'+str(w)+'.json'
    json.dump(best('S',w,'U')[1],open(f,'w'))
    subprocess.run([sys.executable,'search.py',f],check=True)
