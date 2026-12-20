"""Read the published panel from a pipe, returning just the geometrical certificate."""
import sys
from PIL import Image
im = Image.open(sys.stdin.buffer).convert('RGB')
def wall(x,y):
    return im.getpixel((1+x,1489-y))==(0,0,0)
cells={(x,y) for x in range(47) for y in range(47) if x<24 or y<24}
print(47,24)
while cells:
    c=min(cells)
    cells.remove(c)
    comp=[c]
    for x,y in comp:
        for u,v in ((x-1,y),(x+1,y),(x,y-1),(x,y+1)):
            if (u,v) in cells and not wall((x+u+1)*15//2,(y+v+1)*15//2):
                comp.append((u,v))
                cells.remove((u,v))
    print(*(a for x,y in comp for a in (x,y)))
