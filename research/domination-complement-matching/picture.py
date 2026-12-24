"""Draws picture.svg: the 3 x 3 rook graph, a dominating set, a common neighbour, a matching. usage: python3 picture.py"""
P={(i,j):(j*70,i*70) for i in range(3) for j in range(3)}
E=[(a,b) for a in P for b in P if a<b and (a[0]==b[0] or a[1]==b[1])]
def edge(a,b,x0,y0,st):
    (x1,y1),(x2,y2)=P[a],P[b]; x1+=x0;x2+=x0;y1+=y0;y2+=y0
    if abs(a[0]-b[0])+abs(a[1]-b[1])==2:                       # long edge: bend it
        cx,cy=((x1+x2)/2,y1-26) if a[0]==b[0] else (x1-26,(y1+y2)/2)
        return f'<path d="M{x1} {y1}Q{cx} {cy} {x2} {y2}" fill="none" {st}/>'
    return f'<path d="M{x1} {y1}L{x2} {y2}" fill="none" {st}/>'
def panel(x0,title,l1,l2,fill,bold=()):
    s=f'<text x="{x0+70}" y="28" text-anchor="middle" font-size="15" font-weight="bold">{title}</text>'
    for a,b in E: s+=edge(a,b,x0,75,'stroke="#9aa5b1" stroke-width="1.5"')
    for a,b in bold: s+=edge(a,b,x0,75,'stroke="#b45309" stroke-width="6"')
    for v,(x,y) in P.items(): s+=f'<circle cx="{x+x0}" cy="{y+75}" r="11" fill="{fill.get(v,"#ffffff")}" stroke="#1f2937" stroke-width="1.8"/>'
    return s+f'<text x="{x0+70}" y="255" text-anchor="middle" font-size="13">{l1}</text><text x="{x0+70}" y="273" text-anchor="middle" font-size="13">{l2}</text>'
B="#1d4ed8"; Y="#f59e0b"
s='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 760 290" font-family="Helvetica, Arial, sans-serif" fill="#1f2937"><rect width="760" height="290" fill="#ffffff"/>'
s+=panel(60,"Three cells are enough","The blue cells reach every row,","so they dominate all nine cells.",{(0,0):B,(1,1):B,(2,2):B})
s+=panel(310,"Two are never enough","Two cells (blue) leave a row and","a column free: the orange cell.",{(0,0):B,(1,1):B,(2,2):Y})
s+=panel(560,"Four disjoint edges","Nine cells: a matching has","at most four edges.",{},[((0,0),(0,1)),((0,2),(1,2)),((1,0),(1,1)),((2,0),(2,1))])
open('picture.svg','w').write(s+'</svg>\n')
