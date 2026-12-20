"""Optional mathematical diagrams. Run from project root with pycairo."""
import cairo
from pathlib import Path
from check_tiles import verify, verify_all, transpose

ink = '142F42'
muted = '486075'
paper = 'FCFBF7'
scale = 17

def color(ctx, rgb):
    ctx.set_source_rgb(*(int(rgb[i:i+2],16)/255 for i in (0,2,4)))

def contour(t):
    # Cancel shared cell edges. Follow the remaining directed polygon.
    edges = set()
    for x,y in t:
        p = [(x,y),(x+1,y),(x+1,y+1),(x,y+1),(x,y)]
        for a,b in zip(p,p[1:]):
            if (b,a) in edges: edges.remove((b,a))
            else: edges.add((a,b))
    d = dict(edges)
    p = min(d)
    while d:
        yield p
        p = d.pop(p)

def draw(ctx,tiles,i,j):
    def label(text,x,y,size,fg=ink,bold=False,align=0):
        ctx.select_font_face("DejaVu Sans",0,int(bold))
        ctx.set_font_size(size)
        a,b,c,d,*_=ctx.text_extents(text)
        ctx.move_to(x-(a+c)*align,y)
        color(ctx,fg)
        ctx.show_text(text)

    color(ctx,paper)
    ctx.paint()
    label("Order-76 heptomino",27,41,20,ink,True)
    label("Minimum diagonal L",588,40,12,muted,False,1)
    ctx.set_line_join(cairo.LINE_JOIN_ROUND)
    def polygon(t,fill,stroke):
        ctx.new_path()
        for x,y in contour(t):
            ctx.line_to(x,y)
        ctx.close_path()
        color(ctx,fill)
        ctx.fill_preserve()
        color(ctx,ink)
        ctx.set_line_width(stroke)
        ctx.stroke()

    ctx.save()
    ctx.translate(27,626)
    ctx.scale(scale,-scale)
    for t in sorted(tiles,key=min):
        xs,ys=zip(*t)
        def short(seq): return min(seq) if seq.count(min(seq))==2 else max(seq)
        # Shades distinguish which side of the bar bears the pair.
        if max(xs)-min(xs)==4:
            fill='69C6BE' if short(ys)==min(ys) else 'B6E5D7'
        else:
            fill='F7C376' if short(xs)==min(xs) else 'EE9179'
        polygon(t,fill,.060)
    ctx.restore()
    x=486
    ctx.save()
    ctx.translate(x-50,126)
    ctx.scale(20,-20)
    polygon([(k,0) for k in range(5)]+[(1,1),(2,1)],'B6E5D7',.069)
    ctx.restore()
    label("135 tiles",x,171,24,ink,True,.5)
    label("33 × 33 square",x,196,13,muted,False,.5)
    label("12 × 12 cutout",x,216,13,muted,False,.5)
    label(f"Tiling {i:02d}",27,654,12,ink,True)
    label(f"Diagonal reflection    {j:02d}",588,654,11,muted,False,1)

first=verify(Path("cert/tiles.txt").read_text().splitlines())
all_tiles=verify_all("cert/all.txt",first)
pdf=cairo.PDFSurface("gallery.pdf",615,675)
pdf.set_metadata(cairo.PDF_METADATA_TITLE,"Minimum heptomino panels")
for i,t in enumerate(all_tiles,1):
    j=all_tiles.index(transpose(t))+1
    if i<j:
        draw(cairo.Context(pdf),t,i,j)
        pdf.show_page()
pdf.finish()
png=cairo.ImageSurface(cairo.FORMAT_RGB24,1230,1350)
ctx=cairo.Context(png)
ctx.scale(2,2)
draw(ctx,first,all_tiles.index(first)+1,all_tiles.index(transpose(first))+1)
png.write_to_png("panel.png")
