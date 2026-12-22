"""Tabulate floating-point diagnostics. Write a stand-alone sampled cost map."""
import csv, math, itertools
with open('map.csv') as f:
    grid={key:{float(r['deg']):r for r in group}
          for key,group in itertools.groupby(csv.DictReader(f),lambda r:r['e'])}
def ratio(r): return float(r['ratio'])

def limit(e):
    l,h=-1,0
    for i in range(55):
        v=(l+h)/2
        if e**2*v**3+3*e*v*v+(3+e*e)*v+2*e<0: l=v
        else: h=v
    q=1+e*v
    return math.sqrt(1+(1-v*v)*(2/q+1/q**2))/2
print('e, small-angle limit, max grid ratio / degrees, max with minus branch feasible / degrees')
for key,rows in grid.items():
    print(key,'%.7f'%limit(float(key)),max((ratio(r),d) for d,r in rows.items()),
          max((ratio(r),d) for d,r in rows.items() if r['minus_ok']=='1'))
    assert min(map(ratio,rows.values()))>.9999999
    assert abs(ratio(rows[180])-1)<1e-7
    assert abs(ratio(rows[.01])-limit(float(key)))<.0001
print('k, found / (2 x^4), simple / found, 2 x simple / found')
with open('path.csv') as f:
    for k,r in zip([5,10,20,40,100,200,400],csv.DictReader(f)):
        x=float(r['x'])
        print(k,'%.8f %.8f %.8f'%(float(r['found'])/(2*x**4),ratio(r),2*x*ratio(r)))

for key in ['0.724','0.9083969466']:
    z=grid[key][1]
    e=float(key)
    p=26658*(1-e*e) if e<.8 else 1.2*6378*(1+e)
    scale=math.sqrt(398600/p)*1000
    print('1 degree',key,'p km',p,'velocity unit m/s',scale)
    # Symmetric contact approximation for coast duration only.
    for label,P,g,d in [('simple',1-float(z['a']),float(z['b'])/math.sqrt(1-float(z['a'])),math.pi/2),
                         ('found',float(z['P']),float(z['e_transfer']),float(z['d']))]:
        A=p/P/(1-g*g)
        E=2*math.atan(math.sqrt((1+g)/(1-g))*math.tan(d/2))
        print(label,scale*float(z[label]),'m/s, apsidal radii km',A*(1-g),A*(1+g),
              'coast/period',(E+g*math.sin(E))/math.pi*(A*(1-e*e)/p)**1.5)

angles=[.1,1,5,10,20,30,45,60,90,120,150,180]
with open('map.svg','w') as out:
    def svg(line): print(line,file=out)
    def text(x,y,t,size=16,color='#142e43',anchor='middle',weight=400):
        svg(f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}">{t}</text>')
    svg('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1130 926" width="1130" height="926" font-family="DejaVu Sans, sans-serif">')
    svg('<rect width="100%" height="100%" fill="#ffffff"/>')
    text(24,41,'Cost of the simple transfer relative to the best transfer found',27,anchor='start',weight=700)
    text(24,73,'Two coplanar impulses  /  Total velocity change  /  Rotation in degrees  /  Selected samples',17,anchor='start')
    text(64,114,'e',18,weight=700)
    for j,d in enumerate(angles): text(159+j*82,114,str(d)+'°',17,weight=700)
    for i,(key,rows) in enumerate(grid.items()):
        y=126+35*i
        text(64,y+23,format(float(key),'.4g'),16,weight=700)
        for j,d in enumerate(angles):
            r=rows[d]
            value=ratio(r)
            flag=r['minus_ok']=='0'
            band=sum(value>=v for v in [1.01,1.05,1.1,1.25,1.5,2,3])
            col=['#f0f5f8','#d7edf0','#b2dedc','#7dccbe','#389b96','#136d78','#144665','#182345'][band]
            x=119+j*82
            svg(f'<rect x="{x}" y="{y}" width="80" height="33" rx="3" fill="{col}"/>')
            text(x+40,y+22,format(value,'.3f')+('*' if flag else ''),15,'white' if band>=5 else '#071c2b')
    text(24,857,'* Only the + branch of (30) is elliptic here. Elsewhere the cheaper − branch is used.',17,anchor='start',weight=700)
    text(24,887,'Darker cells indicate larger ratios. Values are rounded numerical estimates. A value of 1.500 means 50% more.',16,anchor='start')
    svg('</svg>')
