import csv,glob,os
R='../../'  # folder with the run's logs
def done(d): return {int(os.path.basename(p)[:-5]):open(p).read().split() for p in glob.glob(R+d+'/*.done')}
def rows(f): return list(csv.DictReader(open(R+'logs/'+f)))
B=set(range(512)); res={}
for tag,cls,srcs in [('11',None,['flags11']),('11wide',None,['flags11wide']),('12',None,['flags12']),('12wide',None,['flags12','flags12wide']),('13',None,['flags13']),('13wide',None,['flags13','flags13wide'])]:
    h,t=done('hits'+tag),done('table'+tag); j=rows(f'buckets{tag}.csv'); tb=rows(f'buckets{tag}.csv.table.csv')
    assert set(h)==B==set(t) and sorted(int(r['core_bucket']) for r in j)==list(range(512))==sorted(int(r['class_bucket']) for r in tb)
    src=0;fl=0
    for s in srcs:
        d=done(s); n=int(open(R+s+'/complete').read()); assert set(d)==set(range(n)); src+=sum(int(x[1]) for x in d.values()); fl+=sum(int(x[2]) for x in d.values())
    # csv equals .done
    for r in j:
        f=h[int(r['core_bucket'])]; assert f[1]==r['raw_flags'] and f[2]==r['input_hash'] and f[6]==r['pairs']
    for r in tb: assert t[int(r['class_bucket'])][1:4]==[r['raw_hits'],r['classes'],r['class_hash']]
    S=lambda k:sum(int(r[k]) for r in j)
    print(tag,'source systems',src,'flags written',fl,'raw read',S('raw_flags'),'unique',S('unique_flags'),'pairs',S('pairs'),'omitted',S('omitted_pairs'),'emitted',S('emitted'),'class raw',sum(int(r['raw_hits']) for r in tb),'classes',sum(int(r['classes']) for r in tb))
    assert fl==S('raw_flags') and S('emitted')==sum(int(r['raw_hits']) for r in tb)
    res[tag]={int(r['core_bucket']):r for r in j}
print('omitted(13wide)==pairs(13) per bucket:',all(res['13wide'][b]['omitted_pairs']==res['13'][b]['pairs'] for b in B))
print('min/max pairs 13',min(int(r['pairs']) for r in res['13'].values()),max(int(r['pairs']) for r in res['13'].values()),'min patterns',min(int(r['patterns']) for r in res['13'].values()))
print('sample hash equals main hash:',all(r['input_hash']==res['13'][int(r['core_bucket'])]['input_hash'] for r in rows('sample-buckets13.csv')))
print('12 hash equals 12wide mixing? equal raw flags',all(res['12'][b]['raw_flags']==res['12wide'][b]['raw_flags'] for b in B))
