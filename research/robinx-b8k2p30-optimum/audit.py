"""Optional read-only comparison with Ghent. No web files are saved."""
from pathlib import Path
from urllib.request import urlopen
from xml.etree import ElementTree as ET
from collections import Counter
import io
import re
import check

def read(url):
    with urlopen('https://robinxval.ugent.be/validator/Repository/SoftConstraintOptimization/'
                 + url, timeout=30) as f:
        return f.read()

def audit(raw):
    root = ET.fromstring(raw)
    def expect(node, tag, **kw):
        check.require(node.tag == tag and node.attrib == kw, str((tag,kw)))
    def leaf(node, tag, **kw):
        expect(node, tag, **kw)
        check.require(len(node)==0, tag)
    def fields(node, **kw):
        check.children(node, list(kw))
        for x in node:
            leaf(x, x.tag)
            check.require(x.text == kw[x.tag],x.tag)
    expect(root,'Instance')
    check.children(root, ['MetaData','Structure','ObjectiveFunction','Data','Resources','Constraints'])
    meta, st, obj, data, res, rules = root
    check.require(meta.findtext('InstanceName')=='B8K2P30','name')
    check.children(st,['Format','AdditionalGames'])
    expect(st[0],'Format',leagueIds='0')
    fields(st[0],numberRoundRobin='2',compactness='C',gameMode='NULL')
    leaf(st[1],'AdditionalGames')
    fields(obj,Objective='SC')
    fields(data,Distances=None,COEWeights=None,Costs=None)
    check.children(res,['LeagueGroups','Leagues','TeamGroups','Teams','SlotGroups','Slots'])
    fields(res[0])
    check.children(res[1],['league'])
    leaf(res[1][0],'league',id='0',name='League 0',leagueGroups='')
    for k,tag,n in [(2,'team',8),(4,'slot',14)]:
        check.children(res[k],[tag+'Group'])
        leaf(res[k][0], tag+'Group',id='0',name='All '+tag+'s')
        check.children(res[k+1],[tag]*n)
        for i,x in enumerate(res[k+1]):
            opts = (dict(league='0',name=f'{i+1:02}',teamGroups='0') if tag=='team'
                    else dict(name='Slot'+str(i),slotGroup='0'))
            leaf(x,tag,id=str(i),**opts)
    check.children(rules,[s+'Constraints' for s in
                          ('Basic','Capacity','Game','Break','Fairness','Separation')])
    for k in (0,2,4):
        fields(rules[k])
    caps = rules[1]
    check.children(caps,['CA1']*30+['CA3']*2)
    seen = Counter()
    place = [['.']*14 for _ in range(8)]
    for x in caps[:30]:
        i,s,m = x.get('teams'),x.get('slots'),x.get('mode')
        leaf(x,'CA1',min='0',max='0',penalty='1',slotGroups='',slots=s,teamGroups='',
             teams=i,type='HARD',mode=m)
        seen[m,s,i]+=1
        place[int(i)][int(s)] = 'A' if m=='H' else 'H'
    check.require(seen==Counter((m,str(s),i) for m,v in [('H',check.NO_H),('A',check.NO_A)]
                                 for s,t in enumerate(v) for i in t),'checker restrictions')
    check.require([''.join(x) for x in place]==Path('places.txt').read_text().splitlines(),
                  'search restrictions')
    # Check the eight model inputs too. The rowOK arguments after the
    # team ID in Model.lean are the compulsory home and away masks.
    rows = [(i, *(sum(2**s for s,x in enumerate(r) if x == role)
                   for role in 'HA')) for i,r in enumerate(place)]
    lean = Path('lean/Model.lean').read_text()
    check.require(rows == [tuple(map(int,r)) for r in
                  re.findall(r'rowOK r\.r(\d) (\d+) (\d+)',lean)],'Lean masks')
    for x,m in zip(caps[30:],'HA'):
        leaf(x,'CA3',intp='3',max='2',min='0',mode1=m,mode2='GAMES',penalty='1',
             teamGroups1='0',teamGroups2='0',teams1='',teams2='',type='SOFT')
    check.children(rules[3],['BR2'])
    leaf(rules[3][0],'BR2',intp='6',mode1='REGULAR',mode2='LEQ',penalty='1',
         slotGroups='0',slots='',teamGroups='0',teams='',type='SOFT')
    check.children(rules[5],['SE1'])
    leaf(rules[5][0],'SE1',min='3',penalty='1',teamGroups='0',teams='',type='SOFT')
    print('Instance matches, including the 30 CA1 restrictions in all three encodings.')

if __name__ == '__main__':
    audit(read('Instances/B8K2P30.xml'))
    print('Van Bulck ALNS incumbent')
    check.upper(io.BytesIO(read('Solutions/B8K2P30_SolALNS.xml')),11)
