from pathlib import Path
import json, re
for name in ['format','ip','repo','original']:
    data=json.loads(Path('prior/'+name+'.json').read_text())['data']
    print(name,len(data))
    for x in data:
        p=x['citingPaper']
        s=str(p['title'])+' '+str(p.get('abstract',''))
        if name!='format' or re.search(r'uthus|srr|cost|minimal|single.round|value problem|MinCost|12.?494|RobinX|round robin tournament',s,re.I):
            print(str(p['year']),p['title'],p['externalIds'].get('DOI',''))
