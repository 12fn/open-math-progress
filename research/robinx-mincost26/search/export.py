import xml.etree.ElementTree as X, sys
from itertools import combinations
c = {tuple(int(e.get(a)) for a in ('team1','team2','slot')): int(e.get('cost')) for e in X.parse('data/MinCost26.xml').iter('cost')}
s=X.Element('Solution')
m=X.SubElement(s,'MetaData')
for tag,value in [('SolutionName','MinCost26 compact'),('InstanceName','MinCost26'),('Contributor','Anonymous'),('Date',None),('SolutionMethod','NULL'),('ObjectiveValue',None),('Remarks','Neighborhood search. All matches in priced slots.')]:
 X.SubElement(m,tag).text=value
m.find('Date').attrib.update(year="2026",month="12",day="19")
g=X.SubElement(s,'Games')
cost=0
for (i,j),r in zip(combinations(range(26),2),map(int,open(sys.argv[1]).read().split()),strict=True):
 if c[j,i,r]<c[i,j,r]:i,j=j,i
 cost+=c[i,j,r]
 X.SubElement(g,'ScheduledMatch',home=str(i),away=str(j),slot=str(r))
m.find('ObjectiveValue').attrib.update(infeasibility="0",objective=str(cost))
g[:]=sorted(g,key=lambda a:tuple(int(a.get(k)) for k in ('slot','home')))
X.indent(s)
X.ElementTree(s).write(sys.argv[2],encoding='UTF-8',xml_declaration=True)
print(cost)
