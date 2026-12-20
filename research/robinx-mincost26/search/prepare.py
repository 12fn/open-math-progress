# Convert source for search only, numbering by lexicographic unordered edge
import xml.etree.ElementTree as X, itertools
c = {tuple(int(e.get(a)) for a in ('team1','team2','slot')): int(e.get('cost')) for e in X.parse('data/MinCost26.xml').iter('cost')}
p = {tuple(sorted(map(int,(g.get('home'),g.get('away'))))): int(g.get('slot')) for g in X.parse('data/MinCost26_SolALNS.xml').iter('ScheduledMatch')}
for i,j in itertools.combinations(range(26),2):
 print(i,j,p[i,j], *(min(c[i,j,r],c[j,i,r]) for r in range(25)))
