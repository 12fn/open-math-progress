"""Turn numeric result lines of reduce.py into explicit labelled candidates."""
import sys,split
def output(H,word):
    print(len(H),*(str(i)+','+str(j) for i,j in sorted(tuple(sorted(e)) for e in H.edges)))
split.save=output
for line in sys.stdin:
    if line.split()[0].isdigit(): split.split(11,line.split()[1])
