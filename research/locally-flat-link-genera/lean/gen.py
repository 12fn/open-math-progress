import json
C=json.load(open('certificates.json'))
names='L10n14{1} L11n15{0} L11n15{1} L11n30{0} L11n30{1} L11n39{0} L11n112{0} L11n113{1} L11n139{1} L9a20{1} L9a30{1} L10a63{1} L11a2{0}'.split()
for i,n in enumerate(names):
 d=C[n];v=d['V'];b=d['basis']
 nm=n.replace('{','_').replace('}','')
 f='upper '+str(v)+' '+str(b) if i<9 else 'obstruction '+str(v)+' '+' '.join(map(str,d['lower'][1:]))
 open('lean/'+nm+'.lean','w').write('import Verify\nopen Annuli\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8000\ntheorem '+nm+' : '+f+' = true := by decide +kernel\n#print axioms '+nm+'\n')
