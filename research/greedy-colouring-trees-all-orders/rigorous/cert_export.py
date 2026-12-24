# certificate.json -> plain text: python3 cert_export.py certificate.json certificate.txt  (only trees and integer weights; the options for k,theta are not used)
import json,sys
z=json.load(open(sys.argv[1]))
with open(sys.argv[2],'w') as f:
    print(len(z['pairs']),len(z['roots']),len(z['exceptional']),*z['exceptional'],file=f)
    for r in z['pairs']:
        print('P',r[0],r[1],len(r[2]),file=f,end='')
        for K,w in r[2]: print(' ',w,len(K),*K,file=f,end='')
        print(file=f)
    for r in z['roots']:
        print('R',r[0],'-',len(r[1]),file=f,end='')
        for K,w in r[1]: print(' ',w,len(K),*K,file=f,end='')
        print(file=f)
