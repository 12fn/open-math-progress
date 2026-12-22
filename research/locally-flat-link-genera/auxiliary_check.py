"""Check the second coordinate system from the generated Spherogram forms."""
from congruence_check import *
positions={'L10n14{1}':[2,-4],'L11n15{0}':[7,13],'L11n15{1}':[5,12],
           'L11n30{0}':[1,13],'L11n30{1}':[5,10],'L11n39{0}':[3,-5],
           'L11n112{0}':[6,-8],'L11n113{1}':[4,-5,6],'L11n139{1}':[5,-13]}
def verify_aux(n,V,aux):
    W,chain=aux
    verify_chain(V,W,chain)
    assert len(W)%2==1
    if n in positions:
        rank_test(W,kernel(len(W),positions[n]))
    else:
        H=sym(W);D,s,p,_,_=minor4[n];m=len(H)
        assert abs(det(H))==D and inertia(H)==(s,0)
        assert any(pow((-1)**(m//2)*det(sub(H,I)),(p-1)//2,p)==p-1
                   for I in itertools.combinations(range(m),m-1))
if __name__=='__main__':
    C=json.load(open('certificates.json'))
    aux=json.load(open('auxiliary.json'))
    assert aux.keys()==positions.keys()|minor4.keys() and positions.keys()==annulus9.keys()
    for d in workbook():
        n=d['name']
        if n not in aux:continue
        verify_aux(n,C[n]['V'],aux[n])
        if '--live' in sys.argv:
            from spherogram import Link
            L=Link(parse(d['pd_notation_vector']))
            assert L.linking_matrix()==parse(d['linking_matrix'])
            assert [[-x for x in row] for row in L.seifert_matrix()]==aux[n][0]
    print('auxiliary matrices',len(aux))
