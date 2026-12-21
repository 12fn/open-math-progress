"""Affine data for the five new rows. In the color words ABC2 etc
letters index remaining distances in increasing order, starting at A.
"""
def near_scheme(a,b):
    return [
        ([(a+1,3*a-1,a-1),(5*a+1,7*a-2,a-1),
          (2,4*a-1,a-1),(4*a+1,8*a-1,a)],
         [(4*a,8*a+1),(1,2*a),(3*a,7*a-1)]),
        ([(a+2,3*a,a-1),(5*a+3,7*a+2,a-1),
          (1,4*a+1,a+1),(4*a+2,8*a+1,a-1)],
         [(2*a+1,6*a+3),(5*a+1,5*a+2),(6*a+2,8*a+3)]),
        ([(a+1,3*a,a),(5*a+3,7*a+3,a),
          (1,4*a+1,a),(4*a+3,8*a+4,a)],
         [(4*a+2,6*a+3),(3*a+1,7*a+4)]),
        ([(a+2,3*a+2,a),(5*a+6,7*a+5,a),
          (1,4*a+2,a),(4*a+4,8*a+6,a+1)],
         [(2*a+2,4*a+3),(a+1,5*a+5)])
    ][b]

def near(s):
    if s==1:return [(1,3)]
    runs,extra=near_scheme(*divmod(s,4))
    return extra+[(x+j,y-j) for x,y,L in runs for j in range(L)]

def middle(r,t,n,h,c,small=False):
    # X,Y,mode, indices to omit, extra pairs for full translation.
    if r==1:
        extra=[(t-1,6*t+2)]
        if h==0:
            return (t,3*t+1,'B',[0,n,t,3*n+1],extra+
                    [(3*n,7*n+1),(4*n,8*n+1),(5*n+1,9*n+1)])
        return (t+1,3*t+1,'B',[n,t,3*n+2,2*t],extra+
                [(3*n+2,7*n+4),(4*n+3,8*n+4),(5*n+4,9*n+5)])
    if r==13:
        assert h==0
        if small:
            return (0,0,'B',list(range(5)),
                    [(2,19),(3,17),(5,13),(4,11),(7,9),(6,8),(10,12)])
        return (t+1,3*t+3,'B',[0,t+1,3*n+1,3*n+2],
                [(t,6*t+5),(t+1,6*t+7),(4*n+2,6*n+2),(5*n+2,5*n+3),
                 (6*n+3,8*n+3),(7*n+3,7*n+4)])
    if r==9:
        if c==5:
            return t+1,3*t+2,'C',[0,n-1,t,2*t],[]
        if h:J=[n+1]
        elif c==0:J=[n,t]
        elif c==2:J=[0,n,t,3*n+1] + ([] if small else [2*t])
        else:J=[n+1]+([] if small else [t-1])
        return t+1,3*t+2,'A',J,[]
    assert r==15
    return t+2,3*t+4,'A',[0,n+h]+([t] if c%3==2 else [])+[3*n+h+1],[]

def row(t,X,Y,mode,j):
    l=(j+t+int(mode=='C'))%(2*t+1)
    m=3*t-j-l
    return X+(m if mode=='C' else j), Y+(m if mode=='A' else l)

words={
 (9,0):'ADF0 ADF2 BCE0 BCE1 CDG0 EBG2 FAG1',
 (9,1):'ABC0 ABC2 ACD1 BDD1',
 (9,2):'AJM0 AJM2 AKN1 BJO0 CFK0 CFK2 CIM1 DEL0 DHO1 DHO2 FIP0 GEN0 GEN2 GHP1 IBL1 LBP2',
 (9,3):'ABC0 ABC1 ACD2 BDD2',
 (9,4):'ADF0 ADF1 BCE0 BCE2 CDG0 EBG1 FAG2',
 (9,5):'AFI0 AJM1 BCI2 BHK0 BHK1 CGL1 CGL2 DEJ0 DGM2 EDJ2 EFM0 FAI1 KHL2',
 (15,0):'AKM1 AKM2 BFI0 BFI1 DEJ0 DEJ2 DFL1 GAI2 GCJ1 GEM0 HBK1 HCL0 HCL2',
 (15,1):'AKM2 BFI0 BFI1 BHK2 CFJ1 CHL0 CHL2 DEJ0 DEJ2 DGL1 GAI2 GEM1 KAM0',
 (15,2):'AIK1 ANP0 ANP2 BHK2 BJN1 CIM0 CJO1 CJO2 DFK0 DGL1 DGL2 EHO0 FEM1 FEM2 HGP1 IBL0',
 (15,3):'AGI1 BFI0 BFI2 BHK1 CFJ2 CHL0 CHL1 DEJ1 DGL2 EDJ0 EGM1 KAM0 KAM2',
 (15,4):'AGI1 BFI0 BFI2 BHK1 CGJ0 CHL1 DEJ1 DEJ2 DFL0 EGM1 HCL2 KAM0 KAM2',
 (15,5):'AIK1 ANP0 ANP2 BHK2 BIL1 CHM0 CJO1 CJO2 DFK0 DGL2 EFM1 EFM2 EIO0 GDL0 GHP1 JBN1',
 (9,-2):'AHK0 AHK2 AIL1 BHL0 CEI0 DDJ0 DFL2 EGM0 EGM1 FBI2 FCJ1 GCK1 JBM2',
 (9,-4):'ACD0 ACD2 BAC0 BBD1'
}

def decode(r,c,D):
    for a,b,d,i in words[r,c].split():
        x,y,z=[D[ord(q)-65] for q in (a,b,d)]
        yield x,y,z,int(i)

# Families (residue, first t, increment). Increment zero denotes a singleton.
families=(
    [(1,2,2),(1,3,2),(13,2,0),(13,4,2),(9,2,0),(9,4,0)]
    + [(9,t,6) for t in (3,5,6,7,8)]
    + [(15,t,6) for t in range(2,8)]
    + [(9,10,6)]
)
