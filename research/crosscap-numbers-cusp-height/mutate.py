"""Altered certificates must be rejected. Each genuine certificate is checked first."""
from check import check, read
from check_upper import ALL, verify, witness
from database_knotinfo import link_list
import json,copy

def reject(f,d,path,value):
    obj=copy.deepcopy(d)
    node=obj
    for k in path[:-1]:node=node[k]
    node[path[-1]]=value
    try:f(obj)
    except ValueError as e:
        return str(e)
    raise RuntimeError(('accepted altered data',path,value))
if __name__=='__main__':
    rows={r['name']:r for r in link_list()[1:]}
    for name in ALL:
        p=json.loads(rows[name]['pd_notation'])
        d=read(name)
        u=witness(name)
        g=lambda t:check(p,t)
        s=lambda t:verify(name,p,t)
        g(d);s(u)
        errors=[reject(g,d,path,value) for path,value in [
            (['faces',0,0,0],999),(['centers',0,0],d['centers'][0][0]+10**48),
            (['centers',1,1],-1),(['level'],1),(['loop'],[0,0,0])]]
        for k in ['lo','hi']:
            obj=dict(d)
            if k=='lo':obj['hi']=10**9
            else:obj['lo']=1
            errors.append(reject(g,obj,[k],d['hi' if k=='lo' else 'lo']))
        errors.append(reject(s,u,['pd',0,0],0))
        if 'mask' in u:errors.append(reject(s,u,['mask'],u['mask']^1))
        else:
            errors.extend([reject(s,u,['mer'],999),reject(s,u,['coords',0],u['coords'][0]+1),
                           reject(s,u,['sig'],'bad')])
        print(name,*errors)

    for name in ('12n_556','9_35','13a_4725'):
        d=read(name)
        p=json.loads(rows[name]['pd_notation'])
        check(p,d)
        print(name,reject(lambda t:check(p,t),d,['centers',0,0],d['centers'][0][0]+10**48))
