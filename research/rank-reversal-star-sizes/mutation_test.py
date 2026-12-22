"""Damages single entries of the certificates and confirms that both checkers reject them."""
import json
from pathlib import Path
from copy import deepcopy
from check_stars import verify

original=json.loads(Path(__file__).with_name('certificates').joinpath('stars.json').read_text())
verify(original)
for key,row,col in [('rows',0,3),('rows',3,1),('rows',30,2),
                    ('rows',60,5),('rows',68,4),('rows',299,0),
                    ('top',0,2),('top',1,3),('top',2,1),('top',4,2)]:
    edited=deepcopy(original)
    edited[key][row][col]+=1
    try:
        verify(edited)
    except ValueError:
        print('Rejected',key,row,col)
    else:
        raise RuntimeError('accepted a corrupted certificate')

from check_graphs import verify as verify_rank
rank=json.loads(Path(__file__).with_name('certificates').joinpath('graphs.json').read_text())
verify_rank(rank)
for index in [0,2,-1]:
    edited=deepcopy(rank)
    edited[index][2][-1]+=1
    try:
        verify_rank(edited)
    except ValueError:
        print('Rejected graph row',index)
    else:
        raise RuntimeError('accepted a corrupted rank certificate')
