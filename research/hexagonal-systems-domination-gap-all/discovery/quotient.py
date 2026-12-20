"""Grouping found by comparing the behavior of residuals in contexts.
The checkers test its validity on every local transition."""
def cls(i,x):
    if x[3]==1:
        if i==0 and x[-1]==-1:
            return 'T'
        if x[4]>0:
            return 'a' if i and x[0]>1 else 'A'
        if x[5]>0:
            return 'b' if i and x[0]>1 else 'B'
        return '0'
    if x[1]*x[2]>0:
        return 'D'
    if x[1]>0:
        return 'l' if x[5] else 'L'
    if x[2]>0:
        return 'r' if x[4] else 'R'
    return 'C'
