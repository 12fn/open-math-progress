"""Dropping any one chain member (it then becomes a placement to be dominated) must make ref_triangle fail."""
import os,re
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'ref_triangle.py')).read().split("sys.setrecursionlimit")[0].replace("depth<60","depth<24")
import sys
for M in (6,7,8):
    ns={}; exec(src,ns); full=list(ns['CH'][M])
    for x in full:
        ns['CH'][M]=[c for c in full if c!=x]
        try: ns['run'](M); print("NOT DETECTED",M,x); sys.exit(1)
        except AssertionError as e: pass
    print("M",M,": all",len(full),"mutations rejected")
