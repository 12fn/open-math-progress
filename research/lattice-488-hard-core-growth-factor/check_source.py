"""Optional online audit. Stream only the two specified PDFs through pdftotext.
Compare each block of the two archived free tables with the common transcription.
"""
import subprocess
from pathlib import Path
import re

def read_page(doc,page):
    url = "https://minerva-access.unimelb.edu.au/server/api/core/bitstreams/"+doc+"/content"
    with subprocess.Popen(['curl','--max-time','90','-fsSL',url],stdout=subprocess.PIPE) as src:
        s = subprocess.check_output(['pdftotext','-layout','-f',str(page),'-l',str(page),'-','-'],
                                    stdin=src.stdout).decode()
        if src.wait():
            raise RuntimeError("download failed")
    return s

def check(doc,page,title):
    t = read_page(doc,page)
    if title not in t or 'free' not in t:
        raise ValueError("wrong page")
    rows = [[] for _ in range(9)]
    col,n = 0,1
    for s in t.split(title,1)[1].splitlines():
        if re.match(r'\s*n\s+f',s):
            if [int(x) for x in re.findall(r'\d+',s)]!=list(range(col+1,min(10,col+5))):
                raise ValueError('header')
            continue
        if not re.fullmatch(r'\s*\d(\s+\d{2,})+\s*',s):
            continue
        fields = s.split()
        if int(fields[0])!=n or len(rows[n-1])!=col:
            raise ValueError('row')
        rows[n-1].extend(fields[1:])
        if n=={0:9,4:6,8:3}[col]:
            if col==8:
                break
            n,col = 1,col+4
        else:
            n+=1
    if rows != [s.split() for s in Path('printed.txt').read_text().splitlines()]:
        raise ValueError('transcription')
    print(title, 'matches printed.txt')
if __name__=='__main__':
    check('cbbf657a-186d-5efe-8c97-9960ded05d57',8,'Table 1:')
    check('68170a28-838a-58ad-8e6b-9fbd6ea8ea5d',127,'Table 7.1:')
