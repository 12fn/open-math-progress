"""Optional provenance check. Reads two public tables in memory. No downloads saved."""
import json
import csv
import io
import re
import sys
import urllib.request
import zipfile

LINK = ('https://knotinfo.org/linkinfo/results.php?searchmode=singleknot&'
        'desktopmode=0&mobilemode=0&submittype=singleknot&singleknot=L11a496%7B0%2C0%7D')
ATLAS = 'https://katlas.org/wiki/L11a496'
DATA = ('https://github.com/andras-juhasz/slice-genus-unknotting-rl/'
        'releases/download/v1.0-preprint/Supporting_data_v1.0-preprint.zip')

def check_release():
    with urllib.request.urlopen(DATA, timeout=90) as r:
        data = io.BytesIO(r.read())
    folder = 'Supporting_data/Section_5_New_bounds/5.2_Links_up_to_11_crossings__Tables_13-15/'
    with zipfile.ZipFile(data) as z:
        for f,expected in [('links_after_theoretical_bounds.csv','[3;5]'),
                           ('links_final_with_band_paths.csv','[3;4]')]:
            with z.open(folder+f) as raw:
                reader = csv.DictReader(io.TextIOWrapper(raw,encoding='utf-8'))
                rows = [r for r in reader if r['Name']=='L11a496{0,0}']
            if len(rows)!=1 or rows[0]['Unknotting Number']!=expected:
                sys.exit('release row mismatch')
            print(f, rows[0]['Name'], expected, rows[0]['Unknotting Number_upper_bound_source'])

def read(url):
    with urllib.request.urlopen(url,timeout=30) as r:
        return r.read().decode('utf-8',errors='replace')

def transcriptions():
    t = read(LINK)
    if 'Invariants of L11a496{0,0}' not in t:
        sys.exit('unexpected LinkInfo response')
    def cell(field):
        raw = re.search(r'<td>'+field+r':</td>\s*<td>([^<]+)</td>',t)
        if not raw:
            sys.exit('LinkInfo field unavailable: '+field)
        return raw[1].strip()
    print('Current LinkInfo unlinking_number:',cell('unlinking_number'))
    pd1 = json.loads(cell('pd_notation_vector').replace('{','[').replace('}',']'))
    table = read(ATLAS).split('Planar diagram presentation',1)[-1].split('</tr>',1)[0]
    rows = re.findall(r'X<sub>([\d,]+)</sub>',table)
    pd2 = [list(map(int,row.split(',') if ',' in row else row)) for row in rows]
    return pd1,pd2

def matches(data,left,right):
    return (data['name']=='L11a496{0,0}' and len(left)==11 and
            data['pd']==left==right)

if __name__=='__main__':
    left,right = transcriptions()
    with open('certificate.json') as f:
        c = json.load(f)
    if not matches(c,left,right):
        sys.exit('source changed, unavailable, or transcription error')
    c['pd'][0][0] += 1
    if matches(c,left,right):
        sys.exit('corruption survived')
    print('PASS: both source PDs agree with the certificate, altered edge rejected')
    if '--release' in sys.argv:
        check_release()
