import search,sys
for k,r in search.rows.items():
 c=r['crosscap_number']
 which=sys.argv[1]
 if ((which=='ranges' and c.startswith('[')) or
     (which=='known' and c.isdigit() and r['meridian_length']!='Not Hyperbolic') or
     (which=='alternating' and k.startswith('13a_') and float(r['volume'])>0)):
    search.run(k)
