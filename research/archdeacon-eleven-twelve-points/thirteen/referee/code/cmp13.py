# compare a full or partial order-13 replay with the published bucket reports: raw flags, input hash, unique flags, cores, largest core, pairs, patterns, grids, hits
import csv
for w in('','wide'):
    pub={int(r['core_bucket']):r for r in csv.DictReader(open(f'../../logs/buckets13{w}.csv'))}; ok=bad=0; hits=pairs=0
    for b in range(512):
        try: v=open(f'theirs/r/hits13{w}/{b}.done').read().split()
        except FileNotFoundError: continue
        ks=['core_bucket','raw_flags','input_hash','unique_flags','cores','largest_core','pairs','patterns','grids','hits']
        same=all(v[i]==pub[b][k] for i,k in enumerate(ks)); ok+=same; bad+=not same; hits+=int(v[9]); pairs+=int(v[6])
        if not same and bad<4: print(b,v,[pub[b][k] for k in ks])
    print('13'+w,'identical',ok,'different',bad,'hits',hits,'pairs',pairs)
