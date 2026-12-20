"""Read public prior-work pages only. Save search responses for manual review."""
import urllib.request, urllib.parse
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from sys import argv
from hashlib import sha256

queries = {
"archive": "https://api.figshare.com/v2/articles/35306311/versions",
"datacite": "https://api.datacite.org/dois/10.6084/m9.figshare.35306311.v1",
"openalex": "https://api.openalex.org/works/https://doi.org/10.6084/m9.figshare.35306311.v1",
"semanticscholar": "https://api.semanticscholar.org/graph/v1/paper/DOI:10.6084/m9.figshare.35306311.v1?fields=title,citations.title",
"sem-codish": "https://api.semanticscholar.org/graph/v1/paper/ARXIV:1505.01962?fields=title,citations.title",
"sem-paeth": "https://api.semanticscholar.org/graph/v1/paper/ARXIV:1808.05212?fields=title,citations.title",
"cites-codish": "https://api.openalex.org/works?filter=cites:W1518055973&select=id,title",
"cites-paeth": "https://api.openalex.org/works?filter=cites:W2886276615&select=id,title",
"arxiv": "https://arxiv.org/search/?query=sorting+network&searchtype=all&order=-announced_date_first&size=50",
"paeth": "https://arxiv.org/abs/1808.05212",
"codish": "https://arxiv.org/abs/1505.01962",
"aixiv": "https://aixiv.online/abs/2612.03872",
"newmean": "https://bertdobbelaere.github.io/sorting_networks_avgswaps.html",
"newmax": "https://bertdobbelaere.github.io/sorting_networks_maxswaps.html",
"gh-pr": "https://github.com/bertdobbelaere/SorterHunter/pull/26",
"gh-issues": "https://github.com/bertdobbelaere/SorterHunter/issues",
"gh-prs": "https://github.com/bertdobbelaere/SorterHunter/pulls?q=is%3Apr",
"gh-witness": "https://raw.githubusercontent.com/bertdobbelaere/SorterHunter/master/Networks/Sorters_Low_Avg_Swaps/Sort_LS_17_71_12.json",
"gh-last": "https://raw.githubusercontent.com/l4rp7/formal-conjectures-proofs/main/sorting-networks-wave3/sort-ls-17-71-12/README.md",
"gh-catalogue": "https://raw.githubusercontent.com/eli3360593302-hue/published-preprints/main/catalogue/index.csv",
"mathworld": "https://mathworld.wolfram.com/SortingNetwork.html",
}
queries.update({
"oa-paeth": "https://api.openalex.org/works/W2886276615",
"sem-paeth-match": "https://api.semanticscholar.org/graph/v1/paper/search/match?query=Non-Interfering%20Concurrent%20Exchange%20%28NICE%29%20Networks&fields=title,citations.title",
"arxiv-shlok": "https://arxiv.org/search/?query=Shlok+Bendkule&searchtype=author",
"arxiv-swap": "https://arxiv.org/search/?query=%22sorting+network%22+AND+%22swap+count%22&searchtype=all",
"arxiv-title": "https://arxiv.org/search/?query=Forty-Two+New+Certified+Extremal+Records&searchtype=title",
"zen-swaps": "https://zenodo.org/api/records?size=20&q=%22sorting%20network%22%20AND%20%22swaps%22",
"zen-avg": "https://zenodo.org/api/records?size=20&q=%22AVGSWAPS%22",
"zen-sort": "https://zenodo.org/api/records?size=20&sort=mostrecent&q=%22sorting%20networks%22",
"figswaps": "https://api.figshare.com/v2/articles?resource_doi=10.6084%2Fm9.figshare.35306311.v1",
"gh-sortforge": "https://raw.githubusercontent.com/sortforge/sortforge/HEAD/README.md",
"gh-pr24": "https://github.com/bertdobbelaere/SorterHunter/pull/24",
"gh-issue25": "https://github.com/bertdobbelaere/SorterHunter/issues/25",
"gh-armchair": "https://github.com/incrediblecrab/armchair-mathematics/tree/main/results",
"gh-results": "https://github.com/l4rp7/formal-conjectures-proofs/tree/main/sorting-networks-wave3",
"gh-sweeps": "https://raw.githubusercontent.com/incrediblecrab/armchair-mathematics/HEAD/results/arxiv-sweeps/README.md",
"gh-tools": "https://github.com/bertdobbelaere/SorterHunter",
"gh-follow": "https://raw.githubusercontent.com/l4rp7/formal-conjectures-proofs/HEAD/README.md",
})
for name,base in {
    "lts":"https://lefttosolve.com/api/problems?q=",
    "iis":"https://isitsolved.com/search?q=",
    "oeis":"https://oeis.org/search?fmt=json&q=",
    "mo":"https://mathoverflow.net/search?q=",
    "zenodo":"https://zenodo.org/api/records?size=20&q=",
    "dc":"https://api.datacite.org/dois?page%5Bsize%5D=50&query=",
    "hex":"https://hexagonmath.org/search?q=",
}.items():
    for i,q in enumerate(['sorting network','24.90392940','SorterHunter']):
        queries[name+str(i)]=base+urllib.parse.quote(q)
for repo in ['incrediblecrab/armchair-mathematics','FlareZ123/sniper','InfinitySpeed/mathematical-results','google-deepmind/formal-papers-2026','RyGuy108/conjecture-lab','vinnor/proof-ledger','LuminaBench/solved-conjectures','icyklop/ai-math-catalogue','the-omega-institute/trureturing']:
    queries[repo.split('/')[1]]="https://raw.githubusercontent.com/"+repo+"/HEAD/README.md"

def read(name):
    url = queries[name]
    try:
        with urllib.request.urlopen(url, timeout=24) as response:
            data = response.read(12000000)
            (out/name).write_bytes(data)
            desc = f"{response.status} {len(data)} {sha256(data).hexdigest()}"
    except Exception as e:
        desc = str(e)
    print(name,desc,url,flush=True)

if __name__=="__main__":
    out = Path("prior/responses")
    out.mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(read, argv[1:] or queries))
