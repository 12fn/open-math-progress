import re, time, urllib.parse, urllib.request
urls = ['https://lefttosolve.com/', 'https://isitsolved.com/posed?status=settled','https://github.com/incrediblecrab/armchair-mathematics','https://www.trureturing.org/','https://the-omega-institute.github.io/trureturing-mdbook/','https://mathoverflow.net/search?q=2609.37920']
queries=['2609.37920','A022567','"Andrews-Uncu"','"Baruah" "Sarma"','"partition pairs into distinct parts"']
for repo in ['incrediblecrab/armchair-mathematics','lefttosolve2/open-math-agents','the-omega-institute/trureturing','kolinhuang0427/open-math-results']:
    urls.extend('https://github.com/'+repo+'/issues?q='+urllib.parse.quote(q) for q in queries)
for url in urls:
    try:
        with urllib.request.urlopen(url,timeout=12) as r:
            x=r.read().decode()
        if '/issues?' in url:
            res=re.findall(r'(?i).{0,20}(?:resultCount|issueCount|[0-9]+ results|No results|[0-9]+ issues|No issues|issues found|issuesCount|no matches|totalCount|resultsCount).{0,45}',x)
        else:
            res=re.findall(r'(?i).{0,35}(?:2609\.37920|A022567|Uncu|partition pairs into distinct|Baruah).{0,50}',x)
        print(url,len(x),res[:4],flush=True)
    except Exception as e: print(url, str(e),flush=True)
    time.sleep(1)
