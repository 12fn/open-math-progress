"""Cache public problem titles and filing evidence with a shared request limit."""

import json
import time
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen


def save(path, data):
    pending = path.with_suffix(".tmp")
    pending.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    pending.replace(path)


def lookup(ids, candidates, state, offline=False):
    cache = state / "titles.json"
    evidence = state / "filings.json"
    result = json.loads(cache.read_text()) if cache.exists() else {}
    filings = json.loads(evidence.read_text()) if evidence.exists() else {}
    if offline:
        return result, filings
    failures = 0
    last_request = 0
    missing = candidates - filings.keys()
    for problem in sorted(missing) + sorted(ids - result.keys() - missing):
        time.sleep(max(0, last_request + 3 - time.monotonic()))
        last_request = time.monotonic()
        request = Request(
            "https://lefttosolve.com/api/problems/" + quote(problem, safe=""),
            headers={"User-Agent": "Left-to-Solve-progress-index/1.0"},
        )
        try:
            with urlopen(request, timeout=12) as response:
                data = json.load(response)
            result[problem] = data.get("title")
            solution = data.get("solution") or {}
            pending = data.get("proofPending") or data.get("pending") or data.get("proof_pending")
            status = data.get("status") or solution.get("status")
            if pending or status in ("pending", "proof_pending"):
                status = "pending"
            elif solution or status == "solved":
                status = "solved"
            filings[problem] = dict(status=status, handle=solution.get("handle"),
                                    date=solution.get("created_at"), link=solution.get("pr_url"))
            failures = 0
        except HTTPError as error:
            if error.code in (404, 410):
                result[problem] = None
                filings[problem] = {}
                failures = 0
            else:
                failures += 1
                if error.code == 429:
                    print("Site lookup paused after rate limiting.", flush=True)
                    break
        except (URLError, OSError, ValueError):
            failures += 1
        if problem in filings:
            save(cache, result)
            save(evidence, filings)
        if failures >= 5:
            print("Site lookup paused after five consecutive request failures.", flush=True)
            break
    return result, filings
