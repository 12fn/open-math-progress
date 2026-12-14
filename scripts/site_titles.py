"""Fetch and cache the public title field, at most once every three seconds."""

import json
import time
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen


def titles(ids, cache):
    result = json.loads(cache.read_text()) if cache.exists() else {}
    failures = 0
    last_request = 0
    for problem in sorted(ids - result.keys()):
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
            failures = 0
        except HTTPError as error:
            if error.code in (404, 410):
                result[problem] = None
                failures = 0
            else:
                failures += 1
                if error.code == 429:
                    print("Title lookup paused after rate limiting.", flush=True)
                    break
        except (URLError, OSError, ValueError):
            failures += 1
        if problem in result:
            pending = cache.with_suffix(".tmp")
            pending.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
            pending.replace(cache)
        if failures >= 5:
            print("Title lookup paused after five consecutive request failures.", flush=True)
            break
    return result
