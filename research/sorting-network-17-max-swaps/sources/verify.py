"""Optional online provenance check. Read the paper, bundle and public table."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile

here = Path(__file__).resolve().parent


def fetch(url, digest=None):
    data = urlopen(url, timeout=60).read()
    actual = sha256(data).hexdigest()
    print(actual, url)
    if digest and digest != actual:
        raise ValueError("source digest mismatch")
    return data


def rows(data):
    lines = data.decode().splitlines()
    summary, = (line for line in lines if 'href="#N17L71D12"' in line)
    block = data.decode().split('<tr id="N17L71D12">')[1].split("</tr>")[0]
    return summary + '\n<tr id="N17L71D12">' + block + '</tr>\n'


if __name__ == "__main__":
    base = "https://ndownloader.figshare.com/files/"
    fetch(base + "72524062", "fd91db6d78efb640d3386a6e6ac4a71d5fc76c05010431e3de49601306232117")
    bundle = fetch(base + "72524065", "e895831970eb118e43387f29ce7c957bf76418f4df3f8173120cc95a909d6959")
    name = "Sort_LS_17_71_12.json"
    if ZipFile(BytesIO(bundle)).read("sorting_networks/" + name) != (here / name).read_bytes():
        raise ValueError("Figshare network does not match")
    table = fetch("https://bertdobbelaere.github.io/sorting_networks_avgswaps.html")
    if rows(table) != (here / "row.html").read_text():
        raise ValueError("live table rows changed, compare with pinned excerpt")
    print("Exact match for Figshare JSON and both HTML rows")
