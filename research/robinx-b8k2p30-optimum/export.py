"""Convert the first solution found at ten to RobinX format."""
from pathlib import Path
import xml.etree.ElementTree as X

def write(root, name):
    X.indent(root, space="    ")
    Path(name).write_text('<?xml version="1.0" encoding="UTF-8"?>\n' +
                          X.tostring(root, encoding="unicode") + '\n')

sol = X.Element("Solution")
meta = X.SubElement(sol, "MetaData")
X.SubElement(meta, "SolutionName").text = "B8K2P30_Sol10"
X.SubElement(meta, "InstanceName").text = "B8K2P30"
X.SubElement(meta, "Contributor").text = "OpenAI Codex"
X.SubElement(meta, "Date", year="2026", month="12", day="20")
X.SubElement(meta, "SolutionMethod").text = "A"
X.SubElement(meta, "ObjectiveValue", infeasibility="0", objective="10")
X.SubElement(meta, "Remarks").text = "Exact enumeration. Score and pattern approach anticipated by the supplied scout."
games = X.SubElement(sol, "Games")
for s, line in enumerate(Path('rounds.txt').read_text().splitlines()):
    for h,a in line.split():
        X.SubElement(games, "ScheduledMatch", home=h, away=a, slot=str(s))
write(sol, 'certs/B8K2P30_Sol10.xml')
