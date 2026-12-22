"""Run check.py on the certificate and on 14 damaged inputs, which it must reject."""
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
original = (here/"certificate.json").read_text()


def trial(checker, path, expected=None):
    result = subprocess.run([sys.executable,"-B",str(checker),str(path)],
                            capture_output=True, text=True)
    if expected is None:
        if result.returncode or "PASS" not in result.stdout:
            raise RuntimeError(result.stderr or result.stdout)
    elif not result.returncode or "ValueError: "+expected not in result.stderr:
        raise RuntimeError("expected rejection for "+expected+"\n"+result.stderr)


with TemporaryDirectory() as tmp:
    cert = Path(tmp)/"candidate.json"
    checker = here/"check.py"
    cert.write_text(original)
    trial(checker,cert)
    tests = [
        (("unit","A",1,2),13,"inlet or balance"),
        (("unit","A",3,3),0,"terminal gaps"),
        (("unit","A",2,5),7,"Eq. 18"),
        (("unit","A",2,6),"9/2","duty derivative"),
        (("unit","A",3,7),31,"cumulative"),
        (("unit","scores",0),24,"equality"),
        (("unit","heatDerivatives",0),"31/2","heat"),
        (("unit","costSlope"),"-7/2","cost slope"),
        (("unit","costSlope"),7,"cost slope"),
        (("constantHot","A",0,2),8,"inlet or balance"),
        (("constantHot","costSlope"),0,"cost slope"),
        (("tableB6","stationary"),["0.71411947","0.71411948"],"endpoint signs"),
        (("tableB6","equal"),["0.71520000","0.71520001"],"endpoint signs"),
    ]
    for keys,value,reason in tests:
        data = json.loads(original)
        cursor = data
        for key in keys[:-1]:
            cursor = cursor[key]
        cursor[keys[-1]] = value
        cert.write_text(json.dumps(data))
        trial(checker, cert, reason)
        print("rejected", keys, value)
    # Fault injection for the independent polynomial transcription check.
    cert.write_text(original)
    wrong = Path(tmp)/"damaged.py"
    wrong.write_text(checker.read_text().replace("+y**3*h","-y**3*h"))
    trial(wrong,cert,"A.12 numerator")
    print("rejected sign error in expanded A.12")
    print("PASS")
