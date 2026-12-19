"""Run the unmodified copy with a relative clock for every line."""
import datetime, subprocess, time
print(datetime.datetime.now(datetime.timezone.utc).isoformat(),flush=True)
t=time.monotonic()
with subprocess.Popen(['/usr/bin/time','-v','bash','verify.sh','4'], cwd='replay',
                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as proc:
    for line in proc.stdout:
        print(f"{time.monotonic()-t:10.3f}  {line}",end='',flush=True)
print(f"status {proc.returncode}",flush=True)
raise SystemExit(proc.returncode)
