"""One local QA turn strictly between controller turns. Never signal a proof process."""
from pathlib import Path
import os,subprocess,signal,fcntl,sys
k=Path(os.environ['K'])
pid=int(sys.argv[1])
cmd=subprocess.check_output(['ps','-p',str(pid),'-o','command='],text=True)
assert "python3 -B -S -u notes/chord/split-kernel/full/driver.py build/kernel-run --turn " in cmd
assert (k/'driver.lock').is_file()
os.kill(pid,signal.SIGSTOP)
try:
    with (k/'driver.lock').open('a+') as f:
        fcntl.flock(f,fcntl.LOCK_EX)
    print('turn finished, requesting QA',flush=True)
    file=k/'logs'/(sys.argv[2]+'.log')
    with file.open('x') as stream:
        r=subprocess.run([sys.executable,'-B','-S',os.environ['T'],'idle-split-qa','--','bash',os.environ['D']+'/local.sh','bash',k/(sys.argv[2]+'.sh')],stdout=stream,stderr=subprocess.STDOUT)
    print(file.read_text()[-1500:])
    sys.exit(r.returncode)
finally:os.kill(pid,signal.SIGCONT)
