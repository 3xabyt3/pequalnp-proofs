"""sweep.py a b: python simulation of the Lean search for indices a..b-1 (one line per index)."""
import sys, os, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sim3 import run
a,b=int(sys.argv[1]),int(sys.argv[2])
for n in range(a,b):
    t=time.time(); res,st=run(n,'needs')
    print(f"n={n} feasible={'yes' if res else 'no'} nodes={st['nodes']} leaves={st['leaves']} rowchecks={st['rowchecks']} t={time.time()-t:.2f}", flush=True)
