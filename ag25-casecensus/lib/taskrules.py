"""taskrules.py: split limits of an OpenGoat task, read from the task folder (pack.json, split-rules.txt).

find_rules(main, tid) -> (depth or None, character limit for a child statement)
find_fanout(main, tid) -> max number of children for a split of this task
The folder of MAIN (the task's Main.lean) is searched first; set OG_HOME to your OpenGoat home directory to let the
tools also find the task folder by id under OG_HOME/agents/*/tasks/pnp/ and OG_HOME/tasks/pnp/.
"""
import glob, json, os, re

MAXF_CAP = 12                                  # absolute cap
LEVEL_FANOUT = {1: 4, 2: 4, 3: 8, 4: 12}       # children per split by task level (L2: 2 to 4 children)


def _dirs(main, tid):
    dirs = [os.path.dirname(os.path.abspath(main))]
    home = os.environ.get('OG_HOME')
    if tid and home:
        dirs += glob.glob(f'{home}/agents/*/tasks/pnp/{tid}*') + glob.glob(f'{home}/tasks/pnp/{tid}*')
    return dirs


def find_rules(main, tid):
    depth, lim = None, 2000
    for dd in _dirs(main, tid):
        if depth is None and os.path.exists(dd + '/pack.json'):
            m = re.search(r'certified cut \(depth (\d+)\)', open(dd + '/pack.json', errors='replace').read())
            if m:
                depth = int(m.group(1))
        if os.path.exists(dd + '/split-rules.txt'):
            m = re.search(r'at most (\d+) characters', open(dd + '/split-rules.txt').read())
            if m:
                lim = int(m.group(1))
    return depth, lim


def find_fanout(main, tid):
    for dd in _dirs(main, tid):
        try:
            pk = json.load(open(dd + '/pack.json'))
        except (OSError, ValueError):
            continue
        try:
            lim = LEVEL_FANOUT.get(int(pk.get('level')), 4)
        except (TypeError, ValueError):
            lim = 4
        try:
            mf = int((pk.get('split') or {}).get('max_fanout') or MAXF_CAP)
        except (TypeError, ValueError, AttributeError):
            mf = MAXF_CAP
        return max(2, min(lim, mf, MAXF_CAP))
    return 4
