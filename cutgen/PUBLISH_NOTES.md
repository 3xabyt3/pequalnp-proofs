# Publication notes

This copy was edited for publication only (machine-specific paths made relative or configurable). Replacement texts used:

- `OGR = os.environ.get('PNP_WORK', os.path.abspath('.'))`
- `LEANC = os.environ.get('LEAN_COMPILE', os.path.join(HERE, 'lib', 'lean_compile.sh'))`
- `TASKROOTS = [os.environ.get('OG_HOME', '/nonexistent') + '/tasks/pnp'] + sorted(glob.glob(os.environ.get('OG_HOME', '/nonexistent') + '/agents/*/tasks/pnp'))`
- `env = dict(os.environ)`
- `os.environ.get('SCREENWIT', 'screenwit.py')`
- `split_*`
