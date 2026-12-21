# Publication notes

This copy was edited for publication only (machine-specific paths made relative or configurable). Replacement texts used:

- `OG = os.environ.get('PNP_WORK', os.path.abspath('pnp_work'))`
- `LEANCQ = os.environ.get('LEAN_CHECK') or next((p for p in (os.path.join(HERE, 'lib', 'lean_check.sh'), os.path.join(HERE, 'lean_check.sh')) if os.path.exists(p)), 'lean_check.sh')`
- `f'{os.environ.get("OG_HOME", "/nonexistent")}/`
- `$OG_HOME/`
- `sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]`
- `import taskrules as cd_auto  # depth / char limit / fan-out from the task folder`
- `inc=(sp.load_npz(INC) if os.path.exists(INC) else _inc750(bl)).tocsc(),`
- `METHOD = os.environ.get('CX_METHOD', 'highs-ipm'); _inc750 = lambda bl: sp.csr_matrix(((np.array([p for p, l in bl], dtype=np.int64)[:, None] >> np.arange(25) & 1).astype(np.int8)[:, :, None] * (np.array([l for p, l in bl], dtype=np.int64)[:, None] >> np.arange(30) & 1).astype(np.int8)[:, None, :]).reshape(len(bl), 750)).astype(np.int32)`
- `sys.path[:0] = [os.path.join(HERE, 'lib'), HERE]`
- `'.compile.log'`
- `lib/lean_check.sh`
- `HOME_AGENT`
- `default='ag25_inst.txt'`
- `CX = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'lib')`
- `sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'), os.path.dirname(os.path.abspath(__file__))]`
