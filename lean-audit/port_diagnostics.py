"""Temporary migration diagnostics. The ordinary build and audit run separately."""
import re
from pathlib import Path
from graphlib import TopologicalSorter
files = {p.stem:p for p in Path('TwinGoldFqt').glob('*.lean')}
deps={n:re.findall(r'^import TwinGoldFqt\.(\w+)',p.read_text(),re.M) for n,p in files.items()}
lines=['import Mathlib','set_option linter.all false']
for n in TopologicalSorter(deps).static_order():
    print('FILE',len(lines)+1,n)
    lines.extend('' if l.startswith(('import ','#print axioms ')) else l for l in files[n].read_text().splitlines())
Path('PortCheck.lean').write_text('\n'.join(lines)+'\n')
