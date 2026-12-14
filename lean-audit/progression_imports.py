"""Source import inventory only. Pass stacks/LeanEval/Chowla at LeanEval-solutions
88fe48fb09ede5083add0877f1b2247f68c7a5dd as the sole argument.
"""
from collections import Counter
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
seen, boundary = set(), set()
imports = re.compile(r'^(?:(?:public|meta|all) )*import (?:all )?([\w.]+)', re.M)


def visit(module):
    if not module.startswith('LeanEval.Chowla.'):
        boundary.add(module)
        return
    if module in seen:
        return
    seen.add(module)
    path = root.joinpath(*module.split('.')[2:]).with_suffix('.lean')
    for dep in imports.findall(path.read_text(encoding='utf-8')):
        visit(dep)


for name in ('PrimeProgressionBound', 'ReciprocalCancellation', 'ShortInterval.Statement'):
    visit('LeanEval.Chowla.ChowlaDraft.' + name)
    print(f'After {name}, {len(seen)} distinct Chowla modules')
print('Boundary imports by library', dict(sorted(Counter(d.split('.')[0] for d in boundary).items())))
