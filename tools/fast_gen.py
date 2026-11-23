"""One-shot provenance script: copies NesMario/{Machine,Ppu,Cpu,Nes}.lean into
NesMario/Fast/Model.lean and rewrites the module/namespace headers. DO NOT RE-RUN:
NesMario/Fast/Model.lean is now hand-optimised (see notes/34-fast-model.md) and running
this would discard those changes. Kept only to document where the copy came from."""
import re, io, sys
parts = []
for f in ['Machine','Ppu','Cpu','Nes']:
    src = open(f'NesMario/{f}.lean', encoding='utf-8').read()
    # drop the import lines and module docstring header
    src = re.sub(r'^import NesMario\.\w+\n', '', src, flags=re.M)
    src = src.replace('namespace NesMario\n', 'namespace NesMario.Fast\n', 1)
    src = re.sub(r'^end NesMario$', 'end NesMario.Fast', src, flags=re.M)
    parts.append(f'/-! ## from NesMario/{f}.lean -/\n' + src)
head = '''/-!
# Fast Lean model of the NES (T2) -- snapshot copy of `NesMario/{Machine,Ppu,Cpu,Nes}.lean`

This file starts as a mechanical copy of the cycle-exact model (see `tools/fast_gen.py`, which
regenerates it from the originals); the optimizations applied on top are documented in
`notes/34-fast-model.md`. The cycle-exact model remains the specification.
-/
import NesMario.Machine
namespace NesMario.Fast

'''
open('NesMario/Fast/Model.lean','w',encoding='utf-8').write(head + '\n\n'.join(parts) + '\n')
print('ok')
