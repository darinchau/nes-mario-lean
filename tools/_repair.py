import re
p = 'callgraph.py'
s = open(p, encoding='utf-8').read()
NL = chr(10)
# repair the three prints whose "\n" escape was turned into a literal newline
s = s.replace("print(f'" + NL, "print(); print(f'")
# repair the join separator
s = s.replace("'" + NL + "'.join(L)", "chr(10).join(L)")
open(p, 'w', encoding='utf-8', newline='').write(s)
print('repaired; remaining literal-newline prints:', s.count("print(f'" + NL))
