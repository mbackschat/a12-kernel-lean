"""Write an FC10b lock module from a filed capture: Lean's partial and full validation against every captured Kernel row.

    python3 -I scripts/fc10b/make-lock.py <capture-name> <Module> <title> <doc-file> [model ...]

`<Module>` is the module's name below `A12Kernel.Reference.Dm`, such as `PartialKeyedDefaultLocks`; register it in
`A12Kernel/Reference/Locks.lean` by hand. The doc file holds the module doc's body, the controls table a reader needs, with
`@D@` standing for the capture's repository path. The models default to every model the capture's model-check record lists.

The lock asserts three things over `lock-template.lean.in`: the rows Lean accepts under the partial call are exactly the rows
both Kernel strategies accept with no partial message; full validation agrees with `sampleAcceptance`; every partial rule
message, pointers included, and every generated finding agrees with the Kernel's. The accepted-row list is computed from the
artifacts here, so a disagreement surfaces as a failing `native_decide`, never as a silently adjusted expectation.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
capture, module, title, doc_file, *names = sys.argv[1:]
D = f'evidence/kernel-31.3.1/captures/{capture}'
if not names:
    names = [c['model'][:-5] for c in json.load(open(f'{REPO}/{D}/model-check.json'))['checks']]


def accepted(n):
    art = json.load(open(f'{REPO}/{D}/artifact-{n}.json'))
    return [r['name'] for r in art['rows'] if r['enginesAgree'] and not r['engines'][0]['partialMessages']]


def wrap(xs):
    out, line = [], '['
    for i, x in enumerate(xs):
        piece = '"' + x + '"' + (', ' if i < len(xs) - 1 else ']')
        if len(line) + len(piece) > 104:
            out.append(line.rstrip())
            line = '      '
        line += piece
    out.append(line)
    return '\n'.join(out)


entries = ',\n'.join(f'''  ("{n}",
    {{ model := include_str "../../../{D}/{n}.json"
      request := include_str "../../../{D}/request-{n}.json"
      artifact := include_str "../../../{D}/artifact-{n}.json" }})''' for n in names)
rows = ',\n'.join(f'    ("{n}", {wrap(accepted(n))})' for n in names)
doc = open(doc_file).read().rstrip('\n')
text = open(f'{HERE}/lock-template.lean.in').read()
for key, value in (('@TITLE@', title), ('@DOC@', doc), ('@NAMESPACE@', f'A12Kernel.Dm.{module}'), ('@ENTRIES@', entries),
                   ('@ROWS@', rows), ('@D@', D)):
    text = text.replace(key, value)
out = f'{REPO}/A12Kernel/Reference/Dm/{module}.lean'
open(out, 'w').write(text)
print(out, [(n, len(accepted(n))) for n in names])
