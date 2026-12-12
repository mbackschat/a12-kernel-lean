"""Predict a batch: rerun refused corpus calls with one construct neutralized on scratch copies of their models.

    python3 -I scripts/fc10b/neutralize.py <screen.tsv> <prediction.tsv> <work-dir> TRANSFORM [--detail PREFIX] [--paths FILE]

TRANSFORM is `enum-default` (drop every Enumeration `sValue`), `custom-string` (make every custom field type a String) or
`drop=ID[,ID...]` (remove the model elements with these ids, such as rules or computations). The calls are the screen's
refusals whose detail starts with `--detail`, or the paths listed one per line in `--paths`; copies go to `<work-dir>`,
outside the repository. Each call is rerun once with the screen's own selection, one JVM at a time.

Every batch from `custom types` to `keyed defaults` predicted its rescreen this way: a call whose outcome changes once the
construct is gone is the batch's to change, to exactly that outcome, and goes to `<prediction.tsv>` for `compare.py`.
Rerunning with constructs dropped one at a time, then all together, is also how the triage tells a candidate that needs one
construct from one that needs several. A neutralized answer is a prediction, not a measurement: the landing's rescreen
discharges it.
"""
import argparse
import csv
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import measure  # noqa: E402
from screen import read  # noqa: E402


def transform(spec):
    if spec == 'enum-default':
        def change(n):
            ft = n.get('fieldType') if isinstance(n.get('fieldType'), dict) else None
            if ft and ft.get('type') == 'EnumerationType':
                ft['EnumerationType'].pop('sValue', None)
    elif spec == 'custom-string':
        def change(n):
            ft = n.get('fieldType') if isinstance(n.get('fieldType'), dict) else None
            if ft and ft.get('type') == 'CustomFieldType':
                n['fieldType'] = {'type': 'StringType', 'StringType': {}}
    elif spec.startswith('drop='):
        ids = set(spec[len('drop='):].split(','))

        def change(n):
            g = n.get('Group') if n.get('type') == 'Group' else None
            if g:
                g['elements'] = [e for e in g.get('elements', []) if e.get('id') not in ids]
    else:
        raise SystemExit(f'unknown transform {spec}')

    def walk(n):
        if isinstance(n, dict):
            change(n)
            for v in n.values():
                walk(v)
        elif isinstance(n, list):
            for v in n:
                walk(v)
    return walk


ap = argparse.ArgumentParser()
ap.add_argument('screen')
ap.add_argument('prediction')
ap.add_argument('work')
ap.add_argument('transform')
ap.add_argument('--detail', help='select refusals whose detail starts with this, such as "field "')
ap.add_argument('--paths', help='a file of corpus paths, one per line')
ap.add_argument('--measure')
a = ap.parse_args()
if os.path.abspath(a.work).startswith(measure.REPO + os.sep):
    raise SystemExit('the work directory must lie outside the repository')
screen = read(a.screen)
if a.paths:
    calls = [line.strip() for line in open(a.paths) if line.strip()]
else:
    calls = [p for p, r in screen.items() if r['label'] != 'timeout' and r['detail'].startswith(a.detail or '')]
change = transform(a.transform)
os.makedirs(a.work, exist_ok=True)
path, ident = measure.launcher(measure.checkout(a.measure))
print('launcher', ident, 'calls', len(calls))
moved = 0
with open(a.prediction, 'w', newline='') as f:
    w = csv.writer(f, delimiter='\t', lineterminator='\n')
    w.writerow(['path', 'label', 'feature', 'detail'])
    for p in calls:
        m = json.load(open(os.path.join(measure.REPO, p)))
        change(m['content'])
        copy = os.path.join(a.work, p.replace('/', '__'))
        json.dump(m, open(copy, 'w'))
        j = measure.dmtool(path, '-m', copy, 'model', 'generate-test-data', '--relevant=' + json.dumps([screen[p]['selection']]),
                           '--timeout-seconds', '0')
        after = ['-' if j.get(k) is None else str(j.get(k)) for k in ('label', 'feature', 'detail')]
        before = [screen[p][k] for k in ('label', 'feature', 'detail')]
        print(p, before, '->', after)
        if after != before:
            w.writerow([p, *after])
            moved += 1
            f.flush()
print('changed', moved, 'of', len(calls))
measure.clean(measure.checkout(a.measure))
