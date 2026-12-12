"""Rescreen FC10b's corpus: one zero-budget partial `generate-test-data` call per denominator model, one JVM at a time.

    python3 -I scripts/fc10b/screen.py <out.tsv> [--measure DIR] [--denominator TSV]

The denominator, `corpus-screen.tsv` beside this script, holds the 2,404 retained capture models FC12's 2026-12-08 full-call
screen admitted (docs/sources/inbound-test-data-generator.md#src-fc10b-corpus-screen), each with its relevant selection: the
model's first field as an instance path, every repeatable segment starred, and its outcome at the last accepted profile. The
selection is recomputed from the model here and must match. `--timeout-seconds 0` decides admission without running Z3, so
`timeout` means the call reached search, the screen's "answers". Resumable: rows already in `<out.tsv>` are skipped, so an
interrupted screen continues where it stopped. Compare the result with `compare.py`.
"""
import argparse
import csv
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import measure  # noqa: E402

HEADER = ['path', 'selection', 'label', 'feature', 'detail', 'profile']


def first_field(content):
    def walk(n, inst):
        if isinstance(n, dict):
            t = n.get('type')
            if t == 'Field' and 'id' in n:
                return inst + '/' + n['name']
            if t == 'Group' and 'id' in n:
                g = n.get('Group') or {}
                seg = inst + '/' + n['name'] + ('[*]' if (g.get('repeatability') or 1) > 1 else '')
                for e in g.get('elements', []):
                    f = walk(e, seg)
                    if f:
                        return f
                return None
            for v in n.values():
                f = walk(v, inst)
                if f:
                    return f
        elif isinstance(n, list):
            for v in n:
                f = walk(v, inst)
                if f:
                    return f
    return walk(content, '')


def read(path):
    with open(path, newline='') as f:
        return {r['path']: r for r in csv.DictReader(f, delimiter='\t')}


def cell(v): return '-' if v is None else str(v)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('out')
    ap.add_argument('--measure')
    ap.add_argument('--denominator', default=os.path.join(os.path.dirname(os.path.abspath(__file__)), 'corpus-screen.tsv'))
    a = ap.parse_args()
    denominator = read(a.denominator)
    done = read(a.out) if os.path.exists(a.out) else {}
    m = measure.checkout(a.measure)
    path, ident = measure.launcher(m)
    print('launcher', ident, 'remaining', len(denominator) - len(done))
    new = not os.path.exists(a.out)
    with open(a.out, 'a', newline='') as f:
        w = csv.writer(f, delimiter='\t', lineterminator='\n')
        if new:
            w.writerow(HEADER)
        for p, row in denominator.items():
            if p in done:
                continue
            sel = first_field(json.load(open(os.path.join(measure.REPO, p)))['content'])
            if sel != row['selection']:
                raise SystemExit(f'{p}: selection {sel} differs from the denominator\'s {row["selection"]}')
            j = measure.dmtool(path, '-m', os.path.join(measure.REPO, p), 'model', 'generate-test-data', '--relevant=' + json.dumps([sel]),
                               '--timeout-seconds', '0')
            w.writerow([p, sel, cell(j.get('label')), cell(j.get('feature')), cell(j.get('detail')),
                        cell(j.get('profile') or (j.get('generatorResult') or {}).get('profile'))])
            f.flush()
    measure.clean(m)
