"""Compare two FC10b corpus screens, and a new screen with a batch's prediction.

    python3 -I scripts/fc10b/compare.py <old.tsv> <new.tsv> [prediction.tsv]

A batch is accepted only when its landing's rescreen changes exactly the predicted calls, each to its predicted outcome,
and no call that answered before refuses now (docs/sources/inbound-test-data-generator.md, each `decisive` entry). The
prediction is `neutralize.py`'s output: path, label, feature, detail. The last line tallies the remaining refusals by
feature and the first word of their detail, the counts the PLAN's triage and each acceptance record quote.
"""
import csv
import sys
from collections import Counter


def read(path):
    with open(path, newline='') as f:
        return {r['path']: r for r in csv.DictReader(f, delimiter='\t')}


def outcome(r): return (r['label'], r['feature'], r['detail'])
def answers(r): return r['label'] == 'timeout'


old, new = read(sys.argv[1]), read(sys.argv[2])
pred = {p: outcome(r) for p, r in read(sys.argv[3]).items()} if len(sys.argv) > 3 else {}
if set(old) != set(new):
    raise SystemExit(f'the screens hold different calls: {len(set(old) ^ set(new))} differ')
print('answer', sum(map(answers, old.values())), '->', sum(map(answers, new.values())), 'of', len(new))
changed = {p for p in new if outcome(new[p]) != outcome(old[p])}
print('changed', len(changed), 'lost', sorted(p for p in new if answers(old[p]) and not answers(new[p])))
if pred:
    print('predicted', len(pred), 'missing from the screen', sorted(set(pred) - set(new)))
    for p in sorted(pred):
        if p in new and outcome(new[p]) != pred[p]:
            print('  predicted', p, pred[p], 'got', outcome(new[p]))
    for p in sorted(changed - set(pred)):
        print('  unpredicted', p, outcome(old[p]), '->', outcome(new[p]))
print('profiles', Counter(r['profile'] for r in new.values()))
tally = Counter((r['feature'], r['detail'].split(' ')[0] if r['detail'] != '-' else '') for r in new.values() if not answers(r))
print('refusals', sum(tally.values()), tally.most_common())
