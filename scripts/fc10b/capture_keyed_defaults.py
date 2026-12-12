"""The FC10b `keyed defaults` forcing capture of 2026-12-12, the worked example of a batch generator.

An Enumeration index K whose `sValue` is A sits in a fixed N (FDRoot) or a repeatable R of capacity two (FDRep) beside a
required String Z the rules report on, and computations copy K (FDComp); each document runs under each relevant set.
Rerunning it reproduces the committed `evidence/kernel-31.3.1/captures/fc10b-keyed-defaults-2026-12-12` models and requests:

    python3 -I scripts/fc10b/capture_keyed_defaults.py <scratch-dir>
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from capture_models import C, F, G, R, STR, at, enum, model, p, rows, write  # noqa: E402

OUT = sys.argv[1]
K = enum(['A', 'B'], default='A')


def Gi(gid, name, rep, elements): return G(gid, name, rep, elements, index='K')
def Rz(name, cond): return R('/P', name, f'FieldFilled(Z) And {cond}', '../Z')


Z = F('/P', 'Z', STR, required=True)

m = model('FDRoot', [G('/P', 'P', 1, [Z, Gi('/P/N', 'N', 1, [F('/P/N', 'K', K), F('/P/N', 'V', STR)]),
    Rz('rE', 'FieldNotFilled(N/K)'), Rz('rF', 'FieldFilled(N/K)')])])
sets = {'z': p('/P/Z'), 'k': p('/P/Z', '/P/N/K'), 'kv': p('/P/Z', '/P/N/K', '/P/N/V'), 'n': p('/P/Z', '/P/N'),
        'v': p('/P/Z', '/P/N/V'), 'root': p('/P')}
docs = {'vOnly': {'Z': 'z', 'N': {'V': 'v'}}, 'kA': {'Z': 'z', 'N': {'K': 'A', 'V': 'v'}}, 'kB': {'Z': 'z', 'N': {'K': 'B'}},
        'none': {'Z': 'z'}, 'zE': {'N': {'V': 'v'}}}
write(OUT, 'FDRoot', m, rows(docs, sets))

m = model('FDRep', [G('/P', 'P', 1, [Z, Gi('/P/R', 'R', 2, [F('/P/R', 'K', K), F('/P/R', 'V', STR)]),
    Rz('rAny', 'AtLeastOneFieldFilled(R*/K)'), Rz('rNone', 'NoFieldFilled(R*/K)')])])
sets = {'z': p('/P/Z'), 'k': p('/P/Z', '/P/R/K'), 'kv': p('/P/Z', '/P/R/K', '/P/R/V'), 'r': p('/P/Z', '/P/R'),
        'k1': p('/P/Z') + [at('/P/R/K', 1)], 'k1v1': p('/P/Z') + [at('/P/R/K', 1), at('/P/R/V', 1)],
        'k1v2': p('/P/Z') + [at('/P/R/K', 1), at('/P/R/V', 2)], 'k12': p('/P/Z') + [at('/P/R/K', 1), at('/P/R/K', 2)],
        'root': p('/P')}
docs = {'one': {'Z': 'z', 'R': [{'V': 'v'}]}, 'two': {'Z': 'z', 'R': [{'V': 'v'}, {'V': 'w'}]},
        'oneA': {'Z': 'z', 'R': [{'K': 'A', 'V': 'v'}]}, 'none': {'Z': 'z'}, 'zE': {'R': [{'V': 'v'}]}}
write(OUT, 'FDRep', m, rows(docs, sets))

m = model('FDComp', [G('/P', 'P', 1, [Z, F('/P', 'T', STR), Gi('/P/N', 'N', 1, [F('/P/N', 'K', K), F('/P/N', 'V', STR)]),
    Gi('/P/R', 'R', 2, [F('/P/R', 'K', K), F('/P/R', 'V', STR), F('/P/R', 'Echo', STR), C('/P/R', 'REcho', '../Echo', '[K]')]),
    C('/P', 'TComp', '../T', '[N/K]')])])
sets = {'z': p('/P/Z'), 't': p('/P/Z', '/P/T'), 'tk': p('/P/Z', '/P/T', '/P/N/K'), 'tkv': p('/P/Z', '/P/T', '/P/N/K', '/P/N/V'),
        'tn': p('/P/Z', '/P/T', '/P/N'), 'e': p('/P/Z', '/P/R/Echo'), 'ek': p('/P/Z', '/P/R/Echo', '/P/R/K'),
        'ekv': p('/P/Z', '/P/R/Echo', '/P/R/K', '/P/R/V'), 'r': p('/P/Z', '/P/R'), 'root': p('/P')}
docs = {'vOnly': {'Z': 'z', 'N': {'V': 'v'}, 'R': [{'V': 'v'}]},
        'echoA': {'Z': 'z', 'T': 'A', 'N': {'V': 'v'}, 'R': [{'V': 'v', 'Echo': 'A'}]},
        'echoB': {'Z': 'z', 'T': 'B', 'N': {'V': 'v'}, 'R': [{'V': 'v', 'Echo': 'B'}]},
        'kB': {'Z': 'z', 'T': 'B', 'N': {'K': 'B', 'V': 'v'}, 'R': [{'K': 'B', 'V': 'v', 'Echo': 'B'}]},
        'kBwrong': {'Z': 'z', 'T': 'A', 'N': {'K': 'B', 'V': 'v'}, 'R': [{'K': 'B', 'V': 'v', 'Echo': 'A'}]}}
write(OUT, 'FDComp', m, rows(docs, sets))
