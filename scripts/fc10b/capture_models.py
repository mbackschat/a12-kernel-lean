"""Builders for FC10b forcing captures: DM-JSON models and kernel-probe requests written by a batch's generator script.

FC10b, partial-validation coverage, measures each construct a partial call must decide on kernel 31.3.1 before a12-dmkits'
generator admits it (docs/DEFERRED.md, `FC10b partial extents`). Every batch from `kinds` (2026-12-09) to `keyed defaults`
(2026-12-12) re-typed these builders inside its own throwaway generator; they are kept once here so that a resumed batch
writes only its models, documents and relevant sets. `capture_keyed_defaults.py` is the worked example, and regenerates the
committed `fc10b-keyed-defaults-2026-12-12` models and requests byte for byte.

A request lists rows of one inline document under one relevant set and observes `validateFull` and `validatePart`, the
shape `capture.py run` hands to the measurement checkout's `:adapter:kernelProbe`.
"""
import json
import os

CLOCK = '2026-11-14T23:30:00.700Z'
STR = {'type': 'StringType'}
NUM0 = {'type': 'NumberType', 'NumberType': {'maxFractionalDigits': 0}}
REQUIRED = {'mode': 'absoluteOrRelativeToNextRepAncestor'}


def enum(values, default=None):
    """An Enumeration type; `default` becomes its `sValue`, the stored default an index key may take."""
    body = {'values': [{'value': v} for v in values]}
    if default is not None:
        body['sValue'] = default
    return {'type': 'EnumerationType', 'EnumerationType': body}


def F(gid, name, ft, required=False):
    """A field `name` in the group whose id is `gid`; `required` declares absolute-or-relative requiredness."""
    field = {'fieldType': ft}
    if required:
        field['requirednessConfig'] = REQUIRED
    return {'type': 'Field', 'id': f'{gid}/{name}', 'name': name, 'Field': field}


def G(gid, name, rep, elements, index=None):
    """A group of repeatability `rep` (1 is fixed), optionally nominating `index` as its index field."""
    g = {'repeatability': rep, 'elements': elements}
    if index:
        g['indexFieldName'] = index
    return {'type': 'Group', 'id': gid, 'name': name, 'Group': g}


def R(gid, name, cond, err='../V'):
    """An ERROR rule whose code and message text are both `name`, so no catalog sentence enters the capture."""
    return {'type': 'Rule', 'id': f'{gid}/{name}', 'name': name, 'Rule': {'errorEntityRelPath': err, 'errorCode': name,
            'errorCondition': cond, 'severity': 'ERROR', 'errorMessage': [{'locale': 'en_US', 'text': name}]}}


def C(gid, name, target, op):
    """A one-alternative computation writing `target`, relative to the computation element, with message text `name`."""
    return {'type': 'Computation', 'id': f'{gid}/{name}', 'name': name, 'Computation': {'computedFieldRelPath': target,
            'computationAlternatives': [{'operation': op}], 'errorMessage': [{'locale': 'en_US', 'text': name}]}}


def model(mid, roots):
    return {'header': {'id': mid + '_DM', 'modelType': 'document', 'modelVersion': '29.8.0', 'locales': [{'code': 'en_US'}],
                       'labels': [], 'annotations': [], 'modelReferences': []},
            'content': {'modelInfo': {'name': mid + '_DM', 'variant': 'cockpit', 'revision': 'Arbeitsversion', 'immutable': False},
                        'modelConfig': {'decimalSeparator': '.', 'timeZone': 'Europe/Berlin', 'conditionLanguage': {'code': 'en_US'},
                                        'fieldRefByShortNameAllowed': True},
                        'modelRoot': {'rootGroups': roots}}}


def p(*paths):
    """A relevant set of whole paths: every instance a path names, a starred one under a repeatable group."""
    return [{'path': x} for x in paths]


def at(path, *reps):
    """One instance of `path`: `reps` gives the repetition numbers below the root, padded with 1 for fixed segments."""
    return {'path': path, 'reps': [1, *reps] + [1] * (path.count('/') - 1 - len(reps))}


def rows(docs, sets, root='P'):
    """Every document under every relevant set, named `<document>-<set>`."""
    return [{'name': f'{d}-{s}', 'documentInline': {root: doc}, 'relevant': rel} for d, doc in docs.items() for s, rel in sets.items()]


def write(out, name, m, request_rows, callbacks=None):
    """Write `<name>.json` and `request-<name>.json` into `out`, the batch's scratch directory outside the repository."""
    os.makedirs(out, exist_ok=True)
    json.dump(m, open(f'{out}/{name}.json', 'w'), indent=1)
    req = {'model': f'{name}.json', 'clock': CLOCK, 'locale': 'en_US', 'observe': ['validateFull', 'validatePart'], 'rows': request_rows}
    if callbacks:
        req['customFieldTypes'] = callbacks
    json.dump(req, open(f'{out}/request-{name}.json', 'w'), indent=1)
    print(name, len(request_rows))
