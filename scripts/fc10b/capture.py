"""Run an FC10b forcing capture through the measurement checkout, then file it as redacted evidence.

    python3 -I scripts/fc10b/capture.py run <scratch-dir> [--measure DIR] [--q2 /P/Z]
    python3 -I scripts/fc10b/capture.py assemble <scratch-dir> <capture-name>

`run` takes the models and requests a batch generator wrote (see capture_models.py), checks each model with the Kernel, runs
each request through a12-dmkits' `:adapter:kernelProbe`, which observes `validateFull` and `validatePart` on both Kernel
strategies, and with `--q2` prints each model's zero-budget `generate-test-data` answer for the full call and for a partial
call holding that one path, the entry refusal a request cites. `assemble` copies models, requests and artifacts into
`evidence/kernel-31.3.1/captures/<capture-name>`, writes the model-check record and `MANIFEST.sha256`, and redacts protected
text: every message whose text is not its own code becomes `[redacted]`, as do fault-chain messages, because catalog
sentences are kernel expression (CLAUDE.md, clean-room rule). Run `scripts/check-no-kernel-prose.sh` afterwards as usual.
"""
import argparse
import glob
import hashlib
import json
import os
import shutil
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import measure  # noqa: E402


def names(src):
    return sorted(os.path.basename(f)[len('request-'):-5] for f in glob.glob(f'{src}/request-*.json'))


def run(a):
    src, m = os.path.abspath(a.dir), measure.checkout(a.measure)
    path, ident = measure.launcher(m)
    print('launcher', ident)
    for n in names(src):
        check = measure.dmtool(path, '-m', f'{src}/{n}.json', 'model', 'check', '--engine=kernel')
        json.dump(check, open(f'{src}/check-{n}.json', 'w'), indent=1)
        print('check', n, check.get('valid'), check.get('verification'))
    for n in names(src):
        with open(f'{src}/probe-{n}.log', 'w') as log:
            code = subprocess.run(['nice', '-n', '10', './gradlew', '-q', ':adapter:kernelProbe', f'-Prequest={src}/request-{n}.json',
                                   f'-Pout={src}/artifact-{n}.json'], cwd=m, stdout=log, stderr=subprocess.STDOUT, env=measure.ENV).returncode
        print('probe', n, 'exit', code)
    if a.q2:
        for n in names(src):
            full = measure.dmtool(path, '-m', f'{src}/{n}.json', 'model', 'generate-test-data', '--timeout-seconds', '0')
            part = measure.dmtool(path, '-m', f'{src}/{n}.json', 'model', 'generate-test-data', '--timeout-seconds', '0',
                                  '--relevant=' + json.dumps([a.q2]))
            show = lambda j: (j.get('label'), j.get('feature'), j.get('detail'))  # noqa: E731
            print('q2', n, 'full', show(full), f'partial {a.q2}', show(part))
    json.dump(ident, open(f'{src}/launcher.json', 'w'), indent=1)
    measure.clean(m)


def assemble(a):
    src = os.path.abspath(a.dir)
    dest = os.path.join(measure.REPO, 'evidence', 'kernel-31.3.1', 'captures', a.name)
    os.makedirs(dest, exist_ok=False)
    ident = json.load(open(f'{src}/launcher.json'))
    if ident['state'] != 'CLEAN':
        raise SystemExit(f'launcher was built from a {ident["state"]} source')
    checks = []
    for n in names(src):
        check = json.load(open(f'{src}/check-{n}.json'))
        if check.get('valid') is not True:
            raise SystemExit(f'{n}: the Kernel refused the model: {check.get("summary")}')
        checks.append({'model': f'{n}.json', 'valid': True, 'codes': [d.get('code') for d in check.get('diagnostics', [])],
                       'verification': check['verification']})
        for f in (f'{n}.json', f'request-{n}.json', f'artifact-{n}.json'):
            shutil.copy(f'{src}/{f}', f'{dest}/{f}')
        art_path = f'{dest}/artifact-{n}.json'
        art = json.load(open(art_path))
        for row in art['rows']:
            for e in row['engines']:
                for ch in ('messages', 'partialMessages'):
                    for msg in e.get(ch, []):
                        if msg.get('message') != msg['code']:
                            msg['message'] = '[redacted]'
                for k in ('fault', 'partialFault'):
                    for c in e.get(k, {}).get('chain', []):
                        c['message'] = '[redacted]'
        with open(art_path, 'w') as out:
            json.dump(art, out, indent=2, ensure_ascii=False)
            out.write('\n')
    record = {'producer': {'command': 'dmtool model check --engine=kernel',
                           'source': {'revision': ident['revision'], 'state': ident['state']}, 'dmtool': ident['dmtool'],
                           'kernelBuilt': ident['kernelBuilt'], 'kernelRuntime': ident['kernelRuntime']}, 'checks': checks}
    with open(f'{dest}/model-check.json', 'w') as out:
        json.dump(record, out, indent=1)
        out.write('\n')
    with open(f'{dest}/MANIFEST.sha256', 'w') as manifest:
        for f in sorted(os.listdir(dest)):
            if f != 'MANIFEST.sha256':
                manifest.write(hashlib.sha256(open(f'{dest}/{f}', 'rb').read()).hexdigest() + '  ' + f + '\n')
    print(dest, len(checks), 'models')


ap = argparse.ArgumentParser()
sub = ap.add_subparsers(dest='cmd', required=True)
r = sub.add_parser('run')
r.add_argument('dir')
r.add_argument('--measure')
r.add_argument('--q2', help='one path for the partial entry call, such as /P/Z')
s = sub.add_parser('assemble')
s.add_argument('dir')
s.add_argument('name', help='capture directory name, such as fc10b-keyed-defaults-2026-12-12')
args = ap.parse_args()
run(args) if args.cmd == 'run' else assemble(args)
