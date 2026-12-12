"""The measurement checkout and its dmtool launcher, shared by FC10b's screen and capture tooling.

The checkout is the owner-authorized read-only a12-dmkits clone at `../a12-rulekit-measure`, pinned as
docs/sources/cross-layer-routes.md#src-measurement-checkout-route records; its own `scripts/prepare-dmtool-source.sh` builds or
reuses the launcher for its exact clean HEAD. Every call runs one JVM at a time on one core under `nice -n 10`, the owner's
CPU rule of 2026-12-11, so a 2,404-call screen takes about 70 minutes and leaves the machine usable.
"""
import json
import os
import subprocess

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
JAVA_OPTS = '-XX:ActiveProcessorCount=1 -XX:TieredStopAtLevel=1 -XX:+UseSerialGC'
ENV = dict(os.environ, JAVA_OPTS=JAVA_OPTS)


def checkout(path=None):
    return os.path.abspath(path or os.path.join(REPO, '..', 'a12-rulekit-measure'))


def clean(measure):
    """Refuse to run beside a dirty checkout: its visible status must stay empty before and after."""
    status = subprocess.run(['git', '-C', measure, 'status', '--short'], capture_output=True, text=True, check=True).stdout
    if status.strip():
        raise SystemExit(f'measurement checkout {measure} is not clean:\n{status}')


def launcher(measure):
    """Prepare the launcher for the checkout's HEAD and return its path together with its `--version` identity."""
    clean(measure)
    out = subprocess.run(['nice', '-n', '10', './scripts/prepare-dmtool-source.sh'], cwd=measure, capture_output=True, text=True, env=ENV)
    path = out.stdout.strip().splitlines()[-1] if out.stdout.strip() else ''
    if out.returncode or not os.access(path, os.X_OK):
        raise SystemExit(f'launcher preparation failed:\n{out.stderr[-2000:]}')
    return path, identity(path)


def identity(path):
    """Parse `dmtool --version`: version, source revision and state, kernel built and runtime versions."""
    text = subprocess.run(['nice', '-n', '10', path, '--version'], capture_output=True, text=True, env=ENV).stdout.split('\n')
    version = text[0].split()[-1]
    revision, state = text[1].split(':', 1)[1].split()
    built, runtime = (x.split()[0] for x in text[2].split(':', 1)[1].split('/'))
    return {'dmtool': version, 'revision': revision, 'state': state.strip('()').upper(), 'kernelBuilt': built, 'kernelRuntime': runtime}


def dmtool(path, *args):
    """Run one dmtool call and return its parsed JSON, or a `nonjson` marker holding the output's tail."""
    q = subprocess.run(['nice', '-n', '10', path, *args], capture_output=True, text=True, env=ENV)
    try:
        return json.loads(q.stdout)
    except ValueError:
        return {'label': 'nonjson', 'feature': (q.stdout + q.stderr)[-300:].replace('\t', ' ').replace('\n', ' ')}
