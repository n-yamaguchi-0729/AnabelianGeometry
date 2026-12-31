"""Guard an interrupted main build and isolate the proof verifier."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import threading
import time
import urllib.request

REPO = 'n-yamaguchi-0729/AnabelianGeometry'
BUILD = '1bbc7e2eb63bee942ca44ea90bc42bcaf1b03497'
RUN = 52715685924
PRIOR_RUN = 52757874097
PRIOR_HEAD = '8b119d986d78fd33e05aeebe81c5dc8ffc065338'
SAVED_JOB = 163628284714
LOST_JOB = 163762581387
SAVED_CONFIG = '448c77261882b630dd87a697ad01520cd115ac6900c8687db61828e32e0cb825'
PLAN = 'e99a80024142f35b2af698d197b0cef848df0adc41e0b36f6bc454c7b79a5f1c'
V = Path('.github/scripts/publication/verification')
TEMP = Path(os.getenv('RUNNER_TEMP', '/tmp'))
OUTPUT = Path('tmp/checks')
SHARD = os.getenv('GROUP_NAME', '')
SHARDS = {f'check-{n:02}' for n in range(1, 45)}


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def get(path, raw=False):
    url = 'https://api.github.com/repos/' + REPO + '/actions/' + path
    for attempt in range(4):
        req = urllib.request.Request(url, headers={'User-Agent': 'NYLL-checkpoint'})
        req.add_unredirected_header('Authorization', 'Bearer ' + os.environ['GH_TOKEN'])
        try:
            with urllib.request.urlopen(req, timeout=90) as response:
                return response.read().decode('utf8', 'replace') if raw else json.load(response)
        except OSError:
            if attempt == 3:
                raise
            time.sleep(3 * (attempt + 1))


def plan_guard():
    p = json.loads(Path('tmp/evidence/plan.json').read_bytes())
    require(p.pop('commit') == os.environ['GITHUB_SHA'], 'Checkout mismatch')
    fingerprint = hashlib.sha256(json.dumps(p, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    require(fingerprint == PLAN, 'Inputs, entry points or scope coverage differ from the original main run')


def interrupted_parent():
    """Only this closed disk exhaustion incident may resume at the last durable checkpoint."""
    parent = get(f'runs/{PRIOR_RUN}')
    require(parent['id'] == PRIOR_RUN and parent['head_sha'] == PRIOR_HEAD
            and parent['repository']['full_name'] == parent['head_repository']['full_name'] == REPO
            and parent['head_branch'] == 'main' and parent['event'] == 'workflow_run'
            and parent['name'] == 'Continue from checkpoint'
            and parent['path'] == '.github/workflows/resume-proofs.yml'
            and parent['run_attempt'] == 4 and parent['status'] == 'completed'
            and parent['conclusion'] == 'failure', 'Previous continuation changed')
    data = get(f'runs/{PRIOR_RUN}/attempts/4/jobs?per_page=100')
    jobs = data['jobs']
    require(len(jobs) == data['total_count'] and all(
        j['run_id'] == PRIOR_RUN and j['run_attempt'] == 4 and j['head_sha'] == PRIOR_HEAD
        and j['status'] == 'completed' for j in jobs), 'Previous attempt not closed')
    builds = [j for j in jobs if j['name'] == 'verify / build']
    require(len(builds) == 1 and builds[0]['id'] == LOST_JOB and builds[0]['conclusion'] == 'failure'
            and [j['conclusion'] for j in jobs if j['name'] == 'verify / audit'] == ['success'],
            'Only the interrupted build can be recovered')
    steps = {s['name']: s['conclusion'] for s in builds[0]['steps']}
    require(steps.get('Restore only the exact interrupted build') == 'success'
            and steps.get('Refuse an empty or partial key match') == 'success'
            and steps.get('Restore previous build checkpoint') == 'skipped'
            and steps.get('Build all sources and recheck their traces') == 'failure'
            and steps.get('Keep progress after a timeout or failure') == 'success'
            and steps.get('Bundle the checked build') == 'skipped',
            'Unexpected build or archive status')
    prefix = f'nyll437-{SAVED_CONFIG}-{PRIOR_HEAD}-{PRIOR_RUN}-'
    log = get(f'jobs/{LOST_JOB}/logs', raw=True)
    markers = ['Exact saved checkpoint ' + prefix + '3 5531698342',
               'Cache restored from key: ' + prefix + '3',
               'Restored modules with traces: 18778',
               'timeout --kill-after=2m 255m lake --no-ansi --rehash --wfail build +Nyll',
               'Reused all 18778 previous objects without changes',
               'Process completed with exit code 124.',
               'zstd: error 70 : Write error : cannot write block : No space left on device',
               'Failed to save: "/usr/bin/tar"']
    cursor = 0
    for marker in markers:
        pos = log.find(marker, cursor)
        require(pos >= 0, 'Missing prior disk failure evidence: ' + marker)
        cursor = pos + len(marker)
    require('Cache saved with key:' not in log and 'Previously completed objects changed:' not in log
            and not re.search(r'(?i)(?:\berror: |out of memory|✖ \[)', log[:log.index('zstd: error 70')]),
            'Unexpected save or compilation failure')
    artifacts = get(f'runs/{PRIOR_RUN}/artifacts?per_page=100')
    require(len(artifacts['artifacts']) == artifacts['total_count']
            and not any(a['name'] == 'lean-objects' for a in artifacts['artifacts'])
            and sorted((a['name'], a['id']) for a in artifacts['artifacts']
                       if a['name'] in ('build-logs-3', 'build-logs-4')) ==
            [('build-logs-3', 18300805190), ('build-logs-4', 18315930134)],
            'Unexpected prior build artifacts')
    rows = get('caches?ref=refs%2Fheads%2Fmain&key=' + prefix)
    keys = [c['key'] for c in rows['actions_caches']]
    require(len(keys) == rows['total_count'] and keys.count(prefix + '3') == 1
            and set(keys) <= {prefix + '1', prefix + '2', prefix + '3'},
            'Unexpected saved attempt')
    return PRIOR_RUN, 3, PRIOR_HEAD


def checkpoint():
    env = os.environ
    require(env['GITHUB_REPOSITORY'] == REPO and env['GITHUB_REF'] == 'refs/heads/main',
            'Wrong repository or branch')
    run = int(env['GITHUB_RUN_ID'])
    current = env['GITHUB_SHA']
    attempt = int(env['GITHUB_RUN_ATTEMPT'])
    trigger = json.loads(Path(env['GITHUB_EVENT_PATH']).read_bytes())
    require(env['GITHUB_EVENT_NAME'] == 'workflow_dispatch' or
            (env['GITHUB_EVENT_NAME'] == 'workflow_run' and trigger['workflow_run']['id'] == RUN),
            'Invalid continuation trigger')
    started = get(f'workflows/resume-proofs.yml/runs?head_sha={current}&per_page=100')
    require(started['total_count'] == 1 and started['workflow_runs'][0]['id'] == run,
            'Another continuation exists; never restart from the beginning')
    original = get(f'runs/{RUN}')
    require(original['head_sha'] == BUILD and original['head_branch'] == 'main'
            and original['id'] == RUN and original['name'] == 'Lean'
            and original['head_repository']['full_name'] == REPO and original['event'] == 'push'
            and original['conclusion'] == 'failure' and original['run_attempt'] == 1,
            'Only the original, interrupted main run can be continued')
    oldjobs = get(f'runs/{RUN}/jobs?per_page=100')['jobs']
    require(any(j['name'] == 'verify / audit' and j['conclusion'] == 'success' for j in oldjobs)
            and any(j['name'] == 'verify / build' and j['conclusion'] == 'failure' for j in oldjobs),
            'Original audit did not pass, or original build did not fail')
    require(env['GITHUB_EVENT_NAME'] == 'workflow_dispatch' and env['CONFIG_HASH'] == SAVED_CONFIG
            and current != PRIOR_HEAD and run not in (PRIOR_RUN, RUN) and attempt >= 1,
            'Only the dedicated main continuation may restore these inputs')
    oldrun, prev, head = interrupted_parent() if attempt == 1 else (run, attempt - 1, current)
    jobs = get(f'runs/{oldrun}/attempts/{prev}/jobs?per_page=100')['jobs']
    failed = [j for j in jobs if j['name'] == 'verify / build' and j['conclusion'] == 'failure']
    require(len(failed) == 1 and failed[0]['head_sha'] == head, 'No interrupted build in this attempt')
    job = failed[0]
    require(job['run_attempt'] == prev and job['run_id'] == oldrun and job['status'] == 'completed'
            and (attempt > 1 or job['id'] == SAVED_JOB), 'Wrong saved attempt')
    steps = {s['name']: s['conclusion'] for s in job['steps']}
    require(steps.get('Build all sources and recheck their traces') == 'failure'
            and steps.get('Keep progress after a timeout or failure') == 'success',
            'Missing checkpoint, or sources are already complete')
    key = f"nyll437-{env['CONFIG_HASH']}-{head}-{oldrun}-{prev}"
    require(re.fullmatch('nyll437-[0-9a-f]{64}-[0-9a-f]{40}-[0-9]+-[0-9]+', key), 'Invalid key')
    log = get(f"jobs/{job['id']}/logs", raw=True)
    require('Process completed with exit code 124.' in log and ('Cache saved with key: ' + key) in log
            and not re.search(r'(?i)(?:\berror: |no space left|out of memory|failed to save|✖ \[)', log),
            'Not a clean time limit with saved progress')
    counts = re.findall(r'Restored modules with traces: ([1-9]\d*)', log)
    require(len(counts) == 1 and f'Reused all {counts[0]} previous objects without changes' in log
            and 'timeout --kill-after=2m 255m lake --no-ansi --rehash --wfail build +Nyll' in log
            and re.search(r'Cache saved with key: ' + re.escape(key) + r'\s*$', log, re.MULTILINE),
            'Incomplete reuse evidence or wrong saved key')
    rows = get('caches?ref=refs%2Fheads%2Fmain&key=' + key)['actions_caches']
    matches = [c for c in rows if c['key'] == key and c['ref'] == 'refs/heads/main' and c['size_in_bytes'] > 0]
    require(len(matches) == 1, 'Exact checkpoint missing or evicted')
    if attempt == 1:
        require(matches[0]['id'] == 13010583778 and matches[0]['size_in_bytes'] == 5531698342
                and 'Reused all 15352 previous objects without changes' in log,
                'Unexpected original checkpoint or previous objects changed')
    print('Exact saved checkpoint', key, matches[0]['size_in_bytes'], flush=True)
    with open(env['GITHUB_OUTPUT'], 'a') as f:
        print('key=' + key, file=f)


def restored():
    roots = [Path('.lake/build/lib/lean'), Path('.lake/packages/Stacks/.lake/build/lib/lean')]
    completed = [p for root in roots for p in root.rglob('*.olean') if p.with_suffix('.trace').is_file()]
    require(completed, 'No completed modules in the saved checkpoint; refusing a clean build')
    if os.getenv('GITHUB_RUN_ATTEMPT') == '1':
        require(len(completed) == 18778, 'Incomplete restored object set')
    print('Restored modules with traces:', len(completed), flush=True)
    Path('tmp').mkdir(exist_ok=True)
    Path('tmp/restored.json').write_text(json.dumps({str(p): p.stat().st_mtime_ns for p in completed}))


def unchanged():
    before = json.loads(Path('tmp/restored.json').read_bytes())
    changed = [p for p, stamp in before.items() if not Path(p).is_file() or Path(p).stat().st_mtime_ns != stamp]
    require(not changed, 'Previously completed objects changed: ' + repr(changed[:4]))
    print('Reused all', len(before), 'previous objects without changes')


def release_mathlib():
    """Free only this hosted job's disposable dependency output after compilation."""
    import shutil
    root = Path.cwd()
    cache = root / '.lake/packages/mathlib/.lake/build'
    require(os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted'
            and os.environ.get('GITHUB_REPOSITORY') == REPO
            and root == Path(os.environ['GITHUB_WORKSPACE']).resolve()
            and cache.resolve(strict=True) == cache and cache.is_dir()
            and not cache.is_mount() and shutil.rmtree.avoids_symlink_attacks,
            'Unsafe dependency output path')
    for output in (root / '.lake/build', root / '.lake/packages/Stacks/.lake/build'):
        require(output.resolve(strict=True) == output and output.is_dir(), 'Unexpected object path')
    shutil.rmtree(cache)


def snapshot():
    values = {row.split(':')[0]: int(row.split()[1]) * 1024
              for row in Path('/proc/meminfo').read_text().splitlines()
              if row.startswith(('MemAvailable:', 'SwapFree:', 'SwapTotal:'))}
    directory = Path('/sys/fs/cgroup')
    for line in Path('/proc/self/cgroup').read_text().splitlines():
        if line.startswith('0::') and (directory / line[3:].lstrip('/')).is_dir():
            directory = directory / line[3:].lstrip('/')
            break
    for key in ['memory.current', 'memory.high', 'memory.max', 'memory.peak',
                'memory.swap.current', 'memory.events', 'memory.pressure']:
        path = directory / key
        if path.is_file():
            values[key] = path.read_text().strip().replace('\n', ' ')
    values['utc'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    values['stage'] = next((k for k in ['replay', 'nanoda', 'coverage', 'export', 'selection',
                                         'inventory', 'build'] if (OUTPUT / (k + '.json')).exists()), 'init')
    print('Runner resources:', json.dumps(values), flush=True)
    with Path('tmp/resources.log').open('a') as f:
        print(json.dumps(values), file=f)


def no_build(command):
    require(command[:5] == ['lake', '--no-ansi', '--rehash', '--wfail', 'build']
            and len(command) > 5 and all(x.startswith('+') for x in command[5:]),
            'Unexpected Lake invocation')
    return [*command[:3], '--no-build', *command[3:]]


def verify():
    """Use all seven upstream stages. The only command change forbids compilation."""
    sys.path.insert(0, str(V.resolve()))
    from verify import Pipeline

    class CachedPipeline(Pipeline):
        def stage(self, name, command=None, **options):
            if name == 'build':
                command = no_build(command)
                print('Read-only Lake check:', command[:6], flush=True)
            result = super().stage(name, command, **options)
            if name == 'coverage':
                # All inventory records have been sealed and validated.
                import gc
                self.inventory = {}
                self.summary = {}
                gc.collect()
            return result

    tools = TEMP / 'tools'
    args = argparse.Namespace(package_root=Path.cwd(), manifest=Path('tmp/evidence/modules.json'),
                              config=Path('.github/scripts/proof-manifest-config.json'),
                              output=OUTPUT, shard=SHARD, phase='full', nanoda_threads=1,
                              exporter_checkout=tools / 'lean4export',
                              nanoda_checkout=tools / 'nanoda_lib',
                              nanoda_binary=tools / 'nanoda_lib/target/release/nanoda_bin')
    stop = threading.Event()

    def monitor():
        while not stop.wait(30):
            snapshot()

    snapshot()
    watcher = threading.Thread(target=monitor, daemon=True)
    watcher.start()
    try:
        return CachedPipeline(args).execute()
    finally:
        stop.set()
        watcher.join()
        snapshot()


def run_isolated():
    """Reserve memory for the hosted runner and keep diagnostics outside the verifier."""
    require(os.getenv('RUNNER_ENVIRONMENT') == 'github-hosted' and SHARD in SHARDS,
            'Expected a hosted runner and a valid group')
    total = int(Path('/proc/meminfo').read_text().splitlines()[0].split()[1]) * 1024
    cmd = [sys.executable, str(Path(__file__).resolve()), 'verify']
    snapshot()
    # Limit the unprivileged verifier separately so the runner can report failures.
    if Path('/run/systemd/system').exists() and Path('/sys/fs/cgroup/memory.current').exists():
        high = total * 78 // 100
        hard = total - 2 * 1024**3
        require(hard > high, 'Insufficient runner memory')
        unit = 'proof-' + SHARD
        options = ['sudo', 'systemd-run', '--quiet', '--wait', '--pipe', '--collect',
                   '--uid=' + str(os.getuid()), '--gid=' + str(os.getgid()),
                   '--working-directory=' + str(Path.cwd()), '-p', 'MemoryAccounting=yes',
                   '-p', 'MemoryHigh=' + str(high), '-p', 'MemoryMax=' + str(hard),
                   '-p', 'LimitSTACK=67108864', '-p', 'Nice=5']
        env = {k: os.environ[k] for k in ('PATH', 'HOME', 'USER', 'RUNNER_TEMP', 'GROUP_NAME',
               'LANG', 'ELAN_HOME', 'MATHLIB_CACHE_DIR', 'PYTHONDONTWRITEBYTECODE',
               'RUST_BACKTRACE', 'LEAN_NUM_THREADS', 'GITHUB_WORKSPACE') if k in os.environ}
        options += ['--setenv=' + key + '=' + value for key, value in env.items()]
        if sp.run([*options, '/usr/bin/true']).returncode == 0:
            print('Isolated verifier; memory.high', high, 'memory.max', hard, flush=True)
            rc = sp.run([*options, '--unit=' + unit, *cmd]).returncode
            sp.run(['sudo', 'journalctl', '--no-pager', '-u', unit + '.service', '-n', '15'])
            return rc
    print('No service manager available; using low priority with host telemetry.', flush=True)
    return sp.run(['nice', '-n', '5', *cmd]).returncode


if __name__ == '__main__':
    operations = {'checkpoint': checkpoint, 'plan': plan_guard, 'restored': restored,
                  'unchanged': unchanged, 'isolate': run_isolated, 'verify': verify, 'release-mathlib': release_mathlib}
    if len(sys.argv) != 2 or sys.argv[1] not in operations:
        raise SystemExit('Expected a checkpoint or proof verification operation')
    sys.exit(operations[sys.argv[1]]())
