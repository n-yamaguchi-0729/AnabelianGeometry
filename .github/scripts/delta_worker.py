"""Recover a stopped public verification with immutable receipts, without building modules."""
import argparse, gc, hashlib, json, os, re, shutil, subprocess as sp, sys, threading, time
from pathlib import Path


V = Path('.github/scripts/publication/verification').resolve()
SCRIPTS = Path(__file__).resolve().parent
sys.path.insert(0, str(V))
sys.path.insert(0, str(V.parents[1]))
from verify import Pipeline, digest, read_json, write_json, utc, LEAN_COMMIT, require
import check_release, exact_replay, resume_proofs as parent

HOME = Path('tmp/checks').resolve()
PROOF = Path('tmp/proof').resolve()
BASE = Path('tmp/base').resolve()
TEMP = Path(os.getenv('RUNNER_TEMP','/tmp'))
GROUP = os.getenv('GROUP_NAME','')
DRIVER = SCRIPTS/'ReplayDelta.lean'
FOCUS='Nyll.ClassFieldTheory.LubinTate.FiniteLevel.ParameterCongruence'
TABLE=read_json(SCRIPTS/'common.json')
PIN=TABLE['pin']
REPO=PIN['repo']
BUILD=PIN['sha']
FAMILIES=TABLE['stages']
SCOPES=TABLE['originalScopes']
LABELS=set(SCOPES)
REQUEST=GROUP
if REQUEST in FAMILIES: GROUP='base'
FAMILY=REQUEST if GROUP=='base' else SCOPES.get(REQUEST,{}).get('previous')
UPSTREAM={n:f['previous'] for n,f in FAMILIES.items()}
NEED=UPSTREAM.get(FAMILY) if GROUP=='base' else FAMILY
ROOTS=TEMP/'selected-common.json'
ANCESTOR=TEMP/'upstream'
SEED=TEMP/'source-common.json'
EXACT=SCRIPTS/'ReplayExact.lean'
WF='.github/workflows/recover-delta.yml'
STAGES=['build','inventory','selection','export','coverage','nanoda']

def get(path):
    import urllib.request
    url='https://api.github.com/repos/'+REPO+'/'+path
    for attempt in range(4):
        r=urllib.request.Request(url,headers={'User-Agent':'certified-scopes'})
        r.add_unredirected_header('Authorization','Bearer '+os.environ['GH_TOKEN'])
        try:
            with urllib.request.urlopen(r,timeout=60) as f:return json.load(f)
        except OSError:
            if attempt==3:raise
            time.sleep(3*(attempt+1))

def pages(path,field):
    rows=[]
    for n in range(1,8):
        data=get(path+('&' if '?' in path else '?')+f'per_page=100&page={n}')
        rows.extend(data[field])
        if len(rows)==data['total_count']:return rows
        require(len(data[field])==100,'Missing GitHub records')
    raise RuntimeError('Too much history for this recovery')

def producer_ok(r,h):
    require(r['repository']['full_name']==r['head_repository']['full_name']==REPO and
        not r['repository']['private'] and r['event']=='workflow_dispatch' and r['head_branch']=='main'
        and r['head_sha']==h,'Wrong workflow source')

def original():
    path='actions/runs/'+str(PIN['run'])
    r=get(path)
    producer_ok(r,BUILD)
    require(r['id']==PIN['run'] and r['status']=='completed' and r['conclusion']=='cancelled'
        and r['run_attempt']==PIN['attempt'] and r['path']=='.github/workflows/resume-proofs.yml','Invalid retired build')
    rows=pages(path+'/jobs','jobs')
    jobs={j['name']:j for j in rows}
    require(len(rows)==len(jobs)==len(PIN['jobs']) and all(j['run_id']==PIN['run'] and j['head_sha']==BUILD
        and j['status']=='completed' and [j['id'],j['conclusion']]==PIN['jobs'][k] for k,j in jobs.items()),
        'Original audit, build or retired scopes changed')
    require(all(jobs['verify / '+s]['conclusion']=='success' for s in ('audit','build')) and all(
        jobs['verify / Full verification '+s]['conclusion'] in ('cancelled','skipped') for s in LABELS),
        'Refusing a completed or unrecognized scope')
    a,=pages(path+'/artifacts?name=lean-objects','artifacts')
    require(a['id']==PIN['objects'] and a['name']=='lean-objects' and a['digest']==PIN['digest'] and
        not a['expired'] and a['workflow_run']['head_sha']==BUILD and a['workflow_run']['id']==PIN['run'],
        'Original build has changed')

def validate_run(r,sha,wf,title,state='success'):
    producer_ok(r,sha)
    require(r['path']==wf and r['run_attempt']==1 and r['display_title']==title and
        r['status']=='completed' and r['conclusion']==state,'Unexpected parent verification')

def history(sha):
    rows=pages('actions/workflows/recover-delta.yml/runs?head_sha='+sha,'workflow_runs')
    for r in rows:
        producer_ok(r,sha)
        require(r['path']==WF and r['run_attempt']==1 and r['display_title'] in
             {'Certified '+k for k in set(FAMILIES)|LABELS|{'complete'}},'Unexpected verification')
    return rows

def gate():
    env=os.environ
    sha,run=env['GITHUB_SHA'],int(env['GITHUB_RUN_ID'])
    def git(*a):return sp.check_output(['git',*a],text=True).strip()
    files=[WF]+['.github/scripts/'+n for n in ('common.json','delta_worker.py','ReplayExact.lean','ReplayDelta.lean')]
    require(env['GITHUB_EVENT_NAME']=='workflow_dispatch' and env['GITHUB_REPOSITORY']==REPO
        and env['GITHUB_REF']=='refs/heads/main' and env['GITHUB_RUN_ATTEMPT']=='1'
        and get('git/ref/heads/main')['object']['sha']==git('rev-parse','HEAD')==sha and
        git('rev-list','--parents','-n','1',sha)==sha+' '+BUILD and
        git('diff','--name-status',BUILD,sha).splitlines()==['A\t'+p for p in sorted(files)],'Wrong revision')
    original()
    rows=history(sha)
    require(any(r['id']==run and r['display_title']=='Certified '+REQUEST for r in rows),'Missing dispatch')
    if REQUEST=='complete':
        return collect(rows,sha)
    require(FAMILY in FAMILIES and GROUP in LABELS|{'base'},'Unexpected scope')
    prior=[r for r in rows if r['display_title']=='Certified '+REQUEST and r['id']!=run]
    plan={'base':env['BASE_RUN'],'proof':env['PROOF_RUN']}
    require(bool(plan['base'])==bool(NEED) and len(prior)==int(bool(plan['proof'])) and
        (not prior or (GROUP!='base' and str(prior[0]['id'])==plan['proof'])),'Duplicate or missing input')
    write_json(ROOTS,FAMILIES[FAMILY]['roots'])
    if NEED:write_json(SEED,FAMILIES[NEED]['roots'])
    for kind,rid in plan.items():
        if not rid:continue
        require(re.fullmatch('[1-9][0-9]{5,18}',rid),'Bad producer ID')
        producer=get('actions/runs/'+rid)
        label=NEED if kind=='base' else GROUP
        origin=sha
        validate_run(producer,origin,WF,'Certified '+label,'success' if kind=='base' else 'failure')
        require(str(producer['id'])==rid,'Wrong run')
        if kind=='proof':
            jobs=get('actions/runs/'+rid+'/jobs?per_page=100')
            job,=jobs['jobs']
            require(jobs['total_count']==1 and job['conclusion']=='failure'
                    and any(s['name']=='Save six stages' and s['conclusion']=='success' for s in job['steps'])
                    and any(s['name']=='Replay remaining declarations' and s['conclusion'] in ('failure',None)
                            for s in job['steps']), 'No interrupted replay to resume')
            notes=get(f"check-runs/{job['id']}/annotations?per_page=100")
            require(any(re.search('lost communication|shutdown signal|exit code 143|timed out',a['message'])
                        for a in notes if a['annotation_level']=='failure'),'Investigate non-infrastructure error')
        result=get(f'actions/runs/{rid}/artifacts?per_page=100')
        require(result['total_count']==len(result['artifacts']),'Partial artifacts')
        artifact,=[a for a in result['artifacts'] if a['name']==('base' if kind=='base' else 'proof-'+GROUP)]
        require(not artifact['expired'] and artifact['workflow_run']['head_sha']==origin
                and str(artifact['workflow_run']['id'])==rid and re.fullmatch('sha256:[0-9a-f]{64}',artifact['digest']),
                'Bad artifact provenance')
        # Fetch through the authenticated API, never forward the token to blob storage.
        import urllib.request, zipfile
        req=urllib.request.Request(f"https://api.github.com/repos/{REPO}/actions/artifacts/{artifact['id']}/zip")
        req.add_unredirected_header('Authorization','Bearer '+env['GH_TOKEN'])
        path=TEMP/(kind+'.zip')
        with urllib.request.urlopen(req,timeout=120) as r,path.open('xb') as f:
            shutil.copyfileobj(r,f,1024*1024)
        require('sha256:'+digest(path)==artifact['digest'],'Damaged checkpoint transport')
        dest=(ANCESTOR if GROUP=='base' else BASE) if kind=='base' else PROOF
        dest.mkdir(parents=True)
        with zipfile.ZipFile(path) as z:
            for f in z.infolist():
                p=dest/f.filename
                require(p.resolve().is_relative_to(dest) and not p.is_symlink(),'Invalid receipt member')
                if f.is_dir(): continue
                p.parent.mkdir(exist_ok=True,parents=True)
                with z.open(f) as src,p.open('xb') as out: shutil.copyfileobj(src,out)
        path.unlink()
    write_json(TEMP/'producer.json',dict(plan,rev=sha,run=str(run),group=GROUP))

def identity():
    require(read_json(ROOTS)==FAMILIES[FAMILY]['roots'],'Unexpected common roots')
    source=read_json(TEMP/'producer.json')
    require(source['group']==GROUP and sp.check_output(['git','rev-parse','HEAD'],text=True).strip()==BUILD,
            'Wrong restored revision')
    prefix=Path(sp.check_output(['lake','env','lean','--print-prefix'],text=True).strip())
    require(LEAN_COMMIT in sp.check_output(['lake','env','lean','--version'],text=True),'Wrong Lean')
    return dict(revision=source['rev'], source=BUILD, plan=parent.PLAN, archive=PIN['digest'][7:],
                driver=digest(DRIVER), exact=digest(EXACT), table=digest(SCRIPTS/"common.json"), worker=digest(Path(__file__)), roots=digest(ROOTS),
                lean=digest(prefix/'bin/lean'),shared={p.name:digest(p) for p in sorted((prefix/'lib/lean').glob('libleanshared*.so'))},
                kernel=digest(prefix/'src/lean/Lean/Replay.lean'))

def attest(roots,label):
    path=TEMP/(label+'.ndjson')
    with path.open('w') as out:
        sp.run(['lake','env','lean','-j1','-s65536','-DautoImplicit=false','--run',str(V/'ReplayKernel.lean'),
                '--attest',label,*roots],stdout=out,check=True)
    row,=exact_replay.records(path)
    require(row['phase']=='artifacts' and row['label']==label,'Wrong import record')
    modules=[x['module'] for x in row['modules']]
    require(set(roots)<=set(modules),'Missing imports')
    hashes=exact_replay.snapshot(row)
    return {'modules':modules,'hashes':hashes}

def result(path,roots,objects,base=None):
    inventory,finish=exact_replay.records(path)
    require(inventory['phase']=='inventory' and inventory['roots']==roots and
            inventory['loaded_modules']==objects['modules'] and finish['phase']=='replay' and
            finish['kernel']=='official Lean 4.37.0' and finish['result']=='PASS','Wrong replay scope')
    n=inventory['constant_count']
    if roots==[FOCUS]:
        require(base is None,'Expected fresh exact check')
        finish=focus_counts(path,inventory,finish)
    inherited=base['total'] if base else 0
    safe=base['checkedSafe']+base['reusedSafe'] if base else 0
    variants=finish['variants']
    require(type(variants) is int and 0<=variants<=safe and
            n==finish['total'] and finish['reused']==inherited-variants and finish['reusedSafe']==safe-variants and
            finish['checkedSafe']>variants and n==finish['checkedSafe']+safe-variants+
            inventory['unsafe_skipped_count']+inventory['partial_skipped_count'],'Incomplete replay')
    seen=inherited
    markers=[]; changed=[]; alpha=[]
    for line in path.read_text().splitlines():
        if line.startswith('REPLAY_BATCH '):
            match=re.fullmatch(r'REPLAY_BATCH [0-9]+-[0-9]+ last=.+ checked=(\d+)/(\d+) next=(\d+)',line)
            require(match and int(match[1])==seen and int(match[2])==n and int(match[3])>0,'Missing batch')
            seen+=int(match[3])
        elif line.startswith('REPLAY_ALPHA '): alpha.append(line.replace('REPLAY_ALPHA ','REPLAY_VARIANT ',1))
        elif line.startswith('REPLAY_VARIANT '): changed.append(line)
        elif line.startswith('REPLAY_COMPLETE '): markers.append(line)
    require(len(alpha)==len(set(alpha)) and set(alpha)<=set(changed),'Missing proof variant')
    require(len(changed)==len(set(changed))==variants,'Missing variant proof')
    require(seen==n and markers==[f'REPLAY_COMPLETE {n}/{n}'],'Missing completion')
    return finish

def bound_parent(child,parent_objects):
    require(set(parent_objects['modules'])<=set(child['modules']) and
            all(child['hashes'].get(k)==v for k,v in parent_objects['hashes'].items()),
            'Parent objects differ from this scope')

def lineage(path,label,who,producer):
    cert=read_json(path/'certificate.json')
    roots=FAMILIES[label]['roots']
    key=hashlib.sha256((json.dumps(roots,ensure_ascii=False,indent=2)+'\n').encode()).hexdigest()
    expected=dict(who,roots=key)
    require(cert['family']==label and cert['identity']==expected and
            cert['producer']==producer and cert['log']==digest(path/'kernel.log') and
            len(cert['objects']['modules'])==len(cert['objects']['hashes'])>0,
            'Invalid common kernel checkpoint')
    lower=UPSTREAM[label]
    prior=None
    if lower:
        nested=path/'previous'
        require(cert['previousHash']==digest(nested/'certificate.json') and cert['previousRun'],
                'Missing previous common proof')
        prior=lineage(nested,lower,who,cert['previousRun'])
        bound_parent(cert['objects'],prior['objects'])
    else:
        require(not cert['previousHash'] and not cert['previousRun'],'Unexpected initial checkpoint')
    require(cert['summary']==result(path/'kernel.log',roots,cert['objects'],prior['summary'] if prior else None),
            'Common replay coverage changed')
    return cert

def certify():
    BASE.mkdir(parents=True)
    roots=read_json(ROOTS)
    who=identity()
    state=read_json(TEMP/'producer.json')
    prior=None
    arg='--fresh'
    if NEED:
        require(read_json(SEED)==FAMILIES[NEED]['roots'],'Different imported scope')
        prior=lineage(ANCESTOR,NEED,who,state['base'])
        require(prior['objects']==attest(read_json(SEED),'seed-before'),'Different common objects')
        arg=str(SEED)
    before=attest(roots,'common-before')
    if prior:bound_parent(before,prior['objects'])
    log=BASE/'kernel.log'
    with log.open('x') as stream:
        exact=FAMILIES[FAMILY]['exactFocus']
        require(exact==(roots==[FOCUS]) and (not exact or not NEED),'Invalid focused scope')
        args=[str(EXACT)] if exact else [str(DRIVER),arg]
        sp.run(['lake','env','lean','-j1','-s65536','-DautoImplicit=false','--run',
                *args,*roots],stdout=stream,check=True)
    summary=result(log,roots,before,prior['summary'] if prior else None)
    require(before==attest(roots,'common-after') and who==identity(),'Base inputs changed')
    if prior:
        require(prior==lineage(ANCESTOR,NEED,who,state['base']) and
                prior['objects']==attest(read_json(SEED),'seed-after'),'Parent proof changed')
        shutil.copytree(ANCESTOR,BASE/'previous')
    write_json(BASE/'certificate.json',dict(identity=who,objects=before,summary=summary,log=digest(log),
             producer=state['run'],family=FAMILY,previousRun=state['base'],
             previousHash=digest(ANCESTOR/'certificate.json') if prior else ''))
    lineage(BASE,FAMILY,who,state['run'])
    print('Verified common closure',FAMILY,summary,flush=True)

def check_base(now):
    cert=lineage(BASE,FAMILY,identity(),read_json(TEMP/'producer.json')['base'])
    require(cert['objects']==now,'Unverified or different common closure')
    return cert['summary']

def validate_proof(path,proof,who,producer,scope,baseline):
    require(proof['identity']==who and proof['producer']==producer and proof['group']==GROUP and
            proof['scope']==scope and proof['baseline']==baseline and proof['fullPassed'] is False
            and proof['count']>0 and [r['stage'] for r in proof['stages']]==STAGES,'Wrong proof scope')
    for row in proof['stages']:
        p=path/(row['stage']+'.json')
        require(row['passed'] is True and row['sha256']==digest(p),'Stage receipt changed')
        receipt=read_json(p)
        require(receipt['stage']==row['stage'] and receipt['passed'] is True and
                receipt['status']=='finished' and receipt['exitCode']==0 and
                receipt['inputsAfterSha256']==receipt['inputsBeforeSha256']==baseline,'Incomplete stage')
        for name,sha in receipt['artifactSha256'].items():
            rel=Path(name).relative_to(PROOF)
            require((path/rel).resolve().is_relative_to(path) and digest(path/rel)==sha,'Stage evidence changed')
    require(read_json(path/'build.json')['command'][:6]==['lake','--no-ansi','--rehash','--no-build','--wfail','build']
            and read_json(path/'nanoda.json')['validation']['strictThreeAxioms'] is True,'Missing mandatory checks')

def pipeline():
    tools=TEMP/'tools'
    args=argparse.Namespace(package_root=Path.cwd(), manifest=Path('tmp/evidence/modules.json'),
        config=Path('.github/scripts/proof-manifest-config.json'),output=PROOF,shard=GROUP,phase='full',
        nanoda_threads=1,exporter_checkout=tools/'lean4export',nanoda_checkout=tools/'nanoda_lib',
        nanoda_binary=tools/'nanoda_lib/target/release/nanoda_bin')
    require(read_json(Path('tmp/evidence/plan.json'))['groups'][GROUP]==SCOPES[GROUP]['original'],
            'Changed original verification plan')
    return Pipeline(args)

def first_six():
    PROOF.mkdir(parents=True)
    p=pipeline()
    p.inputs()
    roots=p.manifest['roots']
    obj=attest(roots,'scope-before')
    seed=attest(read_json(ROOTS),'base-before')
    bound_parent(obj,seed)
    check_base(seed)
    p.stage('build',parent.no_build(['lake','--no-ansi','--rehash','--wfail','build',*['+'+r for r in roots]]))
    from verify import HERE, INVENTORY_FILES, nanoda_config
    p.stage('inventory',['lake','env',str(p.lean),'-j1','-s65536','-DautoImplicit=false','--run',
            str(HERE/'Inventory.lean'),str(p.scope_path),str(p.out)],validate=p.check_inventory,
            artifacts=[p.out/n for n in INVENTORY_FILES])
    p.stage('selection',validate=p.select_union,artifacts=[p.out/'safe-union.txt'])
    search=p.capture(['lake','env','printenv','LEAN_PATH'])
    p.exported=p.out/'selected.ndjson'
    p.stage('export',[str(p.lean),'-j1','-s65536','-DautoImplicit=false','--run',
        str(HERE/'ExportSelected.lean'),str(p.selector_path),*roots],output=p.exported,
        environment={'LEAN_PATH':search+os.pathsep+str(p.export_core_dir)})
    p.stage('coverage',validate=p.check_export,artifacts=[p.out/'coverage-report.json'])
    config=p.out/'nanoda-config.json'
    write_json(config,nanoda_config(p.exported,p.nanoda_threads))
    p.sealed[str(config)]=digest(config)
    p.inventory={};p.summary={};gc.collect()
    p.stage('nanoda',[str(p.nanoda),str(config)],validate=p.check_nanoda)
    p.check_physical_snapshot()
    proof=dict(identity=identity(),producer=read_json(TEMP/'producer.json')['run'],group=GROUP,
               scope=p.manifest,baseline=p.guard(),count=len(p.selectors),stages=p.stages,
               fullPassed=False,objects=obj,inputs=digest(p.out/'inputs.json'),config=digest(config))
    validate_proof(PROOF,proof,identity(),proof['producer'],p.manifest,p.baseline_digest)
    write_json(PROOF/'partial.json',proof)

def finish():
    start=utc()
    marker=read_json(TEMP/'producer.json')
    proof=read_json(PROOF/'partial.json')
    p=pipeline()
    require(digest(PROOF/'inputs.json')==proof['inputs'] and digest(PROOF/'nanoda-config.json')==proof['config'],
            'Wrong saved inputs')
    p.inputs()
    require(digest(PROOF/'inputs.json')==proof['inputs'],'Provenance changed')
    roots=p.manifest['roots']
    validate_proof(PROOF,proof,identity(),marker['proof'] or marker['run'],p.manifest,p.guard())
    p.stages=proof['stages']
    for row in p.stages:
        f=p.out/(row['stage']+'.json')
        p.sealed[str(f)]=row['sha256']
        p.sealed.update(read_json(f)['artifactSha256'])
    for f in [EXACT,SCRIPTS/'common.json',PROOF/'partial.json',PROOF/'nanoda-config.json',BASE/'certificate.json',BASE/'kernel.log',DRIVER,ROOTS]:
        p.sealed[str(f)]=digest(f)
    p.check_inventory()
    p.select_union()
    require(len(p.selectors)==proof['count'],'Altered declaration selection')
    p.exported=PROOF/'selected.ndjson'
    p.check_export()
    p.check_nanoda()
    p.inventory={};p.summary={};gc.collect()
    require(attest(roots,'target-start')==proof['objects'],'Changed proof objects')
    common=attest(read_json(ROOTS),'common-start')
    bound_parent(proof['objects'],common)
    base=check_base(common)
    def validate():
        data=p.check_replay()
        audited=result(PROOF/'replay.log',roots,proof['objects'],base)
        require(attest(roots,'target-finish')==proof['objects'] and
                common==attest(read_json(ROOTS),'common-finish') and base==check_base(common),
                'Changed inputs during replay')
        return dict(data,certifiedBase=marker['base'],certificateSha256=digest(BASE/'certificate.json'),
                    proofRun=proof['producer'],counts=audited)
    p.stage('replay',['lake','env',str(p.lean),'-j1','-s65536','-DautoImplicit=false','--run',
                     str(DRIVER),str(ROOTS),*roots],validate=validate)
    p.guard()
    p.check_physical_snapshot()
    require([r['stage'] for r in p.stages]==STAGES+['replay'] and all(r['passed'] for r in p.stages),'Missing evidence')
    final=dict(passed=True,fullPassed=True,phasePassed=True,phase='full',status='finished',exitCode=0,
               startedUtc=read_json(PROOF/'build.json')['startedUtc'],replayStart=start,completedUtc=utc(),
               sourceCommit=p.provenance['sourceCommit'],shard=GROUP,requiredStages=STAGES+['replay'],
               stages=p.stages,inputsSha256=digest(PROOF/'inputs.json'),safeSelectedDeclarations=len(p.selectors))
    write_json(PROOF/'final.json',final)
    check_release.verify_receipt(PROOF,GROUP,read_json(Path('tmp/evidence/plan.json')))
    HOME.mkdir(parents=True)
    for ext in ('*.json','*.log'):
        for f in PROOF.glob(ext): shutil.copy2(f,HOME/f.name)
    shutil.copy2(BASE/'certificate.json',HOME/'certificate.json')

def sample(mode):
    parent.OUTPUT=PROOF
    parent.snapshot()
    log=(BASE/'kernel.log' if mode=='base' else PROOF/'replay.log')
    progress=''
    if log.is_file():
        with log.open('rb') as f:
            f.seek(max(0,log.stat().st_size-16384))
            marks=[s for s in f.read().decode(errors='replace').splitlines() if s.startswith('REPLAY_')]
            if marks:progress=marks[-1][:240]
    cg=Path('/sys/fs/cgroup')/Path('/proc/self/cgroup').read_text().strip().split('::')[1].lstrip('/')
    row=dict(phase=mode,utc=utc(),progress=progress,cpuUsec=int((cg/'cpu.stat').read_text().split()[1]),
             rssAndCache=int((cg/'memory.current').read_text()),swap=int((cg/'memory.swap.current').read_text()),
             available=shutil.disk_usage(TEMP).free,pressure=(cg/'memory.pressure').read_text().splitlines()[-1])
    with Path('tmp/measurements.log').open('a') as f: print(json.dumps(row),file=f)
    print('RESOURCE',row,flush=True)

def execute(mode):
    require(mode in ('base','proof','replay') and (mode=='base')==(GROUP=='base'),'Unexpected mode')
    state=read_json(TEMP/'producer.json')
    require(not state['proof'] or mode=='replay','Do not duplicate earlier proof stages')
    stop=threading.Event()
    def observe():
        while not stop.wait(45): sample(mode)
    sample(mode)
    thread=threading.Thread(target=observe,daemon=True)
    thread.start()
    try:
        {'base':certify,'proof':first_six,'replay':finish}[mode]()
    finally:
        stop.set()
        thread.join()
        sample(mode)
    rows=[json.loads(s) for s in Path('tmp/resources.log').read_text().splitlines()]
    for row in rows:
        events=row['memory.events'].split()
        values=dict(zip(events[::2],events[1::2]))
        require(int(row['memory.max'])>int(row['memory.high'])>0 and row['SwapTotal']>=8192*1024**2
                and values['oom_kill']==values['oom']=='0','Verifier resource failure')
    where={'base':BASE,'proof':PROOF,'replay':HOME}[mode]
    for name in ('resources.log','measurements.log'):
        shutil.copy2(Path('tmp')/name,where/name)

def isolated(mode):
    """Reserve memory for the hosted runner and keep diagnostics outside the verifier."""
    require(os.getenv('RUNNER_ENVIRONMENT') == 'github-hosted' and GROUP in LABELS|{'base'},
            'Expected a hosted runner and a valid group')
    total = int(Path('/proc/meminfo').read_text().splitlines()[0].split()[1]) * 1024
    cmd = [sys.executable, str(Path(__file__).resolve()), 'run', mode]
    print('Free disk before verifier',shutil.disk_usage(TEMP).free,flush=True)
    # Limit the unprivileged verifier separately so the runner can report failures.
    if parent.isolation_available():
        high = total * 78 // 100
        hard = total - 2 * 1024**3
        require(hard > high, 'Insufficient runner memory')
        unit = 'proof-' + GROUP + '-' + mode
        options = ['sudo', 'systemd-run', '--quiet', '--wait', '--pipe', '--collect',
                   '--uid=' + str(os.getuid()), '--gid=' + str(os.getgid()),
                   '--working-directory=' + str(Path.cwd()), '-p', 'MemoryAccounting=yes',
                   '-p', 'LimitSTACK=67108864', '-p', 'Nice=5']
        env = {k: os.environ[k] for k in ('PATH', 'HOME', 'USER', 'RUNNER_TEMP', 'GROUP_NAME',
               'LANG', 'ELAN_HOME', 'MATHLIB_CACHE_DIR', 'PYTHONDONTWRITEBYTECODE',
               'RUST_BACKTRACE', 'LEAN_NUM_THREADS', 'GITHUB_WORKSPACE') if k in os.environ}
        options += ['--setenv=' + key + '=' + value for key, value in env.items()]
        probe = ('cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); '
                     'test "$(cat "$cg/memory.high")" = "$1" && test "$(cat "$cg/memory.max")" = "$2"')
        page = os.sysconf('SC_PAGE_SIZE')
        high -= high % page
        hard -= hard % page
        options.extend(['-p', 'MemoryHigh=' + str(high), '-p', 'MemoryMax=' + str(hard)])
        if sp.run([*options, '/bin/sh', '-ec', probe, 'probe', str(high), str(hard)]).returncode == 0:
            print('Isolated verifier; memory.high', high, 'memory.max', hard, flush=True)
            rc = sp.run([*options, '--unit=' + unit, *cmd]).returncode
            sp.run(['sudo', 'journalctl', '--no-pager', '-u', unit + '.service', '-n', '15'])
            return rc
    raise RuntimeError('Hosted verifier memory isolation unavailable')

def collect(rows,sha):
    import urllib.request,zipfile
    require(not os.environ['BASE_RUN'] and not os.environ['PROOF_RUN'],'Final checks take no other inputs')
    runs={}
    for n in set(FAMILIES)|LABELS:
        r,=[r for r in rows if r['display_title']=='Certified '+n and r['conclusion']=='success']
        validate_run(r,sha,WF,'Certified '+n)
        runs[n]=str(r['id'])
    require(all(r['status']=='completed' for r in rows if r['display_title']!='Certified complete'),'Work not finished')
    for n in sorted(LABELS):
        rid=runs[n]
        a,=[a for a in pages('actions/runs/'+rid+'/artifacts','artifacts') if a['name']==n]
        require(not a['expired'] and a['workflow_run']['head_sha']==sha and str(a['workflow_run']['id'])==rid,'Wrong receipt')
        url='https://api.github.com/repos/'+REPO+'/actions/artifacts/'+str(a['id'])+'/zip'
        req=urllib.request.Request(url)
        req.add_unredirected_header('Authorization','Bearer '+os.environ['GH_TOKEN'])
        p=TEMP/(n+'.zip')
        with urllib.request.urlopen(req,timeout=90) as f,p.open('xb') as out:shutil.copyfileobj(f,out)
        require('sha256:'+digest(p)==a['digest'],'Corrupt receipt')
        target=Path('tmp/receipts')/n
        target.mkdir(parents=True)
        with zipfile.ZipFile(p) as z:
            for k in z.namelist():
                require(Path(k).name==k and k.endswith(('.json','.log')),'Unexpected member')
                with (target/k).open('xb') as out:out.write(z.read(k))
        p.unlink()
        v=read_json(target/'replay.json')['validation']
        cert=read_json(target/'certificate.json')
        base=SCOPES[n]['previous']
        require(v['officialKernelReplay']=='PASS' and v['certificateSha256']==digest(target/'certificate.json')
                and v['certifiedBase']==cert['producer']==runs[base] and cert['family']==base and
                cert['identity']['revision']==sha and cert['identity']['source']==BUILD,'Wrong common ancestry')

def focus_counts(path,inventory,finish):
    lines=path.read_text().splitlines()
    n=inventory['constant_count']
    roots=[l.split(' ',2)[2] for l in lines if l.startswith('REPLAY_VARIANTS ROOT ')]
    deps=[l.split(' ',2)[2] for l in lines if l.startswith('REPLAY_VARIANTS DEPENDENCY ')]
    start=[l.split(' ',2)[2] for l in lines if l.startswith('REPLAY_FOCUS BEGIN ')]
    end=[l.split(' ',2)[2] for l in lines if l.startswith('REPLAY_FOCUS END ')]
    require(sorted(roots)==sorted(deps) and len(set(roots))==len(roots) and
            [l for l in lines if l.startswith('REPLAY_VARIANTS END ')]==[f'REPLAY_VARIANTS END count={len(roots)}']
            and start==end and len(set(start))==len(start)==5 and
            [l for l in lines if l.startswith('REPLAY_SCOPED ')]==[f'REPLAY_SCOPED certified={n} focus=5'],
            'Incomplete ParameterCongruence proof')
    return dict(finish,total=n,variants=0,reused=0,reusedSafe=0,
                checkedSafe=n-inventory['unsafe_skipped_count']-inventory['partial_skipped_count'],exactVariants=len(roots))


def reserve():
    require(os.environ['RUNNER_ENVIRONMENT']=='github-hosted' and GROUP in LABELS|{'base'},'Expected hosted verifier')
    def swap():
        return int(next(s.split()[1] for s in Path('/proc/meminfo').read_text().splitlines()
                        if s.startswith('SwapTotal:')))//1024
    before=swap()
    size=min(24576-before,shutil.disk_usage(TEMP).free//1024**2-10240)
    if size>=1024:
        path=TEMP/'proof.swap'
        require(not path.exists() and not path.is_symlink(),'Unexpected swap file')
        for cmd in (['install','-m','600','/dev/null'],['fallocate','-l',f'{size}M'],['mkswap'],['swapon']):
            sp.run(['sudo',*cmd,str(path)],check=True)
    print('Swap MiB before and after:',before,swap(),flush=True)
    require(swap()>=8192,'Too little swap for NanoDa on this runner')



if __name__=='__main__':
    if sys.argv[1:]==['gate']:
        gate()
    elif len(sys.argv)==3 and sys.argv[1]=='run':
        execute(sys.argv[2])
    elif len(sys.argv)==3 and sys.argv[1]=='isolate':
        mode=sys.argv[2]
        require(mode in ('base','proof','replay'),'Bad phase')
        if not (TEMP/'proof.swap').exists(): reserve()
        else:
            require(mode=='replay' and str(TEMP/'proof.swap') in Path('/proc/swaps').read_text(),
                    'Swap is not active')
        sys.exit(isolated(mode))
    else: raise SystemExit('Invalid worker command')
