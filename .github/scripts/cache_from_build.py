"""Accept only the exact, audited public main build. Retain original provenance on reuse."""
import sys, os, re
import publish_cache as pc
from publish_cache import api, check, cmd, repo, rev, run

def inspect():
    check(repo == 'n-yamaguchi-0729/AnabelianGeometry' and re.fullmatch(r'[0-9a-f]{40}',rev) and run.isdigit(),'Incorrect target')
    check(os.environ['GITHUB_EVENT_NAME']=='workflow_run' and os.environ['GITHUB_REF']=='refs/heads/main','Not main')
    r=api('/actions/runs/'+run)
    check(r['id']==int(run) and r['path']=='.github/workflows/lean.yml' and r['name']=='Lean build'
          and r['head_branch']=='main' and r['event'] in ('push','workflow_dispatch')
          and r['head_repository']['full_name']==r['repository']['full_name']==repo
          and not r['repository']['private'] and r['status']=='completed' and r['conclusion']=='success',
          'Invalid upstream build')
    check(cmd('git','rev-parse','HEAD')==rev,'Checkout mismatch')
    if r['head_sha']!=rev or api('/git/ref/heads/main')['object']['sha']!=rev:
        print('Superseded by a newer main revision')
        return 'obsolete'
    jobs=api('/actions/runs/'+run+'/jobs?filter=latest&per_page=100')
    check(jobs['total_count']==len(jobs['jobs'])==1,'Unexpected job count')
    job=jobs['jobs'][0]
    check(job['name']=='Lean build' and job['conclusion']=='success' and job['head_sha']==rev
          and job['run_id']==int(run),'Unverified build')
    def get(name):
        a=[s['conclusion'] for s in job['steps'] if s['name']==name]
        check(len(a)==1,'Missing or ambiguous step '+name)
        return a[0]
    compiled=get('Build Nyll')
    extras=[get(s) for s in ('Recheck traces and package objects','Upload checked Lean objects')]
    if compiled=='success':
        check(extras==['success','success'],'Build outputs not published to Actions')
        return 'fresh'
    check(compiled=='skipped' and extras==['skipped','skipped']
          and get('Reuse the successful build only for identical Lean inputs')=='success','No valid reuse')
    raw=cmd('git','ls-tree','HEAD','--','Nyll','Nyll.lean','lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain','.gitattributes')
    check(pc.hashlib.sha256((raw+'\n').encode()).hexdigest()=='1d22e111c3b877fc3d91a8f92340be264aa537d18584e7e0acf837e1853f11a2','Reused inputs have changed')
    old=api('/actions/jobs/164471364568')
    check(old['id']==164471364568 and old['run_id']==53084226094 and old['head_sha']=='7d11e8fd5b8c10c5373f83ddae55e92d56433c43' and
          old['conclusion']=='success' and old['name'] in ('verify / build','build') and
          any(s['name']=='Build all sources and recheck their traces' and s['conclusion']=='success'
              for s in old['steps']),'Invalid original build')
    rel=api('/releases/tags/cache-7d11e8fd5b8c10c5373f83ddae55e92d56433c43-linux-x86_64')
    check(not rel['draft'] and not rel['prerelease'] and rel['tag_name']=='cache-7d11e8fd5b8c10c5373f83ddae55e92d56433c43-linux-x86_64','Invalid release')
    actual={a['name']:(a['size'],a['digest']) for a in rel['assets'] if a['state']=='uploaded'}
    expected={'objects.tar.zst.part-001': (1992294400, 'sha256:170584afb0018c98a6744175a034ef123caa19d96d0242fdc9225def92c58bc3'), 'objects.tar.zst.part-002': (1992294400, 'sha256:6c21228d48b632645c6fd58725604d90218ac6e5516e9821c1d9800421041d61'), 'objects.tar.zst.part-003': (1125741053, 'sha256:7d031a7fa2b638496c7e8243d450d44b5c6d0390b22526e40591f5c1b0ab2ae6')}
    check(all(actual.get(k)==v for k,v in expected.items()),'Existing release does not match published digests')
    with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as out:
        print('Identical inputs. Verified [published objects]('+rel['html_url']+') against their recorded SHA-256 digests.',file=out)
    return 'reused'

def release():
    check(inspect()=='fresh','Only a new checked build can be published')
    audit=api('/actions/runs/'+os.environ['GITHUB_RUN_ID']+'/jobs?filter=latest&per_page=100')
    check(audit['total_count']==len(audit['jobs']),'Incomplete audit lookup')
    jobs=[j for j in audit['jobs'] if j['name']=='Audit cache inputs']
    check(len(jobs)==1 and jobs[0]['head_sha']==rev and jobs[0]['conclusion']=='success'
          and any(s['name']=='Validate the pinned exporter and both kernels before the full build'
                  and s['conclusion']=='success' for s in jobs[0]['steps']),'Required audit missing')
    existing=pc.release()
    if existing and not existing['draft']:
        check(existing['target_commitish']==rev and any(a['name']=='cache-manifest.json' for a in existing['assets']),
              'Unexpected release')
        print('Already published',existing['html_url'])
        return
    pc.publish_checked(rev)

if __name__=='__main__':
    if sys.argv[1:]==['inspect']:
        mode=inspect()
        with open(os.environ['GITHUB_OUTPUT'],'a') as f:print('mode='+mode,file=f)
    elif sys.argv[1:]==['release']:release()
    else:raise ValueError('Unknown operation')
