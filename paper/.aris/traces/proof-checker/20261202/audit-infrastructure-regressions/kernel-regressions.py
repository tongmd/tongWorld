from pathlib import Path
import subprocess,os,json,hashlib
ROOT=Path('/Users/stone/projects/tongWorld');OUT=Path('/Users/stone/output/tongworld-full-lean-20261201/audit-infra-review')
base=OUT/'kernel-fixtures';(base/'TongWorld').mkdir(parents=True,exist_ok=True)
env=os.environ.copy();env['LEAN_PATH']=str(base)+os.pathsep+env.get('LEAN_PATH','')
results=[]
def run(args,name):
 p=subprocess.run(args,cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 (OUT/(name+'.log')).write_text(p.stdout);return p
cases={
 'Positive':'import Mathlib\nnamespace Fixture\nprivate theorem privateProof : True := by trivial\ndef safeProof : True := by trivial\nopaque safeOpaque : True := by trivial\ntheorem publicProof : True := privateProof\nend Fixture\n',
 'OrphanAxiom':'import Mathlib\naxiom Fixture.unused : False\n',
 'OrphanDef':'import Mathlib\ndef Fixture.orphanProof : False := (by sorry)\n',
 'OrphanOpaque':'import Mathlib\nopaque Fixture.orphanProof : False := (by sorry)\n',
}
for name,source in cases.items():
 p=base/'TongWorld'/('Audit'+name+'.lean');p.write_text(source)
 c=run(['lean','-R',str(base),str(p),'-o',str(p.with_suffix('.olean'))],'kernel-'+name+'-compile')
 assert c.returncode==0,(name,c.stdout)
 audit=(ROOT/'scripts/KernelAudit.lean').read_text().replace('import TongWorld\n','import TongWorld.Audit'+name+'\n',1)
 a=base/('Check'+name+'.lean');a.write_text(audit)
 r=run(['lean',str(a)],'kernel-'+name+'-audit')
 if name=='Positive':assert r.returncode==0 and 'safe declarations' in r.stdout,(name,r.stdout)
 else:assert r.returncode!=0 and 'Unapproved' in r.stdout,(name,r.stdout)
 if name in ('OrphanDef','OrphanOpaque'):assert 'sorryAx' in r.stdout,(name,r.stdout)
 results.append({'case':name,'compile_exit':c.returncode,'audit_exit':r.returncode,'status':'PASS expected outcome','audit_output':r.stdout.strip()})
# A foreign module's axiom is allowed to exist in the imported environment,
# but cannot be a transitive dependency of a safe project declaration.
f=base/'ExternalAuditPremise.lean';f.write_text('import Mathlib\naxiom externalAuditBad : False\n')
r=run(['lean','-R',str(base),str(f),'-o',str(f.with_suffix('.olean'))],'kernel-foreign-compile');assert r.returncode==0,r.stdout
p=base/'TongWorld/AuditForeign.lean';p.write_text('import ExternalAuditPremise\ndef hiddenForeignProof : False := externalAuditBad\n')
r=run(['lean','-R',str(base),str(p),'-o',str(p.with_suffix('.olean'))],'kernel-foreign-project-compile');assert r.returncode==0,r.stdout
a=base/'CheckForeign.lean';a.write_text((ROOT/'scripts/KernelAudit.lean').read_text().replace('import TongWorld\n','import TongWorld.AuditForeign\n',1))
r=run(['lean',str(a)],'kernel-foreign-audit');assert r.returncode!=0 and 'externalAuditBad' in r.stdout,r.stdout
results.append({'case':'ForeignAxiomInUnusedSafeDef','audit_exit':r.returncode,'status':'PASS rejected','audit_output':r.stdout.strip()})
report={'status':'PASS','kernel_audit_sha256':hashlib.sha256((ROOT/'scripts/KernelAudit.lean').read_bytes()).hexdigest(),'results':results}
(OUT/'kernel-regression-results.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
