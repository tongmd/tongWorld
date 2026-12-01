import importlib.util,json,pathlib,subprocess,tempfile,shutil,hashlib,os
ROOT=pathlib.Path('/Users/stone/projects/tongWorld')
OUT=pathlib.Path('/Users/stone/output/tongworld-full-lean-20261201/audit-infra-review')
results=[]
def load(path,name):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
with tempfile.TemporaryDirectory(prefix='scanner-',dir=OUT) as tmp:
 base=pathlib.Path(tmp);(base/'TongWorld').mkdir();(base/'scripts').mkdir();(base/'docs').mkdir()
 for n in ['theorem-inventory.py','proof-hashes.py','KernelAudit.lean','check-lean.sh']:shutil.copy2(ROOT/'scripts'/n,base/'scripts'/n)
 for n in ['lean-toolchain','lakefile.toml','lake-manifest.json']:shutil.copy2(ROOT/n,base/n)
 (base/'TongWorld.lean').write_text('import TongWorld.Fixture\n')
 inv=load(base/'scripts/theorem-inventory.py','fixture_inventory')
 f=base/'TongWorld/Fixture.lean'
 fixtures={
 'multiline_headers':('namespace N\ntheorem own_line\n : True := by trivial\ntheorem\n  next_line : True := by trivial\nend N\n',['N.own_line','N.next_line']),
 'literal_comment_delimiters':('namespace N\ndef a : String := "/- -- -/ theorem phantom"\ndef b : String := r#"/- theorem phantom"#\ndef c : Char := \'"\'\ntheorem kept : True := by trivial\nend N\n',['N.kept']),
 'nested_comments':('/- namespace Wrong /- theorem phantom : False -/ end Wrong -/\nnamespace N\ntheorem kept : True := by trivial\nend N\n',['N.kept']),
 'private_attributes':('namespace N\n@[simp] private theorem hidden : True := by trivial\n@[simp]\nprotected theorem kept : True := by trivial\nend N\n',['N.kept']),
 'root_namespace':('namespace Outer\nnamespace _root_.Absolute\ntheorem kept : True := by trivial\nend _root_.Absolute\nend Outer\n',['Absolute.kept']),
 }
 for name,(source,want) in fixtures.items():
  f.write_text(source);got=[r['name'] for r in inv.inventory()];assert got==want,(name,got,want);results.append({'test':name,'status':'PASS','names':got})
 for name,source in [('quoted_header','theorem «unsupported name» : True := by trivial\n'),('unclosed_comment','/- theorem hidden : False\n')]:
  f.write_text(source)
  try:inv.inventory();raise AssertionError(name+' was accepted')
  except SystemExit as e:results.append({'test':name,'status':'PASS rejected','diagnostic':str(e)})
 f.write_text('namespace N\ntheorem good : True := by trivial\nend N\n')
 nested=base/'TongWorld/Nested/Deep.lean';nested.parent.mkdir();nested.write_text('namespace N\ntheorem deep : True := by trivial\nend N\n')
 (base/'TongWorld/.hidden').mkdir();(base/'TongWorld/.hidden/Ignore.lean').write_text('ignored')
 (base/'TongWorld/._Ignore.lean').write_text('ignored')
 assert {inv.module_name(p) for p in inv.source_files()}=={'TongWorld.Fixture','TongWorld.Nested.Deep'}
 r=subprocess.run(['python3','scripts/theorem-inventory.py','--write'],cwd=base,capture_output=True,text=True)
 assert r.returncode and 'TongWorld.Nested.Deep' in r.stderr,(r.returncode,r.stdout,r.stderr)
 results.append({'test':'nested_module_missing_root_import','status':'PASS rejected','diagnostic':r.stderr.strip()})
 (base/'TongWorld.lean').write_text('import TongWorld.Fixture\nimport TongWorld.Nested.Deep\n')
 r=subprocess.run(['python3','scripts/theorem-inventory.py','--write'],cwd=base,capture_output=True,text=True);assert r.returncode==0,r.stderr
 results.append({'test':'nested_module_dotted_import_and_sidecars','status':'PASS','stdout':r.stdout.strip()})
 hashes=load(base/'scripts/proof-hashes.py','fixture_hashes');before=hashes.snapshot();assert 'TongWorld/Nested/Deep.lean' in before
 nested.write_text(nested.read_text()+'\n-- changed\n');after=hashes.snapshot();assert before!=after
 results.append({'test':'nested_source_hash_change','status':'PASS'})
 for name,source in [('orphan_def_sorry','def orphanProof : False := (by sorry)\n'),('orphan_opaque_sorry','opaque orphanProof : False := (by sorry)\n'),('private_axiom','private axiom bad : False\n'),('unsafe_definition','unsafe def bad : Nat := 0\n')]:
  f.write_text(source)
  try:inv.check_source_policy();raise AssertionError(name+' accepted')
  except SystemExit as e:results.append({'test':name,'status':'PASS rejected','diagnostic':str(e)})
 f.write_text('inductive Circuit\n | constant : Bool → Circuit\ndef text : String := "sorry admit axiom unsafe /-"\n/- sorry unsafe -/\n')
 inv.check_source_policy();results.append({'test':'policy_ignores_literals_comments_constructor','status':'PASS'})
 (base/'TongWorld.lean').write_text('unsafe def rootUnsafe : Nat := 0\n')
 try:inv.check_source_policy();raise AssertionError('root unsafe accepted')
 except SystemExit as e:results.append({'test':'root_source_policy','status':'PASS rejected','diagnostic':str(e)})
# Exercise actual repository dependency integrity under the pinned Lake environment.
h=load(ROOT/'scripts/proof-hashes.py','real_hashes');deps=h.dependency_snapshot();assert len(deps['packages'])==9
(OUT/'dependency-integrity-reviewed.json').write_text(json.dumps(deps,indent=2)+'\n')
results.append({'test':'actual_nine_dependency_revisions_clean_and_toolchain','status':'PASS'})
(OUT/'scanner-regression-results.json').write_text(json.dumps(results,indent=2)+'\n')
print(json.dumps({'status':'PASS','checks':len(results),'results':results},indent=2))
