from pathlib import Path
import datetime
import hashlib
import json
import re

root = Path('/Users/stone/projects/tongWorld')
out = Path(__file__).resolve().parent
modules = [
    'FiniteProductLaw', 'FiniteResourceBudget', 'InterventionRepair',
    'WeightedInterventionRepair', 'TournamentOrder', 'TournamentCounting',
    'TournamentPairEncoding', 'TemporalPosterior', 'TemporalSelectionModel',
    'TemporalSelectionMain', 'TemporalSelectionExperiments', 'TemporalSelectionRobustness',
    'CompressionObstruction', 'SharedBudgetControl', 'SelfParentProbability',
]
math_sources = [f'TongWorld/{m}.lean' for m in modules]
paper_sources = ['paper/derivations/temporal-selection-main.tex',
                 'paper/derivations/temporal-selection-proof.tex',
                 'paper/derivations/computational-countermodels.tex', 'paper/TongWorld.tex']
support_sources = ['TongWorld.lean', 'lakefile.toml', 'lean-toolchain']
sources = math_sources + paper_sources + support_sources
raw = {f: (root/f).read_bytes() for f in sources}
hashes = {f: 'sha256:' + hashlib.sha256(b).hexdigest() for f, b in raw.items()}
assert hashes['TongWorld/SelfParentProbability.lean'] == (
    'sha256:372b5a5143d6d14bf0e7bcd4ecc6cc7f2fd048f65d89b0853a9cd453b5f37875')
for f, b in raw.items():
    dest = out/'inputs'/f
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(b)
assert all((root/f).read_bytes() == b for f, b in raw.items()), 'Source changed during snapshot'
umbrella = raw['TongWorld.lean'].decode()
assert all(f'import TongWorld.{m}\n' in umbrella for m in modules)
declarations = {}
for f in math_sources:
    text = raw[f].decode()
    assert not re.search(r'\b(sorry|admit|native_decide)\b', text)
    assert not re.search(r'^\s*(axiom|unsafe|opaque)\b', text, re.M)
    declarations[f] = re.findall(
        r'^(?:@\[[^\n]*\]\s*)?(?:private\s+)?theorem\s+([A-Za-z_][A-Za-z_0-9]*)',
        text, re.M)
now = datetime.datetime.now(datetime.timezone.utc).isoformat()
manifest = {
    'generated_at': now,
    'repository': str(root),
    'scope': 'Exact reviewed finite temporal-selection sources and inspected integration context; not all repository proofs',
    'sha256': hashes,
    'coverage': {
        'complete_lean_modules': math_sources,
        'complete_temporal_manuscript_fragments': paper_sources[:2],
        'scoped_manuscript_files': {
            paper_sources[2]: 'Memory capacity and semantics subsection only; other countermodels not independently audited',
            paper_sources[3]: 'Abstract, introduction, temporal transition, identifiability, research/status framing, conclusion, formal companion scope; unrelated physics sections excluded',
        },
        'inspected_integration_context': support_sources,
    },
    'snapshots': {f: str(out/'inputs'/f) for f in sources},
}
(out/'all-source-hashes.json').write_text(json.dumps(manifest, indent=2)+'\n')
(out/'all-source-hashes.txt').write_text(''.join(f'{h[7:]}  {f}\n' for f,h in hashes.items()))
audit_hashes = {(f[len('paper/'):] if f.startswith('paper/') else str(root/f)): h
                for f,h in hashes.items()}
claims = [
    ('TS01', 'Actual normalized local task and budget laws', ['FiniteProductLaw','FiniteResourceBudget','TemporalSelectionModel']),
    ('TS02', 'Attained minimum over actual clamp sets, values and satisfying states', ['InterventionRepair']),
    ('TS03', 'Ordered worlds solve every task without repair', ['InterventionRepair','TournamentOrder','TemporalSelectionModel']),
    ('TS04', 'Cyclic worlds have derived failure mass at least q0/(8 n^3)', ['FiniteProductLaw','InterventionRepair','TemporalSelectionModel']),
    ('TS05', 'Exact world counts from actual inverse encodings', ['TournamentCounting','TournamentPairEncoding']),
    ('TS06', 'Actual iid task-budget all-success likelihood equals p(G)^N', ['TemporalPosterior','TemporalSelectionExperiments']),
    ('TS07', 'Complete posterior, evidence positivity, finite bound and fixed-model convergence', ['TemporalPosterior','TemporalSelectionMain']),
    ('TS08', 'One rank within each selected world for all supported tasks; label invariance', ['TournamentOrder','TemporalSelectionMain']),
    ('TS09', 'Positive prices/full-support independent laws derive weighted gap and posterior selection', ['WeightedInterventionRepair','TemporalSelectionRobustness']),
    ('TS10', 'Shared budget actual likelihood and nonconcentrating posterior limit', ['SharedBudgetControl']),
    ('TS11', 'Exact self-parent event lower bound p(G)>=n^(-n)', ['SelfParentProbability']),
    ('TS12', 'Full-budget and all-copy negative controls', ['TemporalSelectionExperiments']),
    ('TS13', 'Memory capacity bound and arbitrary saturated success-set construction', ['CompressionObstruction']),
    ('TS14', 'Manuscript separates logical order, computation costs and physical duration', []),
]
issues = [
    {'id':'F1','category':'MISSING_DERIVATION','severity':'MAJOR','impact':'LOCAL',
     'status':'RESOLVED','proof_status':'formerly coverage mismatch, not refuted',
     'location':'paper/derivations/temporal-selection-proof.tex Eq. ts-positive-likelihood; TemporalSelectionExperiments original witness',
     'finding':'Paper stated n^(-n), original formal witness gave only (2n)^(-n).',
     'strategy':'ADD_DERIVATION','resolution':'SelfParentProbability proves selfParent_event_mass and operationalSuccess_ge_selfParent_mass with unrestricted signs.'},
    {'id':'F2','category':'SCOPE_OVERCLAIM','severity':'MINOR','impact':'LOCAL',
     'status':'RESOLVED','proof_status':'formerly ambiguous wording',
     'location':'paper/TongWorld.tex abstract',
     'finding':'Unqualified unrepairable could mean impossible at any budget although all-clamping always works.',
     'strategy':'WEAKEN_CLAIM','resolution':'Abstract now says unrepairable within its sampled budget.'},
    {'id':'F3','category':'REFERENCE_MISMATCH','severity':'MAJOR','impact':'LOCAL',
     'status':'RESOLVED_SOURCE_INTEGRATION','proof_status':'compiler verification separately pending with parent',
     'location':'TongWorld.lean umbrella imports',
     'finding':'Initial umbrella did not import new modules, so its imported-environment audit could not certify their inclusion.',
     'strategy':'ADD_REFERENCE','resolution':'Final umbrella imports all fifteen reviewed modules; full build/axiom audit is separately owned by parent.'},
]
audit = {
    'audit_skill':'proof-checker', 'verdict':'PASS',
    'reason_code':'DECLARED_SOURCE_PROOF_OBLIGATIONS_DISCHARGED',
    'summary':'Independent complete-source audit finds the fixed finite temporal-selection mechanism, weighted robustness, actual iid and shared-budget laws, exact world counts, common rank and memory obstruction mathematically sound modulo standard imports. No unresolved load-bearing gap; compiler/axiom completion is separate evidence.',
    'generated_at':now, 'audited_input_hashes':audit_hashes,
    'trace_path':str(out), 'prompt_path':str(out/'REVIEW_PROMPT.md'),
    'raw_review_path':str(out/'PROOF_AUDIT.md'),
    'thread_id':None, 'agent_id':'/root/temporal_final_review',
    'reviewer_model':None, 'reviewer_reasoning':None,
    'identity_note':'Canonical agent identity is exposed; exact model/effort and thread ID are not exposed to this reviewer and are not invented.',
    'independence':{'fresh_review_agent':True,'prior_review_verdicts_used':False,
                    'repository_proofs_or_manuscript_edited':False,'builds_run':False},
    'details':{
        'proof_axis_status':'sound-modulo-imports',
        'coverage':manifest['coverage'],
        'coverage_complete_for_declared_scope':True,
        'theorems_audited':sum(len(v) for v in declarations.values()),
        'theorem_declarations_by_module':declarations,
        'claims':[{'id':i,'statement':s,'status':'SOURCE_PASS','modules':m} for i,s,m in claims],
        'issues':issues,'open_mathematical_issues':[],
        'counterexample_checks':str(out/'exact_source_checks.json'),
        'quantifier_scope':'Fixed finite n, fixed task and budget law, fixed positive prices where used, fixed prior with positive ordered mass, N→infinity; no uniform varying-model claim.',
        'assumed_model_premises':['Tournament directions and pairwise comparability','Specified signed Boolean local equations and clamp semantics','Independent local task draws','Independent fresh budgets per repetition for concentration','q0>0','Nonnegative normalized distributions','Positive ordered prior mass','Strictly positive clamp prices and rho>0 for weighted extension'],
        'derived_not_assumed':['Repair minimum and feasibility bridge','Odd-triangle inconsistency and positive failure gap','Exact full/ordered world counts','Normalized actual iid likelihood power','Complete world posterior and fixed-model limit','Common rank for all supported tasks within a selected world'],
        'excluded_claims':['Physical duration or clock calibration','Selection of direction/comparability itself','Sparse or undirected ensemble theorem','Computational or memory bounded repair algorithm','Unique labeled world order','Broad physics modules','Literature novelty'],
        'kernel_verification':{'run_by_this_reviewer':False,'status':'SEPARATE_PARENT_WORKFLOW',
                               'source_placeholder_scan':'PASS','final_umbrella_inclusion':'PASS',
                               'note':'Parent reported individual SelfParent/SharedBudget checks passed and full frozen-hash build running. This source review does not claim independent compiler or transitive axiom audit completion.'},
        'snapshot_integrity':'All source bytes rechecked unchanged immediately after snapshot creation',
    },
}
(out/'PROOF_AUDIT.json').write_text(json.dumps(audit, indent=2)+'\n')
state = {
    'generated_at':now,'verdict':'PASS','phase':'independent_source_review_complete',
    'mathematical_issues_open':0,'coverage_complete_for_declared_scope':True,
    'audited_input_hashes':audit_hashes,
    'build_verification':'separate parent workflow; not independently run',
    'artifacts':['PROOF_AUDIT.md','PROOF_AUDIT.json','PROOF_SKELETON.md','REVIEW_PROMPT.md',
                 'all-source-hashes.json','all-source-hashes.txt','exact_source_checks.py','exact_source_checks.json'],
}
(out/'PROOF_CHECK_STATE.json').write_text(json.dumps(state,indent=2)+'\n')
print(json.dumps({'verdict':'PASS','reviewed_modules':len(modules),
                  'theorem_declarations':audit['details']['theorems_audited'],
                  'hashed_files':len(sources),'generated_at':now,
                  'report':str(out/'PROOF_AUDIT.md')},indent=2))
