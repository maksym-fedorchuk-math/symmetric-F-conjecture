"""Build the compact formal family and fixed-pair release and check its CRC."""
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile,ZIP_DEFLATED

root=Path(__file__).resolve().parent
out=root.parent/'symmetric-f-releases'/'symmetric-f-uniform-transfer.zip'
patterns=['note-build/research-note.tex','note-build/research-note.pdf','fresh-distribution-audit-67-70.log','fresh-graph-audit-*.log','failed_case.py','discovery-obstruction-*.json','project-replay.log','next-core.log','four-free.log','five-free.log','tight-three.log',
          'five_free_obstruction.py','five-free-exact-obstruction.json','tight-three-exact-obstruction.json',
          'mixture_obstruction.py','replay_mixture_obstruction.py','pointwise.py','pointwise-*json.gz',
          'compressed_replay.py','compressed_audit.py','explicit_replay.py','freeze_graphs.py',
          'specialize_family.py','range_release.py','release.py','fresh-graph-audit-68.log','START_HERE.md','verify_project.py','tight-mixture-*free-*.json.gz','TRANSFER.md','run.py','exact_replay.py','generate.py','single_mask.py','research.py',
          'tail.py','multi_tail.py','replay_tail.py','replay_multi.py','family_coverage.py',
          'family-coverage.json','tail-*.json.gz','multi-*.json.gz','pair*.py',
          'adjacent_pair.py','replay_pair.py','pair-seven.log','pair-*.json*',
          'obstruction.py','replay_obstruction.py','three-free-obstruction.json',
          'fresh-audit*.log','formal_rows.py','replay_weighted.py','mixture_probe.py','family_search.py','mixture*.log','mixture-*json*','obstruction_rounds.py','three-free*.json*','verified_*.json','family_bundle.py']
files=sorted(set(p for pattern in patterns for p in root.glob(pattern) if p.stat().st_size>0))
manifest={}
with ZipFile(out,'w',ZIP_DEFLATED) as z:
    for p in files:
        content=p.read_bytes()
        manifest[p.name]=hashlib.sha256(content).hexdigest()
        z.writestr(p.name,content)
    z.writestr('SHA256SUMS.json',json.dumps(manifest,indent=2))
with ZipFile(out) as z:
    assert z.testzip() is None
print(out,hashlib.sha256(out.read_bytes()).hexdigest())
