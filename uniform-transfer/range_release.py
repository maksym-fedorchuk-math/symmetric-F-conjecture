"""Package a flat, consistent resumable 67--70 checkpoint and per-total inventories."""
import json
import tempfile
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
from shutil import copyfileobj
import run
import release

def combined():
    out=run.ROOT.parent/'symmetric-f-releases'
    out.mkdir(exist_ok=True)
    name='symmetric-f-67-70-regeneration.zip'
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        tmp=Path(tmp)
        done=[];details={}
        with ZipFile(tmp/name,'w',ZIP_DEFLATED,compresslevel=1,allowZip64=True) as dest:
            for n in range(67,71):
                src=run.ROOT if n<69 else run.ROOT.parent/'f-independent'/str(n)
                release.build(n,src,tmp)
                inner=tmp/f'symmetric-f-{n}-checkpoint.zip'
                with ZipFile(inner) as inp:
                    for item in inp.namelist():
                        if item=='checkpoint.json':
                            data=json.loads(inp.read(item));details[str(n)]=data
                            if data['remaining']==[]:done.append(n)
                        elif item.startswith('n') and item.endswith('.sqlite') or n==67:
                            with inp.open(item) as a,dest.open(item,'w',force_zip64=True) as b:
                                copyfileobj(a,b,1024*1024)
                inner.unlink()
            dest.writestr('coverage.json',json.dumps(details,indent=2))
            dest.writestr('REPLAY.txt','Run python -Bu research.py audit FIRST LAST --workers 3 on complete totals. To fill any missing tuples, use python -Bu research.py resume 67 70 --workers 3. coverage.json records all missing keys and measured times by length and phase. The inherited README describes the original 71-80 driver; use research.py for these totals.\n')
        with ZipFile(tmp/name) as z:
            if z.testzip():raise ValueError('archive CRC')
        (tmp/name).replace(out/name)
    print(name,'complete totals',done,release.digest(out/name),flush=True)

if __name__=='__main__':combined()
