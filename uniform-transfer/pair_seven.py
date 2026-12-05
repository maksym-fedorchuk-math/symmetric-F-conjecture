from pathlib import Path
import gzip
import json
import adjacent_pair as A
import exact_replay as V
import replay_pair
for p in V.partitions(71,11):
    path=Path('pair-'+ '-'.join(map(str,p))+'.json.gz')
    obj=A.discover(p)
    A.replay(obj)
    path.write_bytes(gzip.compress(json.dumps(obj,separators=(',',':')).encode(),mtime=0))
    if not obj[2]:print(p,replay_pair.replay(path),flush=True)
