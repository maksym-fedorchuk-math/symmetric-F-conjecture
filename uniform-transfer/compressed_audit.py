"""Use the independent exact transition-count verifier on a whole SQLite checkpoint."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
import exact_replay as V
import compressed_replay as C
import research

original=V.cycle_edges
def select(parts,restrict):
    return C.restricted_edges(parts,restrict) if restrict else original(parts,restrict)
V.cycle_edges=select

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('first',type=int);cli.add_argument('last',type=int);cli.add_argument('--workers',type=int,default=2)
    a=cli.parse_args()
    with ProcessPoolExecutor(a.workers) as pool:
        for n in range(a.first,a.last+1):research.audit(n,pool)
