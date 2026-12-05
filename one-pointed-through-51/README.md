# One-pointed F-conjecture through genus 51

In characteristic different from 2, the one-pointed F-conjecture for `Mbar_{g,1}` holds through genus 51 by the Gibney–Keel–Morrison reduction and the attaching-map argument in the [through-42 companion](../one-pointed-through-42/). This package extends the [through-50 result](../one-pointed-through-50/).

Repeated ordinary masses reduce by equal-mass ascent. At most seven distinct ordinary masses are covered by Strong F through eight markings, counting the distinguished block. There are 146 strict eight-part ordinary lists of sum 51. The uniform family covers 34. This package verifies the other 112 and all eleven strict nine-part ordinary lists. Ten distinct positive ordinary masses first occur at sum 55.

| Range | Certificates | Proper cuts | Singleton equalities | Nonnegative rational terms |
| --- | ---: | ---: | ---: | ---: |
| Genus 51 | 123 | 33,063 | 1,118 | 1,530,601 |
| Through genus 51 | 436 | 114,906 | 3,954 | 5,086,887 |

The full cyclic average works in 78 cases. A single restriction works in 43, and two restrictions work in 2. Of the eleven ten-block witnesses, 10 use the full average, 1 use one restriction, and 0 use two. Masks are indexed by the ordered list of masses and select a cut where eligible circular orders have at most four transitions.

## Replay

Run `node verify.mjs` from this directory. The verifier uses the Node.js standard library and exact integer arithmetic. It checks the attaching-list census, all proper cuts, all singleton equalities and every coefficient of each cut identity. The expected output is in [replay.jsonl](replay.jsonl). The optional `--full-cyclic` flag enumerates orders explicitly for unrestricted cases.
