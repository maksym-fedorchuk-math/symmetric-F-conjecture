# One-pointed F-conjecture through genus 49

In characteristic different from 2, the one-pointed F-conjecture for `Mbar_{g,1}` holds through genus 49 by the Gibney–Keel–Morrison reduction and the attaching-map argument in the [through-42 companion](../one-pointed-through-42/). This package extends the [through-48 result](../one-pointed-through-48/).

Repeated ordinary masses reduce by equal-mass ascent. At most seven distinct ordinary masses are covered by Strong F through eight markings, including the distinguished block. There are 89 strict eight-part ordinary lists of sum 49. The proved uniform family covers 26, and the remaining 63 are verified here. All five strict nine-part ordinary lists are also verified. Ten distinct positive ordinary masses first occur at sum 55.

| Range | Certificates | Proper cuts | Singleton equalities | Nonnegative rational terms |
| --- | ---: | ---: | ---: | ---: |
| Genus 49 | 68 | 18,003 | 617 | 800,084 |
| Through genus 49 | 218 | 56,688 | 1,974 | 2,419,867 |

All five ten-block witnesses use all 362,880 oriented cyclic orders with the distinguished block fixed. Of the other witnesses, 39 use all cyclic orders, 23 use one restriction, and one uses two. The case with ordinary masses `(1,2,3,4,6,10,11,12)` uses masks 19 and 69.

## Replay

From this directory run `node verify.mjs`. The verifier uses the Node.js standard library and exact integer arithmetic. It checks the attaching-list census, every proper cut, every singleton equality, and the coefficients in every coordinate. The output should match [replay.jsonl](replay.jsonl). The optional `--full-cyclic` flag explicitly enumerates all cyclic orders for unrestricted cases.
