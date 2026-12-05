# One-pointed F-conjecture through genus 50

In characteristic different from 2, the one-pointed F-conjecture for `Mbar_{g,1}` holds through genus 50 by the Gibney–Keel–Morrison reduction and the attaching-map argument in the [through-42 companion](../one-pointed-through-42/). This package extends the [through-49 result](../one-pointed-through-49/).

Repeated ordinary masses reduce by equal-mass ascent. At most seven distinct ordinary masses are covered by Strong F through eight markings, counting the distinguished block. There are 116 strict eight-part ordinary lists of sum 50. The uniform family covers 28, and this package verifies the other 88 and all seven strict nine-part ordinary lists. Ten distinct positive ordinary masses first occur at sum 55.

| Range | Certificates | Proper cuts | Singleton equalities | Nonnegative rational terms |
| --- | ---: | ---: | ---: | ---: |
| Genus 50 | 95 | 25,155 | 862 | 1,136,419 |
| Through genus 50 | 313 | 81,843 | 2,836 | 3,556,286 |

All seven ten-block witnesses use all 362,880 oriented cyclic orders with the distinguished block fixed. Among the nine-block witnesses, 85 use all cyclic orders and 3 use one restriction. The restricted cases are below. Masks use the bit positions in the ordered list, beginning at zero.

| Ordinary masses | Restriction mask | Remaining oriented orders |
| --- | ---: | ---: |
| 1, 2, 3, 4, 6, 7, 13, 14 | 63 | 25,920 |
| 1, 2, 3, 4, 6, 8, 12, 14 | 250 | 25,920 |
| 1, 2, 3, 5, 6, 10, 11, 12 | 133 | 25,920 |

## Replay

Run `node verify.mjs` from this directory. The verifier uses only the Node.js standard library and exact integer arithmetic. It checks the attaching-list census, all proper cuts, all singleton equalities and each coefficient of every cut identity. The expected output is in [replay.jsonl](replay.jsonl). The optional `--full-cyclic` flag enumerates orders explicitly for the unrestricted cases.
