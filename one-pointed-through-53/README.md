# One-pointed F-conjecture through genus 53

In characteristic different from 2, the one-pointed F-conjecture for `Mbar_{g,1}` holds through genus 53 by the Gibney–Keel–Morrison reduction and the attaching-map argument in the [through-42 companion](../one-pointed-through-42/). This package extends the [through-52 result](../one-pointed-through-52/).

Repeated ordinary masses reduce by equal-mass ascent. At most seven distinct ordinary masses are covered by Strong F through eight markings, counting the distinguished block. There are 230 strict eight-part ordinary lists of sum 53. The uniform family covers 42, and this package verifies the other 188 and all twenty-two strict nine-part ordinary lists. Ten distinct positive ordinary masses first occur at sum 55.

| Range | Certificates | Proper cuts | Singleton equalities | Nonnegative rational terms |
| --- | ---: | ---: | ---: | ---: |
| Genus 53 | 210 | 57,270 | 1,912 | 2,764,715 |
| Through genus 53 | 810 | 216,345 | 7,357 | 9,932,774 |

Of the 210 witnesses, 128 use the full cyclic average, 74 use one cut restriction, and 8 use two cut restrictions. Of the 22 ten-block witnesses, 20 use the full average, 2 use one restriction, and 0 use two. Each restriction keeps only the cyclic orders for which the selected cut has at most four transitions.

## Replay

Run `node verify.mjs` from this directory. The verifier uses the Node.js standard library and exact integer arithmetic. It checks the attaching-list census, all proper cuts, all singleton equalities and every coefficient of each cut identity. The expected output is in [replay.jsonl](replay.jsonl). The optional `--full-cyclic` flag explicitly enumerates orders for unrestricted cases.
