# One-pointed F-conjecture through genus 52

In characteristic different from 2, the one-pointed F-conjecture for `Mbar_{g,1}` holds through genus 52 by the Gibney–Keel–Morrison reduction and the attaching-map argument in the [through-42 companion](../one-pointed-through-42/). This package extends the [through-51 result](../one-pointed-through-51/).

Repeated ordinary masses reduce by equal-mass ascent. At most seven distinct ordinary masses are covered by Strong F through eight markings, counting the distinguished block. There are 186 strict eight-part ordinary lists of sum 52. The uniform family covers 37, and this package verifies the other 149 and all fifteen strict nine-part ordinary lists. Ten distinct positive ordinary masses first occur at sum 55.

| Range | Certificates | Proper cuts | Singleton equalities | Nonnegative rational terms |
| --- | ---: | ---: | ---: | ---: |
| Genus 52 | 164 | 44,169 | 1,491 | 2,081,172 |
| Through genus 52 | 600 | 159,075 | 5,445 | 7,168,059 |

The full cyclic average works in 156 cases, a single cut restriction in 8, and two cut restrictions in 0. The fifteen ten-block witnesses are distributed as 15 with the full average, 0 with one restriction, and 0 with two. Each restriction keeps only the cyclic orders for which the selected cut has at most four transitions.

## Replay

Run `node verify.mjs` from this directory. The verifier uses the Node.js standard library and exact integer arithmetic. It checks the attaching-list census, all proper cuts, all singleton equalities and every coefficient of each cut identity. The expected output is in [replay.jsonl](replay.jsonl). The optional `--full-cyclic` flag explicitly enumerates orders for unrestricted cases.
