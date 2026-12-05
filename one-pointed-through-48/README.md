# One-pointed F-conjecture through genus 48

In characteristic different from 2, the one-pointed F-conjecture for `Mbar_{g,1}` follows through genus 48 by the Gibney–Keel–Morrison reduction and the attaching-map argument in the [through-42 companion](../one-pointed-through-42/). This extends the [through-47 package](../one-pointed-through-47/), separately from the unpointed symmetric sweep.

Repeated ordinary masses reduce by equal-mass ascent. At most seven distinct ordinary masses are covered by the results on at most eight blocks, including the distinguished block. Of the 70 strict eight-part ordinary lists of sum 48, 21 contain the uniform core `(d,2d,3d,4d,5d)` and the remaining 49 are verified here. All three strict nine-part ordinary lists are also verified. Ten distinct positive ordinary parts first occur at sum 55.

All 52 new certificates use the full cyclic-order average: 40,320 oriented orders for each nine-block list and 362,880 for each ten-block list, with the distinguished block held fixed.

| Range | Certificates | Proper cuts | Singleton equalities | Nonnegative rational terms |
|:--|--:|--:|--:|--:|
| Genus 48 | 52 | 13,557 | 471 | 585,950 |
| Through genus 48 | 150 | 38,685 | 1,357 | 1,619,783 |

## Replay

Run `node verify.mjs` in this directory. The verifier checks the census and every coordinate of the exact rational certificates. See [the expected output](replay.jsonl). With `node verify.mjs --full-cyclic`, it enumerates the cyclic orders explicitly instead of summing by arc subsets.
