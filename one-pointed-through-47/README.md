# One-pointed F-conjecture through genus 47

In characteristic different from 2, the one-pointed F-conjecture for `Mbar_{g,1}` follows through genus 47 by the Gibney–Keel–Morrison reduction and the attaching-map argument in the [through-42 companion](../one-pointed-through-42/). This package extends the [through-46 result](../one-pointed-through-46/). It is separate from the unpointed symmetric sweep on `Mbar_{0,n}`.

Repeated ordinary masses reduce by equal-mass ascent. Up to seven distinct ordinary masses are covered by the results on at most eight blocks, including the distinguished block. Of the 52 strict eight-part ordinary lists of sum 47, 20 contain the uniform core `(d,2d,3d,4d,5d)`; the other 32 are verified here. The two strict nine-part lists are `(1,2,3,4,5,6,7,8,11)` and `(1,2,3,4,5,6,7,9,10)`. Both are certified using all 362,880 orders of the ordinary blocks with the distinguished block fixed. Ten distinct positive ordinary masses first occur at sum 55.

| Range | Certificates | Proper cuts | Singleton equalities | Nonnegative rational terms |
|---|---:|---:|---:|---:|
| Genus 47 | 34 | 8,874 | 308 | 378,392 |
| Through genus 47 | 98 | 25,128 | 886 | 1,033,833 |

## Replay

From this directory, use Node.js:

```sh
node verify.mjs
```

The verifier uses exact integer arithmetic to check the census of attaching lists, every proper cut in each certificate, and the singleton equalities. It checks each rational combination in every coordinate. It rejects an empty set of eligible orders. The expected output is in [replay.jsonl](replay.jsonl). The optional `--full-cyclic` flag enumerates cyclic orders explicitly instead of using a closed-form sum for cases without restrictions.

For example, the ordinary list `(1,2,4,5,6,8,9,12)` uses the single cyclic-order restriction with mask 73 (ordinary masses 1, 5 and 9). This leaves 25,920 orders and verifies all 246 proper cuts and nine singleton equalities.
