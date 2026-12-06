# The two-pointed F-conjecture through genus 36

In characteristic different from 2, the two-pointed F-conjecture holds through genus 36. The [through-35 companion](../two-pointed-through-35/) proves the earlier range and gives the GKM reduction, signed-cut criterion and exact witness construction.

After equal-mass ascent on ordinary-only blocks, first consider spines with A and B in the same block. Gluing a fixed three-pointed tail carrying A and B at one fixed label sends F-curves to F-curves and commutes with permutations of ordinary marks. Thus these spines are covered by the [one-pointed proof through genus 53](../one-pointed-through-53/). With the fixed labels in separate blocks, at most six distinct ordinary sizes are covered by Strong F through eight. Seven distinct ordinary sizes give nine-block spines. Eight distinct ordinary sizes first occur at total 36, as the list (1,2,3,4,5,6,7,8). Nine distinct sizes require at least 45 ordinary marks.

There are 113 nine-block spines. Fixed-block transport reduces 92 of these to previously certified zero-mass lists. The other 21 have zero ordinary mass on both fixed blocks. The unique ten-block spine also has zero ordinary mass on the fixed blocks. Its certificate uses the full average over 362,880 oriented cyclic orders and checks 501 proper cuts, ten singleton equalities and 33,300 nonnegative rational terms.

A cut with two circular transitions has zero slack for that order. For a cut with four transitions, telescoping across its four runs gives the F inequality of the four run masses. Thus the verifier's rational decompositions can be constructed directly for masks with at most four transitions in every eligible order. For the nine-block list (1,2,3,4,5,10,11), this gives exact decompositions on the two-block cuts labeled 129 and 136 in the mixed graph that counts an order once for each restriction family it meets, [30,35,159,224] or [63,95,159,224].

Two transported genus-36 lists come from the earlier five-region proof for the ordinary-only masses (1,2,3,4,6,8,10). One list adds both ordinary marks to a single fixed block. The other adds one to each. The verifier replays all five graph certificates in each transported cover. The certificate tests count the branch replays separately.

The direct list (1,2,3,4,6,8,12) uses a cone cover with 12 regions. Its base graph is certified on the region where its selected cut slacks are nonnegative. Each other graph is certified with the opposite sign of one of those cut slacks. The signs exhaust the F-nef cone.

| Range | Attaching lists | Proper-cut replays | Singleton replays | Nonnegative rational terms |
| --- | ---: | ---: | ---: | ---: |
| Genus 36 | 114 | 32,973 | 1,198 | 1,930,944 |
| Through genus 36 | 296 | 79,713 | 2,908 | 4,509,657 |

## Replay

Keep the [through-33](../two-pointed-through-33/) and [through-35](../two-pointed-through-35/) proof folders as siblings. Run `node verify.mjs` and compare with [replay.jsonl](replay.jsonl). The verifier reads the old witness files from those two folders and the new files from this folder. It checks census coverage and explicitly enumerates all cyclic orders used in each certificate.
