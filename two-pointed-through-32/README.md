# A two-pointed extension through genus 32

By the Gibney–Keel–Morrison bridge theorem, in characteristic different from 2 it suffices to prove the F-conjecture on the flag space with g ordinary labels and two fixed labels A and B. Work on its genus-zero cover with an S_g-invariant F-nef divisor and use the signed cut convention, including -psi on singletons. On an attaching spine, two blocks containing only ordinary marks and having equal size can be merged and then split again by the Effective Boundary Lemma. The permutation exchanging these two blocks fixes A and B, so the same cut identity as in the one-pointed argument applies.

After merging equal ordinary blocks, if A and B lie on one block, nine total blocks require eight distinct positive ordinary sizes, whose minimum sum is 36. If A and B lie on separate blocks, nine total blocks require seven distinct positive ordinary sizes, whose minimum sum is 28. Ten total blocks still require at least 36 ordinary marks. Strong F through eight therefore handles all spines with eight or fewer blocks. The remaining spines consist of seven strictly increasing positive ordinary sizes and two special blocks. Their ordinary masses are nonnegative and sum to the remaining ordinary marks. We order the two special masses up to exchanging A and B. The assertion applies to every divisor, so transport by this relabeling also covers the exchanged case. There are one, two, five, nine and seventeen exceptional lists at genera 28, 29, 30, 31 and 32 respectively. [Gibney–Keel–Morrison, (0.3)](https://arxiv.org/pdf/math/0006208#page=2) · [Fedorchuk–Mellit, Strong F through eight and equal-mass ascent](https://arxiv.org/html/2507.12434v2)

Orient a cut away from A and write its threshold as f_0(s) if B is absent and f_1(s) if B is present, with s the number of ordinary marks. The ambient coefficient space has 2g+1 coordinates, including the signed singleton thresholds. The first type of rooted F-inequality has B with A and the three other branches have positive ordinary counts a≤b≤c. All terms use f_0. In the second type, the first non-root branch contains B and has a≥0 ordinary marks. The remaining two branches have 1≤b≤c. The first-branch, first-and-second, first-and-third and three-branch union terms use f_1. All other terms use f_0. Both types allow a+b+c≤g because A is on the last branch. This gives 2,565, 2,845, 3,145 and 3,465 rows at genera 28–31, and 3,806 rows at genus 32.

The graph certificate averages cyclic complete-graph edge weights over oriented orders fixing A. For an edge i–j and arc interior S use half of f(S+i)+f(S+j)−f(S)−f(S+i+j), with f evaluating the signed split in the chosen orientation. Complementarity gives the same formula on the other arc. A cut restriction selects the cyclic orders for which that cut has at most four circular transitions. For more than one restriction, the eligible orders satisfy each one.

At genus 32, 8 witnesses use all 40,320 oriented cyclic orders. The remaining rows have the following masks. Bit positions begin at zero in the verifier's ordered list of blocks.

| Ordinary masses | Ordinary masses on fixed-mark blocks | Restrictions | Orders |
| --- | --- | --- | ---: |
| 1, 2, 3, 4, 5, 6, 8 | 3, 0 | 21 | 25,920 |
| 1, 2, 3, 4, 5, 6, 8 | 2, 1 | 21 | 25,920 |
| 1, 2, 3, 4, 5, 6, 9 | 2, 0 | 7 | 25,920 |
| 1, 2, 3, 4, 5, 7, 8 | 2, 0 | 7 | 25,920 |
| 1, 2, 3, 4, 5, 7, 8 | 1, 1 | 7 | 25,920 |
| 1, 2, 3, 4, 5, 6, 10 | 1, 0 | 63, 87 | 12,672 |
| 1, 2, 3, 4, 6, 7, 8 | 1, 0 | 37 | 25,920 |
| 1, 2, 3, 4, 5, 6, 11 | 0, 0 | 63 | 25,920 |
| 1, 2, 3, 4, 5, 7, 10 | 0, 0 | 61 | 20,160 |

The graph cut minus its signed target is a nonnegative rational sum of the rooted F inequalities. All 4,182 new proper cuts and 153 singleton equalities replayed with 221,385 nonnegative rational terms. Including the previous genera, the verifier checks 34 witnesses, 8,364 proper cuts, 306 singleton equalities and 433,196 terms. Each genus-32 witness was read from storage and verified independently by explicitly enumerating oriented orders. The verifier checks the census separately. Thus all attaching pullbacks have effective rational boundary representatives, and the stratal nefness argument gives the two-pointed F-conjecture through genus 32 in characteristic different from 2.

## Replay

Run `node verify.mjs` after placing the witness files in `certificates/`. Compare the output with [replay.jsonl](replay.jsonl). The [through-31 companion](../two-pointed-through-31/) records the previous frontier.
