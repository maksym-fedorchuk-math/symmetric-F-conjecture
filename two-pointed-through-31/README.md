# A two-pointed extension through genus 31

By the Gibney–Keel–Morrison bridge theorem, in characteristic different from 2 it suffices to prove the F-conjecture on the flag space with g ordinary labels and two fixed labels A and B. Work on its genus-zero cover with an S_g-invariant F-nef divisor and use the signed cut convention, including -psi on singletons. On an attaching spine, two blocks containing only ordinary marks and having equal size can be merged and then split again by the Effective Boundary Lemma. The permutation exchanging these two blocks fixes A and B, so the same cut identity as in the one-pointed argument applies.

After merging equal ordinary blocks, if A and B lie on one block, nine total blocks require eight distinct positive ordinary sizes, whose minimum sum is 36. If A and B lie on separate blocks, nine total blocks require seven distinct positive ordinary sizes, whose minimum sum is 28. Ten total blocks still require at least 36 ordinary marks. Strong F through eight therefore handles all spines with eight or fewer blocks. The remaining spines consist of seven strictly increasing positive ordinary sizes and two special blocks. Their ordinary masses are nonnegative and sum to the remaining ordinary marks. We order the two special masses up to exchanging A and B. The assertion applies to every divisor, so transport by this relabeling also covers the exchanged case. There are one, two, five and nine exceptional lists at genera 28, 29, 30 and 31 respectively. [Gibney–Keel–Morrison, (0.3)](https://arxiv.org/pdf/math/0006208#page=2) · [Fedorchuk–Mellit, Strong F through eight and equal-mass ascent](https://arxiv.org/html/2507.12434v2)

Orient a cut away from A and write its threshold as f_0(s) if B is absent and f_1(s) if B is present, with s the number of ordinary marks. The ambient coefficient space has 2g+1 coordinates, including the signed singleton thresholds. The first type of rooted F-inequality has B with A and the three other branches have positive ordinary counts a≤b≤c. All terms use f_0. In the second type, the first non-root branch contains B and has a≥0 ordinary marks. The remaining two branches have 1≤b≤c. The first-branch, first-and-second, first-and-third and three-branch union terms use f_1. All other terms use f_0. Both types allow a+b+c≤g because A is on the last branch. This gives 2,565, 2,845, 3,145 and 3,465 rows at the four genera.

The graph certificate averages cyclic complete-graph edge weights over oriented orders fixing A. For an edge i–j and arc interior S use half of f(S+i)+f(S+j)−f(S)−f(S+i+j), with f evaluating the signed split in the chosen orientation. Complementarity gives the same formula on the other arc. A cut restriction selects the cyclic orders for which that cut has at most four circular transitions. For more than one restriction, the eligible orders satisfy each one.

For genus 31, 5 witnesses use all 40,320 oriented cyclic orders. The remaining rows use the following masks, with bit positions indexed from zero in the ordered list of blocks used in the verifier.

| Ordinary masses | Ordinary masses on the two fixed-mark blocks | Restriction masks | Orders |
| --- | --- | --- | ---: |
| 1, 2, 3, 4, 5, 6, 8 | 2, 0 | 21 | 25,920 |
| 1, 2, 3, 4, 5, 6, 8 | 1, 1 | 21 | 25,920 |
| 1, 2, 3, 4, 5, 6, 10 | 0, 0 | 63, 87 | 12,672 |
| 1, 2, 3, 4, 6, 7, 8 | 0, 0 | 37 | 25,920 |

The graph cut minus its signed target is a nonnegative rational sum of the rooted F inequalities. At genus 31 the verifier checks 2,214 proper cuts, 81 singleton equalities and 113,956 nonnegative rational terms. Cumulatively it checks all 4,182 proper cuts and 153 singleton equalities, with 211,811 terms, in 17 witnesses. The verifier reconstructs every graph by explicit oriented permutations from the saved witnesses. The verifier also checks the attaching-list census. All attaching pullbacks therefore have effective rational boundary representatives, and the stratal nefness argument gives the two-pointed F-conjecture through genus 31 in characteristic different from 2.

## Why equal ordinary blocks can be merged

Let $U,V$ be ordinary blocks of equal size and $W=U\cup V$ the merged block. Given a valid weighted graph on the coarse spine, retain the other edges and split each edge incident to $W$ equally between $U$ and $V$. Give the new edge $UV$ weight $f(U)-f(W)/2$, where $f$ is the signed cut threshold.

A cut keeping $U,V$ together is unchanged. For a proper cut with sides $X\cup U$ and $Y\cup V$, the new cut weight is half the sum of the coarse cut weights at $X$ and at $Y$, plus the $UV$ edge. Hence it is at least
$$
\frac{f(X)+f(Y)+2f(U)-f(W)}2\ \ge\ f(X\cup U).
$$
The last inequality is the F-inequality for $X,Y,U,V$, using symmetry exchanging $U,V$ and fixing both distinguished marks. The singleton equalities follow from the coarse degree equalities and the chosen $UV$ weight.

## Replay

Run `node verify.mjs` in this directory. The verifier regenerates the reduced census, explicitly enumerates the eligible cyclic orders, and checks the rational certificate identities with exact integer arithmetic. The expected output is in [replay.jsonl](replay.jsonl).
