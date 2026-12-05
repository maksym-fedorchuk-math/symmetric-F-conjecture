# The one-pointed F-conjecture through genus 42

For $1\le g\le42$ in characteristic different from $2$, every F-nef divisor on $\overline M_{g,1}$ is nef. This directory supplies the additional certificates and the reduction for the one-pointed statement. It is separate from the symmetric certificate sweep and does not change any release tag.

## Exact replay

From this directory run:

~~~sh
node verify.mjs
~~~

The verifier uses only the Node.js standard library and integer arithmetic. It enumerates the strict eight-part lists of each ordinary total from 36 through 42, identifies the uniform cases, and verifies every remaining cut identity in the full coefficient space. It constructs the graph anew by enumerating all $8!=40{,}320$ cyclic orders with one vertex fixed. The certificate files store the nonnegative rational coefficients of the rooted F-inequalities. The concatenated segments encode cut mask, term count, and triples (zero-based row index, numerator, denominator), in unsigned base-32 varints using the standard base64 alphabet and a continuation bit of value 32. The row order is increasing lexicographic order on triples $1\le a\le b\le c$ with $a+b+c\le h$.

The expected output is in [replay-output.jsonl](replay-output.jsonl): six lists, 1,476 proper cuts, 54 singleton equalities, and 54,787 rational terms. Four of the lists occur for the first time at genus 42.

## Reduction to the finite checks

The [Gibney–Keel–Morrison bridge theorem, (0.3)](https://arxiv.org/pdf/math/0006208#page=2) reduces the assertion to nefness of $S_g$-invariant F-nef divisors on $\overline M_{0,g+1}$, with $S_g$ permuting the ordinary marks and fixing the distinguished mark. The genus-one moduli space is a curve and the genus-two flag space is a point. For the genus-zero assertion, it suffices to show that the restriction to every attaching spine is an effective rational boundary class, by the stratal nef criterion. One may work with rational classes and then use continuity.

Use the signed boundary convention that a singleton split represents $-\psi_i$. Average the signed thresholds over $S_g$. A cut is indexed by the side not containing the distinguished mark and has threshold $f(s)$, where $s$ is the number of ordinary marks on that side and $f(0)=0$. On an attaching spine, the thresholds are obtained by summing the ordinary block sizes on that side, including for singleton cuts in the signed convention. If $a,b,c$ are positive and $a+b+c\le g$, the root lies on the fourth branch, and F-nefness gives
$$
f(a)+f(b)+f(c)+f(a+b+c)-f(a+b)-f(a+c)-f(b+c)\ge0.
$$
These inequalities include the case $a+b+c=g$.

The [Effective Boundary Lemma and ascent argument](https://arxiv.org/html/2507.12434v2#S5) apply to two ordinary blocks of equal size, without permuting the distinguished block. In detail, write $b(T)$ for the threshold of a cut. Merge two equal ordinary blocks $A,B$. Split each incident edge of the merged vertex in half and add the edge $AB$ of weight $b(A)-b(A\cup B)/2$. This preserves cuts keeping $A,B$ together and gives the required singleton degrees. On a cut separating them, with one side $S\cup A$, the F-inequality on the four branches $A,B,S,(S\cup A\cup B)^c$ gives
$$
2b(S\cup A)\le 2b(A)+b(S)+b(S\cup A\cup B)-b(A\cup B).
$$
If one of the last two branches is empty, this is equality by symmetry and complementarity. Thus the split preserves feasibility of all cuts.

Merge equal ordinary blocks until their sizes are distinct. At most seven ordinary blocks are covered by [Strong F through eight markings](https://arxiv.org/html/2507.12434v2#S1). Nine distinct positive sizes require at least 45 ordinary labels. Hence only eight distinct ordinary blocks and one distinguished block need further checks.

### Using the uniform family

For such a list let $h$ be the sum of its ordinary sizes. Only $f$ on $[0,h]$ is used. For $0\le s\le2h$, put $m(s)=\min(s,2h-s)$ and set $F(s)=f(m(s))-C m(s)$. This is a symmetric F-nef coefficient function for sufficiently large rational $C\ge0$. For an ordered positive four-part partition $a\le b\le c\le d$ of $2h$, if $d\ge h$ its F-degree is exactly the rooted inequality above. If $d<h$, the F-degree of $-m$ is $\min(2h-2d,2a)>0$ (split at $b+c=h$), so a single $C$ handles the finitely many remaining tests.

Use the eight ordinary sizes and a distinguished mass $h$ as the nine masses at total $2h$. When the ordinary sizes contain $d,2d,3d,4d,5d$ for some positive $d$, [Theorem 1.3 of the through-74 paper](https://hexagonmath.org/pdf/2612.00361v1#page=2) gives an effective boundary representative on this spine. Its thresholds are $f(s)-Cs$. Adding $C a_i$ to the edge between ordinary vertex $i$ of mass $a_i$ and the distinguished vertex restores $f(s)$ on every cut, including singleton cuts. This works even when $h<g$.

The remaining lists do not require the symmetric extension: the supplied certificates use the rooted inequalities above directly, with the distinguished mass set to $h$ and total $2h$ in the cyclic graph formula. Across ordinary totals 36–42 there are 30 strict lists, 24 uniform and six checked explicitly. This exhausts the attaching restrictions and finishes the bridge argument.
