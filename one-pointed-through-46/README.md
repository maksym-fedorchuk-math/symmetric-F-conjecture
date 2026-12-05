# The one-pointed F-conjecture through genus 46

The [one-pointed theorem through genus 45](../one-pointed-through-45/) extends to genus 46: every F-nef divisor on $\overline M_{g,1}$ is nef for $1\le g\le46$ in characteristic different from $2$.

The [geometric reduction](../one-pointed-through-42/#reduction-to-the-finite-checks) is unchanged. Merge repeated ordinary sizes while keeping the distinguished block. The Strong F cases through eight blocks handle at most seven ordinary blocks. Ten distinct ordinary sizes need at least 55 labels. Earlier total sums were checked in the previous companions. At ordinary total 46, there are 40 strict eight-part lists, of which 15 follow from the [uniform family](https://hexagonmath.org/pdf/2612.00361v1#page=2) and 25 are checked here. There is one nine-part list, $(1,2,3,4,5,6,7,8,10)$, with distinguished mass 46. It is the ten-block certificate. These cases exhaust the remaining attaching restrictions; the stratal criterion and GKM then give nefness.

## Replay

From the repository root:

~~~sh
node one-pointed-through-46/verify.mjs
node one-pointed-through-46/verify.mjs --full-cyclic
~~~

Either mode recomputes the census and checks the same exact identities. The default counts cyclic orders using subset factorials, while the second enumerates every cyclic order. None of the new certificates uses a restricted order set. Every nine-block case checks 246 proper cuts and nine singleton equalities, and the ten-block case checks 501 and ten. See [replay-output.jsonl](replay-output.jsonl).

There are 26 new certificates, 6,651 proper cut identities, and 235 singleton equalities. The cumulative totals are 64 certificates, 16,254 cuts and 578 singleton equalities. This companion does not change the symmetric releases.
