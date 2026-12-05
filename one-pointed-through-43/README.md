# The one-pointed F-conjecture through genus 43

The theorem of the [through-42 companion](../one-pointed-through-42/) extends to genus 43: every F-nef divisor on $\overline{M}_{g,1}$ is nef for $1\le g\le43$ in characteristic different from $2$. The underlying reduction, equal-part ascent and GKM bridge are unchanged. Since $43<1+2+\cdots+9=45$, the only lists beyond the Strong F base cases still have eight distinct ordinary blocks and a distinguished block.

Of the 15 strict eight-part lists of ordinary total 43, ten are covered by [the uniform family](https://hexagonmath.org/pdf/2612.00361v1#page=2). The five remaining lists are as follows. In all five cases the distinguished mass is 43.

| Certificate | Ordinary masses | Cyclic orders | Proper cuts | Singleton equalities |
| --- | --- | ---: | ---: | ---: |
| g43-1 | 1, 2, 3, 4, 6, 7, 8, 12 | 25,920 | 246 | 9 |
| g43-2 | 1, 2, 3, 4, 6, 7, 9, 11 | 40,320 | 246 | 9 |
| g43-3 | 1, 2, 3, 5, 6, 7, 8, 11 | 40,320 | 246 | 9 |
| g43-4 | 1, 2, 3, 5, 6, 7, 9, 10 | 40,320 | 246 | 9 |
| g43-5 | 1, 3, 4, 5, 6, 7, 8, 9 | 40,320 | 246 | 9 |

For g43-1, average only over cyclic orders with at most four transitions across the cut whose ordinary side is the three masses $(1,3,7)$ (mask 37 in the displayed order). A transition is an adjacent pair, including the wraparound pair, with exactly one vertex on that side. The equal average over all orders is not a valid certificate for this list: the rooted F-nef function encoded in the verifier gives slack $-1/7$ on this cut. The restricted average gives $41/12$ for the same function and has exact nonnegative-combination certificates for all 246 proper cuts. The other four lists use the unrestricted average.

## Replay

Run the following from a checkout of this repository, keeping both one-pointed directories:

~~~sh
node one-pointed-through-43/verify.mjs
~~~

The script uses integer arithmetic and no external dependencies beyond Node.js. It enumerates the census through 43, reads the six earlier certificates from the sibling directory, and checks one exact nonnegative rational combination per proper cut, plus all singleton degree identities. It also checks that the diagnostic function is rooted F-nef and reproduces both slack values. See [replay-output.jsonl](replay-output.jsonl) for the expected output. The five new certificates supply 1,230 cuts and 45 singleton equalities; the cumulative totals are 11 certificates, 2,706 cuts, 99 singleton equalities, and 102,523 rational terms.

This companion concerns the one-pointed result only and does not change the symmetric releases.
