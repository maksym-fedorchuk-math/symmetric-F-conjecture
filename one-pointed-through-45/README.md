# The one-pointed F-conjecture through genus 45

The [one-pointed theorem through genus 43](../one-pointed-through-43/) extends to genus 45. For $1\le g\le45$ in characteristic different from $2$, every F-nef divisor on $\overline M_{g,1}$ is nef. This is distinct from the symmetric sweep on $\overline M_{0,n}$.

## Exhaustion

The [geometric reduction](../one-pointed-through-42/#reduction-to-the-finite-checks) uses the GKM bridge, stratal boundary effectivity, and the equal-part ascent for ordinary blocks. Retain the distinguished block and merge repeated ordinary sizes. At most seven distinct ordinary blocks are covered by the known Strong F cases on at most eight markings. Ten distinct ordinary sizes would require at least 55 ordinary labels. Thus at these genera the only new cases have eight or nine distinct ordinary sizes, with their total at most $g$.

At ordinary total 44 there are 22 strict eight-part lists; ten use the [published uniform family](https://hexagonmath.org/pdf/2612.00361v1#page=2) and the other twelve are certified here. At ordinary total 45 there are 29 strict eight-part lists; fifteen are uniform and the other fourteen are certified here. The only new nine-part list is $(1,2,3,4,5,6,7,8,9)$, of total 45, with distinguished mass 45. Its ten-block graph uses all 362,880 cyclic orders and verifies 501 proper cuts and ten singleton equalities. The earlier companion covers all smaller ordinary totals. The attached graph depends only on the rooted coefficient function up to the ordinary total, so the same certificates apply when unused ordinary labels lie in the distinguished block.

## Replay

From the repository root:

~~~sh
node one-pointed-through-43/verify.mjs
node one-pointed-through-45/verify.mjs
~~~

The new verifier checks the census and replays all 27 new certificates. Its default graph construction counts cyclic orders for an unrestricted edge by enumerating the subsets $R$ between its endpoints, weighted by $|R|!(k-2-|R|)!$ on $k$ vertices. For the four restricted records it enumerates the eligible cyclic orders directly, keeping orders with at most four transitions across each prescribed cut. Pass `--full-cyclic` to enumerate all eligible orders even for the unrestricted cases. Both modes check the exact cut identities coefficient by coefficient, with integer arithmetic and no external libraries. Restrictions and masses are specified in [verify.mjs](verify.mjs); the files use the same encoding as the earlier companion, with each certificate in a single file.

The new [replay output](replay-output.jsonl) contains 6,897 proper cuts, 244 singleton equalities and 277,017 rational terms. The cumulative totals are 38 certificates, 9,603 proper cuts, 343 singleton equalities and 379,540 rational terms. No release tag is needed to replay the companion from this checkout.
