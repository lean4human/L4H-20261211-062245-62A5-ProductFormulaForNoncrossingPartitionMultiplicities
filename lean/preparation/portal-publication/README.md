# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Product formula for noncrossing-partition multiplicities

## Original statement

    For a noncrossing partition $\pi$ of $\{1,\dots,n\}$, join successive elements of each block by arcs; an arc $(a,b)$ is active before vertex $i$ if $a<i\le b$. Let $H_i$ be the number of active arcs before $i$, $\ell_j=\#\{i:H_i=j\}$, and let $g_j$ be the number of vertices $i$ having a predecessor $a$ (arc $(a,i)$) whose left endpoint has rank $j$ among the left endpoints of the arcs active before $i$ (ranks start at 1, in increasing order). With $p=\max_i H_i$, put $z(\pi)=(\ell_0,g_1,\ell_1-g_1,\dots,g_p,\ell_p-g_p)$, deleting the last coordinate exactly when it is $0$. Let $N(\kappa)=\#\{\pi: z(\pi)=\kappa\}$. Then for every $n\ge1$ and every composition $\kappa=(\kappa_1,\dots,\kappa_m)$ of $n$, $N(\kappa)=\prod_{i=1}^{m-1}\binom{\kappa_i+\kappa_{i+1}-1}{\kappa_{i+1}}$ (empty product $=1$); in particular $N(\kappa)>0$.

## Source or original work

    The cited manuscript, version 3.

## Definitions and assumptions

    None beyond kappa being a positive composition of n.
