# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gerling’s multiorbital-to-orbital question for bivariate chromatic polynomials

## Original statement

    Let $G$ be a finite group acting faithfully by graph automorphisms on each of two finite simple undirected graphs $\Gamma_1$ and $\Gamma_2$. For $g\in G$, the quotient $\Gamma_i/g$ has one vertex for each cycle of $g$ on $V(\Gamma_i)$. Project the edges to the quotient, retaining loops and merging parallel edges.
    
    Write $P_\Lambda(x,y)$ for the bivariate chromatic polynomial of a graph $\Lambda$. For integers $0\le y\le x$, it counts colorings with $x$ available colors, of which $y$ are designated proper. An edge may have both vertices assigned the same color only if that color lies outside the designated set. The same rule applies to loops.
    
    The orbital polynomial for $H\le G$ and the multiorbital polynomial for $G$ are given by
    $$
    \begin{aligned}
    OP_{\Gamma_i,H}(x,y)&=\frac{1}{|H|}\sum_{h\in H}P_{\Gamma_i/h}(x,y),\\
    F_{\Gamma_i}(G;x,y)&=\sum_{H\le G}OP_{\Gamma_i,H}(x,y).
    \end{aligned}
    $$
    
    Does the polynomial identity $F_{\Gamma_1}(G;x,y)=F_{\Gamma_2}(G;x,y)$ always imply the polynomial identity $OP_{\Gamma_1,G}(x,y)=OP_{\Gamma_2,G}(x,y)$?

## Source or original work

    Melanie Gerling, The Multiorbital Bivariate Chromatic Polynomial: A Subgroup-Lattice Refinement, arXiv:2609.01866v5, 5 November 2026. Conclusion, p. 25, the paragraph beginning “Furthermore, the converse relation”. The same question appears in the last paragraph of §1, p. 4, and at the close of the abstract, p. 1. Definitions are in §2.1, p. 4, and Definition 3.8, p. 11.

## Definitions and assumptions

    Each action is given by an injective homomorphism $G\to\operatorname{Aut}(\Gamma_i)$. Both graphs may be arbitrary finite simple graphs. The equalities are in $\mathbb{Q}[x,y]$.
