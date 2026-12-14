# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Generalized action graphs for the second diagonal of Catalan’s triangle

## Original statement

    Let $C(r,k)$ denote the entry in row $r$ and column $k$ of Catalan’s triangle. The second diagonal in the paper has entries
    
    $$
    s_n=C(n+2,n)=\frac{3}{n+3}\binom{2n+2}{n},\qquad n\in\mathbb{N}.
    $$
    
    Does there exist a sequence $(G_n)_{n\ge 0}$ of finite directed labeled rooted trees satisfying all three conditions below?
    
    1. The graph $G_0$ has one vertex labeled $0$ and no edges. For every $n\ge 1$, the graph $G_n$ retains the old vertices, edges and labels of $G_{n-1}$ and adds exactly $s_n$ distinct vertices, all labeled $n$.
    2. For every $n\ge 0$ and every vertex $v$ of $G_n$, there exists $k\in\{0,\ldots,n\}$ and an isomorphism $\phi$ from $G_k$ onto the subtree of $G_n$ rooted at $v$. It maps the root of $G_k$ to $v$, preserves directed edges in both directions, and shifts every label by the label of $v$. Writing $\lambda$ for the vertex labels, for every $u\in V(G_k)$ it satisfies
       $$
       \lambda(\phi(u))=\lambda(u)+\lambda(v).
       $$
    3. For every $n\ge 0$, each leaf of $G_n$ has label $n$.

## Source or original work

    Drew Caldwell, Ali Cochran, Nathan Glisson, Bryce Jennings, Katy McDicken, Luke Proctor, Sarah Klanderman, and Amelia Tebbe. Catalan Number Sequences and Generalized Action Graphs. arXiv:2507.22719v1, 30 July 2025. DOI 10.48550/arXiv.2507.22719. Section 3.2, printed page and PDF page 13, the unnumbered question after the proof of Proposition 3.7.

## Definitions and assumptions

    The natural numbers include $0$. All labels are natural numbers. Edges point from parents to children. The subtree rooted at $v$ is the induced graph on $v$ and all vertices reachable from $v$ by a directed path. A leaf is a vertex with no outgoing edge.
