# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cameron et al.’s Question 4.17 on equality of fractional zero forcing, zero forcing, and fort numbers

## Original statement

    Does the following equivalence hold for every finite simple graph $G$?
    $$
    Z^*(G)=Z(G)\quad\Longleftrightarrow\quad \mathrm{ft}(G)=Z(G).
    $$

## Source or original work

    Thomas R. Cameron, Leslie Hogben, Franklin H. J. Kenter, Seyed Ahmad Mojallal, and Houston Schuerger, Forts, (fractional) zero forcing, and Cartesian products of graphs, arXiv:2310.17904v3 (4 February 2026). §4.1, Question 4.17, printed and PDF p. 16, following Table 4.1. The question is restated in §6.3, p. 23, and Table 6.2, p. 24.

## Definitions and assumptions

    Graphs are undirected. A fort is a nonempty set $F\subseteq V(G)$ such that every vertex outside $F$ has a number of neighbors in $F$ different from one. The fort number $\mathrm{ft}(G)$ is the maximum size of a family of pairwise disjoint forts.
    
    In the zero forcing process, a filled vertex with exactly one unfilled neighbor can fill that neighbor. The zero forcing number $Z(G)$ is the smallest size of an initial set that can fill the graph. By Theorems 1.3 and 1.4, this is the smallest size of a set meeting every fort.
    
    The fractional zero forcing number $Z^*(G)$ is the minimum of $\sum_{v\in V(G)}w_v$ over nonnegative real weights with $\sum_{v\in F}w_v\ge1$ for every fort $F$. It suffices to impose the constraints on inclusion-minimal forts, since every fort contains a minimal fort. All three numbers are zero on the empty graph.
