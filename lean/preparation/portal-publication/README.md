# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zhou–Wu–Chau Conjecture 3, Eq. (51), on the sum of worst-case error and disturbance

## Original statement

    Let $A$, $A'$ and $B$ be three rank-one projective measurements on $\mathbb{C}^d$ with $d\ge 2$.
    
    For two measurements $X,Y$ with basis vectors $x_i,y_i$, put $q(u,v)=\lvert\langle u,v\rangle\rvert^2$. Let $S_d$ be the group of permutations of the outcome labels. The error with outcome relabeling is
    
    $$
    \varepsilon(X,Y)=\min_{\sigma\in S_d}\max_{1\le i\le d}
    \sqrt{1-q(x_i,y_{\sigma(i)})}.
    $$
    
    The disturbance of $Y$ due to a preceding measurement $X$ with its outcome discarded is
    
    $$
    \eta(X,Y)=\max_{\lVert\psi\rVert=1}\max_{1\le i\le d}
    \left|q(y_i,\psi)-\sum_{j=1}^d q(x_j,\psi)\,q(y_i,x_j)\right|.
    $$
    
    Does the following inequality hold for every such dimension and triple?
    
    $$
    \varepsilon(A,A')+\eta(A',B)\ge f(A,B),
    \qquad f(A,B)=\min\{\varepsilon(A,B),\eta(A,B)\}.
    $$

## Source or original work

    S. S. Zhou, Shengjun Wu, and H. F. Chau, State-Independent Error-Disturbance Tradeoff For Measurement Operators, arXiv:1509.03812v1 (13 September 2015). §IV, Conjecture 3, Eq. (51) on printed/PDF p. 6. Relabeling is defined in Eq. (50), p. 6, and the bound is defined in Eq. (53), p. 7.

## Definitions and assumptions

    Each measurement is specified by an ordered orthonormal basis of $\mathbb{C}^d$, with one rank-one projector per basis vector. In the error, a single permutation of the labels of $Y$ is chosen outside the worst-case maximum. The two worst-case quantities on the left are maximized independently over input states. The pure-state formula for $\eta$ gives the same maximum as the density-matrix definition in the paper.
