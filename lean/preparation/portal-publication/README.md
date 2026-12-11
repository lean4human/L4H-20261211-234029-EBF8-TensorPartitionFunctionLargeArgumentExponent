# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Exact large-argument exponent of the symmetric-group tensor partition function

## Original statement

    Determine the exact decay exponent of $Z_{S_N}(x,s)$ as $x\to+\infty$ in the odd branch. Prove the following explicit formula.
    
    For odd $s\ge3$ and $e\ge1$, let $c_e(s)$ count isomorphism classes of finite bipartite trees with $e$ tuple vertices and $(s-1)e+1$ label vertices. Each tuple vertex has $s$ incident edges, with positions numbered from $1$ to $s$. Isomorphisms preserve the two vertex classes and the positions at tuple vertices. For integers $k\ge0$ set
    $$M_s(k)=1+(s-1)k+\sum_{e=1}^{k}\min\!\left(c_e(s),\left\lfloor\frac{\max\{0,k-\sum_{j=1}^{e-1} j\,c_j(s)\}}{e}\right\rfloor\right).$$
    The sum is zero when $k=0$. Define
    $$\delta(N,s)=\begin{cases}
    N(N-1)/2 & s=1,\\
    \#\{k\in\mathbb Z:0\le k<N,\ M_s(k)<N\} & s>1.
    \end{cases}$$
    Prove that $x^{N^s+\delta(N,s)}Z_{S_N}(x,s)$ tends to a finite nonzero real limit as $x\to+\infty$.

## Source or original work

    Denjoe O’Connor and Sanjaye Ramgoolam, 2025, arXiv preprint version two. The third paragraph of Section Nine on page thirty-two asks for the precise exponent using Equation Seven dot Seventeen in Section Seven, subsection One, on page twenty-five.

## Definitions and assumptions

    Let $N\ge2$ and $s\ge1$ be integers. Use a single tensor species and write $V_N$ for the natural permutation representation of $S_N$ on $N$ labels. The group acts diagonally on $V_N^{\otimes s}$. For $G=S_N$ or $G=A_N$, set
    $$Z_G(x,s)=\frac{1}{|G|}\sum_{g\in G}\frac{1}{\det(I-xg^{\otimes s})}.$$
    Assume $sN^{s-1}$ is odd. This includes every $N\ge2$ when $s=1$. For $s>1$, it requires both $N$ and $s$ to be odd. In this branch the determinant inversion gives
    $$Z_{S_N}(x,s)=(-1)^{N^s}x^{-N^s}\bigl(Z_{A_N}(1/x,s)-Z_{S_N}(1/x,s)\bigr).$$
    Thus the correction to the exponent is the least degree with a nonzero coefficient in the Taylor series of $Z_{A_N}(t,s)-Z_{S_N}(t,s)$ at $t=0$. When $sN^{s-1}$ is even, the inversion of $Z_{S_N}$ uses $Z_{S_N}(1/x,s)$ itself and already gives the exponent $N^s$.
