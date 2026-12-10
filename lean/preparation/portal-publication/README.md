# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Rational first integrals of the Lotka–Volterra Hamiltonian (Question 5)

## Original statement

    Equip $K$ with the $F$-bilinear Poisson bracket specified by $\{x_i,x_j\}=x_ix_j$ for $i<j$. Let $H=S_n$ and $X_H=\{\cdot,H\}$. On the coordinates,
    
    $$
    X_H(x_i)=x_i\left(\sum_{j=i+1}^n x_j-\sum_{j=1}^{i-1} x_j\right),\qquad 1\le i\le n.
    $$
    
    Write $\operatorname{FI}(H)=\{g\in K:X_H(g)=0\}$. For $1\le k\le m$, define the known first integrals by
    
    $$
    F_k=
    \begin{cases}
    S_{2k-1}\displaystyle\prod_{s=k}^{m-1}\frac{x_{2s+1}}{x_{2s}}, & n=2m-1,\\[6pt]
    S_{2k}\displaystyle\prod_{s=k}^{m-1}\frac{x_{2s+2}}{x_{2s+1}}, & n=2m.
    \end{cases}
    $$
    
    Let $G_k=\iota(F_k)$, where $\iota$ is the $F$-automorphism given by $\iota(x_i)=x_{n+1-i}$. Is every rational first integral a rational function over $F$ of the listed integrals? Equivalently, does the corresponding field equality below hold for every $n$?
    
    $$
    \operatorname{FI}(H)=
    \begin{cases}
    F\bigl(F_1,\ldots,F_m,(G_k)_{2\le k<m}\bigr), & n=2m-1,\\[4pt]
    F\bigl(F_1,\ldots,F_m,(G_k)_{1\le k<m}\bigr), & n=2m.
    \end{cases}
    $$
    
    An empty index range for the $G_k$ contributes no generators.

## Source or original work

    Ian Marquette, Peter H. van der Kamp, and G.R.W. Quispel, Subalgebras of integrals, commutants, and superintegrable deformations of Lotka–Volterra systems, arXiv:2602.17945v1 (20 February 2026). §3, p. 6, sentence immediately after Eq. (15), with the fields in Eqs. (14)–(15). Proposition 8 gives the generating lists. The bracket, Hamiltonian and flow are Eqs. (9)–(11) on p. 5. The general question is §2, Question 5, p. 4.

## Definitions and assumptions

    Let $n\ge 2$ be an integer and $F$ a field of characteristic zero. Let $K=F(x_1,\ldots,x_n)$ with $x_1,\ldots,x_n$ algebraically independent over $F$. Write $m=\lfloor(n+1)/2\rfloor$ and $S_j=\sum_{\ell=1}^j x_\ell$ for $0\le j\le n$. An empty sum is zero and an empty product is one.
