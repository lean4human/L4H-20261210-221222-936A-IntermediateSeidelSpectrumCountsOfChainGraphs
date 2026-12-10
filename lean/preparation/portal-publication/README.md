# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Intermediate counts of distinct Seidel eigenvalues of chain graphs

## Original statement

    Does there exist a connected chain graph \(G\) with \(2k\) runs in its binary representation such that
    \[
    k+1<m(G)<2k,
    \]
    where \(m(G)\) is the number of distinct eigenvalues of the Seidel matrix of \(G\)?

## Source or original work

    Santanu Mandal, Ranjit Mehatari, and Kinkar Chandra Das, On the spectrum and energy of Seidel matrix for chain graphs, arXiv:2205.00310v1 (2022). Section 2.2, Problem 2.9, page 9. The binary representation and Seidel matrix are defined on page 2, and the run partition is specified on page 4. Corollary 2.7 on page 8 and Remark 2.8 on page 9 give the bounds and examples attaining them.

## Definitions and assumptions

    Take an integer \(k\ge 1\) and positive integers \(s_1,\ldots,s_k,t_1,\ldots,t_k\). The \(n=\sum_{i=1}^k(s_i+t_i)\) vertices are the positions in the binary word \(0^{s_1}1^{t_1}\cdots 0^{s_k}1^{t_k}\). A vertex in zero-run \(i\) is adjacent to a vertex in one-run \(j\) exactly when \(i\le j\). These are all the edges. For the adjacency matrix \(A\) of \(G\), set \(S=J_n-I_n-2A\), where \(J_n\) is the all-ones matrix and \(I_n\) is the identity matrix. Thus
    \[
    m(G)=\left|\left\{\lambda\in\mathbb{R}\,\middle|\,\det(\lambda I_n-S)=0\right\}\right|.
    \]
