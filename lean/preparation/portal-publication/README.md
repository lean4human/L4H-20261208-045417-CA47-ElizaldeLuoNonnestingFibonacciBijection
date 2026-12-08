# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Elizalde–Luo’s direct Fibonacci bijection for nonnesting permutations avoiding 132 and 213

## Original statement

    For each integer $n\ge0$, let $\mathcal C_n(132,213)$ consist of all words on $\{1,\ldots,n\}$ with each letter appearing exactly twice, with no subsequence $abba$ for distinct letters $a,b$, and with neither $132$ nor $213$ as a classical pattern. Construct a direct bijection between this set and ordered pairs of tilings of a length-$n$ board by unit squares and dominoes.
    
    The Lean target uses the following map. For each $m=1,\ldots,n$, delete all letters larger than $m$ and write the remaining word as $\alpha_m\,m\,\beta_m\,m\,\gamma_m$. Let $p_m$ indicate that $\alpha_m$ is nonempty and let $q_m$ indicate that $\beta_m$ is nonempty. Put $(p_m,q_m)$ in position $m$ of the two Boolean words when $m$ is even, and put $(q_m,p_m)$ there when $m$ is odd. Show that this gives a bijection onto all ordered pairs of length-$n$ Boolean words whose first bit, if present, is zero and which have no adjacent ones. A one at position $m$ marks a domino covering $m-1,m$. All other cells are covered by unit squares. At $n=0$ the empty word corresponds to the pair of empty tilings.

## Source or original work

    Sergi Elizalde and Amya Luo, Pattern avoidance in nonnesting permutations, arXiv:2412.00336v6 (2026), §4, paragraph on a bijective proof of Theorem 2.6. Journal p. 37, DOI 10.46298/dmtcs.14885.

## Definitions and assumptions

    An occurrence uses a subsequence with the indicated strict relative order, regardless of adjacency. In Lean, for letters $a<b<c$, the subsequences for $132$ and $213$ are $acb$ and $bac$. The nonnesting condition forbids a pair of arcs $(i,l)$ and $(j,k)$ with $i<j<k<l$. Arcs $(i,k)$ and $(j,l)$ may cross. The authors use $F_0=F_1=1$, so length-$n$ tilings number $F_n$.
