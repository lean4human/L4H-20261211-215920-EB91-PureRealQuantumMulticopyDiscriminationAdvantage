# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do pure real quantum states have only a constant advantage in multicopy discrimination?

## Original statement

    For each fixed integer $d>2$, consider minimum-error discrimination of $k$ identical copies of one of $N$ equally likely states. Write $\Omega_{\mathrm{pure}}^{\mathrm{real}}(d,N,k)$ for the optimum over pure real quantum encodings and joint measurements, and $\Omega^{\mathrm{cl}}(d,N,k)$ for the optimum over classical encodings and decoders of the same dimension.
    
    Does there exist a constant $C_d>0$ and a positive integer $K_d$ such that, for every integer $k\ge K_d$ and every integer $N\ge \binom{d+k-1}{k}$,
    $$
    \Omega_{\mathrm{pure}}^{\mathrm{real}}(d,N,k)\le C_d\,\Omega^{\mathrm{cl}}(d,N,k)?
    $$
    
    The classical optimum in this range has order $k^{(d-1)/2}/N$ for fixed $d$. A classical distribution can be encoded by a real vector of square-root amplitudes and read in the standard basis. Thus the question asks whether the optimum for pure real states has the same growth order in this range.

## Source or original work

    The most discriminable quantum states in the multicopy regime, arXiv version three, 5 October 2026. Section Twelve, first open question, page twenty-one.

## Definitions and assumptions

    Take positive integers $N$ and $k$. In the real quantum model, choose unit vectors $x_i\in\mathbb R^d$ for $1\le i\le N$. The encoded states are $x_i x_i^{\mathsf T}$ and the received vectors are $x_i^{\otimes k}$. The optimum is the maximum of
    $$
    \frac{1}{N}\sum_{i=1}^{N}(x_i^{\otimes k})^{\mathsf T}M_i x_i^{\otimes k}
    $$
    over all such vectors and all real symmetric positive semidefinite measurement effects $M_i$ on $(\mathbb R^d)^{\otimes k}$ satisfying $\sum_i M_i=I$. Taking entrywise real parts preserves the scores of complex measurement effects on these real vectors, so real effects give the same optimum.
    
    In the classical model, choose arbitrary probability distributions $p_i$ on $\{1,\ldots,d\}$. Given label $i$, the observed word $w=(w_1,\ldots,w_k)$ consists of independent samples from $p_i$. A decoder is any conditional distribution $q(i\mid w)$ on labels. Maximize
    $$
    \frac{1}{N}\sum_{i=1}^{N}\sum_{w\in\{1,\ldots,d\}^k}
    q(i\mid w)\prod_{t=1}^{k}p_i(w_t)
    $$
    over the encodings and the decoder.
    
    The label count is in the regime where $N\Omega^{\mathrm{cl}}(d,N,k)$ has reached its saturation value for fixed $d,k$. Adding labels with zero measurement effects shows that $N\Omega_{\mathrm{pure}}^{\mathrm{real}}(d,N,k)$ is nondecreasing in $N$. Hence the stated upper comparison is equivalent to requiring it for all sufficiently large $N$ at each $k$, with the same constant $C_d$. The constant and the lower cutoff for copies may depend on $d$.
