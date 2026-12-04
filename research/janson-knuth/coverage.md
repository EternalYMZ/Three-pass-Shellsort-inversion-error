# A finite certificate proof of the signed Janson–Knuth bound

## Statement and the physical quantity

Let $n\ge1$. On a uniform permutation of $n$ distinct keys perform the prescribed gap-$h$ pass and then the gap-$g$ pass, where $h,g$ are positive coprime integers. The ordinary inversions left by these passes are the number $M_3$ of shifts in the final gap-one insertion pass. With $K_\ell=\lfloor h\ell/g\rfloor$, put
$$
\psi(h,g)=\tfrac12\sum_{\ell=1}^{g-1}
 \mathbb E|\operatorname{Bin}(h-1,\ell/g)-K_\ell|,
 \qquad D=n\psi(h,g)-\mathbb E M_3 .
$$
Then $D\ge0$. No inequality between $n,h,g$ is required. For $g=1$ or $h=1$ both sides vanish. The case $(n,h,g)=(2,3,2)$ also gives equality. All comparisons below use the ordered pair $(h,g)$. Problem statement and original-paper reference · Exact equality example

Write $n=hm+r,\ 0\le r<h,\ L_s=m+\mathbf1_{s<r}$. Pick a uniform original slot. Its source $o$ has weight $L_o/n$ and its key quantile $t$ is uniform on $[0,1]$. For $g>1$, conditional on $o,t$ the source phases are independent and have the distributions
$$
 X_s=h^{-1}s+\operatorname{Bin}(L_s-\mathbf1_{s=o},t)\pmod g .
$$
Only sources with $L_o>0$ can be owners. Other empty sources retain their prescribed starting phase. Set $U_\ell=\#\{s\ne o:X_s\in(X_o,X_o+\ell]\pmod g\}$. Define $R(t)=g^{-1}\sum_{1\le\ell<g}\mathbb E(|U_\ell-K_\ell|\mid t)$, including the actual owner weights, and $R_{\rm d}=2\psi/g$. Counting each inversion at its two endpoints gives
$$
\frac{2D}{ng}=\int_0^1(R_{\rm d}-R(t))\,dt,\qquad
\frac{D}{ng}=\int_0^{1/2}
 \left(R_{\rm d}-\frac{R(t)+R(1-t)}2\right)\,dt .
$$
For the uniform reference, the partners have independent uniform phases conditional on the pivot and $U_\ell\sim\operatorname{Bin}(h-1,\ell/g)$. The identity for the actual phases follows from the two physical chain sorts. A proof uniform in the pivot's final rank would be false: for $(n,h,g)=(7,4,3)$ the fourth-ranked key's expected half-degree is $43/70>16/27=\psi$. Physical double count and endpoint conventions · Rank-conditioned counterexample

## Four disjoint gap regions

| Region | All-length certificate |
|---|---|
| $1\le h\le4$ | $h=1$ is immediate. For $h=2$ use the two-source circle comparison, and for $h=3$ the empty-arc and mixed-frequency certificates. With $h=4$, $g$ is odd. The small-second-gap results cover $g=1,3,5,7$; direct physical certificates cover $g=9,11,13,15,17$. For the 118 odd values $19\le g\le253$ use the low clock $x_b\le1/75$ and the mixed clock $x_b\ge1/80$, where $b=(m-1)_+$, $x_b=bt(1-t)/g^2$. Their domains overlap. The rotation bound covers $g\ge255$. |
| $h\ge82$ | Small-second-gap theorems give $1\le g\le7$. For $g\in[8,11],[12,15],[16,31],[32,187],[188,\infty)$, the sufficient first-gap thresholds are $71,66,69,78,82$, respectively. Each row checks up to $h=149$ and uses the uniform analytic large-$h$ result above that. The finite Bernoulli moment certificate with at most 149 variables must be used within its stated range. |
| $5\le h\le81,\ g<h$ | There are 2,014 coprime pairs. The disjoint first witnesses give 356 small-second-gap, 307 window, 3 square-region, 22 older direct physical, 152 newer direct physical, 66 residue-class and 1,108 orbit certificates. The often-quoted 2,019 also counts the five pairs with $2\le h\le4$. A short input $n<h$ is certified independently of the depth bands; the first pass is idle and the second might still move keys. |
| $5\le h\le81,\ g>h$ | The 77 certified sufficient thresholds $Q_h$ apply at equality and $\max Q_h=429$. Only the coprime pairs $h<g<Q_h$ remain. There are exactly 13,303. Their disjoint assignment is given below. Coprimality excludes $g=h$ here. |

The $h=2$ proof uses a one-dimensional symmetric difference walk. The $h=3$ and $h=4$ proofs retain the actual owners and all remainders. The orbit proofs for descending gaps retain $\lfloor h/g\rfloor$ full residue cycles, subtract the owner and pair complementary widths before estimating the drift. The finite arithmetic for the descending cases checks contiguous integer-depth intervals, with an infinite final interval and a separate short-array bound. Two sources and short arrays · Three sources · Four-source low clock · Four-source mixed clock · Large second gap at $h=4$ · Large first gaps · Descending orbit proof · Physical intervals and short inputs

### Why a row $Q_h$ applies to infinitely many $g,n$

For a candidate $q\ge64,\ q>2h$, use $m_0=\lfloor(q^2-1)/(21h)\rfloor\ge5$. If $m<m_0$ and $g\ge q$, then $n<hm_0<g^2/21$; the physical short-array estimate applies. For $m\ge m_0$, write $x=(m-1)t(1-t)/g^2$. The regular-polygon comparison and the finite-source drift estimate refer to the same physical cost and yield
$$
 R_{\rm d}-R(t)\ \ge\
 \max\{G_*(x)-W(x)/q,\,-B(x)\}.
$$
Here $G_*$ is the certified variance gain for the perturbed regular polygon, $W/q$ bounds its transfer back to discrete slots, and $B$ bounds the negative part using the physical Fourier drift. For $x\ge x_0>0$ use $J=\max(m_0+1,\,2+\lceil4x_0q^2\rceil)$ and $\beta_0=4x_0$ in the physical estimate $2E(J,\beta_0,h,q)S_m/\sqrt{h-1}$. The uniform table integrates this maximum over both $0\le(m-1)/g^2\le8$ and $(m-1)/g^2\ge8$. It is valid for every $g\ge q$; its largest $q$ is 450. For $25\le g\le450$, the first sine coefficient has a certified positive sign on all 18,979 relevant ordered pairs, so the adverse first-mode charge can be dropped. The second table gives $Q_h$ using this improvement. For $Q_h\le g\le450$ use the second table; for $g>450$ use the first. The row's positive compact and rescaled-tail integrals certify the domain above its threshold without any numerical extrapolation or monotonicity assumption on a search algorithm. Gain and transfer · Two bounds and all-length integration · Outward integrator · Unbounded table · Bounded table · Sine proof

### Disjoint enumeration below $Q_h$

Among the 121 ascending pairs with $g\le24$, 3 use a small-second-gap theorem, 4 an older direct physical certificate, 104 a newer one and 10 an orbit certificate. Of the remaining 13,182 pairs, assign the **first applicable** row family as follows.

| Source of a witness | Newly assigned |
|---|---:|
| Small-$h$ low-clock and mixed Fourier or truncated-integral families for $5\le h\le10$ | 503 |
| Complete rows of the six physical tables, using the actual window, joint window, group, actual width, signed complementary width and prescribed matching, in their union | 12,175 |
| The 83 terminal pairs in the integer-depth table | 83 |
| Previously certified orbit intervals | 421 |
| Total | 13,182 |

The 421 have $18\le h\le30,\ 25\le g\le81$. Their sorted `h,g` records, one ASCII LF-terminated line per pair, have SHA-256 `4aaf967258492d6b08137835c70bd3127126399f52b3b000fe592b34cc9efe54`. All 421 match the actual orbit reader. Together, the descending, small-$g$ ascending and 421 residual assignments select respectively 19,728, 528 and 21,472 orbit intervals (41,728 in total). A paper using the older chronology can instead report $276812\to11709\to11206\to2504\to1039\to83\to13\to2\to0$; these are successive unclosed ordered pairs after overlap removal. The 13,303 enumeration gives a shorter direct proof and avoids importing the older threshold 10,386 for the medium-$h$ ascending region. Both enumerations returned successfully in this audit. Disjoint partition checker · Older independent assembly · Original audit figures

## The signed physical row invariant

For each clock cell one needs a lower bound on the actual averaged deficit, uniform in every allowed integer $m$ and remainder $r$. Positive table entries used as area bounds follow from this invariant. A negative cell height must be retained in the integral. For $\ell$ and $g-\ell$ the targets are $K_\ell$ and $h-1-K_\ell$. At $g$ even, the central width is counted once. Write $\delta_\ell=\mathbb E(U_\ell\mid o,X_o,t)-(h-1)\ell/g$. The linear correction in a complementary pair uses the signed half-difference $(\overline{\delta_\ell}-\overline{\delta_{g-\ell}})/2$; the quadratic term uses the average of the two squares. Here the overbar retains the actual physical owner weights. Another upper bound assigns the sorted partner distances to $q_k=\lceil kg/h\rceil$ following their initial cyclic order. Sorted one-dimensional matching minimizes total absolute distance, so this prescribed assignment bounds the real cost from above. Different partners can share the same pivot. The proof uses linearity of the sum of pair costs. Signed widths and drift · Absolute-moment and group envelopes · Independent assignment derivation

For $m\ge1$, the common difference walk has $m-1$ Bernoulli trials per source. Its corrections require at most three further trials. After pairing $t,1-t$, if $G_j$ is the prescribed-assignment coefficient given $j$ successes in those three trials, its multiplier is $(1-3\tau)(G_0+G_3)/2+3\tau(G_1+G_2)/2$ with $\tau=t(1-t)$. On an admissible length band it is affine in $\tau$; the physical owner weights are on the segment between the two length-endpoint weights. Both endpoints of each interval are checked. The clock used by this terminal proof is $x=m\tau/g^2$; the earlier $x_b=(m-1)_+\tau/g^2$ is different. For $m\ge1$, $x_b=(1-1/m)x$. The original supplementary proof for $(11,25),(12,25)$ needed this correction at the junction of its early and late branches; the terminal endpoint-cell proof also covers those two pairs. Matching coefficients and depth arithmetic · Explicit clock-junction correction

## From 83 pairs to every length

Put $a=m/g^2$, $x=a t(1-t)$. When $m=0$, all 83 pairs satisfy $n<h<g$, so both passes are idle and $\mathbb E M_3/n=(n-1)/4\le(h-2)/4<\psi(h,g)$; the last strict inequality is checked for each pair. For $m>0$, the exact semicircle residence time below $v$ on $0\le t\le1/2$ is
$$
 T_m(v)=\tfrac12\bigl(1-\sqrt{\max(0,1-4vg^2/m)}\bigr).
$$
For the 512 clock cells up to $X=1/4$, let $f_0,\dots,f_{511}$ be their signed lower heights and $f_{512}$ a lower bound for the remaining thresholds. The lower step function has half integral $f_{512}/2+\sum_{j=0}^{511}(f_j-f_{j+1})T_m((j+1)/2048)$. A lower-directed evaluation uses the lower endpoint of $T_m$ for a positive difference and its upper endpoint for a negative difference. Integer bands are $\max(1,\lceil a_0g^2\rceil)\le m<\lceil a_1g^2\rceil$. At $a\ge A\ge4$ the infinite tail includes $a=A$. For $x\le X$ the Jacobian of $a\,dt$ is $(1-4x/a)^{-1/2}$; positive heights use multiplier 1 and negative heights use their cell's right-end multiplier at $A$. If $R_{\rm d}-R\ge-Ce^{-4s(x-X)}$ on the high-clock side, its half-integral after scaling by $a$ costs at most
$$
 C\left(\sqrt2/(4s)+(A/2)e^{-4s(A/8-X)}\right).
$$
The signed ledger thereby covers infinitely many integer lengths. Interval algorithm and physical short-array check · Segment and tail proof

The first 83 rows close 70 pairs at every depth and 80 at their infinite tails. For the remaining 13, the first direct binomial endpoint calculation supplies precisely the 16 closed clock cells $[i/2048,(i+1)/2048]$ with $4\le i<20$ for each pair (208 distinct rows). At fixed $m$, binomial masses attain minima at the parameter endpoints; an upper bound also checks the mode $j/(m+d)$ when interior. The interval method for arbitrarily large $m$ retains trial offsets $d=-1,0,1$, encloses retained masses and charges the discarded tail by a factorial moment. For $t>1/2$, after removing the common translation by $m$, the displacement is $d-Y$ for $Y\sim\operatorname{Bin}(m+d,1-t)$. Taking the maximum of these bounds and earlier valid heights in the same clock cell gives 11 more all-length pairs and positive tails for all 13, with $A=4$. All 83 rows · 13 rows · Endpoint proof and three binomial degrees

The last two pairs admit a particularly short closing statement. The refined endpoint certificate adds 10 cells with $8\le i<18$ for $(11,32)$ and 13 with $5\le i<18$ for $(11,43)$. The resulting directed lower bounds are

| $(h,g)$ | Lower bound on $D/(ng)$ for $0\le a\le4$ | Lower bound on $aD/(ng)$ for $a\ge4$ |
|---|---:|---:|
| $(11,32)$ | $3511/10^8$ | $94679/10^8$ |
| $(11,43)$ | $9222/10^8$ | $95208/10^8$ |

Both estimates cover $a=4$. The branch $a=0$ also has the direct short-array bound. Combining the four regions gives the stated all-parameter inequality. 23 refined cells · Final all-length rows · Directed computation

An independent finite closing route checks 46,359 positive integer depths in the 13 compact ranges, including 46,105 already certified by signed integration. Its unresolved depths are exactly $m=96$ or $100\le m\le153$ for $g=32$, and $136\le m\le334$ for $g=43$. These 55 and 199 depths give 605 and 2,189 lengths respectively, since $0\le r\le10$. The finite checker evaluates all remainders and records the largest physical upper cost and a maximizing remainder at each depth. Its 96- and 128-midpoint Bernstein mixtures use degree caps $1,692$ and $3,683$. Uniform-threshold mixing makes the total success count uniform, and hypergeometric thinning is a common Markov kernel for the true and quadrature mixtures. A bound of $L=(h-1)(g-1)/(2g)$ on each normalized score therefore permits the charge $L\,d_{\rm TV}$. The minimum remaining margins are $89680344853/10^{12}$ and $34373342490/10^{12}$ for **$2D/(ng)$**. The independent alternative finite endpoint calculation reports **$D/(ng)$**. Finite-depth proof and control degrees · All 254 rows

## Earlier physical and numerical stages

Run these commands from the extracted numerical release. Each checks a different layer of the saved proof:

~~~sh
python -B verify_jk2_partition.py --work work
python -B work/jk_five_sources_2026-11-30/catalog.py
python -B verify_terminal.py --all-physical
~~~

For a finer replay, from `work/jk_five_sources_2026-11-30` use `orbit_energy/lengths.py`, `orbit_energy/endpoint/batch.py`, `orbit_energy/endpoint/finite.py` and `orbit_energy/final_depth.py`. From `work/jk_certified_clock_2026-11-30`, `python -B inventory.py --replay all --workers 4` checks the stored direct samples and their error budgets. Use `python -B audit_bands_physical.py --ranges --recompile all` from that same directory to rebuild the historical C nodes with a compatible compiler. The release replay completely rebuilt the final 83 physical profiles. Earlier C-node checks retain the original data and generators and were outside the release replay.

[Original conjecture](https://arxiv.org/pdf/cs/9608105v1#page=15) · [Public replay and evidence scope](README.md)
