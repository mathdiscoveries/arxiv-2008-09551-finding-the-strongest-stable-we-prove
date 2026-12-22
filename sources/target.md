# Target Statement: Banded Factorization, Universal $O(1)$ Sandwich, Sufficient Divergence Horizon, and Exact Supremal Stability Load for $n \le 3$ Masses

## Primary Source and Verbatim Conjecture

Primary source: O. N. Kirillov and M. L. Overton, *"Finding the strongest stable massless column with a follower load and relocatable concentrated masses"*, arXiv:2008.09551v2 (February 2021); published in *The Quarterly Journal of Mechanics and Applied Mathematics* **74**(2) (2021), 223–250 (doi:10.1093/qjmam/hbab005).

Verbatim conjecture wording from Section 3 (equations (3.12)–(3.13)) and Section 5 of arXiv:2008.09551v2:

> "Let us therefore set $k=n-1$, giving
> $$\kappa=\kappa_{0} + (n-1)\pi, \qquad (3.12)$$
> and hence, using $\kappa\alpha_1=\kappa_0$,
> $$\alpha_1=\frac{\kappa_0}{\kappa_0+(n-1)\pi}. \qquad (3.13)$$
> For $n=1$, the expression (3.13) yields $\alpha_1=1$, and for $n=2$, we have $\alpha_1=\kappa_0(\kappa_0+\pi)^{-1}$, which is the optimal value $\alpha_{1}^{*}$ given in (3.9).
> This suggests a conjecture that (3.12) and (3.13) are respectively the supremal value $\kappa^{*}$ and the corresponding limiting value $\alpha_{1}^{*}$ for all $n$, with the corresponding limiting value $\beta_{1}^{*}$ equal to $\pi/2$."
>
> "While we do not have conjectured formulas for the limiting values $\alpha_{i}^{*}$ for $i>1$ and $n>2$, we conjecture that the corresponding limiting values $\beta_{i}^{*}$ are all $\pi/2$."
>
> "We believe we have made a convincing case that the supremal load for the strongest stable massless column with a follower load and $n$ relocatable masses is, in the dimensionless model defined in Section 2, $\kappa_{0}+(n-1)\pi$, where $\kappa_{0}$ is the smallest positive root of $\tan(\kappa)=\kappa$."

---

## Exact Mathematical Definitions

Let $n \ge 1$ be an integer. Let $0 < \kappa_0 < \kappa_1 < \kappa_2 < \cdots$ denote the positive roots of $\Delta_1(x) := \sin x - x \cos x = 0$ (equivalently $\tan x = x$ for $x > 0$), so $\kappa_{m-1} \in \bigl(m\pi,\, (m+\tfrac{1}{2})\pi\bigr)$ for every $m \ge 1$, with
$$\kappa_0 \approx 4.493409457909064, \qquad \kappa_1 \approx 7.725251836937707, \qquad \kappa_2 \approx 10.904121659428900.$$

### 1. Parameter Space and Influence Matrix

For a given integer $n \ge 1$, the admissible parameter domain is
$$\mathcal{P}_n := \Bigl\{ (\alpha, \beta) \in \mathbb{R}^{n-1} \times \mathbb{R}^{n-1} : 0 \le \alpha_1 \le \alpha_2 \le \dots \le \alpha_{n-1} \le 1,\ \beta_i \in [0, \pi/2)\ (1 \le i \le n-1) \Bigr\}$$
(for $n = 1$, $\mathcal{P}_1 = \mathcal{P}_1^\circ$ is a singleton representing the tip mass alone), with fixed tip coordinates $\alpha_n := 1$ and $\mu_n := 1$, and mass ratios $\mu_i := \tan\beta_i \in [0, \infty)$ for $1 \le i \le n-1$. Let $D_\mu := \operatorname{diag}(\mu_1, \dots, \mu_{n-1}, 1)$.

The interior parameter space is
$$\mathcal{P}_n^\circ := \Bigl\{ (\alpha, \beta) \in \mathcal{P}_n : 0 < \alpha_1 < \dots < \alpha_{n-1} < 1,\ \beta_i \in (0, \pi/2)\ (1 \le i \le n-1) \Bigr\}.$$

For any $n$-tuple $x = (x_1, \dots, x_n) \in \mathbb{R}^n$ with $0 \le x_1 \le \dots \le x_n$, define the $n \times n$ matrix $\Delta(x) = (\delta_{ij}(x))_{1 \le i,j \le n}$ by
$$\delta_{ij}(x) := \begin{cases}
\sin(x_j) - x_i \cos(x_j) + \sin(x_i - x_j), & i \le j,\\[4pt]
\sin(x_j) - x_j + x_i\bigl(1 - \cos(x_j)\bigr), & i > j.
\end{cases}$$
Equivalently, $\delta_{ij}(\kappa\alpha)$ is given by equation (2.11) of Kirillov–Overton evaluated at $x_k = \kappa \alpha_k$; the two branches agree whenever $x_i = x_j$.

For $(\alpha, \beta) \in \mathcal{P}_n$ and $\kappa > 0$, define the $n \times n$ matrix
$$\mathbf{M}(\alpha, \beta, \kappa) := \Delta(\kappa \alpha)\, D_\mu,$$
where $\kappa\alpha := (\kappa\alpha_1, \dots, \kappa\alpha_{n-1}, \kappa)$. At $\kappa = 0$, the rescaled flexibility matrix $\widetilde{\mathbf{M}}(\alpha, \beta, \kappa) := \kappa^{-3}\mathbf{M}(\alpha, \beta, \kappa)$ extends continuously to $\widetilde{\mathbf{M}}(\alpha, \beta, 0) := G_0(\alpha)\,D_\mu$, where
$$(G_0(\alpha))_{ij} := \frac{1}{6}\min(\alpha_i, \alpha_j)^2\bigl(3\max(\alpha_i, \alpha_j) - \min(\alpha_i, \alpha_j)\bigr).$$
Let $e_1(\mathbf{M}), \dots, e_n(\mathbf{M})$ denote the elementary symmetric polynomials in the eigenvalues of $\mathbf{M}$, i.e.,
$$\det(\lambda I - \mathbf{M}) = \lambda^n + \sum_{k=1}^n (-1)^k e_k(\mathbf{M})\, \lambda^{n-k}, \qquad e_k(\mathbf{M}) = \sum_{\substack{I \subseteq \{1,\dots,n\} \\ |I|=k}} \left(\prod_{i \in I} \mu_i\right) \det \Delta(x_i : i \in I).$$

### 2. Grouped Boundary Data and Section 2 Physical Stability Convention

For any degenerate boundary configuration $(\alpha, \beta) \in \mathcal{P}_n \setminus \mathcal{P}_n^\circ$ ($n \ge 2$), define the active index set
$$A := \bigl\{ i \in \{1, \dots, n\} : \alpha_i > 0 \text{ and } \mu_i > 0 \bigr\},$$
which is nonempty since $n \in A$. Let $0 < \tilde{\alpha}_1 < \tilde{\alpha}_2 < \dots < \tilde{\alpha}_m = 1$ be the distinct elements of $\{\alpha_i : i \in A\}$ listed in strictly increasing order; because $(\alpha, \beta) \notin \mathcal{P}_n^\circ$, we have $1 \le m < n$. For each $1 \le r \le m$, define the merged mass $w_r := \sum_{i \in A,\, \alpha_i = \tilde{\alpha}_r} \mu_i > 0$, the merged tip-mass scale $s := w_m \ge 1$, the normalized mass ratios $\tilde{\mu}_r := w_r / s > 0$ ($\tilde{\mu}_m = 1$), and $\tilde{\beta}_r := \arctan(\tilde{\mu}_r) \in (0, \pi/2)$ ($1 \le r \le m-1$). This determines a **unique** grouped, normalized interior configuration $(\tilde{\alpha}, \tilde{\beta}) \in \mathcal{P}_m^\circ$ and tip-mass scale $s \ge 1$.

We adopt the **Section 2 physical stability convention** of Kirillov–Overton (equations (2.12)–(2.14)) on the open load interval $(0, \tilde{\kappa})$:
- An interior configuration $(\alpha, \beta) \in \mathcal{P}_n^\circ$ is **stable at load $\kappa > 0$** if all $n$ eigenvalues $\lambda_1, \dots, \lambda_n$ of $\mathbf{M}(\alpha, \beta, \kappa)$ are real, strictly positive, and semisimple (equivalently, all $2n$ eigenvalues $\sigma_k = \pm\sqrt{-\lambda_k^{-1}}$ of $(\mathbf{M}\sigma^2 + I)u = 0$ are purely imaginary and semisimple).
- For a degenerate boundary configuration $(\alpha, \beta) \in \mathcal{P}_n \setminus \mathcal{P}_n^\circ$:
  - under the **strict full-matrix convention**, stability at $\kappa > 0$ requires all $n$ eigenvalues of $\mathbf{M}(\alpha, \beta, \kappa)$ to be real, strictly positive, and semisimple (which fails at every $\kappa > 0$ because $\mathbf{M}$ has $n - m \ge 1$ identically zero eigenvalues, yielding $\kappa_{\mathrm{crit}}^{\mathrm{strict}}(\alpha, \beta) = 0$);
  - under the **active-mode (reduced) boundary convention**, stability at $\kappa > 0$ requires the $m$ active eigenvalues — i.e., all eigenvalues of $s\,\mathbf{M}(\tilde{\alpha}, \tilde{\beta}, \kappa)$, equivalently of $\mathbf{M}(\tilde{\alpha}, \tilde{\beta}, \kappa)$ since $s \ge 1 > 0$ — to be real, strictly positive, and semisimple.

For $(\alpha, \beta) \in \mathcal{P}_n$, define the critical load under the chosen Section 2 convention by
$$\kappa_{\mathrm{crit}}^{\alpha, \beta} := \sup\Bigl\{\tilde{\kappa} \ge 0 : (\alpha, \beta) \text{ is stable at every } \kappa \in (0, \tilde{\kappa})\Bigr\},$$
and the supremal critical load for $n$ concentrated masses by
$$\kappa^*(n) := \sup_{(\alpha, \beta) \in \mathcal{P}_n} \kappa_{\mathrm{crit}}^{\alpha, \beta}.$$

*Convention scope:* Throughout, stability is defined by the Section 2 physical rule requiring strictly positive active eigenvalues on $(0, \tilde{\kappa})$, and is distinct from Kirillov–Overton's Section 4 numerical relaxation $\max_k \operatorname{Re}\sqrt{-\lambda_k} = 0$, which permits zero eigenvalues even at interior configurations. In `Challenge.lean`, semisimplicity enters only through `IsStableMatrix`, and hence through `IsActiveStable`, the critical loads `kappaCritStrict` and `kappaCritActive`, and the suprema `kappaStarInterior`, `kappaStarStrict` and `kappaStarActive`; compared statements phrased through these definitions inherit it, and this package makes no claim about the weaker convention that drops semisimplicity at multiple-eigenvalue loads. The banded factorization, the variational equivalence, the positive-determinant statement, and the first-mass horizon premises stated through determinants of `deltaMat` or positivity of the `elemSymm` coefficients carry no spectral stability premise.

### 3. Banded Matrices and Variational Space

For any $n \ge 1$ and strictly increasing $0 = x_0 < x_1 < \dots < x_n$ with gap lengths $h_j := x_j - x_{j-1} > 0$ ($1 \le j \le n$) satisfying $h_j \notin \pi\mathbb{Z}_{>0}$, define
$$p(h) := \frac{1}{h} - \cot h, \qquad q(h) := \csc h - \frac{1}{h},$$
and define three $n \times n$ matrices (indexed $1 \le i, j \le n$):
- the symmetric tridiagonal matrix $T_n(h)$ with $(T_n)_{1,1} = p(h_1)$, $(T_n)_{j,j} = p(h_{j-1}) + p(h_j)$ for $2 \le j \le n$, and $(T_n)_{j-1,j} = (T_n)_{j,j-1} = q(h_{j-1})$ for $2 \le j \le n$;
- the lower-triangular banded matrix $L(h)$ with $L_{1,1} = 1/h_1$ and, for $2 \le j \le n$, $L_{j,j} = 1/h_j$, $L_{j,j-1} = -(1/h_{j-1} + 1/h_j)$, and (for $j \ge 3$) $L_{j,j-2} = 1/h_{j-1}$;
- the upper-triangular banded matrix $U(h)$ with $U_{i,i} = \csc h_i$ ($1 \le i \le n$), $U_{i,i+1} = -(\cot h_i + \cot h_{i+1})$ ($1 \le i \le n-1$), and $U_{i,i+2} = \csc h_{i+1}$ ($1 \le i \le n-2$).

Define also the Hilbert subspace and quadratic form
$$V(x) := \left\{ w \in H^1(0, x_n) : w(0) = 0,\ \int_{x_{j-1}}^{x_j} w(\xi)\,d\xi = 0\ \text{for all } j = 1, \dots, n \right\}, \qquad Q(w) := \int_0^{x_n} \bigl(w'(\xi)^2 - w(\xi)^2\bigr)\,d\xi.$$

---

## Proposition (Degenerate Boundary Reduction)

Let $n \ge 2$ and $(\alpha, \beta) \in \mathcal{P}_n \setminus \mathcal{P}_n^\circ$, with unique grouped, normalized reduced interior configuration $(\tilde{\alpha}, \tilde{\beta}) \in \mathcal{P}_m^\circ$ ($1 \le m < n$) and merged tip-mass scale $s \ge 1$ defined in Section 2. Then for every $\kappa > 0$ (including singular loads at which $\mathbf{M}(\tilde{\alpha}, \tilde{\beta}, \kappa)$ itself is singular):
1. The characteristic polynomial satisfies
   $$\det\bigl(\lambda I_n - \mathbf{M}(\alpha, \beta, \kappa)\bigr) = \lambda^{n - m}\det\bigl(\lambda I_m - s\,\mathbf{M}(\tilde{\alpha}, \tilde{\beta}, \kappa)\bigr),$$
   so the spectrum of $\mathbf{M}(\alpha, \beta, \kappa)$ (with algebraic multiplicities) consists of $n - m$ extra zeros together with $s$ times the full spectrum of $\mathbf{M}(\tilde{\alpha}, \tilde{\beta}, \kappa)$.
2. For every nonzero eigenvalue $\lambda \in \mathbb{C} \setminus \{0\}$, the Jordan block sizes of $\mathbf{M}(\alpha, \beta, \kappa)$ at $\lambda$ coincide identically with those of $s\,\mathbf{M}(\tilde{\alpha}, \tilde{\beta}, \kappa)$ at $\lambda$ (equivalently, of $\mathbf{M}(\tilde{\alpha}, \tilde{\beta}, \kappa)$ at $\lambda / s$). Consequently, under the active-mode Section 2 convention, $\kappa_{\mathrm{crit}}^{\mathrm{active}}(\alpha, \beta) = \kappa_{\mathrm{crit}}(\tilde{\alpha}, \tilde{\beta})$.

---

## Main Theorem

Let $n \ge 1$ be an integer, and define the explicit lower-bound mass-position vector $\alpha^* = (\alpha_1^*, \dots, \alpha_n^*)$ by
$$\alpha_k^* := \frac{\kappa_0 + (k-1)\pi}{\kappa_0 + (n-1)\pi}, \qquad k = 1, \dots, n,$$
and the corresponding scaled vector $x^* := (\kappa_0, \kappa_0+\pi, \dots, \kappa_0+(n-1)\pi) = \bigl(\kappa_0 + (n-1)\pi\bigr)\alpha^*$.

1. **(Exact Banded Factorization and Variational Equivalence, all $n \ge 1$):**
   For every $0 = x_0 < x_1 < \dots < x_n$ with $h_j = x_j - x_{j-1} \notin \pi\mathbb{Z}_{>0}$,
   $$L(h)\,\Delta(x)\,U(h) = T_n(h).$$
   Consequently, for every $1 \le k \le n$,
   $$\det \Delta(x_1, \dots, x_k) = \left(\prod_{j=1}^k h_j \sin h_j\right) \det T_k(h_1, \dots, h_k).$$
   Moreover, for every $0 < x_1 < \dots < x_n$ (with no restriction on $h_j \in \pi\mathbb{Z}_{>0}$),
   $$\det \Delta(t x) > 0\ \text{for all } t \in (0, 1] \iff Q(w) > 0\ \text{for all } w \in V(x) \setminus \{0\}.$$

2. **(Universal Lower Bound, Explicit Position Construction, and Non-Attainment at $\alpha^*$ for $n \ge 2$, all $n \ge 1$):**
   For every $n \ge 1$, every $h_1 \in (0, \kappa_0)$, and every $h_2, \dots, h_n \in (0, \pi)$,
   $$\det \Delta(h_1, h_1+h_2, \dots, h_1+\dots+h_n) > 0.$$
   For $n = 1$, the unique configuration attains $\kappa_{\mathrm{crit}} = \kappa_0$. For every $n \ge 2$ and every $\eta \in (0, \kappa_0 + (n-1)\pi)$, fixing $\alpha = \alpha^*$ and choosing hierarchical mass ratios $\mu_j = \varepsilon^{-(n-j)}$ ($1 \le j \le n-1$, so $\beta_j = \arctan(\varepsilon^{-(n-j)}) \to \pi/2$), there exists $\varepsilon_0(\eta, n) > 0$ such that for all $\varepsilon \in (0, \varepsilon_0)$, all $n$ eigenvalues of $\mathbf{M}(\alpha^*, \beta(\varepsilon), \kappa)$ are real, strictly positive, and distinct for every $\kappa \in (0, \kappa_0 + (n-1)\pi - \eta]$. Thus $\kappa_0 + (n-1)\pi$ is approached on $\mathcal{P}_n^\circ$ with fixed sites $\alpha^*$ as the mass ratios vary, and in particular
   $$\sup_{(\alpha, \beta) \in \mathcal{P}_n^\circ} \kappa_{\mathrm{crit}}^{\alpha, \beta} \ge \kappa_0 + (n-1)\pi \qquad \text{for all } n \ge 1.$$
   Conversely, for every $n \ge 2$, at $\alpha = \alpha^*$ and $\kappa = \kappa_0 + (n-1)\pi$: for every positive mass-ratio vector $\mu \in \mathbb{R}_{>0}^{n-1}$ (i.e., $\beta \in (0, \pi/2)^{n-1}$),
   $$e_n\bigl(\mathbf{M}(\alpha^*, \beta, \kappa_0+(n-1)\pi)\bigr) = 0 \qquad \text{and} \qquad e_{n-1}\bigl(\mathbf{M}(\alpha^*, \beta, \kappa_0+(n-1)\pi)\bigr) = \left(\prod_{j=2}^{n-1} \mu_j\right) \pi^{n-1} \cos\kappa_0 < 0,$$
   and for every finite $\beta \in [0, \pi/2)^{n-1}$ (including zero-mass boundary configurations), $\kappa_{\mathrm{crit}}^{\alpha^*, \beta} < \kappa_0 + (n-1)\pi$.

3. **(Universal Upper Bound, Boundary-Supremum Equality, and $O(1)$ Sandwich, all $n \ge 1$):**
   For every $n \ge 1$ and every $(\alpha, \beta) \in \mathcal{P}_n$, $\kappa_{\mathrm{crit}}^{\alpha, \beta} \le \kappa_{n-1}$ (under both the strict full-matrix and active-mode Section 2 conventions). Moreover, for every $n \ge 2$ and every degenerate boundary configuration $(\alpha, \beta) \in \mathcal{P}_n \setminus \mathcal{P}_n^\circ$ (with reduced mass count $1 \le m \le n-1$),
   $$\kappa_{\mathrm{crit}}^{\mathrm{active}}(\alpha, \beta) \le \kappa_{m-1} < \left(m + \frac{1}{2}\right)\pi \le \left(n - \frac{1}{2}\right)\pi < \kappa_0 + (n-1)\pi \le \sup_{(\tilde{\alpha}, \tilde{\beta}) \in \mathcal{P}_n^\circ} \kappa_{\mathrm{crit}}^{\tilde{\alpha}, \tilde{\beta}},$$
   so $\sup_{\mathcal{P}_n} \kappa_{\mathrm{crit}}^{\mathrm{active}} = \sup_{\mathcal{P}_n} \kappa_{\mathrm{crit}}^{\mathrm{strict}} = \sup_{\mathcal{P}_n^\circ} \kappa_{\mathrm{crit}} = \kappa^*(n)$. Consequently, for every $n \ge 1$,
   $$\kappa_0 + (n-1)\pi \le \kappa^*(n) \le \kappa_{n-1} < \left(n + \frac{1}{2}\right)\pi = \kappa_0 + (n-1)\pi + \left(\frac{3\pi}{2} - \kappa_0\right),$$
   pinning $\kappa^*(n)$ within an explicit universal interval of width $\frac{3\pi}{2} - \kappa_0 \approx 0.21898 < 0.219$ for all $n \ge 1$.

4. **(Sufficient First-Mass Horizon for the Exact Divergence Bound, all $n \ge 1$):**
   For every $n \ge 1$ and every strictly increasing $0 < \alpha_1 < \dots < \alpha_{n-1} < \alpha_n = 1$ with $\alpha_1 \le \alpha_1^* = \frac{\kappa_0}{\kappa_0 + (n-1)\pi}$, there exists $\nu \in (0, \kappa_0 + (n-1)\pi]$ such that $\det \Delta(\nu\alpha) = 0$, with strict inequality $\nu < \kappa_0 + (n-1)\pi$ whenever $\alpha \ne \alpha^*$. Consequently, the horizon condition $\alpha_1 \le \alpha_1^*$ is sufficient to guarantee $\kappa_{\mathrm{crit}}^{\alpha, \beta} \le \kappa_0 + (n-1)\pi$ for all $(\alpha, \beta) \in \mathcal{P}_n$, with strict inequality whenever $\alpha \ne \alpha^*$ (and whenever $n \ge 2$ for every finite $\beta \in [0, \pi/2)^{n-1}$).

5. **(First-Mass Horizon and Exact Supremal Load for $n \le 3$):**
   For $n \in \{1, 2, 3\}$, if $(\alpha, \beta) \in \mathcal{P}_n^\circ$ and $\kappa > 0$ satisfy $e_k(\mathbf{M}(\alpha, \beta, \nu)) > 0$ for all $1 \le k \le n$ and all $\nu \in (0, \kappa]$, then $\alpha_1 \kappa < \kappa_0$ (and hence $\alpha_1 \kappa_{\mathrm{crit}}^{\alpha, \beta} \le \kappa_0$ for every $(\alpha, \beta) \in \mathcal{P}_n^\circ$). Combining this with Parts 2, 3, and 4 resolves the Kirillov–Overton supremal-load conjecture globally for $n \le 3$:
   $$\kappa^*(1) = \kappa_0, \qquad \kappa^*(2) = \kappa_0 + \pi, \qquad \kappa^*(3) = \kappa_0 + 2\pi$$
   over the entire parameter space $\mathcal{P}_n$.

*Scope note:* Global optimality $\kappa^*(n) = \kappa_0 + (n-1)\pi$ for unrestricted $n \ge 4$, necessity of the limiting parameters $(\alpha^*, \beta^*)$ along arbitrary optimizing sequences, and simultaneous approach to the flutter and divergence boundaries are not claimed here.
