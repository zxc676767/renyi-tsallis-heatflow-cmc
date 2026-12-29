# Exact Sharp Concavity Dichotomy ($\alpha = 3$) and Breakdown of Complete Monotonicity for Rényi and Tsallis Entropies Along the Heat Flow

Research manuscript ([`paper.tex`](paper.tex), [`paper.pdf`](paper.pdf)) and self-contained, zero-dependency, zero-`sorry`, zero-`Classical.choice` **Lean 4.16.0** formal verification ([`lean/`](lean/)) establishing the exact sharp concavity threshold $\alpha = 3$ and the complete-monotonicity breakdown mechanisms for Rényi and Tsallis entropies along the linear heat flow $X_t = X + \sqrt{t}\, Z_d$.

## Main Results

1. **Exact Sharp Concavity Dichotomy at $\alpha = 3$ (Theorem 1.1):**
   - **Universal Concavity for ALL $\alpha \in (0, 3]$ in $d = 1$:** Via the exact sum-of-squares dissipation identity ($W_t := -\alpha\ln f_t$, $\mu_t := \mathbb{E}_{p_{\alpha,t}}[(W_t')^2]$),
     $$-4\alpha^2 h_\alpha''(X_t) = \frac{3-\alpha}{9}\,\mathbb{E}_{p_{\alpha,t}}[(W_t')^4] + \frac{9-\alpha}{9}\,\mu_t^2 + 2\alpha\,\mathbb{E}_{p_{\alpha,t}}\!\left[\left(W_t'' - \frac{2}{3}\mu_t - \frac{1}{3}(W_t')^2\right)^2\right] > 0,$$
     $h_\alpha(X_t)$ is concave on $(0,\infty)$ for **every** $\alpha \in (0, 3]$ (strictly improving Wu–Yu `arXiv:2611.13040` from $[1, 2]$ to the exact sharp threshold $(0, 3]$!).
   - **Universal Breakdown for EVERY $\alpha > 3$ in EVERY Dimension $d \ge 1$ on $C^\infty$ Strictly Log-Concave Densities:** Setting the SOS square to zero yields the Riccati ODE $W'' = \frac{2}{3}\mu + \frac{1}{3}(W')^2$ with extremizer $W_3(x) = -3\ln\cos(\omega x)$. Smoothly regularizing $W_k(x) = -k\ln\cos x$ ($3 < k < \alpha$) gives $C^\infty$, strictly positive, **strictly log-concave** Schwartz densities $f_\delta \propto e^{-W_{k,\delta}/\alpha}$ with
     $$\lim_{\delta\to 0^+} h_\alpha''(f_\delta * \phi_t)\Big|_{t=0^+} = +\frac{k^3(k-2)}{2\alpha^2(k-1)^2(k-3)}(\alpha - k) > 0,$$
     and tensoring with $\mathcal{N}(0, I_{d-1})$ extends the breakdown to every dimension $d \ge 1$.
2. **Exact Bessel–Laplace Spectral Law for Tsallis-$m$ Entropy (Theorem 1.2):** On $X\sim\mathrm{Bern}(1/2)$, $K_2(u)=\frac{4}{\sqrt{\pi u}}\cos^2(\sqrt{u})\ge 0$ explains universal complete monotonicity of $T_2$, whereas $K_3(u)=2+6J_0(2\sqrt{2u})$ attains $1+3J_0(\frac{19}{5})<-0.207<0$, refuting complete monotonicity of $T_3$ (and explicitly certifying $T_5^{(5)}(\frac{1}{2})<0$).
3. **Universal Breakdown of Rényi-$2$ Complete Monotonicity for All $\mathrm{Bern}(p)$ (Theorem 1.3):** $h_2(\mathrm{Bern}(p)+\sqrt{t}\,Z)$ fails complete monotonicity for **every** $p\in(0,1)$: via imaginary-axis pole dominance and explicit $h_2^{(9)}(\frac{1}{8})<0$ at $p=\frac{1}{2}$, and via growing Bessel oscillations $\liminf_{u\to\infty}\rho_c(u)=-\infty$ for $p\neq\frac{1}{2}$.
4. **All-Dimension Right-Half-Plane Pole Obstruction (Theorem 1.4):** Via Vieta's formula on $F_m(u)=\sum_{j=0}^m \binom{m}{j} u^{j(m-j)}$ ($L_m \ge 6 > 2$ for all $m\ge 3$), $h_m'(\mathrm{Bern}(1/2)+\sqrt{t}\,Z_d)$ has a pole in $\{\operatorname{Re}(z)>0\}$ for **every** $d\ge 1$ and $m\ge 3$ (and likewise at $m=2$ in every $d\ge 2$ on three equidistant points).
5. **Bernoulli Concavity Breakdown at $m = 8$ and Curie–Weiss Law (Theorem 1.5):** Certified $h_8''(\frac{5}{16})>0$, exact asymptotic law $\lim_{m\to\infty} m^2 g_m''(2tm) = \frac{1-2t}{16t^3} > 0$ on $t\in(\frac{1}{4},\frac{1}{2})$, and certified breakdown table $(m,k)=(8,2), (5,3), (4,4), (3,5), (2,9)$.

## Machine-Checked Verification (Lean 4.16.0 — 15 Audited Theorems)

| Module | Certified Theorems | Axioms |
|---|---|---|
| [`IntervalCerts.lean`](lean/RenyiCMC/IntervalCerts.lean) | 9 theorems: `tsallis3_bessel_J0_negative`, `tsallis5_deriv5_breakdown_s5`, `exp_taylor_enclosures`, `renyi8_concavity_breakdown_s5`, `renyi2_deriv9_breakdown_s_half`, `renyi3_deriv5_breakdown_s4`, `renyi4_deriv4_breakdown_s4`, `renyi5_deriv3_breakdown_s4`, `vieta_leading_coeff_all_m_ge_3` | **Zero `Classical.choice`** (8 zero-axiom `decide` certs + constructive induction) |
| [`SpectralAlgebra.lean`](lean/RenyiCMC/SpectralAlgebra.lean) | 6 theorems: `renyi_1d_sos_dissipation_identity`, `renyi_1d_concavity_all_alpha_le_3`, `cosine_power_nonconcavity_all_alpha_gt_3`, `rhp_reciprocal_pos`, `almost_periodic_limsup_pos`, `bernoulli_tuple_variance_nat` | **Zero `Classical.choice`** (100% constructive ordered-field proofs) |

```bash
cd lean
lake build
```
