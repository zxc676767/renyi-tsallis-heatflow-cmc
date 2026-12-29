# Spectral and Complex-Analytic Breakdown of Complete Monotonicity for Rényi and Tsallis Entropies Along the Heat Flow, and the Dimensional Concavity Phase Transition

Research manuscript ([`paper.tex`](paper.tex), [`paper.pdf`](paper.pdf)) and self-contained, zero-dependency, zero-`sorry`, zero-`Classical.choice` **Lean 4.16.0** formal verification ([`lean/`](lean/)) establishing exact spectral, complex-analytic, and asymptotic breakdown theorems for complete monotonicity and discrete concavity of Rényi and Tsallis entropies along the linear heat flow $X_t = X + \sqrt{t}\, Z_d$, complemented by an independent five-line Bochner–Witten sum-of-squares derivation and Lean 4 formalization of the continuum dimensional concavity phase transition (concurrently and independently discovered by [`blakestone-x/math`](https://github.com/blakestone-x/math), December 26, 2026).

## Main Results

1. **Exact Bessel–Laplace Spectral Law for Tsallis-$m$ Entropy (Theorem 1.1):** On $X\sim\mathrm{Bern}(1/2)$, $M_m(\frac{s}{2m})$ admits an explicit Bessel–Laplace spectral density $K_m(u)$. At $m=2$, $K_2(u)=\frac{4}{\sqrt{\pi u}}\cos^2(\sqrt{u})\ge 0$ explains universal complete monotonicity of $T_2$, whereas at $m=3$, $K_3(u)=2+6J_0(2\sqrt{2u})$ attains $1+3J_0(\frac{19}{5})<-0.207<0$ (refuting complete monotonicity of $T_3$), and at $m=5$ we certify $T_5^{(5)}(\frac{1}{2})<0$.
2. **Universal Breakdown of Rényi-$2$ Complete Monotonicity for All $\mathrm{Bern}(p)$ (Theorem 1.2):** Complete monotonicity of $h_2'(X+\sqrt{t}\,Z)$ fails for **every** $p\in(0,1)$ even though $M_2(t)=e^{-h_2(t)}$ is universally completely monotone: at $p=\frac{1}{2}$, imaginary-axis poles yield explicit $h_2^{(9)}(\frac{1}{8})<0$; for every $p\neq\frac{1}{2}$, the exact Bessel–Laplace spectral density $\rho_c(u)$ oscillates with amplitude $\Theta(u^{1/4})$ and satisfies $\liminf_{u\to\infty}\rho_c(u)=-\infty$.
3. **All-Dimension Vieta Right-Half-Plane Pole Obstruction (Theorem 1.3):** Via an all-order inductive Vieta leading-coefficient bound $L_m\ge 6>2$ ($m\ge 3$) and an equidistant $3$-point law at $m=2$, $h_m'(X+\sqrt{t}\,Z_d)$ admits a pole strictly inside $\{\operatorname{Re}(z)>0\}$ for **every** dimension $d\ge 1$ and **every** integer $m\ge 2$.
4. **Bernoulli Concavity Breakdown at $m = 8$, Curie–Weiss Asymptotic Law, and Certified Table (Theorem 1.4):** Certified $h_8''(\frac{5}{16})>0$, exact Curie–Weiss non-concavity law $\lim_{m\to\infty} m^2 g_m''(2tm) = \frac{1-2t}{16t^3} > 0$ on $(\frac{1}{4},\frac{1}{2})$, and machine-certified finite-order violation table $(m,k)=(8,2), (5,3), (4,4), (3,5), (2,9)$.
5. **Dimensional Concavity Phase Transition — Independent 5-Line SOS/Bochner–Witten Derivation & Lean 4 Formalization (Theorem 1.5; cf. `blakestone-x/math`):**
   - *Concurrent prior art note:* The dimensional concavity phase transition of Rényi entropy ($\alpha = 3$ for $d \le 4$ and sharpness of $[1,2]$ as $d \to \infty$, along with the $d^{-1/3}$ transition order and sharp lower endpoint $a_d = \frac{2(d-1)^2}{2d^2+1}$) was discovered independently and concurrently in [`blakestone-x/math`](https://github.com/blakestone-x/math) (`Analysis/Renyi-Heat-Concavity-and-Fourier-Variance-20261226`, December 26, 2026).
   - *Complementary contribution:* We give a self-contained five-line Bochner–Witten and traceless/trace sum-of-squares derivation establishing concavity on $\alpha \in [1, 3]$ in $d \in \{1, 2, 3, 4\}$ (and $\alpha \in (0, 3]$ in $d = 1$) with log-concave breakdown for all $\alpha > 3$ via regularizations of $W_k(x) = -k\ln\cos x$, an explicit polynomial-certified bound $\alpha \in \bigl[1,\; 2 + \frac{3}{\sqrt{d}+2}\bigr]$ for every $d \ge 5$, a two-line proof of Wu–Yu's dimension-free $[1, 2]$ theorem, the exact $1/d$ radial power-potential scaling law
     $$\lim_{d\to\infty} d\cdot\frac{-4\alpha^2 h_\alpha''(f_p*\phi_t)|_{t=0^+}}{\mu_p^2} = 2(2-\alpha) + \frac{4(\alpha-1)}{p}$$
     proving sharpness of $[1, 2]$ at both endpoints as $d \to \infty$, and a 100% constructive zero-`Classical.choice` Lean 4.16.0 formalization of all algebraic and polynomial identities.

## Machine-Checked Verification (Lean 4.16.0 — 19 Audited Theorems)

| Module | Certified Theorems | Axioms |
|---|---|---|
| [`IntervalCerts.lean`](lean/RenyiCMC/IntervalCerts.lean) | 9 theorems: `tsallis3_bessel_J0_negative`, `tsallis5_deriv5_breakdown_s5`, `exp_taylor_enclosures`, `renyi8_concavity_breakdown_s5`, `renyi2_deriv9_breakdown_s_half`, `renyi3_deriv5_breakdown_s4`, `renyi4_deriv4_breakdown_s4`, `renyi5_deriv3_breakdown_s4`, `vieta_leading_coeff_all_m_ge_3` | **Zero `Classical.choice`** (8 zero-axiom `decide` certs + constructive induction) |
| [`SpectralAlgebra.lean`](lean/RenyiCMC/SpectralAlgebra.lean) | 10 theorems: `renyi_1d_sos_dissipation_identity`, `renyi_1d_concavity_all_alpha_le_3`, `cosine_power_nonconcavity_all_alpha_gt_3`, `renyi_multivar_alpha_1_to_2_all_d`, `renyi_multivar_dim1_to_4_alpha3_sos`, `renyi_power_potential_high_d_limit`, `renyi_multivar_high_d_sos_poly_cert`, `rhp_reciprocal_pos`, `almost_periodic_limsup_pos`, `bernoulli_tuple_variance_nat` | **Zero `Classical.choice`** (100% constructive ordered-field proofs + zero-axiom polynomial cert) |

```bash
cd lean
lake build
```
