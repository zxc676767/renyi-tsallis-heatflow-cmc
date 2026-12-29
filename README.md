# Dimensional Phase Transition for Rényi Entropy Concavity ($\alpha = 3$ in $d \le 4$ to $[1,2]$ as $d \to \infty$) and Breakdown of Complete Monotonicity Along the Heat Flow

Research manuscript ([`paper.tex`](paper.tex), [`paper.pdf`](paper.pdf)) and self-contained, zero-dependency, zero-`sorry`, zero-`Classical.choice` **Lean 4.16.0** formal verification ([`lean/`](lean/)) uncovering the exact dimensional phase transition of Rényi entropy concavity along the linear heat flow $X_t = X + \sqrt{t}\, Z_d$ and establishing the complete-monotonicity breakdown mechanisms for Rényi and Tsallis entropies.

## Main Results

1. **Dimensional Phase Transition for Rényi Entropy Concavity (Theorem 1.1):**
   - **Exact Sharp Upper Threshold $\alpha^*(d) = 3$ in Dimensions $d \in \{1, 2, 3, 4\}$:** Combining the integrated Bochner–Witten identity with an orthogonal traceless/trace SOS decomposition, $h_\alpha(X_t)$ is concave on $(0,\infty)$ for **every** $\alpha \in [1, 3]$ in **every** dimension $d \in \{1, 2, 3, 4\}$ (and all $\alpha \in (0, 3]$ in $d = 1$), strictly improving Wu–Yu (`arXiv:2611.13040`) from $[1,2]$ to the exact threshold $\alpha = 3$. Conversely, for **every** $\alpha > 3$ and **every** $d \ge 1$, concavity fails on $C^\infty$ strictly log-concave Schwartz densities regularizing the Riccati extremizer $W_k(x) = -k\ln\cos x$ ($3 < k < \alpha$).
   - **Dimension-Dependent Improvement in Every Finite $d \ge 5$:** Concavity strictly beats Wu–Yu's $\alpha = 2$ on the explicit closed-form interval $\alpha \in \bigl[1,\; 2 + \frac{3}{\sqrt{d}+2}\bigr]$ for **every** $d \ge 5$, certified by an exact positive-coefficient polynomial in $u = \sqrt{d} - 2 \ge 0$.
   - **Exact Dimension-Free Sharpness of Wu–Yu's $[1, 2]$ at *Both* Endpoints $\alpha = 1$ and $\alpha = 2$ as $d \to \infty$:** After giving a two-line proof of Wu–Yu's $[1, 2]$ theorem across all $d \ge 1$, we prove on radial power potentials $W_p(x) = \frac{1}{p}|x|^p$ the exact law
     $$\lim_{d\to\infty} d\cdot\frac{-4\alpha^2 h_\alpha''(f_p*\phi_t)|_{t=0^+}}{\mu_p^2} = 2(2-\alpha) + \frac{4(\alpha-1)}{p}.$$
     Hence for **every** $\alpha > 2$, strictly log-concave polynomial densities $f_{2m} \propto e^{-|x|^{2m}/(2m\alpha)}$ ($2m > \frac{2(\alpha-1)}{\alpha-2}$) violate concavity for all sufficiently large $d$; and for **every** $\alpha \in (0, 1)$, smooth radial densities $f_{p,\varepsilon} \propto e^{-(|x|^2+\varepsilon^2)^{p/2}/(p\alpha)}$ ($0 < p < \frac{2(1-\alpha)}{2-\alpha}$) violate concavity for all sufficiently large $d$ (already in $d = 3$ for $\alpha \in (0, 0.125)$).
2. **Exact Bessel–Laplace Spectral Law for Tsallis-$m$ Entropy (Theorem 1.2):** $K_2(u)=\frac{4}{\sqrt{\pi u}}\cos^2(\sqrt{u})\ge 0$ explains universal complete monotonicity of $T_2$, whereas $K_3(u)=2+6J_0(2\sqrt{2u})$ attains $1+3J_0(\frac{19}{5})<-0.207<0$ (and $T_5^{(5)}(\frac{1}{2})<0$).
3. **Universal Breakdown of Rényi-$2$ Complete Monotonicity for All $\mathrm{Bern}(p)$ (Theorem 1.3):** Fails for **every** $p\in(0,1)$, with explicit $h_2^{(9)}(\frac{1}{8})<0$ at $p=\frac{1}{2}$ and $\liminf_{u\to\infty}\rho_c(u)=-\infty$ for $p\neq\frac{1}{2}$.
4. **All-Dimension Right-Half-Plane Pole Obstruction (Theorem 1.4):** Pole strictly inside $\{\operatorname{Re}(z)>0\}$ for **every** $d\ge 1$ and $m\ge 2$.
5. **Bernoulli Concavity Breakdown at $m = 8$ and Curie–Weiss Law (Theorem 1.5):** Certified $h_8''(\frac{5}{16})>0$, exact law $\lim_{m\to\infty} m^2 g_m''(2tm) = \frac{1-2t}{16t^3} > 0$ on $(\frac{1}{4},\frac{1}{2})$, and certified breakdown table $(m,k)=(8,2), (5,3), (4,4), (3,5), (2,9)$.

## Machine-Checked Verification (Lean 4.16.0 — 19 Audited Theorems)

| Module | Certified Theorems | Axioms |
|---|---|---|
| [`IntervalCerts.lean`](lean/RenyiCMC/IntervalCerts.lean) | 9 theorems: `tsallis3_bessel_J0_negative`, `tsallis5_deriv5_breakdown_s5`, `exp_taylor_enclosures`, `renyi8_concavity_breakdown_s5`, `renyi2_deriv9_breakdown_s_half`, `renyi3_deriv5_breakdown_s4`, `renyi4_deriv4_breakdown_s4`, `renyi5_deriv3_breakdown_s4`, `vieta_leading_coeff_all_m_ge_3` | **Zero `Classical.choice`** (8 zero-axiom `decide` certs + constructive induction) |
| [`SpectralAlgebra.lean`](lean/RenyiCMC/SpectralAlgebra.lean) | 10 theorems: `renyi_1d_sos_dissipation_identity`, `renyi_1d_concavity_all_alpha_le_3`, `cosine_power_nonconcavity_all_alpha_gt_3`, `renyi_multivar_alpha_1_to_2_all_d`, `renyi_multivar_dim1_to_4_alpha3_sos`, `renyi_power_potential_high_d_limit`, `renyi_multivar_high_d_sos_poly_cert`, `rhp_reciprocal_pos`, `almost_periodic_limsup_pos`, `bernoulli_tuple_variance_nat` | **Zero `Classical.choice`** (100% constructive ordered-field proofs + zero-axiom polynomial cert) |

```bash
cd lean
lake build
```
