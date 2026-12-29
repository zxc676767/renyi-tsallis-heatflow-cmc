# Sharp Breakdown of Complete Monotonicity and Concavity for Rényi and Tsallis Entropies Along the Heat Flow

Research manuscript ([`paper.tex`](paper.tex), [`paper.pdf`](paper.pdf)) and self-contained, zero-dependency, zero-`sorry` **Lean 4.16.0** formal verification ([`lean/`](lean/)) resolving complete monotonicity and concavity of Rényi and Tsallis entropies along the linear heat flow $X_t = X + \sqrt{t}\, Z_d$.

## Main Results

1. **Exact Bessel–Laplace Spectral Law for Tsallis-$m$ Entropy (Theorem 1.1):** For $X\sim\mathrm{Bern}(1/2)$, $M_m(\frac{s}{2m}) = C_m \int_0^\infty e^{-su} K_m(u)\,du$ with explicit Bessel kernel $K_m(u)$. At $m=2$, $K_2(u)=\frac{4}{\sqrt{\pi u}}\cos^2(\sqrt{u})\ge 0$ (explaining universal complete monotonicity of $T_2$), whereas at $m=3$, $K_3(u)=2+6J_0(2\sqrt{2u})$ attains $1+3J_0(\frac{19}{5})<-0.207<0$, refuting complete monotonicity of $T_3$ (and explicitly certifying $T_5^{(5)}(\frac{1}{2})<0$).
2. **Universal Breakdown of Rényi-$2$ Complete Monotonicity for All $\mathrm{Bern}(p)$ (Theorem 1.2):** Despite $M_2(t)$ being completely monotone, $h_2(\mathrm{Bern}(p)+\sqrt{t}\,Z)$ fails complete monotonicity for **every** $p\in(0,1)$: via imaginary-axis pole dominance ($|F(x-i/\pi)|/F(x)\to 2>1$) and explicit $h_2^{(9)}(\frac{1}{8})<0$ at $p=\frac{1}{2}$, and via the exact Bessel–Laplace density $\rho_c(u)=\frac{1}{2}-\sum_{n\ge 1}(-1)^{n-1}c^n\sqrt{u/n}\,J_1(2\sqrt{nu})$ satisfying $\liminf_{u\to\infty}\rho_c(u)=-\infty$ for all $p\in(0,1)\setminus\{\frac{1}{2}\}$.
3. **All-Dimension Right-Half-Plane Pole Obstruction (Theorem 1.3):** Via Vieta's formula on $F_m(u)=\sum_{j=0}^m \binom{m}{j} u^{j(m-j)}$ (leading coefficient $L_m \ge 6 > 2$ for all $m\ge 3$), $h_m'(\mathrm{Bern}(1/2)+\sqrt{t}\,Z_d)$ has a pole in $\{\operatorname{Re}(z)>0\}$ for **every** dimension $d\ge 1$ and **every** integer $m\ge 3$ (and likewise at $m=2$ in every $d\ge 2$ on three equidistant points).
4. **Breakdown of Concavity at $m = 8$ and Asymptotic Non-Concavity Law (Theorem 1.4):** Complementing Wu–Yu's concavity theorem for $\alpha\in[1,2]$ (`arXiv:2611.13040`), concavity ($k=2$) along the linear heat flow breaks down on $X\sim\mathrm{Bern}(1/2)$ at $m=8$ ($h_8''(\frac{5}{16})>0$), with exact asymptotic law $\lim_{m\to\infty} m^2 g_m''(2tm) = \frac{1-2t}{16t^3} > 0$ for every $t\in(\frac{1}{4},\frac{1}{2})$, and earliest breakdown table $(m,k)=(8,2), (5,3), (4,4), (3,5), (2,9)$ all machine-certified in Lean 4.16.0.

## Machine-Checked Verification (Lean 4.16.0)

| Module | Certified Theorems | Axioms |
|---|---|---|
| [`IntervalCerts.lean`](lean/RenyiCMC/IntervalCerts.lean) | `tsallis3_bessel_J0_negative`, `tsallis5_deriv5_breakdown_s5`, `exp_taylor_enclosures`, `renyi8_concavity_breakdown_s5`, `renyi2_deriv9_breakdown_s_half`, `renyi3_deriv5_breakdown_s4`, `renyi4_deriv4_breakdown_s4`, `renyi5_deriv3_breakdown_s4`, `vieta_leading_coeff_all_m_ge_3` | Zero `Classical.choice` (8 zero-axiom `decide` certs + `[propext, Quot.sound]` induction) |
| [`SpectralAlgebra.lean`](lean/RenyiCMC/SpectralAlgebra.lean) | `rhp_reciprocal_pos`, `almost_periodic_limsup_pos`, `bernoulli_tuple_variance_nat` | Zero `Classical.choice` (2 zero-axiom + `[propext]`) |

```bash
cd lean
lake build
```
