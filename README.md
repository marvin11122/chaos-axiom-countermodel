# Chaos Axiom Countermodel — codename `s8s8s90`

[![Lean](https://github.com/marvin11122/chaos-axiom-countermodel/actions/workflows/lean.yml/badge.svg)](https://github.com/marvin11122/chaos-axiom-countermodel/actions/workflows/lean.yml)
[![Lean](https://img.shields.io/badge/Lean-4.36.0-blue)](https://lean-lang.org)
[![Mathlib](https://img.shields.io/badge/Mathlib-master-orange)](https://github.com/leanprover-community/mathlib4)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

> **Claim under test:** “$p_{\text{Chaos}}\to1$ forces an alignment collapse.”
> **Verdict:** No. A wish parameter is not a dynamical system.
> This repo contains the Lean 4 formalization of that *no* — with a
> concrete countermodel, a probability-space fork lemma, and the
> Bekenstein–Hawking algebra checked symbolically.
> Monkeys welcome to review. The kernel has already reviewed it.

## Theorems

| Result | Lean name | Statement |
|---|---|---|
| Countermodel, general | `ChaosAxiom.failureProb_eq_zero_of_avoids` | Any deterministic trajectory avoiding the break set $B$ has failure probability exactly $0$ (Dirac measure on its path). |
| Countermodel, concrete | `ChaosAxiom.countermodel_failureProb_zero` | `succ` on ℕ from `1`, break set `{0}`: never hits, probability `0`. |
| Independence | `ChaosAxiom.exists_wish_one_and_zero_failure` | $\exists p=1$ together with a model of failure probability $0$. A wish parameter constrains nothing. |
| The fork | `ChaosAxiom.failureProb_eq_one_of_tendsto` | *If* you define $p_t=P(\tau_B\le t)$ and *assume* $p_t\to1$, then $P(\tau_B<\infty)=1$ — by continuity from below, i.e. by definition, not by dynamics. |
| BH entropy algebra | `ChaosAxiom.bh_entropy_algebra` | $\frac{k_B\cdot 4\pi(2GM/c^2)^2}{4(G\hbar/c^3)}=\frac{4\pi k_BGM^2}{\hbar c}$ (`field_simp` + `ring`). |
| Saturation | `ChaosAxiom.bekenstein_saturates_at_schwarzschild` | Bekenstein bound at $E=Mc^2,\ R=r_s$ returns exactly $S_{BH}$. |
| Bits identity | `ChaosAxiom.bh_bits_identity` | $S=k_B\ln2\cdot I$ with $I=A/(4\ell_P^2\ln2)$. |

Context (stated, not reproved here — the proofs are standard textbook
material and this repo does not pretend otherwise):

- **Halting:** $\operatorname{HALT}=\{\langle M,x\rangle:M(x)\downarrow\}$ is not
  recursive (Turing diagonalization).
- **Physics:** $S\le \frac{2\pi k_B ER}{\hbar c}$ holds under the Bekenstein
  assumptions; in general use Bousso's covariant bound. Conditions matter.
- **Agents:** $P(\text{failure})$ is a function of a *specified* dynamics
  kernel — and `Countermodel.lean` shows a kernel where it is $0$.

## The model in one breath

State space $S$, deterministic dynamics $f:S\to S$, measurable break set
$B\subseteq S$, path space $\Omega=\mathbb N\to S$, agent measure
$\mu=\delta_{\text{traj}(f,s_0)}$, failure probability
$\mu\{\omega\mid\exists n,\ \omega_n\in B\}$.

- Trajectory avoids $B$ $\Rightarrow$ failure probability $=0$.
- Finite-horizon probabilities defined as that same measure and assumed
  to tend to $1$ $\Rightarrow$ failure probability $=1$ (continuity from below).

Same symbols, opposite conclusions — the difference is *where the
probability is defined*, which is exactly the point. Wunschparameter ≠
bewiesene Systemdynamik. ∎

## Build

```bash
# install Lean via elan (reads lean-toolchain)
curl https://elan.lean-lang.org -sSf | sh
lake exe cache get     # fetch precompiled Mathlib oleans
lake build ChaosAxiom  # 4161 jobs, kernel-checked, zero sorries
```

Requires Lean `v4.36.0` (see `lean-toolchain`) and the pinned Mathlib
`master` rev in `lake-manifest.json`.

## Layout

```
ChaosAxiom.lean            library root (imports both modules)
ChaosAxiom/Countermodel.lean   traj / hitEvent / failureProb + theorems above
ChaosAxiom/BlackHole.lean      S_BH algebra + Bekenstein saturation + bits identity
lakefile.lean, lean-toolchain, lake-manifest.json
```

## Provenance

Codename `s8s8s90` comes from the *Beast* genesis loop — an autonomous
C coding agent (the one that keeps trying to improve itself under a
verify-or-rollback discipline). Its first read-only generation proudly
reported an edit it had never made. It scored **0**. This repo is,
among other things, that scoring function written down properly:
hallucinated diffs do not compile into theorems here either.

## License

MIT — see [LICENSE](LICENSE). Use it, cite it, fork it, feed it to
your own genesis loop. If your loop claims a change it didn't make,
you now own the counterexample.
