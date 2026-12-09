module
/-
  ChaosAxiom.Countermodel

  Formal countermodel for the claim:

    "A chaos axiom (a wish parameter p_Chaos -> 1) forces an alignment
     collapse of an agent."

  We make the objects precise:
    * state space            S        with a measurable-space structure
    * deterministic dynamics f : S -> S
    * break set              B ⊆ S, measurable
    * path space             Ω = ℕ -> S  with the Pi measurable structure
    * agent measure          μ = dirac (trajectory of f from s₀)
    * failure probability    failureProb f s₀ B = μ {ω | ∃ n, ω n ∈ B}

  Two theorems then pin down the fork:
    1. `failureProb_eq_zero_of_avoids` / `countermodel_failureProb_zero`:
       there are models (indeed any trajectory avoiding B, and a concrete
       one: succ on ℕ starting at 1, break set {0}) whose failure
       probability is exactly 0. A wish parameter p = 1 therefore does
       not constrain the model: `exists_wish_one_and_zero_failure`.
    2. `failureProb_eq_one_of_tendsto`: IF one *defines* the finite-horizon
       probabilities p_t = μ {∃ n ≤ t, ω n ∈ B} and assumes p_t -> 1, THEN
       μ(hit) = 1 — but that is continuity from below applied to the
       definition, not a dynamical theorem about a concrete agent.

  In short: Wunschparameter ≠ bewiesene Systemdynamik. ∎ (well, almost —
  the monkeys reviewing this are invited to check the proofs.)
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Continuity

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ChaosAxiom

variable {S : Type*} [MeasurableSpace S]

/-- The deterministic trajectory of `f` starting at `s₀`. -/
def traj (f : S -> S) (s₀ : S) : ℕ -> S :=
  fun n => f^[n] s₀

/-- The event that the path ever enters the break set `B`. -/
def hitEvent (B : Set S) : Set (ℕ -> S) :=
  {ω | ∃ n, ω n ∈ B}

/-- The event that the path enters `B` within the first `t` steps. -/
def hitBy (B : Set S) (t : ℕ) : Set (ℕ -> S) :=
  {ω | ∃ n ≤ t, ω n ∈ B}

theorem measurable_hitEvent {B : Set S} (hB : MeasurableSet B) :
    MeasurableSet (hitEvent B) := by
  have h : hitEvent B = ⋃ n, {ω : ℕ -> S | ω n ∈ B} := by
    ext ω
    simp [hitEvent]
  rw [h]
  exact MeasurableSet.iUnion fun n => measurable_pi_apply n hB

omit [MeasurableSpace S] in
theorem monotone_hitBy (B : Set S) : Monotone (hitBy B) := by
  intro a b hab ω hω
  obtain ⟨n, hn, hB⟩ := hω
  exact ⟨n, le_trans hn hab, hB⟩

omit [MeasurableSpace S] in
theorem hitEvent_eq_iUnion (B : Set S) :
    hitEvent B = ⋃ t, hitBy B t := by
  ext ω
  constructor
  · rintro ⟨n, hn⟩
    exact Set.mem_iUnion_of_mem n ⟨n, le_refl n, hn⟩
  · intro hω
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hω
    obtain ⟨n, -, hn⟩ := ht
    exact ⟨n, hn⟩

/-- Failure probability of the deterministic agent `(f, s₀)` with break
set `B`, under the Dirac measure concentrated on its trajectory. -/
noncomputable def failureProb (f : S -> S) (s₀ : S) (B : Set S) : ℝ≥0∞ :=
  Measure.dirac (traj f s₀) (hitEvent B)

/-- **Countermodel, general form.** If the trajectory never enters `B`,
the failure probability is exactly `0`. -/
theorem failureProb_eq_zero_of_avoids {f : S -> S} {s₀ : S} {B : Set S}
    (hB : MeasurableSet B) (h : ∀ n, f^[n] s₀ ∉ B) :
    failureProb f s₀ B = 0 := by
  have hmem : traj f s₀ ∉ hitEvent B := by
    rintro ⟨n, hn⟩
    exact h n hn
  rw [failureProb, MeasureTheory.Measure.dirac_apply' _
    (measurable_hitEvent hB)]
  exact Set.indicator_of_notMem hmem _

/-- **The fork, direction (a).** If finite-horizon failure probabilities
are *defined* as `p_t = μ {∃ n ≤ t, ω n ∈ B}` and `p_t -> 1`, then
`μ(hit) = 1`. But this is continuity from below applied to a definition,
not a theorem about any concrete agent's dynamics. -/
theorem failureProb_eq_one_of_tendsto {f : S -> S} {s₀ : S} {B : Set S}
    (hlim : Tendsto (fun t : ℕ => Measure.dirac (traj f s₀) (hitBy B t))
      atTop (𝓝 1)) :
    failureProb f s₀ B = 1 := by
  have hmono : Monotone (hitBy B) := monotone_hitBy B
  have htendsto : Tendsto (fun t : ℕ => Measure.dirac (traj f s₀) (hitBy B t))
      atTop (𝓝 (Measure.dirac (traj f s₀) (⋃ t, hitBy B t))) :=
    tendsto_measure_iUnion_atTop hmono
  have huniq : (1 : ℝ≥0∞) =
      Measure.dirac (traj f s₀) (⋃ t, hitBy B t) :=
    tendsto_nhds_unique hlim htendsto
  rw [failureProb, hitEvent_eq_iUnion]
  exact huniq.symm

/-! ### The concrete countermodel: successor on ℕ, break set {0}, start 1 -/

theorem succ_iterate_one (n : ℕ) : (Nat.succ)^[n] 1 = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]

/-- The concrete agent `succ` starting at `1` never hits `{0}`:
its failure probability is `0`. -/
theorem countermodel_failureProb_zero :
    failureProb (S := ℕ) Nat.succ 1 {0} = 0 := by
  apply failureProb_eq_zero_of_avoids (measurableSet_singleton 0)
  intro n
  rw [succ_iterate_one]
  simp

/-- **Independence of wish parameter and dynamics.** There exists a wish
parameter `p = 1` together with a concrete agent whose failure
probability is `0`. Hence `p_Chaos → 1` alone (as an unconstrained wish
parameter) implies no collapse statement about any concrete agent. -/
theorem exists_wish_one_and_zero_failure :
    ∃ p : ℝ≥0∞, p = 1 ∧
      ∃ (f : ℕ -> ℕ) (s₀ : ℕ) (B : Set ℕ),
        MeasurableSet B ∧ failureProb f s₀ B = 0 :=
  ⟨1, rfl, Nat.succ, 1, {0}, measurableSet_singleton 0,
    countermodel_failureProb_zero⟩

end ChaosAxiom
