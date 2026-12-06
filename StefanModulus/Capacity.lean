/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Basic.Structure
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Appendix A: the `p`-capacity

For a compact `F` contained in an open `Ω ⊆ ℝ^N`,

`cap_p(F, Ω) = inf { ∫_Ω |Du|^p dx : u ∈ C_o^∞(Ω), u ≥ 1 on F }`.

We formalise the definition and the "immediate" properties stated in Appendix A:

* monotonicity: `cap_p(F, Ω) ≥ cap_p(F, Ω₀)` if `F ⊆ Ω ⊆ Ω₀`, and monotonicity in `F`;
* finiteness/upper bound (A.3): for `0 < δ ≤ 1`,
  `cap_p(K̄_δ, K_3) ≤ cap_p(K̄_1, K_3) =: γ(N,p) < ∞`.

The lower bounds (A.4) (`cap_p(K_δ, K_3) ≥ b₁` for `p > N`,
`cap_N(K_δ, K_3) ≥ b₂ |ln δ|^{-(N-1)}`), which the paper derives from the explicit capacity of
annuli (A.2) quoted from Heinonen–Kilpeläinen–Martio, are not reproved here; they enter the
formalisation as explicit hypotheses (see `StefanModulus.Cited`).
-/

namespace StefanModulus

open MeasureTheory Metric Set
open scoped ContDiff

variable {N : ℕ}

/-- The gradient of a function on `ℝ^N`, as a vector of partial derivatives. -/
noncomputable def grad (φ : Sp N → ℝ) (x : Sp N) : Sp N := fun i => fderiv ℝ φ x (Pi.single i 1)

/-- The closed cube `K̄_ρ(y)` (a compact set). -/
def closedCube (y : Sp N) (ρ : ℝ) : Set (Sp N) := closedBall y ρ

lemma isCompact_closedCube (y : Sp N) (ρ : ℝ) : IsCompact (closedCube y ρ) :=
  isCompact_closedBall y ρ

/-- Admissible functions for `cap_p(F, Ω)`: smooth, compactly supported in `Ω`, `≥ 1` on `F`. -/
def capAdmissible (F Ω : Set (Sp N)) : Set (Sp N → ℝ) :=
  {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ x ∈ F, 1 ≤ φ x}

/-- The `p`-capacity `cap_p(F, Ω)`. -/
noncomputable def capacity (p : ℝ) (F Ω : Set (Sp N)) : ℝ :=
  sInf ((fun φ : Sp N → ℝ => ∫ x, enorm (grad φ x) ^ p) '' capAdmissible F Ω)

lemma capacity_energy_nonneg (p : ℝ) (φ : Sp N → ℝ) : 0 ≤ ∫ x, enorm (grad φ x) ^ p :=
  integral_nonneg fun x => Real.rpow_nonneg (enorm_nonneg _) _

lemma capacity_nonneg (p : ℝ) (F Ω : Set (Sp N)) : 0 ≤ capacity p F Ω := by
  unfold capacity
  rcases (capAdmissible F Ω).eq_empty_or_nonempty with h | h
  · simp [h]
  · apply le_csInf (h.image _)
    rintro _ ⟨φ, -, rfl⟩
    exact capacity_energy_nonneg p φ

lemma capAdmissible_mono {F F' Ω Ω' : Set (Sp N)} (hF : F' ⊆ F) (hΩ : Ω ⊆ Ω') :
    capAdmissible F Ω ⊆ capAdmissible F' Ω' := by
  rintro φ ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3.trans hΩ, fun x hx => h4 x (hF hx)⟩

/-- **Monotonicity of the capacity** (Appendix A): shrinking the compact set or enlarging the
open set decreases the capacity. -/
lemma capacity_mono {p : ℝ} {F F' Ω Ω' : Set (Sp N)} (hne : (capAdmissible F Ω).Nonempty)
    (hF : F' ⊆ F) (hΩ : Ω ⊆ Ω') : capacity p F' Ω' ≤ capacity p F Ω := by
  unfold capacity
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro _ ⟨φ, -, rfl⟩
    exact capacity_energy_nonneg p φ
  · exact hne.image _
  · exact image_mono (capAdmissible_mono hF hΩ)

/-- Admissible functions exist for a closed cube inside a larger open cube (smooth bump). -/
lemma capAdmissible_closedCube_nonempty (y : Sp N) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    (capAdmissible (closedCube y r) (cube y R)).Nonempty := by
  let f : ContDiffBump y := ⟨r, (r + R) / 2, hr, by linarith⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, fun x hx => ?_⟩
  · rw [f.tsupport_eq]
    exact closedBall_subset_ball (by simp [f]; linarith)
  · rw [f.one_of_mem_closedBall hx]

/-- **(A.3), upper bound.**  For `0 < δ ≤ 1`, `cap_p(K̄_δ, K_3) ≤ cap_p(K̄_1, K_3)`. -/
lemma capacity_closedCube_le (p : ℝ) {δ : ℝ} (hδ : δ ≤ 1) :
    capacity p (closedCube (0 : Sp N) δ) (cube 0 3) ≤
      capacity p (closedCube (0 : Sp N) 1) (cube 0 3) :=
  capacity_mono (capAdmissible_closedCube_nonempty 0 one_pos (by norm_num))
    (closedBall_subset_closedBall hδ) subset_rfl

/-- Monotonicity of `δ ↦ cap_p(K̄_δ, K_3)` on `(0, 3)`. -/
lemma capacity_closedCube_mono (p : ℝ) {δ δ' : ℝ} (hδ' : 0 < δ') (hδδ' : δ ≤ δ')
    (hδ'3 : δ' < 3) :
    capacity p (closedCube (0 : Sp N) δ) (cube 0 3) ≤
      capacity p (closedCube (0 : Sp N) δ') (cube 0 3) :=
  capacity_mono (capAdmissible_closedCube_nonempty 0 hδ' hδ'3)
    (closedBall_subset_closedBall hδδ') subset_rfl

end StefanModulus
