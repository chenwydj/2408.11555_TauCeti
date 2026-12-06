/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Capacity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Appendix A: scaling and translation invariance of the `p`-capacity

"Immediate from the definition is the scaling property (A.1)": for `λ > 0`,

`cap_p(λF, λΩ) = λ^{N-p} cap_p(F, Ω)`,

in particular `cap_p(K̄_λ, K_{3λ}) = λ^{N-p} cap_p(K̄_1, K_3)`.  We also prove the translation
invariance `cap_p(y + F, y + Ω) = cap_p(F, Ω)`, used tacitly in the paper for cubes `K_ρ(y)`.
-/

namespace StefanModulus

open MeasureTheory Set Metric
open scoped ContDiff Pointwise

variable {N : ℕ}

lemma grad_comp_smul {φ : Sp N → ℝ} (hφ : Differentiable ℝ φ) (c : ℝ) (x : Sp N) :
    grad (fun y => φ (c • y)) x = c • grad φ (c • x) := by
  have h := (hφ (c • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  have e : (fun y => φ (c • y)) = φ ∘ HSMul.hSMul c := rfl
  funext i
  simp only [grad, Pi.smul_apply, smul_eq_mul]
  rw [e, h.fderiv]
  simp

lemma grad_comp_add (φ : Sp N → ℝ) (y x : Sp N) :
    grad (fun z => φ (z + y)) x = grad φ (x + y) := by
  funext i
  simp only [grad]
  rw [fderiv_comp_add_right]

/-- Energy of a rescaled function: `∫ |D(φ(lam⁻¹ ·))|^p = lam^{N-p} ∫ |Dφ|^p`. -/
lemma energy_comp_inv_smul {p lam : ℝ} (hlam : 0 < lam) {φ : Sp N → ℝ} (hφ : Differentiable ℝ φ) :
    ∫ x, enorm (grad (fun y => φ (lam⁻¹ • y)) x) ^ p =
      lam ^ ((N : ℝ) - p) * ∫ x, enorm (grad φ x) ^ p := by
  have e1 : ∀ x, enorm (grad (fun y => φ (lam⁻¹ • y)) x) ^ p =
      (lam⁻¹) ^ p * enorm (grad φ (lam⁻¹ • x)) ^ p := by
    intro x
    rw [grad_comp_smul hφ, enorm_smul, abs_of_pos (inv_pos.2 hlam),
      Real.mul_rpow (inv_pos.2 hlam).le (enorm_nonneg _)]
  simp_rw [e1]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (μ := volume) (fun y => enorm (grad φ y) ^ p) hlam.le,
    Module.finrank_fin_fun, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le, ← Real.rpow_natCast, ← Real.rpow_add hlam]
  ring_nf

lemma capAdmissible_comp_inv_smul {lam : ℝ} (hlam : 0 < lam) {F Ω : Set (Sp N)} {φ : Sp N → ℝ}
    (hφ : φ ∈ capAdmissible F Ω) : (fun y => φ (lam⁻¹ • y)) ∈ capAdmissible (lam • F) (lam • Ω) := by
  obtain ⟨h1, h2, h3, h4⟩ := hφ
  have hlam' : lam⁻¹ ≠ 0 := inv_ne_zero hlam.ne'
  refine ⟨h1.comp (contDiff_const_smul _), ?_, ?_, ?_⟩
  · exact h2.comp_homeomorph (Homeomorph.smulOfNeZero lam⁻¹ hlam')
  · have e := tsupport_comp_eq_preimage φ (Homeomorph.smulOfNeZero lam⁻¹ hlam')
    have e2 : (fun y => φ (lam⁻¹ • y)) = φ ∘ (Homeomorph.smulOfNeZero lam⁻¹ hlam') := rfl
    rw [e2, e]
    intro x hx
    simp only [mem_preimage, Homeomorph.smulOfNeZero_apply] at hx
    refine ⟨lam⁻¹ • x, h3 hx, ?_⟩
    simp [smul_smul, hlam.ne']
  · rintro _ ⟨f, hf, rfl⟩
    simp only [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    exact h4 f hf

/-- **Scaling of the capacity (A.1)**: `cap_p(λF, λΩ) = λ^{N-p} cap_p(F, Ω)` for `λ > 0`. -/
theorem capacity_smul {p lam : ℝ} (hlam : 0 < lam) (F Ω : Set (Sp N)) :
    capacity p (lam • F) (lam • Ω) = lam ^ ((N : ℝ) - p) * capacity p F Ω := by
  unfold capacity
  have hset : (fun φ : Sp N → ℝ => ∫ x, enorm (grad φ x) ^ p) '' capAdmissible (lam • F) (lam • Ω) =
      lam ^ ((N : ℝ) - p) • ((fun φ : Sp N → ℝ => ∫ x, enorm (grad φ x) ^ p) ''
        capAdmissible F Ω) := by
    ext e
    simp only [mem_image, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      set φ' : Sp N → ℝ := fun y => φ (lam • y) with hφ'
      have hφ'adm : φ' ∈ capAdmissible F Ω := by
        have h := capAdmissible_comp_inv_smul (inv_pos.2 hlam) hφ
        simp only [inv_inv] at h
        have e1 : lam⁻¹ • (lam • F) = F := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
        have e2 : lam⁻¹ • (lam • Ω) = Ω := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
        rwa [e1, e2] at h
      refine ⟨_, ⟨φ', hφ'adm, rfl⟩, ?_⟩
      have hd : Differentiable ℝ φ' := hφ'adm.1.differentiable (by simp)
      have heq : φ = fun y => φ' (lam⁻¹ • y) := by
        funext y; simp [hφ', smul_smul, hlam.ne']
      rw [heq, energy_comp_inv_smul hlam hd]
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      refine ⟨_, capAdmissible_comp_inv_smul hlam hφ, ?_⟩
      exact energy_comp_inv_smul hlam (hφ.1.differentiable (by simp))
  rw [hset, Real.sInf_smul_of_nonneg (by positivity), smul_eq_mul]

/-- **(A.1)** for cubes: `cap_p(K̄_λ, K_{3λ}) = λ^{N-p} cap_p(K̄_1, K_3)`. -/
theorem capacity_closedCube_smul {p lam : ℝ} (hlam : 0 < lam) :
    capacity p (closedCube (0 : Sp N) lam) (cube 0 (3 * lam)) =
      lam ^ ((N : ℝ) - p) * capacity p (closedCube (0 : Sp N) 1) (cube 0 3) := by
  rw [← capacity_smul hlam]
  congr 1
  · simp only [closedCube]
    rw [smul_closedBall _ _ zero_le_one, smul_zero, Real.norm_eq_abs, abs_of_pos hlam, mul_one]
  · simp only [cube]
    rw [smul_ball hlam.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hlam, mul_comm]

lemma capAdmissible_comp_sub {F Ω : Set (Sp N)} {φ : Sp N → ℝ} (y : Sp N)
    (hφ : φ ∈ capAdmissible F Ω) :
    (fun x => φ (x + -y)) ∈ capAdmissible ((· + y) '' F) ((· + y) '' Ω) := by
  obtain ⟨h1, h2, h3, h4⟩ := hφ
  refine ⟨h1.comp (contDiff_id.add contDiff_const), ?_, ?_, ?_⟩
  · exact h2.comp_homeomorph (Homeomorph.addRight (-y))
  · have e := tsupport_comp_eq_preimage φ (Homeomorph.addRight (-y))
    have e2 : (fun x => φ (x + -y)) = φ ∘ (Homeomorph.addRight (-y)) := rfl
    rw [e2, e]
    intro x hx
    simp only [mem_preimage, Homeomorph.coe_addRight] at hx
    exact ⟨x + -y, h3 hx, by simp⟩
  · rintro _ ⟨f, hf, rfl⟩
    simp only [add_neg_cancel_right]
    exact h4 f hf

/-- **Translation invariance of the capacity**: `cap_p(y + F, y + Ω) = cap_p(F, Ω)`. -/
theorem capacity_translate (p : ℝ) (F Ω : Set (Sp N)) (y : Sp N) :
    capacity p ((· + y) '' F) ((· + y) '' Ω) = capacity p F Ω := by
  unfold capacity
  congr 1
  ext e
  simp only [mem_image]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have h := capAdmissible_comp_sub (-y) hφ
    have e1 : (· + -y) '' ((· + y) '' F) = F := by
      rw [image_image]; simp
    have e2 : (· + -y) '' ((· + y) '' Ω) = Ω := by
      rw [image_image]; simp
    rw [e1, e2, neg_neg] at h
    refine ⟨_, h, ?_⟩
    simp_rw [grad_comp_add]
    exact integral_add_right_eq_self (fun x => enorm (grad φ x) ^ p) y
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨_, capAdmissible_comp_sub y hφ, ?_⟩
    simp_rw [grad_comp_add]
    exact integral_add_right_eq_self (fun x => enorm (grad φ x) ^ p) (-y)

end StefanModulus
