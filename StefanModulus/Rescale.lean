/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Basic.SolutionLemmas
import StefanModulus.Cited
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Intrinsic rescaling (Section 4.6)

Let `u` be a weak sub/super-solution of the regularised problem (2.2) with latent heat `ν`,
regularisation parameter `ε` and vector field `A` on an open set `Ω`.  For `M > 0` and an affine
change of time `T(x, t) = (x, c₀ + τ t)` with `τ = M^{2-p}`, the function

`v(x, t) = u(x, c₀ + M^{2-p} t) / M`

is a weak sub/super-solution of the regularised problem with latent heat `ν/M`, parameter
`ε/M` and vector field `Ã(x,t,z,ζ) = M^{1-p} A(x, c₀ + M^{2-p} t, M z, M ζ)` (which satisfies
(1.3) with the same constants, `StructureCond.rescale`) on `T⁻¹(Ω)`.  This is the normalisation
used in Section 4.6 to reduce to `osc v ≤ 1`.
-/

namespace StefanModulus

open MeasureTheory Set Real Filter
open scoped ContDiff

variable {N : ℕ}

/-- The affine time map `T(x, t) = (x, c₀ + τ t)`. -/
def tmap (c0 τ : ℝ) (z : SpT N) : SpT N := (z.1, c0 + τ * z.2)

/-- Its inverse `(x, s) ↦ (x, (s - c₀)/τ)`. -/
noncomputable def tmapInv (c0 τ : ℝ) (z : SpT N) : SpT N := (z.1, (z.2 - c0) / τ)

lemma tmapInv_tmap {c0 τ : ℝ} (hτ : τ ≠ 0) (z : SpT N) : tmapInv c0 τ (tmap c0 τ z) = z := by
  simp only [tmap, tmapInv]; ext <;> simp; field_simp

lemma tmap_tmapInv {c0 τ : ℝ} (hτ : τ ≠ 0) (z : SpT N) : tmap c0 τ (tmapInv c0 τ z) = z := by
  simp only [tmap, tmapInv]; ext <;> simp; field_simp; ring

/-- `T` as a homeomorphism. -/
noncomputable def tmapHomeo (c0 τ : ℝ) (hτ : τ ≠ 0) : SpT N ≃ₜ SpT N where
  toFun := tmap c0 τ
  invFun := tmapInv c0 τ
  left_inv := tmapInv_tmap hτ
  right_inv := tmap_tmapInv hτ
  continuous_toFun := by unfold tmap; fun_prop
  continuous_invFun := by unfold tmapInv; fun_prop

/-- `T` as a measurable equivalence. -/
noncomputable def tmapEquiv (c0 τ : ℝ) (hτ : τ ≠ 0) : SpT N ≃ᵐ SpT N :=
  (tmapHomeo c0 τ hτ).toMeasurableEquiv

lemma coe_tmapEquiv (c0 τ : ℝ) (hτ : τ ≠ 0) : ⇑(tmapEquiv (N := N) c0 τ hτ) = tmap c0 τ := rfl

lemma measurable_tmap (c0 τ : ℝ) : Measurable (tmap (N := N) c0 τ) := by
  unfold tmap; fun_prop

/-- **Change of variables**: `T_* (dx dt) = τ⁻¹ dx dt`. -/
lemma map_tmap_volume {c0 τ : ℝ} (hτ : 0 < τ) :
    Measure.map (tmap (N := N) c0 τ) volume = ENNReal.ofReal τ⁻¹ • volume := by
  have hT : tmap (N := N) c0 τ = Prod.map id (fun t => c0 + τ * t) := rfl
  have hg : Measure.map (fun t : ℝ => c0 + τ * t) volume = ENNReal.ofReal τ⁻¹ • volume := by
    have e : (fun t : ℝ => c0 + τ * t) = (fun t => c0 + t) ∘ (fun t => τ * t) := rfl
    rw [e, ← Measure.map_map (measurable_const_add c0) (measurable_const_mul τ),
      Real.map_volume_mul_left hτ.ne', Measure.map_smul,
      (measurePreserving_add_left volume c0).map_eq, abs_of_pos (inv_pos.2 hτ)]
    exact (measurable_const_add c0).aemeasurable
  rw [Measure.volume_eq_prod, hT, ← Measure.map_prod_map _ _ measurable_id
    (by fun_prop : Measurable fun t : ℝ => c0 + τ * t), Measure.map_id, hg,
    Measure.prod_smul_right]

lemma integral_comp_tmap {c0 τ : ℝ} (hτ : 0 < τ) (f : SpT N → ℝ) :
    ∫ z, f (tmap c0 τ z) = τ⁻¹ * ∫ z, f z := by
  have := integral_map_equiv (μ := volume) (tmapEquiv (N := N) c0 τ hτ.ne') f
  rw [coe_tmapEquiv, map_tmap_volume hτ, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 hτ.le), smul_eq_mul] at this
  exact this.symm

lemma integrable_comp_tmap_iff {c0 τ : ℝ} (hτ : 0 < τ) (f : SpT N → ℝ) :
    Integrable (fun z => f (tmap c0 τ z)) ↔ Integrable f := by
  have h1 := integrable_map_equiv (μ := volume) (tmapEquiv (N := N) c0 τ hτ.ne') f
  rw [coe_tmapEquiv, map_tmap_volume hτ] at h1
  rw [show (fun z => f (tmap c0 τ z)) = f ∘ tmap c0 τ from rfl, ← h1,
    integrable_smul_measure (ENNReal.ofReal_pos.2 (inv_pos.2 hτ)).ne' ENNReal.ofReal_ne_top]

lemma integrableOn_comp_tmap_iff {c0 τ : ℝ} (hτ : 0 < τ) (f : SpT N → ℝ) (S : Set (SpT N)) :
    IntegrableOn (fun z => f (tmap c0 τ z)) (tmap c0 τ ⁻¹' S) ↔ IntegrableOn f S := by
  have h1 := integrableOn_map_equiv (μ := volume) (tmapEquiv (N := N) c0 τ hτ.ne') (f := f)
    (s := S)
  rw [coe_tmapEquiv, map_tmap_volume hτ] at h1
  rw [IntegrableOn, Measure.restrict_smul,
    integrable_smul_measure (ENNReal.ofReal_pos.2 (inv_pos.2 hτ)).ne' ENNReal.ofReal_ne_top] at h1
  exact h1.symm

lemma image_tmap_eq_preimage_inv {c0 τ : ℝ} (hτ : τ ≠ 0) (K : Set (SpT N)) :
    tmap c0 τ '' K = tmapInv c0 τ ⁻¹' K :=
  (tmapHomeo c0 τ hτ).image_eq_preimage_symm K

lemma locallyIntegrableOn_comp_tmap {c0 τ : ℝ} (hτ : 0 < τ) {f : SpT N → ℝ} {Ω : Set (SpT N)}
    (hΩ : IsOpen Ω) (hf : LocallyIntegrableOn f Ω) :
    LocallyIntegrableOn (fun z => f (tmap c0 τ z)) (tmap c0 τ ⁻¹' Ω) := by
  have hΩ' : IsOpen (tmap (N := N) c0 τ ⁻¹' Ω) := hΩ.preimage (tmapHomeo c0 τ hτ.ne').continuous
  rw [locallyIntegrableOn_iff hΩ'.isLocallyClosed]
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed] at hf
  intro K hK hKc
  have hTK : IsCompact (tmap c0 τ '' K) := hKc.image (tmapHomeo c0 τ hτ.ne').continuous
  have h1 := hf _ (by rintro _ ⟨z, hz, rfl⟩; exact hK hz) hTK
  rw [← integrableOn_comp_tmap_iff hτ] at h1
  refine h1.mono_set ?_
  intro z hz; exact ⟨z, hz, rfl⟩

/-- Constant multiples of locally integrable functions on open sets. -/
lemma locInt_const_mul {s : Set (SpT N)} (hs : IsOpen s) {f : SpT N → ℝ}
    (hf : LocallyIntegrableOn f s) (c : ℝ) : LocallyIntegrableOn (fun z => c * f z) s := by
  rw [locallyIntegrableOn_iff hs.isLocallyClosed] at hf ⊢
  intro k hk hkc
  exact (hf k hk hkc).const_mul c

/-! ### Test functions -/

/-- Transport of a test function: `ψ ↦ ψ ∘ T⁻¹`. -/
lemma IsTestFn.comp_tmapInv {c0 τ : ℝ} (hτ : 0 < τ) {Ω : Set (SpT N)} {ψ : SpT N → ℝ}
    (hψ : IsTestFn (tmap c0 τ ⁻¹' Ω) ψ) : IsTestFn Ω (fun z => ψ (tmapInv c0 τ z)) := by
  refine ⟨?_, ?_, ?_⟩
  · have : ContDiff ℝ ∞ (tmapInv (N := N) c0 τ) := by
      unfold tmapInv
      exact contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).div_const τ)
    exact hψ.smooth.comp this
  · exact hψ.compact.comp_homeomorph (tmapHomeo c0 τ hτ.ne').symm
  · have e := tsupport_comp_eq_preimage ψ (tmapHomeo (N := N) c0 τ hτ.ne').symm
    have e2 : (fun z => ψ (tmapInv c0 τ z)) = ψ ∘ (tmapHomeo (N := N) c0 τ hτ.ne').symm := rfl
    rw [e2, e]
    intro z hz
    have := hψ.support hz
    simp only [mem_preimage] at this
    have h3 : tmap c0 τ ((tmapHomeo (N := N) c0 τ hτ.ne').symm z) = z :=
      tmap_tmapInv hτ.ne' z
    rwa [h3] at this

lemma comp_tmapInv_tmap {c0 τ : ℝ} (hτ : τ ≠ 0) (ψ : SpT N → ℝ) (z : SpT N) :
    (fun y => ψ (tmapInv c0 τ y)) (tmap c0 τ z) = ψ z := by
  simp only [tmapInv_tmap hτ]

lemma partialX_comp_tmap {c0 τ : ℝ} (hτ : τ ≠ 0) (φ : SpT N → ℝ) (i : Fin N) (z : SpT N) :
    partialX i (fun y => φ (tmap c0 τ y)) z = partialX i φ (tmap c0 τ z) := rfl

lemma dtime_comp_tmap {c0 τ : ℝ} {φ : SpT N → ℝ} (hφ : Differentiable ℝ φ) (z : SpT N) :
    dtime (fun y => φ (tmap c0 τ y)) z = τ * dtime φ (tmap c0 τ z) := by
  unfold dtime tmap
  have h1 : HasDerivAt (fun s : ℝ => c0 + τ * s) τ z.2 := by
    simpa using ((hasDerivAt_id z.2).const_mul τ).const_add c0
  have h2 : HasDerivAt (fun s => φ (z.1, s)) (deriv (fun s => φ (z.1, s)) (c0 + τ * z.2))
      (c0 + τ * z.2) := by
    apply DifferentiableAt.hasDerivAt
    have : Differentiable ℝ (fun s : ℝ => ((z.1, s) : SpT N)) := by fun_prop
    exact (hφ.comp this) _
  have h3 := h2.comp z.2 h1
  show deriv (fun s => φ (z.1, c0 + τ * s)) z.2 = τ * deriv (fun s => φ (z.1, s)) (c0 + τ * z.2)
  rw [show (fun s => φ (z.1, c0 + τ * s)) = (fun s => φ (z.1, s)) ∘ (fun s => c0 + τ * s) from rfl,
    h3.deriv]
  ring

lemma gradX_comp_tmap {c0 τ : ℝ} (φ : SpT N → ℝ) (z : SpT N) :
    gradX (fun y => φ (tmap c0 τ y)) z = gradX φ (tmap c0 τ z) := rfl

/-! ### Rescaling of solutions -/

/-- The rescaled weak gradient `Dv(z) = M⁻¹ Du(T z)`. -/
lemma IsWeakGradX.rescale {p M c0 τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) {Ω : Set (SpT N)}
    (hΩ : IsOpen Ω) {u : SpT N → ℝ} {Du : SpT N → Sp N} (h : IsWeakGradX p Ω u Du) :
    IsWeakGradX p (tmap c0 τ ⁻¹' Ω) (fun z => u (tmap c0 τ z) / M)
      (fun z => M⁻¹ • Du (tmap c0 τ z)) where
  locInt_u := by
    have := locInt_const_mul (hΩ.preimage (tmapHomeo c0 τ hτ.ne').continuous : IsOpen (tmap c0 τ ⁻¹' Ω))
      (locallyIntegrableOn_comp_tmap hτ hΩ h.locInt_u) M⁻¹
    convert this using 2
    · ring
    · rfl
  locInt_Du i := by
    have := locInt_const_mul (hΩ.preimage (tmapHomeo c0 τ hτ.ne').continuous : IsOpen (tmap c0 τ ⁻¹' Ω))
      (locallyIntegrableOn_comp_tmap hτ hΩ (h.locInt_Du i)) M⁻¹
    convert this using 2
    rfl
  locInt_p K hK hKc := by
    have hTK : IsCompact (tmap c0 τ '' K) := hKc.image (tmapHomeo c0 τ hτ.ne').continuous
    have h1 := h.locInt_p _ (by rintro _ ⟨z, hz, rfl⟩; exact hK hz) hTK
    rw [← integrableOn_comp_tmap_iff hτ] at h1
    have h2 := (h1.mono_set (fun z hz => ⟨z, hz, rfl⟩ : K ⊆ tmap c0 τ ⁻¹' (tmap c0 τ '' K)))
    have e : (fun z => enorm (M⁻¹ • Du (tmap c0 τ z)) ^ p) =
        fun z => (M⁻¹) ^ p * enorm (Du (tmap c0 τ z)) ^ p := by
      funext z
      rw [enorm_smul, abs_of_pos (inv_pos.2 hM), Real.mul_rpow (inv_pos.2 hM).le (enorm_nonneg _)]
    rw [e]
    exact h2.const_mul _
  ibp ψ hψ i := by
    have hφ := hψ.comp_tmapInv hτ
    have key := h.ibp _ hφ i
    have e1 : (fun z => u (tmap c0 τ z) / M * partialX i ψ z) =
        fun z => M⁻¹ * (u (tmap c0 τ z) *
          partialX i (fun y => ψ (tmapInv c0 τ y)) (tmap c0 τ z)) := by
      funext z
      rw [← partialX_comp_tmap hτ.ne']
      have : (fun y => (fun y => ψ (tmapInv c0 τ y)) (tmap c0 τ y)) = ψ := by
        funext y; exact comp_tmapInv_tmap hτ.ne' ψ y
      rw [this]; ring
    have e2 : (fun z => (M⁻¹ • Du (tmap c0 τ z)) i * ψ z) =
        fun z => M⁻¹ * (Du (tmap c0 τ z) i * (fun y => ψ (tmapInv c0 τ y)) (tmap c0 τ z)) := by
      funext z
      rw [comp_tmapInv_tmap hτ.ne']
      simp [mul_assoc]
    rw [e1, e2, integral_const_mul, integral_const_mul,
      integral_comp_tmap hτ (fun y => u y * partialX i (fun y => ψ (tmapInv c0 τ y)) y),
      integral_comp_tmap hτ (fun y => Du y i * (fun y => ψ (tmapInv c0 τ y)) y), key]
    ring

/-- Pointwise identity for the integrand of the rescaled weak formulation. -/
lemma weakIntegrand_rescale {p ν ε M c0 : ℝ} (hM : 0 < M) (A : Sp N → ℝ → ℝ → Sp N → Sp N)
    (u : SpT N → ℝ) (Du : SpT N → Sp N) {φ : SpT N → ℝ} (hφ : Differentiable ℝ φ) (z : SpT N) :
    weakIntegrand (fun z => βε (ν / M) (ε / M) (u (tmap c0 (M ^ (2 - p)) z) / M))
        (rescaleA p M 0 c0 A) (fun z => u (tmap c0 (M ^ (2 - p)) z) / M)
        (fun z => M⁻¹ • Du (tmap c0 (M ^ (2 - p)) z)) (fun y => φ (tmap c0 (M ^ (2 - p)) y)) z =
      M ^ (1 - p) * weakIntegrand (fun z => βε ν ε (u z)) A u Du φ (tmap c0 (M ^ (2 - p)) z) := by
  have hMne : M ≠ 0 := hM.ne'
  have hβ : βε (ν / M) (ε / M) (u (tmap c0 (M ^ (2 - p)) z) / M) =
      βε ν ε (u (tmap c0 (M ^ (2 - p)) z)) / M := by
    have := βε_mul (ν := ν) (ε := ε) (s := u (tmap c0 (M ^ (2 - p)) z) / M) hM
    rw [mul_div_cancel₀ _ hMne] at this
    rw [this]; field_simp
  have hτM : M ^ (2 - p) / M = M ^ (1 - p) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hM]; ring_nf
  simp only [weakIntegrand]
  rw [hβ, dtime_comp_tmap hφ, gradX_comp_tmap]
  simp only [rescaleA, zero_add, dot_smul_left]
  have e1 : M * (u (tmap c0 (M ^ (2 - p)) z) / M) = u (tmap c0 (M ^ (2 - p)) z) := by
    field_simp
  have e2 : M • M⁻¹ • Du (tmap c0 (M ^ (2 - p)) z) = Du (tmap c0 (M ^ (2 - p)) z) := by
    rw [smul_smul, mul_inv_cancel₀ hMne, one_smul]
  rw [e1, e2]
  have e3 : ((tmap c0 (M ^ (2 - p)) z).1, (tmap c0 (M ^ (2 - p)) z).2) =
      (z.1, c0 + M ^ (2 - p) * z.2) := rfl
  simp only [tmap] at *
  rw [← hτM]
  ring

/-- **Rescaling of sub-solutions of the regularised problem.** -/
theorem IsRegSubSol.rescale {p ν ε M c0 : ℝ} (hM : 0 < M) {A : Sp N → ℝ → ℝ → Sp N → Sp N}
    {Ω : Set (SpT N)} (hΩ : IsOpen Ω) {u : SpT N → ℝ} (h : IsRegSubSol p ν ε A Ω u) :
    IsRegSubSol p (ν / M) (ε / M) (rescaleA p M 0 c0 A) (tmap c0 (M ^ (2 - p)) ⁻¹' Ω)
      (fun z => u (tmap c0 (M ^ (2 - p)) z) / M) := by
  obtain ⟨Du, hg, hsub⟩ := h
  have hτ : 0 < M ^ (2 - p) := Real.rpow_pos_of_pos hM _
  refine ⟨fun z => M⁻¹ • Du (tmap c0 (M ^ (2 - p)) z), hg.rescale hM hτ hΩ, ?_⟩
  intro ψ hψ hψ0
  have hφ := hψ.comp_tmapInv hτ
  obtain ⟨hint, hle⟩ := hsub _ hφ (fun z => hψ0 _)
  have hd : Differentiable ℝ (fun y => ψ (tmapInv c0 (M ^ (2 - p)) y)) :=
    hφ.smooth.differentiable (by simp)
  have hψeq : ψ = fun y => (fun y => ψ (tmapInv c0 (M ^ (2 - p)) y)) (tmap c0 (M ^ (2 - p)) y) := by
    funext y; exact (comp_tmapInv_tmap hτ.ne' ψ y).symm
  have e : weakIntegrand (fun z => βε (ν / M) (ε / M) (u (tmap c0 (M ^ (2 - p)) z) / M))
      (rescaleA p M 0 c0 A) (fun z => u (tmap c0 (M ^ (2 - p)) z) / M)
      (fun z => M⁻¹ • Du (tmap c0 (M ^ (2 - p)) z)) ψ = fun z => M ^ (1 - p) *
        weakIntegrand (fun z => βε ν ε (u z)) A u Du
          (fun y => ψ (tmapInv c0 (M ^ (2 - p)) y)) (tmap c0 (M ^ (2 - p)) z) := by
    funext z
    conv_lhs => rw [hψeq]
    exact weakIntegrand_rescale hM A u Du hd z
  rw [e]
  refine ⟨((integrable_comp_tmap_iff hτ _).2 hint).const_mul _, ?_⟩
  rw [integral_const_mul, integral_comp_tmap hτ]
  have : 0 < M ^ (1 - p) := Real.rpow_pos_of_pos hM _
  have : 0 < (M ^ (2 - p))⁻¹ := inv_pos.2 hτ
  have : (M ^ (2 - p))⁻¹ * ∫ z, weakIntegrand (fun z => βε ν ε (u z)) A u Du
      (fun y => ψ (tmapInv c0 (M ^ (2 - p)) y)) z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
  nlinarith

/-- **Rescaling of super-solutions of the regularised problem.** -/
theorem IsRegSuperSol.rescale {p ν ε M c0 : ℝ} (hM : 0 < M) {A : Sp N → ℝ → ℝ → Sp N → Sp N}
    {Ω : Set (SpT N)} (hΩ : IsOpen Ω) {u : SpT N → ℝ} (h : IsRegSuperSol p ν ε A Ω u) :
    IsRegSuperSol p (ν / M) (ε / M) (rescaleA p M 0 c0 A) (tmap c0 (M ^ (2 - p)) ⁻¹' Ω)
      (fun z => u (tmap c0 (M ^ (2 - p)) z) / M) := by
  obtain ⟨Du, hg, hsup⟩ := h
  have hτ : 0 < M ^ (2 - p) := Real.rpow_pos_of_pos hM _
  refine ⟨fun z => M⁻¹ • Du (tmap c0 (M ^ (2 - p)) z), hg.rescale hM hτ hΩ, ?_⟩
  intro ψ hψ hψ0
  have hφ := hψ.comp_tmapInv hτ
  obtain ⟨hint, hle⟩ := hsup _ hφ (fun z => hψ0 _)
  have hd : Differentiable ℝ (fun y => ψ (tmapInv c0 (M ^ (2 - p)) y)) :=
    hφ.smooth.differentiable (by simp)
  have hψeq : ψ = fun y => (fun y => ψ (tmapInv c0 (M ^ (2 - p)) y)) (tmap c0 (M ^ (2 - p)) y) := by
    funext y; exact (comp_tmapInv_tmap hτ.ne' ψ y).symm
  have e : weakIntegrand (fun z => βε (ν / M) (ε / M) (u (tmap c0 (M ^ (2 - p)) z) / M))
      (rescaleA p M 0 c0 A) (fun z => u (tmap c0 (M ^ (2 - p)) z) / M)
      (fun z => M⁻¹ • Du (tmap c0 (M ^ (2 - p)) z)) ψ = fun z => M ^ (1 - p) *
        weakIntegrand (fun z => βε ν ε (u z)) A u Du
          (fun y => ψ (tmapInv c0 (M ^ (2 - p)) y)) (tmap c0 (M ^ (2 - p)) z) := by
    funext z
    conv_lhs => rw [hψeq]
    exact weakIntegrand_rescale hM A u Du hd z
  rw [e]
  refine ⟨((integrable_comp_tmap_iff hτ _).2 hint).const_mul _, ?_⟩
  rw [integral_const_mul, integral_comp_tmap hτ]
  have : 0 < M ^ (1 - p) := Real.rpow_pos_of_pos hM _
  have : 0 < (M ^ (2 - p))⁻¹ := inv_pos.2 hτ
  have : 0 ≤ (M ^ (2 - p))⁻¹ * ∫ z, weakIntegrand (fun z => βε ν ε (u z)) A u Du
      (fun y => ψ (tmapInv c0 (M ^ (2 - p)) y)) z := mul_nonneg (by linarith) hle
  positivity

/-- **Rescaling of solutions of the regularised problem.** -/
theorem IsRegSol.rescale {p ν ε M c0 : ℝ} (hM : 0 < M) {A : Sp N → ℝ → ℝ → Sp N → Sp N}
    {Ω : Set (SpT N)} (hΩ : IsOpen Ω) {u : SpT N → ℝ} (h : IsRegSol p ν ε A Ω u) :
    IsRegSol p (ν / M) (ε / M) (rescaleA p M 0 c0 A) (tmap c0 (M ^ (2 - p)) ⁻¹' Ω)
      (fun z => u (tmap c0 (M ^ (2 - p)) z) / M) :=
  ⟨h.1.rescale hM hΩ, h.2.rescale hM hΩ⟩

/-! ### Slabs and cylinders under the time map -/

lemma preimage_tmap_slab {c0 τ : ℝ} (hτ : 0 < τ) (E : Set (Sp N)) (a b : ℝ) :
    tmap c0 τ ⁻¹' slab E a b = slab E ((a - c0) / τ) ((b - c0) / τ) := by
  ext ⟨x, t⟩
  simp only [mem_preimage, tmap, slab, mem_prod, mem_Ioc]
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, ?_⟩
    · rw [div_lt_iff₀ hτ]; linarith
    · rw [le_div_iff₀ hτ]; linarith
  · rintro ⟨hx, h1, h2⟩
    rw [div_lt_iff₀ hτ] at h1
    rw [le_div_iff₀ hτ] at h2
    exact ⟨hx, by linarith, by linarith⟩

lemma preimage_tmap_openSlab {c0 τ : ℝ} (hτ : 0 < τ) (E : Set (Sp N)) (a b : ℝ) :
    tmap c0 τ ⁻¹' openSlab E a b = openSlab E ((a - c0) / τ) ((b - c0) / τ) := by
  ext ⟨x, t⟩
  simp only [mem_preimage, tmap, openSlab, mem_prod, mem_Ioo]
  constructor
  · rintro ⟨hx, h1, h2⟩
    refine ⟨hx, ?_, ?_⟩
    · rw [div_lt_iff₀ hτ]; linarith
    · rw [lt_div_iff₀ hτ]; linarith
  · rintro ⟨hx, h1, h2⟩
    rw [div_lt_iff₀ hτ] at h1
    rw [lt_div_iff₀ hτ] at h2
    exact ⟨hx, by linarith, by linarith⟩

/-- `T` fixes the time `t₀` when `c₀ = t₀ - τ t₀`, and maps `cyl x₀ t₀ r h` onto
`cyl x₀ t₀ r (τ h)`. -/
lemma image_tmap_cyl {τ : ℝ} (hτ : 0 < τ) (x0 : Sp N) (t0 r h : ℝ) :
    tmap (t0 - τ * t0) τ '' cyl x0 t0 r h = cyl x0 t0 r (τ * h) := by
  ext ⟨x, s⟩
  simp only [mem_image, cyl, mem_prod, mem_Ioc, tmap, Prod.ext_iff]
  constructor
  · rintro ⟨⟨y, t⟩, ⟨hy, h1, h2⟩, rfl, rfl⟩
    refine ⟨hy, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨hx, h1, h2⟩
    refine ⟨⟨x, t0 + (s - t0) / τ⟩, ⟨hx, ?_, ?_⟩, rfl, ?_⟩
    · have : -h < (s - t0) / τ := by rw [lt_div_iff₀ hτ]; linarith
      linarith
    · have : (s - t0) / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le
      linarith
    · field_simp; ring

lemma preimage_tmap_cyl {τ : ℝ} (hτ : 0 < τ) (x0 : Sp N) (t0 r h : ℝ) :
    tmap (t0 - τ * t0) τ ⁻¹' cyl x0 t0 r (τ * h) = cyl x0 t0 r h := by
  rw [← image_tmap_cyl hτ x0 t0 r h]
  exact (tmapHomeo (t0 - τ * t0) τ hτ.ne').preimage_image _

end StefanModulus
