/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Rescale
import StefanModulus.ModulusCritical
import StefanModulus.ModulusHolder

/-!
# From normalised solutions to general oscillation `M` (Section 4.6, first part)

The decay estimates of `decay_critical` and `decay_holder` are proven for solutions with
`osc ≤ 1` on a starting intrinsic cylinder.  For a solution with oscillation at most `M ≥ 1` we
apply them to the rescaled function `v(x,t) = u(x, t₀ + M^{2-p}(t - t₀))/M`, which solves the
regularised problem with latent heat `ν/M ≤ ν` and parameter `ε/M` (`IsRegSol.rescale`).

We package the decay estimates as `NormDecay` (normalised form) and `MDecay` (general `M`), with
a modulus `Φ` evaluated at `r/R`.
-/

namespace StefanModulus

open MeasureTheory Set Real Filter

variable {N : ℕ}

/-- Normalised decay estimate with modulus `Φ`. -/
def NormDecay (N : ℕ) (p Co C1 ν0 H1 h0 γ0 : ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ ν ε : ℝ, 0 < ν → ν ≤ ν0 → 0 < ε → ε < 1 →
  ∀ A, StructureCond N p Co C1 A →
  ∀ (E : Set (Sp N)) (ta tb : ℝ), IsOpen E →
  ∀ u : SpT N → ℝ, ContinuousOn u (slab E ta tb) → IsRegSol p ν ε A (openSlab E ta tb) u →
  ∀ (x0 : Sp N) (t0 R : ℝ), 0 < R →
    cyl x0 t0 R (H1 * R ^ p) ⊆ slab E ta tb → BddOn u (cyl x0 t0 R (H1 * R ^ p)) →
    osc u (cyl x0 t0 R (H1 * R ^ p)) ≤ 1 →
    ∀ r, 0 < r → r ≤ γ0 * R → osc u (cyl x0 t0 r (h0 * r ^ p)) ≤ Φ (r / R) + 8 * ε

/-- Decay estimate for solutions with oscillation at most `M ≥ 1`, in intrinsic cylinders. -/
def MDecay (N : ℕ) (p Co C1 ν H1 h0 γ0 : ℝ) (Φ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
  ∀ A, StructureCond N p Co C1 A →
  ∀ (E : Set (Sp N)) (ta tb : ℝ), IsOpen E →
  ∀ u : SpT N → ℝ, ContinuousOn u (slab E ta tb) → IsRegSol p ν ε A (openSlab E ta tb) u →
  ∀ (x0 : Sp N) (t0 R M : ℝ), 0 < R → 1 ≤ M →
    cyl x0 t0 R (M ^ (2 - p) * (H1 * R ^ p)) ⊆ slab E ta tb →
    BddOn u (cyl x0 t0 R (M ^ (2 - p) * (H1 * R ^ p))) →
    osc u (cyl x0 t0 R (M ^ (2 - p) * (H1 * R ^ p))) ≤ M →
    ∀ r, 0 < r → r ≤ γ0 * R →
      osc u (cyl x0 t0 r (M ^ (2 - p) * (h0 * r ^ p))) ≤ M * Φ (r / R) + 8 * ε

/-- Oscillation of `u ∘ T / M` versus oscillation of `u` on the image. -/
lemma BddOn.comp_div {Z : Type*} {u : Z → ℝ} {T : Z → Z} {S : Set Z} {M : ℝ} (hM : 0 < M)
    (h : BddOn u (T '' S)) : BddOn (fun z => u (T z) / M) S := by
  obtain ⟨⟨B, hB⟩, ⟨b, hb⟩⟩ := h
  refine ⟨⟨B / M, ?_⟩, ⟨b / M, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact div_le_div_of_nonneg_right (hB ⟨T z, ⟨z, hz, rfl⟩, rfl⟩) hM.le
  · rintro _ ⟨z, hz, rfl⟩
    exact div_le_div_of_nonneg_right (hb ⟨T z, ⟨z, hz, rfl⟩, rfl⟩) hM.le

lemma osc_comp_div_le {Z : Type*} {u : Z → ℝ} {T : Z → Z} {S : Set Z} {M : ℝ} (hM : 0 < M)
    (h : BddOn u (T '' S)) : osc (fun z => u (T z) / M) S ≤ osc u (T '' S) / M := by
  apply osc_le_of_mem_Icc (m := sInf (u '' (T '' S)) / M) (div_nonneg (osc_nonneg h) hM.le)
  intro z hz
  have hm := mem_Icc_sInf_sSup h ⟨z, hz, rfl⟩
  constructor
  · exact div_le_div_of_nonneg_right hm.1 hM.le
  · rw [← add_div]
    apply div_le_div_of_nonneg_right _ hM.le
    unfold osc; linarith [hm.2]

lemma osc_le_mul_osc_comp_div {Z : Type*} {u : Z → ℝ} {T : Z → Z} {S : Set Z} {M : ℝ}
    (hM : 0 < M) (h : BddOn (fun z => u (T z) / M) S) :
    osc u (T '' S) ≤ M * osc (fun z => u (T z) / M) S := by
  set v := fun z => u (T z) / M
  apply osc_le_of_mem_Icc (m := M * sInf (v '' S)) (mul_nonneg hM.le (osc_nonneg h))
  rintro _ ⟨z, hz, rfl⟩
  have hm := mem_Icc_sInf_sSup h hz
  have hv : u (T z) = M * v z := by simp only [v]; field_simp
  rw [hv]
  constructor
  · exact mul_le_mul_of_nonneg_left hm.1 hM.le
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hM.le
    unfold osc; linarith [hm.2]

/-- **From normalised decay to general `M`** (intrinsic rescaling). -/
theorem NormDecay.toMDecay {p Co C1 ν0 H1 h0 γ0 ν : ℝ} {Φ : ℝ → ℝ}
    (h : NormDecay N p Co C1 ν0 H1 h0 γ0 Φ) (hp : 0 ≤ p) (hh0 : 0 ≤ h0) (hh0H1 : h0 ≤ H1) (hγ0 : γ0 ≤ 1)
    (hν : 0 < ν) (hνν0 : ν ≤ ν0) : MDecay N p Co C1 ν H1 h0 γ0 Φ := by
  intro ε hε hε1 A hA E ta tb hE u hu hsol x0 t0 R M hR hM hG hbdd hosc r hr0 hr
  have hM0 : 0 < M := by linarith
  set τ := M ^ (2 - p) with hτdef
  have hτ : 0 < τ := Real.rpow_pos_of_pos hM0 _
  set c0 := t0 - τ * t0 with hc0
  set v : SpT N → ℝ := fun z => u (tmap c0 τ z) / M with hv
  -- the rescaled problem
  have hsol' := hsol.rescale (c0 := c0) hM0 (RedParams.isOpen_openSlab hE ta tb)
  rw [preimage_tmap_openSlab hτ] at hsol'
  have hA' := hA.rescale hM0 0 c0
  have hu' : ContinuousOn v (slab E ((ta - c0) / τ) ((tb - c0) / τ)) := by
    rw [← preimage_tmap_slab hτ]
    exact (hu.comp (tmapHomeo c0 τ hτ.ne').continuous.continuousOn (fun z hz => hz)).div_const M
  have himg : ∀ ρ k, tmap c0 τ '' cyl x0 t0 ρ k = cyl x0 t0 ρ (τ * k) :=
    fun ρ k => image_tmap_cyl hτ x0 t0 ρ k
  have hG' : cyl x0 t0 R (H1 * R ^ p) ⊆ slab E ((ta - c0) / τ) ((tb - c0) / τ) := by
    rw [← preimage_tmap_slab hτ, ← preimage_tmap_cyl hτ]
    exact preimage_mono hG
  have hbdd' : BddOn v (cyl x0 t0 R (H1 * R ^ p)) := by
    apply BddOn.comp_div hM0; rw [himg]; exact hbdd
  have hosc' : osc v (cyl x0 t0 R (H1 * R ^ p)) ≤ 1 := by
    refine (osc_comp_div_le hM0 (by rw [himg]; exact hbdd)).trans ?_
    rw [himg, div_le_one hM0]; exact hosc
  have hεM : 0 < ε / M := div_pos hε hM0
  have hεM1 : ε / M < 1 := by rw [div_lt_one hM0]; linarith
  have hνM : ν / M ≤ ν0 := (div_le_self hν.le hM).trans hνν0
  have hdec := h (ν / M) (ε / M) (div_pos hν hM0) hνM hεM hεM1 _ hA' E _ _ hE v hu' hsol' x0 t0 R
    hR hG' hbdd' hosc' r hr0 hr
  -- back to `u`
  have hrR : r ≤ R := hr.trans (by nlinarith)
  have hsmall : cyl x0 t0 r (h0 * r ^ p) ⊆ cyl x0 t0 R (H1 * R ^ p) :=
    cyl_mono hrR (mul_le_mul hh0H1 (Real.rpow_le_rpow hr0.le hrR hp) (by positivity)
      (hh0.trans hh0H1))
  have hbddsmall : BddOn v (cyl x0 t0 r (h0 * r ^ p)) := hbdd'.mono hsmall
  calc osc u (cyl x0 t0 r (τ * (h0 * r ^ p)))
      = osc u (tmap c0 τ '' cyl x0 t0 r (h0 * r ^ p)) := by rw [himg]
    _ ≤ M * osc v (cyl x0 t0 r (h0 * r ^ p)) := osc_le_mul_osc_comp_div hM0 hbddsmall
    _ ≤ M * (Φ (r / R) + 8 * (ε / M)) := mul_le_mul_of_nonneg_left hdec hM0.le
    _ = M * Φ (r / R) + 8 * ε := by field_simp

end StefanModulus
