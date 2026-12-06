/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Bounds.Basic

/-!
# Oscillation of a real function on a set

For `u : Z → ℝ` and `S : Set Z` we define

`osc u S = sup_S u - inf_S u`

(computed with `sSup`/`sInf` of the image).  All the statements in the paper are about
oscillations of (continuous, locally bounded) functions on cylinders; the elementary facts
needed are monotonicity with respect to the set and the two–point bound
`|u z₁ - u z₂| ≤ osc u S`.
-/

namespace StefanModulus

/-- The oscillation `sup_S u - inf_S u` of `u` on `S`. -/
noncomputable def osc {Z : Type*} (u : Z → ℝ) (S : Set Z) : ℝ :=
  sSup (u '' S) - sInf (u '' S)

variable {Z : Type*} {u : Z → ℝ} {S T : Set Z}

/-- A function bounded (above and below) on a set. -/
def BddOn (u : Z → ℝ) (S : Set Z) : Prop := BddAbove (u '' S) ∧ BddBelow (u '' S)

lemma BddOn.mono (h : BddOn u T) (hST : S ⊆ T) : BddOn u S :=
  ⟨h.1.mono (Set.image_mono hST), h.2.mono (Set.image_mono hST)⟩

lemma osc_nonneg (h : BddOn u S) : 0 ≤ osc u S := by
  unfold osc
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · have hne : (u '' S).Nonempty := hS.image u
    obtain ⟨z, hz⟩ := hS
    have h1 : sInf (u '' S) ≤ u z := csInf_le h.2 ⟨z, hz, rfl⟩
    have h2 : u z ≤ sSup (u '' S) := le_csSup h.1 ⟨z, hz, rfl⟩
    linarith

lemma le_sSup_image (h : BddOn u S) {z : Z} (hz : z ∈ S) : u z ≤ sSup (u '' S) :=
  le_csSup h.1 ⟨z, hz, rfl⟩

lemma sInf_image_le (h : BddOn u S) {z : Z} (hz : z ∈ S) : sInf (u '' S) ≤ u z :=
  csInf_le h.2 ⟨z, hz, rfl⟩

/-- Two–point bound: `|u z₁ - u z₂| ≤ osc u S` for `z₁, z₂ ∈ S`. -/
lemma abs_sub_le_osc (h : BddOn u S) {z₁ z₂ : Z} (h₁ : z₁ ∈ S) (h₂ : z₂ ∈ S) :
    |u z₁ - u z₂| ≤ osc u S := by
  unfold osc
  have a1 := le_sSup_image h h₁
  have a2 := le_sSup_image h h₂
  have b1 := sInf_image_le h h₁
  have b2 := sInf_image_le h h₂
  rw [abs_le]
  constructor <;> linarith

/-- Monotonicity of the oscillation with respect to the set. -/
lemma osc_mono (h : BddOn u T) (hST : S ⊆ T) : osc u S ≤ osc u T := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · have : osc u S = 0 := by simp [osc, hS]
    rw [this]; exact osc_nonneg h
  · unfold osc
    have hne : (u '' S).Nonempty := hS.image u
    have h1 : sSup (u '' S) ≤ sSup (u '' T) := csSup_le_csSup h.1 hne (Set.image_mono hST)
    have h2 : sInf (u '' T) ≤ sInf (u '' S) := csInf_le_csInf h.2 hne (Set.image_mono hST)
    linarith

/-- If `u` takes values in `[m, m + ω]` on `S` then `osc u S ≤ ω`. -/
lemma osc_le_of_mem_Icc {m ω : ℝ} (hω : 0 ≤ ω) (h : ∀ z ∈ S, u z ∈ Set.Icc m (m + ω)) :
    osc u S ≤ ω := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [osc, hS, hω]
  · unfold osc
    have hne : (u '' S).Nonempty := hS.image u
    have h1 : sSup (u '' S) ≤ m + ω := csSup_le hne (by
      rintro _ ⟨z, hz, rfl⟩; exact (h z hz).2)
    have h2 : m ≤ sInf (u '' S) := le_csInf hne (by
      rintro _ ⟨z, hz, rfl⟩; exact (h z hz).1)
    linarith

/-- Values of `u` on `S` lie between `sInf` and `sSup` of the image. -/
lemma mem_Icc_sInf_sSup (h : BddOn u S) {z : Z} (hz : z ∈ S) :
    u z ∈ Set.Icc (sInf (u '' S)) (sSup (u '' S)) :=
  ⟨sInf_image_le h hz, le_sSup_image h hz⟩

end StefanModulus
