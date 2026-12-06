/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Decay

/-!
# Extracting the constants of the reduction from the quoted results

From `ReductionInputs N p Co C1` (Lemmas 2.3, 2.4, 3.1 and Proposition 3.1), an upper bound
`ν₀` for the latent heat, and the positivity of the capacities `cap_p(K̄_δ, K_3)`, `δ ∈ (0,1)`,
we produce admissible constants `RedParams` together with the corresponding instances of the
quoted statements.  (For Lemma 2.3 we take `ν_o = min(ν_o^L, ν_o^U)`, for Lemma 2.4
`c₁ = min(c₁^L, c₁^U)`; the statements are monotone in these constants.)
-/

namespace StefanModulus

open MeasureTheory Set Real

variable {N : ℕ}

lemma L23L.mono {p Co C1 νo νo' : ℝ} (h : L23L N p Co C1 νo) (h' : νo' ≤ νo) :
    L23L N p Co C1 νo' := by
  intro ν ε hν hε hε1 A hA E a b hE u hu hsup x0 t1 ρ ξ ω μ hh hρ hξ hξ1 hω hh0 hhle
  refine h ν ε hν hε hε1 A hA E a b hE u hu hsup x0 t1 ρ ξ ω μ hh hρ hξ hξ1 hω hh0 ?_
  refine hhle.trans ?_
  have : 0 ≤ (ξ * ω) ^ (2 - p) * ρ ^ p := by positivity
  nlinarith

lemma L23U.mono {p Co C1 νo νo' : ℝ} (h : L23U N p Co C1 νo) (h' : νo' ≤ νo) :
    L23U N p Co C1 νo' := by
  intro ν ε hν hε hε1 A hA E a b hE u hu hsub x0 t1 ρ ξ ω μ hh hρ hξ hξ1 hω hh0 hhle
  refine h ν ε hν hε hε1 A hA E a b hE u hu hsub x0 t1 ρ ξ ω μ hh hρ hξ hξ1 hω hh0 ?_
  refine hhle.trans ?_
  have : 0 ≤ (ξ * ω) ^ (2 - p) * ρ ^ p := by positivity
  nlinarith

lemma L24L.mono {p Co C1 δ ν0 c1 c1' : ℝ} (h : L24L N p Co C1 δ ν0 c1) (h' : c1' ≤ c1) :
    L24L N p Co C1 δ ν0 c1' := by
  intro ν ε hν hνν0 hε hε1 A hA E a b hE u hu hsup x0 t1 ρ ξ ω μ hρ hξ hξ1 hω hξω hsub hlow
    hmeas
  refine h ν ε hν hνν0 hε hε1 A hA E a b hE u hu hsup x0 t1 ρ ξ ω μ hρ hξ hξ1 hω hξω hsub hlow
    (hmeas.trans ?_)
  gcongr

lemma L24U.mono {p Co C1 δ ν0 c1 c1' : ℝ} (h : L24U N p Co C1 δ ν0 c1) (h' : c1' ≤ c1) :
    L24U N p Co C1 δ ν0 c1' := by
  intro ν ε hν hνν0 hε hε1 A hA E a b hE u hu hsub x0 t1 ρ ξ ω μ hρ hξ hξ1 hω hξω hsub' hup
    hmeas
  refine h ν ε hν hνν0 hε hε1 A hA E a b hE u hu hsub x0 t1 ρ ξ ω μ hρ hξ hξ1 hω hξω hsub' hup
    (hmeas.trans ?_)
  gcongr

/-- **Admissible constants** for the reduction of oscillation. -/
theorem exists_redParams {p Co C1 ν0 : ℝ} (hin : ReductionInputs N p Co C1) (hp : 2 < p)
    (hν0 : 0 < ν0)
    (hcap : ∀ δ : ℝ, 0 < δ → δ < 1 → 0 < capacity p (closedCube (0 : Sp N) δ) (cube 0 3)) :
    ∃ νo δL δU c1 ct ξt ηP B Λ : ℝ,
      (RedParams.mk N p νo δL δU c1 ct ξt ηP B Λ).Valid ∧ L23L N p Co C1 νo ∧
      L23U N p Co C1 νo ∧ L24L N p Co C1 δL ν0 c1 ∧ L24U N p Co C1 δU ν0 c1 ∧
      Lemma31 N p Co C1 ∧ P31 N p Co C1 ct ξt ηP B Λ := by
  obtain ⟨νoL, hνoL0, -, h23L⟩ := hin.lemma23Lower
  obtain ⟨νoU, hνoU0, -, h23U⟩ := hin.lemma23Upper
  obtain ⟨δL, hδL0, -, h24L'⟩ := hin.lemma24Lower
  obtain ⟨c1L, hc1L0, hc1L1, h24L⟩ := h24L' ν0 hν0
  obtain ⟨δU, hδU0, -, h24U'⟩ := hin.lemma24Upper
  obtain ⟨c1U, hc1U0, hc1U1, h24U⟩ := h24U' ν0 hν0
  obtain ⟨ct, ξt, ηP, B, Λ, hct0, hct1, hξt0, -, hηP0, -, hB, hΛ, hP31⟩ := hin.prop31
  refine ⟨min νoL νoU, δL, δU, min c1L c1U, ct, ξt, ηP, B, Λ, ?_, h23L.mono (min_le_left _ _),
    h23U.mono (min_le_right _ _), h24L.mono (min_le_left _ _), h24U.mono (min_le_right _ _),
    hin.lemma31, hP31⟩
  refine ⟨hp, lt_min hνoL0 hνoU0, hδL0, hδU0, lt_min hc1L0 hc1U0,
    (min_le_left _ _).trans_lt hc1L1, hct0, hct1, hξt0, hηP0, hB, hΛ, ?_⟩
  intro α hα0 hα1
  apply hcap _ (by positivity)
  have : α ^ 2 < 1 := by nlinarith
  nlinarith

end StefanModulus

namespace StefanModulus

variable {N : ℕ}

/-- **Admissible constants, uniformly in the latent heat**: all constants except `c₁` can be
chosen before the upper bound `ν₀` of the latent heat (`c₁` is then chosen depending on `ν₀`). -/
theorem exists_redParams_uniform {p Co C1 : ℝ} (hin : ReductionInputs N p Co C1) (hp : 2 < p)
    (hcap : ∀ δ : ℝ, 0 < δ → δ < 1 → 0 < capacity p (closedCube (0 : Sp N) δ) (cube 0 3)) :
    ∃ νo δL δU ct ξt ηP B Λ : ℝ,
      (RedParams.mk N p νo δL δU (1 / 2) ct ξt ηP B Λ).Valid ∧ L23L N p Co C1 νo ∧
      L23U N p Co C1 νo ∧ Lemma31 N p Co C1 ∧ P31 N p Co C1 ct ξt ηP B Λ ∧
      ∀ ν0 : ℝ, 0 < ν0 → ∃ c1 : ℝ, (RedParams.mk N p νo δL δU c1 ct ξt ηP B Λ).Valid ∧
        L24L N p Co C1 δL ν0 c1 ∧ L24U N p Co C1 δU ν0 c1 := by
  obtain ⟨νoL, hνoL0, -, h23L⟩ := hin.lemma23Lower
  obtain ⟨νoU, hνoU0, -, h23U⟩ := hin.lemma23Upper
  obtain ⟨δL, hδL0, -, h24L'⟩ := hin.lemma24Lower
  obtain ⟨δU, hδU0, -, h24U'⟩ := hin.lemma24Upper
  obtain ⟨ct, ξt, ηP, B, Λ, hct0, hct1, hξt0, -, hηP0, -, hB, hΛ, hP31⟩ := hin.prop31
  have hΓ : ∀ α : ℝ, 0 < α → α < 1 → 0 < capGamma (N := N) p ct α := by
    intro α hα0 hα1
    apply hcap _ (by positivity)
    have : α ^ 2 < 1 := by nlinarith
    nlinarith
  refine ⟨min νoL νoU, δL, δU, ct, ξt, ηP, B, Λ,
    ⟨hp, lt_min hνoL0 hνoU0, hδL0, hδU0, by norm_num, by norm_num, hct0, hct1, hξt0, hηP0, hB,
      hΛ, hΓ⟩,
    h23L.mono (min_le_left _ _), h23U.mono (min_le_right _ _), hin.lemma31, hP31, ?_⟩
  intro ν0 hν0
  obtain ⟨c1L, hc1L0, hc1L1, h24L⟩ := h24L' ν0 hν0
  obtain ⟨c1U, hc1U0, hc1U1, h24U⟩ := h24U' ν0 hν0
  refine ⟨min c1L c1U, ⟨hp, lt_min hνoL0 hνoU0, hδL0, hδU0, lt_min hc1L0 hc1U0,
    (min_le_left _ _).trans_lt hc1L1, hct0, hct1, hξt0, hηP0, hB, hΛ, hΓ⟩,
    h24L.mono (min_le_left _ _), h24U.mono (min_le_right _ _)⟩

end StefanModulus
