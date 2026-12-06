/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.ReductionParams

/-!
# Reduction of oscillation: Sections 4.1–4.4

Let `u` be a continuous solution of the regularised problem (2.2) in `E × (a, b]`, `p > 2`,
`ω ∈ (0, 1]`, `8ε < ω`, and let

`Big = K_{2Λρ}(x₀) × (t₀ - 2S, t₀]`,   `Small = K_{κρ/4}(x₀) × (t₀ - S/2, t₀]`,

with `S = S(ω, ρ) = B θ(ω) (2ρ)^p` (see `StefanModulus.RedParams`).  If `Big ⊆ E × (a, b]`
and `osc_Big u ≤ ω`, then

`osc_Small u ≤ (1 - η(ω)) ω`.

The proof follows Sections 4.1–4.4 of the paper.  With `μ^± = sup/inf_Big u` we may assume
`μ⁺ - μ⁻ ≥ ω/2`, so that either `μ⁺ - ω/8 ≥ ω/8` (first case (4.3)) or `μ⁻ + ω/8 ≤ -ω/8`
(second case (4.4)).  On the time interval `J = (t₀ - 2S, t₀ - 2S + θ(2ρ)^p]` we consider the
alternative

* (first alternative) at some time `t̄ ∈ J` the set where `u(·, t̄)` is close to `μ⁻`
  (resp. `μ⁺`) is small in `K_{2ρ}(x₀)`: Lemma 2.4 gives a pointwise bound at a later time and
  Lemma 2.3 propagates it up to the vertex `t₀` (Sections 4.1, 4.3);
* (second alternative) at every `t ∈ J` this set is large: then
  `v = ω/8 - (u - k)_±` is a non-negative super-solution of a `p`-Laplacian type equation
  (Lemma 3.1 and `IsPSubSol.const_sub`), and the capacity expansion of positivity, Proposition
  3.1, gives a pointwise bound near the vertex (Sections 4.2, 4.4).  In the second case the
  condition `k = μ⁻ + ω/8 < -ε` needed by Lemma 3.1 is where `8ε < ω` is used.
-/

namespace StefanModulus

open MeasureTheory Set Real

namespace RedParams

variable {P : RedParams}

/-- Volume of cubes: `|K_{2κρ}| = κ^N |K_{2ρ}|`. -/
lemma volume_cube_scale {N : ℕ} (x0 : Sp N) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    volume (cube x0 (2 * (κ * ρ))) = ENNReal.ofReal (κ ^ N) * volume (cube x0 (2 * ρ)) := by
  simp only [cube]
  rw [Real.volume_pi_ball _ (by positivity), Real.volume_pi_ball _ (by positivity),
    Fintype.card_fin, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- `openSlab` is monotone with respect to inclusion of slabs. -/
lemma openSlab_subset_of_slab_subset {N : ℕ} {E E' : Set (Sp N)} {a b a' b' : ℝ}
    (h : slab E' a' b' ⊆ slab E a b) : openSlab E' a' b' ⊆ openSlab E a b := by
  rintro ⟨x, t⟩ ⟨hx, ht1, ht2⟩
  have h1 : ((x, t) : SpT N) ∈ slab E a b := h ⟨hx, ht1, ht2.le⟩
  have h2 : ((x, b') : SpT N) ∈ slab E a b := h ⟨hx, ht1.trans ht2, le_rfl⟩
  exact ⟨h1.1, h1.2.1, ht2.trans_le h2.2.2⟩

lemma isOpen_openSlab {N : ℕ} {E : Set (Sp N)} (hE : IsOpen E) (a b : ℝ) :
    IsOpen (openSlab E a b) := hE.prod isOpen_Ioo

/-- Oscillation bound from a lower bound near the infimum. -/
lemma osc_le_of_lower {N : ℕ} {u : SpT N → ℝ} {S : Set (SpT N)} {μm μp ω c : ℝ}
    (hc : c ≤ 1) (hω : 0 ≤ ω) (hμ : μp - μm ≤ ω) (hup : ∀ z ∈ S, u z ≤ μp)
    (hlow : ∀ z ∈ S, μm + c * ω ≤ u z) : osc u S ≤ (1 - c) * ω := by
  apply osc_le_of_mem_Icc (m := μm + c * ω) (by nlinarith)
  intro z hz
  exact ⟨hlow z hz, by have := hup z hz; nlinarith⟩

/-- Oscillation bound from an upper bound near the supremum. -/
lemma osc_le_of_upper {N : ℕ} {u : SpT N → ℝ} {S : Set (SpT N)} {μm μp ω c : ℝ}
    (hc : c ≤ 1) (hω : 0 ≤ ω) (hμ : μp - μm ≤ ω) (hlo : ∀ z ∈ S, μm ≤ u z)
    (hupp : ∀ z ∈ S, u z ≤ μp - c * ω) : osc u S ≤ (1 - c) * ω := by
  apply osc_le_of_mem_Icc (m := μm) (by nlinarith)
  intro z hz
  exact ⟨hlo z hz, by have := hupp z hz; nlinarith⟩

/-! ### First alternative (Sections 4.1 and 4.3) -/

/-- **Section 4.1** (first case, first alternative): Lemma 2.4 followed by Lemma 2.3 for
super-solutions. -/
theorem alt1_lower (hP : P.Valid) {Co C1 ν0 : ℝ}
    (h23L : L23L P.N P.p Co C1 P.νo) (h24L : L24L P.N P.p Co C1 P.δL ν0 P.c1)
    {ν ε : ℝ} (hν : 0 < ν) (hνν0 : ν ≤ ν0) (hε : 0 < ε) (hε1 : ε < 1)
    {A : Sp P.N → ℝ → ℝ → Sp P.N → Sp P.N} (hA : StructureCond P.N P.p Co C1 A)
    {E : Set (Sp P.N)} {a b : ℝ} (hE : IsOpen E)
    {u : SpT P.N → ℝ} (hu : ContinuousOn u (slab E a b))
    (hsup : IsRegSuperSol P.p ν ε A (openSlab E a b) u)
    {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) (x0 : Sp P.N) (t0 ρ : ℝ) (hρ : 0 < ρ)
    (hbig : cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ) ⊆ slab E a b) {μm : ℝ}
    (hμm : ∀ z ∈ cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ), μm ≤ u z)
    {tb : ℝ} (htb : tb ∈ Ioc (t0 - 2 * P.S ω ρ) (t0 - 2 * P.S ω ρ + P.θ ω * (2 * ρ) ^ P.p))
    (hmeas : volume {x | x ∈ cube x0 (2 * ρ) ∧ u (x, tb) ≤ μm + 1 / 8 * ω} ≤
      ENNReal.ofReal (P.α ω) * volume (cube x0 (2 * ρ))) :
    ∀ z ∈ cyl x0 t0 (P.κ * ρ / 4) (P.S ω ρ / 2), μm + P.ξ' ω / 2 * ω ≤ u z := by
  have hκ := hP.κ_pos
  have hκ1 : P.κ ≤ 1 := κ_le_one
  have hΛ := hP.hΛ
  have hS := hP.S_pos hω hω1 hρ
  have hθ := hP.θ_pos hω hω1
  have hp := hP.hp
  have hB := hP.hB
  have hξ'0 := hP.ξ'_pos hω hω1
  have hξ'1 : P.ξ' ω ≤ 1 / 32 := ξ'_le
  set S := P.S ω ρ with hSdef
  set W := P.δL * (1 / 8 * ω) ^ (2 - P.p) * (P.κ * ρ) ^ P.p with hWdef
  have hW0 : 0 < W := by have := hP.hδL; positivity
  have hWS : W ≤ S / 2 := hP.waitL_le hω hω1 hρ
  -- `θ(2ρ)^p = S/B ≤ S`
  have hθS : P.θ ω * (2 * ρ) ^ P.p ≤ S := by
    rw [hSdef]; unfold RedParams.S
    have : 0 ≤ P.θ ω * (2 * ρ) ^ P.p := by positivity
    nlinarith
  obtain ⟨htb1, htb2⟩ := htb
  have htbS : tb ≤ t0 - S := by linarith
  set t1 := tb + W with ht1
  have ht1le : t1 ≤ t0 - S / 2 := by linarith
  -- membership in the big cylinder
  have hinBig : ∀ x t, x ∈ cube x0 (2 * P.Λ * ρ) → t0 - 2 * S < t → t ≤ t0 →
      ((x, t) : SpT P.N) ∈ cyl x0 t0 (2 * P.Λ * ρ) (2 * S) := by
    intro x t hx ht1 ht2; exact ⟨hx, ht1, ht2⟩
  have hcubeκ : ∀ r, r ≤ 2 * P.κ * ρ → cube x0 r ⊆ cube x0 (2 * P.Λ * ρ) := by
    intro r hr
    apply cube_mono
    have : P.κ * ρ ≤ P.Λ * ρ := by nlinarith
    linarith
  -- Lemma 2.4 at time `tb`, radius `κρ`, level `ξ = 1/8`
  have hsub24 : cube x0 (2 * (P.κ * ρ)) ×ˢ Icc tb (tb + W) ⊆ slab E a b := by
    rintro ⟨x, t⟩ ⟨hx, ht1', ht2'⟩
    exact hbig (hinBig x t (hcubeκ _ (by linarith) hx) (by linarith) (by linarith))
  have hlow24 : ∀ z ∈ cube x0 (2 * (P.κ * ρ)) ×ˢ Icc tb (tb + W), μm ≤ u z := by
    rintro ⟨x, t⟩ ⟨hx, ht1', ht2'⟩
    exact hμm _ (hinBig x t (hcubeκ _ (by linarith) hx) (by linarith) (by linarith))
  have hmeas24 : volume {x | x ∈ cube x0 (2 * (P.κ * ρ)) ∧ u (x, tb) ≤ μm + 1 / 8 * ω} ≤
      ENNReal.ofReal (P.c1 * (1 / 8 * ω) ^ (((P.N : ℝ) + 2 * P.p) / P.p)) *
        volume (cube x0 (2 * (P.κ * ρ))) := by
    have hsubset : {x | x ∈ cube x0 (2 * (P.κ * ρ)) ∧ u (x, tb) ≤ μm + 1 / 8 * ω} ⊆
        {x | x ∈ cube x0 (2 * ρ) ∧ u (x, tb) ≤ μm + 1 / 8 * ω} := by
      intro x ⟨hx, hux⟩
      exact ⟨cube_mono (by nlinarith) hx, hux⟩
    refine (measure_mono hsubset).trans (hmeas.trans (le_of_eq ?_))
    rw [volume_cube_scale x0 hκ hρ, ← mul_assoc, ← ENNReal.ofReal_mul (by
      have := hP.hc1; positivity)]
    congr 2
    unfold RedParams.α; ring
  have h24 := h24L ν ε hν hνν0 hε hε1 A hA E a b hE u hu hsup x0 tb (P.κ * ρ) (1 / 8) ω μm
    (by positivity) (by norm_num) (by norm_num) hω (by linarith) hsub24 hlow24 hmeas24
  -- pointwise information at time `t₁ = tb + W`
  have hpt : ∀ x ∈ cube x0 (P.κ * ρ / 2), μm + P.ξ' ω * ω ≤ u (x, t1) := by
    intro x hx
    have hmem : ((x, t1) : SpT P.N) ∈ cube x0 (P.κ * ρ / 2) ×ˢ
        Ioc (tb + (1 - 2 ^ (-P.p)) * W) (tb + W) := by
      refine ⟨hx, ?_, le_rfl⟩
      have h2p : 0 < (2 : ℝ) ^ (-P.p) := by positivity
      show tb + (1 - 2 ^ (-P.p)) * W < tb + W
      nlinarith
    have := h24 _ hmem
    have : P.ξ' ω * ω ≤ 1 / 8 * ω / 4 := by nlinarith
    linarith
  -- Lemma 2.3 from `t₁` up to the vertex `t₀`
  have hh0 : 0 < t0 - t1 := by linarith
  have hhle : t0 - t1 ≤ P.νo * (P.ξ' ω * ω) ^ (2 - P.p) * (P.κ * ρ / 2) ^ P.p := by
    have := hP.twoS_le_lemma23 hω hω1 hρ
    linarith
  have hsub23 : cube x0 (P.κ * ρ / 2) ×ˢ Icc t1 (t1 + (t0 - t1)) ⊆ slab E a b := by
    rintro ⟨x, t⟩ ⟨hx, ht1', ht2'⟩
    exact hbig (hinBig x t (hcubeκ _ (by nlinarith) hx) (by linarith) (by linarith))
  have hlow23 : ∀ z ∈ cube x0 (P.κ * ρ / 2) ×ˢ Icc t1 (t1 + (t0 - t1)), μm ≤ u z := by
    rintro ⟨x, t⟩ ⟨hx, ht1', ht2'⟩
    exact hμm _ (hinBig x t (hcubeκ _ (by nlinarith) hx) (by linarith) (by linarith))
  have h23 := h23L ν ε hν hε hε1 A hA E a b hE u hu hsup x0 t1 (P.κ * ρ / 2) (P.ξ' ω) ω μm
    (t0 - t1) (by positivity) hξ'0 (by linarith) hω hh0 hhle hsub23 hlow23 hpt
  rintro ⟨x, t⟩ ⟨hx, ht1', ht2'⟩
  have hmem : ((x, t) : SpT P.N) ∈ cube x0 (P.κ * ρ / 2 / 2) ×ˢ Ioc t1 (t1 + (t0 - t1)) := by
    refine ⟨?_, ?_, ?_⟩
    · have : P.κ * ρ / 2 / 2 = P.κ * ρ / 4 := by ring
      rw [this]; exact hx
    · simp only at ht1' ⊢; linarith
    · simp only at ht2' ⊢; linarith
  have := h23 _ hmem
  linarith

/-- **Section 4.3** (second case, first alternative): Lemma 2.4 followed by Lemma 2.3 for
sub-solutions. -/
theorem alt1_upper (hP : P.Valid) {Co C1 ν0 : ℝ}
    (h23U : L23U P.N P.p Co C1 P.νo) (h24U : L24U P.N P.p Co C1 P.δU ν0 P.c1)
    {ν ε : ℝ} (hν : 0 < ν) (hνν0 : ν ≤ ν0) (hε : 0 < ε) (hε1 : ε < 1)
    {A : Sp P.N → ℝ → ℝ → Sp P.N → Sp P.N} (hA : StructureCond P.N P.p Co C1 A)
    {E : Set (Sp P.N)} {a b : ℝ} (hE : IsOpen E)
    {u : SpT P.N → ℝ} (hu : ContinuousOn u (slab E a b))
    (hsub : IsRegSubSol P.p ν ε A (openSlab E a b) u)
    {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) (x0 : Sp P.N) (t0 ρ : ℝ) (hρ : 0 < ρ)
    (hbig : cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ) ⊆ slab E a b) {μp : ℝ}
    (hμp : ∀ z ∈ cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ), u z ≤ μp)
    {tb : ℝ} (htb : tb ∈ Ioc (t0 - 2 * P.S ω ρ) (t0 - 2 * P.S ω ρ + P.θ ω * (2 * ρ) ^ P.p))
    (hmeas : volume {x | x ∈ cube x0 (2 * ρ) ∧ μp - 1 / 8 * ω ≤ u (x, tb)} ≤
      ENNReal.ofReal (P.α ω) * volume (cube x0 (2 * ρ))) :
    ∀ z ∈ cyl x0 t0 (P.κ * ρ / 4) (P.S ω ρ / 2), u z ≤ μp - P.ξ' ω / 2 * ω := by
  have hκ := hP.κ_pos
  have hκ1 : P.κ ≤ 1 := κ_le_one
  have hΛ := hP.hΛ
  have hS := hP.S_pos hω hω1 hρ
  have hθ := hP.θ_pos hω hω1
  have hp := hP.hp
  have hB := hP.hB
  have hξ'0 := hP.ξ'_pos hω hω1
  have hξ'1 : P.ξ' ω ≤ 1 / 32 := ξ'_le
  set S := P.S ω ρ with hSdef
  set W := P.δU * (1 / 8 * ω) ^ (2 - P.p) * (P.κ * ρ) ^ P.p with hWdef
  have hW0 : 0 < W := by have := hP.hδU; positivity
  have hWS : W ≤ S / 2 := hP.waitU_le hω hω1 hρ
  have hθS : P.θ ω * (2 * ρ) ^ P.p ≤ S := by
    rw [hSdef]; unfold RedParams.S
    have : 0 ≤ P.θ ω * (2 * ρ) ^ P.p := by positivity
    nlinarith
  obtain ⟨htb1, htb2⟩ := htb
  have htbS : tb ≤ t0 - S := by linarith
  set t1 := tb + W with ht1
  have ht1le : t1 ≤ t0 - S / 2 := by linarith
  have hinBig : ∀ x t, x ∈ cube x0 (2 * P.Λ * ρ) → t0 - 2 * S < t → t ≤ t0 →
      ((x, t) : SpT P.N) ∈ cyl x0 t0 (2 * P.Λ * ρ) (2 * S) := by
    intro x t hx ht1 ht2; exact ⟨hx, ht1, ht2⟩
  have hcubeκ : ∀ r, r ≤ 2 * P.κ * ρ → cube x0 r ⊆ cube x0 (2 * P.Λ * ρ) := by
    intro r hr
    apply cube_mono
    have : P.κ * ρ ≤ P.Λ * ρ := by nlinarith
    linarith
  have hsub24 : cube x0 (2 * (P.κ * ρ)) ×ˢ Icc tb (tb + W) ⊆ slab E a b := by
    rintro ⟨x, t⟩ ⟨hx, ht1', ht2'⟩
    exact hbig (hinBig x t (hcubeκ _ (by linarith) hx) (by linarith) (by linarith))
  have hup24 : ∀ z ∈ cube x0 (2 * (P.κ * ρ)) ×ˢ Icc tb (tb + W), u z ≤ μp := by
    rintro ⟨x, t⟩ ⟨hx, ht1', ht2'⟩
    exact hμp _ (hinBig x t (hcubeκ _ (by linarith) hx) (by linarith) (by linarith))
  have hmeas24 : volume {x | x ∈ cube x0 (2 * (P.κ * ρ)) ∧ μp - 1 / 8 * ω ≤ u (x, tb)} ≤
      ENNReal.ofReal (P.c1 * (1 / 8 * ω) ^ (((P.N : ℝ) + 2 * P.p) / P.p)) *
        volume (cube x0 (2 * (P.κ * ρ))) := by
    have hsubset : {x | x ∈ cube x0 (2 * (P.κ * ρ)) ∧ μp - 1 / 8 * ω ≤ u (x, tb)} ⊆
        {x | x ∈ cube x0 (2 * ρ) ∧ μp - 1 / 8 * ω ≤ u (x, tb)} := by
      intro x ⟨hx, hux⟩
      exact ⟨cube_mono (by nlinarith) hx, hux⟩
    refine (measure_mono hsubset).trans (hmeas.trans (le_of_eq ?_))
    rw [volume_cube_scale x0 hκ hρ, ← mul_assoc, ← ENNReal.ofReal_mul (by
      have := hP.hc1; positivity)]
    congr 2
    unfold RedParams.α; ring
  have h24 := h24U ν ε hν hνν0 hε hε1 A hA E a b hE u hu hsub x0 tb (P.κ * ρ) (1 / 8) ω μp
    (by positivity) (by norm_num) (by norm_num) hω (by linarith) hsub24 hup24 hmeas24
  have hpt : ∀ x ∈ cube x0 (P.κ * ρ / 2), u (x, t1) ≤ μp - P.ξ' ω * ω := by
    intro x hx
    have hmem : ((x, t1) : SpT P.N) ∈ cube x0 (P.κ * ρ / 2) ×ˢ
        Ioc (tb + (1 - 2 ^ (-P.p)) * W) (tb + W) := by
      refine ⟨hx, ?_, le_rfl⟩
      have h2p : 0 < (2 : ℝ) ^ (-P.p) := by positivity
      show tb + (1 - 2 ^ (-P.p)) * W < tb + W
      nlinarith
    have := h24 _ hmem
    have : P.ξ' ω * ω ≤ 1 / 8 * ω / 4 := by nlinarith
    linarith
  have hh0 : 0 < t0 - t1 := by linarith
  have hhle : t0 - t1 ≤ P.νo * (P.ξ' ω * ω) ^ (2 - P.p) * (P.κ * ρ / 2) ^ P.p := by
    have := hP.twoS_le_lemma23 hω hω1 hρ
    linarith
  have hsub23 : cube x0 (P.κ * ρ / 2) ×ˢ Icc t1 (t1 + (t0 - t1)) ⊆ slab E a b := by
    rintro ⟨x, t⟩ ⟨hx, ht1', ht2'⟩
    exact hbig (hinBig x t (hcubeκ _ (by nlinarith) hx) (by linarith) (by linarith))
  have hup23 : ∀ z ∈ cube x0 (P.κ * ρ / 2) ×ˢ Icc t1 (t1 + (t0 - t1)), u z ≤ μp := by
    rintro ⟨x, t⟩ ⟨hx, ht1', ht2'⟩
    exact hμp _ (hinBig x t (hcubeκ _ (by nlinarith) hx) (by linarith) (by linarith))
  have h23 := h23U ν ε hν hε hε1 A hA E a b hE u hu hsub x0 t1 (P.κ * ρ / 2) (P.ξ' ω) ω μp
    (t0 - t1) (by positivity) hξ'0 (by linarith) hω hh0 hhle hsub23 hup23 hpt
  rintro ⟨x, t⟩ ⟨hx, ht1', ht2'⟩
  have hmem : ((x, t) : SpT P.N) ∈ cube x0 (P.κ * ρ / 2 / 2) ×ˢ Ioc t1 (t1 + (t0 - t1)) := by
    refine ⟨?_, ?_, ?_⟩
    · have : P.κ * ρ / 2 / 2 = P.κ * ρ / 4 := by ring
      rw [this]; exact hx
    · simp only at ht1' ⊢; linarith
    · simp only at ht2' ⊢; linarith
  have := h23 _ hmem
  linarith

/-! ### Second alternative (Sections 4.2 and 4.4) -/

/-- **Section 4.2** (first case, second alternative): `v = ω/8 - (u - k)_+`, `k = μ⁺ - ω/8 > 0`,
is a non-negative super-solution of a `p`-Laplacian type equation and Proposition 3.1 applies. -/
theorem alt2_lower (hP : P.Valid) {Co C1 : ℝ}
    (h31 : Lemma31 P.N P.p Co C1) (hP31 : P31 P.N P.p Co C1 P.ct P.ξt P.ηP P.B P.Λ)
    {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hε1 : ε < 1)
    {A : Sp P.N → ℝ → ℝ → Sp P.N → Sp P.N} (hA : StructureCond P.N P.p Co C1 A)
    {E : Set (Sp P.N)} {a b : ℝ} (hE : IsOpen E)
    {u : SpT P.N → ℝ} (hu : ContinuousOn u (slab E a b))
    (hsol : IsRegSol P.p ν ε A (openSlab E a b) u)
    {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) (x0 : Sp P.N) (t0 ρ : ℝ) (hρ : 0 < ρ)
    (hbig : cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ) ⊆ slab E a b) {μm μp : ℝ}
    (hμp : ∀ z ∈ cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ), u z ≤ μp)
    (hgap : ω / 4 ≤ μp - μm) (hcase : ω / 8 ≤ μp - ω / 8)
    (hmeas : ∀ t ∈ Ioc (t0 - 2 * P.S ω ρ) (t0 - 2 * P.S ω ρ + P.θ ω * (2 * ρ) ^ P.p),
      ENNReal.ofReal (P.α ω) * volume (cube x0 (2 * ρ)) <
        volume {x | x ∈ cube x0 (2 * ρ) ∧ u (x, t) ≤ μm + 1 / 8 * ω}) :
    ∀ z ∈ cyl x0 t0 (P.κ * ρ / 4) (P.S ω ρ / 2), u z ≤ μp - P.ηP * P.Γ ω / 8 * ω := by
  have hκ := hP.κ_pos
  have hκ1 : P.κ ≤ 1 := κ_le_one
  have hΛ := hP.hΛ
  have hS := hP.S_pos hω hω1 hρ
  have hp := hP.hp
  set S := P.S ω ρ with hSdef
  set k := μp - ω / 8 with hk
  have hkpos : 0 < k := by linarith
  obtain ⟨A', hA', hw⟩ :=
    (h31 ν ε hν hε hε1 A hA (openSlab E a b) (isOpen_openSlab hE a b) u hsol).1 k hkpos
  set v : SpT P.N → ℝ := fun z => ω / 8 - max (u z - k) 0 with hv
  have hBigslab : slab (cube x0 (2 * P.Λ * ρ)) (t0 - 2 * S) t0 ⊆ slab E a b := hbig
  have hvsup : IsPSuperSol P.p (reflectA (ω / 8) A')
      (openSlab (cube x0 (2 * P.Λ * ρ)) (t0 - 2 * S) t0) v :=
    (hw.const_sub (c := ω / 8)).mono (openSlab_subset_of_slab_subset hBigslab)
  have hvcont : ContinuousOn v (slab (cube x0 (2 * P.Λ * ρ)) (t0 - 2 * S) t0) := by
    have := (hu.mono hBigslab)
    have h1 : ContinuousOn (fun z => u z - k) (slab (cube x0 (2 * P.Λ * ρ)) (t0 - 2 * S) t0) :=
      ContinuousOn.sub this continuousOn_const
    exact ContinuousOn.sub continuousOn_const (ContinuousOn.sup h1 continuousOn_const)
  have hvnn : ∀ z ∈ slab (cube x0 (2 * P.Λ * ρ)) (t0 - 2 * S) t0, 0 ≤ v z := by
    intro z hz
    have := hμp z hz
    simp only [hv]
    have : max (u z - k) 0 ≤ ω / 8 := max_le (by linarith) (by linarith)
    linarith
  have hmeasv : ∀ t ∈ Ioc (t0 - 2 * S)
      (t0 - 2 * S + (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^ (2 - P.p) *
        (2 * ρ) ^ P.p),
      ENNReal.ofReal (P.α ω) * volume (cube x0 (2 * ρ)) ≤
        volume {x | x ∈ cube x0 (2 * ρ) ∧ ω / 8 ≤ v (x, t)} := by
    intro t ht
    refine (hmeas t ht).le.trans (measure_mono ?_)
    intro x ⟨hx, hux⟩
    refine ⟨hx, ?_⟩
    simp only [hv]
    have : u (x, t) - k ≤ 0 := by linarith
    rw [max_eq_right this]; simp
  have hprov : cube x0 (P.Λ * (2 * ρ)) ×ˢ Ioc (t0 - 2 * S)
      (t0 - 2 * S + 2 * P.B * (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^
        (2 - P.p) * (2 * ρ) ^ P.p) ⊆ slab (cube x0 (2 * P.Λ * ρ)) (t0 - 2 * S) t0 := by
    have e1 : P.Λ * (2 * ρ) = 2 * P.Λ * ρ := by ring
    have e2 : t0 - 2 * S + 2 * P.B * (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^
        (2 - P.p) * (2 * ρ) ^ P.p = t0 := by
      rw [hSdef]; unfold RedParams.S RedParams.θ RedParams.Γ; ring
    rw [e1, e2]; exact subset_rfl
  have hα0 := hP.α_pos hκ hω
  have hα1 := hP.α_lt_one hκ hκ1 hω hω1
  have hconc := hP31 (reflectA (ω / 8) A') (hA'.reflect (ω / 8)) (cube x0 (2 * P.Λ * ρ))
    (t0 - 2 * S) t0 (isOpen_cube _ _) v hvcont hvnn hvsup x0 (t0 - 2 * S) (2 * ρ) (ω / 8)
    (P.α ω) (by positivity) (by positivity) hα0 hα1 hprov hmeasv
  rintro ⟨x, t⟩ ⟨hx, ht1, ht2⟩
  have eS : P.B * (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^ (2 - P.p) *
      (2 * ρ) ^ P.p = S := by
    rw [hSdef]; unfold RedParams.S RedParams.θ RedParams.Γ; ring
  have hmem : ((x, t) : SpT P.N) ∈ cube x0 (2 * ρ / 2) ×ˢ
      Ioc (t0 - 2 * S + P.B * (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^
          (2 - P.p) * (2 * ρ) ^ P.p)
        (t0 - 2 * S + 2 * P.B * (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^
          (2 - P.p) * (2 * ρ) ^ P.p) := by
    refine ⟨?_, ?_, ?_⟩
    · have : 2 * ρ / 2 = ρ := by ring
      rw [this]
      exact cube_mono (by nlinarith) hx
    · simp only at ht1 ⊢
      rw [eS]; linarith
    · simp only at ht2 ⊢
      have : 2 * P.B * (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^ (2 - P.p) *
          (2 * ρ) ^ P.p = 2 * S := by rw [← eS]; ring
      rw [this]; linarith
  have hv' := hconc _ hmem
  simp only [hv] at hv'
  have hmax : u (x, t) - k ≤ max (u (x, t) - k) 0 := le_max_left _ _
  have : P.ηP * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω) = P.ηP * P.Γ ω / 8 * ω := by
    unfold RedParams.Γ; ring
  linarith

/-- **Section 4.4** (second case, second alternative): `v = ω/8 - (u - k)_-`,
`k = μ⁻ + ω/8 < -ε` (this is where `8ε < ω` is used). -/
theorem alt2_upper (hP : P.Valid) {Co C1 : ℝ}
    (h31 : Lemma31 P.N P.p Co C1) (hP31 : P31 P.N P.p Co C1 P.ct P.ξt P.ηP P.B P.Λ)
    {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hε1 : ε < 1)
    {A : Sp P.N → ℝ → ℝ → Sp P.N → Sp P.N} (hA : StructureCond P.N P.p Co C1 A)
    {E : Set (Sp P.N)} {a b : ℝ} (hE : IsOpen E)
    {u : SpT P.N → ℝ} (hu : ContinuousOn u (slab E a b))
    (hsol : IsRegSol P.p ν ε A (openSlab E a b) u)
    {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) (hεω : 8 * ε < ω) (x0 : Sp P.N) (t0 ρ : ℝ) (hρ : 0 < ρ)
    (hbig : cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ) ⊆ slab E a b) {μm μp : ℝ}
    (hμm : ∀ z ∈ cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ), μm ≤ u z)
    (hgap : ω / 4 ≤ μp - μm) (hcase : μm + ω / 8 ≤ -(ω / 8))
    (hmeas : ∀ t ∈ Ioc (t0 - 2 * P.S ω ρ) (t0 - 2 * P.S ω ρ + P.θ ω * (2 * ρ) ^ P.p),
      ENNReal.ofReal (P.α ω) * volume (cube x0 (2 * ρ)) <
        volume {x | x ∈ cube x0 (2 * ρ) ∧ μp - 1 / 8 * ω ≤ u (x, t)}) :
    ∀ z ∈ cyl x0 t0 (P.κ * ρ / 4) (P.S ω ρ / 2), μm + P.ηP * P.Γ ω / 8 * ω ≤ u z := by
  have hκ := hP.κ_pos
  have hκ1 : P.κ ≤ 1 := κ_le_one
  have hΛ := hP.hΛ
  have hS := hP.S_pos hω hω1 hρ
  have hp := hP.hp
  set S := P.S ω ρ with hSdef
  set k := μm + ω / 8 with hk
  have hkε : k < -ε := by linarith
  obtain ⟨A', hA', hw⟩ :=
    (h31 ν ε hν hε hε1 A hA (openSlab E a b) (isOpen_openSlab hE a b) u hsol).2 k hkε
  set v : SpT P.N → ℝ := fun z => ω / 8 - max (k - u z) 0 with hv
  have hBigslab : slab (cube x0 (2 * P.Λ * ρ)) (t0 - 2 * S) t0 ⊆ slab E a b := hbig
  have hvsup : IsPSuperSol P.p (reflectA (ω / 8) A')
      (openSlab (cube x0 (2 * P.Λ * ρ)) (t0 - 2 * S) t0) v :=
    (hw.const_sub (c := ω / 8)).mono (openSlab_subset_of_slab_subset hBigslab)
  have hvcont : ContinuousOn v (slab (cube x0 (2 * P.Λ * ρ)) (t0 - 2 * S) t0) := by
    have := (hu.mono hBigslab)
    have h1 : ContinuousOn (fun z => k - u z) (slab (cube x0 (2 * P.Λ * ρ)) (t0 - 2 * S) t0) :=
      ContinuousOn.sub continuousOn_const this
    exact ContinuousOn.sub continuousOn_const (ContinuousOn.sup h1 continuousOn_const)
  have hvnn : ∀ z ∈ slab (cube x0 (2 * P.Λ * ρ)) (t0 - 2 * S) t0, 0 ≤ v z := by
    intro z hz
    have := hμm z hz
    simp only [hv]
    have : max (k - u z) 0 ≤ ω / 8 := max_le (by linarith) (by linarith)
    linarith
  have hmeasv : ∀ t ∈ Ioc (t0 - 2 * S)
      (t0 - 2 * S + (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^ (2 - P.p) *
        (2 * ρ) ^ P.p),
      ENNReal.ofReal (P.α ω) * volume (cube x0 (2 * ρ)) ≤
        volume {x | x ∈ cube x0 (2 * ρ) ∧ ω / 8 ≤ v (x, t)} := by
    intro t ht
    refine (hmeas t ht).le.trans (measure_mono ?_)
    intro x ⟨hx, hux⟩
    refine ⟨hx, ?_⟩
    simp only [hv]
    have : k - u (x, t) ≤ 0 := by linarith
    rw [max_eq_right this]; simp
  have hprov : cube x0 (P.Λ * (2 * ρ)) ×ˢ Ioc (t0 - 2 * S)
      (t0 - 2 * S + 2 * P.B * (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^
        (2 - P.p) * (2 * ρ) ^ P.p) ⊆ slab (cube x0 (2 * P.Λ * ρ)) (t0 - 2 * S) t0 := by
    have e1 : P.Λ * (2 * ρ) = 2 * P.Λ * ρ := by ring
    have e2 : t0 - 2 * S + 2 * P.B * (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^
        (2 - P.p) * (2 * ρ) ^ P.p = t0 := by
      rw [hSdef]; unfold RedParams.S RedParams.θ RedParams.Γ; ring
    rw [e1, e2]; exact subset_rfl
  have hα0 := hP.α_pos hκ hω
  have hα1 := hP.α_lt_one hκ hκ1 hω hω1
  have hconc := hP31 (reflectA (ω / 8) A') (hA'.reflect (ω / 8)) (cube x0 (2 * P.Λ * ρ))
    (t0 - 2 * S) t0 (isOpen_cube _ _) v hvcont hvnn hvsup x0 (t0 - 2 * S) (2 * ρ) (ω / 8)
    (P.α ω) (by positivity) (by positivity) hα0 hα1 hprov hmeasv
  rintro ⟨x, t⟩ ⟨hx, ht1, ht2⟩
  have eS : P.B * (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^ (2 - P.p) *
      (2 * ρ) ^ P.p = S := by
    rw [hSdef]; unfold RedParams.S RedParams.θ RedParams.Γ; ring
  have hmem : ((x, t) : SpT P.N) ∈ cube x0 (2 * ρ / 2) ×ˢ
      Ioc (t0 - 2 * S + P.B * (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^
          (2 - P.p) * (2 * ρ) ^ P.p)
        (t0 - 2 * S + 2 * P.B * (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^
          (2 - P.p) * (2 * ρ) ^ P.p) := by
    refine ⟨?_, ?_, ?_⟩
    · have : 2 * ρ / 2 = ρ := by ring
      rw [this]
      exact cube_mono (by nlinarith) hx
    · simp only at ht1 ⊢
      rw [eS]; linarith
    · simp only at ht2 ⊢
      have : 2 * P.B * (P.ξt * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω)) ^ (2 - P.p) *
          (2 * ρ) ^ P.p = 2 * S := by rw [← eS]; ring
      rw [this]; linarith
  have hv' := hconc _ hmem
  simp only [hv] at hv'
  have hmax : k - u (x, t) ≤ max (k - u (x, t)) 0 := le_max_left _ _
  have : P.ηP * (ω / 8) * capGamma (N := P.N) P.p P.ct (P.α ω) = P.ηP * P.Γ ω / 8 * ω := by
    unfold RedParams.Γ; ring
  linarith

/-! ### The reduction of oscillation -/

/-- **Reduction of oscillation (Sections 4.1–4.4).**  If `u` is a continuous solution of the
regularised problem in `E × (a, b]` with latent heat `ν ≤ ν₀`, `ω ∈ (0,1]`, `8ε < ω`, and the
oscillation of `u` over `Big = K_{2Λρ}(x₀) × (t₀ - 2S, t₀] ⊆ E × (a, b]` is at most `ω`, then
the oscillation over `Small = K_{κρ/4}(x₀) × (t₀ - S/2, t₀]` is at most `(1 - η(ω)) ω`. -/
theorem reduction (hP : P.Valid) {Co C1 ν0 : ℝ}
    (h23L : L23L P.N P.p Co C1 P.νo) (h23U : L23U P.N P.p Co C1 P.νo)
    (h24L : L24L P.N P.p Co C1 P.δL ν0 P.c1) (h24U : L24U P.N P.p Co C1 P.δU ν0 P.c1)
    (h31 : Lemma31 P.N P.p Co C1) (hP31 : P31 P.N P.p Co C1 P.ct P.ξt P.ηP P.B P.Λ)
    {ν ε : ℝ} (hν : 0 < ν) (hνν0 : ν ≤ ν0) (hε : 0 < ε) (hε1 : ε < 1)
    {A : Sp P.N → ℝ → ℝ → Sp P.N → Sp P.N} (hA : StructureCond P.N P.p Co C1 A)
    {E : Set (Sp P.N)} {a b : ℝ} (hE : IsOpen E)
    {u : SpT P.N → ℝ} (hu : ContinuousOn u (slab E a b))
    (hsol : IsRegSol P.p ν ε A (openSlab E a b) u)
    {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) (hεω : 8 * ε < ω) (x0 : Sp P.N) (t0 ρ : ℝ) (hρ : 0 < ρ)
    (hbig : cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ) ⊆ slab E a b)
    (hbdd : BddOn u (cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ)))
    (hosc : osc u (cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ)) ≤ ω) :
    osc u (cyl x0 t0 (P.κ * ρ / 4) (P.S ω ρ / 2)) ≤ (1 - P.η ω) * ω := by
  have hκ := hP.κ_pos
  have hκ1 : P.κ ≤ 1 := κ_le_one
  have hΛ := hP.hΛ
  have hS := hP.S_pos hω hω1 hρ
  have hη0 := hP.η_pos hω hω1
  have hη1 : P.η ω ≤ 1 / 64 := η_le
  have hηξ : P.η ω ≤ P.ξ' ω / 2 := η_le_ξ'
  have hηP : P.η ω ≤ P.ηP * P.Γ ω / 8 := η_le_ηP
  set Big := cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ) with hBig
  set μp := sSup (u '' Big) with hμp
  set μm := sInf (u '' Big) with hμm
  have hle : ∀ z ∈ Big, μm ≤ u z ∧ u z ≤ μp := fun z hz => mem_Icc_sInf_sSup hbdd hz
  have hspread : μp - μm ≤ ω := hosc
  have hSmallBig : cyl x0 t0 (P.κ * ρ / 4) (P.S ω ρ / 2) ⊆ Big := by
    apply cyl_mono
    · nlinarith
    · linarith
  have hsup := hsol.2
  have hsub := hsol.1
  by_cases hgap : μp - μm < ω / 2
  · calc osc u (cyl x0 t0 (P.κ * ρ / 4) (P.S ω ρ / 2)) ≤ osc u Big := osc_mono hbdd hSmallBig
      _ = μp - μm := rfl
      _ ≤ (1 - P.η ω) * ω := by nlinarith
  push_neg at hgap
  have hcases : ω / 8 ≤ μp - ω / 8 ∨ μm + ω / 8 ≤ -(ω / 8) := by
    by_contra h
    push_neg at h
    linarith [h.1, h.2]
  rcases hcases with hc | hc
  · -- first case (4.3)
    by_cases halt : ∃ tb ∈ Ioc (t0 - 2 * P.S ω ρ) (t0 - 2 * P.S ω ρ + P.θ ω * (2 * ρ) ^ P.p),
        volume {x | x ∈ cube x0 (2 * ρ) ∧ u (x, tb) ≤ μm + 1 / 8 * ω} ≤
          ENNReal.ofReal (P.α ω) * volume (cube x0 (2 * ρ))
    · obtain ⟨tb, htb, hm⟩ := halt
      have hlow := alt1_lower hP h23L h24L hν hνν0 hε hε1 hA hE hu hsup hω hω1 x0 t0 ρ hρ hbig
        (fun z hz => (hle z hz).1) htb hm
      apply osc_le_of_lower (μp := μp) (by linarith) hω.le hspread
        (fun z hz => (hle z (hSmallBig hz)).2)
      intro z hz
      have := hlow z hz
      nlinarith
    · push_neg at halt
      have hupp := alt2_lower hP h31 hP31 hν hε hε1 hA hE hu hsol hω hω1 x0 t0 ρ hρ hbig
        (fun z hz => (hle z hz).2) (by linarith) hc halt
      apply osc_le_of_upper (μm := μm) (by linarith) hω.le hspread
        (fun z hz => (hle z (hSmallBig hz)).1)
      intro z hz
      have := hupp z hz
      nlinarith
  · -- second case (4.4)
    by_cases halt : ∃ tb ∈ Ioc (t0 - 2 * P.S ω ρ) (t0 - 2 * P.S ω ρ + P.θ ω * (2 * ρ) ^ P.p),
        volume {x | x ∈ cube x0 (2 * ρ) ∧ μp - 1 / 8 * ω ≤ u (x, tb)} ≤
          ENNReal.ofReal (P.α ω) * volume (cube x0 (2 * ρ))
    · obtain ⟨tb, htb, hm⟩ := halt
      have hupp := alt1_upper hP h23U h24U hν hνν0 hε hε1 hA hE hu hsub hω hω1 x0 t0 ρ hρ hbig
        (fun z hz => (hle z hz).2) htb hm
      apply osc_le_of_upper (μm := μm) (by linarith) hω.le hspread
        (fun z hz => (hle z (hSmallBig hz)).1)
      intro z hz
      have := hupp z hz
      nlinarith
    · push_neg at halt
      have hlow := alt2_upper hP h31 hP31 hν hε hε1 hA hE hu hsol hω hω1 hεω x0 t0 ρ hρ hbig
        (fun z hz => (hle z hz).1) (by linarith) hc halt
      apply osc_le_of_lower (μp := μp) (by linarith) hω.le hspread
        (fun z hz => (hle z (hSmallBig hz)).2)
      intro z hz
      have := hlow z hz
      nlinarith

end RedParams

end StefanModulus
