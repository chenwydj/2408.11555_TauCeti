/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Reduction
import StefanModulus.Iteration

/-!
# Oscillation decay for solutions of the regularised problem (Section 4.5, first part)

We combine the reduction of oscillation (`RedParams.reduction`) with the abstract iteration
(`osc_small_cylinder`).  The intrinsic cylinders of the iteration are

`Big(ρ) = K_{Λ' ρ}(x₀) × (t₀ - H(ω) ρ^p, t₀]`,   `Small(ρ) = K_{ρ/Λ'}(x₀) × (t₀ - h(ω) ρ^p, t₀]`

with `H(ω) = 2^{p+1} B θ(ω)`, `h(ω) = 2^{p-1} B θ(ω)` and `Λ' = max(2Λ, 4/κ)`.  The radii shrink
by a fixed factor `λ`, which has to be small enough that consecutive cylinders are nested; this
requires comparing `θ(ω)` at consecutive levels, which in turn requires comparing the capacities
`Γ(ω)` and `Γ(ω')` for `ω/2 ≤ ω' ≤ ω`.  We take such a comparison (`Γ(ω) ≤ R₁ Γ(ω')`) as a
hypothesis; it follows from the capacity estimates (A.4) in both cases of Theorem 1.1.

Given any sequence `a` dominating the recursion `ω ↦ (1 - η(ω)) ω` with `a (n+1) ≥ a n / 2`, the
oscillation over `K_r(x₀) × (t₀ - h₀ r^p, t₀]` is at most `max (a n, 8ε)` where
`λ^{n+1} ρ₀ < r ≤ λ^n ρ₀`.
-/

namespace StefanModulus

open MeasureTheory Set Real

namespace RedParams

variable {P : RedParams}

variable (P) in
/-- The radius factor `Λ' = max(2Λ, 4/κ)` of the iteration. -/
noncomputable def Λi : ℝ := max (2 * P.Λ) (4 / P.κ)

variable (P) in
/-- `H(ω) = 2^{p+1} B θ(ω)`, so that `2 S(ω,ρ) = H(ω) ρ^p`. -/
noncomputable def Hf (ω : ℝ) : ℝ := 2 ^ (P.p + 1) * P.B * P.θ ω

variable (P) in
/-- `h(ω) = 2^{p-1} B θ(ω)`, so that `S(ω,ρ)/2 = h(ω) ρ^p`. -/
noncomputable def hf (ω : ℝ) : ℝ := 2 ^ (P.p - 1) * P.B * P.θ ω

variable (P) in
/-- A uniform lower bound `h₀ ≤ H(ω)` for `ω ∈ (0,1]`. -/
noncomputable def h0 : ℝ := 2 ^ (P.p + 1) * P.B * (P.ξt * P.Γmax / 8) ^ (2 - P.p)

variable (P) in
/-- The shrinking factor `λ` of the radii. -/
noncomputable def lam (R1 : ℝ) : ℝ :=
  min (1 / 2) (min (1 / P.Λi ^ 2) ((4 * (2 * R1) ^ (P.p - 2)) ^ (-1 / P.p)))

lemma Valid.Λi_ge_one (hP : P.Valid) : 1 ≤ P.Λi :=
  le_max_of_le_left (by linarith [hP.hΛ])

lemma Valid.Λi_pos (hP : P.Valid) : 0 < P.Λi := by linarith [hP.Λi_ge_one]

lemma twoΛ_le_Λi : 2 * P.Λ ≤ P.Λi := le_max_left _ _

lemma Valid.inv_Λi_le (hP : P.Valid) : 1 / P.Λi ≤ P.κ / 4 := by
  have hκ := hP.κ_pos
  have h : 4 / P.κ ≤ P.Λi := le_max_right _ _
  rw [div_le_iff₀ hP.Λi_pos]
  rw [div_le_iff₀ hκ] at h
  linarith

lemma Valid.lam_pos (hP : P.Valid) {R1 : ℝ} (hR1 : 0 < R1) : 0 < P.lam R1 := by
  unfold lam
  have := hP.Λi_pos
  apply lt_min (by norm_num) (lt_min (by positivity) (by positivity))

lemma lam_lt_one {R1 : ℝ} : P.lam R1 < 1 := (min_le_left _ _).trans_lt (by norm_num)

lemma Valid.Λi_mul_lam_le (hP : P.Valid) {R1 : ℝ} : P.Λi * P.lam R1 ≤ 1 / P.Λi := by
  have hΛ := hP.Λi_pos
  have h : P.lam R1 ≤ 1 / P.Λi ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  calc P.Λi * P.lam R1 ≤ P.Λi * (1 / P.Λi ^ 2) := mul_le_mul_of_nonneg_left h hΛ.le
    _ = 1 / P.Λi := by field_simp

lemma Valid.lam_rpow_le (hP : P.Valid) {R1 : ℝ} (hR1 : 0 < R1) :
    4 * P.lam R1 ^ P.p * (2 * R1) ^ (P.p - 2) ≤ 1 := by
  have hp := hP.hp
  have hl := hP.lam_pos hR1
  have h : P.lam R1 ≤ (4 * (2 * R1) ^ (P.p - 2)) ^ (-1 / P.p) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hK : 0 < 4 * (2 * R1) ^ (P.p - 2) := by positivity
  have h2 : P.lam R1 ^ P.p ≤ ((4 * (2 * R1) ^ (P.p - 2)) ^ (-1 / P.p)) ^ P.p :=
    Real.rpow_le_rpow hl.le h (by linarith)
  rw [← Real.rpow_mul hK.le, show -1 / P.p * P.p = -1 by field_simp, Real.rpow_neg_one] at h2
  calc 4 * P.lam R1 ^ P.p * (2 * R1) ^ (P.p - 2)
      = P.lam R1 ^ P.p * (4 * (2 * R1) ^ (P.p - 2)) := by ring
    _ ≤ (4 * (2 * R1) ^ (P.p - 2))⁻¹ * (4 * (2 * R1) ^ (P.p - 2)) :=
        mul_le_mul_of_nonneg_right h2 hK.le
    _ = 1 := inv_mul_cancel₀ hK.ne'

lemma twoS_eq (hρ : 0 < ρ) : 2 * P.S ω ρ = P.Hf ω * ρ ^ P.p := by
  unfold S Hf
  rw [Real.mul_rpow (by norm_num) hρ.le, Real.rpow_add (by norm_num), Real.rpow_one]
  ring

lemma S_half_eq (hρ : 0 < ρ) : P.S ω ρ / 2 = P.hf ω * ρ ^ P.p := by
  unfold S hf
  rw [Real.mul_rpow (by norm_num) hρ.le, Real.rpow_sub (by norm_num), Real.rpow_one]
  ring

lemma Valid.hf_le_Hf (hP : P.Valid) {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) : P.hf ω ≤ P.Hf ω := by
  unfold hf Hf
  have := hP.θ_pos hω hω1
  have hB : 0 < P.B := by linarith [hP.hB]
  have : (2 : ℝ) ^ (P.p - 1) ≤ 2 ^ (P.p + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  gcongr

lemma Valid.h0_pos (hP : P.Valid) : 0 < P.h0 := by
  unfold h0
  have := hP.Γmax_pos; have := hP.hξt
  have hB : 0 < P.B := by linarith [hP.hB]
  positivity

lemma Valid.h0_le_Hf (hP : P.Valid) {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) : P.h0 ≤ P.Hf ω := by
  unfold h0 Hf θ
  have hΓ := hP.Γ_pos hP.κ_pos κ_le_one hω hω1
  have hΓm := hP.Γ_le_Γmax hP.κ_pos κ_le_one hω hω1
  have hξ := hP.hξt
  have hp := hP.hp
  have hB : 0 < P.B := by linarith [hP.hB]
  have : (P.ξt * P.Γmax / 8) ^ (2 - P.p) ≤ (P.ξt * (ω / 8) * P.Γ ω) ^ (2 - P.p) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have : ω * P.Γ ω ≤ 1 * P.Γmax := mul_le_mul hω1 hΓm hΓ.le zero_le_one
    nlinarith
  gcongr

/-- Comparison of the time scales at consecutive levels. -/
lemma Valid.θ_le_of_Γ_le (hP : P.Valid) {R1 ω ω' : ℝ} (hR1 : 0 < R1) (hω' : 0 < ω')
    (hω'ω : ω' ≤ ω) (hω1 : ω ≤ 1) (hhalf : ω / 2 ≤ ω') (hΓ : P.Γ ω ≤ R1 * P.Γ ω') :
    P.θ ω' ≤ (2 * R1) ^ (P.p - 2) * P.θ ω := by
  have hω : 0 < ω := hω'.trans_le hω'ω
  have hΓ0 := hP.Γ_pos hP.κ_pos κ_le_one hω hω1
  have hΓ0' := hP.Γ_pos hP.κ_pos κ_le_one hω' (hω'ω.trans hω1)
  have hξ := hP.hξt
  have hp := hP.hp
  unfold θ
  set X := P.ξt * (ω / 8) * P.Γ ω
  set X' := P.ξt * (ω' / 8) * P.Γ ω'
  have hX : 0 < X := by positivity
  have hX' : 0 < X' := by positivity
  have hXX : X ≤ 2 * R1 * X' := by
    have : ω * P.Γ ω ≤ (2 * ω') * (R1 * P.Γ ω') := mul_le_mul (by linarith) hΓ hΓ0.le (by linarith)
    simp only [X, X']
    nlinarith
  have h1 : (2 * R1 * X') ^ (2 - P.p) ≤ X ^ (2 - P.p) :=
    Real.rpow_le_rpow_of_nonpos hX hXX (by linarith)
  have h2 : (2 * R1 * X') ^ (2 - P.p) = (2 * R1) ^ (2 - P.p) * X' ^ (2 - P.p) :=
    Real.mul_rpow (by positivity) hX'.le
  have h3 : (2 * R1) ^ (P.p - 2) * (2 * R1) ^ (2 - P.p) = 1 := by
    rw [← Real.rpow_add (by positivity)]; simp
  calc X' ^ (2 - P.p) = (2 * R1) ^ (P.p - 2) * ((2 * R1) ^ (2 - P.p) * X' ^ (2 - P.p)) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ (2 * R1) ^ (P.p - 2) * X ^ (2 - P.p) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Oscillation decay (generic form).**  Under the reduction hypotheses and a capacity
comparison `Γ(ω) ≤ R₁ Γ(ω')` (`ω/2 ≤ ω' ≤ ω`), for every sequence `a` dominating the recursion,
the oscillation of a normalised solution over `K_r(x₀) × (t₀ - h₀ r^p, t₀]` is at most
`max (a n) (8ε)` with `λ^{n+1} ρ₀ < r`, `ρ₀ = R/Λ'`. -/
theorem decay (hP : P.Valid) {Co C1 ν0 : ℝ}
    (h23L : L23L P.N P.p Co C1 P.νo) (h23U : L23U P.N P.p Co C1 P.νo)
    (h24L : L24L P.N P.p Co C1 P.δL ν0 P.c1) (h24U : L24U P.N P.p Co C1 P.δU ν0 P.c1)
    (h31 : Lemma31 P.N P.p Co C1) (hP31 : P31 P.N P.p Co C1 P.ct P.ξt P.ηP P.B P.Λ)
    {R1 : ℝ} (hR1 : 0 < R1)
    (hratio : ∀ ω ω', 0 < ω' → ω' ≤ ω → ω ≤ 1 → ω / 2 ≤ ω' → P.Γ ω ≤ R1 * P.Γ ω')
    (a : ℕ → ℝ) (ha0 : a 0 = 1) (hapos : ∀ n, 0 < a n) (ha1 : ∀ n, a n ≤ 1)
    (hstep : ∀ n, (1 - P.η (a n)) * a n ≤ a (n + 1)) (hhalf : ∀ n, a n / 2 ≤ a (n + 1))
    (hanti : ∀ n, a (n + 1) ≤ a n)
    {ν ε : ℝ} (hν : 0 < ν) (hνν0 : ν ≤ ν0) (hε : 0 < ε) (hε1 : ε < 1)
    {A : Sp P.N → ℝ → ℝ → Sp P.N → Sp P.N} (hA : StructureCond P.N P.p Co C1 A)
    {E : Set (Sp P.N)} {ta tb : ℝ} (hE : IsOpen E)
    {u : SpT P.N → ℝ} (hu : ContinuousOn u (slab E ta tb))
    (hsol : IsRegSol P.p ν ε A (openSlab E ta tb) u)
    (x0 : Sp P.N) (t0 R : ℝ) (hR : 0 < R)
    (hG : cyl x0 t0 R (P.Hf 1 * R ^ P.p) ⊆ slab E ta tb)
    (hbdd : BddOn u (cyl x0 t0 R (P.Hf 1 * R ^ P.p)))
    (hosc : osc u (cyl x0 t0 R (P.Hf 1 * R ^ P.p)) ≤ 1)
    (r : ℝ) (hr0 : 0 < r) (hr : r ≤ P.lam R1 * (R / P.Λi)) :
    ∃ n : ℕ, P.lam R1 ^ (n + 1) * (R / P.Λi) < r ∧
      osc u (cyl x0 t0 r (P.h0 * r ^ P.p)) ≤ max (a n) (8 * ε) := by
  have hΛi := hP.Λi_pos
  have hΛi1 := hP.Λi_ge_one
  have hl0 := hP.lam_pos hR1
  have hl1 : P.lam R1 < 1 := lam_lt_one
  have hp := hP.hp
  have hκ := hP.κ_pos
  set ρ0 := R / P.Λi with hρ0
  have hρ0pos : 0 < ρ0 := by positivity
  set C : ℝ → ℝ → Set (SpT P.N) := fun r h => cyl x0 t0 r h with hCdef
  have hC : ∀ ρ ρ' t t', ρ ≤ ρ' → t ≤ t' → C ρ t ⊆ C ρ' t' := fun _ _ _ _ h1 h2 => cyl_mono h1 h2
  -- the reduction in the form needed by the iteration
  have red : ∀ ρ > 0, ∀ ω, 0 < ω → ω ≤ 1 → 8 * ε < ω →
      C (P.Λi * ρ) (P.Hf ω * ρ ^ P.p) ⊆ slab E ta tb → BddOn u (C (P.Λi * ρ) (P.Hf ω * ρ ^ P.p)) →
      osc u (C (P.Λi * ρ) (P.Hf ω * ρ ^ P.p)) ≤ ω →
      osc u (C (ρ / P.Λi) (P.hf ω * ρ ^ P.p)) ≤ (1 - P.η ω) * ω := by
    intro ρ hρ ω hω hω1 hεω hsub hb ho
    have hBig : cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ) ⊆ C (P.Λi * ρ) (P.Hf ω * ρ ^ P.p) := by
      rw [twoS_eq hρ]
      apply cyl_mono _ le_rfl
      have := twoΛ_le_Λi (P := P)
      nlinarith
    have hSmall : C (ρ / P.Λi) (P.hf ω * ρ ^ P.p) ⊆ cyl x0 t0 (P.κ * ρ / 4) (P.S ω ρ / 2) := by
      rw [S_half_eq hρ]
      apply cyl_mono _ le_rfl
      have := hP.inv_Λi_le
      rw [div_eq_mul_one_div ρ, show P.κ * ρ / 4 = ρ * (P.κ / 4) by ring]
      exact mul_le_mul_of_nonneg_left this hρ.le
    have hred := P.reduction hP h23L h23U h24L h24U h31 hP31 hν hνν0 hε hε1 hA hE hu hsol hω
      hω1 hεω x0 t0 ρ hρ (hBig.trans hsub) (hb.mono hBig) ((osc_mono hb hBig).trans ho)
    have hSB : cyl x0 t0 (P.κ * ρ / 4) (P.S ω ρ / 2) ⊆ cyl x0 t0 (2 * P.Λ * ρ) (2 * P.S ω ρ) := by
      apply cyl_mono
      · nlinarith [hP.hΛ, κ_le_one (P := P)]
      · linarith [hP.S_pos hω hω1 hρ]
    exact (osc_mono ((hb.mono hBig).mono hSB) hSmall).trans hred
  -- nesting of consecutive cylinders
  have hnest : ∀ n, P.Hf (a (n + 1)) * P.lam R1 ^ P.p ≤ P.hf (a n) := by
    intro n
    have hθ := hP.θ_le_of_Γ_le hR1 (hapos (n + 1)) (hanti n) (ha1 n) (hhalf n)
      (hratio _ _ (hapos (n + 1)) (hanti n) (ha1 n) (hhalf n))
    have hθ0 := hP.θ_pos (hapos n) (ha1 n)
    have hlr := hP.lam_rpow_le hR1
    have hB : 0 < P.B := by linarith [hP.hB]
    unfold Hf hf
    have e : (2 : ℝ) ^ (P.p + 1) = 4 * 2 ^ (P.p - 1) := by
      rw [show P.p + 1 = (P.p - 1) + 2 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
    rw [e]
    have hl : 0 ≤ P.lam R1 ^ P.p := by positivity
    have h2 : 0 < (2 : ℝ) ^ (P.p - 1) * P.B := by positivity
    calc 4 * 2 ^ (P.p - 1) * P.B * P.θ (a (n + 1)) * P.lam R1 ^ P.p
        = 2 ^ (P.p - 1) * P.B * (4 * P.lam R1 ^ P.p * P.θ (a (n + 1))) := by ring
      _ ≤ 2 ^ (P.p - 1) * P.B * (4 * P.lam R1 ^ P.p * ((2 * R1) ^ (P.p - 2) * P.θ (a n))) := by
          gcongr
      _ = 2 ^ (P.p - 1) * P.B * ((4 * P.lam R1 ^ P.p * (2 * R1) ^ (P.p - 2)) * P.θ (a n)) := by
          ring
      _ ≤ 2 ^ (P.p - 1) * P.B * (1 * P.θ (a n)) := by gcongr
      _ = 2 ^ (P.p - 1) * P.B * P.θ (a n) := by ring
  -- initial cylinder
  have hinit : C (P.Λi * ρ0) (P.Hf (a 0) * ρ0 ^ P.p) ⊆ cyl x0 t0 R (P.Hf 1 * R ^ P.p) := by
    rw [ha0]
    apply cyl_mono (le_of_eq (by rw [hρ0]; field_simp))
    have h1 : ρ0 ^ P.p ≤ R ^ P.p := by
      apply Real.rpow_le_rpow hρ0pos.le _ (by linarith)
      rw [hρ0, div_le_iff₀ hΛi]; nlinarith
    have := hP.h0_le_Hf one_pos le_rfl
    have := hP.h0_pos
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  have hr1 : r ≤ ρ0 := hr.trans (by nlinarith)
  obtain ⟨n, hn1, hn2, hosc'⟩ := osc_small_cylinder C u (slab E ta tb) P.p P.Λi (P.lam R1)
    P.Hf P.hf P.η (8 * ε) a ρ0 hC (by linarith) hΛi1 hl0 hl1 hP.Λi_mul_lam_le
    (fun ω hω hω1 => hP.hf_le_Hf hω hω1) red hapos ha1 hstep hnest P.h0 hP.h0_pos.le
    (fun ω hω hω1 => hP.h0_le_Hf hω hω1) hρ0pos (hinit.trans hG) (hbdd.mono hinit)
    ((osc_mono hbdd hinit).trans (by rw [ha0]; exact hosc)) r hr0 hr1
  exact ⟨n, hn1, hosc'⟩

end RedParams

end StefanModulus
