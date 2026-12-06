/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Cited
import StefanModulus.Basic.SolutionLemmas
import StefanModulus.Basic.Osc

/-!
# Constants of the reduction of oscillation (Section 4)

We collect the constants entering Sections 4.1–4.4:

* from Lemma 2.3: `ν_o`; from Lemma 2.4: `δ_L, δ_U` (lower/upper versions) and `c₁`;
* from Proposition 3.1: `c̃, ξ̃, η_P, B, Λ`;

and define the derived quantities (all depending on the oscillation level `ω`):

* `κ = min 1 (B (ξ̃ Γ_max)^{2-p} / (2δ))`, a radius factor making the waiting time of Lemma 2.4
  short compared with the intrinsic time scale of Proposition 3.1 (`Γ_max = cap_p(K̄_{c̃}, K_3)`);
* `α(ω) = c₁ κ^N (ω/8)^{(N+2p)/p}`, the measure threshold of the alternative;
* `Γ(ω) = cap_p(K̄_{c̃ α(ω)²}, K_3)`;
* `θ(ω) = (ξ̃ (ω/8) Γ(ω))^{2-p}` and `S(ω, ρ) = B θ(ω) (2ρ)^p`, the intrinsic time scale;
* `ξ'(ω) = min(1/32, κ₂ Γ(ω))`, the level of Lemma 2.3 in the first alternative;
* `η(ω) = min(ξ'(ω)/2, η_P Γ(ω)/8)`, the reduction factor.

The main estimates proven here are the two time comparisons of the first alternative: the waiting
time of Lemma 2.4 is at most `S/2` (`waitL_le`, `waitU_le`), and `2S` is at most the time span
allowed by Lemma 2.3 at level `ξ'` (`twoS_le_lemma23`).
-/

namespace StefanModulus

open MeasureTheory Set Real

/-- Primitive constants of the reduction of oscillation. -/
structure RedParams where
  N : ℕ
  p : ℝ
  νo : ℝ
  δL : ℝ
  δU : ℝ
  c1 : ℝ
  ct : ℝ
  ξt : ℝ
  ηP : ℝ
  B : ℝ
  Λ : ℝ

namespace RedParams

variable (P : RedParams)

/-- Admissibility of the constants. -/
structure Valid : Prop where
  hp : 2 < P.p
  hνo : 0 < P.νo
  hδL : 0 < P.δL
  hδU : 0 < P.δU
  hc1 : 0 < P.c1
  hc1' : P.c1 < 1
  hct : 0 < P.ct
  hct' : P.ct < 1
  hξt : 0 < P.ξt
  hηP : 0 < P.ηP
  hB : 1 ≤ P.B
  hΛ : 1 ≤ P.Λ
  hΓ : ∀ α : ℝ, 0 < α → α < 1 → 0 < capGamma (N := P.N) P.p P.ct α

/-- `δ = max(δ_L, δ_U)`. -/
noncomputable def δ : ℝ := max P.δL P.δU

/-- `Γ_max = cap_p(K̄_{c̃}, K_3)`. -/
noncomputable def Γmax : ℝ := capacity P.p (closedCube (0 : Sp P.N) P.ct) (cube 0 3)

/-- The radius factor `κ`. -/
noncomputable def κ : ℝ := min 1 (P.B * (P.ξt * P.Γmax) ^ (2 - P.p) / (2 * P.δ))

/-- The measure threshold `α(ω) = c₁ κ^N (ω/8)^{(N+2p)/p}`. -/
noncomputable def α (ω : ℝ) : ℝ :=
  P.c1 * P.κ ^ P.N * (1 / 8 * ω) ^ (((P.N : ℝ) + 2 * P.p) / P.p)

/-- The capacity `Γ(ω) = cap_p(K̄_{c̃α(ω)²}, K_3)`. -/
noncomputable def Γ (ω : ℝ) : ℝ := capGamma (N := P.N) P.p P.ct (P.α ω)

/-- The intrinsic time scale factor `θ(ω) = (ξ̃ (ω/8) Γ(ω))^{2-p}`. -/
noncomputable def θ (ω : ℝ) : ℝ := (P.ξt * (ω / 8) * P.Γ ω) ^ (2 - P.p)

/-- The time length `S(ω, ρ) = B θ(ω) (2ρ)^p`. -/
noncomputable def S (ω ρ : ℝ) : ℝ := P.B * P.θ ω * (2 * ρ) ^ P.p

/-- `K₀ = 2B 4^p / (ν_o κ^p)`. -/
noncomputable def K0 : ℝ := 2 * P.B * 4 ^ P.p / (P.νo * P.κ ^ P.p)

/-- `κ₂ = K₀^{-1/(p-2)} ξ̃ / 8`. -/
noncomputable def κ2 : ℝ := P.K0 ^ (-1 / (P.p - 2)) * P.ξt / 8

/-- The level `ξ'(ω) = min(1/32, κ₂ Γ(ω))` used with Lemma 2.3. -/
noncomputable def ξ' (ω : ℝ) : ℝ := min (1 / 32) (P.κ2 * P.Γ ω)

/-- The reduction factor `η(ω) = min(ξ'(ω)/2, η_P Γ(ω)/8)`. -/
noncomputable def η (ω : ℝ) : ℝ := min (P.ξ' ω / 2) (P.ηP * P.Γ ω / 8)

variable {P}

lemma Valid.δ_pos (hP : P.Valid) : 0 < P.δ := lt_max_of_lt_left hP.hδL
lemma δL_le_δ : P.δL ≤ P.δ := le_max_left _ _
lemma δU_le_δ : P.δU ≤ P.δ := le_max_right _ _

lemma Valid.α_pos (hP : P.Valid) (hκ : 0 < P.κ) {ω : ℝ} (hω : 0 < ω) : 0 < P.α ω := by
  unfold α
  have := hP.hc1
  positivity

lemma Valid.α_lt_one (hP : P.Valid) (hκ : 0 < P.κ) (hκ1 : P.κ ≤ 1) {ω : ℝ} (hω : 0 < ω)
    (hω1 : ω ≤ 1) : P.α ω < 1 := by
  unfold α
  have hp := hP.hp
  have h1 : P.κ ^ P.N ≤ 1 := pow_le_one₀ hκ.le hκ1
  have hq : 0 < ((P.N : ℝ) + 2 * P.p) / P.p := by positivity
  have h2 : (1 / 8 * ω) ^ (((P.N : ℝ) + 2 * P.p) / P.p) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by linarith) hq.le
  have h3 : 0 ≤ (1 / 8 * ω) ^ (((P.N : ℝ) + 2 * P.p) / P.p) := by positivity
  have h4 : 0 ≤ P.κ ^ P.N := by positivity
  calc P.c1 * P.κ ^ P.N * (1 / 8 * ω) ^ (((P.N : ℝ) + 2 * P.p) / P.p)
      ≤ P.c1 * 1 * 1 := by have := hP.hc1; gcongr
    _ < 1 := by have := hP.hc1'; linarith

lemma Valid.Γ_pos (hP : P.Valid) (hκ : 0 < P.κ) (hκ1 : P.κ ≤ 1) {ω : ℝ} (hω : 0 < ω)
    (hω1 : ω ≤ 1) : 0 < P.Γ ω :=
  hP.hΓ _ (hP.α_pos hκ hω) (hP.α_lt_one hκ hκ1 hω hω1)

lemma Valid.Γ_le_Γmax (hP : P.Valid) (hκ : 0 < P.κ) (hκ1 : P.κ ≤ 1) {ω : ℝ} (hω : 0 < ω)
    (hω1 : ω ≤ 1) : P.Γ ω ≤ P.Γmax := by
  unfold Γ capGamma Γmax
  have ha0 := hP.α_pos hκ hω
  have ha1 := hP.α_lt_one hκ hκ1 hω hω1
  apply capacity_closedCube_mono P.p hP.hct _ (by linarith [hP.hct'])
  have : P.α ω ^ 2 ≤ 1 := by nlinarith
  nlinarith [hP.hct]

/-- `Γ_max > 0` (as `Γ(1) > 0`), assuming `κ ∈ (0,1]`. -/
lemma Valid.Γmax_pos_aux (hP : P.Valid) (hκ : 0 < P.κ) (hκ1 : P.κ ≤ 1) : 0 < P.Γmax :=
  (hP.Γ_pos hκ hκ1 one_pos le_rfl).trans_le (hP.Γ_le_Γmax hκ hκ1 one_pos le_rfl)

lemma κ_le_one : P.κ ≤ 1 := min_le_left _ _

/-- `Γ_max > 0`, unconditionally on `κ`. -/
lemma Valid.Γmax_pos (hP : P.Valid) : 0 < P.Γmax := by
  -- use the auxiliary positive radius factor `1`
  unfold Γmax
  have h := hP.hΓ (P.c1 * (1 / 8) ^ (((P.N : ℝ) + 2 * P.p) / P.p))
    (by have := hP.hc1; positivity)
    (by
      have hq : 0 < ((P.N : ℝ) + 2 * P.p) / P.p := by have := hP.hp; positivity
      have h2 : (1 / 8 : ℝ) ^ (((P.N : ℝ) + 2 * P.p) / P.p) ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) hq.le
      have := hP.hc1'
      have : 0 ≤ (1 / 8 : ℝ) ^ (((P.N : ℝ) + 2 * P.p) / P.p) := by positivity
      nlinarith [hP.hc1])
  refine h.trans_le ?_
  unfold capGamma
  apply capacity_closedCube_mono P.p hP.hct _ (by linarith [hP.hct'])
  set a := P.c1 * (1 / 8 : ℝ) ^ (((P.N : ℝ) + 2 * P.p) / P.p)
  have ha0 : 0 < a := by have := hP.hc1; positivity
  have ha1 : a ≤ 1 := by
    have hq : 0 < ((P.N : ℝ) + 2 * P.p) / P.p := by have := hP.hp; positivity
    have h2 : (1 / 8 : ℝ) ^ (((P.N : ℝ) + 2 * P.p) / P.p) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) hq.le
    have : 0 ≤ (1 / 8 : ℝ) ^ (((P.N : ℝ) + 2 * P.p) / P.p) := by positivity
    nlinarith [hP.hc1, hP.hc1']
  have : a ^ 2 ≤ 1 := by nlinarith
  nlinarith [hP.hct]

lemma Valid.κ_pos (hP : P.Valid) : 0 < P.κ := by
  unfold κ
  have h1 := hP.Γmax_pos
  have h2 := hP.δ_pos
  have h3 := hP.hξt
  have h4 : 0 < P.B := by linarith [hP.hB]
  apply lt_min one_pos
  positivity

lemma Valid.θ_pos (hP : P.Valid) {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) : 0 < P.θ ω := by
  unfold θ
  have := hP.Γ_pos hP.κ_pos κ_le_one hω hω1
  have := hP.hξt
  positivity

lemma Valid.S_pos (hP : P.Valid) {ω ρ : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) (hρ : 0 < ρ) :
    0 < P.S ω ρ := by
  unfold S
  have := hP.θ_pos hω hω1
  have : 0 < P.B := by linarith [hP.hB]
  positivity

/-- Splitting `θ(ω) (2ρ)^p = (ω/8)^{2-p} (ξ̃Γ)^{2-p} 2^p ρ^p`. -/
lemma θ_mul_eq {ω ρ : ℝ} (hω : 0 < ω) (hρ : 0 < ρ) (hξ : 0 < P.ξt) (hΓ : 0 < P.Γ ω) :
    P.θ ω * (2 * ρ) ^ P.p =
      (1 / 8 * ω) ^ (2 - P.p) * (P.ξt * P.Γ ω) ^ (2 - P.p) * 2 ^ P.p * ρ ^ P.p := by
  unfold θ
  have e : P.ξt * (ω / 8) * P.Γ ω = (1 / 8 * ω) * (P.ξt * P.Γ ω) := by ring
  rw [e, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hρ.le]
  ring

/-- **Waiting time of Lemma 2.4 (lower version)** is at most `S/2`. -/
lemma Valid.waitL_le (hP : P.Valid) {ω ρ : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) (hρ : 0 < ρ) :
    P.δL * (1 / 8 * ω) ^ (2 - P.p) * (P.κ * ρ) ^ P.p ≤ P.S ω ρ / 2 := by
  have hκ := hP.κ_pos
  have hΓ := hP.Γ_pos hκ κ_le_one hω hω1
  have hΓm := hP.Γ_le_Γmax hκ κ_le_one hω hω1
  have hξ := hP.hξt
  have hp := hP.hp
  have hδ := hP.δ_pos
  have hB : 0 < P.B := by linarith [hP.hB]
  unfold S
  rw [mul_assoc P.B, θ_mul_eq hω hρ hξ hΓ, Real.mul_rpow hκ.le hρ.le]
  -- reduce to `δ_L κ^p ≤ B (ξ̃Γ)^{2-p} 2^p / 2`
  have hκp : P.κ ^ P.p ≤ P.κ := Real.rpow_le_self_of_le_one hκ.le κ_le_one (by linarith)
  have hκX : P.κ ≤ P.B * (P.ξt * P.Γmax) ^ (2 - P.p) / (2 * P.δ) := min_le_right _ _
  have hmono : (P.ξt * P.Γmax) ^ (2 - P.p) ≤ (P.ξt * P.Γ ω) ^ (2 - P.p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
  have h2p : (1 : ℝ) ≤ 2 ^ P.p := Real.one_le_rpow (by norm_num) (by linarith)
  have key : P.δL * P.κ ^ P.p ≤ P.B * (P.ξt * P.Γ ω) ^ (2 - P.p) * 2 ^ P.p / 2 := by
    calc P.δL * P.κ ^ P.p ≤ P.δ * P.κ := by
          apply mul_le_mul δL_le_δ hκp (by positivity) hδ.le
      _ ≤ P.δ * (P.B * (P.ξt * P.Γmax) ^ (2 - P.p) / (2 * P.δ)) :=
          mul_le_mul_of_nonneg_left hκX hδ.le
      _ = P.B * (P.ξt * P.Γmax) ^ (2 - P.p) / 2 := by field_simp
      _ ≤ P.B * (P.ξt * P.Γ ω) ^ (2 - P.p) / 2 := by gcongr
      _ ≤ P.B * (P.ξt * P.Γ ω) ^ (2 - P.p) * 2 ^ P.p / 2 := by
          have : 0 ≤ P.B * (P.ξt * P.Γ ω) ^ (2 - P.p) := by positivity
          nlinarith
  have hw : 0 ≤ (1 / 8 * ω) ^ (2 - P.p) * ρ ^ P.p := by positivity
  calc P.δL * (1 / 8 * ω) ^ (2 - P.p) * (P.κ ^ P.p * ρ ^ P.p)
      = (P.δL * P.κ ^ P.p) * ((1 / 8 * ω) ^ (2 - P.p) * ρ ^ P.p) := by ring
    _ ≤ (P.B * (P.ξt * P.Γ ω) ^ (2 - P.p) * 2 ^ P.p / 2) *
          ((1 / 8 * ω) ^ (2 - P.p) * ρ ^ P.p) := mul_le_mul_of_nonneg_right key hw
    _ = P.B * ((1 / 8 * ω) ^ (2 - P.p) * (P.ξt * P.Γ ω) ^ (2 - P.p) * 2 ^ P.p * ρ ^ P.p) / 2 := by
          ring

/-- **Waiting time of Lemma 2.4 (upper version)** is at most `S/2`. -/
lemma Valid.waitU_le (hP : P.Valid) {ω ρ : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) (hρ : 0 < ρ) :
    P.δU * (1 / 8 * ω) ^ (2 - P.p) * (P.κ * ρ) ^ P.p ≤ P.S ω ρ / 2 := by
  have hκ := hP.κ_pos
  have h := hP.waitL_le hω hω1 hρ
  -- same proof with `δ_U ≤ δ`: compare via `δ`
  have hκ := hP.κ_pos
  have hΓ := hP.Γ_pos hκ κ_le_one hω hω1
  have hΓm := hP.Γ_le_Γmax hκ κ_le_one hω hω1
  have hξ := hP.hξt
  have hp := hP.hp
  have hδ := hP.δ_pos
  have hB : 0 < P.B := by linarith [hP.hB]
  unfold S
  rw [mul_assoc P.B, θ_mul_eq hω hρ hξ hΓ, Real.mul_rpow hκ.le hρ.le]
  have hκp : P.κ ^ P.p ≤ P.κ := Real.rpow_le_self_of_le_one hκ.le κ_le_one (by linarith)
  have hκX : P.κ ≤ P.B * (P.ξt * P.Γmax) ^ (2 - P.p) / (2 * P.δ) := min_le_right _ _
  have hmono : (P.ξt * P.Γmax) ^ (2 - P.p) ≤ (P.ξt * P.Γ ω) ^ (2 - P.p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
  have h2p : (1 : ℝ) ≤ 2 ^ P.p := Real.one_le_rpow (by norm_num) (by linarith)
  have key : P.δU * P.κ ^ P.p ≤ P.B * (P.ξt * P.Γ ω) ^ (2 - P.p) * 2 ^ P.p / 2 := by
    calc P.δU * P.κ ^ P.p ≤ P.δ * P.κ := by
          apply mul_le_mul δU_le_δ hκp (by positivity) hδ.le
      _ ≤ P.δ * (P.B * (P.ξt * P.Γmax) ^ (2 - P.p) / (2 * P.δ)) :=
          mul_le_mul_of_nonneg_left hκX hδ.le
      _ = P.B * (P.ξt * P.Γmax) ^ (2 - P.p) / 2 := by field_simp
      _ ≤ P.B * (P.ξt * P.Γ ω) ^ (2 - P.p) / 2 := by gcongr
      _ ≤ P.B * (P.ξt * P.Γ ω) ^ (2 - P.p) * 2 ^ P.p / 2 := by
          have : 0 ≤ P.B * (P.ξt * P.Γ ω) ^ (2 - P.p) := by positivity
          nlinarith
  have hw : 0 ≤ (1 / 8 * ω) ^ (2 - P.p) * ρ ^ P.p := by positivity
  calc P.δU * (1 / 8 * ω) ^ (2 - P.p) * (P.κ ^ P.p * ρ ^ P.p)
      = (P.δU * P.κ ^ P.p) * ((1 / 8 * ω) ^ (2 - P.p) * ρ ^ P.p) := by ring
    _ ≤ (P.B * (P.ξt * P.Γ ω) ^ (2 - P.p) * 2 ^ P.p / 2) *
          ((1 / 8 * ω) ^ (2 - P.p) * ρ ^ P.p) := mul_le_mul_of_nonneg_right key hw
    _ = P.B * ((1 / 8 * ω) ^ (2 - P.p) * (P.ξt * P.Γ ω) ^ (2 - P.p) * 2 ^ P.p * ρ ^ P.p) / 2 := by
          ring

lemma Valid.K0_pos (hP : P.Valid) : 0 < P.K0 := by
  unfold K0
  have := hP.κ_pos; have := hP.hνo
  have : 0 < P.B := by linarith [hP.hB]
  positivity

lemma Valid.κ2_pos (hP : P.Valid) : 0 < P.κ2 := by
  unfold κ2
  have := hP.K0_pos; have := hP.hξt
  positivity

lemma Valid.ξ'_pos (hP : P.Valid) {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) : 0 < P.ξ' ω := by
  unfold ξ'
  have := hP.κ2_pos
  have := hP.Γ_pos hP.κ_pos κ_le_one hω hω1
  apply lt_min (by norm_num); positivity

lemma ξ'_le : P.ξ' ω ≤ 1 / 32 := min_le_left _ _

/-- `(κ₂ Γ)^{2-p} = K₀ (ξ̃Γ/8)^{2-p}`. -/
lemma Valid.κ2Γ_rpow (hP : P.Valid) {Γ : ℝ} (hΓ : 0 < Γ) :
    (P.κ2 * Γ) ^ (2 - P.p) = P.K0 * (P.ξt * Γ / 8) ^ (2 - P.p) := by
  have hK := hP.K0_pos
  have hξ := hP.hξt
  have hp := hP.hp
  unfold κ2
  have e : P.K0 ^ (-1 / (P.p - 2)) * P.ξt / 8 * Γ = P.K0 ^ (-1 / (P.p - 2)) * (P.ξt * Γ / 8) := by
    ring
  rw [e, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hK.le]
  have : -1 / (P.p - 2) * (2 - P.p) = 1 := by
    field_simp; ring
  rw [this, Real.rpow_one]

/-- **Time span of Lemma 2.3 at level `ξ'`**: `2S ≤ ν_o (ξ'ω)^{2-p} (κρ/2)^p`. -/
lemma Valid.twoS_le_lemma23 (hP : P.Valid) {ω ρ : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) (hρ : 0 < ρ) :
    2 * P.S ω ρ ≤ P.νo * (P.ξ' ω * ω) ^ (2 - P.p) * (P.κ * ρ / 2) ^ P.p := by
  have hκ := hP.κ_pos
  have hΓ := hP.Γ_pos hκ κ_le_one hω hω1
  have hξ := hP.hξt
  have hp := hP.hp
  have hνo := hP.hνo
  have hK := hP.K0_pos
  have hB : 0 < P.B := by linarith [hP.hB]
  have hξ'0 := hP.ξ'_pos hω hω1
  -- `ξ'^{2-p} ≥ (κ₂Γ)^{2-p} = K₀ (ξ̃Γ/8)^{2-p}`
  have hξ'pow : P.K0 * (P.ξt * P.Γ ω / 8) ^ (2 - P.p) ≤ (P.ξ' ω) ^ (2 - P.p) := by
    rw [← hP.κ2Γ_rpow hΓ]
    exact Real.rpow_le_rpow_of_nonpos hξ'0 (min_le_right _ _) (by linarith)
  unfold S θ
  rw [Real.mul_rpow hξ'0.le hω.le]
  have e1 : P.ξt * (ω / 8) * P.Γ ω = (P.ξt * P.Γ ω / 8) * ω := by ring
  rw [e1, Real.mul_rpow (by positivity) hω.le]
  have e2 : (P.κ * ρ / 2) ^ P.p = P.κ ^ P.p * ρ ^ P.p / 2 ^ P.p := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hκ.le hρ.le]
  have e3 : (2 * ρ) ^ P.p = 2 ^ P.p * ρ ^ P.p := Real.mul_rpow (by norm_num) hρ.le
  rw [e2, e3]
  have e4 : (4 : ℝ) ^ P.p = 2 ^ P.p * 2 ^ P.p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h2p : 0 < (2 : ℝ) ^ P.p := by positivity
  have hκp : 0 < P.κ ^ P.p := by positivity
  set X := (P.ξt * P.Γ ω / 8) ^ (2 - P.p)
  set W := ω ^ (2 - P.p)
  set R := ρ ^ P.p
  have hX : 0 < X := by positivity
  have hW : 0 < W := by positivity
  have hR : 0 < R := by positivity
  -- LHS = 2 B X W 2^p R ; RHS ≥ ν_o K₀ X W κ^p R / 2^p = 2 B 2^p X W R
  have hK0 : P.νo * P.K0 * P.κ ^ P.p / 2 ^ P.p = 2 * P.B * 2 ^ P.p := by
    unfold K0; rw [e4]; field_simp
  calc 2 * (P.B * (X * W) * (2 ^ P.p * R))
      = (P.νo * P.K0 * P.κ ^ P.p / 2 ^ P.p) * X * W * R := by rw [hK0]; ring
    _ = P.νo * (P.K0 * X) * W * (P.κ ^ P.p * R / 2 ^ P.p) := by ring
    _ ≤ P.νo * (P.ξ' ω) ^ (2 - P.p) * W * (P.κ ^ P.p * R / 2 ^ P.p) := by gcongr
    _ = P.νo * ((P.ξ' ω) ^ (2 - P.p) * W) * (P.κ ^ P.p * R / 2 ^ P.p) := by ring

lemma Valid.η_pos (hP : P.Valid) {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) : 0 < P.η ω := by
  unfold η
  have := hP.ξ'_pos hω hω1
  have := hP.Γ_pos hP.κ_pos κ_le_one hω hω1
  have := hP.hηP
  apply lt_min <;> positivity

lemma η_le_ξ' : P.η ω ≤ P.ξ' ω / 2 := min_le_left _ _
lemma η_le_ηP : P.η ω ≤ P.ηP * P.Γ ω / 8 := min_le_right _ _

lemma η_le : P.η ω ≤ 1 / 64 := by
  have := η_le_ξ' (P := P) (ω := ω)
  have := ξ'_le (P := P) (ω := ω)
  linarith

/-- The constant `η* = min(κ₂/2, η_P/8, 1/(64 Γ_max))` with `η(ω) ≥ η* Γ(ω)`. -/
noncomputable def ηstar : ℝ := min (min (P.κ2 / 2) (P.ηP / 8)) (1 / (64 * P.Γmax))

lemma Valid.ηstar_pos (hP : P.Valid) : 0 < P.ηstar := by
  unfold ηstar
  have := hP.κ2_pos; have := hP.hηP; have := hP.Γmax_pos
  apply lt_min (lt_min (by positivity) (by positivity)); positivity

lemma Valid.ηstar_mul_le_η (hP : P.Valid) {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) :
    P.ηstar * P.Γ ω ≤ P.η ω := by
  have hΓ := hP.Γ_pos hP.κ_pos κ_le_one hω hω1
  have hΓm := hP.Γ_le_Γmax hP.κ_pos κ_le_one hω hω1
  have hm := hP.Γmax_pos
  unfold η ξ'
  have h1 : P.ηstar ≤ P.κ2 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : P.ηstar ≤ P.ηP / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : P.ηstar ≤ 1 / (64 * P.Γmax) := min_le_right _ _
  apply le_min
  · apply le_div_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
    apply le_min
    · -- `η* Γ ≤ 1/64 · Γ/Γmax ≤ 1/64`
      have : P.ηstar * P.Γ ω ≤ 1 / (64 * P.Γmax) * P.Γ ω :=
        mul_le_mul_of_nonneg_right h3 hΓ.le
      have h4 : 1 / (64 * P.Γmax) * P.Γ ω ≤ 1 / 64 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · have : P.ηstar * P.Γ ω ≤ P.κ2 / 2 * P.Γ ω := mul_le_mul_of_nonneg_right h1 hΓ.le
      linarith
  · have : P.ηstar * P.Γ ω ≤ P.ηP / 8 * P.Γ ω := mul_le_mul_of_nonneg_right h2 hΓ.le
    linarith

end RedParams

end StefanModulus
