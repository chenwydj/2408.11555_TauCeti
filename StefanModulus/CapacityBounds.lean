/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Cited
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Appendix A: the capacity estimates (A.4) from the capacity of annuli (A.2)

The paper quotes from Heinonen–Kilpeläinen–Martio [15, §2.11] the explicit capacity of a closed
ball in a concentric open ball (A.2):

* `cap_p(B̄_r, B_R) = wN_{N-1} (|N-p|/(p-1))^{p-1} |R^{(p-N)/(p-1)} - r^{(p-N)/(p-1)}|^{1-p}`,
  `p ≠ N`;
* `cap_N(B̄_r, B_R) = wN_{N-1} (ln(R/r))^{1-N}`,

where `wN_{N-1} > 0` is the area of the unit sphere.  We state this as the hypothesis
`CapBallFormula` (with an unspecified positive constant `wN`) and derive "with little effort", as
the paper does, the estimates (A.4) for cubes used in Section 4:

* `CapLowerSuper`: `cap_p(K̄_δ, K_3) ≥ b₁ > 0` for `p > N`;
* `CapLowerCritical`, `CapUpperCritical`: `cap_N(K̄_δ, K_3) ≈ |ln δ|^{-(N-1)}`.

The comparison between cubes and Euclidean balls uses `|x|_∞ ≤ |x| ≤ N |x|_∞` and the
monotonicity of the capacity.
-/

namespace StefanModulus

open MeasureTheory Set Real Metric
open scoped ContDiff

variable {N : ℕ}

/-- The open Euclidean ball `B_R` centred at the origin. -/
def eball (R : ℝ) : Set (Sp N) := {x | enorm x < R}

/-- The closed Euclidean ball `B̄_r` centred at the origin. -/
def ecball (r : ℝ) : Set (Sp N) := {x | enorm x ≤ r}

/-- **(A.2)**, quoted from Heinonen–Kilpeläinen–Martio [15, §2.11]: the capacity of a closed ball
in a concentric open ball (the positive constant is the area of the unit sphere). -/
def CapBallFormula (N : ℕ) (p : ℝ) : Prop :=
  ∃ wN : ℝ, 0 < wN ∧ ∀ r R : ℝ, 0 < r → r < R →
    capacity p (ecball (N := N) r) (eball R) =
      if p = N then wN * (Real.log (R / r)) ^ (1 - (N : ℝ))
      else wN * (|(N : ℝ) - p| / (p - 1)) ^ (p - 1) *
        |R ^ ((p - N) / (p - 1)) - r ^ ((p - N) / (p - 1))| ^ (1 - p)

lemma enorm_le_mul_norm (hN : 1 ≤ N) (x : Sp N) : enorm x ≤ N * ‖x‖ := by
  unfold enorm
  rw [Real.sqrt_le_left (by positivity)]
  unfold dot
  have h : ∀ i, x i * x i ≤ ‖x‖ ^ 2 := by
    intro i
    have := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (x i), sq_abs (x i)]
  calc ∑ i, x i * x i ≤ ∑ _i : Fin N, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = N * ‖x‖ ^ 2 := by simp
    _ ≤ (N * ‖x‖) ^ 2 := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith [norm_nonneg x, sq_nonneg ‖x‖]

lemma ecball_subset_closedCube (r : ℝ) : ecball (N := N) r ⊆ closedCube 0 r := by
  intro x hx
  simp only [closedCube, mem_closedBall, dist_zero_right]
  exact (norm_le_enorm x).trans hx

lemma closedCube_subset_ecball (hN : 1 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    closedCube (0 : Sp N) r ⊆ ecball (N * r) := by
  intro x hx
  simp only [closedCube, mem_closedBall, dist_zero_right] at hx
  exact (enorm_le_mul_norm hN x).trans (mul_le_mul_of_nonneg_left hx (by positivity))

lemma eball_subset_cube (R : ℝ) : eball (N := N) R ⊆ cube 0 R := by
  intro x hx
  simp only [cube, mem_ball, dist_zero_right]
  exact (norm_le_enorm x).trans_lt hx

lemma cube_subset_eball (hN : 1 ≤ N) {R : ℝ} (hR : 0 < R) : cube (0 : Sp N) R ⊆ eball (N * R) := by
  intro x hx
  simp only [cube, mem_ball, dist_zero_right] at hx
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact (enorm_le_mul_norm hN x).trans_lt (mul_lt_mul_of_pos_left hx (by positivity))

lemma contDiff_dot_self : ContDiff ℝ ∞ (fun x : Sp N => dot x x) := by
  unfold dot
  apply ContDiff.sum
  intro i _
  have h : ContDiff ℝ ∞ fun x : Sp N => x i := contDiff_pi.mp contDiff_id i
  exact h.mul h

/-- Admissible functions exist for a closed Euclidean ball in a larger open Euclidean ball. -/
lemma capAdmissible_ecball_nonempty {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    (capAdmissible (ecball (N := N) r) (eball R)).Nonempty := by
  set R' := (r + R) / 2 with hR'
  have hrR' : r < R' := by rw [hR']; linarith
  have hR'R : R' < R := by rw [hR']; linarith
  let f : ContDiffBump (0 : ℝ) := ⟨r ^ 2, R' ^ 2, by positivity, by nlinarith⟩
  set φ : Sp N → ℝ := fun x => f (dot x x) with hφ
  have hsupp : tsupport φ ⊆ ecball R' := by
    apply closure_minimal _ (isClosed_le (Real.continuous_sqrt.comp
      (contDiff_dot_self.continuous)) continuous_const)
    intro x hx
    by_contra hcon
    simp only [ecball, mem_ofPred_eq, not_le] at hcon
    apply hx
    simp only [hφ]
    apply f.zero_of_le_dist
    simp only [Real.dist_eq, sub_zero]
    have hd := dot_self_nonneg x
    rw [abs_of_nonneg hd]
    have : R' ^ 2 ≤ enorm x ^ 2 := pow_le_pow_left₀ (by linarith) hcon.le 2
    unfold enorm at this
    rwa [Real.sq_sqrt hd] at this
  refine ⟨φ, f.contDiff.comp contDiff_dot_self, ?_, ?_, ?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : Sp N) R')
    intro x hx
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have := hsupp hxs
    simp only [ecball, mem_ofPred_eq] at this
    linarith [norm_le_enorm x]
  · exact hsupp.trans fun x hx => by simp only [ecball, eball, mem_ofPred_eq] at hx ⊢; linarith
  · intro x hx
    simp only [hφ]
    rw [f.one_of_mem_closedBall]
    simp only [mem_closedBall, Real.dist_eq, sub_zero]
    have hd := dot_self_nonneg x
    rw [abs_of_nonneg hd]
    simp only [ecball, mem_ofPred_eq] at hx
    have h1 : enorm x ^ 2 ≤ r ^ 2 := by nlinarith [enorm_nonneg x]
    unfold enorm at h1
    rwa [Real.sq_sqrt hd] at h1

/-- **(A.4) for `p > N`** from (A.2). -/
theorem capLowerSuper_of_capBall (hN : 1 ≤ N) {p : ℝ} (hpN : (N : ℝ) < p)
    (h : CapBallFormula N p) : CapLowerSuper N p := by
  obtain ⟨wN, hwN, hform⟩ := h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp1 : 1 < p := by linarith
  set a := (p - N) / (p - 1) with ha
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  set R := 3 * (N : ℝ) with hR
  have hR0 : 0 < R := by positivity
  refine ⟨wN * (|(N : ℝ) - p| / (p - 1)) ^ (p - 1) * (R ^ a) ^ (1 - p), by
    have : 0 < |(N : ℝ) - p| := abs_pos.mpr (by linarith)
    positivity, ?_⟩
  intro δ hδ0 hδ1
  have hδR : δ < R := by linarith
  have hcmp : capacity p (ecball (N := N) δ) (eball R) ≤
      capacity p (closedCube (0 : Sp N) δ) (cube 0 3) :=
    capacity_mono (capAdmissible_closedCube_nonempty 0 hδ0 (by linarith))
      (ecball_subset_closedCube δ) (by
        have := cube_subset_eball (N := N) hN (show (0:ℝ) < 3 by norm_num)
        rwa [show (N : ℝ) * 3 = R by rw [hR]; ring] at this)
  refine le_trans ?_ hcmp
  rw [hform δ R hδ0 hδR, if_neg (by intro h'; linarith)]
  have hRa : 0 < R ^ a := by positivity
  have hδa : 0 < δ ^ a := by positivity
  have hlt : δ ^ a < R ^ a := Real.rpow_lt_rpow hδ0.le hδR ha0
  rw [abs_of_pos (by linarith : 0 < R ^ a - δ ^ a)]
  apply mul_le_mul_of_nonneg_left _ (by have : 0 ≤ |(N : ℝ) - p| := abs_nonneg _; positivity)
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

/-- `log(3N/δ) ≤ C |log δ|` for `δ ≤ 1/2`, `C = 1 + log(3N)/log 2`. -/
lemma log_ratio_le (hN : 1 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    Real.log (3 * N / δ) ≤ (1 + Real.log (3 * N) / Real.log 2) * |Real.log δ| := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlδ : Real.log δ ≤ -Real.log 2 := by
    have := Real.log_le_log hδ0 hδ1
    rwa [one_div, Real.log_inv] at this
  have habs : |Real.log δ| = -Real.log δ := abs_of_neg (by linarith)
  have h3N : 0 ≤ Real.log (3 * N) := Real.log_nonneg (by linarith)
  rw [Real.log_div (by positivity) hδ0.ne', habs]
  have : Real.log (3 * N) ≤ Real.log (3 * N) / Real.log 2 * (-Real.log δ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    nlinarith
  nlinarith

/-- **(A.4), `p = N`, lower bound** from (A.2). -/
theorem capLowerCritical_of_capBall (hN : 2 ≤ N) (h : CapBallFormula N N) : CapLowerCritical N := by
  obtain ⟨wN, hwN, hform⟩ := h
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set C := 1 + Real.log (3 * N) / Real.log 2 with hC
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC1 : 1 ≤ C := by
    have : 0 ≤ Real.log (3 * N) / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) hl2.le
    linarith
  refine ⟨wN * C ^ (1 - (N : ℝ)), by positivity, ?_⟩
  intro δ hδ0 hδ1
  set R := 3 * (N : ℝ) with hR
  have hδR : δ < R := by linarith
  have hcmp : capacity N (ecball (N := N) δ) (eball R) ≤
      capacity N (closedCube (0 : Sp N) δ) (cube 0 3) :=
    capacity_mono (capAdmissible_closedCube_nonempty 0 hδ0 (by linarith))
      (ecball_subset_closedCube δ) (by
        have := cube_subset_eball (N := N) hN1 (show (0:ℝ) < 3 by norm_num)
        rwa [show (N : ℝ) * 3 = R by rw [hR]; ring] at this)
  refine le_trans ?_ hcmp
  rw [hform δ R hδ0 hδR, if_pos rfl]
  have hlog := log_ratio_le hN1 hδ0 hδ1
  have hlδ : 0 < |Real.log δ| := abs_pos.mpr (Real.log_neg hδ0 (by linarith)).ne
  have hpos : 0 < Real.log (R / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδR)
  have hpow : (C * |Real.log δ|) ^ (1 - (N : ℝ)) ≤ (Real.log (R / δ)) ^ (1 - (N : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hpos hlog (by linarith)
  rw [Real.mul_rpow (by linarith) hlδ.le] at hpow
  calc wN * C ^ (1 - (N : ℝ)) * |Real.log δ| ^ (1 - (N : ℝ))
      = wN * (C ^ (1 - (N : ℝ)) * |Real.log δ| ^ (1 - (N : ℝ))) := by ring
    _ ≤ wN * (Real.log (R / δ)) ^ (1 - (N : ℝ)) := mul_le_mul_of_nonneg_left hpow hwN.le

/-- **(A.4), `p = N`, upper bound** (the "equality" part of (A.4)) from (A.2). -/
theorem capUpperCritical_of_capBall (hN : 2 ≤ N) (h : CapBallFormula N N) : CapUpperCritical N := by
  obtain ⟨wN, hwN, hform⟩ := h
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  -- threshold `δ₁ = min (1/2) (1/N²)`: for `δ ≤ δ₁`, `log(3/(Nδ)) ≥ |log δ|/2`
  set δ1 := min (1 / 2) (1 / (N : ℝ) ^ 2) with hδ1
  have hδ1pos : 0 < δ1 := lt_min (by norm_num) (by positivity)
  set Cmax := capacity N (closedCube (0 : Sp N) (1 / 2)) (cube 0 3) with hCmax
  have hCmax0 : 0 ≤ Cmax := capacity_nonneg _ _ _
  set L1 := |Real.log δ1| with hL1
  have hL1pos : 0 < L1 := abs_pos.mpr (Real.log_neg hδ1pos (by
    have : δ1 ≤ 1 / 2 := min_le_left _ _; linarith)).ne
  refine ⟨max (wN * 2 ^ ((N : ℝ) - 1)) (Cmax * L1 ^ ((N : ℝ) - 1) + 1), by
    apply lt_max_of_lt_left; positivity, ?_⟩
  intro δ hδ0 hδhalf
  have hlδ : 0 < |Real.log δ| := abs_pos.mpr (Real.log_neg hδ0 (by linarith)).ne
  by_cases hsmall : δ ≤ δ1
  · -- comparison with the ball `B̄_{Nδ} ⊆ B_3`
    have hδN : δ ≤ 1 / (N : ℝ) ^ 2 := hsmall.trans (min_le_right _ _)
    have hNδ : (N : ℝ) * δ < 3 := by
      have : (N : ℝ) * δ ≤ N * (1 / N ^ 2) := mul_le_mul_of_nonneg_left hδN (by positivity)
      have h2 : (N : ℝ) * (1 / N ^ 2) = 1 / N := by field_simp
      have h3 : (1 : ℝ) / N ≤ 1 := by rw [div_le_one (by positivity)]; exact hNr
      linarith
    have hNδ0 : 0 < (N : ℝ) * δ := by positivity
    have hcmp : capacity N (closedCube (0 : Sp N) δ) (cube 0 3) ≤
        capacity N (ecball (N := N) (N * δ)) (eball 3) :=
      capacity_mono (capAdmissible_ecball_nonempty hNδ0 hNδ)
        (closedCube_subset_ecball hN1 hδ0.le) (eball_subset_cube 3)
    refine hcmp.trans ?_
    rw [hform _ 3 hNδ0 hNδ, if_pos rfl]
    -- `log(3/(Nδ)) ≥ |log δ| / 2`
    have hlogδ : Real.log δ < 0 := Real.log_neg hδ0 (by linarith)
    have habs : |Real.log δ| = -Real.log δ := abs_of_neg hlogδ
    have hkey : |Real.log δ| / 2 ≤ Real.log (3 / (N * δ)) := by
      rw [Real.log_div (by norm_num) hNδ0.ne', Real.log_mul (by positivity) hδ0.ne', habs]
      have h1 : Real.log δ ≤ Real.log (1 / (N : ℝ) ^ 2) := Real.log_le_log hδ0 hδN
      rw [one_div, Real.log_inv, Real.log_pow] at h1
      have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      push_cast at h1
      linarith
    have hpow : (Real.log (3 / (N * δ))) ^ (1 - (N : ℝ)) ≤ (|Real.log δ| / 2) ^ (1 - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hkey (by linarith)
    rw [Real.div_rpow hlδ.le (by norm_num)] at hpow
    have e : (2 : ℝ) ^ (1 - (N : ℝ)) = (2 ^ ((N : ℝ) - 1))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num)]; ring_nf
    rw [e, div_inv_eq_mul] at hpow
    calc wN * Real.log (3 / (N * δ)) ^ (1 - (N : ℝ))
        ≤ wN * (|Real.log δ| ^ (1 - (N : ℝ)) * 2 ^ ((N : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hpow hwN.le
      _ = wN * 2 ^ ((N : ℝ) - 1) * |Real.log δ| ^ (1 - (N : ℝ)) := by ring
      _ ≤ max (wN * 2 ^ ((N : ℝ) - 1)) (Cmax * L1 ^ ((N : ℝ) - 1) + 1) *
            |Real.log δ| ^ (1 - (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- `δ ∈ (δ₁, 1/2]`: monotonicity in `δ`
    push_neg at hsmall
    have hcmp : capacity N (closedCube (0 : Sp N) δ) (cube 0 3) ≤ Cmax :=
      capacity_closedCube_mono _ (by norm_num) hδhalf (by norm_num)
    refine hcmp.trans ?_
    -- `|log δ| ≤ L₁`, so `|log δ|^{1-N} ≥ L₁^{1-N}`
    have hlogle : |Real.log δ| ≤ L1 := by
      rw [hL1, abs_of_neg (Real.log_neg hδ0 (by linarith)),
        abs_of_neg (Real.log_neg hδ1pos (by have : δ1 ≤ 1 / 2 := min_le_left _ _; linarith))]
      have := Real.log_le_log hδ1pos hsmall.le
      linarith
    have hpow : L1 ^ (1 - (N : ℝ)) ≤ |Real.log δ| ^ (1 - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hlδ hlogle (by linarith)
    have hL1N : L1 ^ ((N : ℝ) - 1) * L1 ^ (1 - (N : ℝ)) = 1 := by
      rw [← Real.rpow_add hL1pos]; simp
    have hX : 0 < L1 ^ (1 - (N : ℝ)) := by positivity
    calc Cmax = Cmax * (L1 ^ ((N : ℝ) - 1) * L1 ^ (1 - (N : ℝ))) := by rw [hL1N, mul_one]
      _ ≤ (Cmax * L1 ^ ((N : ℝ) - 1) + 1) * L1 ^ (1 - (N : ℝ)) := by nlinarith
      _ ≤ (Cmax * L1 ^ ((N : ℝ) - 1) + 1) * |Real.log δ| ^ (1 - (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ max (wN * 2 ^ ((N : ℝ) - 1)) (Cmax * L1 ^ ((N : ℝ) - 1) + 1) *
            |Real.log δ| ^ (1 - (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end StefanModulus
