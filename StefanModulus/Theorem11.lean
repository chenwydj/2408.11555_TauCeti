/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Main
import StefanModulus.CapacityBounds

/-!
# Theorem 1.1 (main result of the paper)

See `StefanModulus.Main` for the setting.  The constants are produced from the quoted results
(`ReductionInputs`, capacity estimates (A.4)), which are explicit hypotheses.
-/

namespace StefanModulus

open MeasureTheory Set Real Filter Topology

variable {N : ℕ}

/-- **Theorem 1.1 (I)**: for `p = N ≥ 3` there are `c, γ ∈ (0,1)`-type constants depending
on `{ν, N, C_o, C_1}` such that for every bounded local weak solution `u` of the Stefan problem
in `E_T` (approximated locally uniformly by solutions of the regularised problems), every
`K ⊆ E_T`, every `R > 0` with `8R ≤ p-dist_par(K, ∂_par E_T)` and all `(x_i, t_i) ∈ K` with
`r = |x₀ - x₁| + M^{(N-2)/N} |t₀ - t₁|^{1/N} ≤ γR`,

`|u(x₀,t₀) - u(x₁,t₁)| ≤ M exp(-c (ln(γR/r))^{1/N})`,   `M = max{1, osc_{E_T} u}`. -/
theorem theorem_1_1_I_of_capEstimates (hN : 3 ≤ N) {Co C1 ν : ℝ} (hν : 0 < ν)
    (hin : ReductionInputs N N Co C1) (hlo : CapLowerCritical N) (hhi : CapUpperCritical N) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ γ < 1 ∧
      ∀ A, StructureCond N N Co C1 A →
      ∀ (E : Set (Sp N)) (T : ℝ), IsOpen E →
      ∀ u : SpT N → ℝ, IsStefanSol N ν A (openSlab E 0 T) u → BddOn u (slab E 0 T) →
        ApproxByRegSol N ν A E T u →
      ∀ K ⊆ slab E 0 T, ∀ R : ℝ, 0 < R →
        8 * R ≤ pParDist N (max 1 (osc u (slab E 0 T))) K E T →
      ∀ z0 ∈ K, ∀ z1 ∈ K, intrinsicDist N (max 1 (osc u (slab E 0 T))) z0 z1 ≤ γ * R →
        |u z0 - u z1| ≤ max 1 (osc u (slab E 0 T)) *
          Real.exp (-c * (Real.log (γ * R / intrinsicDist N (max 1 (osc u (slab E 0 T))) z0 z1))
            ^ ((N : ℝ)⁻¹)) := by
  obtain ⟨H1, h0, c, γ0, hH1, hh0, hh0H1, hc, hγ0, hγ01, hdec⟩ :=
    decay_critical hN hν hin hlo hhi
  have hp : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  set Φ : ℝ → ℝ := fun s => Real.exp (-c * (Real.log (γ0 / s)) ^ ((N : ℝ)⁻¹)) with hΦ
  have hnorm : NormDecay N N Co C1 ν H1 h0 γ0 Φ := by
    intro ν' ε hν' hν'ν hε hε1 A hA E ta tb hE u hu hsol x0 t0 R hR hG hbdd hosc r hr0 hr
    have := hdec ν' ε hν' hν'ν hε hε1 A hA E ta tb hE u hu hsol x0 t0 R hR hG hbdd hosc r hr0 hr
    have e : γ0 * R / r = γ0 / (r / R) := by rw [div_div_eq_mul_div]
    simp only [hΦ]; rwa [← e]
  have hM := hnorm.toMDecay (by positivity) hh0.le hh0H1 hγ01.le hν le_rfl
  have hΦ0 : ∀ s, 0 ≤ Φ s := fun s => (Real.exp_pos _).le
  have hΦ1 : ∀ s, 0 < s → s ≤ γ0 → Φ s ≤ 1 := by
    intro s hs hsγ
    simp only [hΦ]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ Real.log (γ0 / s) := Real.log_nonneg (by rw [le_div_iff₀ hs]; linarith)
    have : 0 ≤ (Real.log (γ0 / s)) ^ ((N : ℝ)⁻¹) := Real.rpow_nonneg this _
    nlinarith
  set lam := min 1 (H1⁻¹ ^ (1 / (N : ℝ))) / max 1 (h0⁻¹ ^ (1 / (N : ℝ))) with hlam
  have hlam0 : 0 < lam := by
    apply div_pos (lt_min one_pos (by positivity)) (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact (min_le_left _ _).trans (le_max_left _ _)
  refine ⟨c, γ0 * lam, hc, by positivity, by nlinarith, ?_⟩
  intro A hA E T hE u hsol hbdd happrox K hK R hR hdist z0 hz0 z1 hz1 hr
  have h := two_point_of_MDecay hp hM hH1 hh0 hh0H1 hγ0 hγ01 hΦ0 hΦ1 hA hE hbdd happrox hK hR hdist
    hz0 hz1 hr
  simp only [hΦ] at h
  have e : γ0 / (intrinsicDist N (max 1 (osc u (slab E 0 T))) z0 z1 / (lam * R)) =
      γ0 * lam * R / intrinsicDist N (max 1 (osc u (slab E 0 T))) z0 z1 := by
    rw [div_div_eq_mul_div, mul_assoc]
  rw [e] at h
  exact h

/-- **Theorem 1.1 (II)**: for `p > max{2, N}` there are `C > 1`, `β ∈ (0,1)` and `γ ∈ (0,1)`,
depending on `{N, p, C_o, C_1}` but **independent of `ν`**, such that for every bounded local weak
solution `u` of the Stefan problem in `E_T` (approximated locally uniformly by solutions of the
regularised problems), every `K ⊆ E_T`, every `R > 0` with `8R ≤ p-dist_par(K, ∂_par E_T)` and all
`(x_i, t_i) ∈ K` with `r = |x₀ - x₁| + M^{(p-2)/p} |t₀ - t₁|^{1/p} ≤ γR`,

`|u(x₀,t₀) - u(x₁,t₁)| ≤ C M (r/R)^β`,   `M = max{1, osc_{E_T} u}`.

(The condition `p > N` enters through the capacity estimate `CapLowerSuper N p`.) -/
theorem theorem_1_1_II_of_capEstimates {p Co C1 : ℝ} (hp : 2 < p) (_hpN : (N : ℝ) < p)
    (hin : ReductionInputs N p Co C1) (hlo : CapLowerSuper N p) :
    ∃ C β γ : ℝ, 1 < C ∧ 0 < β ∧ β < 1 ∧ 0 < γ ∧ γ < 1 ∧
      ∀ ν : ℝ, 0 < ν → ∀ A, StructureCond N p Co C1 A →
      ∀ (E : Set (Sp N)) (T : ℝ), IsOpen E →
      ∀ u : SpT N → ℝ, IsStefanSol p ν A (openSlab E 0 T) u → BddOn u (slab E 0 T) →
        ApproxByRegSol p ν A E T u →
      ∀ K ⊆ slab E 0 T, ∀ R : ℝ, 0 < R →
        8 * R ≤ pParDist p (max 1 (osc u (slab E 0 T))) K E T →
      ∀ z0 ∈ K, ∀ z1 ∈ K, intrinsicDist p (max 1 (osc u (slab E 0 T))) z0 z1 ≤ γ * R →
        |u z0 - u z1| ≤ C * max 1 (osc u (slab E 0 T)) *
          (intrinsicDist p (max 1 (osc u (slab E 0 T))) z0 z1 / R) ^ β := by
  obtain ⟨H1, h0, β, γ0, hH1, hh0, hh0H1, hβ, hγ0, hγ01, hdec⟩ := decay_holder hp hin hlo
  set Φ : ℝ → ℝ := fun s => (|s| / γ0) ^ β with hΦ
  set lam := min 1 (H1⁻¹ ^ (1 / p)) / max 1 (h0⁻¹ ^ (1 / p)) with hlam
  have hlam0 : 0 < lam := by
    apply div_pos (lt_min one_pos (by positivity)) (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact (min_le_left _ _).trans (le_max_left _ _)
  set γ := γ0 * lam with hγ
  have hγpos : 0 < γ := by positivity
  have hγ1 : γ < 1 := by rw [hγ]; nlinarith
  set β' := min β (1 / 2) with hβ'
  have hβ'0 : 0 < β' := lt_min hβ (by norm_num)
  have hβ'1 : β' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨γ ^ (-β'), β', γ, ?_, hβ'0, hβ'1, hγpos, hγ1, ?_⟩
  · rw [Real.rpow_neg hγpos.le]
    apply one_lt_inv_iff₀.mpr
    exact ⟨Real.rpow_pos_of_pos hγpos _, Real.rpow_lt_one hγpos.le hγ1 hβ'0⟩
  intro ν hν A hA E T hE u hsol hbdd happrox K hK R hR hdist z0 hz0 z1 hz1 hr
  have hnorm : NormDecay N p Co C1 ν H1 h0 γ0 Φ := by
    intro ν' ε hν' _ hε hε1 A hA E ta tb hE u hu hsol x0 t0 R hR hG hbdd hosc r hr0 hr
    have := hdec ν' ε hν' hε hε1 A hA E ta tb hE u hu hsol x0 t0 R hR hG hbdd hosc r hr0 hr
    have e : r / (γ0 * R) = |r / R| / γ0 := by
      rw [abs_of_pos (div_pos hr0 hR)]; field_simp
    simp only [hΦ]; rwa [← e]
  have hM := hnorm.toMDecay (by linarith) hh0.le hh0H1 hγ01.le hν le_rfl
  have hΦ0 : ∀ s, 0 ≤ Φ s := fun s => Real.rpow_nonneg (by positivity) _
  have hΦ1 : ∀ s, 0 < s → s ≤ γ0 → Φ s ≤ 1 := by
    intro s hs hsγ
    simp only [hΦ]
    apply Real.rpow_le_one (by positivity) _ hβ.le
    rw [abs_of_pos hs, div_le_one hγ0]; exact hsγ
  have h := two_point_of_MDecay hp hM hH1 hh0 hh0H1 hγ0 hγ01 hΦ0 hΦ1 hA hE hbdd happrox hK hR hdist
    hz0 hz1 hr
  simp only [hΦ] at h
  set M := max 1 (osc u (slab E 0 T)) with hMdef
  set r := intrinsicDist p M z0 z1 with hrdef
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hr0 : 0 ≤ r := add_nonneg (enorm_nonneg _) (by positivity)
  have e1 : |r / (lam * R)| / γ0 = r / (γ * R) := by
    rw [abs_of_nonneg (by positivity), hγ]; field_simp
  rw [e1] at h
  have hq0 : 0 ≤ r / (γ * R) := by positivity
  have hq1 : r / (γ * R) ≤ 1 := by rw [div_le_one (by positivity)]; exact hr
  have h2 : (r / (γ * R)) ^ β ≤ (r / (γ * R)) ^ β' :=
    Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 hβ'0.le (min_le_left _ _)
  have e2 : (r / (γ * R)) ^ β' = γ ^ (-β') * (r / R) ^ β' := by
    rw [show r / (γ * R) = γ⁻¹ * (r / R) by field_simp,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hγpos.le, Real.rpow_neg hγpos.le]
  calc |u z0 - u z1| ≤ M * (r / (γ * R)) ^ β := h
    _ ≤ M * (r / (γ * R)) ^ β' := mul_le_mul_of_nonneg_left h2 hM0.le
    _ = γ ^ (-β') * M * (r / R) ^ β' := by rw [e2]; ring

/-! ### Theorem 1.1 with the capacity estimates derived from (A.2) -/

/-- **Theorem 1.1 (I)** (`p = N ≥ 3`), with the capacity estimates (A.4) derived from the
quoted capacity of annuli (A.2). -/
theorem theorem_1_1_I (hN : 3 ≤ N) {Co C1 ν : ℝ} (hν : 0 < ν)
    (hin : ReductionInputs N N Co C1) (hcap : CapBallFormula N N) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ γ < 1 ∧
      ∀ A, StructureCond N N Co C1 A →
      ∀ (E : Set (Sp N)) (T : ℝ), IsOpen E →
      ∀ u : SpT N → ℝ, IsStefanSol N ν A (openSlab E 0 T) u → BddOn u (slab E 0 T) →
        ApproxByRegSol N ν A E T u →
      ∀ K ⊆ slab E 0 T, ∀ R : ℝ, 0 < R →
        8 * R ≤ pParDist N (max 1 (osc u (slab E 0 T))) K E T →
      ∀ z0 ∈ K, ∀ z1 ∈ K, intrinsicDist N (max 1 (osc u (slab E 0 T))) z0 z1 ≤ γ * R →
        |u z0 - u z1| ≤ max 1 (osc u (slab E 0 T)) *
          Real.exp (-c * (Real.log (γ * R / intrinsicDist N (max 1 (osc u (slab E 0 T))) z0 z1))
            ^ ((N : ℝ)⁻¹)) :=
  theorem_1_1_I_of_capEstimates hN hν hin (capLowerCritical_of_capBall (by omega) hcap)
    (capUpperCritical_of_capBall (by omega) hcap)

/-- **Theorem 1.1 (II)** (`p > max{2, N}`), with the capacity estimate (A.4) derived from the
quoted capacity of annuli (A.2).  The constants are independent of the latent heat `ν`. -/
theorem theorem_1_1_II (hN : 1 ≤ N) {p Co C1 : ℝ} (hp : 2 < p) (hpN : (N : ℝ) < p)
    (hin : ReductionInputs N p Co C1) (hcap : CapBallFormula N p) :
    ∃ C β γ : ℝ, 1 < C ∧ 0 < β ∧ β < 1 ∧ 0 < γ ∧ γ < 1 ∧
      ∀ ν : ℝ, 0 < ν → ∀ A, StructureCond N p Co C1 A →
      ∀ (E : Set (Sp N)) (T : ℝ), IsOpen E →
      ∀ u : SpT N → ℝ, IsStefanSol p ν A (openSlab E 0 T) u → BddOn u (slab E 0 T) →
        ApproxByRegSol p ν A E T u →
      ∀ K ⊆ slab E 0 T, ∀ R : ℝ, 0 < R →
        8 * R ≤ pParDist p (max 1 (osc u (slab E 0 T))) K E T →
      ∀ z0 ∈ K, ∀ z1 ∈ K, intrinsicDist p (max 1 (osc u (slab E 0 T))) z0 z1 ≤ γ * R →
        |u z0 - u z1| ≤ C * max 1 (osc u (slab E 0 T)) *
          (intrinsicDist p (max 1 (osc u (slab E 0 T))) z0 z1 / R) ^ β :=
  theorem_1_1_II_of_capEstimates hp hpN hin (capLowerSuper_of_capBall hN hpN hcap)

end StefanModulus
