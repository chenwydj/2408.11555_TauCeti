/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Scaling

/-!
# Theorem 1.1: improved moduli of continuity

Let `u` be a bounded local weak solution of the Stefan problem (1.1)–(1.3) in `E_T`, let
`M = max{1, osc_{E_T} u}`, let `K ⊆ E_T` and `8R ≤ p-dist_par(K, ∂_par E_T)` (Section 4.6 uses
`8R` for the `p`-parabolic distance (2.1)).  As in the paper (Section 2.1, "a standard assumption,
cf. [11, 1, 13]"), `u` is assumed to be the locally uniform limit of continuous solutions `u_j` of
the regularised problems (2.2) with `ε_j → 0`.

* **(I)** `p = N ≥ 3`: there are `c, γ ∈ (0,1)`, depending on `{ν, N, C_o, C_1}`, with
  `|u(x₀,t₀) - u(x₁,t₁)| ≤ M exp(-c (ln(γR/r))^{1/N})`, where
  `r = |x₀ - x₁| + M^{(N-2)/N} |t₀ - t₁|^{1/N} ≤ γR`.
* **(II)** `p > max{2, N}`: there are `β ∈ (0,1]`, `C > 1`, `γ ∈ (0,1)`, depending on
  `{N, p, C_o, C_1}` but **independent of `ν`**, with
  `|u(x₀,t₀) - u(x₁,t₁)| ≤ C M (r/R)^β`, `r = |x₀ - x₁| + M^{(p-2)/p} |t₀ - t₁|^{1/p} ≤ γR`.

The results quoted by the paper enter as the hypotheses `ReductionInputs` (Lemmas 2.3, 2.4, 3.1,
Proposition 3.1) and the capacity estimates (A.4) (`CapLowerCritical`, `CapUpperCritical`,
`CapLowerSuper`).  The hypothesis that `u` is a weak solution of (1.1) is recorded in the
statements; as in the paper, the proof only uses the approximation by solutions of (2.2).
-/

namespace StefanModulus

open MeasureTheory Set Real Filter Topology

variable {N : ℕ}

/-- Approximation of `u` by continuous solutions of the regularised problems, locally uniformly
in `E_T` (the standing assumption of the paper, Section 2.1). -/
def ApproxByRegSol (p ν : ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N) (E : Set (Sp N)) (T : ℝ)
    (u : SpT N → ℝ) : Prop :=
  ∃ (εs : ℕ → ℝ) (us : ℕ → SpT N → ℝ), (∀ j, 0 < εs j ∧ εs j < 1) ∧ Tendsto εs atTop (𝓝 0) ∧
    (∀ j, ContinuousOn (us j) (slab E 0 T) ∧ IsRegSol p ν (εs j) A (openSlab E 0 T) (us j)) ∧
    ∀ Kc ⊆ slab E 0 T, IsCompact Kc → TendstoUniformlyOn us u atTop Kc

/-- The intrinsic distance `r = |x₀ - x₁| + M^{(p-2)/p} |t₀ - t₁|^{1/p}` (Euclidean `|·|`). -/
noncomputable def intrinsicDist (p M : ℝ) (z0 z1 : SpT N) : ℝ :=
  enorm (z0.1 - z1.1) + M ^ ((p - 2) / p) * |z0.2 - z1.2| ^ (1 / p)

lemma intrinsicDist_comm (p M : ℝ) (z0 z1 : SpT N) :
    intrinsicDist p M z0 z1 = intrinsicDist p M z1 z0 := by
  unfold intrinsicDist
  rw [abs_sub_comm z0.2, show z0.1 - z1.1 = -(z1.1 - z0.1) by abel, enorm_neg]

lemma enorm_eq_zero_iff_aux {x : Sp N} (h : enorm x ≤ 0) : x = 0 := by
  have h1 : ‖x‖ ≤ 0 := (norm_le_enorm x).trans h
  exact norm_le_zero_iff.mp h1

/-- `M^{p-2} |Δt| ≤ r^p` from `M^{(p-2)/p} |Δt|^{1/p} ≤ r`. -/
lemma time_le_of_intrinsic {p M Δ r : ℝ} (hp : 0 < p) (hM : 0 < M) (hΔ : 0 ≤ Δ)
    (h : M ^ ((p - 2) / p) * Δ ^ (1 / p) ≤ r) : Δ ≤ M ^ (2 - p) * r ^ p := by
  have h0 : 0 ≤ M ^ ((p - 2) / p) * Δ ^ (1 / p) := by positivity
  have h1 := Real.rpow_le_rpow h0 h hp.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le,
    ← Real.rpow_mul hΔ, show (p - 2) / p * p = p - 2 by field_simp,
    show 1 / p * p = 1 by field_simp, Real.rpow_one] at h1
  have h2 : M ^ (2 - p) * M ^ (p - 2) = 1 := by rw [← Real.rpow_add hM]; simp
  calc Δ = M ^ (2 - p) * (M ^ (p - 2) * Δ) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ M ^ (2 - p) * r ^ p := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Two-point estimate from the decay estimate (Section 4.6), with `t₁ ≤ t₀`.** -/
theorem two_point_of_MDecay_aux {p Co C1 ν H1 h0 γ0 : ℝ} {Φ : ℝ → ℝ} (hp : 2 < p)
    (hdec : MDecay N p Co C1 ν H1 h0 γ0 Φ) (hH1 : 0 < H1) (hh0 : 0 < h0) (hh0H1 : h0 ≤ H1)
    (hγ0 : 0 < γ0) (hγ01 : γ0 < 1) (hΦ0 : ∀ s, 0 ≤ Φ s) (hΦ1 : ∀ s, 0 < s → s ≤ γ0 → Φ s ≤ 1)
    {A : Sp N → ℝ → ℝ → Sp N → Sp N} (hA : StructureCond N p Co C1 A)
    {E : Set (Sp N)} {T : ℝ} (hE : IsOpen E) {u : SpT N → ℝ} (hbdd : BddOn u (slab E 0 T))
    (happrox : ApproxByRegSol p ν A E T u)
    {K : Set (SpT N)} (hK : K ⊆ slab E 0 T) {R : ℝ} (hR : 0 < R)
    (hdist : 8 * R ≤ pParDist p (max 1 (osc u (slab E 0 T))) K E T)
    {z0 z1 : SpT N} (hz0 : z0 ∈ K) (hz1 : z1 ∈ K) (ht : z1.2 ≤ z0.2)
    (hr : intrinsicDist p (max 1 (osc u (slab E 0 T))) z0 z1 ≤
      γ0 * (min 1 (H1⁻¹ ^ (1 / p)) / max 1 (h0⁻¹ ^ (1 / p))) * R) :
    |u z0 - u z1| ≤ max 1 (osc u (slab E 0 T)) *
      Φ (intrinsicDist p (max 1 (osc u (slab E 0 T))) z0 z1 /
        (min 1 (H1⁻¹ ^ (1 / p)) / max 1 (h0⁻¹ ^ (1 / p)) * R)) := by
  set M := max 1 (osc u (slab E 0 T)) with hMdef
  set r := intrinsicDist p M z0 z1 with hrdef
  have hp0 : 0 < p := by linarith
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hoscM : osc u (slab E 0 T) ≤ M := le_max_right _ _
  set m := min 1 (H1⁻¹ ^ (1 / p)) with hm
  set kk := max 1 (h0⁻¹ ^ (1 / p)) with hkk
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hkk1 : 1 ≤ kk := le_max_left _ _
  have hkk0 : 0 < kk := by linarith
  -- `H₁ m^p ≤ 1`
  have hH1m : H1 * m ^ p ≤ 1 := by
    have : m ^ p ≤ (H1⁻¹ ^ (1 / p)) ^ p := Real.rpow_le_rpow hm0.le (min_le_right _ _) hp0.le
    rw [← Real.rpow_mul (by positivity), show 1 / p * p = 1 by field_simp, Real.rpow_one] at this
    calc H1 * m ^ p ≤ H1 * H1⁻¹ := mul_le_mul_of_nonneg_left this hH1.le
      _ = 1 := mul_inv_cancel₀ hH1.ne'
  -- `h₀ kk^p ≥ 1`
  have hh0k : 1 ≤ h0 * kk ^ p := by
    have : (h0⁻¹ ^ (1 / p)) ^ p ≤ kk ^ p :=
      Real.rpow_le_rpow (by positivity) (le_max_right _ _) hp0.le
    rw [← Real.rpow_mul (by positivity), show 1 / p * p = 1 by field_simp, Real.rpow_one] at this
    calc 1 = h0 * h0⁻¹ := (mul_inv_cancel₀ hh0.ne').symm
      _ ≤ h0 * kk ^ p := mul_le_mul_of_nonneg_left this hh0.le
  set k := 4 * kk with hk
  set Rc := 4 * R * m with hRc
  have hRc0 : 0 < Rc := by positivity
  set lam := m / kk with hlam
  have hlam0 : 0 < lam := by positivity
  -- the trivial case `r = 0`
  have hrnn : 0 ≤ r := add_nonneg (enorm_nonneg _) (by positivity)
  rcases hrnn.eq_or_lt with hr0 | hr0
  · have hx : enorm (z0.1 - z1.1) ≤ 0 := by
      have h1 := enorm_nonneg (z0.1 - z1.1)
      have h2 : 0 ≤ M ^ ((p - 2) / p) * |z0.2 - z1.2| ^ (1 / p) := by positivity
      unfold r intrinsicDist at hr0; linarith
    have ht' : |z0.2 - z1.2| ^ (1 / p) ≤ 0 := by
      have h1 := enorm_nonneg (z0.1 - z1.1)
      have h2 : 0 < M ^ ((p - 2) / p) := by positivity
      have h3 : 0 ≤ |z0.2 - z1.2| ^ (1 / p) := by positivity
      unfold r intrinsicDist at hr0
      nlinarith
    have ht0 : |z0.2 - z1.2| = 0 := by
      have := le_antisymm ht' (by positivity)
      rw [Real.rpow_eq_zero (abs_nonneg _) (by positivity)] at this
      exact this
    have hzz : z0 = z1 := by
      have h1 := enorm_eq_zero_iff_aux hx
      have h2 := abs_eq_zero.mp ht0
      exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
    rw [hzz, sub_self, abs_zero]
    exact mul_nonneg hM0.le (hΦ0 _)
  -- the containing cylinder from the `p`-parabolic distance
  obtain ⟨x0, t0⟩ := z0
  obtain ⟨x1, t1⟩ := z1
  simp only at ht
  have hQ8 : cyl x0 t0 (8 * R) (M ^ (2 - p) * (8 * R) ^ p) ⊆ slab E 0 T :=
    cyl_subset_domT_of_pParDist hp0 hM0 (by positivity) hE hK hdist (x0, t0) hz0
  -- the compact set where `u_j → u` uniformly
  set Kc : Set (SpT N) := closedCube x0 Rc ×ˢ Icc (t0 - M ^ (2 - p) * (H1 * Rc ^ p)) t0 with hKcdef
  have hRcR : Rc ≤ 4 * R := by rw [hRc]; nlinarith
  have hH1Rc : H1 * Rc ^ p < (8 * R) ^ p := by
    have e : Rc ^ p = (4 * R) ^ p * m ^ p := by
      rw [hRc, show 4 * R * m = (4 * R) * m by ring, Real.mul_rpow (by positivity) hm0.le]
    rw [e]
    calc H1 * ((4 * R) ^ p * m ^ p) = (4 * R) ^ p * (H1 * m ^ p) := by ring
      _ ≤ (4 * R) ^ p * 1 := mul_le_mul_of_nonneg_left hH1m (by positivity)
      _ < (8 * R) ^ p := by
          rw [mul_one]; exact Real.rpow_lt_rpow (by positivity) (by linarith) hp0
  have hKcQ8 : Kc ⊆ cyl x0 t0 (8 * R) (M ^ (2 - p) * (8 * R) ^ p) := by
    rintro ⟨x, t⟩ ⟨hx, ht1, ht2⟩
    refine ⟨?_, ?_, ht2⟩
    · exact Metric.closedBall_subset_ball (by linarith) hx
    · simp only at ht1 ⊢
      have : M ^ (2 - p) * (H1 * Rc ^ p) < M ^ (2 - p) * (8 * R) ^ p :=
        mul_lt_mul_of_pos_left hH1Rc (by positivity)
      linarith
  have hKcS : Kc ⊆ slab E 0 T := hKcQ8.trans hQ8
  have hKcc : IsCompact Kc := (isCompact_closedCube x0 Rc).prod isCompact_Icc
  obtain ⟨εs, us, hεs, hεlim, hus, hunif⟩ := happrox
  have hU := Metric.tendstoUniformlyOn_iff.mp (hunif Kc hKcS hKcc)
  -- `u` takes values in `[inf u, inf u + M]` on `E_T`
  have hu_rng : ∀ z ∈ slab E 0 T, sInf (u '' slab E 0 T) ≤ u z ∧
      u z ≤ sInf (u '' slab E 0 T) + M := by
    intro z hz
    have := mem_Icc_sInf_sSup hbdd hz
    exact ⟨this.1, by unfold osc at hoscM; linarith [this.2]⟩
  -- membership of the two points in the small intrinsic cylinders
  have hz0Kc : ((x0, t0) : SpT N) ∈ Kc := by
    refine ⟨Metric.mem_closedBall_self hRc0.le, ?_, le_rfl⟩
    have : 0 ≤ M ^ (2 - p) * (H1 * Rc ^ p) := by positivity
    simp only; linarith
  apply le_of_forall_pos_le_add
  intro η hη
  set δ := min (M / 2) (η / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδM : δ ≤ M / 2 := min_le_left _ _
  have hδη : δ ≤ η / 8 := min_le_right _ _
  have hev := (hU δ hδ0).and (hεlim.eventually (gt_mem_nhds (show (0 : ℝ) < η / 32 by linarith)))
  obtain ⟨j, hjU, hjε⟩ := hev.exists
  set M' := M + 2 * δ with hM'
  have hM'1 : 1 ≤ M' := by linarith
  have hM'0 : 0 < M' := by linarith
  have hMM' : M' ≤ 2 * M := by linarith
  -- the cylinder for `u_j`
  have hτ' : M' ^ (2 - p) ≤ M ^ (2 - p) :=
    Real.rpow_le_rpow_of_nonpos hM0 (by linarith) (by linarith)
  have hCjKc : cyl x0 t0 Rc (M' ^ (2 - p) * (H1 * Rc ^ p)) ⊆ Kc := by
    rintro ⟨x, t⟩ ⟨hx, ht1, ht2⟩
    refine ⟨Metric.ball_subset_closedBall hx, ?_, ht2⟩
    simp only at ht1 ⊢
    have : M' ^ (2 - p) * (H1 * Rc ^ p) ≤ M ^ (2 - p) * (H1 * Rc ^ p) :=
      mul_le_mul_of_nonneg_right hτ' (by positivity)
    linarith
  have huj : ∀ z ∈ Kc, |u z - us j z| < δ := fun z hz => by
    have := hjU z hz; rwa [Real.dist_eq] at this
  have hbddj : BddOn (us j) (cyl x0 t0 Rc (M' ^ (2 - p) * (H1 * Rc ^ p))) := by
    refine ⟨⟨sInf (u '' slab E 0 T) + M + δ, ?_⟩, ⟨sInf (u '' slab E 0 T) - δ, ?_⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      have h1 := huj z (hCjKc hz)
      have h2 := hu_rng z (hKcS (hCjKc hz))
      rw [abs_lt] at h1; linarith
    · rintro _ ⟨z, hz, rfl⟩
      have h1 := huj z (hCjKc hz)
      have h2 := hu_rng z (hKcS (hCjKc hz))
      rw [abs_lt] at h1; linarith
  have hoscj : osc (us j) (cyl x0 t0 Rc (M' ^ (2 - p) * (H1 * Rc ^ p))) ≤ M' := by
    apply osc_le_of_mem_Icc (m := sInf (u '' slab E 0 T) - δ) (by linarith)
    intro z hz
    have h1 := huj z (hCjKc hz)
    have h2 := hu_rng z (hKcS (hCjKc hz))
    rw [abs_lt] at h1
    constructor <;> linarith
  -- apply the decay estimate at radius `k r`
  have hkr0 : 0 < k * r := by positivity
  have hkr : k * r ≤ γ0 * Rc := by
    have e : γ0 * Rc = k * (γ0 * (m / kk) * R) := by rw [hk, hRc]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hdecj := hdec (εs j) (hεs j).1 (hεs j).2 A hA E 0 T hE (us j) (hus j).1 (hus j).2 x0 t0 Rc
    M' hRc0 hM'1 (hCjKc.trans hKcS) hbddj hoscj (k * r) hkr0 hkr
  -- the small cylinder lies in the cylinder for `u_j`
  have hkrRc : k * r ≤ Rc := hkr.trans (by nlinarith)
  have hsmall : cyl x0 t0 (k * r) (M' ^ (2 - p) * (h0 * (k * r) ^ p)) ⊆
      cyl x0 t0 Rc (M' ^ (2 - p) * (H1 * Rc ^ p)) := by
    apply cyl_mono hkrRc
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul hh0H1 (Real.rpow_le_rpow hkr0.le hkrRc hp0.le) (by positivity) hH1.le
  have hz0s : ((x0, t0) : SpT N) ∈ cyl x0 t0 (k * r) (M' ^ (2 - p) * (h0 * (k * r) ^ p)) := by
    refine ⟨center_mem_cube x0 hkr0, ?_, le_rfl⟩
    have : 0 < M' ^ (2 - p) * (h0 * (k * r) ^ p) := by positivity
    simp only; linarith
  have hz1s : ((x1, t1) : SpT N) ∈ cyl x0 t0 (k * r) (M' ^ (2 - p) * (h0 * (k * r) ^ p)) := by
    have hrdef' : r = enorm (x0 - x1) + M ^ ((p - 2) / p) * |t0 - t1| ^ (1 / p) := rfl
    refine ⟨?_, ?_, ht⟩
    · show x1 ∈ Metric.ball x0 (k * r)
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖x1 - x0‖ ≤ enorm (x1 - x0) := norm_le_enorm _
      have h1' : enorm (x1 - x0) = enorm (x0 - x1) := by
        rw [show x1 - x0 = -(x0 - x1) by abel, enorm_neg]
      rw [h1'] at h1
      have h2 : enorm (x0 - x1) ≤ r := by
        rw [hrdef']; have : 0 ≤ M ^ ((p - 2) / p) * |t0 - t1| ^ (1 / p) := by positivity
        linarith
      have h3 : r < k * r := by
        rw [hk]
        calc r < 4 * r := by linarith
          _ ≤ 4 * kk * r := by nlinarith
      linarith
    · simp only
      -- `t₀ - t₁ ≤ M^{2-p} r^p ≤ 2^{p-2} M'^{2-p} r^p < h₀ k^p M'^{2-p} r^p`
      have hΔ : t0 - t1 ≤ M ^ (2 - p) * r ^ p := by
        have h1 : M ^ ((p - 2) / p) * |t0 - t1| ^ (1 / p) ≤ r := by
          rw [hrdef']; linarith [enorm_nonneg (x0 - x1)]
        have := time_le_of_intrinsic hp0 hM0 (abs_nonneg _) h1
        rwa [abs_of_nonneg (by linarith)] at this
      have hratio : M ^ (2 - p) ≤ 2 ^ (p - 2) * M' ^ (2 - p) := by
        have e1 : M ^ (2 - p) = (M / M') ^ (2 - p) * M' ^ (2 - p) := by
          rw [Real.div_rpow hM0.le hM'0.le]; field_simp
        rw [e1]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hMM : (1 / 2 : ℝ) ≤ M / M' := by rw [le_div_iff₀ hM'0]; linarith
        calc (M / M') ^ (2 - p) ≤ (1 / 2) ^ (2 - p) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hMM (by linarith)
          _ = 2 ^ (p - 2) := by
              rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, one_div,
                ← Real.rpow_neg (by norm_num)]; ring_nf
      have hk4 : (2 : ℝ) ^ (p - 2) < h0 * k ^ p := by
        have e : k ^ p = 4 ^ p * kk ^ p := by rw [hk, Real.mul_rpow (by norm_num) hkk0.le]
        rw [e]
        have h1 : (2 : ℝ) ^ (p - 2) < 4 ^ p := by
          calc (2 : ℝ) ^ (p - 2) < 2 ^ p := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
            _ ≤ 4 ^ p := Real.rpow_le_rpow (by norm_num) (by norm_num) hp0.le
        calc (2 : ℝ) ^ (p - 2) < 4 ^ p * 1 := by linarith
          _ ≤ 4 ^ p * (h0 * kk ^ p) := mul_le_mul_of_nonneg_left hh0k (by positivity)
          _ = h0 * (4 ^ p * kk ^ p) := by ring
      have hrp : 0 < r ^ p := by positivity
      have hM'p : 0 < M' ^ (2 - p) := by positivity
      have hfin : t0 - t1 < M' ^ (2 - p) * (h0 * (k * r) ^ p) := by
        rw [Real.mul_rpow (by positivity) hr0.le]
        calc t0 - t1 ≤ M ^ (2 - p) * r ^ p := hΔ
          _ ≤ 2 ^ (p - 2) * M' ^ (2 - p) * r ^ p := mul_le_mul_of_nonneg_right hratio hrp.le
          _ = 2 ^ (p - 2) * (M' ^ (2 - p) * r ^ p) := by ring
          _ < h0 * k ^ p * (M' ^ (2 - p) * r ^ p) := mul_lt_mul_of_pos_right hk4 (mul_pos hM'p hrp)
          _ = M' ^ (2 - p) * (h0 * (k ^ p * r ^ p)) := by ring
      linarith
  have hbs := hbddj.mono hsmall
  have hj := (abs_sub_le_osc hbs hz0s hz1s).trans hdecj
  -- comparison with `u`
  have h0j := huj _ (hCjKc (hsmall hz0s))
  have h1j := huj _ (hCjKc (hsmall hz1s))
  have hs : k * r / Rc = r / (m / kk * R) := by rw [hk, hRc]; field_simp
  have hΦ := hΦ1 (k * r / Rc) (by positivity) (by rw [div_le_iff₀ hRc0]; linarith)
  rw [hs] at hΦ hj
  have hΦ0' := hΦ0 (r / (m / kk * R))
  have hεj : εs j < η / 32 := hjε
  calc |u (x0, t0) - u (x1, t1)|
      ≤ |us j (x0, t0) - us j (x1, t1)| + |u (x0, t0) - us j (x0, t0)| +
          |u (x1, t1) - us j (x1, t1)| := by
        have := abs_sub_le (u (x0, t0)) (us j (x0, t0)) (u (x1, t1))
        have := abs_sub_le (us j (x0, t0)) (us j (x1, t1)) (u (x1, t1))
        rw [abs_sub_comm (us j (x1, t1)) (u (x1, t1))] at this
        linarith
    _ ≤ (M' * Φ (r / (m / kk * R)) + 8 * εs j) + δ + δ := by linarith
    _ ≤ M * Φ (r / (m / kk * R)) + η := by
        have h1 : 2 * δ * Φ (r / (m / kk * R)) ≤ 2 * δ :=
          mul_le_of_le_one_right (by linarith) hΦ
        have e : M' * Φ (r / (m / kk * R)) =
            M * Φ (r / (m / kk * R)) + 2 * δ * Φ (r / (m / kk * R)) := by rw [hM']; ring
        linarith

/-- **Two-point estimate from the decay estimate (Section 4.6).** -/
theorem two_point_of_MDecay {p Co C1 ν H1 h0 γ0 : ℝ} {Φ : ℝ → ℝ} (hp : 2 < p)
    (hdec : MDecay N p Co C1 ν H1 h0 γ0 Φ) (hH1 : 0 < H1) (hh0 : 0 < h0) (hh0H1 : h0 ≤ H1)
    (hγ0 : 0 < γ0) (hγ01 : γ0 < 1) (hΦ0 : ∀ s, 0 ≤ Φ s) (hΦ1 : ∀ s, 0 < s → s ≤ γ0 → Φ s ≤ 1)
    {A : Sp N → ℝ → ℝ → Sp N → Sp N} (hA : StructureCond N p Co C1 A)
    {E : Set (Sp N)} {T : ℝ} (hE : IsOpen E) {u : SpT N → ℝ} (hbdd : BddOn u (slab E 0 T))
    (happrox : ApproxByRegSol p ν A E T u)
    {K : Set (SpT N)} (hK : K ⊆ slab E 0 T) {R : ℝ} (hR : 0 < R)
    (hdist : 8 * R ≤ pParDist p (max 1 (osc u (slab E 0 T))) K E T)
    {z0 z1 : SpT N} (hz0 : z0 ∈ K) (hz1 : z1 ∈ K)
    (hr : intrinsicDist p (max 1 (osc u (slab E 0 T))) z0 z1 ≤
      γ0 * (min 1 (H1⁻¹ ^ (1 / p)) / max 1 (h0⁻¹ ^ (1 / p))) * R) :
    |u z0 - u z1| ≤ max 1 (osc u (slab E 0 T)) *
      Φ (intrinsicDist p (max 1 (osc u (slab E 0 T))) z0 z1 /
        (min 1 (H1⁻¹ ^ (1 / p)) / max 1 (h0⁻¹ ^ (1 / p)) * R)) := by
  rcases le_total z1.2 z0.2 with ht | ht
  · exact two_point_of_MDecay_aux hp hdec hH1 hh0 hh0H1 hγ0 hγ01 hΦ0 hΦ1 hA hE hbdd happrox hK hR
      hdist hz0 hz1 ht hr
  · rw [abs_sub_comm, intrinsicDist_comm] at *
    exact two_point_of_MDecay_aux hp hdec hH1 hh0 hh0H1 hγ0 hγ01 hΦ0 hΦ1 hA hE hbdd happrox hK hR
      hdist hz1 hz0 ht hr

end StefanModulus
