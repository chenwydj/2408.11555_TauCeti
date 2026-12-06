/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.DeGiorgi

/-!
# The De Giorgi iteration of the proof of Lemma 2.4 (abstract form)

Let `v` be continuous on `K_{2ρ}(x₀) × [t₁, t₁ + T]`, `v ≥ μ` there, `T = δ w^{2-p} ρ^p`, and
suppose that for all levels `k` and radii `ρ ≤ r < R ≤ 2ρ` the *energy estimate* and the
*parabolic Sobolev inequality* hold for the truncations `(k - v)_+` (with a "gradient density"
`gr k`, which in the application is `|Du|^p 1_{[u < k]}`), and that a Lemma 2.2-type statement
holds.  If the initial measure-theoretic information

`|[v(·, t₁) ≤ μ + w] ∩ K_{2ρ}| ≤ c₁ w^{(N+2p)/p} |K_{2ρ}|`

holds with `c₁` small and `δ` is small (depending only on the constants of the energy and
Sobolev inequalities), then `v ≥ μ + w/4` on `K_{ρ/2}(x₀) × (t₁ + (1 - 2^{-p}) T, t₁ + T]`.

This is the proof of Lemma 2.4 in the paper: levels `k_n = μ + w/2 + w/2^{n+1}`, radii
`ρ_n = ρ + ρ/2^n`; either some `|A_n|` is small (and Lemma 2.2 concludes), or all are large, in
which case the initial-time term in the energy estimate is absorbed, and the quantities
`Y_n = |A_n|/|Q_ρ|` satisfy `Y_{n+1} ≤ C δ^{p/N} b^n Y_n^{1+p/N}` (obtained from the energy
estimate, the Sobolev inequality and Markov's inequality); the fast geometric convergence lemma
(`TauCeti.tendsto_atTop_zero_of_le_mul_pow_mul_rpow`) gives `Y_n → 0` and the continuity of `v`
gives the pointwise bound.  (We use Markov's inequality for `(k - v)_+^q` in place of the paper's
Hölder + Markov combination; the resulting recursion has exponent `1 + p/N` instead of
`1 + 1/(N+2)`.)
-/

namespace StefanModulus

open MeasureTheory Set Real Filter Topology

variable {N : ℕ}

/-- The right-hand side of the energy estimate at level `k` on `K_r ⊂ K_R`. -/
noncomputable def dgRHS (p ν γE : ℝ) (v : SpT N → ℝ) (x0 : Sp N) (t1 T k r R : ℝ) : ℝ :=
  γE * ((R - r) ^ (-p) * (∫ z in tcyl x0 R t1 T, (max (k - v z) 0) ^ p) +
    (∫ x in cube x0 R, (max (k - v (x, t1)) 0) ^ 2) + ν * ∫ x in cube x0 R, max (k - v (x, t1)) 0)

/-- Hypotheses of the De Giorgi iteration. -/
structure DGHyp (N : ℕ) (p ν γE γS : ℝ) (v : SpT N → ℝ) (gr : ℝ → SpT N → ℝ) (x0 : Sp N)
    (t1 ρ T μ : ℝ) : Prop where
  cont : ContinuousOn v (cube x0 (2 * ρ) ×ˢ Icc t1 (t1 + T))
  low : ∀ z ∈ cube x0 (2 * ρ) ×ˢ Icc t1 (t1 + T), μ ≤ v z
  gr_nonneg : ∀ k z, 0 ≤ gr k z
  energy : ∀ k r R : ℝ, ρ ≤ r → r < R → R ≤ 2 * ρ →
    (∀ t ∈ Ioc t1 (t1 + T), ∫ x in cube x0 r, (max (k - v (x, t)) 0) ^ 2 ≤
      dgRHS p ν γE v x0 t1 T k r R) ∧
    IntegrableOn (gr k) (tcyl x0 r t1 T) ∧
    ∫ z in tcyl x0 r t1 T, gr k z ≤ dgRHS p ν γE v x0 t1 T k r R
  sobolev : ∀ k r R Λ G : ℝ, ρ ≤ r → r < R → R ≤ 2 * ρ → 0 ≤ Λ →
    (∀ t ∈ Ioc t1 (t1 + T), ∫ x in cube x0 R, (max (k - v (x, t)) 0) ^ 2 ≤ Λ) →
    ∫ z in tcyl x0 R t1 T, gr k z ≤ G →
    ∫ z in tcyl x0 r t1 T, (max (k - v z) 0) ^ (p * (N + 2) / N) ≤
      γS * (G + (R - r) ^ (-p) * ∫ z in tcyl x0 R t1 T, (max (k - v z) 0) ^ p) * Λ ^ (p / N)

/-- The constant `b` of the recursion. -/
noncomputable def dgb (N : ℕ) (p : ℝ) : ℝ := 2 ^ (p * (N + 2) / N) * (2 ^ p) ^ (1 + p / N)

/-- The constant `C` of the recursion (without the factor `δ^{p/N}`). -/
noncomputable def dgC (N : ℕ) (p γE γS : ℝ) : ℝ :=
  2 * γS * γE ^ (1 + p / N) * (2 ^ (p * (N + 2) / N)) ^ 2 * ((2 ^ p) ^ (1 + p / N)) ^ 3 * 2 ^ p

/-- The scaling identity `w^{-q} (ρ^{-p} w^p)^{1+α} ((2ρ)^N δ w^{2-p} ρ^p)^α = 2^p δ^α`
(`α = p/N`, `q = p(N+2)/N`), which expresses the intrinsic scaling of the cylinders. -/
lemma dg_scaling {p w ρ δ : ℝ} (hN : 1 ≤ N) (hw : 0 < w) (hρ : 0 < ρ) (hδ : 0 < δ) :
    w ^ (-(p * (N + 2) / N)) * (ρ ^ (-p) * w ^ p) ^ (1 + p / N) *
      ((2 * ρ) ^ N * (δ * w ^ (2 - p) * ρ ^ p)) ^ (p / N) = 2 ^ p * δ ^ (p / N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hA : 0 < w ^ (-(p * (N + 2) / N)) * (ρ ^ (-p) * w ^ p) ^ (1 + p / N) := by positivity
  have hB : 0 < ((2 * ρ) ^ N * (δ * w ^ (2 - p) * ρ ^ p)) ^ (p / N) := by positivity
  have hR : 0 < (2 : ℝ) ^ p * δ ^ (p / N) := by positivity
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos hA hB)) (Set.mem_Ioi.2 hR)
  rw [Real.log_mul hA.ne' hB.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hw, Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hρ, Real.log_rpow hw, Real.log_rpow (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) hρ.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hδ.ne' (by positivity), Real.log_rpow hw, Real.log_rpow hρ,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
    Real.log_rpow hδ]
  field_simp
  ring

/-- The levels `k_n = μ + w/2 + w/2^{n+1}`. -/
noncomputable def dgk (μ w : ℝ) (n : ℕ) : ℝ := μ + w / 2 + w / 2 ^ (n + 1)

/-- The radii `ρ_n = ρ + ρ/2^n`. -/
noncomputable def dgr (ρ : ℝ) (n : ℕ) : ℝ := ρ + ρ / 2 ^ n

/-- The intermediate radii `ρ̃_n = ρ + 3ρ/2^{n+2}`. -/
noncomputable def dgrt (ρ : ℝ) (n : ℕ) : ℝ := ρ + 3 * ρ / 2 ^ (n + 2)

lemma dgr_zero (ρ : ℝ) : dgr ρ 0 = 2 * ρ := by simp [dgr]; ring

lemma dgr_sub_dgrt (ρ : ℝ) (n : ℕ) : dgr ρ n - dgrt ρ n = ρ / 2 ^ (n + 2) := by
  simp only [dgr, dgrt, pow_succ]; field_simp; ring

lemma dgrt_sub_dgr (ρ : ℝ) (n : ℕ) : dgrt ρ n - dgr ρ (n + 1) = ρ / 2 ^ (n + 2) := by
  simp only [dgr, dgrt, pow_succ]; field_simp; ring

lemma dgr_le (hρ : 0 < ρ) (n : ℕ) : dgr ρ n ≤ 2 * ρ := by
  simp only [dgr]
  have : ρ / 2 ^ n ≤ ρ := div_le_self hρ.le (one_le_pow₀ (by norm_num))
  linarith

lemma le_dgr (hρ : 0 < ρ) (n : ℕ) : ρ ≤ dgr ρ n := by
  simp only [dgr]; have : 0 ≤ ρ / 2 ^ n := by positivity
  linarith

lemma dgr_pos (hρ : 0 < ρ) (n : ℕ) : 0 < dgr ρ n := lt_of_lt_of_le hρ (le_dgr hρ n)

lemma dgk_sub (μ w : ℝ) (n : ℕ) : dgk μ w n - dgk μ w (n + 1) = w / 2 ^ (n + 2) := by
  simp only [dgk, pow_succ]; field_simp; ring

lemma dgk_le (hw : 0 < w) (n : ℕ) : dgk μ w n ≤ μ + w := by
  simp only [dgk]
  have : w / 2 ^ (n + 1) ≤ w / 2 := by
    apply div_le_div_of_nonneg_left hw.le (by norm_num)
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

lemma lt_dgk (hw : 0 < w) (n : ℕ) : μ + w / 2 < dgk μ w n := by
  simp only [dgk]; have : 0 < w / 2 ^ (n + 1) := by positivity
  linarith

/-- `(2^m)^p = (2^p)^m`. -/
lemma two_pow_rpow (m : ℕ) (p : ℝ) : ((2 : ℝ) ^ m) ^ p = ((2 : ℝ) ^ p) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- `(ρ / 2^m)^{-p} = (2^p)^m ρ^{-p}`. -/
lemma div_two_pow_rpow_neg (hρ : 0 < ρ) (m : ℕ) (p : ℝ) :
    (ρ / 2 ^ m) ^ (-p) = ((2 : ℝ) ^ p) ^ m * ρ ^ (-p) := by
  rw [Real.div_rpow hρ.le (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ 2 ^ m),
    two_pow_rpow, div_eq_mul_inv, inv_inv, mul_comm]

section Core

variable {p ν γE γS : ℝ} {v : SpT N → ℝ} {gr : ℝ → SpT N → ℝ} {x0 : Sp N} {t1 ρ T μ w : ℝ}

lemma DGHyp.continuousOn_tcyl (h : DGHyp N p ν γE γS v gr x0 t1 ρ T μ) {R : ℝ}
    (hR : R ≤ 2 * ρ) : ContinuousOn v (tcyl x0 R t1 T) :=
  h.cont.mono (prod_mono (cube_mono hR) Ioc_subset_Icc_self)

lemma DGHyp.continuousOn_slice (h : DGHyp N p ν γE γS v gr x0 t1 ρ T μ) {R : ℝ}
    (hR : R ≤ 2 * ρ) (hT : 0 ≤ T) : ContinuousOn (fun x => v (x, t1)) (cube x0 R) := by
  refine h.cont.comp (by fun_prop) ?_
  intro x hx; exact ⟨cube_mono hR hx, le_rfl, by linarith⟩

lemma DGHyp.F_le (h : DGHyp N p ν γE γS v gr x0 t1 ρ T μ) {k : ℝ} (hk : k ≤ μ + w) (hw : 0 ≤ w)
    {z : SpT N} (hz : z ∈ cube x0 (2 * ρ) ×ˢ Icc t1 (t1 + T)) : max (k - v z) 0 ≤ w :=
  max_le (by linarith [h.low z hz]) hw

/-- `∫_{Q_R} (k - v)_+^s ≤ w^s |[v < k] ∩ Q_R|`. -/
lemma DGHyp.integral_tcyl_le (h : DGHyp N p ν γE γS v gr x0 t1 ρ T μ) {k R s : ℝ}
    (hk : k ≤ μ + w) (hw : 0 ≤ w) (hR0 : 0 < R) (hR : R ≤ 2 * ρ) (hT : 0 ≤ T) (hs : 0 < s) :
    IntegrableOn (fun z => (max (k - v z) 0) ^ s) (tcyl x0 R t1 T) ∧
    ∫ z in tcyl x0 R t1 T, (max (k - v z) 0) ^ s ≤
      w ^ s * volume.real ({z | v z < k} ∩ tcyl x0 R t1 T) := by
  have hsub : tcyl x0 R t1 T ⊆ cube x0 (2 * ρ) ×ˢ Icc t1 (t1 + T) :=
    prod_mono (cube_mono hR) Ioc_subset_Icc_self
  have hc : ContinuousOn (fun z => (max (k - v z) 0) ^ s) (tcyl x0 R t1 T) := by
    have h1 : ContinuousOn (fun z => max (k - v z) 0) (tcyl x0 R t1 T) :=
      (continuousOn_const.sub (h.continuousOn_tcyl hR)).sup continuousOn_const
    exact h1.rpow_const (fun _ _ => Or.inr hs.le)
  have hb : ∀ z ∈ tcyl x0 R t1 T, (max (k - v z) 0) ^ s ≤ w ^ s := fun z hz =>
    Real.rpow_le_rpow (le_max_right _ _) (h.F_le hk hw (hsub hz)) hs.le
  have hint : IntegrableOn (fun z => (max (k - v z) 0) ^ s) (tcyl x0 R t1 T) :=
    integrableOn_tcyl_of_bounded hR0 hT hc (fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]; exact hb z hz)
  refine ⟨hint, setIntegral_le_mul_measure (measurableSet_tcyl x0 R t1 T)
    (volume_tcyl_lt_top x0 hR0 hT t1)
    (nullMeasurableSet_lt_of_continuousOn (measurableSet_tcyl x0 R t1 T)
      (h.continuousOn_tcyl hR) k) (by positivity) hint hb ?_⟩
  intro z _ hz
  simp only [mem_setOf_eq, not_lt] at hz
  rw [max_eq_right (by linarith), Real.zero_rpow hs.ne']

/-- `∫_{K_R} (k - v(·,t₁))_+^s ≤ w^s |[v(·,t₁) ≤ μ + w] ∩ K_R|`. -/
lemma DGHyp.integral_slice_le (h : DGHyp N p ν γE γS v gr x0 t1 ρ T μ) {k R s : ℝ}
    (hk : k ≤ μ + w) (hw : 0 ≤ w) (hR0 : 0 < R) (hR : R ≤ 2 * ρ) (hT : 0 ≤ T) (hs : 0 < s) :
    ∫ x in cube x0 R, (max (k - v (x, t1)) 0) ^ s ≤
      w ^ s * volume.real ({x | v (x, t1) ≤ μ + w} ∩ cube x0 (2 * ρ)) := by
  have hmem : ∀ x ∈ cube x0 R, ((x, t1) : SpT N) ∈ cube x0 (2 * ρ) ×ˢ Icc t1 (t1 + T) :=
    fun x hx => ⟨cube_mono hR hx, le_rfl, by linarith⟩
  have hc : ContinuousOn (fun x => (max (k - v (x, t1)) 0) ^ s) (cube x0 R) := by
    have h1 : ContinuousOn (fun x => max (k - v (x, t1)) 0) (cube x0 R) :=
      (continuousOn_const.sub (h.continuousOn_slice hR hT)).sup continuousOn_const
    exact h1.rpow_const (fun _ _ => Or.inr hs.le)
  have hb : ∀ x ∈ cube x0 R, (max (k - v (x, t1)) 0) ^ s ≤ w ^ s := fun x hx =>
    Real.rpow_le_rpow (le_max_right _ _) (h.F_le hk hw (hmem x hx)) hs.le
  have hint : IntegrableOn (fun x => (max (k - v (x, t1)) 0) ^ s) (cube x0 R) :=
    integrableOn_cube_of_bounded hR0 hc (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]; exact hb x hx)
  have h1 := setIntegral_cube_le_mul_measure (measurableSet_cube x0 R) (volume_cube_lt_top x0 hR0)
    (nullMeasurableSet_le_of_continuousOn' (measurableSet_cube x0 R)
      (h.continuousOn_slice hR hT) (μ + w)) (by positivity) hint hb (by
      intro x _ hx
      simp only [mem_setOf_eq, not_le] at hx
      rw [max_eq_right (by linarith), Real.zero_rpow hs.ne'])
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply measureReal_mono (inter_subset_inter_right _ (cube_mono hR))
    (measure_ne_top_of_subset inter_subset_right (volume_cube_lt_top x0 (by linarith)).ne)

/-- The measures `|A_n| = |[v < k_n] ∩ Q_n|`. -/
noncomputable def dga (v : SpT N → ℝ) (x0 : Sp N) (t1 ρ T μ w : ℝ) (n : ℕ) : ℝ :=
  volume.real ({z | v z < dgk μ w n} ∩ tcyl x0 (dgr ρ n) t1 T)

lemma dga_nonneg (n : ℕ) : 0 ≤ dga v x0 t1 ρ T μ w n := measureReal_nonneg

/-- **One step of the De Giorgi iteration** (second alternative): the energy estimate, the
initial-time absorption, the parabolic Sobolev inequality and Markov's inequality give
`|A_{n+1}| ≤ (2^{n+2}/w)^q · 2γ_S B_n^{1+p/N}` with `B_n = γ_E (2^p)^{n+3} ρ^{-p} w^p |A_n|`. -/
lemma DGHyp.step (h : DGHyp N p ν γE γS v gr x0 t1 ρ T μ) (hN : 1 ≤ N) (hp : 2 < p)
    (hγE : 1 ≤ γE) (hγS : 0 < γS) (hν : 0 < ν) (hρ : 0 < ρ) (hT : 0 < T) (hw : 0 < w)
    (hw1 : w ≤ 1) {c1 X : ℝ}
    (hm0 : volume.real ({x | v (x, t1) ≤ μ + w} ∩ cube x0 (2 * ρ)) ≤
      c1 * w ^ (((N : ℝ) + 2 * p) / p) * volume.real (cube x0 (2 * ρ)))
    (hc1 : 2 * max 1 ν * c1 * w ^ (1 + ((N : ℝ) + 2 * p) / p) * (4 * ρ) ^ N ≤
      ρ ^ (-p) * w ^ p * X * ((2 * ρ) ^ N * T))
    (n : ℕ) (halt : X * volume.real (tcyl x0 ρ t1 T) < dga v x0 t1 ρ T μ w n) :
    dga v x0 t1 ρ T μ w (n + 1) ≤ (2 ^ (n + 2) / w) ^ (p * (N + 2) / N) *
      (2 * γS * (γE * ((2 : ℝ) ^ p) ^ (n + 3) * ρ ^ (-p) * w ^ p * dga v x0 t1 ρ T μ w n) ^
        (1 + p / N)) := by
  have hp0 : 0 < p := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set k := dgk μ w n with hk
  set an := dga v x0 t1 ρ T μ w n with han
  have han0 : 0 ≤ an := dga_nonneg n
  have hkle : k ≤ μ + w := dgk_le hw n
  have hRn := dgr_le hρ n
  have hRn0 := dgr_pos hρ n
  have hsub1 := dgr_sub_dgrt ρ n
  have hsub2 := dgrt_sub_dgr ρ n
  have hpos4 : 0 < ρ / 2 ^ (n + 2) := by positivity
  have hrt0 : ρ ≤ dgrt ρ n := by
    simp only [dgrt]; have : 0 ≤ 3 * ρ / 2 ^ (n + 2) := by positivity
    linarith
  have hrtR : dgrt ρ n < dgr ρ n := by linarith
  have hr1rt : dgr ρ (n + 1) < dgrt ρ n := by linarith
  have hr1ρ : ρ ≤ dgr ρ (n + 1) := le_dgr hρ (n + 1)
  set P2 := (2 : ℝ) ^ p with hP2
  have hP2pos : 0 < P2 := by positivity
  have hP2ge : 1 ≤ P2 := Real.one_le_rpow (by norm_num) hp0.le
  -- the integral `∫_{Q_n} F^p`
  obtain ⟨hintp, hIp⟩ := h.integral_tcyl_le hkle hw.le hRn0 hRn hT.le hp0
  have hIpA : ∫ z in tcyl x0 (dgr ρ n) t1 T, (max (k - v z) 0) ^ p ≤ w ^ p * an := hIp
  -- the slice integrals at `t₁`
  set m0 := volume.real ({x | v (x, t1) ≤ μ + w} ∩ cube x0 (2 * ρ)) with hm0def
  have hm0nn : 0 ≤ m0 := measureReal_nonneg
  have hS2 : ∫ x in cube x0 (dgr ρ n), (max (k - v (x, t1)) 0) ^ 2 ≤ w ^ 2 * m0 := by
    have := h.integral_slice_le hkle hw.le hRn0 hRn hT.le (by norm_num : (0:ℝ) < 2)
    simp only [Real.rpow_two] at this
    exact this
  have hS1 : ∫ x in cube x0 (dgr ρ n), max (k - v (x, t1)) 0 ≤ w * m0 := by
    have := h.integral_slice_le hkle hw.le hRn0 hRn hT.le (by norm_num : (0:ℝ) < 1)
    simp only [Real.rpow_one] at this
    exact this
  -- the initial term is absorbed
  have hvolρ : volume.real (tcyl x0 ρ t1 T) = (2 * ρ) ^ N * T := volume_real_tcyl x0 hρ hT.le t1
  have hvol2ρ : volume.real (cube x0 (2 * ρ)) = (4 * ρ) ^ N := by
    rw [volume_real_cube x0 (by positivity)]; ring_nf
  have hinit : w ^ 2 * m0 + ν * (w * m0) ≤ ρ ^ (-p) * w ^ p * an := by
    have h11 : (1 : ℝ) ≤ max 1 ν := le_max_left _ _
    have hν1 : ν ≤ max 1 ν := le_max_right _ _
    have hw2 : w ^ 2 ≤ w := by nlinarith
    have hwm : 0 ≤ w * m0 := by positivity
    have e1 : w ^ 2 * m0 + ν * (w * m0) ≤ 2 * max 1 ν * (w * m0) := by
      have : w ^ 2 * m0 ≤ w * m0 := mul_le_mul_of_nonneg_right hw2 hm0nn
      have : ν * (w * m0) ≤ max 1 ν * (w * m0) := mul_le_mul_of_nonneg_right hν1 hwm
      have : w * m0 ≤ max 1 ν * (w * m0) := le_mul_of_one_le_left hwm h11
      linarith
    have e2 : 2 * max 1 ν * (w * m0) ≤ 2 * max 1 ν * c1 * w ^ (1 + ((N : ℝ) + 2 * p) / p) *
        (4 * ρ) ^ N := by
      rw [hvol2ρ] at hm0
      have h1 : w * m0 ≤ w * (c1 * w ^ (((N : ℝ) + 2 * p) / p) * (4 * ρ) ^ N) :=
        mul_le_mul_of_nonneg_left hm0 hw.le
      have e : w * (c1 * w ^ (((N : ℝ) + 2 * p) / p) * (4 * ρ) ^ N) =
          c1 * w ^ (1 + ((N : ℝ) + 2 * p) / p) * (4 * ρ) ^ N := by
        rw [Real.rpow_add hw, Real.rpow_one]; ring
      rw [e] at h1
      have h2 : (0 : ℝ) ≤ 2 * max 1 ν := by positivity
      calc 2 * max 1 ν * (w * m0) ≤ 2 * max 1 ν * (c1 * w ^ (1 + ((N : ℝ) + 2 * p) / p) *
            (4 * ρ) ^ N) := mul_le_mul_of_nonneg_left h1 h2
        _ = 2 * max 1 ν * c1 * w ^ (1 + ((N : ℝ) + 2 * p) / p) * (4 * ρ) ^ N := by ring
    have e3 : ρ ^ (-p) * w ^ p * X * ((2 * ρ) ^ N * T) ≤ ρ ^ (-p) * w ^ p * an := by
      rw [← hvolρ, mul_assoc]
      exact mul_le_mul_of_nonneg_left halt.le (by positivity)
    linarith
  -- the energy estimate on `K_{ρ̃_n} ⊂ K_{ρ_n}`
  obtain ⟨hE1, hEint, hE2⟩ := h.energy k (dgrt ρ n) (dgr ρ n) hrt0 hrtR hRn
  set Bn := γE * P2 ^ (n + 3) * ρ ^ (-p) * w ^ p * an with hBn
  have hBn0 : 0 ≤ Bn := by positivity
  have hA0 : 0 ≤ ρ ^ (-p) * w ^ p * an := by positivity
  have hP3 : P2 ^ (n + 2) + 1 ≤ P2 ^ (n + 3) := by
    have h1 : 1 ≤ P2 ^ (n + 2) := one_le_pow₀ hP2ge
    have h2 : P2 ^ (n + 3) = P2 * P2 ^ (n + 2) := by ring
    have h3 : (2 : ℝ) ≤ P2 := by
      rw [hP2]; calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
        _ ≤ 2 ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    nlinarith
  have hRHS : dgRHS p ν γE v x0 t1 T k (dgrt ρ n) (dgr ρ n) ≤ Bn := by
    unfold dgRHS
    rw [hsub1, div_two_pow_rpow_neg hρ]
    have hγE0 : 0 ≤ γE := by linarith
    have hX1 : (P2 ^ (n + 2) * ρ ^ (-p)) * (∫ z in tcyl x0 (dgr ρ n) t1 T, (max (k - v z) 0) ^ p) ≤
        P2 ^ (n + 2) * ρ ^ (-p) * (w ^ p * an) :=
      mul_le_mul_of_nonneg_left hIpA (by positivity)
    have hν' : ν * ∫ x in cube x0 (dgr ρ n), max (k - v (x, t1)) 0 ≤ ν * (w * m0) :=
      mul_le_mul_of_nonneg_left hS1 hν.le
    have hsum : (P2 ^ (n + 2) * ρ ^ (-p)) * (∫ z in tcyl x0 (dgr ρ n) t1 T, (max (k - v z) 0) ^ p) +
        (∫ x in cube x0 (dgr ρ n), (max (k - v (x, t1)) 0) ^ 2) +
        ν * ∫ x in cube x0 (dgr ρ n), max (k - v (x, t1)) 0 ≤
        P2 ^ (n + 3) * (ρ ^ (-p) * w ^ p * an) := by
      have e : P2 ^ (n + 2) * ρ ^ (-p) * (w ^ p * an) = P2 ^ (n + 2) * (ρ ^ (-p) * w ^ p * an) := by
        ring
      have h3 : (P2 ^ (n + 2) + 1) * (ρ ^ (-p) * w ^ p * an) ≤ P2 ^ (n + 3) * (ρ ^ (-p) * w ^ p * an) :=
        mul_le_mul_of_nonneg_right hP3 hA0
      calc (P2 ^ (n + 2) * ρ ^ (-p)) * (∫ z in tcyl x0 (dgr ρ n) t1 T, (max (k - v z) 0) ^ p) +
            (∫ x in cube x0 (dgr ρ n), (max (k - v (x, t1)) 0) ^ 2) +
            ν * ∫ x in cube x0 (dgr ρ n), max (k - v (x, t1)) 0
          ≤ P2 ^ (n + 2) * ρ ^ (-p) * (w ^ p * an) + w ^ 2 * m0 + ν * (w * m0) := by
            exact add_le_add (add_le_add hX1 hS2) hν'
        _ ≤ P2 ^ (n + 2) * (ρ ^ (-p) * w ^ p * an) + ρ ^ (-p) * w ^ p * an := by
            rw [e]; linarith [hinit]
        _ = (P2 ^ (n + 2) + 1) * (ρ ^ (-p) * w ^ p * an) := by ring
        _ ≤ P2 ^ (n + 3) * (ρ ^ (-p) * w ^ p * an) := h3
    calc γE * ((P2 ^ (n + 2) * ρ ^ (-p)) * (∫ z in tcyl x0 (dgr ρ n) t1 T, (max (k - v z) 0) ^ p) +
          (∫ x in cube x0 (dgr ρ n), (max (k - v (x, t1)) 0) ^ 2) +
          ν * ∫ x in cube x0 (dgr ρ n), max (k - v (x, t1)) 0)
        ≤ γE * (P2 ^ (n + 3) * (ρ ^ (-p) * w ^ p * an)) := mul_le_mul_of_nonneg_left hsum hγE0
      _ = Bn := by rw [hBn]; ring
  -- the Sobolev inequality on `K_{ρ_{n+1}} ⊂ K_{ρ̃_n}`
  have hsob := h.sobolev k (dgr ρ (n + 1)) (dgrt ρ n) Bn Bn hr1ρ hr1rt
    (hrtR.le.trans hRn) hBn0 (fun t ht => (hE1 t ht).trans hRHS) (hE2.trans hRHS)
  rw [hsub2, div_two_pow_rpow_neg hρ] at hsob
  have hrt0' : 0 < dgrt ρ n := lt_of_lt_of_le hρ hrt0
  obtain ⟨-, hIpt⟩ := h.integral_tcyl_le hkle hw.le hrt0' (hrtR.le.trans hRn) hT.le hp0
  have hmono_a : volume.real ({z | v z < k} ∩ tcyl x0 (dgrt ρ n) t1 T) ≤ an := by
    exact measureReal_mono (inter_subset_inter_right _ (prod_mono (cube_mono hrtR.le) le_rfl))
      (measure_ne_top_of_subset inter_subset_right (volume_tcyl_lt_top x0 hRn0 hT.le t1).ne)
  have hsecond : P2 ^ (n + 2) * ρ ^ (-p) *
      ∫ z in tcyl x0 (dgrt ρ n) t1 T, (max (k - v z) 0) ^ p ≤ Bn := by
    have h1 : ∫ z in tcyl x0 (dgrt ρ n) t1 T, (max (k - v z) 0) ^ p ≤ w ^ p * an :=
      hIpt.trans (mul_le_mul_of_nonneg_left hmono_a (by positivity))
    have h2 : P2 ^ (n + 2) ≤ γE * P2 ^ (n + 3) := by
      have h3 : P2 ^ (n + 2) ≤ P2 ^ (n + 3) := pow_le_pow_right₀ hP2ge (by omega)
      exact h3.trans (le_mul_of_one_le_left (by positivity) hγE)
    have hA0' : 0 ≤ w ^ p * an := by positivity
    calc P2 ^ (n + 2) * ρ ^ (-p) * ∫ z in tcyl x0 (dgrt ρ n) t1 T, (max (k - v z) 0) ^ p
        ≤ P2 ^ (n + 2) * ρ ^ (-p) * (w ^ p * an) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ γE * P2 ^ (n + 3) * ρ ^ (-p) * (w ^ p * an) := by
          apply mul_le_mul_of_nonneg_right _ hA0'
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = Bn := by rw [hBn]; ring
  have hq : ∫ z in tcyl x0 (dgr ρ (n + 1)) t1 T, (max (k - v z) 0) ^ (p * (N + 2) / N) ≤
      2 * γS * Bn ^ (1 + p / N) := by
    refine hsob.trans ?_
    rw [Real.rpow_add' hBn0 (by positivity), Real.rpow_one]
    have h1 : γS * (Bn + P2 ^ (n + 2) * ρ ^ (-p) *
        ∫ z in tcyl x0 (dgrt ρ n) t1 T, (max (k - v z) 0) ^ p) ≤ γS * (2 * Bn) := by
      apply mul_le_mul_of_nonneg_left _ hγS.le; linarith
    have hBα : 0 ≤ Bn ^ (p / N) := Real.rpow_nonneg hBn0 _
    calc γS * (Bn + P2 ^ (n + 2) * ρ ^ (-p) *
          ∫ z in tcyl x0 (dgrt ρ n) t1 T, (max (k - v z) 0) ^ p) * Bn ^ (p / N)
        ≤ γS * (2 * Bn) * Bn ^ (p / N) := mul_le_mul_of_nonneg_right h1 hBα
      _ = 2 * γS * (Bn * Bn ^ (p / N)) := by ring
  -- Markov's inequality
  set q := p * (N + 2) / N with hqdef
  have hq0 : 0 < q := by positivity
  set c := (w / 2 ^ (n + 2)) ^ q with hc
  have hc0 : 0 < c := by positivity
  have hr10 : 0 < dgr ρ (n + 1) := dgr_pos hρ (n + 1)
  obtain ⟨hintq, -⟩ := h.integral_tcyl_le hkle hw.le hr10 (dgr_le hρ (n + 1)) hT.le hq0
  have hmk := markov_on (measurableSet_tcyl x0 (dgr ρ (n + 1)) t1 T)
    (fun z _ => Real.rpow_nonneg (le_max_right (k - v z) 0) q) hintq c
  have hsubA : {z | v z < dgk μ w (n + 1)} ∩ tcyl x0 (dgr ρ (n + 1)) t1 T ⊆
      {z | c ≤ (max (k - v z) 0) ^ q} ∩ tcyl x0 (dgr ρ (n + 1)) t1 T := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨?_, hz2⟩
    simp only [mem_setOf_eq] at hz1 ⊢
    apply Real.rpow_le_rpow (by positivity) _ hq0.le
    have hsub := dgk_sub μ w n
    rw [← hk] at hsub
    exact le_max_of_le_left (by linarith)
  have hAle : dga v x0 t1 ρ T μ w (n + 1) ≤
      volume.real ({z | c ≤ (max (k - v z) 0) ^ q} ∩ tcyl x0 (dgr ρ (n + 1)) t1 T) :=
    measureReal_mono hsubA (measure_ne_top_of_subset inter_subset_right
      (volume_tcyl_lt_top x0 hr10 hT.le t1).ne)
  have hc_inv : c⁻¹ = (2 ^ (n + 2) / w) ^ q := by
    rw [hc, ← Real.inv_rpow (by positivity), inv_div]
  calc dga v x0 t1 ρ T μ w (n + 1)
      ≤ volume.real ({z | c ≤ (max (k - v z) 0) ^ q} ∩ tcyl x0 (dgr ρ (n + 1)) t1 T) := hAle
    _ = c⁻¹ * (c * volume.real ({z | c ≤ (max (k - v z) 0) ^ q} ∩
          tcyl x0 (dgr ρ (n + 1)) t1 T)) := by field_simp
    _ ≤ c⁻¹ * (2 * γS * Bn ^ (1 + p / N)) :=
        mul_le_mul_of_nonneg_left (hmk.trans hq) (by positivity)
    _ = (2 ^ (n + 2) / w) ^ q * (2 * γS * Bn ^ (1 + p / N)) := by rw [hc_inv]

lemma pow_rpow_comm' {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (y : ℝ) : (x ^ m) ^ y = (x ^ y) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hx, mul_comm]

lemma dgb_gt_one (hN : 1 ≤ N) (hp : 0 < p) : 1 < dgb N p := by
  unfold dgb
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : 1 < (2 : ℝ) ^ (p * (N + 2) / N) := Real.one_lt_rpow (by norm_num) (by positivity)
  have h2 : 1 ≤ ((2 : ℝ) ^ p) ^ (1 + p / N) :=
    Real.one_le_rpow (Real.one_le_rpow (by norm_num) hp.le) (by positivity)
  nlinarith

/-- **The recursion** `Y_{n+1} ≤ C δ^{p/N} b^n Y_n^{1+p/N}` for `Y_n = |A_n| / |Q_ρ|`. -/
lemma dg_recursion {p γE γS δ w ρ T a a' : ℝ} (hN : 1 ≤ N) (hp : 2 < p) (hγE : 1 ≤ γE)
    (hγS : 0 < γS) (hδ : 0 < δ) (hw : 0 < w) (hρ : 0 < ρ) (hTdef : T = δ * w ^ (2 - p) * ρ ^ p)
    (ha : 0 ≤ a) (n : ℕ)
    (hstep : a' ≤ (2 ^ (n + 2) / w) ^ (p * (N + 2) / N) *
      (2 * γS * (γE * ((2 : ℝ) ^ p) ^ (n + 3) * ρ ^ (-p) * w ^ p * a) ^ (1 + p / N))) :
    a' / ((2 * ρ) ^ N * T) ≤ dgC N p γE γS * δ ^ (p / N) * dgb N p ^ n *
      (a / ((2 * ρ) ^ N * T)) ^ (1 + p / N) := by
  have hp0 : 0 < p := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set α := p / N with hα
  set q := p * (N + 2) / N with hq
  set V := (2 * ρ) ^ N * T with hV
  have hT : 0 < T := by rw [hTdef]; positivity
  have hV0 : 0 < V := by positivity
  set P2 := (2 : ℝ) ^ p with hP2
  have hP2 : 0 < P2 := by positivity
  set Y := a / V with hY
  have hY0 : 0 ≤ Y := div_nonneg ha hV0.le
  have haY : a = Y * V := by rw [hY]; field_simp
  -- expand the right-hand side of the step
  have e1 : (2 ^ (n + 2) / w) ^ q = (2 ^ q) ^ 2 * (2 ^ q) ^ n * w ^ (-q) := by
    rw [Real.div_rpow (by positivity) hw.le, pow_rpow_comm' (by norm_num), Real.rpow_neg hw.le,
      div_eq_mul_inv, pow_add]
    ring
  have e2 : (γE * P2 ^ (n + 3) * ρ ^ (-p) * w ^ p * a) ^ (1 + α) =
      γE ^ (1 + α) * ((P2 ^ (1 + α)) ^ 3 * (P2 ^ (1 + α)) ^ n) * (ρ ^ (-p) * w ^ p) ^ (1 + α) *
        (Y ^ (1 + α) * V * V ^ α) := by
    rw [haY]
    have hγ0 : 0 ≤ γE := by linarith
    rw [show γE * P2 ^ (n + 3) * ρ ^ (-p) * w ^ p * (Y * V) =
      γE * P2 ^ (n + 3) * (ρ ^ (-p) * w ^ p) * (Y * V) by ring]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hγ0 (by positivity), pow_rpow_comm' hP2.le, Real.mul_rpow hY0 hV0.le,
      Real.rpow_add' hV0.le (by positivity), Real.rpow_one, pow_add]
    ring
  have hscal := dg_scaling (p := p) (w := w) (ρ := ρ) (δ := δ) hN hw hρ hδ
  rw [← hTdef] at hscal
  -- combine
  have key : a' ≤ V * (dgC N p γE γS * δ ^ α * dgb N p ^ n * Y ^ (1 + α)) := by
    refine hstep.trans (le_of_eq ?_)
    rw [e1, e2]
    unfold dgC dgb
    rw [mul_pow]
    have hs : w ^ (-q) * (ρ ^ (-p) * w ^ p) ^ (1 + α) * V ^ α = 2 ^ p * δ ^ α := hscal
    calc (2 ^ q) ^ 2 * (2 ^ q) ^ n * w ^ (-q) * (2 * γS * (γE ^ (1 + α) *
          ((P2 ^ (1 + α)) ^ 3 * (P2 ^ (1 + α)) ^ n) * (ρ ^ (-p) * w ^ p) ^ (1 + α) *
          (Y ^ (1 + α) * V * V ^ α)))
        = V * (2 * γS * γE ^ (1 + α) * (2 ^ q) ^ 2 * (P2 ^ (1 + α)) ^ 3 *
            (w ^ (-q) * (ρ ^ (-p) * w ^ p) ^ (1 + α) * V ^ α) *
            ((2 ^ q) ^ n * (P2 ^ (1 + α)) ^ n) * Y ^ (1 + α)) := by ring
      _ = V * (2 * γS * γE ^ (1 + α) * (2 ^ q) ^ 2 * (P2 ^ (1 + α)) ^ 3 * (2 ^ p * δ ^ α) *
            ((2 ^ q) ^ n * (P2 ^ (1 + α)) ^ n) * Y ^ (1 + α)) := by rw [hs]
      _ = V * (2 * γS * γE ^ (1 + α) * (2 ^ q) ^ 2 * (P2 ^ (1 + α)) ^ 3 * 2 ^ p * δ ^ α *
            ((2 ^ q) ^ n * (P2 ^ (1 + α)) ^ n) * Y ^ (1 + α)) := by ring
  rw [div_le_iff₀ hV0]
  linarith [key]

variable {p ν γE γS : ℝ} {v : SpT N → ℝ} {gr : ℝ → SpT N → ℝ} {x0 : Sp N} {t1 ρ T μ w : ℝ}

/-- **The De Giorgi iteration (proof of Lemma 2.4, abstract form).** -/
theorem DGHyp.conclusion (h : DGHyp N p ν γE γS v gr x0 t1 ρ T μ) (hN : 1 ≤ N) (hp : 2 < p)
    (hγE : 1 ≤ γE) (hγS : 0 < γS) (hν : 0 < ν) (hρ : 0 < ρ) (hw : 0 < w) (hw1 : w ≤ 1)
    {δ c1 X : ℝ} (hδ : 0 < δ) (hTdef : T = δ * w ^ (2 - p) * ρ ^ p) (hX : 0 < X)
    (hm0 : volume.real ({x | v (x, t1) ≤ μ + w} ∩ cube x0 (2 * ρ)) ≤
      c1 * w ^ (((N : ℝ) + 2 * p) / p) * volume.real (cube x0 (2 * ρ)))
    (hc1 : 2 * max 1 ν * c1 * w ^ (1 + ((N : ℝ) + 2 * p) / p) * (4 * ρ) ^ N ≤
      ρ ^ (-p) * w ^ p * X * ((2 * ρ) ^ N * T))
    (hδsmall : (2 : ℝ) ^ N ≤ (dgC N p γE γS * δ ^ (p / N)) ^ (-(p / N)⁻¹) *
      dgb N p ^ (-((p / N) ^ 2)⁻¹))
    (h22 : volume.real ({z | v z ≤ μ + w / 2} ∩ tcyl x0 ρ t1 T) ≤
        X * volume.real (tcyl x0 ρ t1 T) →
      ∀ z ∈ cube x0 (ρ / 2) ×ˢ Ioc (t1 + (1 - 2 ^ (-p)) * T) (t1 + T), μ + w / 4 ≤ v z) :
    ∀ z ∈ cube x0 (ρ / 2) ×ˢ Ioc (t1 + (1 - 2 ^ (-p)) * T) (t1 + T), μ + w / 4 ≤ v z := by
  have hp0 : 0 < p := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hT : 0 < T := by rw [hTdef]; positivity
  by_cases halt : ∃ n, dga v x0 t1 ρ T μ w n ≤ X * volume.real (tcyl x0 ρ t1 T)
  · obtain ⟨n, hn⟩ := halt
    apply h22
    refine le_trans ?_ hn
    apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right
      (volume_tcyl_lt_top x0 (dgr_pos hρ n) hT.le t1).ne)
    rintro z ⟨hz1, hz2⟩
    refine ⟨?_, prod_mono (cube_mono (le_dgr hρ n)) le_rfl hz2⟩
    simp only [mem_setOf_eq] at hz1 ⊢
    exact lt_of_le_of_lt hz1 (lt_dgk hw n)
  push_neg at halt
  set V := (2 * ρ) ^ N * T with hV
  have hV0 : 0 < V := by positivity
  set Y : ℕ → ℝ := fun n => dga v x0 t1 ρ T μ w n / V with hY
  have hY0 : ∀ n, 0 ≤ Y n := fun n => div_nonneg (dga_nonneg n) hV0.le
  have hrec : ∀ n, Y (n + 1) ≤ dgC N p γE γS * δ ^ (p / N) * dgb N p ^ n * Y n ^ (1 + p / N) :=
    fun n => dg_recursion hN hp hγE hγS hδ hw hρ hTdef (dga_nonneg n) n
      (h.step hN hp hγE hγS hν hρ hT hw hw1 hm0 hc1 n (halt n))
  have hYstart : Y 0 ≤ 2 ^ N := by
    simp only [hY]
    rw [div_le_iff₀ hV0]
    have h1 : dga v x0 t1 ρ T μ w 0 ≤ volume.real (tcyl x0 (dgr ρ 0) t1 T) :=
      measureReal_mono inter_subset_right (volume_tcyl_lt_top x0 (dgr_pos hρ 0) hT.le t1).ne
    rw [volume_real_tcyl x0 (dgr_pos hρ 0) hT.le, dgr_zero] at h1
    calc dga v x0 t1 ρ T μ w 0 ≤ (2 * (2 * ρ)) ^ N * T := h1
      _ = 2 ^ N * V := by rw [hV, mul_pow]; ring
  have hlim := TauCeti.tendsto_atTop_zero_of_le_mul_pow_mul_rpow hY0 (dgb_gt_one hN hp0)
    (by positivity) (hYstart.trans hδsmall) hrec
  -- the sub-level set `[v < μ + w/2]` in `Q_ρ` is null
  have hnull : volume.real ({z | v z < μ + w / 2} ∩ tcyl x0 ρ t1 T) = 0 := by
    apply le_antisymm _ measureReal_nonneg
    have hbound : ∀ n, volume.real ({z | v z < μ + w / 2} ∩ tcyl x0 ρ t1 T) ≤ V * Y n := by
      intro n
      simp only [hY]
      rw [mul_div_cancel₀ _ hV0.ne']
      apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right
        (volume_tcyl_lt_top x0 (dgr_pos hρ n) hT.le t1).ne)
      rintro z ⟨hz1, hz2⟩
      exact ⟨lt_trans hz1 (lt_dgk hw n), prod_mono (cube_mono (le_dgr hρ n)) le_rfl hz2⟩
    have hlim' : Tendsto (fun n => V * Y n) atTop (𝓝 (V * 0)) := hlim.const_mul V
    rw [mul_zero] at hlim'
    exact ge_of_tendsto' hlim' hbound
  have hnull' : volume ({z | v z < μ + w / 2} ∩ tcyl x0 ρ t1 T) = 0 := by
    rwa [measureReal_eq_zero_iff (measure_ne_top_of_subset inter_subset_right
      (volume_tcyl_lt_top x0 hρ hT.le t1).ne)] at hnull
  have hpt := le_of_volume_lt_eq_zero hρ (by linarith) hT h.cont hnull'
  rintro ⟨x, t⟩ ⟨hx, ht1, ht2⟩
  have h2p : 0 ≤ (1 - (2 : ℝ) ^ (-p)) * T := by
    have : (2 : ℝ) ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have : 0 ≤ 1 - (2 : ℝ) ^ (-p) := by linarith
    positivity
  have hmem : ((x, t) : SpT N) ∈ tcyl x0 ρ t1 T := by
    refine ⟨cube_mono (by linarith) hx, ?_, ht2⟩
    simp only at ht1 ⊢; linarith
  have := hpt _ hmem
  linarith

end Core

end StefanModulus
