/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Cited
import TauCeti.Analysis.SpecificLimits.FastGeometric

/-!
# Measure-theoretic tools for the De Giorgi iteration

Elementary facts used in the proof of Lemma 2.4:

* volumes of cubes and space-time cylinders;
* Markov's inequality on a cylinder;
* bounds of set integrals of bounded functions by measures of level sets;
* a continuous function whose sub-level set in a cylinder is null is bounded below on the
  cylinder.
-/

namespace StefanModulus

open MeasureTheory Set Real Filter Topology

variable {N : ℕ}

/-- The space-time cylinder `K_r(x₀) × (t₁, t₁ + T]`. -/
def tcyl (x0 : Sp N) (r t1 T : ℝ) : Set (SpT N) := cube x0 r ×ˢ Ioc t1 (t1 + T)

lemma measurableSet_cube (x0 : Sp N) (r : ℝ) : MeasurableSet (cube x0 r) :=
  (isOpen_cube x0 r).measurableSet

lemma measurableSet_tcyl (x0 : Sp N) (r t1 T : ℝ) : MeasurableSet (tcyl x0 r t1 T) :=
  (measurableSet_cube x0 r).prod measurableSet_Ioc

lemma volume_cube (x0 : Sp N) {r : ℝ} (hr : 0 < r) :
    volume (cube x0 r) = ENNReal.ofReal ((2 * r) ^ N) := by
  simp only [cube]; rw [Real.volume_pi_ball _ hr, Fintype.card_fin]

lemma volume_real_cube (x0 : Sp N) {r : ℝ} (hr : 0 < r) :
    volume.real (cube x0 r) = (2 * r) ^ N := by
  rw [Measure.real, volume_cube x0 hr, ENNReal.toReal_ofReal (by positivity)]

lemma volume_tcyl (x0 : Sp N) {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (t1 : ℝ) :
    volume (tcyl x0 r t1 T) = ENNReal.ofReal ((2 * r) ^ N * T) := by
  rw [tcyl, Measure.volume_eq_prod, Measure.prod_prod, volume_cube x0 hr, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma volume_real_tcyl (x0 : Sp N) {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (t1 : ℝ) :
    volume.real (tcyl x0 r t1 T) = (2 * r) ^ N * T := by
  rw [Measure.real, volume_tcyl x0 hr hT, ENNReal.toReal_ofReal (by positivity)]

lemma volume_tcyl_lt_top (x0 : Sp N) {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (t1 : ℝ) :
    volume (tcyl x0 r t1 T) < ⊤ := by
  rw [volume_tcyl x0 hr hT]; exact ENNReal.ofReal_lt_top

lemma volume_cube_lt_top (x0 : Sp N) {r : ℝ} (hr : 0 < r) : volume (cube x0 r) < ⊤ := by
  rw [volume_cube x0 hr]; exact ENNReal.ofReal_lt_top

/-- Integrability of a function continuous and bounded on a cylinder. -/
lemma integrableOn_tcyl_of_bounded {f : SpT N → ℝ} {x0 : Sp N} {r t1 T C : ℝ} (hr : 0 < r)
    (hT : 0 ≤ T) (hf : ContinuousOn f (tcyl x0 r t1 T))
    (hb : ∀ z ∈ tcyl x0 r t1 T, ‖f z‖ ≤ C) : IntegrableOn f (tcyl x0 r t1 T) := by
  haveI : IsFiniteMeasure (volume.restrict (tcyl x0 r t1 T)) :=
    isFiniteMeasure_restrict.mpr (volume_tcyl_lt_top x0 hr hT t1).ne
  exact Integrable.of_bound (hf.aestronglyMeasurable (μ := volume) (measurableSet_tcyl x0 r t1 T)) C
    ((ae_restrict_iff' (measurableSet_tcyl x0 r t1 T)).mpr (Eventually.of_forall hb))

/-- Integrability of a function continuous and bounded on a cube. -/
lemma integrableOn_cube_of_bounded {f : Sp N → ℝ} {x0 : Sp N} {r C : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (cube x0 r)) (hb : ∀ x ∈ cube x0 r, ‖f x‖ ≤ C) :
    IntegrableOn f (cube x0 r) := by
  haveI : IsFiniteMeasure (volume.restrict (cube x0 r)) :=
    isFiniteMeasure_restrict.mpr (volume_cube_lt_top x0 hr).ne
  exact Integrable.of_bound (hf.aestronglyMeasurable (μ := volume) (measurableSet_cube x0 r)) C
    ((ae_restrict_iff' (measurableSet_cube x0 r)).mpr (Eventually.of_forall hb))

/-- **Markov's inequality** on a measurable set `S` of finite measure. -/
lemma markov_on {f : SpT N → ℝ} {S : Set (SpT N)} (hS : MeasurableSet S)
    (hf0 : ∀ z ∈ S, 0 ≤ f z) (hf : IntegrableOn f S) (c : ℝ) :
    c * volume.real ({z | c ≤ f z} ∩ S) ≤ ∫ z in S, f z := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict S)
    ((ae_restrict_iff' hS).mpr (Eventually.of_forall hf0)) hf c
  rwa [Measure.real, Measure.restrict_apply' hS] at h

/-- Set integral of a function bounded by `B` and vanishing off `A` is at most
`B · |A ∩ S|`. -/
lemma setIntegral_le_mul_measure {f : SpT N → ℝ} {S A : Set (SpT N)} (hS : MeasurableSet S)
    (hSfin : volume S < ⊤) (hA : NullMeasurableSet A (volume.restrict S)) {B : ℝ} (hB : 0 ≤ B)
    (hf : IntegrableOn f S) (hfB : ∀ z ∈ S, f z ≤ B) (hf0 : ∀ z ∈ S, z ∉ A → f z ≤ 0) :
    ∫ z in S, f z ≤ B * volume.real (A ∩ S) := by
  have hle : ∀ z ∈ S, f z ≤ A.indicator (fun _ => B) z := by
    intro z hz
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA]; exact hfB z hz
    · rw [indicator_of_notMem hzA]; exact hf0 z hz hzA
  have hint : IntegrableOn (A.indicator fun _ => B) S := by
    apply Integrable.indicator₀ _ hA
    exact integrableOn_const hSfin.ne
  calc ∫ z in S, f z ≤ ∫ z in S, A.indicator (fun _ => B) z :=
        setIntegral_mono_on hf hint hS hle
    _ = B * volume.real (A ∩ S) := by
        rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_comm,
          Measure.real, Measure.restrict_apply₀' hS.nullMeasurableSet]
        rfl

/-- Same on cubes. -/
lemma setIntegral_cube_le_mul_measure {f : Sp N → ℝ} {S A : Set (Sp N)} (hS : MeasurableSet S)
    (hSfin : volume S < ⊤) (hA : NullMeasurableSet A (volume.restrict S)) {B : ℝ} (hB : 0 ≤ B)
    (hf : IntegrableOn f S) (hfB : ∀ x ∈ S, f x ≤ B) (hf0 : ∀ x ∈ S, x ∉ A → f x ≤ 0) :
    ∫ x in S, f x ≤ B * volume.real (A ∩ S) := by
  have hle : ∀ x ∈ S, f x ≤ A.indicator (fun _ => B) x := by
    intro x hx
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]; exact hfB x hx
    · rw [indicator_of_notMem hxA]; exact hf0 x hx hxA
  have hint : IntegrableOn (A.indicator fun _ => B) S := by
    apply Integrable.indicator₀ _ hA
    exact integrableOn_const hSfin.ne
  calc ∫ x in S, f x ≤ ∫ x in S, A.indicator (fun _ => B) x :=
        setIntegral_mono_on hf hint hS hle
    _ = B * volume.real (A ∩ S) := by
        rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_comm,
          Measure.real, Measure.restrict_apply₀' hS.nullMeasurableSet]
        rfl

/-- Sub-level sets of a function continuous on `S` are null-measurable for `volume.restrict S`. -/
lemma nullMeasurableSet_lt_of_continuousOn {f : SpT N → ℝ} {S : Set (SpT N)}
    (hS : MeasurableSet S) (hf : ContinuousOn f S) (c : ℝ) :
    NullMeasurableSet {z | f z < c} (volume.restrict S) := by
  have h := (hf.aestronglyMeasurable (μ := volume) hS).aemeasurable
  exact nullMeasurableSet_lt h aemeasurable_const

lemma nullMeasurableSet_le_of_continuousOn {f : SpT N → ℝ} {S : Set (SpT N)}
    (hS : MeasurableSet S) (hf : ContinuousOn f S) (c : ℝ) :
    NullMeasurableSet {z | f z ≤ c} (volume.restrict S) := by
  have h := (hf.aestronglyMeasurable (μ := volume) hS).aemeasurable
  exact nullMeasurableSet_le h aemeasurable_const

lemma nullMeasurableSet_le_of_continuousOn' {f : Sp N → ℝ} {S : Set (Sp N)}
    (hS : MeasurableSet S) (hf : ContinuousOn f S) (c : ℝ) :
    NullMeasurableSet {x | f x ≤ c} (volume.restrict S) := by
  have h := (hf.aestronglyMeasurable (μ := volume) hS).aemeasurable
  exact nullMeasurableSet_le h aemeasurable_const

/-- **A continuous function whose strict sub-level set in a cylinder is null is bounded below
on the cylinder.** -/
lemma le_of_volume_lt_eq_zero {f : SpT N → ℝ} {x0 : Sp N} {r R t1 T c : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) (hT : 0 < T)
    (hf : ContinuousOn f (cube x0 R ×ˢ Icc t1 (t1 + T)))
    (h0 : volume ({z | f z < c} ∩ tcyl x0 r t1 T) = 0) :
    ∀ z ∈ tcyl x0 r t1 T, c ≤ f z := by
  rintro ⟨x, t⟩ ⟨hx, ht1, ht2⟩
  by_contra hlt
  push_neg at hlt
  have hD : ((x, t) : SpT N) ∈ cube x0 R ×ˢ Icc t1 (t1 + T) :=
    ⟨cube_mono hrR hx, ht1.le, ht2⟩
  have hcw := hf (x, t) hD
  have hev : ∀ᶠ y in 𝓝[cube x0 R ×ˢ Icc t1 (t1 + T)] ((x, t) : SpT N), f y < c :=
    hcw.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨η, hη, hball⟩ := hev
  have hxr : dist x x0 < r := hx
  set s := min (η / 2) ((r - dist x x0) / 2) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by linarith)
  set τ := min (η / 2) ((t - t1) / 2) with hτ
  have hτ0 : 0 < τ := lt_min (by linarith) (by simp only at ht1; linarith)
  set B : Set (SpT N) := Metric.ball x s ×ˢ Ioo (t - τ) t with hB
  have hBsub : B ⊆ {z | f z < c} ∩ tcyl x0 r t1 T := by
    rintro ⟨y, τ'⟩ ⟨hy, hτ1, hτ2⟩
    simp only at hτ1 hτ2 ht1 ht2
    have hyx : dist y x < s := hy
    have hyx0 : dist y x0 < r := by
      have := dist_triangle y x x0
      have : s ≤ (r - dist x x0) / 2 := min_le_right _ _
      linarith
    have hτle : τ ≤ (t - t1) / 2 := min_le_right _ _
    have hτη : τ ≤ η / 2 := min_le_left _ _
    have hsη : s ≤ η / 2 := min_le_left _ _
    refine ⟨?_, hyx0, by linarith, by linarith⟩
    refine hball ?_ ⟨cube_mono hrR hyx0, by linarith, by linarith⟩
    rw [Prod.dist_eq]
    simp only [Real.dist_eq]
    apply max_lt (by linarith)
    rw [abs_lt]; constructor <;> linarith
  have hBpos : 0 < volume B := by
    rw [hB, Measure.volume_eq_prod, Measure.prod_prod]
    apply ENNReal.mul_pos
    · exact (Metric.measure_ball_pos volume x hs0).ne'
    · rw [Real.volume_Ioo]; simp [hτ0]
  have := measure_mono hBsub (μ := volume)
  rw [h0] at this
  exact absurd (le_antisymm this (zero_le)) hBpos.ne'

end StefanModulus
