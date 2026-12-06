/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The maximal monotone graph `β` of the Stefan problem and its regularisation

* `stefanGraph ν s = β(s)` from (1.2): `{s}` for `s > 0`, `[-ν, 0]` for `s = 0`,
  `{s - ν}` for `s < 0` (`ν > 0` is the latent heat);
* `Hε ε s = H_ε(s)`: `0` for `s > 0`, `s/ε` for `-ε ≤ s ≤ 0`, `-1` for `s < -ε`;
* `βε ν ε s = β_ε(s) = s + ν H_ε(s)`, the mollification used in (2.2).

We prove the structural facts used in the paper: `β` is a (strictly) monotone graph, `β_ε` is
strictly increasing, `β_ε` is a selection of `β` away from `[-ε, 0)`, `β_ε → β` as `ε → 0`, and
the scaling identities `β_ν(M s) = M β_{ν/M}(s)`, `β_{ν,ε}(M s) = M β_{ν/M, ε/M}(s)` that allow
the normalisation `v = u/M` of Section 4.6.
-/

namespace StefanModulus

open Set

/-- The maximal monotone graph `β(s)` of (1.2). -/
noncomputable def stefanGraph (ν s : ℝ) : Set ℝ :=
  if 0 < s then {s} else if s = 0 then Icc (-ν) 0 else {s - ν}

/-- The regularised Heaviside function `H_ε`. -/
noncomputable def Hε (ε s : ℝ) : ℝ :=
  if 0 < s then 0 else if -ε ≤ s then s / ε else -1

/-- The mollification `β_ε(s) = s + ν H_ε(s)` of the graph `β`. -/
noncomputable def βε (ν ε s : ℝ) : ℝ := s + ν * Hε ε s

lemma stefanGraph_of_pos {ν s : ℝ} (hs : 0 < s) : stefanGraph ν s = {s} := by
  simp [stefanGraph, hs]

lemma stefanGraph_zero (ν : ℝ) : stefanGraph ν 0 = Icc (-ν) 0 := by
  simp [stefanGraph]

lemma stefanGraph_of_neg {ν s : ℝ} (hs : s < 0) : stefanGraph ν s = {s - ν} := by
  simp [stefanGraph, hs.ne, not_lt.mpr hs.le]

/-- `β` is a strictly monotone graph: `a ∈ β(s)`, `b ∈ β(s')`, `s < s'` imply `a < b`. -/
lemma stefanGraph_strictMono {ν s s' a b : ℝ} (hν : 0 < ν) (hss' : s < s')
    (ha : a ∈ stefanGraph ν s) (hb : b ∈ stefanGraph ν s') : a < b := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · rw [stefanGraph_of_neg hs, mem_singleton_iff] at ha
    rcases lt_trichotomy s' 0 with hs' | hs' | hs'
    · rw [stefanGraph_of_neg hs', mem_singleton_iff] at hb; subst ha hb; linarith
    · subst hs'; rw [stefanGraph_zero] at hb; subst ha; linarith [hb.1]
    · rw [stefanGraph_of_pos hs', mem_singleton_iff] at hb; subst ha hb; linarith
  · subst hs
    rw [stefanGraph_zero] at ha
    rw [stefanGraph_of_pos hss', mem_singleton_iff] at hb
    subst hb; linarith [ha.2]
  · rw [stefanGraph_of_pos hs, mem_singleton_iff] at ha
    rw [stefanGraph_of_pos (hs.trans hss'), mem_singleton_iff] at hb
    subst ha hb; exact hss'

lemma Hε_of_pos {ε s : ℝ} (hs : 0 < s) : Hε ε s = 0 := by simp [Hε, hs]

lemma Hε_of_mem {ε s : ℝ} (hs1 : -ε ≤ s) (hs2 : s ≤ 0) : Hε ε s = s / ε := by
  simp [Hε, not_lt.mpr hs2, hs1]

lemma Hε_of_lt {ε s : ℝ} (hs : s < -ε) (hε : 0 ≤ ε) : Hε ε s = -1 := by
  have h1 : ¬ 0 < s := by intro h; linarith
  have h2 : ¬ -ε ≤ s := not_le.mpr hs
  simp [Hε, h1, h2]

/-- `H_ε` takes values in `[-1, 0]`. -/
lemma Hε_mem_Icc {ε s : ℝ} (hε : 0 < ε) : Hε ε s ∈ Icc (-1 : ℝ) 0 := by
  unfold Hε
  split_ifs with h1 h2
  · simp
  · constructor
    · rw [le_div_iff₀ hε]; linarith
    · exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp h1) hε.le
  · simp

/-- `H_ε` is monotone. -/
lemma Hε_mono {ε : ℝ} (hε : 0 < ε) : Monotone (Hε ε) := by
  intro s s' hss'
  rcases lt_or_ge 0 s' with h' | h'
  · rw [Hε_of_pos h']; exact (Hε_mem_Icc hε).2
  rcases lt_or_ge s (-ε) with h | h
  · rw [Hε_of_lt h hε.le]; exact (Hε_mem_Icc hε).1
  have hs0 : s ≤ 0 := hss'.trans h'
  rw [Hε_of_mem h hs0, Hε_of_mem (h.trans hss') h']
  exact div_le_div_of_nonneg_right hss' hε.le

/-- `β_ε` is strictly increasing. -/
lemma βε_strictMono {ν ε : ℝ} (hν : 0 ≤ ν) (hε : 0 < ε) : StrictMono (βε ν ε) := by
  intro s s' hss'
  unfold βε
  have := Hε_mono hε hss'.le
  nlinarith

/-- For `s > 0` and for `s < -ε`, `β_ε(s)` is a value of the graph `β(s)`. -/
lemma βε_mem_stefanGraph {ν ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 < s ∨ s < -ε) :
    βε ν ε s ∈ stefanGraph ν s := by
  rcases hs with hs | hs
  · rw [stefanGraph_of_pos hs, βε, Hε_of_pos hs]; simp
  · have hs0 : s < 0 := by linarith
    rw [stefanGraph_of_neg hs0, βε, Hε_of_lt hs hε]; simp; ring

/-- At `s = 0`, `β_ε(0) = 0 ∈ β(0)`. -/
lemma βε_zero_mem (ν ε : ℝ) (hν : 0 ≤ ν) (hε : 0 ≤ ε) : βε ν ε 0 ∈ stefanGraph ν 0 := by
  rw [stefanGraph_zero]
  have : βε ν ε 0 = 0 := by
    rw [βε, Hε_of_mem (by linarith) le_rfl]; simp
  rw [this]; exact ⟨by linarith, le_rfl⟩

/-- **Convergence `β_ε → β`.**  For every `s`, `β_ε(s) ∈ β(s)` for all sufficiently small
`ε > 0`. -/
lemma eventually_βε_mem (ν s : ℝ) (hν : 0 ≤ ν) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), βε ν ε s ∈ stefanGraph ν s := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε < -s := by
      apply nhdsWithin_le_nhds
      exact Iio_mem_nhds (by linarith)
    filter_upwards [this, self_mem_nhdsWithin] with ε hε hεpos
    exact βε_mem_stefanGraph (le_of_lt hεpos) (Or.inr (by linarith))
  · subst hs
    filter_upwards [self_mem_nhdsWithin] with ε hεpos
    exact βε_zero_mem ν ε hν (le_of_lt hεpos)
  · filter_upwards [self_mem_nhdsWithin] with ε hεpos
    exact βε_mem_stefanGraph (le_of_lt hεpos) (Or.inl hs)

/-- Scaling of `H_ε`: `H_ε(M s) = H_{ε/M}(s)` for `M > 0`. -/
lemma Hε_mul {ε M s : ℝ} (hM : 0 < M) : Hε ε (M * s) = Hε (ε / M) s := by
  unfold Hε
  have e1 : (0 < M * s) ↔ 0 < s := by
    constructor
    · intro h; by_contra h'; push_neg at h'; nlinarith
    · intro h; positivity
  have e2 : (-ε ≤ M * s) ↔ -(ε / M) ≤ s := by
    rw [show -(ε / M) = (-ε) / M by ring, div_le_iff₀ hM]
    constructor <;> intro h <;> linarith
  by_cases h1 : 0 < s
  · simp [h1, e1.mpr h1]
  · have h1' : ¬ 0 < M * s := fun h => h1 (e1.mp h)
    by_cases h2 : -(ε / M) ≤ s
    · have h2' : -ε ≤ M * s := e2.mpr h2
      simp only [h1, h1', h2, h2', ite_false, ite_true]
      field_simp
    · have h2' : ¬ -ε ≤ M * s := fun h => h2 (e2.mp h)
      simp [h1, h1', h2, h2']

/-- **Scaling of `β_ε` (Section 4.6).**  `β_{ν,ε}(M s) = M β_{ν/M, ε/M}(s)` for `M > 0`:
the normalised function `v = u/M` solves the regularised problem with latent heat `ν/M`. -/
lemma βε_mul {ν ε M s : ℝ} (hM : 0 < M) : βε ν ε (M * s) = M * βε (ν / M) (ε / M) s := by
  unfold βε
  rw [Hε_mul hM]
  field_simp

/-- Scaling of the graph: `β_ν(M s) = M • β_{ν/M}(s)`. -/
lemma stefanGraph_mul {ν M s : ℝ} (hM : 0 < M) :
    stefanGraph ν (M * s) = (fun a => M * a) '' stefanGraph (ν / M) s := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have hMs : M * s < 0 := mul_neg_of_pos_of_neg hM hs
    rw [stefanGraph_of_neg hMs, stefanGraph_of_neg hs, image_singleton]
    congr 1; field_simp
  · subst hs
    rw [mul_zero, stefanGraph_zero, stefanGraph_zero]
    ext b
    simp only [mem_Icc, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨b / M, ⟨?_, ?_⟩, by field_simp⟩
      · rw [le_div_iff₀ hM]
        have : -(ν / M) * M = -ν := by field_simp
        rw [this]; exact h1
      · exact div_nonpos_of_nonpos_of_nonneg h2 hM.le
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      constructor
      · have : -(ν / M) * M ≤ a * M := mul_le_mul_of_nonneg_right h1 hM.le
        rw [neg_mul, div_mul_cancel₀ _ hM.ne'] at this; linarith
      · nlinarith
  · have hMs : 0 < M * s := mul_pos hM hs
    rw [stefanGraph_of_pos hMs, stefanGraph_of_pos hs, image_singleton]

end StefanModulus
