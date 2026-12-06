/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Convex.PathConnected

/-!
# Notation of Section 2.1: cubes, cylinders, parabolic boundary, `p`-parabolic distance

We work in `ℝ^N` realised as `Fin N → ℝ`, whose (sup) norm makes the metric balls exactly the
cubes `K_ρ(y)` of edge `2ρ` with faces parallel to the coordinate planes.  Space-time points are
pairs `(x, t) : (Fin N → ℝ) × ℝ`.

* `cube y ρ = K_ρ(y)`;
* `cyl x₀ t₀ ρ h = K_ρ(x₀) × (t₀ - h, t₀]` (backward cylinder; the paper's
  `(x₀,t₀) + Q_ρ(θ)` is `cyl x₀ t₀ ρ (θ ρ^p)` and `(x₀,t₀) + Q_{R,S}` is `cyl x₀ t₀ R S`);
* `fcyl x₀ t₀ ρ h = K_ρ(x₀) × (t₀, t₀ + h]` (forward cylinder);
* `domT E T = E_T = E × (0, T]`;
* `parBoundary E T = ∂_par E_T = (E × {0}) ∪ (∂E × (0, T])`;
* `pPar p M z w = max (max_i |x_i - y_i|, M^{(p-2)/p} |t - s|^{1/p})` and
  `pParDist p M K E T` its infimum over `K × ∂_par E_T`, definition (2.1).

The main fact proven here is the one used in Section 4.6: if `8R ≤ p-dist_par(K, ∂_par E_T)`
then `(x₀,t₀) + Q_{8R}(M^{2-p}) ⊆ E_T` for every `(x₀, t₀) ∈ K`.
-/

namespace StefanModulus

open Set Metric

/-- Euclidean space `ℝ^N`, realised as `Fin N → ℝ` with the sup norm (so balls are cubes). -/
abbrev Sp (N : ℕ) := Fin N → ℝ

/-- Space-time `ℝ^N × ℝ`. -/
abbrev SpT (N : ℕ) := Sp N × ℝ

variable {N : ℕ}

/-- The cube `K_ρ(y)` of edge `2ρ` centred at `y`. -/
def cube (y : Sp N) (ρ : ℝ) : Set (Sp N) := ball y ρ

lemma mem_cube_iff {y x : Sp N} {ρ : ℝ} (hρ : 0 < ρ) :
    x ∈ cube y ρ ↔ ∀ i, |x i - y i| < ρ := by
  simp only [cube, mem_ball, dist_pi_lt_iff hρ, Real.dist_eq]

lemma cube_mono {y : Sp N} {ρ ρ' : ℝ} (h : ρ ≤ ρ') : cube y ρ ⊆ cube y ρ' := ball_subset_ball h

lemma isOpen_cube (y : Sp N) (ρ : ℝ) : IsOpen (cube y ρ) := isOpen_ball

lemma center_mem_cube (y : Sp N) {ρ : ℝ} (hρ : 0 < ρ) : y ∈ cube y ρ := mem_ball_self hρ

/-- Backward cylinder `K_ρ(x₀) × (t₀ - h, t₀]`. -/
def cyl (x0 : Sp N) (t0 ρ h : ℝ) : Set (SpT N) := cube x0 ρ ×ˢ Ioc (t0 - h) t0

/-- Forward cylinder `K_ρ(x₀) × (t₀, t₀ + h]`. -/
def fcyl (x0 : Sp N) (t0 ρ h : ℝ) : Set (SpT N) := cube x0 ρ ×ˢ Ioc t0 (t0 + h)

lemma cyl_mono {x0 : Sp N} {t0 ρ ρ' h h' : ℝ} (hρ : ρ ≤ ρ') (hh : h ≤ h') :
    cyl x0 t0 ρ h ⊆ cyl x0 t0 ρ' h' := by
  apply prod_mono (cube_mono hρ)
  exact Ioc_subset_Ioc (by linarith) le_rfl

lemma mem_cyl {x0 : Sp N} {t0 ρ h : ℝ} {z : SpT N} :
    z ∈ cyl x0 t0 ρ h ↔ z.1 ∈ cube x0 ρ ∧ t0 - h < z.2 ∧ z.2 ≤ t0 := by
  simp [cyl, mem_prod, mem_Ioc]

/-- The space-time domain `E_T = E × (0, T]`. -/
def domT (E : Set (Sp N)) (T : ℝ) : Set (SpT N) := E ×ˢ Ioc 0 T

/-- The parabolic boundary `∂_par E_T = (E × {0}) ∪ (∂E × (0, T])`. -/
def parBoundary (E : Set (Sp N)) (T : ℝ) : Set (SpT N) :=
  (E ×ˢ {0}) ∪ (frontier E ×ˢ Ioc 0 T)

/-- The `p`-parabolic gauge `max (max_i |x_i - y_i|, M^{(p-2)/p} |t-s|^{1/p})`. -/
noncomputable def pPar (p M : ℝ) (z w : SpT N) : ℝ :=
  max (dist z.1 w.1) (M ^ ((p - 2) / p) * |z.2 - w.2| ^ (1 / p))

/-- The `p`-parabolic distance (2.1) of `K` to the parabolic boundary of `E_T`:
`inf {pPar p M z w : z ∈ K, w ∈ ∂_par E_T}`. -/
noncomputable def pParDist (p M : ℝ) (K : Set (SpT N)) (E : Set (Sp N)) (T : ℝ) : ℝ :=
  sInf {d | ∃ z ∈ K, ∃ w ∈ parBoundary E T, d = pPar p M z w}

lemma pPar_nonneg (p M : ℝ) (hM : 0 ≤ M) (z w : SpT N) : 0 ≤ pPar p M z w :=
  le_max_of_le_left dist_nonneg

lemma pParDist_le_pPar {p M : ℝ} (hM : 0 ≤ M) {K : Set (SpT N)} {E : Set (Sp N)} {T : ℝ}
    {z w : SpT N} (hz : z ∈ K) (hw : w ∈ parBoundary E T) :
    pParDist p M K E T ≤ pPar p M z w := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro d ⟨z', -, w', -, rfl⟩
    exact pPar_nonneg p M hM z' w'
  · exact ⟨z, hz, w, hw, rfl⟩

/-- Time estimate used in the containment lemma: if `0 < X < M^{2-p} D^p` then
`M^{(p-2)/p} X^{1/p} < D`. -/
lemma time_gauge_lt {p M D X : ℝ} (hp : 0 < p) (hM : 0 < M) (hD : 0 < D) (hX : 0 ≤ X)
    (h : X < M ^ (2 - p) * D ^ p) : M ^ ((p - 2) / p) * X ^ (1 / p) < D := by
  have h1 : X ^ (1 / p) < (M ^ (2 - p) * D ^ p) ^ (1 / p) :=
    Real.rpow_lt_rpow hX h (by positivity)
  have h2 : (M ^ (2 - p) * D ^ p) ^ (1 / p) = M ^ ((2 - p) / p) * D := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM.le,
      ← Real.rpow_mul hD.le]
    congr 1
    · ring_nf
    · rw [mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [h2] at h1
  have h3 : M ^ ((p - 2) / p) * (M ^ ((2 - p) / p) * D) = D := by
    rw [← mul_assoc, ← Real.rpow_add hM]
    have : (p - 2) / p + (2 - p) / p = 0 := by field_simp; ring
    rw [this, Real.rpow_zero, one_mul]
  calc M ^ ((p - 2) / p) * X ^ (1 / p) < M ^ ((p - 2) / p) * (M ^ ((2 - p) / p) * D) :=
        mul_lt_mul_of_pos_left h1 (by positivity)
    _ = D := h3

/-- **Containment (Section 4.6).**  If every point of the parabolic boundary has `p`-parabolic
gauge at least `D` from `z₀ = (x₀, t₀) ∈ E_T` (with `E` open), then the backward cylinder
`(x₀,t₀) + Q_D(M^{2-p}) = K_D(x₀) × (t₀ - M^{2-p} D^p, t₀]` lies in `E_T`. -/
lemma cyl_subset_domT {p M D : ℝ} (hp : 0 < p) (hM : 0 < M) (hD : 0 < D) {E : Set (Sp N)}
    (hE : IsOpen E)
    {T : ℝ} (z0 : SpT N) (hz0 : z0 ∈ domT E T)
    (hgauge : ∀ w ∈ parBoundary E T, D ≤ pPar p M z0 w) :
    cyl z0.1 z0.2 D (M ^ (2 - p) * D ^ p) ⊆ domT E T := by
  obtain ⟨hx0E, ht0⟩ := hz0
  rintro ⟨x, t⟩ hxt
  rw [mem_cyl] at hxt
  obtain ⟨hxcube, htlow, htup⟩ := hxt
  simp only at hxcube htlow htup
  refine ⟨?_, ?_, htup.trans ht0.2⟩
  · -- spatial part: `x ∈ E`, otherwise the segment `[x₀, x]` meets `∂E` within distance `< D`.
    by_contra hxE
    have hpre : IsPreconnected (segment ℝ z0.1 x) := (convex_segment _ _).isPreconnected
    have hne1 : (segment ℝ z0.1 x ∩ E).Nonempty := ⟨z0.1, left_mem_segment ℝ _ _, hx0E⟩
    have hne2 : (segment ℝ z0.1 x \ E).Nonempty := ⟨x, right_mem_segment ℝ _ _, hxE⟩
    obtain ⟨y, hyseg, hyfr⟩ : (segment ℝ z0.1 x ∩ frontier E).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcover : segment ℝ z0.1 x ⊆ E ∪ (closure E)ᶜ := by
        intro y hy
        by_cases hyE : y ∈ E
        · exact Or.inl hyE
        · right
          intro hycl
          have : y ∈ frontier E := by
            rw [frontier, hE.interior_eq]; exact ⟨hycl, hyE⟩
          have : y ∈ segment ℝ z0.1 x ∩ frontier E := ⟨hy, this⟩
          rw [hempty] at this; exact this
      have hxcl : x ∈ (closure E)ᶜ := by
        rcases hcover (right_mem_segment ℝ _ _) with h | h
        · exact absurd h hxE
        · exact h
      obtain ⟨y, -, hy1, hy2⟩ := hpre E (closure E)ᶜ hE isClosed_closure.isOpen_compl hcover
        hne1 ⟨x, right_mem_segment ℝ _ _, hxcl⟩
      exact hy2 (subset_closure hy1)
    have hdist : dist z0.1 y < D := by
      have h1 : dist z0.1 y ≤ dist z0.1 x := by
        have := segment_subset_closedBall_left z0.1 x hyseg
        rw [Metric.mem_closedBall, dist_comm] at this; exact this
      have h2 : dist z0.1 x < D := by
        have := hxcube
        simp only [cube, mem_ball] at this
        rwa [dist_comm]
      linarith
    have hw : ((y, z0.2) : SpT N) ∈ parBoundary E T := Or.inr ⟨hyfr, ht0⟩
    have := hgauge _ hw
    unfold pPar at this
    simp only [sub_self, abs_zero] at this
    have hz : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (by positivity)
    rw [hz, mul_zero, max_eq_left dist_nonneg] at this
    linarith
  · -- temporal part: `t > 0`, otherwise `(x₀, 0)` is too close.
    by_contra htpos
    push_neg at htpos
    have hw : ((z0.1, 0) : SpT N) ∈ parBoundary E T := Or.inl ⟨hx0E, rfl⟩
    have := hgauge _ hw
    unfold pPar at this
    simp only [dist_self, sub_zero] at this
    have hX : z0.2 < M ^ (2 - p) * D ^ p := by linarith
    have hlt := time_gauge_lt hp hM hD ht0.1.le hX
    rw [abs_of_pos ht0.1] at this
    have : M ^ ((p - 2) / p) * z0.2 ^ (1 / p) < D := hlt
    rcases le_max_iff.mp (by assumption : D ≤ max 0 (M ^ ((p - 2) / p) * z0.2 ^ (1 / p)))
      with h | h <;> linarith

/-- Containment from the `p`-parabolic distance: if `0 < D ≤ p-dist_par(K, ∂_par E_T)` and
`z₀ ∈ K ⊆ E_T` then `(x₀,t₀) + Q_D(M^{2-p}) ⊆ E_T`. -/
lemma cyl_subset_domT_of_pParDist {p M D : ℝ} (hp : 0 < p) (hM : 0 < M) (hD : 0 < D)
    {E : Set (Sp N)} (hE : IsOpen E) {T : ℝ} {K : Set (SpT N)} (hK : K ⊆ domT E T)
    (hDK : D ≤ pParDist p M K E T) (z0 : SpT N) (hz0 : z0 ∈ K) :
    cyl z0.1 z0.2 D (M ^ (2 - p) * D ^ p) ⊆ domT E T :=
  cyl_subset_domT hp hM hD hE z0 (hK hz0) fun w hw =>
    hDK.trans (pParDist_le_pPar hM.le hz0 hw)

end StefanModulus
