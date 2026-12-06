/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Basic.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The structure conditions (1.3)

The vector field `A(x, t, z, ζ) : E_T × ℝ × ℝ^N → ℝ^N` is a Carathéodory function satisfying

`A(x,t,z,ζ) · ζ ≥ C_o |ζ|^p`,   `|A(x,t,z,ζ)| ≤ C_1 |ζ|^{p-1}`.

Here `|·|` is the Euclidean norm on `ℝ^N` and `·` the Euclidean inner product; since our model
`Sp N = Fin N → ℝ` carries the sup norm, we define them explicitly (`dot`, `enorm`).

We also prove the invariances of the structure conditions used in the paper:

* *intrinsic rescaling* (Section 4.6): if `A` satisfies (1.3) then so does
  `Ã(x,t,z,ζ) = M^{1-p} A(x₀ + x, t₀ + M^{2-p} t, M z, M ζ)` with the same `C_o, C_1`;
* *reflection*: `-A(x,t,c - z,-ζ)` satisfies (1.3) (used to pass from sub- to
  super-solutions, `v = ξω - (u - k)_+`).
-/

namespace StefanModulus

open Real

variable {N : ℕ}

/-- Euclidean inner product on `ℝ^N`. -/
def dot (a b : Sp N) : ℝ := ∑ i, a i * b i

/-- Euclidean norm on `ℝ^N`. -/
noncomputable def enorm (a : Sp N) : ℝ := Real.sqrt (dot a a)

lemma dot_comm (a b : Sp N) : dot a b = dot b a := by
  unfold dot; congr 1; ext i; ring

lemma dot_smul_left (c : ℝ) (a b : Sp N) : dot (c • a) b = c * dot a b := by
  unfold dot; rw [Finset.mul_sum]; congr 1; ext i; simp [mul_assoc]

lemma dot_smul_right (c : ℝ) (a b : Sp N) : dot a (c • b) = c * dot a b := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_neg_left (a b : Sp N) : dot (-a) b = - dot a b := by
  have := dot_smul_left (-1) a b; simpa using this

lemma dot_neg_right (a b : Sp N) : dot a (-b) = - dot a b := by
  rw [dot_comm, dot_neg_left, dot_comm]

lemma dot_self_nonneg (a : Sp N) : 0 ≤ dot a a := by
  unfold dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma enorm_nonneg (a : Sp N) : 0 ≤ enorm a := Real.sqrt_nonneg _

lemma enorm_smul (c : ℝ) (a : Sp N) : enorm (c • a) = |c| * enorm a := by
  unfold enorm
  rw [dot_smul_left, dot_smul_right, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c),
    Real.sqrt_mul_self_eq_abs]

lemma enorm_neg (a : Sp N) : enorm (-a) = enorm a := by
  have := enorm_smul (-1) a; simpa using this

/-- The sup norm is dominated by the Euclidean norm. -/
lemma norm_le_enorm (a : Sp N) : ‖a‖ ≤ enorm a := by
  refine (pi_norm_le_iff_of_nonneg (enorm_nonneg a)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  unfold enorm
  apply Real.abs_le_sqrt
  unfold dot
  have : a i * a i ≤ ∑ j, a j * a j :=
    Finset.single_le_sum (f := fun j => a j * a j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  nlinarith [sq_abs (a i)]

/-- The structure conditions (1.3) on `A : ℝ^N → ℝ → ℝ → ℝ^N → ℝ^N` (arguments `x, t, z, ζ`),
together with the Carathéodory property. -/
structure StructureCond (N : ℕ) (p Co C1 : ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N) : Prop where
  /-- measurability in `(x,t)` for fixed `(z, ζ)` -/
  meas : ∀ z ζ, Measurable fun xt : SpT N => A xt.1 xt.2 z ζ
  /-- continuity in `(z, ζ)` for fixed `(x,t)` -/
  cont : ∀ x t, Continuous fun zζ : ℝ × Sp N => A x t zζ.1 zζ.2
  /-- coercivity `A · ζ ≥ C_o |ζ|^p` -/
  coercive : ∀ x t z ζ, Co * enorm ζ ^ p ≤ dot (A x t z ζ) ζ
  /-- growth `|A| ≤ C_1 |ζ|^{p-1}` -/
  growth : ∀ x t z ζ, enorm (A x t z ζ) ≤ C1 * enorm ζ ^ (p - 1)

/-- The intrinsically rescaled vector field
`Ã(x,t,z,ζ) = M^{1-p} A(x₀ + x, t₀ + M^{2-p} t, M z, M ζ)`. -/
noncomputable def rescaleA (p M : ℝ) (x0 : Sp N) (t0 : ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N) :
    Sp N → ℝ → ℝ → Sp N → Sp N :=
  fun x t z ζ => M ^ (1 - p) • A (x0 + x) (t0 + M ^ (2 - p) * t) (M * z) (M • ζ)

/-- **Rescaling invariance of (1.3).** -/
theorem StructureCond.rescale {p Co C1 M : ℝ} (hM : 0 < M) {A : Sp N → ℝ → ℝ → Sp N → Sp N}
    (hA : StructureCond N p Co C1 A) (x0 : Sp N) (t0 : ℝ) :
    StructureCond N p Co C1 (rescaleA p M x0 t0 A) where
  meas z ζ := by
    unfold rescaleA
    have hm : Measurable fun xt : SpT N => ((x0 + xt.1, t0 + M ^ (2 - p) * xt.2) : SpT N) := by
      fun_prop
    have h1 := (hA.meas (M * z) (M • ζ)).comp hm
    exact h1.const_smul (M ^ (1 - p))
  cont x t := by
    unfold rescaleA
    have hc : Continuous fun zζ : ℝ × Sp N => ((M * zζ.1, M • zζ.2) : ℝ × Sp N) := by
      fun_prop
    have h1 := (hA.cont (x0 + x) (t0 + M ^ (2 - p) * t)).comp hc
    exact h1.const_smul (M ^ (1 - p))
  coercive x t z ζ := by
    unfold rescaleA
    have h := hA.coercive (x0 + x) (t0 + M ^ (2 - p) * t) (M * z) (M • ζ)
    rw [dot_smul_right, enorm_smul, abs_of_pos hM,
      Real.mul_rpow hM.le (enorm_nonneg ζ)] at h
    rw [dot_smul_left]
    set D := dot (A (x0 + x) (t0 + M ^ (2 - p) * t) (M * z) (M • ζ)) ζ
    -- h : Co * (M^p * |ζ|^p) ≤ M * D ; goal : Co * |ζ|^p ≤ M^(1-p) * D
    have hMp : M ^ (1 - p) * M ^ p = M := by
      rw [← Real.rpow_add hM]; simp
    have hpos : 0 < M ^ (1 - p) := Real.rpow_pos_of_pos hM _
    have : M ^ (1 - p) * (Co * (M ^ p * enorm ζ ^ p)) ≤ M ^ (1 - p) * (M * D) :=
      mul_le_mul_of_nonneg_left h hpos.le
    have e1 : M ^ (1 - p) * (Co * (M ^ p * enorm ζ ^ p)) = M * (Co * enorm ζ ^ p) := by
      calc M ^ (1 - p) * (Co * (M ^ p * enorm ζ ^ p))
          = (M ^ (1 - p) * M ^ p) * (Co * enorm ζ ^ p) := by ring
        _ = M * (Co * enorm ζ ^ p) := by rw [hMp]
    have e2 : M ^ (1 - p) * (M * D) = M * (M ^ (1 - p) * D) := by ring
    rw [e1, e2] at this
    exact le_of_mul_le_mul_left this hM
  growth x t z ζ := by
    unfold rescaleA
    have h := hA.growth (x0 + x) (t0 + M ^ (2 - p) * t) (M * z) (M • ζ)
    rw [enorm_smul, abs_of_pos hM, Real.mul_rpow hM.le (enorm_nonneg ζ)] at h
    rw [enorm_smul, abs_of_pos (Real.rpow_pos_of_pos hM _)]
    have hpos : 0 < M ^ (1 - p) := Real.rpow_pos_of_pos hM _
    calc M ^ (1 - p) * enorm (A (x0 + x) (t0 + M ^ (2 - p) * t) (M * z) (M • ζ))
        ≤ M ^ (1 - p) * (C1 * (M ^ (p - 1) * enorm ζ ^ (p - 1))) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = (M ^ (1 - p) * M ^ (p - 1)) * (C1 * enorm ζ ^ (p - 1)) := by ring
      _ = C1 * enorm ζ ^ (p - 1) := by
          rw [← Real.rpow_add hM]; simp

/-- The reflected vector field `-A(x, t, c - z, -ζ)`. -/
def reflectA (c : ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N) : Sp N → ℝ → ℝ → Sp N → Sp N :=
  fun x t z ζ => -A x t (c - z) (-ζ)

/-- **Reflection invariance of (1.3).** -/
theorem StructureCond.reflect {p Co C1 : ℝ} {A : Sp N → ℝ → ℝ → Sp N → Sp N}
    (hA : StructureCond N p Co C1 A) (c : ℝ) : StructureCond N p Co C1 (reflectA c A) where
  meas z ζ := (hA.meas (c - z) (-ζ)).neg
  cont x t := by
    unfold reflectA
    have hc : Continuous fun zζ : ℝ × Sp N => ((c - zζ.1, -zζ.2) : ℝ × Sp N) := by fun_prop
    exact ((hA.cont x t).comp hc).neg
  coercive x t z ζ := by
    unfold reflectA
    have h := hA.coercive x t (c - z) (-ζ)
    rw [dot_neg_right, enorm_neg] at h
    rw [dot_neg_left]; exact h
  growth x t z ζ := by
    unfold reflectA
    have h := hA.growth x t (c - z) (-ζ)
    rw [enorm_neg] at h ⊢; exact h

end StefanModulus
