/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Basic.WeakSolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Elementary manipulations of weak sub/super-solutions

* restriction of the weak formulation to a smaller open set;
* integrals of derivatives of test functions vanish;
* **constant minus a sub-solution is a super-solution**: if `w` is a weak sub-solution of
  `∂_t w - div Ã(x,t,w,Dw) = 0`, then `c - w` is a weak super-solution of
  `∂_t v - div A'(x,t,v,Dv) = 0` with `A'(x,t,z,ζ) = -Ã(x,t,c-z,-ζ)`, which again satisfies the
  structure conditions (1.3) (`StructureCond.reflect`).  This is how the paper passes from the
  sub-solution `(u-k)_+` of Lemma 3.1 to the non-negative super-solution `v = ξω - (u-k)_+` to
  which Proposition 3.1 is applied (Sections 4.2 and 4.4).
-/

namespace StefanModulus

open MeasureTheory Set
open scoped ContDiff

variable {N : ℕ}

instance instIsAddHaarMeasureSpT : (volume : Measure (SpT N)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

lemma IsTestFn.mono {Ω Ω' : Set (SpT N)} {φ : SpT N → ℝ} (h : IsTestFn Ω φ) (hΩ : Ω ⊆ Ω') :
    IsTestFn Ω' φ :=
  ⟨h.smooth, h.compact, h.support.trans hΩ⟩

lemma IsWeakGradX.mono {p : ℝ} {Ω Ω' : Set (SpT N)} {u : SpT N → ℝ} {Du : SpT N → Sp N}
    (h : IsWeakGradX p Ω u Du) (hΩ : Ω' ⊆ Ω) : IsWeakGradX p Ω' u Du where
  locInt_u := h.locInt_u.mono_set hΩ
  locInt_Du i := (h.locInt_Du i).mono_set hΩ
  locInt_p K hK hKc := h.locInt_p K (hK.trans hΩ) hKc
  ibp φ hφ i := h.ibp φ (hφ.mono hΩ) i

lemma IsWeakSubSolWith.mono {p : ℝ} {v : SpT N → ℝ} {A : Sp N → ℝ → ℝ → Sp N → Sp N}
    {Ω Ω' : Set (SpT N)} {u : SpT N → ℝ} {Du : SpT N → Sp N}
    (h : IsWeakSubSolWith p v A Ω u Du) (hΩ : Ω' ⊆ Ω) : IsWeakSubSolWith p v A Ω' u Du :=
  ⟨h.1.mono hΩ, fun φ hφ hφ0 => h.2 φ (hφ.mono hΩ) hφ0⟩

lemma IsWeakSuperSolWith.mono {p : ℝ} {v : SpT N → ℝ} {A : Sp N → ℝ → ℝ → Sp N → Sp N}
    {Ω Ω' : Set (SpT N)} {u : SpT N → ℝ} {Du : SpT N → Sp N}
    (h : IsWeakSuperSolWith p v A Ω u Du) (hΩ : Ω' ⊆ Ω) : IsWeakSuperSolWith p v A Ω' u Du :=
  ⟨h.1.mono hΩ, fun φ hφ hφ0 => h.2 φ (hφ.mono hΩ) hφ0⟩

lemma IsRegSubSol.mono {p ν ε : ℝ} {A : Sp N → ℝ → ℝ → Sp N → Sp N} {Ω Ω' : Set (SpT N)}
    {u : SpT N → ℝ} (h : IsRegSubSol p ν ε A Ω u) (hΩ : Ω' ⊆ Ω) : IsRegSubSol p ν ε A Ω' u := by
  obtain ⟨Du, hDu⟩ := h; exact ⟨Du, hDu.mono hΩ⟩

lemma IsRegSuperSol.mono {p ν ε : ℝ} {A : Sp N → ℝ → ℝ → Sp N → Sp N} {Ω Ω' : Set (SpT N)}
    {u : SpT N → ℝ} (h : IsRegSuperSol p ν ε A Ω u) (hΩ : Ω' ⊆ Ω) :
    IsRegSuperSol p ν ε A Ω' u := by
  obtain ⟨Du, hDu⟩ := h; exact ⟨Du, hDu.mono hΩ⟩

lemma IsRegSol.mono {p ν ε : ℝ} {A : Sp N → ℝ → ℝ → Sp N → Sp N} {Ω Ω' : Set (SpT N)}
    {u : SpT N → ℝ} (h : IsRegSol p ν ε A Ω u) (hΩ : Ω' ⊆ Ω) : IsRegSol p ν ε A Ω' u :=
  ⟨h.1.mono hΩ, h.2.mono hΩ⟩

lemma IsPSubSol.mono {p : ℝ} {A : Sp N → ℝ → ℝ → Sp N → Sp N} {Ω Ω' : Set (SpT N)}
    {u : SpT N → ℝ} (h : IsPSubSol p A Ω u) (hΩ : Ω' ⊆ Ω) : IsPSubSol p A Ω' u := by
  obtain ⟨Du, hDu⟩ := h; exact ⟨Du, hDu.mono hΩ⟩

lemma IsPSuperSol.mono {p : ℝ} {A : Sp N → ℝ → ℝ → Sp N → Sp N} {Ω Ω' : Set (SpT N)}
    {u : SpT N → ℝ} (h : IsPSuperSol p A Ω u) (hΩ : Ω' ⊆ Ω) : IsPSuperSol p A Ω' u := by
  obtain ⟨Du, hDu⟩ := h; exact ⟨Du, hDu.mono hΩ⟩

/-! ### Derivatives of test functions -/

lemma partialX_eq_fderiv {φ : SpT N → ℝ} {z : SpT N} (hφ : DifferentiableAt ℝ φ z) (i : Fin N) :
    partialX i φ z = fderiv ℝ φ z ((Pi.single i 1 : Sp N), (0 : ℝ)) := by
  unfold partialX
  have h1 : HasFDerivAt (fun x : Sp N => ((x, z.2) : SpT N))
      (ContinuousLinearMap.inl ℝ (Sp N) ℝ) z.1 := hasFDerivAt_prodMk_left z.1 z.2
  have h2 : HasFDerivAt φ (fderiv ℝ φ z) ((z.1, z.2) : SpT N) := hφ.hasFDerivAt
  have h3 := h2.comp z.1 h1
  rw [show (fun x => φ (x, z.2)) = φ ∘ (fun x : Sp N => ((x, z.2) : SpT N)) from rfl, h3.fderiv]
  simp

lemma dtime_eq_fderiv {φ : SpT N → ℝ} {z : SpT N} (hφ : DifferentiableAt ℝ φ z) :
    dtime φ z = fderiv ℝ φ z ((0 : Sp N), (1 : ℝ)) := by
  unfold dtime
  have h1 : HasDerivAt (fun s : ℝ => ((z.1, s) : SpT N)) ((0 : Sp N), (1 : ℝ)) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have h2 : HasFDerivAt φ (fderiv ℝ φ z) ((z.1, z.2) : SpT N) := hφ.hasFDerivAt
  exact (h2.comp_hasDerivAt z.2 h1).deriv

lemma IsTestFn.continuous_fderiv_apply {Ω : Set (SpT N)} {φ : SpT N → ℝ} (h : IsTestFn Ω φ)
    (v : SpT N) : Continuous fun z => fderiv ℝ φ z v :=
  (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

lemma IsTestFn.hasCompactSupport_fderiv_apply {Ω : Set (SpT N)} {φ : SpT N → ℝ}
    (h : IsTestFn Ω φ) (v : SpT N) : HasCompactSupport fun z => fderiv ℝ φ z v :=
  h.compact.fderiv_apply (𝕜 := ℝ) v

lemma IsTestFn.tsupport_fderiv_apply_subset {Ω : Set (SpT N)} {φ : SpT N → ℝ}
    (h : IsTestFn Ω φ) (v : SpT N) : tsupport (fun z => fderiv ℝ φ z v) ⊆ Ω := by
  refine (tsupport_comp_subset (g := fun L : SpT N →L[ℝ] ℝ => L v) (by simp) _).trans ?_
  exact (tsupport_fderiv_subset ℝ).trans h.support

/-- The integral of a directional derivative of a test function vanishes. -/
lemma IsTestFn.integral_fderiv_eq_zero {Ω : Set (SpT N)} {φ : SpT N → ℝ} (h : IsTestFn Ω φ)
    (v : SpT N) : ∫ z, fderiv ℝ φ z v = 0 := by
  have hd : Differentiable ℝ φ := h.smooth.differentiable (by simp)
  have hint : Integrable fun z => fderiv ℝ φ z v :=
    (h.continuous_fderiv_apply v).integrable_of_hasCompactSupport
      (h.hasCompactSupport_fderiv_apply v)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : SpT N => (1 : ℝ)) (g := φ) (v := v)
    (by simp) (by simpa using hint)
    (by simpa using h.smooth.continuous.integrable_of_hasCompactSupport h.compact)
    (fun _ _ => differentiableAt_const _) (fun x _ => hd x)
  simpa using key

lemma IsTestFn.integral_partialX_eq_zero {Ω : Set (SpT N)} {φ : SpT N → ℝ} (h : IsTestFn Ω φ)
    (i : Fin N) : ∫ z, partialX i φ z = 0 := by
  have hd : Differentiable ℝ φ := h.smooth.differentiable (by simp)
  simp_rw [partialX_eq_fderiv (hd _)]
  exact h.integral_fderiv_eq_zero _

lemma IsTestFn.integral_dtime_eq_zero {Ω : Set (SpT N)} {φ : SpT N → ℝ} (h : IsTestFn Ω φ) :
    ∫ z, dtime φ z = 0 := by
  have hd : Differentiable ℝ φ := h.smooth.differentiable (by simp)
  simp_rw [dtime_eq_fderiv (hd _)]
  exact h.integral_fderiv_eq_zero _

lemma IsTestFn.continuous_partialX {Ω : Set (SpT N)} {φ : SpT N → ℝ} (h : IsTestFn Ω φ)
    (i : Fin N) : Continuous (partialX i φ) := by
  have hd : Differentiable ℝ φ := h.smooth.differentiable (by simp)
  have : partialX i φ = fun z => fderiv ℝ φ z ((Pi.single i 1 : Sp N), (0 : ℝ)) := by
    funext z; exact partialX_eq_fderiv (hd z) i
  rw [this]; exact h.continuous_fderiv_apply _

lemma IsTestFn.continuous_dtime {Ω : Set (SpT N)} {φ : SpT N → ℝ} (h : IsTestFn Ω φ) :
    Continuous (dtime φ) := by
  have hd : Differentiable ℝ φ := h.smooth.differentiable (by simp)
  have : dtime φ = fun z => fderiv ℝ φ z ((0 : Sp N), (1 : ℝ)) := by
    funext z; exact dtime_eq_fderiv (hd z)
  rw [this]; exact h.continuous_fderiv_apply _

lemma IsTestFn.hasCompactSupport_partialX {Ω : Set (SpT N)} {φ : SpT N → ℝ} (h : IsTestFn Ω φ)
    (i : Fin N) : HasCompactSupport (partialX i φ) := by
  have hd : Differentiable ℝ φ := h.smooth.differentiable (by simp)
  have : partialX i φ = fun z => fderiv ℝ φ z ((Pi.single i 1 : Sp N), (0 : ℝ)) := by
    funext z; exact partialX_eq_fderiv (hd z) i
  rw [this]; exact h.hasCompactSupport_fderiv_apply _

lemma IsTestFn.hasCompactSupport_dtime {Ω : Set (SpT N)} {φ : SpT N → ℝ} (h : IsTestFn Ω φ) :
    HasCompactSupport (dtime φ) := by
  have hd : Differentiable ℝ φ := h.smooth.differentiable (by simp)
  have : dtime φ = fun z => fderiv ℝ φ z ((0 : Sp N), (1 : ℝ)) := by
    funext z; exact dtime_eq_fderiv (hd z)
  rw [this]; exact h.hasCompactSupport_fderiv_apply _

lemma IsTestFn.tsupport_partialX_subset {Ω : Set (SpT N)} {φ : SpT N → ℝ} (h : IsTestFn Ω φ)
    (i : Fin N) : tsupport (partialX i φ) ⊆ Ω := by
  have hd : Differentiable ℝ φ := h.smooth.differentiable (by simp)
  have : partialX i φ = fun z => fderiv ℝ φ z ((Pi.single i 1 : Sp N), (0 : ℝ)) := by
    funext z; exact partialX_eq_fderiv (hd z) i
  rw [this]; exact h.tsupport_fderiv_apply_subset _

/-- A locally integrable function times a continuous function compactly supported inside `Ω`
is integrable. -/
lemma integrable_mul_of_locallyIntegrableOn {Ω : Set (SpT N)} {w g : SpT N → ℝ}
    (hw : LocallyIntegrableOn w Ω) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Ω) : Integrable fun z => w z * g z := by
  have hK : IsCompact (tsupport g) := hgc
  have hw' : IntegrableOn w (tsupport g) := hw.integrableOn_compact_subset hgs hK
  have h1 : IntegrableOn (fun z => w z * g z) (tsupport g) := hw'.mul_continuousOn hg.continuousOn hK
  refine h1.integrable_of_forall_notMem_eq_zero fun z hz => ?_
  simp [image_eq_zero_of_notMem_tsupport hz]

/-- **Constant minus a sub-solution is a super-solution** of the reflected equation. -/
theorem IsWeakSubSolWith.const_sub {p c : ℝ} {A : Sp N → ℝ → ℝ → Sp N → Sp N}
    {Ω : Set (SpT N)} {w : SpT N → ℝ} {Dw : SpT N → Sp N}
    (h : IsWeakSubSolWith p w A Ω w Dw) :
    IsWeakSuperSolWith p (fun z => c - w z) (reflectA c A) Ω (fun z => c - w z)
      (fun z => -Dw z) := by
  obtain ⟨hg, hsub⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (locallyIntegrableOn_const c).sub hg.locInt_u
  · intro i; exact (hg.locInt_Du i).neg
  · intro K hK hKc; simpa [enorm_neg] using hg.locInt_p K hK hKc
  · intro φ hφ i
    have h1 : Integrable fun z => w z * partialX i φ z :=
      integrable_mul_of_locallyIntegrableOn hg.locInt_u (hφ.continuous_partialX i)
        (hφ.hasCompactSupport_partialX i) (hφ.tsupport_partialX_subset i)
    have h2 : Integrable fun z => c * partialX i φ z :=
      ((hφ.continuous_partialX i).integrable_of_hasCompactSupport
        (hφ.hasCompactSupport_partialX i)).const_mul c
    have e : (fun z => (c - w z) * partialX i φ z) =
        fun z => c * partialX i φ z - w z * partialX i φ z := by funext z; ring
    rw [e, integral_sub h2 h1, integral_const_mul, hφ.integral_partialX_eq_zero, hg.ibp φ hφ i]
    simp [integral_neg]
  · intro φ hφ hφ0
    obtain ⟨hint, hle⟩ := hsub φ hφ hφ0
    have hdt : Integrable fun z => c * dtime φ z :=
      (hφ.continuous_dtime.integrable_of_hasCompactSupport hφ.hasCompactSupport_dtime).const_mul c
    have e : weakIntegrand (fun z => c - w z) (reflectA c A) (fun z => c - w z)
        (fun z => -Dw z) φ = fun z => -(c * dtime φ z) - weakIntegrand w A w Dw φ z := by
      funext z
      simp only [weakIntegrand, reflectA, sub_sub_cancel, neg_neg, dot_neg_left]
      ring
    have hdt' : Integrable fun z => -(c * dtime φ z) := hdt.neg
    rw [e]
    refine ⟨hdt'.sub hint, ?_⟩
    have e2 : ∫ z, (-(c * dtime φ z) - weakIntegrand w A w Dw φ z) =
        -(c * ∫ z, dtime φ z) - ∫ z, weakIntegrand w A w Dw φ z := by
      rw [integral_sub hdt' hint, integral_neg, integral_const_mul]
    rw [e2, hφ.integral_dtime_eq_zero]
    linarith

/-- `c - w` is a super-solution of (3.1) (reflected structure) when `w` is a sub-solution. -/
theorem IsPSubSol.const_sub {p c : ℝ} {A : Sp N → ℝ → ℝ → Sp N → Sp N} {Ω : Set (SpT N)}
    {w : SpT N → ℝ} (h : IsPSubSol p A Ω w) :
    IsPSuperSol p (reflectA c A) Ω (fun z => c - w z) := by
  obtain ⟨Dw, hDw⟩ := h
  exact ⟨fun z => -Dw z, hDw.const_sub⟩

end StefanModulus
