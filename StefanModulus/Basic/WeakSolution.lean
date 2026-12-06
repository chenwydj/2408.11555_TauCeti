/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Basic.Structure
import StefanModulus.Basic.StefanGraph
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Weak sub/super-solutions (Definition 2.1 and its variants)

We formalise the notion of local weak sub(super)-solution used in the paper, for the three
equations that appear:

* the Stefan problem (1.1) `∂_t β(u) - div A(x,t,u,Du) ∋ 0`, where `β(u)` is replaced by a
  measurable selection `v ∈ β(u)` (Definition 2.1);
* the regularised problem (2.2) `∂_t β_ε(u) - div A(x,t,u,Du) = 0`;
* the parabolic `p`-Laplacian type equation (3.1) `∂_t u - div A(x,t,u,Du) = 0`.

All three are instances of `IsWeakSubSolWith v A Ω u Du`:
`∬ (-v ∂_t φ + A(x,t,u,Du) · D_x φ) dx dt ≤ 0` for all non-negative smooth test functions
compactly supported in the open space–time set `Ω`, where `Du` is the weak spatial gradient of
`u` (with `|Du| ∈ L^p_loc(Ω)`).  Testing against compactly supported functions is the standard
distributional form of the integral inequality of Definition 2.1 (the boundary terms at
`t₁, t₂` vanish for such test functions).
-/

namespace StefanModulus

open MeasureTheory

variable {N : ℕ}

/-- Spatial partial derivative `∂_{x_i} φ` of a space–time function. -/
noncomputable def partialX (i : Fin N) (φ : SpT N → ℝ) (z : SpT N) : ℝ :=
  fderiv ℝ (fun x => φ (x, z.2)) z.1 (Pi.single i 1)

/-- Spatial gradient `D_x φ` of a space–time function. -/
noncomputable def gradX (φ : SpT N → ℝ) (z : SpT N) : Sp N := fun i => partialX i φ z

/-- Time derivative `∂_t φ` of a space–time function. -/
noncomputable def dtime (φ : SpT N → ℝ) (z : SpT N) : ℝ := deriv (fun s => φ (z.1, s)) z.2

/-- Smooth test functions compactly supported in `Ω`. -/
structure IsTestFn (Ω : Set (SpT N)) (φ : SpT N → ℝ) : Prop where
  smooth : ContDiff ℝ ⊤ φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ Ω

/-- `Du` is the weak spatial gradient of `u` on the open set `Ω`, and `|Du|^p` is locally
integrable (i.e. `u ∈ L^p_loc(W^{1,p}_loc)` in the space variables). -/
structure IsWeakGradX (p : ℝ) (Ω : Set (SpT N)) (u : SpT N → ℝ) (Du : SpT N → Sp N) : Prop where
  locInt_u : LocallyIntegrableOn u Ω
  locInt_Du : ∀ i, LocallyIntegrableOn (fun z => Du z i) Ω
  locInt_p : ∀ K ⊆ Ω, IsCompact K → IntegrableOn (fun z => enorm (Du z) ^ p) K
  ibp : ∀ φ, IsTestFn Ω φ → ∀ i,
    ∫ z, u z * partialX i φ z = - ∫ z, Du z i * φ z

/-- The integrand of the weak formulation, `-v ∂_t φ + A(x,t,u,Du) · D_x φ`. -/
noncomputable def weakIntegrand (v : SpT N → ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N)
    (u : SpT N → ℝ) (Du : SpT N → Sp N) (φ : SpT N → ℝ) (z : SpT N) : ℝ :=
  -v z * dtime φ z + dot (A z.1 z.2 (u z) (Du z)) (gradX φ z)

/-- Weak sub-solution with prescribed "enthalpy" `v` (and weak gradient `Du`). -/
def IsWeakSubSolWith (p : ℝ) (v : SpT N → ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N)
    (Ω : Set (SpT N)) (u : SpT N → ℝ) (Du : SpT N → Sp N) : Prop :=
  IsWeakGradX p Ω u Du ∧ ∀ φ, IsTestFn Ω φ → (∀ z, 0 ≤ φ z) →
    Integrable (weakIntegrand v A u Du φ) ∧ ∫ z, weakIntegrand v A u Du φ z ≤ 0

/-- Weak super-solution with prescribed "enthalpy" `v`. -/
def IsWeakSuperSolWith (p : ℝ) (v : SpT N → ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N)
    (Ω : Set (SpT N)) (u : SpT N → ℝ) (Du : SpT N → Sp N) : Prop :=
  IsWeakGradX p Ω u Du ∧ ∀ φ, IsTestFn Ω φ → (∀ z, 0 ≤ φ z) →
    Integrable (weakIntegrand v A u Du φ) ∧ 0 ≤ ∫ z, weakIntegrand v A u Du φ z

/-- The open space–time set `E × (0, T)` on which the equations are tested. -/
def openDomT (E : Set (Sp N)) (T : ℝ) : Set (SpT N) := E ×ˢ Set.Ioo 0 T

/-! ### The Stefan problem (1.1), Definition 2.1 -/

/-- **Definition 2.1 (sub-solution).** `u` is a local weak sub-solution of the Stefan problem
(1.1) with structure (1.3) in `E_T` if there is a selection `v ∈ β(u)` such that the weak
inequality holds. -/
def IsStefanSubSol (p ν : ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N) (E : Set (Sp N)) (T : ℝ)
    (u : SpT N → ℝ) : Prop :=
  ∃ v Du, (∀ z ∈ openDomT E T, v z ∈ stefanGraph ν (u z)) ∧
    IsWeakSubSolWith p v A (openDomT E T) u Du

/-- **Definition 2.1 (super-solution).** -/
def IsStefanSuperSol (p ν : ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N) (E : Set (Sp N)) (T : ℝ)
    (u : SpT N → ℝ) : Prop :=
  ∃ v Du, (∀ z ∈ openDomT E T, v z ∈ stefanGraph ν (u z)) ∧
    IsWeakSuperSolWith p v A (openDomT E T) u Du

/-- **Definition 2.1 (solution)**: both a sub- and a super-solution. -/
def IsStefanSol (p ν : ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N) (E : Set (Sp N)) (T : ℝ)
    (u : SpT N → ℝ) : Prop :=
  IsStefanSubSol p ν A E T u ∧ IsStefanSuperSol p ν A E T u

/-! ### The regularised Stefan problem (2.2) -/

/-- Weak sub-solution of the regularised problem (2.2) `∂_t β_ε(u) - div A = 0`. -/
def IsRegSubSol (p ν ε : ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N) (E : Set (Sp N)) (T : ℝ)
    (u : SpT N → ℝ) : Prop :=
  ∃ Du, IsWeakSubSolWith p (fun z => βε ν ε (u z)) A (openDomT E T) u Du

/-- Weak super-solution of the regularised problem (2.2). -/
def IsRegSuperSol (p ν ε : ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N) (E : Set (Sp N)) (T : ℝ)
    (u : SpT N → ℝ) : Prop :=
  ∃ Du, IsWeakSuperSolWith p (fun z => βε ν ε (u z)) A (openDomT E T) u Du

/-- Weak solution of the regularised problem (2.2). -/
def IsRegSol (p ν ε : ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N) (E : Set (Sp N)) (T : ℝ)
    (u : SpT N → ℝ) : Prop :=
  IsRegSubSol p ν ε A E T u ∧ IsRegSuperSol p ν ε A E T u

/-! ### The parabolic `p`-Laplacian type equation (3.1) -/

/-- Weak sub-solution of (3.1) `∂_t u - div A(x,t,u,Du) = 0`. -/
def IsPSubSol (p : ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N) (E : Set (Sp N)) (T : ℝ)
    (u : SpT N → ℝ) : Prop :=
  ∃ Du, IsWeakSubSolWith p u A (openDomT E T) u Du

/-- Weak super-solution of (3.1). -/
def IsPSuperSol (p : ℝ) (A : Sp N → ℝ → ℝ → Sp N → Sp N) (E : Set (Sp N)) (T : ℝ)
    (u : SpT N → ℝ) : Prop :=
  ∃ Du, IsWeakSuperSolWith p u A (openDomT E T) u Du

end StefanModulus
