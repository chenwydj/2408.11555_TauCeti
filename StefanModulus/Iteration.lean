/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Basic.Osc
import StefanModulus.AppendixB
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The iteration scheme of Section 4.5 and Section 4.7

This file contains the purely "combinatorial" part of the derivation of the modulus of
continuity (Sections 4.5 and 4.7 of the paper), abstracted from the PDE.

We are given a family of nested "cylinders" `C ρ h` (radius `ρ`, time-length `h`, at a fixed
vertex), a function `u`, and a *reduction of oscillation* statement: whenever the oscillation
of `u` on the large cylinder `C (Λρ) (H(ω) ρ^q)` is at most `ω` (and `ω` is above a threshold
`thr`, which in the paper is `8ε` coming from the regularisation), the oscillation on the small
cylinder `C (ρ/Λ) (h(ω) ρ^q)` is at most `(1 - η(ω)) ω`.

Given a sequence `a n` which dominates the recursion (`(1 - η(a n)) a n ≤ a (n+1)`) and whose
consecutive cylinders are nested (`H(a(n+1)) λ^q ≤ h(a n)`), we prove that the oscillation on
the `n`-th cylinder of radius `λ^n ρ₀` is at most `a n` (as long as the threshold is not
reached), and deduce the oscillation bound on arbitrary small cylinders `C r (h₀ r^q)`.

We then specialise to `a n = exp(-c n^{1/N})` (the logarithmic modulus of the case `p = N`)
and to `a n = (1-η₀)^n` (the Hölder modulus of the case `p > max{2,N}`).
-/

namespace StefanModulus

open Real

variable {Z : Type*}

section Iteration

variable (C : ℝ → ℝ → Set Z) (u : Z → ℝ) (G : Set Z) (q : ℝ) (Λ lam : ℝ)
  (H h η : ℝ → ℝ) (thr : ℝ) (a : ℕ → ℝ) (ρ0 : ℝ)

/-- **Iteration (Section 4.5).**  Under the reduction-of-oscillation hypothesis `red`, the
oscillation of `u` on the `n`-th large cylinder is at most `a n`, as long as `a m > thr` for
all `m < n`.  The `n`-th cylinders are nested in the initial one. -/
theorem osc_iteration
    (hC : ∀ ρ ρ' t t', ρ ≤ ρ' → t ≤ t' → C ρ t ⊆ C ρ' t')
    (hΛ : 1 ≤ Λ) (hlam0 : 0 < lam) (hlamΛ : Λ * lam ≤ 1 / Λ)
    (hhH : ∀ ω, 0 < ω → ω ≤ 1 → h ω ≤ H ω)
    (red : ∀ ρ > 0, ∀ ω, 0 < ω → ω ≤ 1 → thr < ω →
      C (Λ * ρ) (H ω * ρ ^ q) ⊆ G → BddOn u (C (Λ * ρ) (H ω * ρ ^ q)) →
      osc u (C (Λ * ρ) (H ω * ρ ^ q)) ≤ ω →
      osc u (C (ρ / Λ) (h ω * ρ ^ q)) ≤ (1 - η ω) * ω)
    (ha0 : ∀ n, 0 < a n) (ha1 : ∀ n, a n ≤ 1)
    (hstep : ∀ n, (1 - η (a n)) * a n ≤ a (n + 1))
    (hnest : ∀ n, H (a (n + 1)) * lam ^ q ≤ h (a n))
    (hρ0 : 0 < ρ0) (hG : C (Λ * ρ0) (H (a 0) * ρ0 ^ q) ⊆ G)
    (hbdd : BddOn u (C (Λ * ρ0) (H (a 0) * ρ0 ^ q)))
    (hosc0 : osc u (C (Λ * ρ0) (H (a 0) * ρ0 ^ q)) ≤ a 0) :
    ∀ n, (∀ m < n, thr < a m) →
      C (Λ * (lam ^ n * ρ0)) (H (a n) * (lam ^ n * ρ0) ^ q) ⊆
          C (Λ * ρ0) (H (a 0) * ρ0 ^ q) ∧
        osc u (C (Λ * (lam ^ n * ρ0)) (H (a n) * (lam ^ n * ρ0) ^ q)) ≤ a n := by
  intro n
  induction n with
  | zero => intro _; simpa using hosc0
  | succ n ih =>
    intro hthr
    obtain ⟨hsub, hosc⟩ := ih (fun m hm => hthr m (by omega))
    set ρ := lam ^ n * ρ0 with hρ
    have hρpos : 0 < ρ := by positivity
    have hΛpos : 0 < Λ := by linarith
    have hbddn : BddOn u (C (Λ * ρ) (H (a n) * ρ ^ q)) := hbdd.mono hsub
    have hred := red ρ hρpos (a n) (ha0 n) (ha1 n) (hthr n (by omega)) (hsub.trans hG) hbddn hosc
    -- the small cylinder at step `n` is inside the large one
    have hsmall : C (ρ / Λ) (h (a n) * ρ ^ q) ⊆ C (Λ * ρ) (H (a n) * ρ ^ q) := by
      apply hC
      · rw [div_le_iff₀ hΛpos]
        have h1 : 1 ≤ Λ * Λ := by nlinarith
        have := mul_le_mul_of_nonneg_left h1 hρpos.le
        nlinarith
      · have := hhH (a n) (ha0 n) (ha1 n)
        exact mul_le_mul_of_nonneg_right this (by positivity)
    -- the next large cylinder is inside the small one
    have hnext : C (Λ * (lam ^ (n + 1) * ρ0)) (H (a (n + 1)) * (lam ^ (n + 1) * ρ0) ^ q) ⊆
        C (ρ / Λ) (h (a n) * ρ ^ q) := by
      apply hC
      · have e : Λ * (lam ^ (n + 1) * ρ0) = (Λ * lam) * ρ := by rw [hρ]; ring
        rw [e, le_div_iff₀ hΛpos]
        have : Λ * lam * Λ ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hlamΛ hΛpos.le
          rwa [one_div, inv_mul_cancel₀ hΛpos.ne'] at this
        nlinarith
      · have e : H (a (n + 1)) * (lam ^ (n + 1) * ρ0) ^ q = (H (a (n + 1)) * lam ^ q) * ρ ^ q := by
          rw [hρ, show lam ^ (n + 1) * ρ0 = lam * (lam ^ n * ρ0) by rw [pow_succ]; ring,
            Real.mul_rpow hlam0.le (by positivity)]
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (hnest n) (by positivity)
    refine ⟨hnext.trans (hsmall.trans hsub), ?_⟩
    calc osc u (C (Λ * (lam ^ (n + 1) * ρ0)) (H (a (n + 1)) * (lam ^ (n + 1) * ρ0) ^ q))
        ≤ osc u (C (ρ / Λ) (h (a n) * ρ ^ q)) := osc_mono (hbddn.mono hsmall) hnext
      _ ≤ (1 - η (a n)) * a n := hred
      _ ≤ a (n + 1) := hstep n

/-- **Oscillation on small cylinders.**  Consequence of `osc_iteration`: for every
`0 < r ≤ ρ₀` there is `n` with `λ^{n+1} ρ₀ < r ≤ λ^n ρ₀` and the oscillation of `u` on
`C r (h₀ r^q)` is at most `max (a n) thr`. -/
theorem osc_small_cylinder
    (hC : ∀ ρ ρ' t t', ρ ≤ ρ' → t ≤ t' → C ρ t ⊆ C ρ' t') (hq : 0 ≤ q)
    (hΛ : 1 ≤ Λ) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hlamΛ : Λ * lam ≤ 1 / Λ)
    (hhH : ∀ ω, 0 < ω → ω ≤ 1 → h ω ≤ H ω)
    (red : ∀ ρ > 0, ∀ ω, 0 < ω → ω ≤ 1 → thr < ω →
      C (Λ * ρ) (H ω * ρ ^ q) ⊆ G → BddOn u (C (Λ * ρ) (H ω * ρ ^ q)) →
      osc u (C (Λ * ρ) (H ω * ρ ^ q)) ≤ ω →
      osc u (C (ρ / Λ) (h ω * ρ ^ q)) ≤ (1 - η ω) * ω)
    (ha0 : ∀ n, 0 < a n) (ha1 : ∀ n, a n ≤ 1)
    (hstep : ∀ n, (1 - η (a n)) * a n ≤ a (n + 1))
    (hnest : ∀ n, H (a (n + 1)) * lam ^ q ≤ h (a n))
    (h0 : ℝ) (hh0 : 0 ≤ h0) (hH0 : ∀ ω, 0 < ω → ω ≤ 1 → h0 ≤ H ω)
    (hρ0 : 0 < ρ0) (hG : C (Λ * ρ0) (H (a 0) * ρ0 ^ q) ⊆ G)
    (hbdd : BddOn u (C (Λ * ρ0) (H (a 0) * ρ0 ^ q)))
    (hosc0 : osc u (C (Λ * ρ0) (H (a 0) * ρ0 ^ q)) ≤ a 0)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ ρ0) :
    ∃ n : ℕ, lam ^ (n + 1) * ρ0 < r ∧ r ≤ lam ^ n * ρ0 ∧
      osc u (C r (h0 * r ^ q)) ≤ max (a n) thr := by
  have hit := osc_iteration C u G q Λ lam H h η thr a ρ0 hC hΛ hlam0 hlamΛ hhH red ha0 ha1
    hstep hnest hρ0 hG hbdd hosc0
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one (div_pos hr0 hρ0)
    (by rw [div_le_one hρ0]; exact hr1) hlam0 hlam1
  have hn1' : lam ^ (n + 1) * ρ0 < r := by rwa [lt_div_iff₀ hρ0] at hn1
  have hn2' : r ≤ lam ^ n * ρ0 := by rwa [div_le_iff₀ hρ0] at hn2
  refine ⟨n, hn1', hn2', ?_⟩
  have hΛpos : 0 < Λ := by linarith
  -- the small cylinder sits in the `m`-th large cylinder for every `m ≤ n`
  have hin : ∀ m ≤ n, C r (h0 * r ^ q) ⊆ C (Λ * (lam ^ m * ρ0)) (H (a m) * (lam ^ m * ρ0) ^ q) := by
    intro m hm
    have hpow : lam ^ n ≤ lam ^ m := pow_le_pow_of_le_one hlam0.le hlam1.le hm
    have hrm : r ≤ lam ^ m * ρ0 := hn2'.trans (mul_le_mul_of_nonneg_right hpow hρ0.le)
    apply hC
    · have : 0 ≤ lam ^ m * ρ0 := by positivity
      nlinarith
    · apply mul_le_mul (hH0 _ (ha0 m) (ha1 m)) (Real.rpow_le_rpow hr0.le hrm hq) (by positivity)
      linarith [hH0 _ (ha0 m) (ha1 m)]
  by_cases hall : ∀ m < n + 1, thr < a m
  · obtain ⟨hsub, hosc⟩ := hit n (fun m hm => hall m (by omega))
    have hb : BddOn u (C (Λ * (lam ^ n * ρ0)) (H (a n) * (lam ^ n * ρ0) ^ q)) := hbdd.mono hsub
    exact (osc_mono hb (hin n le_rfl)).trans (hosc.trans (le_max_left _ _))
  · push_neg at hall
    have hex : ∃ m, a m ≤ thr ∧ m < n + 1 := by
      obtain ⟨m, hm1, hm2⟩ := hall; exact ⟨m, hm2, hm1⟩
    classical
    let j := Nat.find hex
    have hj : a j ≤ thr ∧ j < n + 1 := Nat.find_spec hex
    have hmin : ∀ m < j, thr < a m := by
      intro m hm
      by_contra hcon
      push_neg at hcon
      exact Nat.find_min hex hm ⟨hcon, by omega⟩
    obtain ⟨hsub, hosc⟩ := hit j hmin
    have hb : BddOn u (C (Λ * (lam ^ j * ρ0)) (H (a j) * (lam ^ j * ρ0) ^ q)) := hbdd.mono hsub
    exact (osc_mono hb (hin j (by omega))).trans (hosc.trans (hj.1.trans (le_max_right _ _)))

end Iteration

section Moduli

/-- If `λ^{n+1} ρ₀ < r ≤ λ ρ₀`, then `n log(1/λ) > log(λ ρ₀ / r) ≥ 0`. -/
lemma index_lower_bound {lam ρ0 r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hρ0 : 0 < ρ0)
    (hr0 : 0 < r) {n : ℕ} (hn : lam ^ (n + 1) * ρ0 < r) :
    Real.log (lam * ρ0 / r) < n * Real.log (1 / lam) := by
  have h1 : Real.log (lam ^ (n + 1) * ρ0) < Real.log r :=
    Real.log_lt_log (by positivity) hn
  rw [Real.log_mul (by positivity) hρ0.ne', Real.log_pow] at h1
  rw [Real.log_div (by positivity) hr0.ne', Real.log_mul hlam0.ne' hρ0.ne', one_div,
    Real.log_inv]
  push_cast at h1
  nlinarith

/-- **Logarithmic modulus.**  If `λ^{n+1} ρ₀ < r ≤ λ ρ₀` then
`exp(-c n^{1/N}) ≤ exp(-c (log(1/λ))^{-1/N} (log(λρ₀/r))^{1/N})`. -/
lemma seqB_le_modulus {c lam ρ0 r : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 1 ≤ N) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hρ0 : 0 < ρ0) (hr0 : 0 < r) (hr : r ≤ lam * ρ0) {n : ℕ}
    (hn : lam ^ (n + 1) * ρ0 < r) :
    seqB c N n ≤ Real.exp (-(c * (Real.log (1 / lam)) ^ (-(N : ℝ)⁻¹)) *
      (Real.log (lam * ρ0 / r)) ^ ((N : ℝ)⁻¹)) := by
  unfold seqB
  apply Real.exp_le_exp.mpr
  set ℓ := Real.log (1 / lam) with hℓ
  have hℓpos : 0 < ℓ := by
    rw [hℓ]; apply Real.log_pos; rw [lt_div_iff₀ hlam0]; linarith
  set X := Real.log (lam * ρ0 / r) with hX
  have hX0 : 0 ≤ X := by
    rw [hX]; apply Real.log_nonneg; rw [le_div_iff₀ hr0]; linarith
  have hidx := index_lower_bound hlam0 hlam1 hρ0 hr0 hn
  rw [← hX, ← hℓ] at hidx
  have hXn : X / ℓ ≤ n := by rw [div_le_iff₀ hℓpos]; linarith
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hmono : (X / ℓ) ^ ((N : ℝ)⁻¹) ≤ (n : ℝ) ^ ((N : ℝ)⁻¹) :=
    Real.rpow_le_rpow (div_nonneg hX0 hℓpos.le) hXn hNpos.le
  have hsplit : (X / ℓ) ^ ((N : ℝ)⁻¹) = ℓ ^ (-(N : ℝ)⁻¹) * X ^ ((N : ℝ)⁻¹) := by
    rw [Real.div_rpow hX0 hℓpos.le, Real.rpow_neg hℓpos.le]; ring
  rw [hsplit] at hmono
  have := mul_le_mul_of_nonneg_left hmono hc
  linarith

/-- **Hölder modulus.**  If `λ^{n+1} ρ₀ < r ≤ λ ρ₀` and `0 < κ < 1`, then
`κ^n ≤ (r/(λρ₀))^α` with `α = log(1/κ)/log(1/λ)`. -/
lemma pow_le_holder {κ lam ρ0 r : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (hρ0 : 0 < ρ0) (hr0 : 0 < r) (hr : r ≤ lam * ρ0) {n : ℕ}
    (hn : lam ^ (n + 1) * ρ0 < r) :
    κ ^ n ≤ (r / (lam * ρ0)) ^ (Real.log (1 / κ) / Real.log (1 / lam)) := by
  set ℓ := Real.log (1 / lam) with hℓ
  have hℓpos : 0 < ℓ := by
    rw [hℓ]; apply Real.log_pos; rw [lt_div_iff₀ hlam0]; linarith
  set X := Real.log (lam * ρ0 / r) with hX
  have hidx := index_lower_bound hlam0 hlam1 hρ0 hr0 hn
  rw [← hX, ← hℓ] at hidx
  have hXn : X / ℓ ≤ n := by rw [div_le_iff₀ hℓpos]; linarith
  have hlogκ : Real.log κ < 0 := Real.log_neg hκ0 hκ1
  -- `κ^n = exp(n log κ) ≤ exp((X/ℓ) log κ)`
  have lhs : κ ^ n = Real.exp (n * Real.log κ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hκ0]; ring_nf
  have hrr : 0 < r / (lam * ρ0) := by positivity
  have rhs : (r / (lam * ρ0)) ^ (Real.log (1 / κ) / ℓ) =
      Real.exp ((X / ℓ) * Real.log κ) := by
    rw [Real.rpow_def_of_pos hrr]
    congr 1
    have e1 : Real.log (r / (lam * ρ0)) = -X := by
      rw [hX, Real.log_div (by positivity) hr0.ne', Real.log_div hr0.ne' (by positivity)]; ring
    rw [e1, one_div, Real.log_inv]
    field_simp
  rw [lhs, rhs]
  apply Real.exp_le_exp.mpr
  nlinarith

end Moduli

end StefanModulus
