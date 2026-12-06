/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Appendix B: estimate of a parameter

Let `N ≥ 2`, `0 < η̄ ≤ 1/2`, and `L ≥ 1` (in the paper `L = |ln ω̃|` for a small constant
`ω̃ ∈ (0,1)`).  With

`c = η̄ / (2^{N-2} L^{N-1})`,   `a n = exp (-c n^{1/N})`,

we prove (Appendix B of the paper)

`a (n+1) ≥ a n * (1 - η̄ / (L + c n^{1/N})^{N-1})`,

and note that `L + c n^{1/N} = |ln (ω̃ a n)|` when `L = - ln ω̃`.  Combined with the
oscillation reduction `ω ↦ (1 - η̄/|ln(ω̃ω)|^{N-1}) ω` of Section 4 this shows that the
oscillations `ω_n` are dominated by `a n`, which produces the modulus
`exp(-c |ln r|^{1/N})`.

(In the extracted text of the paper the inequality signs of (B.1) are lost; the direction
needed in Section 4.5, and proven here, is `a (n+1) ≥ a n (1 - …)`, `a 0 ≥ ω₀`.)
-/

namespace StefanModulus

open Real

/-- The constant `c = η̄ / (2^{N-2} L^{N-1})` of Appendix B. -/
noncomputable def constB (ηbar L : ℝ) (N : ℕ) : ℝ := ηbar / (2 ^ (N - 2) * L ^ (N - 1))

/-- The comparison sequence `a n = exp (-c n^{1/N})` of Appendix B. -/
noncomputable def seqB (c : ℝ) (N : ℕ) (n : ℕ) : ℝ := Real.exp (-c * (n : ℝ) ^ ((N : ℝ)⁻¹))

lemma seqB_pos (c : ℝ) (N n : ℕ) : 0 < seqB c N n := Real.exp_pos _

lemma seqB_zero (c : ℝ) {N : ℕ} (hN : N ≠ 0) : seqB c N 0 = 1 := by
  unfold seqB
  have : ((0 : ℕ) : ℝ) ^ ((N : ℝ)⁻¹) = 0 := by
    simp only [Nat.cast_zero]
    exact Real.zero_rpow (by positivity)
  rw [this, mul_zero, Real.exp_zero]

lemma seqB_le_one {c : ℝ} (hc : 0 ≤ c) (N n : ℕ) : seqB c N n ≤ 1 := by
  unfold seqB
  rw [Real.exp_le_one_iff]
  have : 0 ≤ (n : ℝ) ^ ((N : ℝ)⁻¹) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  nlinarith

lemma constB_pos {ηbar L : ℝ} (hη : 0 < ηbar) (hL : 0 < L) (N : ℕ) : 0 < constB ηbar L N := by
  unfold constB; positivity

lemma constB_le_one {ηbar L : ℝ} (hη : 0 < ηbar) (hη1 : ηbar ≤ 1) (hL : 1 ≤ L) (N : ℕ) :
    constB ηbar L N ≤ 1 := by
  unfold constB
  have h1 : (1 : ℝ) ≤ 2 ^ (N - 2) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ L ^ (N - 1) := one_le_pow₀ hL
  rw [div_le_one (by positivity)]
  nlinarith

/-- Binomial lower bound `(s+d)^{k+1} ≥ s^{k+1} + (k+1) s^k d`. -/
lemma pow_add_ge_aux {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (k : ℕ) :
    s ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * s ^ k * d ≤ (s + d) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsd : 0 ≤ s + d := by linarith
    have e1 : (s + d) ^ (k + 1 + 1) = (s + d) ^ (k + 1) * (s + d) := pow_succ _ _
    rw [e1]
    have h1 := mul_le_mul_of_nonneg_right ih hsd
    have expand : (s ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * s ^ k * d) * (s + d) =
        s ^ (k + 1 + 1) + ((k + 1 + 1 : ℕ) : ℝ) * s ^ (k + 1) * d
          + ((k + 1 : ℕ) : ℝ) * s ^ k * d ^ 2 := by
      push_cast; ring
    have hextra : 0 ≤ ((k + 1 : ℕ) : ℝ) * s ^ k * d ^ 2 := by positivity
    linarith

/-- Bernoulli-type estimate: with `s = n^{1/N}` and `d = (n+1)^{1/N} - s`,
`N s^{N-1} d ≤ 1`. -/
lemma bernoulli_root {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    (N : ℝ) * ((n : ℝ) ^ ((N : ℝ)⁻¹)) ^ (N - 1) *
      (((n : ℝ) + 1) ^ ((N : ℝ)⁻¹) - (n : ℝ) ^ ((N : ℝ)⁻¹)) ≤ 1 := by
  set s := (n : ℝ) ^ ((N : ℝ)⁻¹) with hs
  set A := ((n : ℝ) + 1) ^ ((N : ℝ)⁻¹) with hA
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hs0 : 0 ≤ s := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsN : s ^ N = n := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      inv_mul_cancel₀ hNpos.ne', Real.rpow_one]
  have hAN : A ^ N = n + 1 := by
    rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      inv_mul_cancel₀ hNpos.ne', Real.rpow_one]
  have hsA : s ≤ A := by
    rw [hs, hA]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by positivity)
  set d := A - s with hd
  have hd0 : 0 ≤ d := by linarith
  -- `(s + d)^N ≥ s^N + N s^{N-1} d`
  have key : s ^ N + N * s ^ (N - 1) * d ≤ (s + d) ^ N := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    simpa using pow_add_ge_aux hs0 hd0 k
  have : s + d = A := by rw [hd]; ring
  rw [this, hAN, hsN] at key
  linarith

/-- **Appendix B, main inequality.**  For `N ≥ 2`, `0 < η̄ ≤ 1`, `L ≥ 1` and
`c = η̄/(2^{N-2}L^{N-1})`, with `s = n^{1/N}` and `d = (n+1)^{1/N} - n^{1/N}`:

`c d (L + c s)^{N-1} ≤ η̄`. -/
lemma constB_mul_diff_le {N : ℕ} (hN : 2 ≤ N) {ηbar L : ℝ} (hη : 0 < ηbar) (hη1 : ηbar ≤ 1)
    (hL : 1 ≤ L) (n : ℕ) :
    constB ηbar L N * (((n : ℝ) + 1) ^ ((N : ℝ)⁻¹) - (n : ℝ) ^ ((N : ℝ)⁻¹)) *
      (L + constB ηbar L N * (n : ℝ) ^ ((N : ℝ)⁻¹)) ^ (N - 1) ≤ ηbar := by
  set c := constB ηbar L N with hc
  set s := (n : ℝ) ^ ((N : ℝ)⁻¹) with hs
  set d := ((n : ℝ) + 1) ^ ((N : ℝ)⁻¹) - s with hd
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hc0 : 0 < c := constB_pos hη (by linarith) N
  have hc1 : c ≤ 1 := constB_le_one hη hη1 hL N
  have hs0 : 0 ≤ s := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hsA : s ≤ ((n : ℝ) + 1) ^ ((N : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by positivity)
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hL0 : 0 < L := by linarith
  have hcL : c * (L ^ (N - 1) * 2 ^ (N - 2)) = ηbar := by
    rw [hc, constB]; field_simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- `n = 0`: `s = 0`, `d = 1`.
    subst hn
    have hs' : s = 0 := by rw [hs]; simp only [Nat.cast_zero]; exact Real.zero_rpow (by positivity)
    have hd' : d = 1 := by rw [hd, hs']; simp
    rw [hs', hd']
    simp only [mul_zero, add_zero, mul_one]
    have h2 : (1 : ℝ) ≤ 2 ^ (N - 2) := one_le_pow₀ (by norm_num)
    have : c * L ^ (N - 1) ≤ c * (L ^ (N - 1) * 2 ^ (N - 2)) := by
      have : 0 ≤ c * L ^ (N - 1) := by positivity
      nlinarith
    linarith
  · -- `n ≥ 1`: `s ≥ 1`, so `L + c s ≤ L (1 + s) ≤ 2 L s`.
    have hs1 : 1 ≤ s := by
      rw [hs]; exact Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    have hbase : L + c * s ≤ 2 * L * s := by nlinarith
    have hpow : (L + c * s) ^ (N - 1) ≤ (2 * L * s) ^ (N - 1) :=
      pow_le_pow_left₀ (by positivity) hbase _
    have hb := bernoulli_root (by omega : 1 ≤ N) n
    rw [← hs, ← hd] at hb
    -- `(2 L s)^{N-1} = 2^{N-1} L^{N-1} s^{N-1}`
    have e : (2 * L * s) ^ (N - 1) = 2 ^ (N - 1) * L ^ (N - 1) * s ^ (N - 1) := by
      rw [mul_pow, mul_pow]
    have h2 : (2 : ℝ) ^ (N - 1) = 2 * 2 ^ (N - 2) := by
      rw [← pow_succ']; congr 1; omega
    calc c * d * (L + c * s) ^ (N - 1)
        ≤ c * d * (2 * L * s) ^ (N - 1) := by
          apply mul_le_mul_of_nonneg_left hpow; positivity
      _ = (c * (L ^ (N - 1) * 2 ^ (N - 2))) * 2 * (d * s ^ (N - 1)) := by
          rw [e, h2]; ring
      _ = ηbar * 2 * (d * s ^ (N - 1)) := by rw [hcL]
      _ ≤ ηbar * 2 * (1 / N) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [le_div_iff₀ hNpos]; linarith [hb]
      _ ≤ ηbar := by
          have : (2 : ℝ) ≤ N := by exact_mod_cast hN
          rw [mul_assoc, mul_one_div]
          have : 2 / (N : ℝ) ≤ 1 := by rw [div_le_one hNpos]; exact this
          nlinarith

/-- **Appendix B (B.1).**  With `c = η̄/(2^{N-2}L^{N-1})`,

`a (n+1) ≥ a n * (1 - η̄/(L + c n^{1/N})^{N-1})`. -/
theorem seqB_succ_ge {N : ℕ} (hN : 2 ≤ N) {ηbar L : ℝ} (hη : 0 < ηbar) (hη1 : ηbar ≤ 1)
    (hL : 1 ≤ L) (n : ℕ) :
    seqB (constB ηbar L N) N n *
        (1 - ηbar / (L + constB ηbar L N * (n : ℝ) ^ ((N : ℝ)⁻¹)) ^ (N - 1)) ≤
      seqB (constB ηbar L N) N (n + 1) := by
  set c := constB ηbar L N with hc
  set s := (n : ℝ) ^ ((N : ℝ)⁻¹) with hs
  set d := ((n : ℝ) + 1) ^ ((N : ℝ)⁻¹) - s with hd
  have hc0 : 0 < c := constB_pos hη (by linarith) N
  have hs0 : 0 ≤ s := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpos : 0 < (L + c * s) ^ (N - 1) := by
    apply pow_pos; nlinarith
  have key := constB_mul_diff_le hN hη hη1 hL n
  rw [← hc, ← hs, ← hd] at key
  have hcd : c * d ≤ ηbar / (L + c * s) ^ (N - 1) := by
    rw [le_div_iff₀ hpos]; exact key
  have hsucc : seqB c N (n + 1) = seqB c N n * Real.exp (-(c * d)) := by
    unfold seqB
    rw [← Real.exp_add]
    congr 1
    rw [hd, hs]; push_cast; ring
  rw [hsucc]
  apply mul_le_mul_of_nonneg_left _ (seqB_pos c N n).le
  have := Real.add_one_le_exp (-(c * d))
  linarith

/-- The quantity `L + c n^{1/N}` equals `|ln (ω̃ a n)|` when `L = -ln ω̃`, `ω̃ ∈ (0,1)`. -/
lemma abs_log_mul_seqB {ωt c : ℝ} (hω0 : 0 < ωt) (hω1 : ωt < 1) (hc : 0 ≤ c) (N n : ℕ) :
    |Real.log (ωt * seqB c N n)| = -Real.log ωt + c * (n : ℝ) ^ ((N : ℝ)⁻¹) := by
  unfold seqB
  rw [Real.log_mul hω0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hl : Real.log ωt < 0 := Real.log_neg hω0 hω1
  have : 0 ≤ c * (n : ℝ) ^ ((N : ℝ)⁻¹) :=
    mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [abs_of_neg (by linarith)]
  ring

/-- Consecutive terms are comparable: `a (n+1) ≥ a n / 2` when `η̄ ≤ 1/2`. -/
lemma seqB_succ_ge_half {N : ℕ} (hN : 2 ≤ N) {ηbar L : ℝ} (hη : 0 < ηbar) (hη1 : ηbar ≤ 1 / 2)
    (hL : 1 ≤ L) (n : ℕ) :
    seqB (constB ηbar L N) N n / 2 ≤ seqB (constB ηbar L N) N (n + 1) := by
  have h := seqB_succ_ge hN hη (by linarith) hL n
  set c := constB ηbar L N
  have hc0 : 0 < c := constB_pos hη (by linarith) N
  have hs0 : 0 ≤ (n : ℝ) ^ ((N : ℝ)⁻¹) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbase : 1 ≤ L + c * (n : ℝ) ^ ((N : ℝ)⁻¹) := by nlinarith
  have hpow : 1 ≤ (L + c * (n : ℝ) ^ ((N : ℝ)⁻¹)) ^ (N - 1) := one_le_pow₀ hbase
  have hfrac : ηbar / (L + c * (n : ℝ) ^ ((N : ℝ)⁻¹)) ^ (N - 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have ha := seqB_pos c N n
  nlinarith

/-- The sequence is antitone. -/
lemma seqB_succ_le {c : ℝ} (hc : 0 ≤ c) (N n : ℕ) : seqB c N (n + 1) ≤ seqB c N n := by
  unfold seqB
  apply Real.exp_le_exp.mpr
  have : (n : ℝ) ^ ((N : ℝ)⁻¹) ≤ ((n + 1 : ℕ) : ℝ) ^ ((N : ℝ)⁻¹) := by
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) (by push_cast; linarith)
    positivity
  nlinarith

end StefanModulus
