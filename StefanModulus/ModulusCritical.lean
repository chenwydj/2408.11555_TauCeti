/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Constants

/-!
# The case `p = N ≥ 3`: logarithmic-exponential modulus (Sections 4.5, Appendix B)

For `p = N` the capacity term behaves like `Γ(ω) ≈ |ln(c̃ α(ω)²)|^{-(N-1)}` with
`α(ω) = c₁ κ^N (ω/8)^3` ((A.4)), so the reduction factor satisfies

`η(ω) ≥ η̄ / (L - ln ω)^{N-1}`

for suitable constants `η̄ ∈ (0, 1/2]` and `L ≥ 1`.  The comparison sequence
`a n = exp(-c n^{1/N})` of Appendix B dominates the recursion, and the oscillation decay
(`RedParams.decay`) yields, for a normalised solution of the regularised problem,

`osc_{K_r(x₀) × (t₀ - h₀ r^N, t₀]} u ≤ exp(-c (ln(γR/r))^{1/N}) + 8ε`,   `0 < r ≤ γR`.
-/

namespace StefanModulus

open MeasureTheory Set Real

variable {N : ℕ}

/-- Positivity of `cap_N(K̄_δ, K_3)` for `δ ∈ (0,1)`, from the lower bound in (A.4). -/
lemma capacity_pos_of_critical (hlo : CapLowerCritical N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < capacity (N : ℝ) (closedCube (0 : Sp N) δ) (cube 0 3) := by
  obtain ⟨b2, hb2, hb⟩ := hlo
  have key : ∀ δ', 0 < δ' → δ' ≤ 1 / 2 →
      0 < capacity (N : ℝ) (closedCube (0 : Sp N) δ') (cube 0 3) := by
    intro δ' h0 h1
    refine lt_of_lt_of_le ?_ (hb δ' h0 h1)
    have hlog : 0 < |Real.log δ'| := abs_pos.mpr (Real.log_neg h0 (by linarith)).ne
    positivity
  by_cases h : δ ≤ 1 / 2
  · exact key δ hδ0 h
  · push_neg at h
    exact (key (1 / 2) (by norm_num) le_rfl).trans_le
      (capacity_closedCube_mono _ hδ0 h.le (by linarith))

/-- `x^{1-N} = 1 / x^{N-1}` for `x > 0`, `N ≥ 1`. -/
lemma rpow_one_sub_natCast {x : ℝ} (hx : 0 < x) {N : ℕ} (hN : 1 ≤ N) :
    x ^ (1 - (N : ℝ)) = 1 / x ^ (N - 1) := by
  have : (1 - (N : ℝ)) = -((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hN]; push_cast; ring
  rw [this, Real.rpow_neg hx.le, Real.rpow_natCast, one_div]

/-- **Oscillation decay for `p = N ≥ 3`** (normalised solutions of the regularised problem). -/
theorem decay_critical (hN : 3 ≤ N) {Co C1 ν0 : ℝ} (hν0 : 0 < ν0)
    (hin : ReductionInputs N N Co C1) (hlo : CapLowerCritical N) (hhi : CapUpperCritical N) :
    ∃ H1 h0 c γ : ℝ, 0 < H1 ∧ 0 < h0 ∧ h0 ≤ H1 ∧ 0 < c ∧ 0 < γ ∧ γ < 1 ∧
      ∀ ν ε : ℝ, 0 < ν → ν ≤ ν0 → 0 < ε → ε < 1 →
      ∀ A, StructureCond N N Co C1 A →
      ∀ (E : Set (Sp N)) (ta tb : ℝ), IsOpen E →
      ∀ u : SpT N → ℝ, ContinuousOn u (slab E ta tb) →
        IsRegSol N ν ε A (openSlab E ta tb) u →
      ∀ (x0 : Sp N) (t0 R : ℝ), 0 < R →
        cyl x0 t0 R (H1 * R ^ (N : ℝ)) ⊆ slab E ta tb →
        BddOn u (cyl x0 t0 R (H1 * R ^ (N : ℝ))) →
        osc u (cyl x0 t0 R (H1 * R ^ (N : ℝ))) ≤ 1 →
        ∀ r, 0 < r → r ≤ γ * R →
          osc u (cyl x0 t0 r (h0 * r ^ (N : ℝ))) ≤
            Real.exp (-c * (Real.log (γ * R / r)) ^ ((N : ℝ)⁻¹)) + 8 * ε := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hp : 2 < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  obtain ⟨νo, δL, δU, c1, ct, ξt, ηP, B, Λ, hP, h23L, h23U, h24L, h24U, h31, hP31⟩ :=
    exists_redParams hin hp hν0 (fun δ h0 h1 => capacity_pos_of_critical hlo h0 h1)
  set P : RedParams := ⟨N, N, νo, δL, δU, c1, ct, ξt, ηP, B, Λ⟩ with hPdef
  obtain ⟨b2lo, hb2lo, hlo'⟩ := hlo
  obtain ⟨b2hi, hb2hi, hhi'⟩ := hhi
  have hκ := hP.κ_pos
  have hκ1 : P.κ ≤ 1 := RedParams.κ_le_one
  have hc1 : 0 < c1 := hP.hc1
  have hc1' : c1 < 1 := hP.hc1'
  have hct : 0 < ct := hP.hct
  have hct' : ct < 1 := hP.hct'
  -- `α(ω) = c₁ κ^N (ω/8)^3` for `p = N`
  have hα3 : ∀ ω, P.α ω = c1 * P.κ ^ N * (1 / 8 * ω) ^ 3 := by
    intro ω
    show c1 * P.κ ^ N * (1 / 8 * ω) ^ (((N : ℝ) + 2 * (N : ℝ)) / (N : ℝ)) = _
    rw [show ((N : ℝ) + 2 * (N : ℝ)) / (N : ℝ) = ((3 : ℕ) : ℝ) by field_simp; norm_num,
      Real.rpow_natCast]
  set K1 := ct * c1 ^ 2 * (P.κ ^ N) ^ 2 / 8 ^ 6 with hK1
  have hK1pos : 0 < K1 := by positivity
  have hKN : (P.κ ^ N) ≤ 1 := pow_le_one₀ hκ.le hκ1
  have hK1le : K1 ≤ 1 / 8 ^ 6 := by
    rw [hK1, div_le_div_iff_of_pos_right (by norm_num)]
    have : c1 ^ 2 ≤ 1 := by nlinarith
    have : (P.κ ^ N) ^ 2 ≤ 1 := by nlinarith [pow_pos hκ N]
    have : 0 ≤ c1 ^ 2 * (P.κ ^ N) ^ 2 := by positivity
    calc ct * c1 ^ 2 * (P.κ ^ N) ^ 2 ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  have hlogK1 : Real.log K1 < 0 :=
    Real.log_neg hK1pos (by linarith [hK1le, show (1:ℝ) / 8 ^ 6 < 1 by norm_num])
  -- `δ(ω) = c̃ α(ω)² = K₁ ω⁶`
  have hδω : ∀ ω, ct * P.α ω ^ 2 = K1 * ω ^ 6 := by
    intro ω; rw [hα3, hK1]; ring
  have hδsmall : ∀ ω, 0 < ω → ω ≤ 1 → K1 * ω ^ 6 ≤ 1 / 64 := by
    intro ω h0 h1
    have : ω ^ 6 ≤ 1 := pow_le_one₀ h0.le h1
    calc K1 * ω ^ 6 ≤ 1 / 8 ^ 6 * 1 := by gcongr
      _ ≤ 1 / 64 := by norm_num
  have hlogδ : ∀ ω, 0 < ω → ω ≤ 1 → |Real.log (K1 * ω ^ 6)| = -Real.log K1 - 6 * Real.log ω := by
    intro ω h0 h1
    have hlt : K1 * ω ^ 6 < 1 := by linarith [hδsmall ω h0 h1]
    rw [abs_of_neg (Real.log_neg (by positivity) hlt), Real.log_mul hK1pos.ne' (by positivity),
      Real.log_pow]
    push_cast; ring
  -- the capacity at level `ω`
  have hΓeq : ∀ ω, P.Γ ω = capacity (N : ℝ) (closedCube (0 : Sp N) (K1 * ω ^ 6)) (cube 0 3) := by
    intro ω; show capacity _ (closedCube 0 (ct * P.α ω ^ 2)) _ = _; rw [hδω]
  -- constants of the logarithmic recursion
  set L := max 1 (-Real.log K1 / 6) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLK : -Real.log K1 ≤ 6 * L := by
    have := le_max_right 1 (-Real.log K1 / 6); linarith
  set ηb := min (P.ηstar * b2lo * 6 ^ (1 - (N : ℝ))) (1 / 2) with hηb
  have hηb0 : 0 < ηb := by
    have := hP.ηstar_pos
    apply lt_min (by positivity) (by norm_num)
  have hηb1 : ηb ≤ 1 / 2 := min_le_right _ _
  -- lower bound for the reduction factor
  have hηlow : ∀ ω, 0 < ω → ω ≤ 1 → ηb / (L - Real.log ω) ^ (N - 1) ≤ P.η ω := by
    intro ω h0 h1
    have hlogω : Real.log ω ≤ 0 := Real.log_nonpos h0.le h1
    have hLω : 0 < L - Real.log ω := by linarith
    have hδpos : 0 < K1 * ω ^ 6 := by positivity
    have hcap := hlo' (K1 * ω ^ 6) hδpos (by linarith [hδsmall ω h0 h1])
    rw [← hΓeq] at hcap
    have habs := hlogδ ω h0 h1
    have habspos : 0 < |Real.log (K1 * ω ^ 6)| := by rw [habs]; linarith
    have hle6 : |Real.log (K1 * ω ^ 6)| ≤ 6 * (L - Real.log ω) := by rw [habs]; linarith
    have hpow : (6 * (L - Real.log ω)) ^ (1 - (N : ℝ)) ≤ |Real.log (K1 * ω ^ 6)| ^ (1 - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos habspos hle6 (by linarith)
    rw [Real.mul_rpow (by norm_num) hLω.le, rpow_one_sub_natCast hLω hN1] at hpow
    have hstar := hP.ηstar_mul_le_η h0 h1
    have hs0 := hP.ηstar_pos
    have h6 : 0 < (6 : ℝ) ^ (1 - (N : ℝ)) := by positivity
    have hLN : 0 < (L - Real.log ω) ^ (N - 1) := by positivity
    calc ηb / (L - Real.log ω) ^ (N - 1)
        ≤ P.ηstar * b2lo * 6 ^ (1 - (N : ℝ)) / (L - Real.log ω) ^ (N - 1) := by
          gcongr; exact min_le_left _ _
      _ = P.ηstar * (b2lo * (6 ^ (1 - (N : ℝ)) * (1 / (L - Real.log ω) ^ (N - 1)))) := by ring
      _ ≤ P.ηstar * (b2lo * |Real.log (K1 * ω ^ 6)| ^ (1 - (N : ℝ))) := by gcongr
      _ ≤ P.ηstar * P.Γ ω := by gcongr
      _ ≤ P.η ω := hstar
  -- capacity comparison at consecutive levels
  set R1 := b2hi / b2lo * 2 ^ ((N : ℝ) - 1) with hR1
  have hR1pos : 0 < R1 := by positivity
  have hratio : ∀ ω ω', 0 < ω' → ω' ≤ ω → ω ≤ 1 → ω / 2 ≤ ω' → P.Γ ω ≤ R1 * P.Γ ω' := by
    intro ω ω' h0' hω'ω h1 hhalf
    have h0 : 0 < ω := h0'.trans_le hω'ω
    have hδ : 0 < K1 * ω ^ 6 := by positivity
    have hδ' : 0 < K1 * ω' ^ 6 := by positivity
    have hup := hhi' (K1 * ω ^ 6) hδ (by linarith [hδsmall ω h0 h1])
    have hlow := hlo' (K1 * ω' ^ 6) hδ' (by linarith [hδsmall ω' h0' (hω'ω.trans h1)])
    rw [← hΓeq] at hup hlow
    have habs := hlogδ ω h0 h1
    have habs' := hlogδ ω' h0' (hω'ω.trans h1)
    have hlogω : Real.log ω ≤ 0 := Real.log_nonpos h0.le h1
    -- `|ln δ(ω')| ≤ 2 |ln δ(ω)|`
    have hω'6 : (ω / 2) ^ 6 ≤ ω' ^ 6 := pow_le_pow_left₀ (by positivity) hhalf 6
    have hlog' : Real.log ω' ≥ Real.log ω - Real.log 2 := by
      have := Real.log_le_log (by positivity) hhalf
      rw [Real.log_div h0.ne' (by norm_num)] at this; linarith
    have h64 : Real.log (K1 * ω ^ 6) ≤ -Real.log 64 := by
      have := Real.log_le_log hδ (hδsmall ω h0 h1)
      rwa [one_div, Real.log_inv] at this
    have hlog64 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
    have hlogδ' : Real.log (K1 * ω ^ 6) = Real.log K1 + 6 * Real.log ω := by
      rw [Real.log_mul hK1pos.ne' (by positivity), Real.log_pow]; push_cast; ring
    have hcmp : |Real.log (K1 * ω' ^ 6)| ≤ 2 * |Real.log (K1 * ω ^ 6)| := by
      rw [habs, habs']; rw [hlogδ'] at h64; linarith
    have habspos : 0 < |Real.log (K1 * ω' ^ 6)| := by
      rw [habs']; have := Real.log_nonpos h0'.le (hω'ω.trans h1)
      have : Real.log K1 < 0 := Real.log_neg hK1pos (by linarith [hK1le, show (1:ℝ)/8^6 < 1 by norm_num])
      linarith
    have hpow : (2 * |Real.log (K1 * ω ^ 6)|) ^ (1 - (N : ℝ)) ≤
        |Real.log (K1 * ω' ^ 6)| ^ (1 - (N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos habspos hcmp (by linarith)
    have habsω : 0 ≤ |Real.log (K1 * ω ^ 6)| := abs_nonneg _
    rw [Real.mul_rpow (by norm_num) habsω] at hpow
    have h2 : (2 : ℝ) ^ ((N : ℝ) - 1) * 2 ^ (1 - (N : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have hX : 0 ≤ |Real.log (K1 * ω ^ 6)| ^ (1 - (N : ℝ)) := by positivity
    calc P.Γ ω ≤ b2hi * |Real.log (K1 * ω ^ 6)| ^ (1 - (N : ℝ)) := hup
      _ = b2hi / b2lo * 2 ^ ((N : ℝ) - 1) *
            (b2lo * (2 ^ (1 - (N : ℝ)) * |Real.log (K1 * ω ^ 6)| ^ (1 - (N : ℝ)))) := by
          rw [show b2hi / b2lo * 2 ^ ((N : ℝ) - 1) *
            (b2lo * (2 ^ (1 - (N : ℝ)) * |Real.log (K1 * ω ^ 6)| ^ (1 - (N : ℝ)))) =
            (b2hi * |Real.log (K1 * ω ^ 6)| ^ (1 - (N : ℝ))) *
              (2 ^ ((N : ℝ) - 1) * 2 ^ (1 - (N : ℝ))) * (b2lo / b2lo) by ring,
            h2, div_self hb2lo.ne']
          ring
      _ ≤ R1 * (b2lo * |Real.log (K1 * ω' ^ 6)| ^ (1 - (N : ℝ))) := by gcongr
      _ ≤ R1 * P.Γ ω' := by gcongr
  -- the comparison sequence of Appendix B
  set c := constB ηb L N with hc
  have hc0 : 0 < c := constB_pos hηb0 (by linarith) N
  set a : ℕ → ℝ := seqB c N with ha
  have hlog_a : ∀ n, L - Real.log (a n) = L + c * (n : ℝ) ^ ((N : ℝ)⁻¹) := by
    intro n; simp only [ha, seqB, Real.log_exp]; ring
  have hstep : ∀ n, (1 - P.η (a n)) * a n ≤ a (n + 1) := by
    intro n
    have h1 := seqB_succ_ge (by omega : 2 ≤ N) hηb0 (by linarith) hL1 n
    have h2 := hηlow (a n) (seqB_pos c N n) (seqB_le_one hc0.le N n)
    rw [hlog_a] at h2
    have hpos := seqB_pos c N n
    calc (1 - P.η (a n)) * a n
        ≤ (1 - ηb / (L + c * (n : ℝ) ^ ((N : ℝ)⁻¹)) ^ (N - 1)) * a n := by gcongr
      _ = seqB c N n * (1 - ηb / (L + c * (n : ℝ) ^ ((N : ℝ)⁻¹)) ^ (N - 1)) := by ring
      _ ≤ a (n + 1) := h1
  -- final constants
  set lam := P.lam R1 with hlam
  have hl0 : 0 < lam := hP.lam_pos hR1pos
  have hl1 : lam < 1 := RedParams.lam_lt_one
  have hΛi := hP.Λi_pos
  have hΛi1 := hP.Λi_ge_one
  set γ := lam / P.Λi with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    rw [hγ, div_lt_one hΛi]; linarith
  have hℓ : 0 < Real.log (1 / lam) := by
    apply Real.log_pos; rw [lt_div_iff₀ hl0]; linarith
  refine ⟨P.Hf 1, P.h0, c * (Real.log (1 / lam)) ^ (-(N : ℝ)⁻¹), γ,
    lt_of_lt_of_le hP.h0_pos (hP.h0_le_Hf one_pos le_rfl), hP.h0_pos,
    hP.h0_le_Hf one_pos le_rfl, by positivity, hγ0, hγ1, ?_⟩
  intro ν ε hν hνν0 hε hε1 A hA E ta tb hE u hu hsol x0 t0 R hR hG hbdd hosc r hr0 hr
  have hr' : r ≤ lam * (R / P.Λi) := by rw [hγ] at hr; linarith [show lam / P.Λi * R = lam * (R / P.Λi) by ring]
  obtain ⟨n, hn, hosc'⟩ := P.decay hP h23L h23U h24L h24U h31 hP31 hR1pos hratio a
    (seqB_zero c (by omega)) (seqB_pos c N) (seqB_le_one hc0.le N)
    hstep (seqB_succ_ge_half (by omega) hηb0 hηb1 hL1) (seqB_succ_le hc0.le N)
    hν hνν0 hε hε1 hA hE hu hsol x0 t0 R hR hG hbdd hosc r hr0 hr'
  have hmod := seqB_le_modulus hc0.le hN1 hl0 hl1 (by positivity : 0 < R / P.Λi) hr0 hr' hn
  have e : lam * (R / P.Λi) = γ * R := by rw [hγ]; ring
  rw [e] at hmod
  have h8 : 0 ≤ 8 * ε := by linarith
  calc osc u (cyl x0 t0 r (P.h0 * r ^ (N : ℝ))) ≤ max (a n) (8 * ε) := hosc'
    _ ≤ a n + 8 * ε := max_le (by linarith) (by linarith [seqB_pos c N n])
    _ ≤ Real.exp (-(c * Real.log (1 / lam) ^ (-(N : ℝ)⁻¹)) *
          Real.log (γ * R / r) ^ ((N : ℝ)⁻¹)) + 8 * ε := by gcongr
    _ = Real.exp (-(c * Real.log (1 / lam) ^ (-(N : ℝ)⁻¹)) *
          Real.log (γ * R / r) ^ ((N : ℝ)⁻¹)) + 8 * ε := rfl

end StefanModulus
