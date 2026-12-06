/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Constants

/-!
# The case `p > max{2, N}`: Hölder modulus (Section 4.7)

For `p > N` the capacity term is bounded below, `Γ(ω) ≥ b₁ > 0` ((A.4)), and above by
`Γ_max = cap_p(K̄_{c̃}, K_3)`.  Hence the reduction factor is bounded below by a constant,
`η(ω) ≥ η_m = η* b₁`, independent of `ω`, and the iteration with `a n = (1 - η_m)^n` gives the
Hölder decay

`osc_{K_r(x₀) × (t₀ - h₀ r^p, t₀]} u ≤ (r/(γR))^β + 8ε`,   `0 < r ≤ γR`.

As in the paper, the constants `γ, β, h₀, H₁` do not depend on the latent heat `ν`: they depend
only on the constants of Lemma 2.3, Proposition 3.1, the `δ`'s of Lemma 2.4 (which depend only on
`{N,p,C_o,C_1}`) and the capacity bounds; `c₁` (which may depend on `ν`) only enters through the
capacity `Γ(ω) ∈ [b₁, Γ_max]`.  The formal statement quantifies the constants before `ν`.
-/

namespace StefanModulus

open MeasureTheory Set Real

variable {N : ℕ}

/-- **Oscillation decay for `p > max{2, N}`** (normalised solutions of the regularised
problem).  The constants `H₁, h₀, β, γ` are independent of the latent heat `ν`. -/
theorem decay_holder {p Co C1 : ℝ} (hp : 2 < p)
    (hin : ReductionInputs N p Co C1) (hlo : CapLowerSuper N p) :
    ∃ H1 h0 β γ : ℝ, 0 < H1 ∧ 0 < h0 ∧ h0 ≤ H1 ∧ 0 < β ∧ 0 < γ ∧ γ < 1 ∧
      ∀ ν ε : ℝ, 0 < ν → 0 < ε → ε < 1 →
      ∀ A, StructureCond N p Co C1 A →
      ∀ (E : Set (Sp N)) (ta tb : ℝ), IsOpen E →
      ∀ u : SpT N → ℝ, ContinuousOn u (slab E ta tb) →
        IsRegSol p ν ε A (openSlab E ta tb) u →
      ∀ (x0 : Sp N) (t0 R : ℝ), 0 < R →
        cyl x0 t0 R (H1 * R ^ p) ⊆ slab E ta tb →
        BddOn u (cyl x0 t0 R (H1 * R ^ p)) →
        osc u (cyl x0 t0 R (H1 * R ^ p)) ≤ 1 →
        ∀ r, 0 < r → r ≤ γ * R →
          osc u (cyl x0 t0 r (h0 * r ^ p)) ≤ (r / (γ * R)) ^ β + 8 * ε := by
  obtain ⟨b1, hb1, hlo'⟩ := hlo
  obtain ⟨νo, δL, δU, ct, ξt, ηP, B, Λ, hP0, h23L, h23U, h31, hP31, hc1⟩ :=
    exists_redParams_uniform hin hp (fun δ h0 h1 => hb1.trans_le (hlo' δ h0 h1))
  set P0 : RedParams := ⟨N, p, νo, δL, δU, 1 / 2, ct, ξt, ηP, B, Λ⟩ with hP0def
  have hΓm := hP0.Γmax_pos
  have hb1Γ : b1 ≤ P0.Γmax := hlo' ct hP0.hct hP0.hct'
  set R1 := P0.Γmax / b1 with hR1
  have hR1pos : 0 < R1 := by positivity
  set ηm := P0.ηstar * b1 with hηm
  have hηm0 : 0 < ηm := by have := hP0.ηstar_pos; positivity
  have hηm1 : ηm ≤ 1 / 64 := by
    have h3 : P0.ηstar ≤ 1 / (64 * P0.Γmax) := min_le_right _ _
    calc ηm = P0.ηstar * b1 := rfl
      _ ≤ 1 / (64 * P0.Γmax) * P0.Γmax := by
          apply mul_le_mul h3 hb1Γ hb1.le (by positivity)
      _ = 1 / 64 := by field_simp
  set κ0 := 1 - ηm with hκ0
  have hκ00 : 0 < κ0 := by linarith
  have hκ01 : κ0 < 1 := by linarith
  set lam := P0.lam R1 with hlam
  have hl0 : 0 < lam := hP0.lam_pos hR1pos
  have hl1 : lam < 1 := RedParams.lam_lt_one
  have hΛi := hP0.Λi_pos
  have hΛi1 := hP0.Λi_ge_one
  set γ := lam / P0.Λi with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by rw [hγ, div_lt_one hΛi]; linarith
  have hℓ : 0 < Real.log (1 / lam) := by
    apply Real.log_pos; rw [lt_div_iff₀ hl0]; linarith
  have hℓκ : 0 < Real.log (1 / κ0) := by
    apply Real.log_pos; rw [lt_div_iff₀ hκ00]; linarith
  set H1 := 2 ^ (p + 1) * B * (ξt * (1 / 8) * b1) ^ (2 - p) with hH1
  have hB : 0 < B := by linarith [hP0.hB]
  have hξt := hP0.hξt
  have hH1pos : 0 < H1 := by positivity
  refine ⟨H1, P0.h0, Real.log (1 / κ0) / Real.log (1 / lam), γ,
    hH1pos, hP0.h0_pos, ?_, by positivity, hγ0, hγ1, ?_⟩
  · show 2 ^ (p + 1) * B * (ξt * P0.Γmax / 8) ^ (2 - p) ≤ H1
    rw [hH1]
    have : (ξt * P0.Γmax / 8) ^ (2 - p) ≤ (ξt * (1 / 8) * b1) ^ (2 - p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by linarith)
    gcongr
  intro ν ε hν hε hε1 A hA E ta tb hE u hu hsol x0 t0 R hR hG hbdd hosc r hr0 hr
  obtain ⟨c1, hP, h24L, h24U⟩ := hc1 ν hν
  set P : RedParams := ⟨N, p, νo, δL, δU, c1, ct, ξt, ηP, B, Λ⟩ with hPdef
  have eΓm : P.Γmax = P0.Γmax := rfl
  have eηs : P.ηstar = P0.ηstar := rfl
  have eΛi : P.Λi = P0.Λi := rfl
  have elam : P.lam R1 = P0.lam R1 := rfl
  have eh0 : P.h0 = P0.h0 := rfl
  have hκ := hP.κ_pos
  have hκ1 : P.κ ≤ 1 := RedParams.κ_le_one
  -- the capacity is bounded below by `b₁` at every level
  have hΓlow : ∀ ω, 0 < ω → ω ≤ 1 → b1 ≤ P.Γ ω := by
    intro ω h0 h1
    have ha0 := hP.α_pos hκ h0
    have ha1 := hP.α_lt_one hκ hκ1 h0 h1
    apply hlo' _ (by have := hP.hct; positivity)
    have : P.α ω ^ 2 < 1 := by nlinarith
    have := hP.hct'; have := hP.hct
    show P.ct * P.α ω ^ 2 < 1
    nlinarith
  have hratio : ∀ ω ω', 0 < ω' → ω' ≤ ω → ω ≤ 1 → ω / 2 ≤ ω' → P.Γ ω ≤ R1 * P.Γ ω' := by
    intro ω ω' h0' hω'ω h1 _
    have h0 : 0 < ω := h0'.trans_le hω'ω
    have hup := hP.Γ_le_Γmax hκ hκ1 h0 h1
    have hlow := hΓlow ω' h0' (hω'ω.trans h1)
    calc P.Γ ω ≤ P.Γmax := hup
      _ = R1 * b1 := by rw [eΓm, hR1]; field_simp
      _ ≤ R1 * P.Γ ω' := by gcongr
  have hηlow : ∀ ω, 0 < ω → ω ≤ 1 → ηm ≤ P.η ω := by
    intro ω h0 h1
    calc ηm = P.ηstar * b1 := by rw [eηs]
      _ ≤ P.ηstar * P.Γ ω := by have := hP.ηstar_pos; gcongr; exact hΓlow ω h0 h1
      _ ≤ P.η ω := hP.ηstar_mul_le_η h0 h1
  set a : ℕ → ℝ := fun n => κ0 ^ n with ha
  have hapos : ∀ n, 0 < a n := fun n => pow_pos hκ00 n
  have ha1 : ∀ n, a n ≤ 1 := fun n => pow_le_one₀ hκ00.le hκ01.le
  have hstep : ∀ n, (1 - P.η (a n)) * a n ≤ a (n + 1) := by
    intro n
    have := hηlow (a n) (hapos n) (ha1 n)
    have hp' := hapos n
    simp only [ha, pow_succ]
    nlinarith
  have hhalf : ∀ n, a n / 2 ≤ a (n + 1) := by
    intro n
    have hp' := hapos n
    simp only [ha, pow_succ]
    nlinarith
  have hanti : ∀ n, a (n + 1) ≤ a n := by
    intro n
    have hp' := hapos n
    simp only [ha, pow_succ]
    nlinarith
  -- the initial cylinder of the iteration is contained in the given one
  have hHf : P.Hf 1 ≤ H1 := by
    have hΓ1 := hΓlow 1 one_pos le_rfl
    show 2 ^ (p + 1) * B * (ξt * (1 / 8) * P.Γ 1) ^ (2 - p) ≤ H1
    rw [hH1]
    have : (ξt * (1 / 8) * P.Γ 1) ^ (2 - p) ≤ (ξt * (1 / 8) * b1) ^ (2 - p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
    gcongr
  have hsubR : cyl x0 t0 R (P.Hf 1 * R ^ p) ⊆ cyl x0 t0 R (H1 * R ^ p) :=
    cyl_mono le_rfl (mul_le_mul_of_nonneg_right hHf (by positivity))
  have hr' : r ≤ P.lam R1 * (R / P.Λi) := by
    have : γ * R = lam * (R / P0.Λi) := by rw [hγ]; ring
    rw [elam, eΛi]; linarith
  obtain ⟨n, hn, hosc'⟩ := P.decay hP h23L h23U h24L h24U h31 hP31 hR1pos hratio a
    (by simp [ha]) hapos ha1 hstep hhalf hanti
    hν le_rfl hε hε1 hA hE hu hsol x0 t0 R hR (hsubR.trans hG) (hbdd.mono hsubR)
    ((osc_mono hbdd hsubR).trans hosc) r hr0 hr'
  rw [elam, eΛi] at hn
  rw [eh0] at hosc'
  have hmod := pow_le_holder hκ00 hκ01 hl0 hl1 (by positivity : 0 < R / P0.Λi) hr0
    (by rwa [elam, eΛi] at hr') hn
  have e : lam * (R / P0.Λi) = γ * R := by rw [hγ]; ring
  rw [e] at hmod
  calc osc u (cyl x0 t0 r (P0.h0 * r ^ p)) ≤ max (a n) (8 * ε) := hosc'
    _ ≤ a n + 8 * ε := max_le (by linarith) (by linarith [hapos n])
    _ ≤ (r / (γ * R)) ^ (Real.log (1 / κ0) / Real.log (1 / lam)) + 8 * ε := by
        simp only [ha]; linarith

end StefanModulus
