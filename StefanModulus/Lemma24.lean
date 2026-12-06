/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.DeGiorgiCore

/-!
# Lemma 2.4 (third De Giorgi-type lemma) from the quoted ingredients

The paper proves Lemma 2.4 from

* the **energy estimates** of Proposition 2.1 (quoted from Gianazza–Liao [13, Prop. 2.1]),
* the **parabolic Sobolev embedding** (quoted from DiBenedetto [8, Ch. I, Prop. 3.1]),
* **Lemma 2.2** (first De Giorgi-type lemma, quoted from [13, Lemma 2.1], [17, Lemma 2.1]),
* the fast geometric convergence lemma (here: `TauCeti.tendsto_atTop_zero_of_le_mul_pow_mul_rpow`).

We state the quoted results as hypotheses, in the specialised forms used in the proof:

* `EnergyLower γE`: for a continuous weak super-solution `u` of (2.2) with weak gradient `Du`,
  every level `k`, cubes `K_r ⊂ K_R` and a cylinder `K_R × [t₁, t₁+S] ⊆ E_T`,
  `sup_t ∫_{K_r} (k-u)_+^2 + ∬_{K_r} |Du|^p 1_{[u<k]}` is at most
  `γ_E ((R-r)^{-p} ∬_{K_R} (k-u)_+^p + ∫_{K_R} (k-u(·,t₁))_+^2 + ν ∫_{K_R} (k-u(·,t₁))_+)`.
  This is Proposition 2.1 with a time-independent cut-off function `ζ` (equal to `1` on `K_r`,
  supported in `K_R`, `|Dζ| ≤ 2/(R-r)`), using `|D(u-k)_-| = |Du| 1_{[u<k]}` and the bound
  `∫_0^{(u-k)_-} H_ε'(k-s) s ds ≤ (u-k)_-` for the term involving the latent heat;
* `SobolevLower γS`: the parabolic Sobolev embedding applied to `(k-u)_+ ζ`:
  `∬_{K_r} (k-u)_+^q ≤ γ_S (∬_{K_R} |Du|^p 1_{[u<k]} + (R-r)^{-p} ∬_{K_R} (k-u)_+^p)
  (sup_t ∫_{K_R} (k-u)_+^2)^{p/N}`, `q = p(N+2)/N`;
* `Lemma22Lower`: Lemma 2.2 for super-solutions;

and the symmetric statements for sub-solutions.  From these we prove the statements
`Lemma24Lower` and `Lemma24Upper` used in Section 4 (with `δ` depending only on
`{N, p, C_o, C_1}`, as in (2.13), and `c₁` depending on an upper bound for `ν`, as in (2.10)).
-/

namespace StefanModulus

open MeasureTheory Set Real Filter Topology

variable {N : ℕ}

/-- **Proposition 2.1** (energy estimate, super-solutions), specialised form. -/
def EnergyLower (N : ℕ) (p Co C1 γE : ℝ) : Prop :=
  ∀ ν ε : ℝ, 0 < ν → 0 < ε → ε < 1 → ∀ A, StructureCond N p Co C1 A →
  ∀ (E : Set (Sp N)) (a b : ℝ), IsOpen E → ∀ (u : SpT N → ℝ) (Du : SpT N → Sp N),
    ContinuousOn u (slab E a b) →
    IsWeakSuperSolWith p (fun z => βε ν ε (u z)) A (openSlab E a b) u Du →
  ∀ (x0 : Sp N) (t1 S k r R : ℝ), 0 < r → r < R → 0 < S →
    cube x0 R ×ˢ Icc t1 (t1 + S) ⊆ slab E a b →
    (∀ t ∈ Ioc t1 (t1 + S), ∫ x in cube x0 r, (max (k - u (x, t)) 0) ^ 2 ≤
      dgRHS p ν γE u x0 t1 S k r R) ∧
    IntegrableOn (fun z => if u z < k then enorm (Du z) ^ p else 0) (tcyl x0 r t1 S) ∧
    ∫ z in tcyl x0 r t1 S, (if u z < k then enorm (Du z) ^ p else 0) ≤
      dgRHS p ν γE u x0 t1 S k r R

/-- **Parabolic Sobolev embedding** applied to `(k - u)_+ ζ`. -/
def SobolevLower (N : ℕ) (p γS : ℝ) : Prop :=
  ∀ (E : Set (Sp N)) (a b : ℝ), IsOpen E → ∀ (u : SpT N → ℝ) (Du : SpT N → Sp N),
    ContinuousOn u (slab E a b) → IsWeakGradX p (openSlab E a b) u Du →
  ∀ (x0 : Sp N) (t1 S k r R Λ G : ℝ), 0 < r → r < R → 0 < S →
    cube x0 R ×ˢ Icc t1 (t1 + S) ⊆ slab E a b → 0 ≤ Λ →
    (∀ t ∈ Ioc t1 (t1 + S), ∫ x in cube x0 R, (max (k - u (x, t)) 0) ^ 2 ≤ Λ) →
    ∫ z in tcyl x0 R t1 S, (if u z < k then enorm (Du z) ^ p else 0) ≤ G →
    ∫ z in tcyl x0 r t1 S, (max (k - u z) 0) ^ (p * (N + 2) / N) ≤
      γS * (G + (R - r) ^ (-p) * ∫ z in tcyl x0 R t1 S, (max (k - u z) 0) ^ p) * Λ ^ (p / N)

/-- Body of **Lemma 2.2** (super-solutions, lower bound) with constant `c_o`. -/
def L22L (N : ℕ) (p Co C1 ν0 co : ℝ) : Prop :=
  ∀ ν ε : ℝ, 0 < ν → ν ≤ ν0 → 0 < ε → ε < 1 → ∀ A, StructureCond N p Co C1 A →
  ∀ (E : Set (Sp N)) (a b : ℝ), IsOpen E → ∀ u : SpT N → ℝ, ContinuousOn u (slab E a b) →
    IsRegSuperSol p ν ε A (openSlab E a b) u →
  ∀ (x0 : Sp N) (t0 ρ ξ δ ω μ : ℝ), 0 < ρ → 0 < ξ → ξ < 1 → 0 < δ → δ < 1 → 0 < ω →
    ξ * ω ≤ 1 →
    cyl x0 t0 ρ (δ * (ξ * ω) ^ (2 - p) * ρ ^ p) ⊆ slab E a b →
    (∀ z ∈ cyl x0 t0 ρ (δ * (ξ * ω) ^ (2 - p) * ρ ^ p), μ ≤ u z) →
    volume.real ({z | u z ≤ μ + ξ * ω} ∩ cyl x0 t0 ρ (δ * (ξ * ω) ^ (2 - p) * ρ ^ p)) ≤
      co * δ ^ ((N : ℝ) / p) * (ξ * ω) ^ (((N : ℝ) + p) / p) *
        volume.real (cyl x0 t0 ρ (δ * (ξ * ω) ^ (2 - p) * ρ ^ p)) →
    ∀ z ∈ cyl x0 t0 (ρ / 2) (δ * (ξ * ω) ^ (2 - p) * (ρ / 2) ^ p), μ + ξ * ω / 2 ≤ u z

/-- **Lemma 2.2** (super-solutions): `c_o` depends on an upper bound `ν₀` of the latent heat. -/
def Lemma22Lower (N : ℕ) (p Co C1 : ℝ) : Prop :=
  ∀ ν0 : ℝ, 0 < ν0 → ∃ co : ℝ, 0 < co ∧ co < 1 ∧ L22L N p Co C1 ν0 co

/-- The `δ` of Lemma 2.4 (cf. (2.13)), depending only on the constants of the energy estimate
and of the Sobolev inequality. -/
noncomputable def lemma24δ (N : ℕ) (p γE γS : ℝ) : ℝ :=
  min (1 / 2) (dgC N p γE γS ^ (-(p / N)⁻¹) * dgb N p ^ (-((p / N) ^ 2)⁻¹) / 2 ^ N)

lemma dgC_pos (hN : 1 ≤ N) {p γE γS : ℝ} (hp : 0 < p) (hγE : 0 < γE) (hγS : 0 < γS) :
    0 < dgC N p γE γS := by
  unfold dgC
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  positivity

lemma lemma24δ_pos (hN : 1 ≤ N) {p γE γS : ℝ} (hp : 0 < p) (hγE : 0 < γE) (hγS : 0 < γS) :
    0 < lemma24δ N p γE γS := by
  unfold lemma24δ
  have := dgC_pos hN hp hγE hγS
  have : 0 < dgb N p := lt_trans one_pos (dgb_gt_one hN hp)
  apply lt_min (by norm_num); positivity

lemma lemma24δ_lt_one {p γE γS : ℝ} : lemma24δ N p γE γS < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)

lemma lemma24δ_small (hN : 1 ≤ N) {p γE γS : ℝ} (hp : 0 < p) (hγE : 0 < γE) (hγS : 0 < γS) :
    (2 : ℝ) ^ N ≤ (dgC N p γE γS * lemma24δ N p γE γS ^ (p / N)) ^ (-(p / N)⁻¹) *
      dgb N p ^ (-((p / N) ^ 2)⁻¹) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set δ := lemma24δ N p γE γS with hδ
  have hδ0 := lemma24δ_pos hN hp hγE hγS
  have hC := dgC_pos hN hp hγE hγS
  have hb : 0 < dgb N p := lt_trans one_pos (dgb_gt_one hN hp)
  have hα : 0 < p / N := by positivity
  have e : (dgC N p γE γS * δ ^ (p / N)) ^ (-(p / N)⁻¹) = dgC N p γE γS ^ (-(p / N)⁻¹) * δ⁻¹ := by
    rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hδ0.le,
      show p / N * -(p / N)⁻¹ = -1 by field_simp, Real.rpow_neg_one]
  rw [e]
  have hδle : δ ≤ dgC N p γE γS ^ (-(p / N)⁻¹) * dgb N p ^ (-((p / N) ^ 2)⁻¹) / 2 ^ N :=
    min_le_right _ _
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  set K := dgC N p γE γS ^ (-(p / N)⁻¹) * dgb N p ^ (-((p / N) ^ 2)⁻¹) with hK
  have hK0 : 0 < K := by positivity
  rw [le_div_iff₀ h2N] at hδle
  have : (2 : ℝ) ^ N ≤ K * δ⁻¹ := by
    rw [le_mul_inv_iff₀ hδ0]; linarith
  calc (2 : ℝ) ^ N ≤ K * δ⁻¹ := this
    _ = dgC N p γE γS ^ (-(p / N)⁻¹) * δ⁻¹ * dgb N p ^ (-((p / N) ^ 2)⁻¹) := by rw [hK]; ring

/-- The `c₁` of Lemma 2.4 (cf. (2.10)). -/
noncomputable def lemma24c1 (N : ℕ) (p δ co ν0 : ℝ) : ℝ :=
  co * (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) * 2 ^ (-(((N : ℝ) + p) / p)) * δ / (2 * max 1 ν0 * 2 ^ N)

lemma lemma24c1_pos {p δ co ν0 : ℝ} (hδ : 0 < δ) (hco : 0 < co) : 0 < lemma24c1 N p δ co ν0 := by
  unfold lemma24c1
  have : (0 : ℝ) < max 1 ν0 := lt_of_lt_of_le one_pos (le_max_left _ _)
  positivity

lemma lemma24c1_lt_one {p δ co ν0 : ℝ} (hp : 2 < p) (hδ : 0 < δ) (hδ1 : δ < 1) (hco : 0 < co)
    (hco1 : co < 1) : lemma24c1 N p δ co ν0 < 1 := by
  unfold lemma24c1
  have hp0 : 0 < p := by linarith
  have h1 : (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) ≤ 1 := by
    apply Real.rpow_le_one (by positivity) _ (by positivity)
    have : (2 : ℝ) ^ (2 - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    nlinarith [Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (2 - p)]
  have h2 : (2 : ℝ) ^ (-(((N : ℝ) + p) / p)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have : 0 ≤ ((N : ℝ) + p) / p := by positivity
      linarith)
  have hm : (1 : ℝ) ≤ max 1 ν0 := le_max_left _ _
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hden : 1 < 2 * max 1 ν0 * 2 ^ N := by nlinarith
  rw [div_lt_one (by linarith)]
  have hnum : co * (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) * 2 ^ (-(((N : ℝ) + p) / p)) * δ ≤ 1 := by
    have e1 : 0 ≤ (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) := by positivity
    have e2 : 0 ≤ (2 : ℝ) ^ (-(((N : ℝ) + p) / p)) := by positivity
    calc co * (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) * 2 ^ (-(((N : ℝ) + p) / p)) * δ
        ≤ 1 * 1 * 1 * 1 := by gcongr
      _ = 1 := by ring
  linarith


/-- The absorption inequality relating `c₁`, `X` and the intrinsic time scale. -/
lemma lemma24_hc1 (hN : 1 ≤ N) {p δ co ν0 ν w ρ : ℝ} (hp : 2 < p) (hδ : 0 < δ) (hco : 0 < co)
    (hνν0 : ν ≤ ν0) (hw : 0 < w) (hρ : 0 < ρ) :
    2 * max 1 ν * lemma24c1 N p δ co ν0 * w ^ (1 + ((N : ℝ) + 2 * p) / p) * (4 * ρ) ^ N ≤
      ρ ^ (-p) * w ^ p * (co * (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) * (w / 2) ^ (((N : ℝ) + p) / p)) *
        ((2 * ρ) ^ N * (δ * w ^ (2 - p) * ρ ^ p)) := by
  have hp0 : 0 < p := by linarith
  have hm : max 1 ν ≤ max 1 ν0 := max_le_max le_rfl hνν0
  have hm0 : (0 : ℝ) < max 1 ν0 := lt_of_lt_of_le one_pos (le_max_left _ _)
  set K := co * (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) * 2 ^ (-(((N : ℝ) + p) / p)) * δ with hK
  have hK0 : 0 < K := by positivity
  have hc1e : lemma24c1 N p δ co ν0 = K / (2 * max 1 ν0 * 2 ^ N) := rfl
  -- right-hand side
  have hR : ρ ^ (-p) * w ^ p * (co * (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) *
      (w / 2) ^ (((N : ℝ) + p) / p)) * ((2 * ρ) ^ N * (δ * w ^ (2 - p) * ρ ^ p)) =
      K * w ^ (1 + ((N : ℝ) + 2 * p) / p) * (2 * ρ) ^ N := by
    rw [Real.div_rpow hw.le (by norm_num), div_eq_mul_inv (w ^ _), ← Real.rpow_neg (by norm_num)]
    have e1 : ρ ^ (-p) * ρ ^ p = 1 := by rw [← Real.rpow_add hρ]; simp
    have e2 : w ^ p * w ^ (2 - p) * w ^ (((N : ℝ) + p) / p) = w ^ (1 + ((N : ℝ) + 2 * p) / p) := by
      rw [← Real.rpow_add hw, ← Real.rpow_add hw]; congr 1; field_simp; ring
    rw [hK]
    calc ρ ^ (-p) * w ^ p * (co * (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) *
          (w ^ (((N : ℝ) + p) / p) * 2 ^ (-(((N : ℝ) + p) / p)))) *
          ((2 * ρ) ^ N * (δ * w ^ (2 - p) * ρ ^ p))
        = (ρ ^ (-p) * ρ ^ p) * (co * (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) *
            2 ^ (-(((N : ℝ) + p) / p)) * δ) *
            (w ^ p * w ^ (2 - p) * w ^ (((N : ℝ) + p) / p)) * (2 * ρ) ^ N := by ring
      _ = _ := by rw [e1, e2]; ring
  rw [hR, hc1e]
  have e4 : (4 * ρ) ^ N = 2 ^ N * (2 * ρ) ^ N := by rw [← mul_pow]; ring
  rw [e4]
  have hW : 0 ≤ w ^ (1 + ((N : ℝ) + 2 * p) / p) * (2 * ρ) ^ N := by positivity
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  calc 2 * max 1 ν * (K / (2 * max 1 ν0 * 2 ^ N)) * w ^ (1 + ((N : ℝ) + 2 * p) / p) *
        (2 ^ N * (2 * ρ) ^ N)
      = K * (max 1 ν / max 1 ν0) * (w ^ (1 + ((N : ℝ) + 2 * p) / p) * (2 * ρ) ^ N) := by
        field_simp
    _ ≤ K * 1 * (w ^ (1 + ((N : ℝ) + 2 * p) / p) * (2 * ρ) ^ N) := by
        gcongr; rw [div_le_one hm0]; exact hm
    _ = K * w ^ (1 + ((N : ℝ) + 2 * p) / p) * (2 * ρ) ^ N := by ring

/-- `δ 2^{2-p} (ξω/2)^{2-p} = δ (ξω)^{2-p}`. -/
lemma lemma24_len {p δ ξ ω : ℝ} (hξ : 0 < ξ) (hω : 0 < ω) :
    δ * 2 ^ (2 - p) * (ξ / 2 * ω) ^ (2 - p) = δ * (ξ * ω) ^ (2 - p) := by
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
  congr 2; ring

/-- **Lemma 2.4 (super-solutions)** from the quoted energy estimate, Sobolev inequality and
Lemma 2.2. -/
theorem l24L_of_cited (hN : 1 ≤ N) {p Co C1 γE γS ν0 co : ℝ} (hp : 2 < p) (hγE : 1 ≤ γE)
    (hγS : 0 < γS) (hco : 0 < co) (hEn : EnergyLower N p Co C1 γE) (hSob : SobolevLower N p γS)
    (h22 : L22L N p Co C1 ν0 co) :
    L24L N p Co C1 (lemma24δ N p γE γS) ν0 (lemma24c1 N p (lemma24δ N p γE γS) co ν0) := by
  intro ν ε hν hνν0 hε hε1 A hA E a b hE u hu hsup x0 t1 ρ ξ ω μ hρ hξ hξ1 hω hξω hsub hlow hmeas
  have hp0 : 0 < p := by linarith
  obtain ⟨Du, hDu⟩ := hsup
  set δ := lemma24δ N p γE γS with hδdef
  have hδ0 : 0 < δ := lemma24δ_pos hN hp0 (by linarith) hγS
  have hδ1 : δ < 1 := lemma24δ_lt_one
  set w := ξ * ω with hwdef
  have hw : 0 < w := by positivity
  set T := δ * w ^ (2 - p) * ρ ^ p with hTdef
  have hT : 0 < T := by positivity
  have hsubR : ∀ R, R ≤ 2 * ρ → cube x0 R ×ˢ Icc t1 (t1 + T) ⊆ slab E a b :=
    fun R hR => (prod_mono (cube_mono hR) le_rfl).trans hsub
  have h : DGHyp N p ν γE γS u (fun k z => if u z < k then enorm (Du z) ^ p else 0) x0 t1 ρ T μ :=
    { cont := hu.mono hsub
      low := hlow
      gr_nonneg := fun k z => by
        split_ifs
        · exact Real.rpow_nonneg (enorm_nonneg _) _
        · exact le_rfl
      energy := fun k r R hr hrR hR =>
        hEn ν ε hν hε hε1 A hA E a b hE u Du hu hDu x0 t1 T k r R (by linarith) hrR hT
          (hsubR R hR)
      sobolev := fun k r R Λ G hr hrR hR hΛ hsupΛ hG =>
        hSob E a b hE u Du hu hDu.1 x0 t1 T k r R Λ G (by linarith) hrR hT (hsubR R hR) hΛ
          hsupΛ hG }
  set X := co * (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) * (w / 2) ^ (((N : ℝ) + p) / p) with hX
  have hX0 : 0 < X := by positivity
  -- the initial measure information in real form
  have hm0 : volume.real ({x | u (x, t1) ≤ μ + w} ∩ cube x0 (2 * ρ)) ≤
      lemma24c1 N p δ co ν0 * w ^ (((N : ℝ) + 2 * p) / p) * volume.real (cube x0 (2 * ρ)) := by
    have e : {x | u (x, t1) ≤ μ + w} ∩ cube x0 (2 * ρ) =
        {x | x ∈ cube x0 (2 * ρ) ∧ u (x, t1) ≤ μ + ξ * ω} := by
      ext x; simp only [mem_inter_iff, mem_setOf_eq]; tauto
    rw [e, Measure.real, Measure.real]
    have hfin : ENNReal.ofReal (lemma24c1 N p δ co ν0 * (ξ * ω) ^ (((N : ℝ) + 2 * p) / p)) *
        volume (cube x0 (2 * ρ)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_cube_lt_top x0 (by positivity)).ne
    refine (ENNReal.toReal_mono hfin hmeas).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
      have := lemma24c1_pos (N := N) (p := p) (ν0 := ν0) hδ0 hco; positivity)]
  have hc1 := lemma24_hc1 hN hp hδ0 hco hνν0 hw hρ (ν0 := ν0)
  -- Lemma 2.2 applied with `ξ/2` and `δ 2^{2-p}`
  have hcylT : cyl x0 (t1 + T) ρ (δ * 2 ^ (2 - p) * (ξ / 2 * ω) ^ (2 - p) * ρ ^ p) =
      tcyl x0 ρ t1 T := by
    rw [lemma24_len hξ hω, show δ * (ξ * ω) ^ (2 - p) * ρ ^ p = T from rfl]
    simp only [cyl, tcyl, add_sub_cancel_right]
  have hδ21 : δ * 2 ^ (2 - p) < 1 := by
    have : (2 : ℝ) ^ (2 - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    nlinarith [Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (2 - p)]
  have hsubρ : tcyl x0 ρ t1 T ⊆ cube x0 (2 * ρ) ×ˢ Icc t1 (t1 + T) :=
    prod_mono (cube_mono (by linarith)) Ioc_subset_Icc_self
  have h22w : volume.real ({z | u z ≤ μ + w / 2} ∩ tcyl x0 ρ t1 T) ≤
      X * volume.real (tcyl x0 ρ t1 T) →
      ∀ z ∈ cube x0 (ρ / 2) ×ˢ Ioc (t1 + (1 - 2 ^ (-p)) * T) (t1 + T), μ + w / 4 ≤ u z := by
    intro hXm
    have hconc := h22 ν ε hν hνν0 hε hε1 A hA E a b hE u hu ⟨Du, hDu⟩ x0 (t1 + T) ρ (ξ / 2)
      (δ * 2 ^ (2 - p)) ω μ hρ (by positivity) (by linarith) (by positivity) hδ21 hω
      (by nlinarith) (by rw [hcylT]; exact hsubρ.trans hsub)
      (by rw [hcylT]; exact fun z hz => hlow z (hsubρ hz))
      (by
        rw [hcylT]
        have e1 : μ + ξ / 2 * ω = μ + w / 2 := by rw [hwdef]; ring
        have e2 : co * (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) * (ξ / 2 * ω) ^ (((N : ℝ) + p) / p) =
            X := by
          rw [hX, hwdef]; congr 2; ring
        rw [e1, e2]; exact hXm)
    intro z hz
    have hlen : δ * 2 ^ (2 - p) * (ξ / 2 * ω) ^ (2 - p) * (ρ / 2) ^ p = 2 ^ (-p) * T := by
      rw [lemma24_len hξ hω, Real.div_rpow hρ.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num)]
      rw [hTdef, hwdef]; ring
    have hmem : z ∈ cyl x0 (t1 + T) (ρ / 2)
        (δ * 2 ^ (2 - p) * (ξ / 2 * ω) ^ (2 - p) * (ρ / 2) ^ p) := by
      rw [hlen]
      obtain ⟨hz1, hz2, hz3⟩ := hz
      refine ⟨hz1, ?_, hz3⟩
      linarith
    have hv := hconc z hmem
    have e : μ + ξ / 2 * ω / 2 = μ + w / 4 := by rw [hwdef]; ring
    linarith
  exact h.conclusion hN hp hγE hγS hν hρ hw (by rw [hwdef]; exact hξω) hδ0 rfl hX0 hm0 hc1
    (lemma24δ_small hN hp0 (by linarith) hγS) h22w


/-! ### Sub-solutions -/

/-- The right-hand side of the energy estimate for `(u - k)_+`. -/
noncomputable def dgRHSU (p ν γE : ℝ) (u : SpT N → ℝ) (x0 : Sp N) (t1 T k r R : ℝ) : ℝ :=
  γE * ((R - r) ^ (-p) * (∫ z in tcyl x0 R t1 T, (max (u z - k) 0) ^ p) +
    (∫ x in cube x0 R, (max (u (x, t1) - k) 0) ^ 2) + ν * ∫ x in cube x0 R, max (u (x, t1) - k) 0)

/-- **Proposition 2.1** (energy estimate, sub-solutions), specialised form. -/
def EnergyUpper (N : ℕ) (p Co C1 γE : ℝ) : Prop :=
  ∀ ν ε : ℝ, 0 < ν → 0 < ε → ε < 1 → ∀ A, StructureCond N p Co C1 A →
  ∀ (E : Set (Sp N)) (a b : ℝ), IsOpen E → ∀ (u : SpT N → ℝ) (Du : SpT N → Sp N),
    ContinuousOn u (slab E a b) →
    IsWeakSubSolWith p (fun z => βε ν ε (u z)) A (openSlab E a b) u Du →
  ∀ (x0 : Sp N) (t1 S k r R : ℝ), 0 < r → r < R → 0 < S →
    cube x0 R ×ˢ Icc t1 (t1 + S) ⊆ slab E a b →
    (∀ t ∈ Ioc t1 (t1 + S), ∫ x in cube x0 r, (max (u (x, t) - k) 0) ^ 2 ≤
      dgRHSU p ν γE u x0 t1 S k r R) ∧
    IntegrableOn (fun z => if k < u z then enorm (Du z) ^ p else 0) (tcyl x0 r t1 S) ∧
    ∫ z in tcyl x0 r t1 S, (if k < u z then enorm (Du z) ^ p else 0) ≤
      dgRHSU p ν γE u x0 t1 S k r R

/-- **Parabolic Sobolev embedding** applied to `(u - k)_+ ζ`. -/
def SobolevUpper (N : ℕ) (p γS : ℝ) : Prop :=
  ∀ (E : Set (Sp N)) (a b : ℝ), IsOpen E → ∀ (u : SpT N → ℝ) (Du : SpT N → Sp N),
    ContinuousOn u (slab E a b) → IsWeakGradX p (openSlab E a b) u Du →
  ∀ (x0 : Sp N) (t1 S k r R Λ G : ℝ), 0 < r → r < R → 0 < S →
    cube x0 R ×ˢ Icc t1 (t1 + S) ⊆ slab E a b → 0 ≤ Λ →
    (∀ t ∈ Ioc t1 (t1 + S), ∫ x in cube x0 R, (max (u (x, t) - k) 0) ^ 2 ≤ Λ) →
    ∫ z in tcyl x0 R t1 S, (if k < u z then enorm (Du z) ^ p else 0) ≤ G →
    ∫ z in tcyl x0 r t1 S, (max (u z - k) 0) ^ (p * (N + 2) / N) ≤
      γS * (G + (R - r) ^ (-p) * ∫ z in tcyl x0 R t1 S, (max (u z - k) 0) ^ p) * Λ ^ (p / N)

/-- Body of **Lemma 2.2** (sub-solutions, upper bound) with constant `c_o`. -/
def L22U (N : ℕ) (p Co C1 ν0 co : ℝ) : Prop :=
  ∀ ν ε : ℝ, 0 < ν → ν ≤ ν0 → 0 < ε → ε < 1 → ∀ A, StructureCond N p Co C1 A →
  ∀ (E : Set (Sp N)) (a b : ℝ), IsOpen E → ∀ u : SpT N → ℝ, ContinuousOn u (slab E a b) →
    IsRegSubSol p ν ε A (openSlab E a b) u →
  ∀ (x0 : Sp N) (t0 ρ ξ δ ω μ : ℝ), 0 < ρ → 0 < ξ → ξ < 1 → 0 < δ → δ < 1 → 0 < ω →
    ξ * ω ≤ 1 →
    cyl x0 t0 ρ (δ * (ξ * ω) ^ (2 - p) * ρ ^ p) ⊆ slab E a b →
    (∀ z ∈ cyl x0 t0 ρ (δ * (ξ * ω) ^ (2 - p) * ρ ^ p), u z ≤ μ) →
    volume.real ({z | μ - ξ * ω ≤ u z} ∩ cyl x0 t0 ρ (δ * (ξ * ω) ^ (2 - p) * ρ ^ p)) ≤
      co * δ ^ ((N : ℝ) / p) * (ξ * ω) ^ (((N : ℝ) + p) / p) *
        volume.real (cyl x0 t0 ρ (δ * (ξ * ω) ^ (2 - p) * ρ ^ p)) →
    ∀ z ∈ cyl x0 t0 (ρ / 2) (δ * (ξ * ω) ^ (2 - p) * (ρ / 2) ^ p), u z ≤ μ - ξ * ω / 2

/-- **Lemma 2.2** (sub-solutions). -/
def Lemma22Upper (N : ℕ) (p Co C1 : ℝ) : Prop :=
  ∀ ν0 : ℝ, 0 < ν0 → ∃ co : ℝ, 0 < co ∧ co < 1 ∧ L22U N p Co C1 ν0 co

lemma max_neg_sub (k a : ℝ) : max (k - -a) 0 = max (a - -k) 0 := by ring_nf

lemma dgRHS_neg (p ν γE : ℝ) (u : SpT N → ℝ) (x0 : Sp N) (t1 T k r R : ℝ) :
    dgRHS p ν γE (fun z => -u z) x0 t1 T k r R = dgRHSU p ν γE u x0 t1 T (-k) r R := by
  simp only [dgRHS, dgRHSU, max_neg_sub]

/-- **Lemma 2.4 (sub-solutions)** from the quoted energy estimate, Sobolev inequality and
Lemma 2.2, by applying the abstract De Giorgi iteration to `-u`. -/
theorem l24U_of_cited (hN : 1 ≤ N) {p Co C1 γE γS ν0 co : ℝ} (hp : 2 < p) (hγE : 1 ≤ γE)
    (hγS : 0 < γS) (hco : 0 < co) (hEn : EnergyUpper N p Co C1 γE) (hSob : SobolevUpper N p γS)
    (h22 : L22U N p Co C1 ν0 co) :
    L24U N p Co C1 (lemma24δ N p γE γS) ν0 (lemma24c1 N p (lemma24δ N p γE γS) co ν0) := by
  intro ν ε hν hνν0 hε hε1 A hA E a b hE u hu hsub' x0 t1 ρ ξ ω μ hρ hξ hξ1 hω hξω hsub hup hmeas
  have hp0 : 0 < p := by linarith
  obtain ⟨Du, hDu⟩ := hsub'
  set δ := lemma24δ N p γE γS with hδdef
  have hδ0 : 0 < δ := lemma24δ_pos hN hp0 (by linarith) hγS
  have hδ1 : δ < 1 := lemma24δ_lt_one
  set w := ξ * ω with hwdef
  have hw : 0 < w := by positivity
  set T := δ * w ^ (2 - p) * ρ ^ p with hTdef
  have hT : 0 < T := by positivity
  have hsubR : ∀ R, R ≤ 2 * ρ → cube x0 R ×ˢ Icc t1 (t1 + T) ⊆ slab E a b :=
    fun R hR => (prod_mono (cube_mono hR) le_rfl).trans hsub
  set v : SpT N → ℝ := fun z => -u z with hv
  have h : DGHyp N p ν γE γS v (fun k z => if -k < u z then enorm (Du z) ^ p else 0) x0 t1 ρ T
      (-μ) :=
    { cont := (hu.mono hsub).neg
      low := fun z hz => by simp only [hv]; linarith [hup z hz]
      gr_nonneg := fun k z => by
        split_ifs
        · exact Real.rpow_nonneg (enorm_nonneg _) _
        · exact le_rfl
      energy := fun k r R hr hrR hR => by
        obtain ⟨h1, h2, h3⟩ := hEn ν ε hν hε hε1 A hA E a b hE u Du hu hDu x0 t1 T (-k) r R
          (by linarith) hrR hT (hsubR R hR)
        rw [dgRHS_neg]
        refine ⟨fun t ht => ?_, h2, h3⟩
        simpa only [hv, max_neg_sub] using h1 t ht
      sobolev := fun k r R Λ G hr hrR hR hΛ hsupΛ hG => by
        have := hSob E a b hE u Du hu hDu.1 x0 t1 T (-k) r R Λ G (by linarith) hrR hT
          (hsubR R hR) hΛ (fun t ht => by simpa only [hv, max_neg_sub] using hsupΛ t ht) hG
        simpa only [hv, max_neg_sub] using this }
  set X := co * (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) * (w / 2) ^ (((N : ℝ) + p) / p) with hX
  have hX0 : 0 < X := by positivity
  have hm0 : volume.real ({x | v (x, t1) ≤ -μ + w} ∩ cube x0 (2 * ρ)) ≤
      lemma24c1 N p δ co ν0 * w ^ (((N : ℝ) + 2 * p) / p) * volume.real (cube x0 (2 * ρ)) := by
    have e : {x | v (x, t1) ≤ -μ + w} ∩ cube x0 (2 * ρ) =
        {x | x ∈ cube x0 (2 * ρ) ∧ μ - ξ * ω ≤ u (x, t1)} := by
      ext x; simp only [hv, mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
    rw [e, Measure.real, Measure.real]
    have hfin : ENNReal.ofReal (lemma24c1 N p δ co ν0 * (ξ * ω) ^ (((N : ℝ) + 2 * p) / p)) *
        volume (cube x0 (2 * ρ)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_cube_lt_top x0 (by positivity)).ne
    refine (ENNReal.toReal_mono hfin hmeas).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by
      have := lemma24c1_pos (N := N) (p := p) (ν0 := ν0) hδ0 hco; positivity)]
  have hc1 := lemma24_hc1 hN hp hδ0 hco hνν0 hw hρ (ν0 := ν0)
  have hcylT : cyl x0 (t1 + T) ρ (δ * 2 ^ (2 - p) * (ξ / 2 * ω) ^ (2 - p) * ρ ^ p) =
      tcyl x0 ρ t1 T := by
    rw [lemma24_len hξ hω, show δ * (ξ * ω) ^ (2 - p) * ρ ^ p = T from rfl]
    simp only [cyl, tcyl, add_sub_cancel_right]
  have hδ21 : δ * 2 ^ (2 - p) < 1 := by
    have : (2 : ℝ) ^ (2 - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    nlinarith [Real.rpow_nonneg (show (0:ℝ) ≤ 2 by norm_num) (2 - p)]
  have hsubρ : tcyl x0 ρ t1 T ⊆ cube x0 (2 * ρ) ×ˢ Icc t1 (t1 + T) :=
    prod_mono (cube_mono (by linarith)) Ioc_subset_Icc_self
  have h22w : volume.real ({z | v z ≤ -μ + w / 2} ∩ tcyl x0 ρ t1 T) ≤
      X * volume.real (tcyl x0 ρ t1 T) →
      ∀ z ∈ cube x0 (ρ / 2) ×ˢ Ioc (t1 + (1 - 2 ^ (-p)) * T) (t1 + T), -μ + w / 4 ≤ v z := by
    intro hXm
    have hconc := h22 ν ε hν hνν0 hε hε1 A hA E a b hE u hu ⟨Du, hDu⟩ x0 (t1 + T) ρ (ξ / 2)
      (δ * 2 ^ (2 - p)) ω μ hρ (by positivity) (by linarith) (by positivity) hδ21 hω
      (by nlinarith) (by rw [hcylT]; exact hsubρ.trans hsub)
      (by rw [hcylT]; exact fun z hz => hup z (hsubρ hz))
      (by
        rw [hcylT]
        have e1 : {z | μ - ξ / 2 * ω ≤ u z} = {z | v z ≤ -μ + w / 2} := by
          ext z; simp only [hv, hwdef, mem_setOf_eq]; constructor <;> intro h <;> linarith
        have e2 : co * (δ * 2 ^ (2 - p)) ^ ((N : ℝ) / p) * (ξ / 2 * ω) ^ (((N : ℝ) + p) / p) =
            X := by
          rw [hX, hwdef]; congr 2; ring
        rw [e1, e2]; exact hXm)
    intro z hz
    have hlen : δ * 2 ^ (2 - p) * (ξ / 2 * ω) ^ (2 - p) * (ρ / 2) ^ p = 2 ^ (-p) * T := by
      rw [lemma24_len hξ hω, Real.div_rpow hρ.le (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num)]
      rw [hTdef, hwdef]; ring
    have hmem : z ∈ cyl x0 (t1 + T) (ρ / 2)
        (δ * 2 ^ (2 - p) * (ξ / 2 * ω) ^ (2 - p) * (ρ / 2) ^ p) := by
      rw [hlen]
      obtain ⟨hz1, hz2, hz3⟩ := hz
      refine ⟨hz1, ?_, hz3⟩
      linarith
    have hv' := hconc z hmem
    simp only [hv]
    have e : μ - ξ / 2 * ω / 2 = μ - w / 4 := by rw [hwdef]; ring
    linarith
  have hfin := h.conclusion hN hp hγE hγS hν hρ hw (by rw [hwdef]; exact hξω) hδ0 rfl hX0 hm0 hc1
    (lemma24δ_small hN hp0 (by linarith) hγS) h22w
  intro z hz
  have := hfin z hz
  simp only [hv] at this
  linarith

/-- **Lemma 2.4 (both versions)** from the quoted energy estimates, Sobolev inequalities and
Lemma 2.2. -/
theorem lemma24_of_cited (hN : 1 ≤ N) {p Co C1 : ℝ} (hp : 2 < p)
    (hEL : ∃ γE, 1 ≤ γE ∧ EnergyLower N p Co C1 γE) (hEU : ∃ γE, 1 ≤ γE ∧ EnergyUpper N p Co C1 γE)
    (hSL : ∃ γS, 0 < γS ∧ SobolevLower N p γS) (hSU : ∃ γS, 0 < γS ∧ SobolevUpper N p γS)
    (h22L : Lemma22Lower N p Co C1) (h22U : Lemma22Upper N p Co C1) :
    Lemma24Lower N p Co C1 ∧ Lemma24Upper N p Co C1 := by
  have hp0 : 0 < p := by linarith
  obtain ⟨γEL, hγEL, hEL⟩ := hEL
  obtain ⟨γEU, hγEU, hEU⟩ := hEU
  obtain ⟨γSL, hγSL, hSL⟩ := hSL
  obtain ⟨γSU, hγSU, hSU⟩ := hSU
  refine ⟨⟨lemma24δ N p γEL γSL, lemma24δ_pos hN hp0 (by linarith) hγSL, lemma24δ_lt_one, ?_⟩,
    ⟨lemma24δ N p γEU γSU, lemma24δ_pos hN hp0 (by linarith) hγSU, lemma24δ_lt_one, ?_⟩⟩
  · intro ν0 hν0
    obtain ⟨co, hco0, hco1, h22⟩ := h22L ν0 hν0
    exact ⟨_, lemma24c1_pos (lemma24δ_pos hN hp0 (by linarith) hγSL) hco0,
      lemma24c1_lt_one hp (lemma24δ_pos hN hp0 (by linarith) hγSL) lemma24δ_lt_one hco0 hco1,
      l24L_of_cited hN hp hγEL hγSL hco0 hEL hSL h22⟩
  · intro ν0 hν0
    obtain ⟨co, hco0, hco1, h22⟩ := h22U ν0 hν0
    exact ⟨_, lemma24c1_pos (lemma24δ_pos hN hp0 (by linarith) hγSU) hco0,
      lemma24c1_lt_one hp (lemma24δ_pos hN hp0 (by linarith) hγSU) lemma24δ_lt_one hco0 hco1,
      l24U_of_cited hN hp hγEU hγSU hco0 hEU hSU h22⟩

end StefanModulus
