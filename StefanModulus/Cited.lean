/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Basic.WeakSolution
import StefanModulus.Capacity

/-!
# Results quoted by the paper, as explicit hypotheses

The paper relies on a number of results that it quotes from the literature without proof
(or with proofs only referenced).  Following the instructions of this formalisation project, we
do **not** add axioms: every such result is stated here as a `Prop`, and the theorems of the
paper that use it take it as an explicit hypothesis.  The statements are the specialisations
actually used in the paper.

* `Lemma23Lower`, `Lemma23Upper` — **Lemma 2.3** (second De Giorgi-type lemma, quoted from
  Gianazza–Liao [13, Lemma 2.2] / Liao [19, Lemma 2.1]), in the case where the measure-theoretic
  hypothesis is trivially satisfied, which is the only case used in Section 4 ("the
  measure-theoretical condition of Lemma 2.3 is automatically satisfied").  The constant `ν_o`
  is independent of the latent heat `ν`.
* `Lemma24Lower`, `Lemma24Upper` — **Lemma 2.4** (third De Giorgi-type lemma).  The paper proves
  it from the energy estimates of Proposition 2.1, the parabolic Sobolev embedding and Lemma 2.2
  (all quoted).  The proof shows that `δ` depends only on `{N,p,C_o,C_1}` (see (2.13)) and that
  `c₁` depends on `ν` only through an upper bound for `ν` (Remark 2.2); we record this uniformity.
* `Lemma31` — **Lemma 3.1** (quoted from [1, Lemma 2.3] / [17, Lemma 4.3]): truncations of
  solutions of the regularised problem away from the singularity are sub-solutions of
  `p`-Laplacian type equations with the same structure constants.
* `Prop31` — **Proposition 3.1** (expansion of positivity in terms of the `p`-capacity), proven in
  the paper from the quoted Lemma 2.1 (DiBenedetto–Gianazza–Vespri), Lemma 3.2 (Gianazza–Surnachev–
  Vespri), Theorem 3.1 (weak Harnack inequality, Kuusi) and Lemma 3.3.  See the remark below on the
  form of the statement.
* `CapLowerCritical`, `CapUpperCritical`, `CapLowerSuper` — the capacity estimates **(A.4)**,
  derived in the paper from the capacity of annuli (A.2) quoted from Heinonen–Kilpeläinen–Martio.
  For `p = N` the paper states that the lower bound "is actually an equality"; we use the
  corresponding two-sided comparability.

**Remark on Proposition 3.1.**  As printed, the proviso of Proposition 3.1 asks for the cylinder
`K_{4ρ}(x₀) × (t₀, t₀ + b^{2-p} θ̃ (4ρ)^p]` to lie in `E_T`; this cylinder extends beyond the end
of the time interval where the conclusion is claimed, so in Section 4.2 (where the conclusion is
needed up to the vertex of the cylinder) it may leave `E_T`.  Also the weak Harnack inequality
used in the proof needs more spatial room than `K_{4ρ}`, and the factor `b^{2-p}` must be at least
one for the intervals `J ⊆ I` of Section 4.2 to be nested.  Following Remark 3.1 of the paper
(the constant `η` can be taken smaller so that the conclusion holds over longer cylinders inside
`E_T`), we state the proposition with a conclusion interval `(t₀ + Bθ̃ρ^p, t₀ + 2Bθ̃ρ^p]`, `B ≥ 1`,
and with the proviso `K_{Λρ}(x₀) × (t₀, t₀ + 2Bθ̃ρ^p] ⊆ E_T` for a constant `Λ ≥ 1`, both
depending only on the data.
-/

namespace StefanModulus

open MeasureTheory Set

variable (N : ℕ)

/-- The space-time slab `E × (a, b]`. -/
def slab {N : ℕ} (E : Set (Sp N)) (a b : ℝ) : Set (SpT N) := E ×ˢ Ioc a b

/-- The open space-time slab `E × (a, b)`. -/
def openSlab {N : ℕ} (E : Set (Sp N)) (a b : ℝ) : Set (SpT N) := E ×ˢ Ioo a b

/-- The capacity term `Γ_p(α) = cap_p(K̄_{c̃α²}, K_3)` of Proposition 3.1. -/
noncomputable def capGamma {N : ℕ} (p ct α : ℝ) : ℝ :=
  capacity p (closedCube (0 : Sp N) (ct * α ^ 2)) (cube 0 3)

/-- Body of Lemma 2.3 (super-solutions, lower bound) with the constant `ν_o`. -/
def L23L (p Co C1 νo : ℝ) : Prop :=
    ∀ ν ε : ℝ, 0 < ν → 0 < ε → ε < 1 →
    ∀ A, StructureCond N p Co C1 A →
    ∀ (E : Set (Sp N)) (a b : ℝ), IsOpen E →
    ∀ u : SpT N → ℝ, ContinuousOn u (slab E a b) →
      IsRegSuperSol p ν ε A (openSlab E a b) u →
    ∀ (x0 : Sp N) (t1 ρ ξ ω μ h : ℝ), 0 < ρ → 0 < ξ → ξ < 1 → 0 < ω → 0 < h →
      h ≤ νo * (ξ * ω) ^ (2 - p) * ρ ^ p →
      cube x0 ρ ×ˢ Icc t1 (t1 + h) ⊆ slab E a b →
      (∀ z ∈ cube x0 ρ ×ˢ Icc t1 (t1 + h), μ ≤ u z) →
      (∀ x ∈ cube x0 ρ, μ + ξ * ω ≤ u (x, t1)) →
      ∀ z ∈ cube x0 (ρ / 2) ×ˢ Ioc t1 (t1 + h), μ + ξ * ω / 2 ≤ u z

/-- Body of Lemma 2.3 (sub-solutions, upper bound) with the constant `ν_o`. -/
def L23U (p Co C1 νo : ℝ) : Prop :=
    ∀ ν ε : ℝ, 0 < ν → 0 < ε → ε < 1 →
    ∀ A, StructureCond N p Co C1 A →
    ∀ (E : Set (Sp N)) (a b : ℝ), IsOpen E →
    ∀ u : SpT N → ℝ, ContinuousOn u (slab E a b) →
      IsRegSubSol p ν ε A (openSlab E a b) u →
    ∀ (x0 : Sp N) (t1 ρ ξ ω μ h : ℝ), 0 < ρ → 0 < ξ → ξ < 1 → 0 < ω → 0 < h →
      h ≤ νo * (ξ * ω) ^ (2 - p) * ρ ^ p →
      cube x0 ρ ×ˢ Icc t1 (t1 + h) ⊆ slab E a b →
      (∀ z ∈ cube x0 ρ ×ˢ Icc t1 (t1 + h), u z ≤ μ) →
      (∀ x ∈ cube x0 ρ, u (x, t1) ≤ μ - ξ * ω) →
      ∀ z ∈ cube x0 (ρ / 2) ×ˢ Ioc t1 (t1 + h), u z ≤ μ - ξ * ω / 2

/-- Body of Lemma 2.4 (super-solutions, lower bound) with constants `δ, c₁`, valid for all
latent heats `ν ≤ ν₀`. -/
def L24L (p Co C1 δ ν0 c1 : ℝ) : Prop :=
    ∀ ν ε : ℝ, 0 < ν → ν ≤ ν0 → 0 < ε → ε < 1 →
    ∀ A, StructureCond N p Co C1 A →
    ∀ (E : Set (Sp N)) (a b : ℝ), IsOpen E →
    ∀ u : SpT N → ℝ, ContinuousOn u (slab E a b) →
      IsRegSuperSol p ν ε A (openSlab E a b) u →
    ∀ (x0 : Sp N) (t1 ρ ξ ω μ : ℝ), 0 < ρ → 0 < ξ → ξ < 1 → 0 < ω → ξ * ω ≤ 1 →
      cube x0 (2 * ρ) ×ˢ Icc t1 (t1 + δ * (ξ * ω) ^ (2 - p) * ρ ^ p) ⊆ slab E a b →
      (∀ z ∈ cube x0 (2 * ρ) ×ˢ Icc t1 (t1 + δ * (ξ * ω) ^ (2 - p) * ρ ^ p), μ ≤ u z) →
      volume {x | x ∈ cube x0 (2 * ρ) ∧ u (x, t1) ≤ μ + ξ * ω} ≤
        ENNReal.ofReal (c1 * (ξ * ω) ^ ((N + 2 * p) / p)) * volume (cube x0 (2 * ρ)) →
      ∀ z ∈ cube x0 (ρ / 2) ×ˢ Ioc (t1 + (1 - 2 ^ (-p)) * (δ * (ξ * ω) ^ (2 - p) * ρ ^ p))
          (t1 + δ * (ξ * ω) ^ (2 - p) * ρ ^ p),
        μ + ξ * ω / 4 ≤ u z

/-- Body of Lemma 2.4 (sub-solutions, upper bound) with constants `δ, c₁`. -/
def L24U (p Co C1 δ ν0 c1 : ℝ) : Prop :=
    ∀ ν ε : ℝ, 0 < ν → ν ≤ ν0 → 0 < ε → ε < 1 →
    ∀ A, StructureCond N p Co C1 A →
    ∀ (E : Set (Sp N)) (a b : ℝ), IsOpen E →
    ∀ u : SpT N → ℝ, ContinuousOn u (slab E a b) →
      IsRegSubSol p ν ε A (openSlab E a b) u →
    ∀ (x0 : Sp N) (t1 ρ ξ ω μ : ℝ), 0 < ρ → 0 < ξ → ξ < 1 → 0 < ω → ξ * ω ≤ 1 →
      cube x0 (2 * ρ) ×ˢ Icc t1 (t1 + δ * (ξ * ω) ^ (2 - p) * ρ ^ p) ⊆ slab E a b →
      (∀ z ∈ cube x0 (2 * ρ) ×ˢ Icc t1 (t1 + δ * (ξ * ω) ^ (2 - p) * ρ ^ p), u z ≤ μ) →
      volume {x | x ∈ cube x0 (2 * ρ) ∧ μ - ξ * ω ≤ u (x, t1)} ≤
        ENNReal.ofReal (c1 * (ξ * ω) ^ ((N + 2 * p) / p)) * volume (cube x0 (2 * ρ)) →
      ∀ z ∈ cube x0 (ρ / 2) ×ˢ Ioc (t1 + (1 - 2 ^ (-p)) * (δ * (ξ * ω) ^ (2 - p) * ρ ^ p))
          (t1 + δ * (ξ * ω) ^ (2 - p) * ρ ^ p),
        u z ≤ μ - ξ * ω / 4

/-- **Lemma 3.1**: for a solution `u` of the regularised problem, `(u - k)_+` (`k > 0`) and
`(u - k)_-` (`k < -ε`) are sub-solutions of `p`-Laplacian type equations (3.1) with the same
structure constants. -/
def Lemma31 (p Co C1 : ℝ) : Prop :=
  ∀ ν ε : ℝ, 0 < ν → 0 < ε → ε < 1 →
  ∀ A, StructureCond N p Co C1 A →
  ∀ Ω : Set (SpT N), IsOpen Ω → ∀ u : SpT N → ℝ, IsRegSol p ν ε A Ω u →
    (∀ k : ℝ, 0 < k → ∃ A', StructureCond N p Co C1 A' ∧
        IsPSubSol p A' Ω (fun z => max (u z - k) 0)) ∧
    (∀ k : ℝ, k < -ε → ∃ A', StructureCond N p Co C1 A' ∧
        IsPSubSol p A' Ω (fun z => max (k - u z) 0))

/-- Body of Proposition 3.1 with constants `c̃, ξ̃, η, B, Λ`. -/
def P31 (p Co C1 ct ξt η B Λ : ℝ) : Prop :=
    ∀ A, StructureCond N p Co C1 A →
    ∀ (E : Set (Sp N)) (a b : ℝ), IsOpen E →
    ∀ v : SpT N → ℝ, ContinuousOn v (slab E a b) → (∀ z ∈ slab E a b, 0 ≤ v z) →
      IsPSuperSol p A (openSlab E a b) v →
    ∀ (x0 : Sp N) (t0 ρ k α : ℝ), 0 < ρ → 0 < k → 0 < α → α < 1 →
      cube x0 (Λ * ρ) ×ˢ
          Ioc t0 (t0 + 2 * B * (ξt * k * capGamma (N := N) p ct α) ^ (2 - p) * ρ ^ p) ⊆
        slab E a b →
      (∀ t ∈ Ioc t0 (t0 + (ξt * k * capGamma (N := N) p ct α) ^ (2 - p) * ρ ^ p),
        ENNReal.ofReal α * volume (cube x0 ρ) ≤ volume {x | x ∈ cube x0 ρ ∧ k ≤ v (x, t)}) →
      ∀ z ∈ cube x0 (ρ / 2) ×ˢ
          Ioc (t0 + B * (ξt * k * capGamma (N := N) p ct α) ^ (2 - p) * ρ ^ p)
            (t0 + 2 * B * (ξt * k * capGamma (N := N) p ct α) ^ (2 - p) * ρ ^ p),
        η * k * capGamma (N := N) p ct α ≤ v z

/-- **Lemma 2.3** (super-solutions, lower bound), in the case used in Section 4. -/
def Lemma23Lower (p Co C1 : ℝ) : Prop := ∃ νo : ℝ, 0 < νo ∧ νo < 1 ∧ L23L N p Co C1 νo

/-- **Lemma 2.3** (sub-solutions, upper bound), in the case used in Section 4. -/
def Lemma23Upper (p Co C1 : ℝ) : Prop := ∃ νo : ℝ, 0 < νo ∧ νo < 1 ∧ L23U N p Co C1 νo

/-- **Lemma 2.4** (super-solutions, lower bound): `δ` depends only on `{N,p,C_o,C_1}`, `c₁` also
on an upper bound `ν₀` of the latent heat. -/
def Lemma24Lower (p Co C1 : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ν0 : ℝ, 0 < ν0 → ∃ c1 : ℝ, 0 < c1 ∧ c1 < 1 ∧ L24L N p Co C1 δ ν0 c1

/-- **Lemma 2.4** (sub-solutions, upper bound). -/
def Lemma24Upper (p Co C1 : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ν0 : ℝ, 0 < ν0 → ∃ c1 : ℝ, 0 < c1 ∧ c1 < 1 ∧ L24U N p Co C1 δ ν0 c1

/-- **Proposition 3.1** (expansion of positivity with `p`-capacity), in the form described in the
module docstring. -/
def Prop31 (p Co C1 : ℝ) : Prop :=
  ∃ ct ξt η B Λ : ℝ, 0 < ct ∧ ct < 1 ∧ 0 < ξt ∧ ξt < 1 ∧ 0 < η ∧ η < 1 ∧ 1 ≤ B ∧ 1 ≤ Λ ∧
    P31 N p Co C1 ct ξt η B Λ

/-- **(A.4), `p = N`, lower bound**: `cap_N(K_δ, K_3) ≥ b₂ |ln δ|^{-(N-1)}`. -/
def CapLowerCritical : Prop :=
  ∃ b2 : ℝ, 0 < b2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    b2 * |Real.log δ| ^ (1 - (N : ℝ)) ≤ capacity N (closedCube (0 : Sp N) δ) (cube 0 3)

/-- **(A.4), `p = N`, upper bound** (the "equality" part of (A.4)). -/
def CapUpperCritical : Prop :=
  ∃ b2 : ℝ, 0 < b2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    capacity N (closedCube (0 : Sp N) δ) (cube 0 3) ≤ b2 * |Real.log δ| ^ (1 - (N : ℝ))

/-- **(A.4), `p > N`**: `cap_p(K_δ, K_3) ≥ b₁ > 0` for `δ ∈ (0,1)`. -/
def CapLowerSuper (p : ℝ) : Prop :=
  ∃ b1 : ℝ, 0 < b1 ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
    b1 ≤ capacity p (closedCube (0 : Sp N) δ) (cube 0 3)

/-- The collection of quoted results used in the proof of the reduction of oscillation
(Sections 4.1–4.4). -/
structure ReductionInputs (p Co C1 : ℝ) : Prop where
  lemma23Lower : Lemma23Lower N p Co C1
  lemma23Upper : Lemma23Upper N p Co C1
  lemma24Lower : Lemma24Lower N p Co C1
  lemma24Upper : Lemma24Upper N p Co C1
  lemma31 : Lemma31 N p Co C1
  prop31 : Prop31 N p Co C1

end StefanModulus
