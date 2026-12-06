/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import StefanModulus.Lemma24
import StefanModulus.Theorem11

/-!
# Theorem 1.1 from the results quoted in the paper

`QuotedInputs` collects the results that the paper quotes from the literature and that are used
in the proof of Theorem 1.1, together with Proposition 3.1:

* Lemma 2.3 ([13, Lemma 2.2], [19, Lemma 2.1]);
* the energy estimates of Proposition 2.1 ([13, Proposition 2.1]);
* the parabolic Sobolev embedding ([8, Chapter I, Proposition 3.1]);
* Lemma 2.2 ([13, Lemma 2.1], [17, Lemma 2.1]);
* Lemma 3.1 ([1, Lemma 2.3], [17, Lemma 4.3]);
* Proposition 3.1 (proven in the paper from the quoted Lemmas 2.1, 3.2, 3.3 and Theorem 3.1);

and the capacity of annuli (A.2) ([15, §2.11]) is the hypothesis `CapBallFormula`.
Lemma 2.4 is *proven* here (`lemma24_of_cited`) from the energy estimates, the Sobolev
embedding and Lemma 2.2, following the proof in the paper; the capacity estimates (A.4) are
derived from (A.2) (`StefanModulus.CapacityBounds`).
-/

namespace StefanModulus

variable {N : ℕ}

/-- The results quoted by the paper (and Proposition 3.1) used in the proof of Theorem 1.1. -/
structure QuotedInputs (N : ℕ) (p Co C1 : ℝ) : Prop where
  lemma23Lower : Lemma23Lower N p Co C1
  lemma23Upper : Lemma23Upper N p Co C1
  energyLower : ∃ γE, 1 ≤ γE ∧ EnergyLower N p Co C1 γE
  energyUpper : ∃ γE, 1 ≤ γE ∧ EnergyUpper N p Co C1 γE
  sobolevLower : ∃ γS, 0 < γS ∧ SobolevLower N p γS
  sobolevUpper : ∃ γS, 0 < γS ∧ SobolevUpper N p γS
  lemma22Lower : Lemma22Lower N p Co C1
  lemma22Upper : Lemma22Upper N p Co C1
  lemma31 : Lemma31 N p Co C1
  prop31 : Prop31 N p Co C1

/-- The inputs of the reduction of oscillation, with Lemma 2.4 proven. -/
theorem QuotedInputs.toReductionInputs {p Co C1 : ℝ} (hq : QuotedInputs N p Co C1)
    (hN : 1 ≤ N) (hp : 2 < p) : ReductionInputs N p Co C1 :=
  have h24 := lemma24_of_cited hN hp hq.energyLower hq.energyUpper hq.sobolevLower
    hq.sobolevUpper hq.lemma22Lower hq.lemma22Upper
  ⟨hq.lemma23Lower, hq.lemma23Upper, h24.1, h24.2, hq.lemma31, hq.prop31⟩

/-- **Theorem 1.1 (I)**, `p = N ≥ 3`: logarithmic-exponential modulus of continuity. -/
theorem Theorem_1_1_I (hN : 3 ≤ N) {Co C1 ν : ℝ} (hν : 0 < ν)
    (hq : QuotedInputs N N Co C1) (hcap : CapBallFormula N N) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ γ < 1 ∧
      ∀ A, StructureCond N N Co C1 A →
      ∀ (E : Set (Sp N)) (T : ℝ), IsOpen E →
      ∀ u : SpT N → ℝ, IsStefanSol N ν A (openSlab E 0 T) u → BddOn u (slab E 0 T) →
        ApproxByRegSol N ν A E T u →
      ∀ K ⊆ slab E 0 T, ∀ R : ℝ, 0 < R →
        8 * R ≤ pParDist N (max 1 (osc u (slab E 0 T))) K E T →
      ∀ z0 ∈ K, ∀ z1 ∈ K, intrinsicDist N (max 1 (osc u (slab E 0 T))) z0 z1 ≤ γ * R →
        |u z0 - u z1| ≤ max 1 (osc u (slab E 0 T)) *
          Real.exp (-c * (Real.log (γ * R / intrinsicDist N (max 1 (osc u (slab E 0 T))) z0 z1))
            ^ ((N : ℝ)⁻¹)) :=
  theorem_1_1_I hN hν (hq.toReductionInputs (by omega) (by exact_mod_cast (by omega : 2 < N)))
    hcap

/-- **Theorem 1.1 (II)**, `p > max{2, N}`: Hölder modulus of continuity, with constants
independent of the latent heat `ν`. -/
theorem Theorem_1_1_II (hN : 1 ≤ N) {p Co C1 : ℝ} (hp : 2 < p) (hpN : (N : ℝ) < p)
    (hq : QuotedInputs N p Co C1) (hcap : CapBallFormula N p) :
    ∃ C β γ : ℝ, 1 < C ∧ 0 < β ∧ β < 1 ∧ 0 < γ ∧ γ < 1 ∧
      ∀ ν : ℝ, 0 < ν → ∀ A, StructureCond N p Co C1 A →
      ∀ (E : Set (Sp N)) (T : ℝ), IsOpen E →
      ∀ u : SpT N → ℝ, IsStefanSol p ν A (openSlab E 0 T) u → BddOn u (slab E 0 T) →
        ApproxByRegSol p ν A E T u →
      ∀ K ⊆ slab E 0 T, ∀ R : ℝ, 0 < R →
        8 * R ≤ pParDist p (max 1 (osc u (slab E 0 T))) K E T →
      ∀ z0 ∈ K, ∀ z1 ∈ K, intrinsicDist p (max 1 (osc u (slab E 0 T))) z0 z1 ≤ γ * R →
        |u z0 - u z1| ≤ C * max 1 (osc u (slab E 0 T)) *
          (intrinsicDist p (max 1 (osc u (slab E 0 T))) z0 z1 / R) ^ β :=
  theorem_1_1_II hN hp hpN (hq.toReductionInputs hN hp) hcap

end StefanModulus
