```bash
claude "/goal $(cat PROMPT.md)"
```

# Lean formalization of arXiv:2408.11555

**U. Gianazza, N. Liao, J.M. Urbano — *Improved moduli of continuity for degenerate phase transitions*.**

Built on the latest Mathlib (through TauCeti) and [TauCeti](https://github.com/TauCetiProject/TauCeti)
(pinned in `lakefile.toml` / `lake-manifest.json`; toolchain `leanprover/lean4:v4.37.0-rc1`).
Build with `lake exe cache get && lake build`.

## Main results

`StefanModulus/Quoted.lean`:

* `Theorem_1_1_I` — **Theorem 1.1 (I)**, `p = N ≥ 3`:
  `|u(x₀,t₀) − u(x₁,t₁)| ≤ M exp(−c (ln(γR/r))^{1/N})`, `r = |x₀−x₁| + M^{(N−2)/N}|t₀−t₁|^{1/N} ≤ γR`.
* `Theorem_1_1_II` — **Theorem 1.1 (II)**, `p > max{2,N}`:
  `|u(x₀,t₀) − u(x₁,t₁)| ≤ C M (r/R)^β` with `C > 1`, `β ∈ (0,1)`, `γ`, **independent of the latent heat ν**.

Here `M = max{1, osc_{E_T} u}`, `8R ≤ p-dist_par(K, ∂_par E_T)` (definition (2.1)), and, as in the paper
(§2.1, "a standard assumption"), `u` is the locally uniform limit of continuous solutions of the
regularised problems (2.2) with `ε_j → 0` (`ApproxByRegSol`).
`#print axioms` for both theorems: `propext, Classical.choice, Quot.sound` only. **No `sorry`, no axioms.**

## What is proven and what is assumed

Results the paper **quotes from the literature** are not reproved; they are explicit hypotheses
(`QuotedInputs`, `CapBallFormula`), stated in the specialised form used:
Lemma 2.3, the energy estimates (Prop. 2.1), the parabolic Sobolev embedding, Lemma 2.2, Lemma 3.1,
and the capacity of annuli (A.2).

**Formalized with full proofs (from those hypotheses):**
* Definitions: β, β_ε, H_ε (1.2)/(2.2); structure conditions (1.3); weak sub/super-solutions (Def. 2.1,
  (2.2), (3.1)); cubes, cylinders, parabolic boundary, p-parabolic distance (2.1); p-capacity (App. A).
* Lemma 2.4 (De Giorgi iteration, using TauCeti's fast geometric convergence) — `Lemma24.lean`, `DeGiorgiCore.lean`.
* Sections 4.1–4.4 (reduction of oscillation, both cases, both alternatives) — `Reduction.lean`.
* Section 4.5 iteration, Appendix B (`AppendixB.lean`), Section 4.7 Hölder iteration — `Iteration.lean`,
  `ModulusCritical.lean`, `ModulusHolder.lean`.
* Section 4.6: intrinsic rescaling of weak solutions (`Rescale.lean`), passage to compact sets via the
  p-parabolic distance, two-point estimate and the limit ε → 0 (`Main.lean`, `Theorem11.lean`).
* Appendix A: monotonicity, (A.1) scaling, translation invariance, (A.3), and (A.4) derived from (A.2)
  (`Capacity*.lean`).
* Structural facts: rescaling/reflection invariance of (1.3), "constant minus sub-solution is a super-solution".

**Not formalized (remaining gap):** the proof of **Proposition 3.1** (expansion of positivity via capacity).
It enters as a hypothesis (`Prop31`, field of `QuotedInputs`). Its proof combines four quoted results
(Lemmas 2.1, 3.2, 3.3, Thm 3.1) with slicing of weak gradients in time, which this development does not provide.
We state it in a corrected form (see `Cited.lean`): the printed proviso `K_{4ρ}×(t₀, t₀+b^{2−p}θ̃(4ρ)^p] ⊆ E_T`
extends past the conclusion interval and the factor `b^{2−p} < 1` is inconsistent with `J ⊆ I` in §4.2; following
Remark 3.1 we use a conclusion interval `(t₀+Bθ̃ρ^p, t₀+2Bθ̃ρ^p]`, `B ≥ 1`, and proviso `K_{Λρ}×(t₀,t₀+2Bθ̃ρ^p] ⊆ E_T`.

Other deviations (our choices, all proven): the De Giorgi recursion uses Markov's inequality for `(k−u)_+^q`
(exponent `1+p/N` instead of `1+1/(N+2)`); Section 4 constants were re-derived (the extracted text of the paper
lost several symbols), with a radius factor κ to absorb the waiting time of Lemma 2.4.

## Statistics

| Quantity | Value |
|---|---|
| Time cost | ≈ 2.4 h (2026-12-06 10:50 → 13:15, −07:00) |
| Token cost | ≈ 0.8 M tokens in this session's context window at completion (reported by the app). The exact cumulative billed token count (input re-reads across turns) is not available to the agent; it is substantially larger than 0.8 M. |
| `.lean` files | 27 |
| Lines of Lean code | 6.4 K (6381 lines) |
| Lean declarations (theorem/lemma/def/structure/instance/abbrev) | 387 |
| `sorry` | 0 |
