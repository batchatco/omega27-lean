import ConcreteOmega27Theorem
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Independent Audit & Proved Bridges for the Analytic Input Sources of Theorem 1.5 (`Ω(N - p) = 27`)

This module performs a formal audit of every analytic hypothesis in `Omega27ClassicalInputs θ`
(`ConcreteOmega27AnalyticSources.lean`) against its cited classical or formal source, and proves
every elementary and Mathlib-accessible bridge in Lean (zero `sorry`, standard axioms only):

1. **Section 1 — `QRH(θ)` Equivalences & Alpöge ERH Bridge:**
   * `QRHStrong θ`: exact quantifier form matching Alpöge's `LFunction_ne_zero_of_half_lt_re`
     (`θ = 1/2`) and OpenAI's `QRH(7/8)` (`θ = 7/8`), excluding only `(χ = 1 ∧ s = 1)`.
   * `QRHPrimitive θ`: primitive-character-only zero-free half-plane.
   * Proved equivalences `qrhStrong_iff_qrh`, `qrhPrimitive_iff_qrh` (using Mathlib's
     `DirichletCharacter.LFunction_apply_one_ne_zero` and `DirichletCharacter.LFunction_changeLevel`),
     and monotonicity `qrh_mono`.
   * `AlpoegeERHStatement`: character-for-character statement from
     `statements_only/ExtendedRiemannHypothesis.lean` (Dedekind zeta functions of all number fields).
   * `CyclotomicDedekindFactorization`: classical Artin–Dedekind factorization
     `ζ_{ℚ(ζ_q)}(s) = ∏_{χ mod q} L(s, χ*)` for `Re s > 1`.
   * Proved bridge `alpoegeERH_implies_qrh_half : AlpoegeERHStatement → CyclotomicDedekindFactorization → QRH (1 / 2)`
     via analytic continuation (`LFunctionTrivChar₁`, `differentiable_LFunction`) and the identity theorem.

2. **Section 2 — Möbius PNT Hierarchy (`Vinogradov–Korobov` → `de la Vallée Poussin` → `MobiusPNTBound`):**
   * Clarifies that `VinogradovKorobovMobius` in `ConcreteOmega27AnalyticSources` is the classical
     de la Vallée Poussin bound `O(y exp(-c √(log y)))` (`MV2007` Thm. 6.17 / `IK2004` Thm. 5.13),
     aliased here as `DeLaValleePoussinMobius`.
   * Defines `VinogradovKorobovMobiusExact` with the actual Vinogradov–Korobov exponent
     `exp(-c (log y)^(3/5) (log log y)^(-1/5))` for `y ≥ 3`, and proves
     `vinogradovKorobovExact_implies_dlvp : VinogradovKorobovMobiusExact → DeLaValleePoussinMobius`.

3. **Section 3 — Prime-Sum Bridge (`QRHVonMangoldtInput θ` → `QRHPrimeSumInput θ`):**
   * Isolates the minimal Perron contour-shift output `QRHVonMangoldtInput θ` on
     `∑_{n ≤ y} Λ(n) ψ(n) n^(-iw)` (`paper/main.tex` line 368; `MV2007` Thm. 5.2, Thm. 10.17, Lemma 12.6).
   * Proves `qrhVonMangoldt_implies_primeSum` (for `1 / 2 ≤ θ`) completely in Lean via Chebyshev
     prime-power removal (`Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log`) and finite Abel summation.

4. **Section 4 — `ψ`-Form Bridges for Bombieri–Vinogradov and `EHP2022` Theorem 3:**
   * Defines `psiAP` and `thetaAP` and proves the uniform elementary reduction
     `abs_piAP_sub_liApprox_le_max_psiAP` via finite summation by parts and monotonicity of `1 / log t`.
   * Defines `BombieriVinogradovPsi` (see Montgomery–Vaughan, *Multiplicative Number Theory II*, §20.2)
     and proves `bombieriVinogradovPsi_implies_pi : BombieriVinogradovPsi → BombieriVinogradovInput`.
   * Defines `EHP2022Theorem1Psi` (a qualitative consequence of `EHP2022` Theorem 3 for `ψ`,
     restricted to `m ≥ 3`, `Nat.Coprime c m`, `m ≤ z`) and `RHPsiBound` (zeta explicit-formula
     bound for `m = 1, 2`), proves the unconditional
     elementary bound `totient_ge_sqrt_div_two : ∀ m ≥ 1, √(m / 2) ≤ φ(m)` covering `z < m`, and proves
     `ehp2022_and_rh_implies_grh_pi : EHP2022Theorem1Psi → RHPsiBound → GRHPrimeProgressionInput`.

5. **Section 5 — Audited End-to-End Instantiations of Theorem 1.5 (`Ω(N - p) = 27`):**
   * `exists_prime_omega27_from_textbook_sources`: instantiates Theorem 1.5 directly from
     `QRHPrimitive θ`, the minimal Perron bridge `QRH θ → QRHVonMangoldtInput θ`,
     `DeLaValleePoussinMobius` (or `VinogradovKorobovMobiusExact`), and `BombieriVinogradovPsi`.
   * `exists_prime_omega27_from_alpoege_ERH_and_EHP2022`: instantiates Theorem 1.5 directly from
     `AlpoegeERHStatement` (`statements_only/ExtendedRiemannHypothesis.lean`),
     `CyclotomicDedekindFactorization`, `QRH (1/2) → QRHVonMangoldtInput (1/2)`,
     `DeLaValleePoussinMobius`, `EHP2022Theorem1Psi`, and `RHPsiBound`.
-/

open scoped BigOperators Classical
open Real MeasureTheory
open ConcreteOmega27RE2Mobius
open ConcreteOmega27AnalyticSources
open ConcreteOmega27Theorem

namespace ConcreteOmega27SourceAudit

noncomputable section

/-! ## Section 1: `QRH(θ)` Equivalences and Alpöge ERH Bridge -/

section QRHAndERHBridge

private local instance instNeZeroConductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩

/-- **Strong quantifier form of `QRH(θ)`:** matches Alpöge's `LFunction_ne_zero_of_half_lt_re`
at `θ = 1/2` and OpenAI's `QRH(7/8)` at `θ = 7/8`, excluding only the pole `(χ = 1 ∧ s = 1)`. -/
def QRHStrong (θ : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    θ < s.re → (χ ≠ 1 ∨ s ≠ 1) → χ.LFunction s ≠ 0

/-- **Primitive-character-only form of `QRH(θ)`:** zero-free half-plane `Re s > θ` stated solely
for primitive Dirichlet characters `ψ mod f`. -/
def QRHPrimitive (θ : ℝ) : Prop :=
  ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive →
    ∀ (s : ℂ), θ < s.re → (ψ ≠ 1 ∨ s ≠ 1) → ψ.LFunction s ≠ 0

/-- Unconditional equivalence `QRHStrong θ ↔ QRH θ` via Mathlib's `LFunction_apply_one_ne_zero`. -/
theorem qrhStrong_iff_qrh (θ : ℝ) : QRHStrong θ ↔ QRH θ := by
  constructor
  · intro h q _ χ s hre hs1
    exact h q χ s hre (Or.inr hs1)
  · intro h q _ χ s hre hχs
    by_cases hs1 : s = 1
    · subst hs1
      have hχ : χ ≠ 1 := hχs.resolve_right (fun h0 => h0 rfl)
      exact DirichletCharacter.LFunction_apply_one_ne_zero hχ
    · exact h q χ s hre hs1

/-- Monotonicity of `QRH`: a stronger zero-free half-plane implies any weaker one. -/
theorem qrh_mono {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) (h : QRH θ₁) : QRH θ₂ :=
  fun q _ χ s hre hs1 => h q χ s (lt_of_le_of_lt hθ hre) hs1

/-- Every Dirichlet Euler factor `1 - ψ(p) * p^(-s)` is nonzero in the open right half-plane
`Re s > 0` for every prime `p`. -/
private lemma euler_factor_ne_zero_of_re_pos {f p : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hp : Nat.Prime p) {s : ℂ} (hs : 0 < s.re) :
    1 - ψ (p : ZMod f) * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h0
  have heq : ψ (p : ZMod f) * (p : ℂ) ^ (-s) = 1 := by
    have := sub_eq_zero.mp h0; exact this.symm
  have hnorm1 : ‖ψ (p : ZMod f) * (p : ℂ) ^ (-s)‖ = 1 := by rw [heq, norm_one]
  have hψ_le : ‖ψ (p : ZMod f)‖ ≤ 1 := ψ.norm_le_one _
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-s)
    simpa [Complex.neg_re] using h
  have hrpow_lt1 : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (neg_lt_zero.mpr hs)
  have hlt1 : ‖ψ (p : ZMod f) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, hcpow]
    calc ‖ψ (p : ZMod f)‖ * (p : ℝ) ^ (-s.re)
        ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right hψ_le (Real.rpow_nonneg (le_of_lt hp_pos) _)
      _ = (p : ℝ) ^ (-s.re) := one_mul _
      _ < 1 := hrpow_lt1
  linarith

/-- For every `θ ≥ 0`, `QRH(θ)` for primitive characters is equivalent to `QRH(θ)` for all
(possibly imprimitive) Dirichlet characters, via Mathlib's `DirichletCharacter.LFunction_changeLevel`. -/
theorem qrhPrimitive_iff_qrh {θ : ℝ} (hθ : 0 ≤ θ) : QRHPrimitive θ ↔ QRH θ := by
  constructor
  · intro hPrim q _ χ s hre hs1
    let f : ℕ := χ.conductor
    haveI : NeZero f := ⟨χ.conductor_ne_zero⟩
    let ψ : DirichletCharacter ℂ f := χ.primitiveCharacter
    have hch : χ = DirichletCharacter.changeLevel χ.conductor_dvd_level ψ :=
      χ.changeLevel_primitiveCharacter.symm
    rw [hch, DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (Or.inr hs1)]
    refine mul_ne_zero (hPrim f ψ χ.primitiveCharacter_isPrimitive s hre (Or.inr hs1)) ?_
    refine Finset.prod_ne_zero_iff.mpr (fun p hp => ?_)
    exact euler_factor_ne_zero_of_re_pos ψ (Nat.prime_of_mem_primeFactors hp) (lt_of_le_of_lt hθ hre)
  · intro h f _ ψ _ s hre hψs
    exact (qrhStrong_iff_qrh θ).mpr h f ψ s hre hψs

/-- **Alpöge's Extended Riemann Hypothesis statement** (verbatim from
`statements_only/ExtendedRiemannHypothesis.lean`): for every number field `F`, `(s - 1) * ζ_F(s)`
extends to an entire function whose zeros in `Re s > 0` all lie on `Re s = 1 / 2`. -/
def AlpoegeERHStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

/-- **Classical cyclotomic Artin–Dedekind factorization** (e.g., Washington, *Introduction to
Cyclotomic Fields*, Theorem 4.3; Neukirch, *Algebraic Number Theory*, Ch. VII, Cor. 10.10):
for every `q ≥ 1` and `Re s > 1`, the Dedekind zeta function of `ℚ(ζ_q)` factors as the product of
the primitive Dirichlet `L`-functions attached to all characters modulo `q`. -/
def CyclotomicDedekindFactorization : Prop :=
  ∀ (q : ℕ) [NeZero q] (s : ℂ), 1 < s.re →
    NumberField.dedekindZeta (CyclotomicField q ℚ) s =
      ∏ χ : DirichletCharacter ℂ q, χ.primitiveCharacter.LFunction s

/-- Helper: for any `q ≥ 1` and `χ : DirichletCharacter ℂ q` with `χ ≠ 1`, the primitive character
inducing `χ` is also nonprincipal (`χ.primitiveCharacter ≠ 1`). -/
private lemma primitiveCharacter_ne_one_of_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : χ.primitiveCharacter ≠ 1 := by
  intro h1
  apply hχ
  rw [← χ.changeLevel_primitiveCharacter, h1]
  exact DirichletCharacter.changeLevel_one χ.conductor_dvd_level

/-- Helper: for `q ≥ 1` and `s ≠ 1`, `(s - 1) * (1 : DirichletCharacter ℂ q).primitiveCharacter.LFunction s =
DirichletCharacter.LFunctionTrivChar₁ 1 s`. -/
private lemma mul_primitiveCharacter_one_LFunction {q : ℕ} [NeZero q] {s : ℂ} (hs : s ≠ 1) :
    (s - 1) * (1 : DirichletCharacter ℂ q).primitiveCharacter.LFunction s =
      DirichletCharacter.LFunctionTrivChar₁ 1 s := by
  have hcond : (1 : DirichletCharacter ℂ q).conductor = 1 := DirichletCharacter.conductor_one
  have hprim : (1 : DirichletCharacter ℂ q).primitiveCharacter =
      (1 : DirichletCharacter ℂ (1 : DirichletCharacter ℂ q).conductor) :=
    DirichletCharacter.primitiveCharacter_one
  rw [hprim]
  have hL : ((1 : DirichletCharacter ℂ (1 : DirichletCharacter ℂ q).conductor).LFunction s) =
      DirichletCharacter.LFunctionTrivChar 1 s := by
    change DirichletCharacter.LFunctionTrivChar (1 : DirichletCharacter ℂ q).conductor s =
      DirichletCharacter.LFunctionTrivChar 1 s
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs,
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs, hcond]
  rw [hL, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]

/-- **Proved Bridge (`AlpoegeERHStatement` + `CyclotomicDedekindFactorization` → `QRH (1 / 2)`):**
analytic continuation of `LFunctionTrivChar₁ 1` and `differentiable_LFunction` plus the complex
identity theorem on `ℂ` transfer ERH for `CyclotomicField q ℚ` directly to `QRH (1 / 2)`. -/
theorem alpoegeERH_implies_qrh_half
    (hERH : AlpoegeERHStatement) (hFac : CyclotomicDedekindFactorization) :
    QRH (1 / 2) := by
  refine (qrhPrimitive_iff_qrh (by norm_num)).mp ?_
  intro q _ χ hprim s hre hχs
  -- Obtain the entire continuation `Z` of `(w - 1) * ζ_{ℚ(ζ_q)}(w)` from Alpöge's ERH statement.
  obtain ⟨Z, hZ_diff, hZ_eq, hZ_zeros⟩ := hERH (CyclotomicField q ℚ)
  -- Construct the explicit entire product `G` matching `Z` on `{w | 1 < w.re}`.
  let S_nt : Finset (DirichletCharacter ℂ q) := Finset.univ.erase (1 : DirichletCharacter ℂ q)
  let G : ℂ → ℂ := fun w =>
    DirichletCharacter.LFunctionTrivChar₁ 1 w *
      ∏ ψ ∈ S_nt, ψ.primitiveCharacter.LFunction w
  have hG_diff : Differentiable ℂ G := by
    refine (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).mul ?_
    have hprod : ∀ T : Finset (DirichletCharacter ℂ q), (∀ ψ ∈ T, ψ ≠ 1) →
        Differentiable ℂ (fun w : ℂ => ∏ ψ ∈ T, ψ.primitiveCharacter.LFunction w) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp [differentiable_const]
      | @insert a s ha ih =>
        intro hne
        have heq : (fun w : ℂ => ∏ ψ ∈ insert a s, ψ.primitiveCharacter.LFunction w) =
            fun w => a.primitiveCharacter.LFunction w * ∏ ψ ∈ s, ψ.primitiveCharacter.LFunction w :=
          funext (fun w => Finset.prod_insert ha)
        rw [heq]
        exact (DirichletCharacter.differentiable_LFunction
          (primitiveCharacter_ne_one_of_ne_one (hne a (Finset.mem_insert_self a s)))).mul
          (ih (fun ψ hψ => hne ψ (Finset.mem_insert_of_mem hψ)))
    exact hprod S_nt (fun ψ hψ => (Finset.mem_erase.mp hψ).1)
  have hGZ_right : ∀ w : ℂ, 1 < w.re → G w = Z w := by
    intro w hw
    have hw1 : w ≠ 1 := fun h => by rw [h, Complex.one_re] at hw; linarith
    rw [hZ_eq w hw, hFac q w hw]
    have hsplit : (∏ ψ : DirichletCharacter ℂ q, ψ.primitiveCharacter.LFunction w) =
        (1 : DirichletCharacter ℂ q).primitiveCharacter.LFunction w *
          ∏ ψ ∈ S_nt, ψ.primitiveCharacter.LFunction w :=
      (Finset.mul_prod_erase Finset.univ (fun ψ : DirichletCharacter ℂ q => ψ.primitiveCharacter.LFunction w)
        (Finset.mem_univ 1)).symm
    rw [hsplit, ← mul_assoc, mul_primitiveCharacter_one_LFunction hw1]
  -- By the identity theorem on `ℂ`, `G = Z` everywhere.
  have hGZ_all : ∀ w : ℂ, G w = Z w := by
    have hG_an : AnalyticOnNhd ℂ G Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hG_diff
    have hZ_an : AnalyticOnNhd ℂ Z Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hZ_diff
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem2 : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by simp
    have hnhds : {w : ℂ | 1 < w.re} ∈ nhds (2 : ℂ) := hopen.mem_nhds hmem2
    have hfreq : ∃ᶠ w in nhdsWithin (2 : ℂ) {(2 : ℂ)}ᶜ, G w = Z w := by
      have hev : ∀ᶠ w in nhdsWithin (2 : ℂ) {(2 : ℂ)}ᶜ, G w = Z w :=
        Filter.Eventually.mono (nhdsWithin_le_nhds hnhds) (fun w hw => hGZ_right w hw)
      exact hev.frequently
    have heqOn := hG_an.eqOn_of_preconnected_of_frequently_eq hZ_an isPreconnected_univ (Set.mem_univ (2 : ℂ)) hfreq
    intro w; exact heqOn (Set.mem_univ w)
  -- Now prove `χ.LFunction s ≠ 0` by contradiction: any zero of `χ.LFunction` is a zero of `G = Z`.
  intro hL0
  have hGs0 : G s = 0 := by
    by_cases hχ1 : χ = 1
    · subst hχ1
      have hs1 : s ≠ 1 := hχs.resolve_left (fun h => h rfl)
      have hL1 : DirichletCharacter.LFunctionTrivChar₁ 1 s = 0 := by
        have hcond : (1 : DirichletCharacter ℂ q).conductor = 1 := DirichletCharacter.conductor_one
        have hq1 : q = 1 := by
          have := hprim; rw [DirichletCharacter.isPrimitive_def, hcond] at this; exact this.symm
        subst hq1
        rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
        change (s - 1) * (1 : DirichletCharacter ℂ 1).LFunction s = 0
        rw [hL0, mul_zero]
      dsimp only [G]; rw [hL1, zero_mul]
    · have hmem : χ ∈ S_nt := Finset.mem_erase.mpr ⟨hχ1, Finset.mem_univ χ⟩
      have hLprim0 : χ.primitiveCharacter.LFunction s = 0 := by
        have hch := χ.changeLevel_primitiveCharacter
        have heq_f : χ.conductor = q := hprim
        have hL_eq : χ.LFunction s = χ.primitiveCharacter.LFunction s *
            ∏ p ∈ q.primeFactors, (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-s)) := by
          conv_lhs => rw [← hch]
          exact DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
            (Or.inl (primitiveCharacter_ne_one_of_ne_one hχ1))
        have hprod_ne : (∏ p ∈ q.primeFactors,
            (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-s))) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr (fun p hp => ?_)
          exact euler_factor_ne_zero_of_re_pos χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp)
            (by linarith)
        rw [hL_eq] at hL0
        exact (mul_eq_zero.mp hL0).resolve_right hprod_ne
      dsimp only [G]
      rw [Finset.prod_eq_zero hmem hLprim0, mul_zero]
  have hZs0 : Z s = 0 := by rw [← hGZ_all s]; exact hGs0
  have hre_half : s.re = 1 / 2 := hZ_zeros s (by linarith) hZs0
  linarith

end QRHAndERHBridge

/-! ## Section 2: Möbius PNT Hierarchy (`Vinogradov–Korobov` → `de la Vallée Poussin` → `MobiusPNTBound`) -/

section MobiusHierarchy

/-- **Classical de la Vallée Poussin Möbius bound** (`MV2007` Thm. 6.17 / `IK2004` Thm. 5.13):
this is the exact bound packaged as `VinogradovKorobovMobius` in `ConcreteOmega27AnalyticSources`. -/
abbrev DeLaValleePoussinMobius : Prop := VinogradovKorobovMobius

/-- **Classical Vinogradov–Korobov Möbius bound** (with the sharper `(log y)^(3/5) (log log y)^(-1/5)`
zero-free region exponent for `y ≥ 3`, e.g., `MV2007` Ch. 6 / `IK2004` Ch. 8). -/
def VinogradovKorobovMobiusExact : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ y : ℝ, 3 ≤ y →
      ‖∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        C * y * Real.exp (-(c * (Real.log y) ^ ((3 : ℝ) / 5) * (Real.log (Real.log y)) ^ (-(1 : ℝ) / 5)))

/-- **Proved Bridge:** the exact Vinogradov–Korobov Möbius bound implies the de la Vallée Poussin
bound (`DeLaValleePoussinMobius` / `VinogradovKorobovMobius`), and hence `MobiusPNTBound`. -/
theorem vinogradovKorobovExact_implies_dlvp :
    VinogradovKorobovMobiusExact → DeLaValleePoussinMobius := by
  rintro ⟨c, C, hc, hC, hVK⟩
  let Y₀ : ℝ := Real.exp (Real.exp 1)
  have hY₀_ge3 : 3 ≤ Y₀ := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact he2.trans (Real.exp_le_exp.mpr he1)
  let c' : ℝ := c / 2
  let C' : ℝ := max C (Real.exp (c' * Real.sqrt (Real.exp 1)))
  refine ⟨c', C', by positivity, le_trans hC (le_max_left _ _), fun y hy => ?_⟩
  by_cases hy0 : Y₀ ≤ y
  · have hy3 : 3 ≤ y := hY₀_ge3.trans hy0
    have h1 := hVK y hy3
    have hlogy_ge_e : Real.exp 1 ≤ Real.log y := by
      have h := Real.log_le_log (Real.exp_pos _) hy0
      rwa [Real.log_exp] at h
    have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le (Real.exp_pos 1) hlogy_ge_e
    have hll_ge1 : 1 ≤ Real.log (Real.log y) := by
      have h := Real.log_le_log (Real.exp_pos 1) hlogy_ge_e
      rwa [Real.log_exp] at h
    have hll_pos : 0 < Real.log (Real.log y) := by linarith
    -- Show `log(log y) ≤ 10 * (log y)^(1/10)`, hence `(log(log y))^(1/5) ≤ 2 * (log y)^(1/10)`.
    have hll_le : Real.log (Real.log y) ≤ 10 * (Real.log y) ^ ((1 : ℝ) / 10) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogy_pos ((1 : ℝ) / 10))
      rw [Real.log_rpow hlogy_pos] at h
      linarith
    have hll_15 : (Real.log (Real.log y)) ^ ((1 : ℝ) / 5) ≤ 2 * (Real.log y) ^ ((1 : ℝ) / 10) := by
      have h10_15 : (10 : ℝ) ^ ((1 : ℝ) / 5) ≤ 2 := by
        have hpow : ((10 : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) ≤ (2 : ℝ) ^ (5 : ℕ) := by
          rw [← Real.rpow_natCast ((10 : ℝ) ^ ((1 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
          norm_num
        by_contra hgt; push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 5 ≠ 0)
        linarith
      have hstep1 : (Real.log (Real.log y)) ^ ((1 : ℝ) / 5) ≤
          (10 * (Real.log y) ^ ((1 : ℝ) / 10)) ^ ((1 : ℝ) / 5) :=
        Real.rpow_le_rpow (le_of_lt hll_pos) hll_le (by norm_num)
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt hlogy_pos) _),
          ← Real.rpow_mul (le_of_lt hlogy_pos)] at hstep1
      have h50_10 : (Real.log y) ^ ((1 : ℝ) / 10 * ((1 : ℝ) / 5)) ≤ (Real.log y) ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by norm_num)
      exact hstep1.trans (mul_le_mul h10_15 h50_10 (Real.rpow_nonneg (le_of_lt hlogy_pos) _) (by norm_num))
    have hexp_ge : c' * Real.sqrt (Real.log y) ≤
        c * (Real.log y) ^ ((3 : ℝ) / 5) * (Real.log (Real.log y)) ^ (-(1 : ℝ) / 5) := by
      rw [show (-(1 : ℝ) / 5) = -((1 : ℝ) / 5) by ring, Real.rpow_neg (le_of_lt hll_pos),
          ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hll_pos _), Real.sqrt_eq_rpow]
      have hprod : (Real.log y) ^ ((1 : ℝ) / 2) * (Real.log y) ^ ((1 : ℝ) / 10) =
          (Real.log y) ^ ((3 : ℝ) / 5) := by
        rw [← Real.rpow_add hlogy_pos]; congr 1; norm_num
      calc c' * (Real.log y) ^ ((1 : ℝ) / 2) * (Real.log (Real.log y)) ^ ((1 : ℝ) / 5)
          ≤ c' * (Real.log y) ^ ((1 : ℝ) / 2) * (2 * (Real.log y) ^ ((1 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left hll_15 (by positivity)
        _ = c * ((Real.log y) ^ ((1 : ℝ) / 2) * (Real.log y) ^ ((1 : ℝ) / 10)) := by dsimp only [c']; ring
        _ = c * (Real.log y) ^ ((3 : ℝ) / 5) := by rw [hprod]
    calc ‖∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖
        ≤ C * y * Real.exp (-(c * (Real.log y) ^ ((3 : ℝ) / 5) * (Real.log (Real.log y)) ^ (-(1 : ℝ) / 5))) := h1
      _ ≤ C' * y * Real.exp (-(c' * Real.sqrt (Real.log y))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
            (Real.exp_le_exp.mpr (neg_le_neg hexp_ge)) (le_of_lt (Real.exp_pos _)) (by positivity)
  · push Not at hy0
    have htriv : ‖∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ y := by
      have h1 : ‖∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
          ∑ _n ∈ Finset.Icc 1 (Nat.floor y), (1 : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => by
          rw [Complex.norm_intCast]; exact abs_moebius_le_one n))
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at h1
      exact h1.trans (Nat.floor_le (by linarith))
    have hlogy_le : Real.log y ≤ Real.exp 1 := by
      have h := Real.log_le_log (by linarith) (le_of_lt hy0)
      rwa [Real.log_exp] at h
    have hexp_ge : Real.exp (-(c' * Real.sqrt (Real.exp 1))) ≤ Real.exp (-(c' * Real.sqrt (Real.log y))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogy_le) (by positivity)))
    have hprod_ge1 : (1 : ℝ) ≤ C' * Real.exp (-(c' * Real.sqrt (Real.log y))) := by
      calc (1 : ℝ) = Real.exp (c' * Real.sqrt (Real.exp 1)) * Real.exp (-(c' * Real.sqrt (Real.exp 1))) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ C' * Real.exp (-(c' * Real.sqrt (Real.log y))) :=
            mul_le_mul (le_max_right _ _) hexp_ge (le_of_lt (Real.exp_pos _))
              (le_trans hC (le_max_left _ _))
    calc ‖∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖
        ≤ y := htriv
      _ = y * 1 := (mul_one y).symm
      _ ≤ y * (C' * Real.exp (-(c' * Real.sqrt (Real.log y)))) :=
          mul_le_mul_of_nonneg_left hprod_ge1 (by linarith)
      _ = C' * y * Real.exp (-(c' * Real.sqrt (Real.log y))) := by ring

end MobiusHierarchy

/-! ## Section 3: Prime-Sum Bridge (`QRHVonMangoldtInput θ` → `QRHPrimeSumInput θ`) -/

section QRHPrimeSumBridge

/-- **Minimal Perron contour-shift output under `QRH(θ)`** (`paper/main.tex` line 368;
`MV2007` Thm. 5.2, Thm. 10.17, Lemma 12.6): for primitive nonprincipal `ψ mod f` (`f > 1`),
`y ≥ 2`, `w ∈ ℝ`, and any `σ₀ ∈ (θ, 1)`,
`‖∑_{n ≤ y} Λ(n) ψ(n) n^(-iw)‖ ≤ C * y^σ₀ * (log(f * (2 + |w| + y)))^2`. -/
def QRHVonMangoldtInput (θ : ℝ) : Prop :=
  ∀ σ₀ : ℝ, θ < σ₀ → σ₀ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : ℕ) [NeZero f], 1 < f →
        ∀ (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 →
          ∀ (y : ℝ), 2 ≤ y → ∀ (w : ℝ),
            ‖∑ n ∈ Finset.Icc 1 (Nat.floor y),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod f) *
                ((n : ℂ) ^ (-(Complex.I * (w : ℂ))))‖ ≤
              C * y ^ σ₀ * (Real.log ((f : ℝ) * (2 + |w| + y))) ^ 2

/-- Finite summation by parts on `Finset.Icc 2 K`:
for any sequences `a : ℕ → ℂ` and `g : ℕ → ℂ`, with `S k := ∑ n ∈ Finset.Icc 2 k, a n`,
`∑ n ∈ Finset.Icc 2 K, a n * g n = S K * g K + ∑ k ∈ Finset.Icc 2 (K - 1), S k * (g k - g (k + 1))`. -/
private lemma abel_summation_Icc2_complex (a g : ℕ → ℂ) {K : ℕ} (hK : 2 ≤ K) :
    (∑ n ∈ Finset.Icc 2 K, a n * g n) =
      (∑ n ∈ Finset.Icc 2 K, a n) * g K +
      ∑ k ∈ Finset.Icc 2 (K - 1), (∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1)) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; simp
    · have hm2 : 2 ≤ m := by omega
      have hIcc_succ : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc_sub : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : m + 1 ∉ Finset.Icc 2 m := by simp
      have hnot2 : m ∉ Finset.Icc 2 (m - 1) := by simp; omega
      have hm_sub : m + 1 - 1 = m := by omega
      rw [hm_sub, hIcc_succ, Finset.sum_insert hnot1, Finset.sum_insert hnot1, ih hm2]
      conv_rhs => arg 2; rw [hIcc_sub, Finset.sum_insert hnot2]
      ring

/-- Finite telescoping sum `∑ k ∈ Finset.Icc 2 (K - 1), (u k - u (k + 1)) = u 2 - u K` for `K ≥ 2`. -/
private lemma telescope_Icc2_real (u : ℕ → ℝ) {K : ℕ} (hK : 2 ≤ K) :
    (∑ k ∈ Finset.Icc 2 (K - 1), (u k - u (k + 1))) = u 2 - u K := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; simp
    · have hm2 : 2 ≤ m := by omega
      have hm_sub : m + 1 - 1 = m := by omega
      have hIcc_sub : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m ∉ Finset.Icc 2 (m - 1) := by simp; omega
      rw [hm_sub, hIcc_sub, Finset.sum_insert hnot, ih hm2]; ring

/-- **Proved Bridge (`QRHVonMangoldtInput θ` → `QRHPrimeSumInput θ` for `1 / 2 ≤ θ`):**
removes prime powers via Mathlib's `Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log` and removes
`log p` via finite Abel summation (`abel_summation_Icc2_complex`). -/
theorem qrhVonMangoldt_implies_primeSum {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    QRHVonMangoldtInput θ → QRHPrimeSumInput θ := by
  intro hΛ σ₀ hσ₀ hσ₁
  obtain ⟨C, hC, hbd⟩ := hΛ σ₀ hσ₀ hσ₁
  refine ⟨2 * (C + 2), by positivity, fun f _ hf1 ψ hprim hne y hy w => ?_⟩
  set K : ℕ := Nat.floor y
  have hK2 : 2 ≤ K := Nat.le_floor (by exact_mod_cast hy)
  have hKy : (K : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hf2 : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf1
  have hlog_ge1 : 1 ≤ Real.log ((f : ℝ) * (2 + |w| + y)) := by
    have harg : Real.exp 1 ≤ (f : ℝ) * (2 + |w| + y) := by
      have he : Real.exp 1 ≤ 3 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
      have h8 : (8 : ℝ) ≤ (f : ℝ) * (2 + |w| + y) := by nlinarith [abs_nonneg w]
      linarith
    have := Real.log_le_log (Real.exp_pos 1) harg
    rwa [Real.log_exp] at this
  let a : ℕ → ℂ := fun n =>
    if Nat.Prime n then
      ((Real.log (n : ℝ) : ℝ) : ℂ) * ψ (n : ZMod f) * ((n : ℂ) ^ (-(Complex.I * (w : ℂ))))
    else 0
  let g : ℕ → ℂ := fun n => (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)
  let M_y : ℝ := (C + 2) * y ^ σ₀ * (Real.log ((f : ℝ) * (2 + |w| + y))) ^ 2
  have hMy_nn : 0 ≤ M_y := by positivity
  -- Step 1: Uniform bound `‖∑_{n=2}^k a n‖ ≤ M_y` for every `2 ≤ k ≤ K`.
  have hS_bd : ∀ k ∈ Finset.Icc 2 K, ‖∑ n ∈ Finset.Icc 2 k, a n‖ ≤ M_y := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hkr2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hkry : (k : ℝ) ≤ y := (Nat.cast_le.mpr hkK).trans hKy
    -- Split `∑_{n=1}^k Λ(n) ψ(n) n^(-iw)` into primes (= `∑_{n=2}^k a n`) + non-primes.
    let full : ℕ → ℂ := fun n =>
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod f) * ((n : ℂ) ^ (-(Complex.I * (w : ℂ))))
    have hprime_eq : (∑ n ∈ Finset.Icc 2 k, a n) = ∑ n ∈ (Finset.Icc 1 k).filter Nat.Prime, full n := by
      have h1 : (∑ n ∈ Finset.Icc 2 k, a n) = ∑ n ∈ (Finset.Icc 2 k).filter Nat.Prime, full n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        dsimp only [a, full]
        split_ifs with hp
        · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        · rfl
      rw [h1]
      congr 1; ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
      · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.two_le, h2⟩, hp⟩
    have hsplit : (∑ n ∈ Finset.Icc 1 k, full n) =
        (∑ n ∈ (Finset.Icc 1 k).filter Nat.Prime, full n) +
        (∑ n ∈ (Finset.Icc 1 k).filter (fun n => ¬ Nat.Prime n), full n) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k) Nat.Prime full).symm
    have hsub_eq : (∑ n ∈ Finset.Icc 2 k, a n) =
        (∑ n ∈ Finset.Icc 1 k, full n) -
        (∑ n ∈ (Finset.Icc 1 k).filter (fun n => ¬ Nat.Prime n), full n) := by
      rw [hprime_eq, hsplit]; ring
    have hΛ_k : ‖∑ n ∈ Finset.Icc 1 k, full n‖ ≤ C * y ^ σ₀ * (Real.log ((f : ℝ) * (2 + |w| + y))) ^ 2 := by
      have hfl : Nat.floor (k : ℝ) = k := Nat.floor_natCast k
      have h1 := hbd f hf1 ψ hprim hne (k : ℝ) hkr2 w
      rw [hfl] at h1
      have hpow : (k : ℝ) ^ σ₀ ≤ y ^ σ₀ := Real.rpow_le_rpow (by linarith) hkry (by linarith)
      have hlog_le : Real.log ((f : ℝ) * (2 + |w| + (k : ℝ))) ≤ Real.log ((f : ℝ) * (2 + |w| + y)) :=
        Real.log_le_log (by nlinarith [abs_nonneg w]) (by nlinarith [abs_nonneg w])
      have hlog_nn : 0 ≤ Real.log ((f : ℝ) * (2 + |w| + (k : ℝ))) :=
        Real.log_nonneg (by nlinarith [abs_nonneg w])
      have hsq : (Real.log ((f : ℝ) * (2 + |w| + (k : ℝ)))) ^ 2 ≤ (Real.log ((f : ℝ) * (2 + |w| + y))) ^ 2 :=
        sq_le_sq' (by linarith) hlog_le
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hsq (sq_nonneg _) (by positivity))
    have hpp_k : ‖∑ n ∈ (Finset.Icc 1 k).filter (fun n => ¬ Nat.Prime n), full n‖ ≤
        2 * y ^ σ₀ * (Real.log ((f : ℝ) * (2 + |w| + y))) ^ 2 := by
      have hterm : ∀ n ∈ (Finset.Icc 1 k).filter (fun n => ¬ Nat.Prime n),
          ‖full n‖ ≤ ArithmeticFunction.vonMangoldt n := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hψ1 : ‖ψ (n : ZMod f)‖ ≤ 1 := ψ.norm_le_one _
        have hcpow : ‖(n : ℂ) ^ (-(Complex.I * (w : ℂ)))‖ = 1 := by
          have h := Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn1) (-(Complex.I * (w : ℂ)))
          simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, neg_zero,
            Real.rpow_zero] at h
          exact h
        dsimp only [full]
        rw [norm_mul, norm_mul, hcpow, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        calc ArithmeticFunction.vonMangoldt n * ‖ψ (n : ZMod f)‖
            ≤ ArithmeticFunction.vonMangoldt n * 1 :=
              mul_le_mul_of_nonneg_left hψ1 ArithmeticFunction.vonMangoldt_nonneg
          _ = ArithmeticFunction.vonMangoldt n := mul_one _
      have hdiff_psi : (∑ n ∈ (Finset.Icc 1 k).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n) =
          Chebyshev.psi (k : ℝ) - Chebyshev.theta (k : ℝ) := by
        unfold Chebyshev.psi Chebyshev.theta
        rw [Nat.floor_natCast]
        have hIoc : Finset.Ioc 0 k = Finset.Icc 1 k := by ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        rw [hIoc]
        have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k) Nat.Prime
          (fun n => ArithmeticFunction.vonMangoldt n)).symm
        have hpr : (∑ n ∈ (Finset.Icc 1 k).filter Nat.Prime, ArithmeticFunction.vonMangoldt n) =
            ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ) :=
          Finset.sum_congr rfl (fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2)
        rw [hsp, hpr, add_sub_cancel_left]
      have hcheb : Chebyshev.psi (k : ℝ) - Chebyshev.theta (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) :=
        (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith))
      have hrt_le : Real.sqrt (k : ℝ) ≤ y ^ σ₀ := by
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_le_rpow (by linarith) hkry (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      have hlogk_le : Real.log (k : ℝ) ≤ (Real.log ((f : ℝ) * (2 + |w| + y))) ^ 2 := by
        have h1 : Real.log (k : ℝ) ≤ Real.log ((f : ℝ) * (2 + |w| + y)) :=
          Real.log_le_log (by linarith) (by nlinarith [abs_nonneg w])
        nlinarith [hlog_ge1]
      calc ‖∑ n ∈ (Finset.Icc 1 k).filter (fun n => ¬ Nat.Prime n), full n‖
          ≤ ∑ n ∈ (Finset.Icc 1 k).filter (fun n => ¬ Nat.Prime n), ‖full n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ (Finset.Icc 1 k).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum hterm
        _ ≤ 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by rw [hdiff_psi]; exact hcheb
        _ ≤ 2 * y ^ σ₀ * (Real.log ((f : ℝ) * (2 + |w| + y))) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrt_le (by norm_num)) hlogk_le
              (Real.log_nonneg (by linarith)) (by positivity)
    rw [hsub_eq]
    calc ‖(∑ n ∈ Finset.Icc 1 k, full n) - (∑ n ∈ (Finset.Icc 1 k).filter (fun n => ¬ Nat.Prime n), full n)‖
        ≤ ‖∑ n ∈ Finset.Icc 1 k, full n‖ + ‖∑ n ∈ (Finset.Icc 1 k).filter (fun n => ¬ Nat.Prime n), full n‖ :=
          norm_sub_le _ _
      _ ≤ M_y := by dsimp only [M_y]; linarith
  -- Step 2: Apply finite Abel summation and telescope `1 / log k - 1 / log (k + 1)`.
  have hsum_eq : (∑ p ∈ (Finset.Icc 1 K).filter Nat.Prime,
        ψ (p : ZMod f) * ((p : ℂ) ^ (-(Complex.I * (w : ℂ))))) =
      ∑ n ∈ Finset.Icc 2 K, a n * g n := by
    have hfilt : (Finset.Icc 1 K).filter Nat.Prime = (Finset.Icc 2 K).filter Nat.Prime := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨⟨hp.two_le, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, h2⟩, hp⟩
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hlog_ne : (Real.log (n : ℝ) : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    dsimp only [a, g]
    split_ifs with hp
    · symm
      rw [mul_comm (((Real.log (n : ℝ) : ℝ) : ℂ) * ψ (n : ZMod f) * ((n : ℂ) ^ (-(Complex.I * (w : ℂ))))) _]
      have hinv : (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hlog_ne, Complex.ofReal_one]
      calc (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) *
              (((Real.log (n : ℝ) : ℝ) : ℂ) * ψ (n : ZMod f) * ((n : ℂ) ^ (-(Complex.I * (w : ℂ)))))
          = ((((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.log (n : ℝ) : ℝ) : ℂ)) *
              (ψ (n : ZMod f) * ((n : ℂ) ^ (-(Complex.I * (w : ℂ))))) := by ring
        _ = ψ (n : ZMod f) * ((n : ℂ) ^ (-(Complex.I * (w : ℂ)))) := by rw [hinv, one_mul]
    · simp
  rw [hsum_eq, abel_summation_Icc2_complex a g hK2]
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hterm1 : ‖(∑ n ∈ Finset.Icc 2 K, a n) * g K‖ ≤ M_y * (Real.log (K : ℝ))⁻¹ := by
    rw [norm_mul]
    have hgK : ‖g K‖ = (Real.log (K : ℝ))⁻¹ := by
      dsimp only [g]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlogK_pos)]
    rw [hgK]
    exact mul_le_mul_of_nonneg_right (hS_bd K (Finset.mem_Icc.mpr ⟨hK2, le_rfl⟩)) (le_of_lt (inv_pos.mpr hlogK_pos))
  have hterm2 : ‖∑ k ∈ Finset.Icc 2 (K - 1), (∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1))‖ ≤
      M_y * ((Real.log (2 : ℝ))⁻¹ - (Real.log (K : ℝ))⁻¹) := by
    have hpt : ∀ k ∈ Finset.Icc 2 (K - 1),
        ‖(∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1))‖ ≤
          M_y * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkK : k ≤ K := by have := (Finset.mem_Icc.mp hk).2; omega
      have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
      have hlogk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (Nat.le_succ k))
      have hdiff_nn : 0 ≤ (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ :=
        sub_nonneg.mpr ((inv_le_inv₀ (lt_of_lt_of_le hlogk_pos hlogk_le) hlogk_pos).mpr hlogk_le)
      have hgnorm : ‖g k - g (k + 1)‖ = (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ := by
        dsimp only [g]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
      rw [norm_mul, hgnorm]
      exact mul_le_mul_of_nonneg_right (hS_bd k (Finset.mem_Icc.mpr ⟨hk2, hkK⟩)) hdiff_nn
    calc ‖∑ k ∈ Finset.Icc 2 (K - 1), (∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1))‖
        ≤ ∑ k ∈ Finset.Icc 2 (K - 1), ‖(∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 2 (K - 1), M_y * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) :=
          Finset.sum_le_sum hpt
      _ = M_y * ∑ k ∈ Finset.Icc 2 (K - 1), ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) :=
          (Finset.mul_sum _ _ _).symm
      _ = M_y * ((Real.log (2 : ℝ))⁻¹ - (Real.log (K : ℝ))⁻¹) := by
          rw [telescope_Icc2_real (fun k => (Real.log (k : ℝ))⁻¹) hK2]; norm_num
  have hlog2_inv : (Real.log 2)⁻¹ ≤ 2 := by
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have := (inv_le_inv₀ (Real.log_pos (by norm_num)) (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlog2_ge
    simpa using this
  calc ‖(∑ n ∈ Finset.Icc 2 K, a n) * g K +
          ∑ k ∈ Finset.Icc 2 (K - 1), (∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1))‖
      ≤ ‖(∑ n ∈ Finset.Icc 2 K, a n) * g K‖ +
          ‖∑ k ∈ Finset.Icc 2 (K - 1), (∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1))‖ :=
        norm_add_le _ _
    _ ≤ M_y * (Real.log (K : ℝ))⁻¹ + M_y * ((Real.log 2)⁻¹ - (Real.log (K : ℝ))⁻¹) :=
        add_le_add hterm1 hterm2
    _ = M_y * (Real.log 2)⁻¹ := by ring
    _ ≤ M_y * 2 := mul_le_mul_of_nonneg_left hlog2_inv hMy_nn
    _ = 2 * (C + 2) * y ^ σ₀ * (Real.log ((f : ℝ) * (2 + |w| + y))) ^ 2 := by dsimp only [M_y]; ring

end QRHPrimeSumBridge

/-! ## Section 4: `ψ`-Form Bridges for Bombieri–Vinogradov and `EHP2022` Theorem 3 -/

section ProgressionPsiToPiBridges

/-- Chebyshev `ψ`-function in arithmetic progressions:
`ψ(z; m, c) = ∑_{1 ≤ n ≤ ⌊z⌋, n ≡ c (mod m)} Λ(n)`. -/
def psiAP (z : ℝ) (m c : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 (Nat.floor z)).filter (fun n => n % m = c % m),
    ArithmeticFunction.vonMangoldt n

/-- Chebyshev `θ`-function in arithmetic progressions:
`θ(z; m, c) = ∑_{2 ≤ p ≤ ⌊z⌋, p prime, p ≡ c (mod m)} log p`. -/
def thetaAP (z : ℝ) (m c : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 (Nat.floor z)).filter (fun p => Nat.Prime p ∧ p % m = c % m),
    Real.log (p : ℝ)

/-- Real finite summation by parts on `Finset.Icc 2 K`. -/
private lemma abel_summation_Icc2_real (a g : ℕ → ℝ) {K : ℕ} (hK : 2 ≤ K) :
    (∑ n ∈ Finset.Icc 2 K, a n * g n) =
      (∑ n ∈ Finset.Icc 2 K, a n) * g K +
      ∑ k ∈ Finset.Icc 2 (K - 1), (∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1)) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; simp
    · have hm2 : 2 ≤ m := by omega
      have hIcc_succ : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc_sub : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : m + 1 ∉ Finset.Icc 2 m := by simp
      have hnot2 : m ∉ Finset.Icc 2 (m - 1) := by simp; omega
      have hm_sub : m + 1 - 1 = m := by omega
      rw [hm_sub, hIcc_succ, Finset.sum_insert hnot1, Finset.sum_insert hnot1, ih hm2]
      conv_rhs => arg 2; rw [hIcc_sub, Finset.sum_insert hnot2]
      ring

/-- Comparison between the discrete logarithmic sum `2 / log 2 + ∑_{k=3}^K 1 / log k` and
`liApprox z = ∫_2^z dt / log t` (for `z ≥ 2` and `K = ⌊z⌋`): difference is at most `6`. -/
private lemma abs_discrete_li_sub_liApprox_le {z : ℝ} (hz : 2 ≤ z) :
    |(2 / Real.log 2 + ∑ k ∈ Finset.Icc 3 (Nat.floor z), (Real.log (k : ℝ))⁻¹) - liApprox z| ≤ 6 := by
  set K : ℕ := Nat.floor z
  have hK2 : 2 ≤ K := Nat.le_floor (by exact_mod_cast hz)
  have hKz : (K : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hzK1 : z < (K : ℝ) + 1 := Nat.lt_floor_add_one z
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_inv : (Real.log 2)⁻¹ ≤ 2 := by
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have := (inv_le_inv₀ hlog2_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlog2_ge
    simpa using this
  have hcont : ∀ (a b : ℝ), 2 ≤ a → a ≤ b →
      ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc a b) := fun a b ha _ =>
    ContinuousOn.inv₀ (ContinuousOn.log continuousOn_id (fun t ht => by linarith [ht.1]))
      (fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1])))
  -- Split `liApprox z = ∫_2^K + ∫_K^z`.
  have hsplit_li : liApprox z =
      (∫ t in (2 : ℝ)..(K : ℝ), (Real.log t)⁻¹) + ∫ t in (K : ℝ)..z, (Real.log t)⁻¹ := by
    unfold liApprox
    exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont 2 K le_rfl (by exact_mod_cast hK2)).intervalIntegrable_of_Icc (by exact_mod_cast hK2))
      ((hcont K z (by exact_mod_cast hK2) hKz).intervalIntegrable_of_Icc hKz)).symm
  -- Tail integral `0 ≤ ∫_K^z dt / log t ≤ 1 / log 2`.
  have htail_nn : 0 ≤ ∫ t in (K : ℝ)..z, (Real.log t)⁻¹ :=
    intervalIntegral.integral_nonneg hKz (fun t ht =>
      inv_nonneg.mpr (Real.log_nonneg (by linarith [ht.1, (show (2 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK2)])))
  have htail_le : (∫ t in (K : ℝ)..z, (Real.log t)⁻¹) ≤ (Real.log 2)⁻¹ := by
    have hmono := intervalIntegral.integral_mono_on hKz
      ((hcont K z (by exact_mod_cast hK2) hKz).intervalIntegrable_of_Icc hKz)
      (intervalIntegrable_const (μ := volume))
      (fun t ht => (inv_le_inv₀ (Real.log_pos (by linarith [ht.1, (show (2 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK2)])) hlog2_pos).mpr
        (Real.log_le_log (by norm_num) (by linarith [ht.1, (show (2 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK2)])))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans (mul_le_of_le_one_left (le_of_lt (inv_pos.mpr hlog2_pos)) (by linarith))
  -- Compare `∫_2^K dt / log t` with `∑_{k=3}^K (log k)⁻¹` and `∑_{k=2}^{K-1} (log k)⁻¹` by induction on `K ≥ 2`.
  have hmain_cmp :
      (∑ k ∈ Finset.Icc 3 K, (Real.log (k : ℝ))⁻¹) ≤ (∫ t in (2 : ℝ)..(K : ℝ), (Real.log t)⁻¹) ∧
      (∫ t in (2 : ℝ)..(K : ℝ), (Real.log t)⁻¹) ≤ ∑ k ∈ Finset.Icc 2 (K - 1), (Real.log (k : ℝ))⁻¹ := by
    have hgen : ∀ n : ℕ, 2 ≤ n →
        (∑ k ∈ Finset.Icc 3 n, (Real.log (k : ℝ))⁻¹) ≤ (∫ t in (2 : ℝ)..(n : ℝ), (Real.log t)⁻¹) ∧
        (∫ t in (2 : ℝ)..(n : ℝ), (Real.log t)⁻¹) ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (Real.log (k : ℝ))⁻¹ := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm2 ih =>
        obtain ⟨hlo, hhi⟩ := ih
        have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        have hstep_int : (∫ t in (2 : ℝ)..((m + 1 : ℕ) : ℝ), (Real.log t)⁻¹) =
            (∫ t in (2 : ℝ)..(m : ℝ), (Real.log t)⁻¹) + ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (Real.log t)⁻¹ :=
          (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            ((hcont 2 m le_rfl hm2r).intervalIntegrable_of_Icc hm2r)
            ((hcont m (m + 1 : ℕ) hm2r (by exact_mod_cast Nat.le_succ m)).intervalIntegrable_of_Icc
              (by exact_mod_cast Nat.le_succ m))).symm
        have hstep_lo : (Real.log ((m + 1 : ℕ) : ℝ))⁻¹ ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (Real.log t)⁻¹ := by
          have h := intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
            (intervalIntegrable_const (μ := volume))
            ((hcont m (m + 1 : ℕ) hm2r (by exact_mod_cast Nat.le_succ m)).intervalIntegrable_of_Icc
              (by exact_mod_cast Nat.le_succ m))
            (fun t ht => (inv_le_inv₀ (Real.log_pos (by linarith [ht.1, ht.2, hm2r]))
              (Real.log_pos (by linarith [ht.1, hm2r]))).mpr
              (Real.log_le_log (by linarith [ht.1, hm2r]) ht.2))
          rw [intervalIntegral.integral_const, smul_eq_mul] at h
          have hm1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
          rw [hm1, one_mul] at h; exact h
        have hstep_hi : (∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (Real.log t)⁻¹) ≤ (Real.log (m : ℝ))⁻¹ := by
          have h := intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
            ((hcont m (m + 1 : ℕ) hm2r (by exact_mod_cast Nat.le_succ m)).intervalIntegrable_of_Icc
              (by exact_mod_cast Nat.le_succ m))
            (intervalIntegrable_const (μ := volume))
            (fun t ht => (inv_le_inv₀ (Real.log_pos (by linarith [ht.1, hm2r]))
              (Real.log_pos (by linarith [hm2r]))).mpr
              (Real.log_le_log (by linarith [hm2r]) ht.1))
          rw [intervalIntegral.integral_const, smul_eq_mul] at h
          have hm1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
          rw [hm1, one_mul] at h; exact h
        have hIcc3 : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 2 (m + 1 - 1) = insert m (Finset.Icc 2 (m - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot3 : m + 1 ∉ Finset.Icc 3 m := by simp
        have hnot2 : m ∉ Finset.Icc 2 (m - 1) := by simp; omega
        rw [hIcc3, Finset.sum_insert hnot3, hIcc2, Finset.sum_insert hnot2, hstep_int]
        exact ⟨by linarith, by linarith⟩
    exact hgen K hK2
  have hsum2_le : (∑ k ∈ Finset.Icc 2 (K - 1), (Real.log (k : ℝ))⁻¹) ≤
      (Real.log 2)⁻¹ + ∑ k ∈ Finset.Icc 3 K, (Real.log (k : ℝ))⁻¹ := by
    have hsub : Finset.Icc 2 (K - 1) ⊆ insert 2 (Finset.Icc 3 K) := by
      intro k hk; simp only [Finset.mem_Icc, Finset.mem_insert] at hk ⊢; omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (Real.log (k : ℝ))⁻¹) hsub (fun k hk _ => by
      have hk2 : 2 ≤ k := by simp only [Finset.mem_insert, Finset.mem_Icc] at hk; omega
      exact inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))))
    rw [Finset.sum_insert (by simp)] at h1
    simpa using h1
  rw [hsplit_li, div_eq_mul_inv, abs_le]
  constructor <;> linarith [hmain_cmp.1, hmain_cmp.2, hsum2_le, htail_nn, htail_le, hlog2_inv]

/-- Master elementary reduction from `ψ(k; m, c) - k / φ(m)` to `π(z; m, c) - li(z) / φ(m)`:
for every `m ≥ 1`, `c : ℕ`, `z ≥ 2`, and `M ≥ 0`, if `|ψ(k; m, c) - k / φ(m)| ≤ M` for every
integer `k ∈ [2, ⌊z⌋]`, then
`|π(z; m, c) - li(z) / φ(m)| ≤ 2 * M + 4 * √z * log z + 6 / φ(m)`. -/
lemma abs_piAP_sub_liApprox_le_of_psiAP_bound {m c : ℕ} (hm : 1 ≤ m) {z M : ℝ} (hz : 2 ≤ z)
    (hM_nn : 0 ≤ M)
    (hpsi : ∀ k ∈ Finset.Icc 2 (Nat.floor z), |psiAP (k : ℝ) m c - (k : ℝ) / (m.totient : ℝ)| ≤ M) :
    |piAP z m c - liApprox z / (m.totient : ℝ)| ≤
      2 * M + 4 * Real.sqrt z * Real.log z + 6 / (m.totient : ℝ) := by
  set K : ℕ := Nat.floor z
  have hK2 : 2 ≤ K := Nat.le_floor (by exact_mod_cast hz)
  have hKz : (K : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hphi_pos : (0 : ℝ) < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_inv : (Real.log 2)⁻¹ ≤ 2 := by
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have := (inv_le_inv₀ hlog2_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlog2_ge
    simpa using this
  -- Step 1: Bound `|thetaAP k m c - k / φ(m)| ≤ M + 2 * √z * log z` for all `k ∈ Icc 2 K`.
  have htheta_bd : ∀ k ∈ Finset.Icc 2 K,
      |thetaAP (k : ℝ) m c - (k : ℝ) / (m.totient : ℝ)| ≤ M + 2 * Real.sqrt z * Real.log z := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hkr2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hkrz : (k : ℝ) ≤ z := (Nat.cast_le.mpr hkK).trans hKz
    have hdiff_pp : 0 ≤ psiAP (k : ℝ) m c - thetaAP (k : ℝ) m c ∧
        psiAP (k : ℝ) m c - thetaAP (k : ℝ) m c ≤ 2 * Real.sqrt z * Real.log z := by
      unfold psiAP thetaAP
      rw [Nat.floor_natCast]
      have hsp := (Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc 1 k).filter (fun n => n % m = c % m)) Nat.Prime
        (fun n => ArithmeticFunction.vonMangoldt n)).symm
      have hpr_eq : (∑ n ∈ ((Finset.Icc 1 k).filter (fun n => n % m = c % m)).filter Nat.Prime,
            ArithmeticFunction.vonMangoldt n) =
          ∑ p ∈ (Finset.Icc 2 k).filter (fun p => Nat.Prime p ∧ p % m = c % m), Real.log (p : ℝ) := by
        have hset : ((Finset.Icc 1 k).filter (fun n => n % m = c % m)).filter Nat.Prime =
            (Finset.Icc 2 k).filter (fun p => Nat.Prime p ∧ p % m = c % m) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨⟨_, h2⟩, hmod⟩, hp⟩; exact ⟨⟨hp.two_le, h2⟩, hp, hmod⟩
          · rintro ⟨⟨h1, h2⟩, hp, hmod⟩; exact ⟨⟨⟨by omega, h2⟩, hmod⟩, hp⟩
        rw [hset]
        exact Finset.sum_congr rfl (fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1)
      have hrem_eq : (∑ n ∈ (Finset.Icc 1 k).filter (fun n => n % m = c % m), ArithmeticFunction.vonMangoldt n) -
          (∑ p ∈ (Finset.Icc 2 k).filter (fun p => Nat.Prime p ∧ p % m = c % m), Real.log (p : ℝ)) =
          ∑ n ∈ ((Finset.Icc 1 k).filter (fun n => n % m = c % m)).filter (fun n => ¬ Nat.Prime n),
            ArithmeticFunction.vonMangoldt n := by
        rw [hsp, hpr_eq, add_sub_cancel_left]
      rw [hrem_eq]
      refine ⟨Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg), ?_⟩
      have hsub : ((Finset.Icc 1 k).filter (fun n => n % m = c % m)).filter (fun n => ¬ Nat.Prime n) ⊆
          (Finset.Icc 1 k).filter (fun n => ¬ Nat.Prime n) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨h1, hnp⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, hnp⟩
      have hle_all : (∑ n ∈ ((Finset.Icc 1 k).filter (fun n => n % m = c % m)).filter (fun n => ¬ Nat.Prime n),
            ArithmeticFunction.vonMangoldt n) ≤
          Chebyshev.psi (k : ℝ) - Chebyshev.theta (k : ℝ) := by
        have hcheb_eq : Chebyshev.psi (k : ℝ) - Chebyshev.theta (k : ℝ) =
            ∑ n ∈ (Finset.Icc 1 k).filter (fun n => ¬ Nat.Prime n), ArithmeticFunction.vonMangoldt n := by
          unfold Chebyshev.psi Chebyshev.theta; rw [Nat.floor_natCast]
          have hIoc : Finset.Ioc 0 k = Finset.Icc 1 k := by ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
          rw [hIoc]
          have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k) Nat.Prime
            (fun n => ArithmeticFunction.vonMangoldt n)).symm
          have h2 : (∑ n ∈ (Finset.Icc 1 k).filter Nat.Prime, ArithmeticFunction.vonMangoldt n) =
              ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ) :=
            Finset.sum_congr rfl (fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2)
          rw [h1, h2, add_sub_cancel_left]
        rw [hcheb_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      have hcheb_bd : Chebyshev.psi (k : ℝ) - Chebyshev.theta (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) :=
        (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith))
      exact hle_all.trans (hcheb_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkrz) (by norm_num))
        (Real.log_le_log (by linarith) hkrz) (Real.log_nonneg (by linarith)) (by positivity)))
    have htri := abs_sub_le (thetaAP (k : ℝ) m c) (psiAP (k : ℝ) m c) ((k : ℝ) / (m.totient : ℝ))
    rw [abs_sub_comm (thetaAP (k : ℝ) m c) (psiAP (k : ℝ) m c), abs_of_nonneg hdiff_pp.1] at htri
    linarith [htri, hdiff_pp.2, hpsi k hk]
  -- Step 2: Apply finite Abel summation to `a n := (if Prime n ∧ n % m = c % m then log n else 0) - 1 / φ(m)` (with extra `1/φ(m)` at `n = 2`).
  let a : ℕ → ℝ := fun n =>
    (if Nat.Prime n ∧ n % m = c % m then Real.log (n : ℝ) else 0) -
    (if n = 2 then (2 : ℝ) / (m.totient : ℝ) else (1 : ℝ) / (m.totient : ℝ))
  let g : ℕ → ℝ := fun n => (Real.log (n : ℝ))⁻¹
  have hS_eq : ∀ k ∈ Finset.Icc 2 K,
      (∑ n ∈ Finset.Icc 2 k, a n) = thetaAP (k : ℝ) m c - (k : ℝ) / (m.totient : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp only [a]
    rw [Finset.sum_sub_distrib]
    congr 1
    · unfold thetaAP; rw [Nat.floor_natCast, Finset.sum_filter]
    · have h2mem : 2 ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨le_rfl, hk2⟩
      have hsplit : Finset.Icc 2 k = insert 2 (Finset.Icc 3 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : 2 ∉ Finset.Icc 3 k := by simp
      rw [hsplit, Finset.sum_insert hnot, if_pos rfl]
      have hrest : (∑ n ∈ Finset.Icc 3 k, if n = 2 then (2 : ℝ) / (m.totient : ℝ) else (1 : ℝ) / (m.totient : ℝ)) =
          ((k - 2 : ℕ) : ℝ) * ((1 : ℝ) / (m.totient : ℝ)) := by
        rw [Finset.sum_congr rfl (fun n hn => by
          have : n ≠ 2 := by have := (Finset.mem_Icc.mp hn).1; omega
          rw [if_neg this]), Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hsub3 : k + 1 - 3 = k - 2 := by omega
        rw [hsub3]
      rw [hrest, Nat.cast_sub hk2]; push_cast; ring
  have hLHS_eq : (∑ n ∈ Finset.Icc 2 K, a n * g n) =
      piAP z m c - (2 / Real.log 2 + ∑ k ∈ Finset.Icc 3 K, (Real.log (k : ℝ))⁻¹) / (m.totient : ℝ) := by
    dsimp only [a, g]
    have hmul : ∀ n ∈ Finset.Icc 2 K,
        ((if Nat.Prime n ∧ n % m = c % m then Real.log (n : ℝ) else 0) -
          (if n = 2 then (2 : ℝ) / (m.totient : ℝ) else (1 : ℝ) / (m.totient : ℝ))) * (Real.log (n : ℝ))⁻¹ =
        (if Nat.Prime n ∧ n % m = c % m then (1 : ℝ) else 0) -
        (if n = 2 then (2 / Real.log 2) / (m.totient : ℝ) else (Real.log (n : ℝ))⁻¹ / (m.totient : ℝ)) := by
      intro n hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
      rw [sub_mul]
      congr 1
      · split_ifs
        · exact mul_inv_cancel₀ hlog_ne
        · exact zero_mul _
      · split_ifs with h2
        · subst h2; norm_num; ring
        · ring
    rw [Finset.sum_congr rfl hmul, Finset.sum_sub_distrib]
    congr 1
    · unfold piAP; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    · have hsplit : Finset.Icc 2 K = insert 2 (Finset.Icc 3 K) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : 2 ∉ Finset.Icc 3 K := by simp
      rw [hsplit, Finset.sum_insert hnot, if_pos rfl]
      have hrest : (∑ n ∈ Finset.Icc 3 K,
            if n = 2 then (2 / Real.log 2) / (m.totient : ℝ) else (Real.log (n : ℝ))⁻¹ / (m.totient : ℝ)) =
          (∑ k ∈ Finset.Icc 3 K, (Real.log (k : ℝ))⁻¹) / (m.totient : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have : n ≠ 2 := by have := (Finset.mem_Icc.mp hn).1; omega
        rw [if_neg this]
      rw [hrest, ← add_div]
  let M' : ℝ := M + 2 * Real.sqrt z * Real.log z
  have hM'_nn : 0 ≤ M' := add_nonneg hM_nn
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg z)) (Real.log_nonneg (by linarith)))
  have habel_bd : |∑ n ∈ Finset.Icc 2 K, a n * g n| ≤ 2 * M' := by
    rw [abel_summation_Icc2_real a g hK2]
    have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
    have ht1 : |(∑ n ∈ Finset.Icc 2 K, a n) * g K| ≤ M' * (Real.log (K : ℝ))⁻¹ := by
      rw [abs_mul, hS_eq K (Finset.mem_Icc.mpr ⟨hK2, le_rfl⟩)]
      dsimp only [g]; rw [abs_of_pos (inv_pos.mpr hlogK_pos)]
      exact mul_le_mul_of_nonneg_right (htheta_bd K (Finset.mem_Icc.mpr ⟨hK2, le_rfl⟩)) (le_of_lt (inv_pos.mpr hlogK_pos))
    have ht2 : |∑ k ∈ Finset.Icc 2 (K - 1), (∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1))| ≤
        M' * ((Real.log 2)⁻¹ - (Real.log (K : ℝ))⁻¹) := by
      have hpt : ∀ k ∈ Finset.Icc 2 (K - 1),
          |(∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1))| ≤
            M' * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkK : k ≤ K := by have := (Finset.mem_Icc.mp hk).2; omega
        have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
        have hlogk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (Nat.le_succ k))
        have hdiff_nn : 0 ≤ (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ :=
          sub_nonneg.mpr ((inv_le_inv₀ (lt_of_lt_of_le hlogk_pos hlogk_le) hlogk_pos).mpr hlogk_le)
        rw [abs_mul, hS_eq k (Finset.mem_Icc.mpr ⟨hk2, hkK⟩)]
        dsimp only [g]; rw [abs_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_right (htheta_bd k (Finset.mem_Icc.mpr ⟨hk2, hkK⟩)) hdiff_nn
      calc |∑ k ∈ Finset.Icc 2 (K - 1), (∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1))|
          ≤ ∑ k ∈ Finset.Icc 2 (K - 1), |(∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 2 (K - 1), M' * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) :=
            Finset.sum_le_sum hpt
        _ = M' * ∑ k ∈ Finset.Icc 2 (K - 1), ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) :=
            (Finset.mul_sum _ _ _).symm
        _ = M' * ((Real.log 2)⁻¹ - (Real.log (K : ℝ))⁻¹) := by
            rw [telescope_Icc2_real (fun k => (Real.log (k : ℝ))⁻¹) hK2]; norm_num
    calc |(∑ n ∈ Finset.Icc 2 K, a n) * g K +
            ∑ k ∈ Finset.Icc 2 (K - 1), (∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1))|
        ≤ |(∑ n ∈ Finset.Icc 2 K, a n) * g K| +
            |∑ k ∈ Finset.Icc 2 (K - 1), (∑ n ∈ Finset.Icc 2 k, a n) * (g k - g (k + 1))| :=
          abs_add_le _ _
      _ ≤ M' * (Real.log (K : ℝ))⁻¹ + M' * ((Real.log 2)⁻¹ - (Real.log (K : ℝ))⁻¹) := add_le_add ht1 ht2
      _ = M' * (Real.log 2)⁻¹ := by ring
      _ ≤ M' * 2 := mul_le_mul_of_nonneg_left hlog2_inv hM'_nn
      _ = 2 * M' := by ring
  rw [hLHS_eq] at habel_bd
  have hli_diff : |(2 / Real.log 2 + ∑ k ∈ Finset.Icc 3 K, (Real.log (k : ℝ))⁻¹) / (m.totient : ℝ) -
      liApprox z / (m.totient : ℝ)| ≤ 6 / (m.totient : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hphi_pos]
    exact div_le_div_of_nonneg_right (abs_discrete_li_sub_liApprox_le hz) (le_of_lt hphi_pos)
  have htri := abs_sub_le (piAP z m c)
    ((2 / Real.log 2 + ∑ k ∈ Finset.Icc 3 K, (Real.log (k : ℝ))⁻¹) / (m.totient : ℝ))
    (liApprox z / (m.totient : ℝ))
  dsimp only [M'] at habel_bd
  linarith

/-- **Textbook Bombieri–Vinogradov Theorem in Chebyshev `ψ`-form**
(Montgomery–Vaughan, *Multiplicative Number Theory II*, §20.2): for every `A > 0`, there exist `B > 0` and `C ≥ 0`
such that for all `H ≥ 2`, `1 ≤ Q ≤ H^(1/2) / (log H)^B`, and any reduced classes `c m` and
endpoints `z m ∈ [2, H]`,
`∑_{1 ≤ m ≤ ⌊Q⌋} |ψ(z m; m, c m) - z m / φ(m)| ≤ C * H / (log H)^A`. -/
def BombieriVinogradovPsi : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧
      ∀ (H Q : ℝ), 2 ≤ H → 1 ≤ Q → Q ≤ H ^ ((1 : ℝ) / 2) / (Real.log H) ^ B →
        ∀ (c : ℕ → ℕ) (z : ℕ → ℝ),
          (∀ m ∈ Finset.Icc 1 (Nat.floor Q), Nat.Coprime (c m) m) →
          (∀ m ∈ Finset.Icc 1 (Nat.floor Q), 2 ≤ z m ∧ z m ≤ H) →
          ∑ m ∈ Finset.Icc 1 (Nat.floor Q),
            |psiAP (z m) m (c m) - z m / (m.totient : ℝ)| ≤
            C * H / (Real.log H) ^ A

/-- **Proved Bridge (`BombieriVinogradovPsi` → `BombieriVinogradovInput`):**
derives the `π(z; m, c) - li(z) / φ(m)` form of Bombieri–Vinogradov directly from the textbook
`ψ(z; m, c) - z / φ(m)` form. -/
theorem bombieriVinogradovPsi_implies_pi :
    BombieriVinogradovPsi → BombieriVinogradovInput := by
  intro hBVψ A hA
  obtain ⟨B₀, C₀, hB₀, hC₀, hψ⟩ := hBVψ A hA
  let B : ℝ := max B₀ (A + 2)
  have hB_pos : 0 < B := lt_of_lt_of_le hB₀ (le_max_left _ _)
  let C_small : ℝ := 12 * Real.sqrt (Real.exp 1) / (Real.log 2) ^ B
  let C : ℝ := max (2 * C₀ + 10) C_small
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨B, C, hB_pos, le_trans (by positivity : (0 : ℝ) ≤ 2 * C₀ + 10) (le_max_left _ _), ?_⟩
  intro H Q hH2 hQ1 hQ_le c z hc hz
  have hH_pos : 0 < H := by linarith
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  by_cases hHe : Real.exp 1 ≤ H
  · -- Main regime `H ≥ e` (`1 ≤ log H`): reduce to `BombieriVinogradovPsi` by choosing maximizing `k*(m)`.
    have hlogH_ge1 : 1 ≤ Real.log H := by
      have := Real.log_le_log (Real.exp_pos 1) hHe; rwa [Real.log_exp] at this
    have hQ_le_B0 : Q ≤ H ^ ((1 : ℝ) / 2) / (Real.log H) ^ B₀ :=
      hQ_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hlogH_ge1 (le_max_left _ _)))
    have hQ_le_A2 : Q ≤ H ^ ((1 : ℝ) / 2) / (Real.log H) ^ (A + 2) :=
      hQ_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hlogH_ge1 (le_max_right _ _)))
    -- For each `m ∈ Icc 1 ⌊Q⌋`, pick `z_star m ∈ Icc 2 ⌊z m⌋` maximizing `|psiAP k m (c m) - k / φ(m)|`.
    let kStar : ℕ → ℕ := fun m =>
      if hm : m ∈ Finset.Icc 1 (Nat.floor Q) then
        let S := Finset.Icc 2 (Nat.floor (z m))
        have hne : S.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by exact_mod_cast (hz m hm).1)⟩⟩
        (Finset.exists_max_image S (fun k => |psiAP (k : ℝ) m (c m) - (k : ℝ) / (m.totient : ℝ)|) hne).choose
      else 2
    have hkStar_spec : ∀ m (hm : m ∈ Finset.Icc 1 (Nat.floor Q)),
        kStar m ∈ Finset.Icc 2 (Nat.floor (z m)) ∧
        ∀ k ∈ Finset.Icc 2 (Nat.floor (z m)),
          |psiAP (k : ℝ) m (c m) - (k : ℝ) / (m.totient : ℝ)| ≤
            |psiAP ((kStar m : ℕ) : ℝ) m (c m) - ((kStar m : ℕ) : ℝ) / (m.totient : ℝ)| := by
      intro m hm
      dsimp only [kStar]; rw [dif_pos hm]
      set S := Finset.Icc 2 (Nat.floor (z m))
      have hne : S.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by exact_mod_cast (hz m hm).1)⟩⟩
      exact (Finset.exists_max_image S (fun k => |psiAP (k : ℝ) m (c m) - (k : ℝ) / (m.totient : ℝ)|) hne).choose_spec
    have hzStar_rng : ∀ m ∈ Finset.Icc 1 (Nat.floor Q), 2 ≤ ((kStar m : ℕ) : ℝ) ∧ ((kStar m : ℕ) : ℝ) ≤ H := by
      intro m hm
      have hmem := (hkStar_spec m hm).1
      rcases Finset.mem_Icc.mp hmem with ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, (Nat.cast_le.mpr h2).trans ((Nat.floor_le (by linarith [(hz m hm).1])).trans (hz m hm).2)⟩
    have hψ_sum := hψ H Q hH2 hQ1 hQ_le_B0 c (fun m => ((kStar m : ℕ) : ℝ)) hc hzStar_rng
    have hpt : ∀ m ∈ Finset.Icc 1 (Nat.floor Q),
        |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)| ≤
          2 * |psiAP ((kStar m : ℕ) : ℝ) m (c m) - ((kStar m : ℕ) : ℝ) / (m.totient : ℝ)| +
          (4 * Real.sqrt H * Real.log H + 6) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hzm := hz m hm
      have h1 := abs_piAP_sub_liApprox_le_of_psiAP_bound (c := c m) hm1 hzm.1 (abs_nonneg _) (hkStar_spec m hm).2
      have hphi_ge1 : (1 : ℝ) ≤ (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
      have h6_le : 6 / (m.totient : ℝ) ≤ 6 := div_le_self (by norm_num) hphi_ge1
      have hrt : 4 * Real.sqrt (z m) * Real.log (z m) ≤ 4 * Real.sqrt H * Real.log H :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hzm.2) (by norm_num))
          (Real.log_le_log (by linarith) hzm.2) (Real.log_nonneg (by linarith)) (by positivity)
      linarith
    have hcard : ((Finset.Icc 1 (Nat.floor Q)).card : ℝ) ≤ Q := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by linarith)
    have hQ_term : Q * (4 * Real.sqrt H * Real.log H + 6) ≤ 10 * H / (Real.log H) ^ A := by
      have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt H := Real.one_le_sqrt.mpr (by linarith)
      have h6_le : (6 : ℝ) ≤ 6 * Real.sqrt H * Real.log H := by nlinarith
      have hH_mul : H ^ ((1 : ℝ) / 2) * Real.sqrt H = H := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hH_pos]; norm_num
      have hlog_div : Real.log H / (Real.log H) ^ (A + 2) ≤ ((Real.log H) ^ A)⁻¹ := by
        conv_lhs => arg 1; rw [← Real.rpow_one (Real.log H)]
        rw [← Real.rpow_sub hlogH_pos, ← Real.rpow_neg (le_of_lt hlogH_pos)]
        exact Real.rpow_le_rpow_of_exponent_le hlogH_ge1 (by linarith)
      calc Q * (4 * Real.sqrt H * Real.log H + 6)
          ≤ (H ^ ((1 : ℝ) / 2) / (Real.log H) ^ (A + 2)) * (10 * Real.sqrt H * Real.log H) :=
            mul_le_mul hQ_le_A2 (by linarith) (by positivity) (by positivity)
        _ = 10 * (H ^ ((1 : ℝ) / 2) * Real.sqrt H) * (Real.log H / (Real.log H) ^ (A + 2)) := by ring
        _ ≤ 10 * H * ((Real.log H) ^ A)⁻¹ := by
            rw [hH_mul]; exact mul_le_mul_of_nonneg_left hlog_div (by positivity)
        _ = 10 * H / (Real.log H) ^ A := by rw [div_eq_mul_inv]
    calc (∑ m ∈ Finset.Icc 1 (Nat.floor Q), |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)|)
        ≤ ∑ m ∈ Finset.Icc 1 (Nat.floor Q),
            (2 * |psiAP ((kStar m : ℕ) : ℝ) m (c m) - ((kStar m : ℕ) : ℝ) / (m.totient : ℝ)| +
              (4 * Real.sqrt H * Real.log H + 6)) := Finset.sum_le_sum hpt
      _ = 2 * (∑ m ∈ Finset.Icc 1 (Nat.floor Q),
            |psiAP ((kStar m : ℕ) : ℝ) m (c m) - ((kStar m : ℕ) : ℝ) / (m.totient : ℝ)|) +
          ((Finset.Icc 1 (Nat.floor Q)).card : ℝ) * (4 * Real.sqrt H * Real.log H + 6) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (C₀ * H / (Real.log H) ^ A) + Q * (4 * Real.sqrt H * Real.log H + 6) :=
          add_le_add (mul_le_mul_of_nonneg_left hψ_sum (by norm_num))
            (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ ≤ 2 * (C₀ * H / (Real.log H) ^ A) + 10 * H / (Real.log H) ^ A := by linarith
      _ = (2 * C₀ + 10) * (H / (Real.log H) ^ A) := by ring
      _ ≤ C * (H / (Real.log H) ^ A) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = C * H / (Real.log H) ^ A := by ring
  · -- Compact small regime `2 ≤ H < e`: `Q ≤ √e / (log 2)^B` and each term is `≤ 12`, while `H / (log H)^A ≥ 1`.
    push Not at hHe
    have hlogH_le1 : Real.log H ≤ 1 := by
      have := Real.log_le_log hH_pos (le_of_lt hHe); rwa [Real.log_exp] at this
    have hlog2_le : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH2
    have hQ_ub : Q ≤ Real.sqrt (Real.exp 1) / (Real.log 2) ^ B := by
      have h1 : H ^ ((1 : ℝ) / 2) ≤ Real.sqrt (Real.exp 1) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow (by linarith) (le_of_lt hHe) (by norm_num)
      have h2 : (Real.log 2) ^ B ≤ (Real.log H) ^ B :=
        Real.rpow_le_rpow (le_of_lt hlog2_pos) hlog2_le (le_of_lt hB_pos)
      exact hQ_le.trans (div_le_div₀ (Real.sqrt_nonneg _) h1 (Real.rpow_pos_of_pos hlog2_pos B) h2)
    have hterm_le12 : ∀ m ∈ Finset.Icc 1 (Nat.floor Q),
        |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)| ≤ 12 := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hzm := hz m hm
      have hpi_nn : 0 ≤ piAP (z m) m (c m) := Nat.cast_nonneg _
      have hpi_le : piAP (z m) m (c m) ≤ 3 := by
        unfold piAP
        have hfl_le : Nat.floor (z m) ≤ 2 := by
          have : z m < 3 := (lt_trans (lt_of_le_of_lt hzm.2 hHe) Real.exp_one_lt_d9).trans (by norm_num)
          exact Nat.le_of_lt_succ ((Nat.floor_lt (by linarith)).mpr (by push_cast; linarith))
        have hcard_le : ((Finset.Icc 2 (Nat.floor (z m))).filter (fun p => Nat.Prime p ∧ p % m = c m % m)).card ≤ 3 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
        exact_mod_cast hcard_le
      have hli_nn : 0 ≤ liApprox (z m) :=
        intervalIntegral.integral_nonneg hzm.1 (fun t ht => inv_nonneg.mpr (Real.log_nonneg (by linarith [ht.1])))
      have hli_le : liApprox (z m) ≤ 6 := by
        have hcont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc 2 (z m)) :=
          ContinuousOn.inv₀ (ContinuousOn.log continuousOn_id (fun t ht => by linarith [ht.1]))
            (fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1])))
        have hmono := intervalIntegral.integral_mono_on hzm.1 (hcont.intervalIntegrable_of_Icc hzm.1)
          (intervalIntegrable_const (μ := volume))
          (fun t ht => (inv_le_inv₀ (Real.log_pos (by linarith [ht.1])) hlog2_pos).mpr
            (Real.log_le_log (by norm_num) ht.1))
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hlog2_inv : (Real.log 2)⁻¹ ≤ 2 := by
          have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          have := (inv_le_inv₀ hlog2_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlog2_ge
          simpa using this
        have hzm3 : z m ≤ 3 := le_trans (le_of_lt (lt_of_le_of_lt hzm.2 hHe)) (le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num))
        unfold liApprox
        nlinarith [hzm.1]
      have hphi_ge1 : (1 : ℝ) ≤ (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
      have hdiv_le : liApprox (z m) / (m.totient : ℝ) ≤ 6 := (div_le_self hli_nn hphi_ge1).trans hli_le
      have hdiv_nn : 0 ≤ liApprox (z m) / (m.totient : ℝ) := div_nonneg hli_nn (by linarith)
      rw [abs_le]; constructor <;> linarith
    have hcard : ((Finset.Icc 1 (Nat.floor Q)).card : ℝ) ≤ Q := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by linarith)
    have hH_div_ge1 : (1 : ℝ) ≤ H / (Real.log H) ^ A := by
      have hpow : (Real.log H) ^ A ≤ 1 := Real.rpow_le_one (le_of_lt hlogH_pos) hlogH_le1 (le_of_lt hA)
      rw [one_le_div (Real.rpow_pos_of_pos hlogH_pos A)]; linarith
    calc (∑ m ∈ Finset.Icc 1 (Nat.floor Q), |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)|)
        ≤ ∑ _m ∈ Finset.Icc 1 (Nat.floor Q), (12 : ℝ) := Finset.sum_le_sum hterm_le12
      _ = ((Finset.Icc 1 (Nat.floor Q)).card : ℝ) * 12 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Q * 12 := mul_le_mul_of_nonneg_right hcard (by norm_num)
      _ ≤ (Real.sqrt (Real.exp 1) / (Real.log 2) ^ B) * 12 := mul_le_mul_of_nonneg_right hQ_ub (by norm_num)
      _ = C_small := by dsimp only [C_small]; ring
      _ ≤ C * 1 := by linarith [le_max_right (2 * C₀ + 10) C_small]
      _ ≤ C * (H / (Real.log H) ^ A) := mul_le_mul_of_nonneg_left hH_div_ge1
          (le_trans (by positivity : (0 : ℝ) ≤ 2 * C₀ + 10) (le_max_left _ _))
      _ = C * H / (Real.log H) ^ A := by ring

/-- **Qualitative `ψ`-bound from `EHP2022` Theorem 3** (Ernvall-Hytönen & Palojärvi,
*Math. Comp.* 91, 2022), restricted to `m ≥ 3`, `Nat.Coprime c m`, and `m ≤ z`.
Theorem 3 is stated for `z ≥ 2`. The paper's Theorem 1 and Corollary 2 concern `π`. -/
def EHP2022Theorem1Psi : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m c : ℕ) (z : ℝ), 3 ≤ m → Nat.Coprime c m → (m : ℝ) ≤ z →
      |psiAP z m c - z / (m.totient : ℝ)| ≤
        C * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (m : ℝ) * z)) ^ 2

/-- **Riemann-zeta explicit-formula `ψ`-bound under RH** (`paper/main.tex` line 1034, handling
`m = 1, 2`): `|ψ(z) - z| ≤ C * √z * (log(2 * z))^2` for all `z ≥ 2`. -/
def RHPsiBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℝ, 2 ≤ z →
      |Chebyshev.psi z - z| ≤ C * z ^ ((1 : ℝ) / 2) * (Real.log (2 * z)) ^ 2

/-- Unconditional elementary lower bound on Euler's totient: `√(m / 2) ≤ φ(m)` for every `m ≥ 1`.
Proof: on prime powers, `2 * φ(p^k)^2 ≥ p^k` for `p = 2` and `φ(p^k)^2 ≥ p^k` for odd `p ≥ 3`. -/
lemma totient_ge_sqrt_div_two {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt ((m : ℝ) / 2) ≤ (m.totient : ℝ) := by
  have hsq_nat : m ≤ 2 * (m.totient) ^ 2 := by
    induction m using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn1 : n = 1
      · subst hn1; norm_num
      · set p := n.minFac
        have hp : Nat.Prime p := Nat.minFac_prime hn1
        have hp_dvd : p ∣ n := Nat.minFac_dvd n
        set k := n.factorization p
        have hk1 : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
        have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
        set r := n / p ^ k
        have hn_eq : n = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
        have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
        have hcop : Nat.Coprime (p ^ k) r := (Nat.coprime_ordCompl hp (by omega)).pow_left k
        have hphi_mul : n.totient = (p ^ k).totient * r.totient := by
          rw [hn_eq, Nat.totient_mul hcop]
        have hphi_pk : (p ^ k).totient = p ^ (k - 1) * (p - 1) := by
          rw [Nat.totient_prime_pow hp hk1, mul_comm]
        -- Case split on `p = 2` vs `p ≥ 3`!
        by_cases hp2 : p = 2
        · -- `r` is odd, so every prime divisor of `r` is `≥ 3`, hence `r ≤ r.totient^2`!
          have hr_odd : ∀ q : ℕ, Nat.Prime q → q ∣ r → 3 ≤ q := by
            intro q hq hqr
            have hq2 : q ≠ 2 := by
              intro hq2'; subst hq2'
              have h2r : 2 ∣ r := hqr
              have h2pk : 2 ∣ p ^ k := by rw [hp2]; exact dvd_pow_self 2 (by omega)
              have hd := Nat.dvd_gcd h2pk h2r
              rw [hcop.gcd_eq_one] at hd; omega
            have := hq.two_le; omega
          have hr_sq : r ≤ r.totient ^ 2 := by
            -- Prove `∀ t ≥ 1, (∀ q prime, q ∣ t → 3 ≤ q) → t ≤ t.totient ^ 2` by strong induction!
            have hodd_sq : ∀ t : ℕ, 1 ≤ t → (∀ q : ℕ, Nat.Prime q → q ∣ t → 3 ≤ q) → t ≤ t.totient ^ 2 := by
              intro t
              induction t using Nat.strongRecOn with
              | ind u ihu =>
                intro hu1 hu_odd
                by_cases hu_eq1 : u = 1
                · subst hu_eq1; norm_num
                · set q := u.minFac
                  have hq : Nat.Prime q := Nat.minFac_prime hu_eq1
                  have hq_dvd : q ∣ u := Nat.minFac_dvd u
                  have hq3 : 3 ≤ q := hu_odd q hq hq_dvd
                  set j := u.factorization q
                  have hj1 : 1 ≤ j := Nat.Prime.factorization_pos_of_dvd hq (by omega) hq_dvd
                  have hqj_dvd : q ^ j ∣ u := Nat.ordProj_dvd u q
                  set w := u / q ^ j
                  have hu_eq : u = q ^ j * w := (Nat.mul_div_cancel' hqj_dvd).symm
                  have hw1 : 1 ≤ w := Nat.div_pos (Nat.le_of_dvd (by omega) hqj_dvd) (pow_pos hq.pos j)
                  have hw_lt : w < u := by
                    have hqj_gt1 : 1 < q ^ j := one_lt_pow₀ hq.one_lt (by omega)
                    calc w = 1 * w := (one_mul w).symm
                      _ < q ^ j * w := Nat.mul_lt_mul_of_pos_right hqj_gt1 hw1
                      _ = u := hu_eq.symm
                  have hcop_u : Nat.Coprime (q ^ j) w := (Nat.coprime_ordCompl hq (by omega)).pow_left j
                  have hw_odd : ∀ q' : ℕ, Nat.Prime q' → q' ∣ w → 3 ≤ q' := fun q' hq' hq'w =>
                    hu_odd q' hq' (dvd_trans hq'w (Nat.div_dvd_of_dvd hqj_dvd))
                  have hw_sq : w ≤ w.totient ^ 2 := ihu w hw_lt hw1 hw_odd
                  have hqj_sq : q ^ j ≤ (q ^ j).totient ^ 2 := by
                    rw [Nat.totient_prime_pow hq hj1]
                    have h1 : q ^ j = q ^ (j - 1) * q := by
                      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
                    have h2 : q ≤ (q - 1) ^ 2 := by
                      have hq_sub : q - 1 + 1 = q := by omega
                      have hq_ge2 : 2 ≤ q - 1 := by omega
                      nlinarith
                    have h3 : q ^ (j - 1) ≤ (q ^ (j - 1)) ^ 2 := by nlinarith [pow_pos hq.pos (j - 1)]
                    rw [h1, mul_pow]
                    exact Nat.mul_le_mul h3 h2
                  rw [hu_eq, Nat.totient_mul hcop_u, mul_pow]
                  exact Nat.mul_le_mul hqj_sq hw_sq
            exact hodd_sq r hr_pos hr_odd
          have h2k_sq : p ^ k ≤ 2 * (p ^ k).totient ^ 2 := by
            rw [hphi_pk, hp2]
            have h1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
            have h2 : 2 ^ (k - 1) ≤ (2 ^ (k - 1)) ^ 2 := by nlinarith [pow_pos (by norm_num : 0 < 2) (k - 1)]
            rw [h1]; norm_num; linarith
          rw [hphi_mul, hn_eq, mul_pow]
          calc p ^ k * r ≤ (2 * (p ^ k).totient ^ 2) * r.totient ^ 2 := Nat.mul_le_mul h2k_sq hr_sq
            _ = 2 * ((p ^ k).totient ^ 2 * r.totient ^ 2) := by ring
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have hr_lt : r < n := by
            have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
            calc r = 1 * r := (one_mul r).symm
              _ < p ^ k * r := Nat.mul_lt_mul_of_pos_right hpk_gt1 hr_pos
              _ = n := hn_eq.symm
          have hr_bd : r ≤ 2 * r.totient ^ 2 := ih r hr_lt hr_pos
          have hpk_sq : p ^ k ≤ (p ^ k).totient ^ 2 := by
            rw [hphi_pk]
            have h1 : p ^ k = p ^ (k - 1) * p := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            have h2 : p ≤ (p - 1) ^ 2 := by
              have hp_sub : p - 1 + 1 = p := by omega
              have hp_ge2 : 2 ≤ p - 1 := by omega
              nlinarith
            have h3 : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := by nlinarith [pow_pos hp.pos (k - 1)]
            rw [h1, mul_pow]; exact Nat.mul_le_mul h3 h2
          rw [hphi_mul, hn_eq, mul_pow]
          calc p ^ k * r ≤ (p ^ k).totient ^ 2 * (2 * r.totient ^ 2) := Nat.mul_le_mul hpk_sq hr_bd
            _ = 2 * ((p ^ k).totient ^ 2 * r.totient ^ 2) := by ring
  rw [Real.sqrt_le_left (Nat.cast_nonneg _), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hsq_r : (m : ℝ) ≤ 2 * (m.totient : ℝ) ^ 2 := by exact_mod_cast hsq_nat
  linarith

/-- Helper for `m = 2`: `Chebyshev.psi k - psiAP k 2 c` counts only powers of `2`, so it lies in `[0, 2 * log k]`. -/
private lemma psiAP_two_diff_le {k c : ℕ} (hk2 : 2 ≤ k) (hcop : Nat.Coprime c 2) :
    0 ≤ Chebyshev.psi (k : ℝ) - psiAP (k : ℝ) 2 c ∧
      Chebyshev.psi (k : ℝ) - psiAP (k : ℝ) 2 c ≤ 2 * Real.log (k : ℝ) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hc_odd : c % 2 = 1 := by
    have := Nat.Coprime.symm hcop
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two] at this; omega
  unfold Chebyshev.psi psiAP; rw [Nat.floor_natCast]
  have hI : Finset.Ioc 0 k = Finset.Icc 1 k := by ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hI]
  have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k) (fun n => n % 2 = c % 2)
    (fun n => ArithmeticFunction.vonMangoldt n)).symm
  rw [hsp, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg), ?_⟩
  let Ev := (Finset.Icc 1 k).filter (fun n => ¬ n % 2 = c % 2)
  let P2 := Ev.filter (fun n => IsPrimePow n)
  have hzero_out : ∀ n ∈ Ev, n ∉ P2 → ArithmeticFunction.vonMangoldt n = 0 := fun n hn hnot => by
    have hnp : ¬ IsPrimePow n := fun hp => hnot (Finset.mem_filter.mpr ⟨hn, hp⟩)
    exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_out]
  have hterm2 : ∀ n ∈ P2, ArithmeticFunction.vonMangoldt n = Real.log 2 := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hEv, hpp⟩
    have heven : 2 ∣ n := by have := (Finset.mem_filter.mp hEv).2; omega
    rcases hpp with ⟨p, e, hp_pr, he_pos, hpe⟩
    have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp_pr
    have h2p : p = 2 := by
      have h2dvdp : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (hpe ▸ heven)
      exact ((Nat.dvd_prime hp_nat).mp h2dvdp).resolve_left (by norm_num) |>.symm
    rw [← hpe, h2p, ArithmeticFunction.vonMangoldt_apply_pow (by omega : e ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have hP2_card : (P2.card : ℝ) ≤ Real.log (k : ℝ) / Real.log 2 := by
    let J : ℕ := Nat.floor (Real.log (k : ℝ) / Real.log 2)
    have hsub : P2 ⊆ (Finset.Icc 1 J).image (fun j => 2 ^ j) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hEv, hpp⟩
      have hnk : n ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hEv).1).2
      have heven : 2 ∣ n := by have := (Finset.mem_filter.mp hEv).2; omega
      rcases hpp with ⟨p, e, hp_pr, he_pos, hpe⟩
      have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp_pr
      have h2p : p = 2 := by
        have h2dvdp : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (hpe ▸ heven)
        exact ((Nat.dvd_prime hp_nat).mp h2dvdp).resolve_left (by norm_num) |>.symm
      have he_le : e ≤ J := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀ hlog2_pos]
        have h2ek : ((2 ^ e : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (h2p ▸ hpe).le.trans hnk
        have hlog := Real.log_le_log (by positivity) h2ek
        rw [Nat.cast_pow, Real.log_pow] at hlog; norm_num at hlog ⊢; exact hlog
      exact Finset.mem_image.mpr ⟨e, Finset.mem_Icc.mpr ⟨he_pos, he_le⟩, by rw [← h2p, hpe]⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega)))
      (le_of_lt hlog2_pos)))
  rw [Finset.sum_congr rfl hterm2, Finset.sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right hP2_card (le_of_lt hlog2_pos)
  rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at hmul
  linarith [Real.log_nonneg (show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (show 1 ≤ k by omega))]

/-- Helper for `k < m`: `psiAP k m c` has at most one nonzero summand, so `|psiAP k m c - k / φ(m)| ≤ log z + 2 z^(1/2)`. -/
private lemma psiAP_lt_mod_bound {m c k : ℕ} {z : ℝ}
    (hm : 1 ≤ m) (hk2 : 2 ≤ k) (hkrz : (k : ℝ) ≤ z) (hkm : (k : ℝ) < (m : ℝ)) :
    |psiAP (k : ℝ) m c - (k : ℝ) / (m.totient : ℝ)| ≤ Real.log z + 2 * z ^ ((1 : ℝ) / 2) := by
  have hkr2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hpsi_nn : 0 ≤ psiAP (k : ℝ) m c :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hpsi_le : psiAP (k : ℝ) m c ≤ Real.log z := by
    unfold psiAP; rw [Nat.floor_natCast]
    have hsub : (Finset.Icc 1 k).filter (fun n => n % m = c % m) ⊆ {c % m} := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hmod⟩
      have hn_lt_m : n < m := by
        have h1 : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hI).2
        exact_mod_cast lt_of_le_of_lt h1 hkm
      rw [Nat.mod_eq_of_lt hn_lt_m] at hmod
      exact Finset.mem_singleton.mpr hmod
    have hcard1 : (((Finset.Icc 1 k).filter (fun n => n % m = c % m)).card : ℝ) ≤ 1 := by
      have hc : ((Finset.Icc 1 k).filter (fun n => n % m = c % m)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
      exact_mod_cast hc
    calc (∑ n ∈ (Finset.Icc 1 k).filter (fun n => n % m = c % m), ArithmeticFunction.vonMangoldt n)
        ≤ ∑ _n ∈ (Finset.Icc 1 k).filter (fun n => n % m = c % m), Real.log z :=
          Finset.sum_le_sum (fun n hn =>
            ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)
                ((Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans hkrz)))
      _ = (((Finset.Icc 1 k).filter (fun n => n % m = c % m)).card : ℝ) * Real.log z := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * Real.log z := mul_le_mul_of_nonneg_right hcard1 (Real.log_nonneg (by linarith))
      _ = Real.log z := one_mul _
  have hphi_ge : Real.sqrt ((k : ℝ) / 2) ≤ (m.totient : ℝ) :=
    (Real.sqrt_le_sqrt (by linarith)).trans (totient_ge_sqrt_div_two hm)
  have hk_div_le : (k : ℝ) / (m.totient : ℝ) ≤ 2 * z ^ ((1 : ℝ) / 2) := by
    have hsq_pos : 0 < Real.sqrt ((k : ℝ) / 2) := Real.sqrt_pos.mpr (by linarith)
    have h1 : (k : ℝ) / (m.totient : ℝ) ≤ (k : ℝ) / Real.sqrt ((k : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by linarith) hsq_pos hphi_ge
    have h2 : (k : ℝ) / Real.sqrt ((k : ℝ) / 2) ≤ 2 * Real.sqrt (k : ℝ) := by
      rw [div_le_iff₀ hsq_pos, Real.sqrt_div (by linarith)]
      have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hsqk : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (by linarith)
      rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [hsqk, hrt2]
    have hrt_k : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ z ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by linarith) hkrz (by norm_num)
    exact h1.trans (h2.trans (by rw [Real.sqrt_eq_rpow]; linarith))
  have hk_div_nn : 0 ≤ (k : ℝ) / (m.totient : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  rw [abs_le]; constructor <;> linarith

/-- **Proved Bridge (`EHP2022Theorem1Psi` + `RHPsiBound` → `GRHPrimeProgressionInput`):**
combines the restricted consequence of `EHP2022` Theorem 3 (`m ≥ 3, z ≥ m`, `ψ`-form)
with `RHPsiBound` (`m = 1, 2`)
and the unconditional `z < m` range (`totient_ge_sqrt_div_two`) to `GRHPrimeProgressionInput`. -/
theorem ehp2022_and_rh_implies_grh_pi
    (hEHP : EHP2022Theorem1Psi) (hRH : RHPsiBound) :
    GRHPrimeProgressionInput := by
  obtain ⟨C₁, hC₁, hEHP_bd⟩ := hEHP
  obtain ⟨C₀, hC₀, hRH_bd⟩ := hRH
  let C : ℝ := 2 * (C₁ + C₀ + 6) + 20
  refine ⟨C, by positivity, fun m c z hm hcop hz => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hz_pos : 0 < z := by linarith
  have hlog2mz_ge1 : 1 ≤ Real.log (2 * (m : ℝ) * z) := by
    have h4 : Real.exp 1 ≤ 2 * (m : ℝ) * z := by
      have he : Real.exp 1 ≤ 3 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
      nlinarith
    have := Real.log_le_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hlog2mz_sq_ge1 : 1 ≤ (Real.log (2 * (m : ℝ) * z)) ^ 2 := by nlinarith
  have hrt_z : Real.sqrt z = z ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow z
  have hlogz_le : Real.log z ≤ Real.log (2 * (m : ℝ) * z) :=
    Real.log_le_log hz_pos (by nlinarith)
  have hlogz_le_sq : Real.log z ≤ (Real.log (2 * (m : ℝ) * z)) ^ 2 := by nlinarith
  have hlog2z_le : Real.log (2 * z) ≤ Real.log (2 * (m : ℝ) * z) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hlog2z_sq : (Real.log (2 * z)) ^ 2 ≤ (Real.log (2 * (m : ℝ) * z)) ^ 2 :=
    sq_le_sq' (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * z by linarith)]) hlog2z_le
  -- Bound `|psiAP k m c - k / φ(m)| ≤ (C₁ + C₀ + 6) * z^(1/2) * (log(2 m z))^2` for every `k ∈ Icc 2 ⌊z⌋`!
  let M : ℝ := (C₁ + C₀ + 6) * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (m : ℝ) * z)) ^ 2
  have hM_nn : 0 ≤ M := by positivity
  -- When `z < m`, bound `|piAP z m c - liApprox z / φ(m)|` directly without even needing `psiAP`!
  by_cases hzm : z < (m : ℝ)
  · have hpi_le1 : piAP z m c ≤ 1 := by
      unfold piAP
      have hsub : (Finset.Icc 2 (Nat.floor z)).filter (fun p => Nat.Prime p ∧ p % m = c % m) ⊆ {c % m} := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hI, _, hmod⟩
        have hp_lt_m : p < m := by
          have h1 : (p : ℝ) ≤ z := (Nat.cast_le.mpr (Finset.mem_Icc.mp hI).2).trans (Nat.floor_le (by linarith))
          exact_mod_cast lt_of_le_of_lt h1 hzm
        rw [Nat.mod_eq_of_lt hp_lt_m] at hmod
        exact Finset.mem_singleton.mpr hmod
      have hc : ((Finset.Icc 2 (Nat.floor z)).filter (fun p => Nat.Prime p ∧ p % m = c % m)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
      exact_mod_cast hc
    have hpi_nn : 0 ≤ piAP z m c := Nat.cast_nonneg _
    have hli_nn : 0 ≤ liApprox z :=
      intervalIntegral.integral_nonneg hz (fun t ht => inv_nonneg.mpr (Real.log_nonneg (by linarith [ht.1])))
    have hli_le : liApprox z ≤ 2 * z := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_inv : (Real.log 2)⁻¹ ≤ 2 := by
        have h1 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        simpa using (inv_le_inv₀ hlog2_pos (by norm_num : (0 : ℝ) < 1 / 2)).mpr h1
      have hcont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc 2 z) :=
        ContinuousOn.inv₀ (ContinuousOn.log continuousOn_id (fun t ht => by linarith [ht.1]))
          (fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1])))
      have hmono := intervalIntegral.integral_mono_on hz (hcont.intervalIntegrable_of_Icc hz)
        (intervalIntegrable_const (μ := volume))
        (fun t ht => (inv_le_inv₀ (Real.log_pos (by linarith [ht.1])) hlog2_pos).mpr
          (Real.log_le_log (by norm_num) ht.1))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      unfold liApprox; nlinarith
    have hphi_ge : Real.sqrt (z / 2) ≤ (m.totient : ℝ) :=
      (Real.sqrt_le_sqrt (by linarith)).trans (totient_ge_sqrt_div_two hm)
    have hdiv_le : liApprox z / (m.totient : ℝ) ≤ 4 * z ^ ((1 : ℝ) / 2) := by
      have hsq_pos : 0 < Real.sqrt (z / 2) := Real.sqrt_pos.mpr (by linarith)
      have h1 : liApprox z / (m.totient : ℝ) ≤ (2 * z) / Real.sqrt (z / 2) :=
        div_le_div₀ (by linarith) hli_le hsq_pos hphi_ge
      have h2 : (2 * z) / Real.sqrt (z / 2) ≤ 4 * Real.sqrt z := by
        rw [div_le_iff₀ hsq_pos, Real.sqrt_div (by linarith)]
        have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hsqz : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt (by linarith)
        have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        rw [mul_div_assoc', le_div_iff₀ hpos2]
        nlinarith [hsqz, hrt2]
      rw [← hrt_z]; exact h1.trans h2
    have hrt_ge1 : (1 : ℝ) ≤ z ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    have hdiv_nn : 0 ≤ liApprox z / (m.totient : ℝ) := div_nonneg hli_nn (Nat.cast_nonneg _)
    have habs : |piAP z m c - liApprox z / (m.totient : ℝ)| ≤ 5 * z ^ ((1 : ℝ) / 2) := by
      rw [abs_le]; constructor <;> linarith
    calc |piAP z m c - liApprox z / (m.totient : ℝ)|
        ≤ 5 * z ^ ((1 : ℝ) / 2) := habs
      _ ≤ C * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (m : ℝ) * z)) ^ 2 := by
          have hC5 : (5 : ℝ) ≤ C := by dsimp only [C]; linarith
          nlinarith [Real.rpow_nonneg (le_of_lt hz_pos) ((1 : ℝ) / 2)]
  · -- Main case `m ≤ z`: prove `|psiAP k m c - k / φ(m)| ≤ M` for all `k ∈ Icc 2 ⌊z⌋` and apply master lemma!
    push Not at hzm
    have hpsi_bd : ∀ k ∈ Finset.Icc 2 (Nat.floor z),
        |psiAP (k : ℝ) m c - (k : ℝ) / (m.totient : ℝ)| ≤ M := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkr2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hkrz : (k : ℝ) ≤ z := (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by linarith))
      have hrt_k : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ z ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by linarith) hkrz (by norm_num)
      have hrt_z_ge1 : (1 : ℝ) ≤ z ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
      by_cases hm1 : m = 1
      · subst hm1
        have heq : psiAP (k : ℝ) 1 c = Chebyshev.psi (k : ℝ) := by
          unfold psiAP Chebyshev.psi; rw [Nat.floor_natCast]
          have hI : (Finset.Icc 1 k).filter (fun n => n % 1 = c % 1) = Finset.Ioc 0 k := by
            ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.mod_one, and_true]; omega
          rw [hI]
        rw [heq, Nat.totient_one, Nat.cast_one, div_one]
        have h1 := hRH_bd (k : ℝ) hkr2
        have hlog2k : (Real.log (2 * (k : ℝ))) ^ 2 ≤ (Real.log (2 * (1 : ℕ) * z)) ^ 2 := by
          have hle : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * (1 : ℕ) * z) :=
            Real.log_le_log (by linarith) (by push_cast; linarith)
          exact sq_le_sq' (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (k : ℝ) by linarith)]) hle
        have hC0_le : C₀ ≤ C₁ + C₀ + 6 := by linarith
        calc |Chebyshev.psi (k : ℝ) - (k : ℝ)|
            ≤ C₀ * (k : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (2 * (k : ℝ))) ^ 2 := h1
          _ ≤ (C₁ + C₀ + 6) * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (1 : ℕ) * z)) ^ 2 :=
              mul_le_mul (mul_le_mul hC0_le hrt_k (by positivity) (by positivity)) hlog2k (sq_nonneg _) (by positivity)
      · by_cases hm2 : m = 2
        · subst hm2
          have hdiff2 := psiAP_two_diff_le hk2 hcop
          rw [Nat.totient_two, Nat.cast_one, div_one]
          have h1 := hRH_bd (k : ℝ) hkr2
          have hlog2k : (Real.log (2 * (k : ℝ))) ^ 2 ≤ (Real.log (2 * (2 : ℕ) * z)) ^ 2 := by
            have hle : Real.log (2 * (k : ℝ)) ≤ Real.log (2 * (2 : ℕ) * z) :=
              Real.log_le_log (by linarith) (by push_cast; linarith)
            exact sq_le_sq' (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (k : ℝ) by linarith)]) hle
          have htri := abs_sub_le (psiAP (k : ℝ) 2 c) (Chebyshev.psi (k : ℝ)) (k : ℝ)
          rw [abs_sub_comm (psiAP (k : ℝ) 2 c) (Chebyshev.psi (k : ℝ)), abs_of_nonneg hdiff2.1] at htri
          have h2log : 2 * Real.log (k : ℝ) ≤ 2 * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (2 : ℕ) * z)) ^ 2 := by
            have hlk : Real.log (k : ℝ) ≤ (Real.log (2 * (2 : ℕ) * z)) ^ 2 :=
              (Real.log_le_log (by linarith) hkrz).trans hlogz_le_sq
            have hstep : 2 * Real.log (k : ℝ) ≤ 2 * (Real.log (2 * (2 : ℕ) * z)) ^ 2 := by linarith only [hlk]
            have hstep2 : 2 * (Real.log (2 * (2 : ℕ) * z)) ^ 2 ≤
                2 * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (2 : ℕ) * z)) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith only [hrt_z_ge1]) (sq_nonneg _)
            exact hstep.trans hstep2
          have hC0_bd : C₀ * (k : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (2 * (k : ℝ))) ^ 2 ≤
              C₀ * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (2 : ℕ) * z)) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrt_k hC₀) hlog2k (sq_nonneg _) (by positivity)
          dsimp only [M]
          have hC1_nn : 0 ≤ (C₁ + 4) * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (2 : ℕ) * z)) ^ 2 := by positivity
          linarith only [htri, hdiff2.2, h1, hC0_bd, h2log, hC1_nn]
        · -- `m ≥ 3`! Case split on `m ≤ k` (`EHP2022Theorem1Psi`) vs `k < m` (`psiAP_lt_mod_bound`).
          have hm3 : 3 ≤ m := by omega
          by_cases hmk : (m : ℝ) ≤ (k : ℝ)
          · have h1 := hEHP_bd m c (k : ℝ) hm3 hcop hmk
            have hlog_le : Real.log (2 * (m : ℝ) * (k : ℝ)) ≤ Real.log (2 * (m : ℝ) * z) :=
              Real.log_le_log (by positivity) (by nlinarith)
            have hlog_sq : (Real.log (2 * (m : ℝ) * (k : ℝ))) ^ 2 ≤ (Real.log (2 * (m : ℝ) * z)) ^ 2 :=
              sq_le_sq' (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (m : ℝ) * (k : ℝ) by nlinarith)]) hlog_le
            have hC1_le : C₁ ≤ C₁ + C₀ + 6 := by linarith only [hC₀]
            exact h1.trans (mul_le_mul (mul_le_mul hC1_le hrt_k (by positivity) (by positivity))
              hlog_sq (sq_nonneg _) (by positivity))
          · push Not at hmk
            have habs := psiAP_lt_mod_bound (c := c) hm hk2 hkrz hmk
            have hlog_bd : Real.log z + 2 * z ^ ((1 : ℝ) / 2) ≤
                3 * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (m : ℝ) * z)) ^ 2 := by
              nlinarith only [hrt_z_ge1, hlogz_le_sq, hlog2mz_sq_ge1]
            have h3_le : (3 : ℝ) ≤ C₁ + C₀ + 6 := by linarith only [hC₁, hC₀]
            exact habs.trans (hlog_bd.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h3_le (Real.rpow_nonneg (le_of_lt hz_pos) _)) (sq_nonneg _)))
    have hmaster := abs_piAP_sub_liApprox_le_of_psiAP_bound (c := c) hm hz hM_nn hpsi_bd
    have hphi_ge1 : (1 : ℝ) ≤ (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
    have h6_le : 6 / (m.totient : ℝ) ≤ 6 := div_le_self (by norm_num) hphi_ge1
    have hrt_z_ge1 : (1 : ℝ) ≤ z ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
    have h46 : 4 * Real.sqrt z * Real.log z + 6 ≤ 10 * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (m : ℝ) * z)) ^ 2 := by
      rw [hrt_z]; nlinarith [hrt_z_ge1, hlogz_le_sq, hlog2mz_sq_ge1]
    have hC_ge : 2 * M + 10 * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (m : ℝ) * z)) ^ 2 ≤
        C * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (m : ℝ) * z)) ^ 2 := by
      dsimp only [M, C]
      nlinarith [Real.rpow_nonneg (le_of_lt hz_pos) ((1 : ℝ) / 2), hlog2mz_sq_ge1]
    linarith

end ProgressionPsiToPiBridges

/-! ## Section 5: Audited End-to-End Instantiations of Theorem 1.5 (`Ω(N - p) = 27`) -/

section AuditedTheoremInstantiations

/-- **Audited Theorem 1.5 from Exact Textbook Sources (`QRHPrimitive θ` + Perron `Λ`-bridge +
`DeLaValleePoussinMobius` + `BombieriVinogradovPsi`):**
every sufficiently large even integer `N` admits a prime `p ∈ (N/4, N/2]` with `Ω(N - p) = 27`. -/
theorem exists_prime_omega27_from_textbook_sources {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hQRH : QRHPrimitive θ)
    (hPerron : QRH θ → QRHVonMangoldtInput θ)
    (hMobius : DeLaValleePoussinMobius)
    (hBVψ : BombieriVinogradovPsi) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, Nat.Prime p ∧ N / 4 < p ∧ p ≤ N / 2 ∧
        ArithmeticFunction.cardFactors (N - p) = 27 ∧
        (N - p).primeFactorsList.length = 27 :=
  exists_prime_omega27_of_even hθ hθ1
    ⟨(qrhPrimitive_iff_qrh (by linarith)).mp hQRH,
     fun hQ => qrhVonMangoldt_implies_primeSum hθ (hPerron hQ),
     vinogradovKorobov_implies_mobiusPNT hMobius,
     bombieriVinogradovPsi_implies_pi hBVψ⟩

/-- **Audited Theorem 1.5 from Alpöge's ERH (`statements_only/ExtendedRiemannHypothesis.lean`)
and the restricted `ψ`-bound from `EHP2022` Theorem 3 (`m ≥ 3, z ≥ m`):**
every sufficiently large even integer `N` admits a prime `p ∈ (N/4, N/2]` with `Ω(N - p) = 27`. -/
theorem exists_prime_omega27_from_alpoege_ERH_and_EHP2022
    (hERH : AlpoegeERHStatement)
    (hFac : CyclotomicDedekindFactorization)
    (hPerron : QRH (1 / 2) → QRHVonMangoldtInput (1 / 2))
    (hMobius : DeLaValleePoussinMobius)
    (hEHP : EHP2022Theorem1Psi)
    (hRH : RHPsiBound) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, Nat.Prime p ∧ N / 4 < p ∧ p ≤ N / 2 ∧
        ArithmeticFunction.cardFactors (N - p) = 27 ∧
        (N - p).primeFactorsList.length = 27 :=
  exists_prime_omega27_of_even le_rfl (by norm_num)
    ⟨alpoegeERH_implies_qrh_half hERH hFac,
     fun hQ => qrhVonMangoldt_implies_primeSum le_rfl (hPerron hQ),
     vinogradovKorobov_implies_mobiusPNT hMobius,
     grh_progression_implies_bv (ehp2022_and_rh_implies_grh_pi hEHP hRH)⟩

end AuditedTheoremInstantiations

end

end ConcreteOmega27SourceAudit

#print axioms ConcreteOmega27SourceAudit.qrhStrong_iff_qrh
#print axioms ConcreteOmega27SourceAudit.qrhPrimitive_iff_qrh
#print axioms ConcreteOmega27SourceAudit.alpoegeERH_implies_qrh_half
#print axioms ConcreteOmega27SourceAudit.vinogradovKorobovExact_implies_dlvp
#print axioms ConcreteOmega27SourceAudit.qrhVonMangoldt_implies_primeSum
#print axioms ConcreteOmega27SourceAudit.bombieriVinogradovPsi_implies_pi
#print axioms ConcreteOmega27SourceAudit.totient_ge_sqrt_div_two
#print axioms ConcreteOmega27SourceAudit.ehp2022_and_rh_implies_grh_pi
#print axioms ConcreteOmega27SourceAudit.exists_prime_omega27_from_textbook_sources
#print axioms ConcreteOmega27SourceAudit.exists_prime_omega27_from_alpoege_ERH_and_EHP2022
