import ConcreteOmega27RE2
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev

/-!
# Analytic Input Sources, Bridges, Möbius Series (`m₀`, `m₁`), Chebyshev, and Singular Series

This module connects the analytic input packages used in §2 (`RE2`) and §6 (Type I / Type II
deduction of `Ω(N - p) = 27`) directly to their claimed classical and formal sources:

1. **Claimed-source definitions & proved bridges:**
   * `QRH θ` (`paper/main.tex` Definition 1.1): zero-free half-plane `Re s > θ` for Mathlib's
     `DirichletCharacter.LFunction`, matching Alpöge's `LFunction_ne_zero_of_half_lt_re` at
     `θ = 1/2` and OpenAI's `QRH(7/8)` at `θ = 7/8`.
   * `VinogradovKorobovMobius`: classical unconditional Möbius partial-sum bound
     `‖∑_{n ≤ y} μ(n)‖ ≤ C * y * exp(-c * √(log y))` (`MV2007` Thm. 6.17 / `IK2004` Thm. 5.13),
     with proved implication `vinogradovKorobov_implies_mobiusPNT : VinogradovKorobovMobius → MobiusPNTBound`.
   * `BombieriVinogradovInput`: classical unconditional Bombieri–Vinogradov theorem
     (`IK2004` Thm. 17.1 / `MV2007` Thm. 17.1) for primes in reduced progressions `π(z; m, c)`.
   * `GRHPrimeProgressionInput`: effective GRH progression bound (`EHP2022` Thm. 1;
     `paper/main.tex` line 1033), with proved implication
     `grh_progression_implies_bv : GRHPrimeProgressionInput → BombieriVinogradovInput`.
   * `QRHToPrimeSumBridge θ := QRH θ → QRHPrimeSumInput θ`: explicit classical explicit-formula
     bridge (`IK2004` Ch. 5 / `MV2007` Ch. 13).
   * `Omega27ClassicalInputs θ`: bundled input structure with constructors `ofVKAndBV` (for any
     `θ ∈ [1/2, 1)`) and `ofVKAndGRH` (for `θ = 1/2` with effective Type I progression bound).

2. **Aquila Lemma 4.5 (proved completely from `MobiusPNTBound` alone):**
   * `mobius_m0_bound`: `|∑_{n ≤ y} μ(n) / n| ≤ C * (log y)^(-B)` for all `B > 0` and `y ≥ 2`,
     via the elementary hyperbola identity `∑_{d ≤ K} μ(d) ⌊K / d⌋ = 1`.
   * `mobius_m1_bound`: `|∑_{n ≤ y} μ(n) log n / n + 1| ≤ C * (log y)^(-B)` for all `B > 0` and
     `y ≥ 2`, via the elementary harmonic identity `∑_{d ≤ K} (μ(d) / d) H_{⌊K / d⌋} = 1`.

3. **Unconditional elementary tools for §6:**
   * `chebyshev_pi_le`: `π(X) ≤ 10 * X / log X` for all `X ≥ 2` (from Mathlib's `Chebyshev.theta_le_log4_mul_x`).
   * `chebyshev_prime_powers_Ioc_le`: `∑_{x < k ≤ 2x, ¬ Prime k} Λ(k) ≤ 2 * √(2 x) * log(2 x)`.
   * `sum_concretePsi0_dyadic_eq_one`: exact dyadic partition of unity for `concretePsi0`.
   * `twinPrimeConst`, `singularSeries`, `sieveFactorZ`, exact multiplicative ratio identity
     `singularSeries_mul_sieveFactorZ_ratio`, and unconditional lower bound `singularSeries_ge_one`.
-/

open scoped BigOperators Classical
open Real MeasureTheory
open ConcreteOmega27AnalyticIngredients
open ConcreteOmega27MinorArc
open ConcreteOmega27RE2Parseval
open ConcreteOmega27RE2Mobius

namespace ConcreteOmega27AnalyticSources

noncomputable section

/-! ## Section 1: Claimed Analytic Sources and Proved Bridges -/

section AnalyticSources

/-- **Quasi-Riemann Hypothesis `QRH(θ)` (`paper/main.tex` Definition 1.1, line 101):**
no Dirichlet `L`-function `χ.LFunction s` (for any modulus `q ≥ 1` and any Dirichlet character
`χ : DirichletCharacter ℂ q`, including imprimitive characters) vanishes on `{s : ℂ | θ < s.re ∧ s ≠ 1}`.
This matches Alpöge's `LFunction_ne_zero_of_half_lt_re` at `θ = 1/2` and OpenAI's `QRH(7/8)` at
`θ = 7/8`. -/
def QRH (θ : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    θ < s.re → s ≠ 1 → χ.LFunction s ≠ 0

/-- **Classical explicit-formula bridge (`IK2004` Ch. 5 / `MV2007` Ch. 13):**
passes from the zero-free half-plane `QRH θ` for `DirichletCharacter.LFunction` to the shifted
primitive-character prime-sum estimate `QRHPrimeSumInput θ` used in Lemma 2.4 (`RE2`). -/
def QRHToPrimeSumBridge (θ : ℝ) : Prop :=
  QRH θ → QRHPrimeSumInput θ

/-- **Classical de la Vallée Poussin / Vinogradov–Korobov Möbius bound**
(`MV2007` Thm. 6.17 / `IK2004` Thm. 5.13; `paper/main.tex` Remark 1.6(3)):
there exist constants `c > 0` and `C ≥ 0` such that for all `y ≥ 2`,
`‖∑_{1 ≤ n ≤ ⌊y⌋} μ(n)‖ ≤ C * y * exp(-c * √(log y))`. -/
def VinogradovKorobovMobius : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ y : ℝ, 2 ≤ y →
      ‖∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        C * y * Real.exp (-(c * Real.sqrt (Real.log y)))

/-- Classical Vinogradov–Korobov / de la Vallée Poussin implies `MobiusPNTBound` for every `B : ℝ`. -/
theorem vinogradovKorobov_implies_mobiusPNT :
    VinogradovKorobovMobius → MobiusPNTBound := by
  rintro ⟨c, C, hc, hC, hVK⟩ B
  by_cases hB : B ≤ 0
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨C * (Real.log 2) ^ B, mul_nonneg hC (Real.rpow_nonneg (le_of_lt hlog2_pos) _), fun y hy => ?_⟩
    have h1 := hVK y hy
    have hlog_ge : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
    have hpow : (Real.log 2) ^ (-B) ≤ (Real.log y) ^ (-B) :=
      Real.rpow_le_rpow (le_of_lt hlog2_pos) hlog_ge (by linarith)
    have hexp_le : Real.exp (-(c * Real.sqrt (Real.log y))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (le_of_lt hc) (Real.sqrt_nonneg (Real.log y))])
    have h1_le : (1 : ℝ) ≤ (Real.log 2) ^ B * (Real.log y) ^ (-B) := by
      have heq : (Real.log 2) ^ B * (Real.log 2) ^ (-B) = 1 := by
        rw [← Real.rpow_add hlog2_pos, add_neg_cancel, Real.rpow_zero]
      calc (1 : ℝ) = (Real.log 2) ^ B * (Real.log 2) ^ (-B) := heq.symm
        _ ≤ (Real.log 2) ^ B * (Real.log y) ^ (-B) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (le_of_lt hlog2_pos) _)
    calc ‖∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖
        ≤ C * y * Real.exp (-(c * Real.sqrt (Real.log y))) := h1
      _ ≤ C * y * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ C * y * ((Real.log 2) ^ B * (Real.log y) ^ (-B)) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (C * (Real.log 2) ^ B) * y * (Real.log y) ^ (-B) := by ring
  · push Not at hB
    let k : ℕ := Nat.ceil (2 * B)
    have hk_ge : 2 * B ≤ (k : ℝ) := Nat.le_ceil (2 * B)
    let K_c : ℝ := max 1 (((Nat.factorial k : ℕ) : ℝ) / c ^ k)
    refine ⟨C * K_c, mul_nonneg hC (le_trans zero_le_one (le_max_left _ _)), fun y hy => ?_⟩
    have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have h1 := hVK y hy
    have hexp_bd : Real.exp (-(c * Real.sqrt (Real.log y))) ≤ K_c * (Real.log y) ^ (-B) := by
      by_cases hlogy1 : Real.log y ≤ 1
      · have hpow_ge1 : 1 ≤ (Real.log y) ^ (-B) := by
          rw [Real.rpow_neg (le_of_lt hlog_pos)]
          have hle1 : (Real.log y) ^ B ≤ 1 := Real.rpow_le_one (le_of_lt hlog_pos) hlogy1 (le_of_lt hB)
          exact (one_le_inv₀ (Real.rpow_pos_of_pos hlog_pos B)).mpr hle1
        have hexp_le1 : Real.exp (-(c * Real.sqrt (Real.log y))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [mul_nonneg (le_of_lt hc) (Real.sqrt_nonneg (Real.log y))])
        calc Real.exp (-(c * Real.sqrt (Real.log y)))
            ≤ 1 := hexp_le1
          _ ≤ 1 * (Real.log y) ^ (-B) := by linarith
          _ ≤ K_c * (Real.log y) ^ (-B) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hlog_pos) _)
      · push Not at hlogy1
        let u : ℝ := Real.sqrt (Real.log y)
        have hu_pos : 0 < u := Real.sqrt_pos.mpr hlog_pos
        have hfac := Real.pow_div_factorial_le_exp (c * u) (by positivity) k
        have hinv : Real.exp (-(c * u)) ≤ ((Nat.factorial k : ℕ) : ℝ) / (c * u) ^ k := by
          rw [Real.exp_neg, le_div_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hfac (le_of_lt (Real.exp_pos (-(c * u))))
          have hcancel : (Real.exp (c * u))⁻¹ * Real.exp (c * u) = 1 :=
            inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _))
          rw [Real.exp_neg] at hmul
          have hpos_f : (0 : ℝ) < (Nat.factorial k : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
          have h1' := mul_le_mul_of_nonneg_right hmul (le_of_lt hpos_f)
          have hrew : (Real.exp (c * u))⁻¹ * ((c * u) ^ k / (Nat.factorial k : ℕ)) * (Nat.factorial k : ℕ) =
              (Real.exp (c * u))⁻¹ * (c * u) ^ k := by field_simp [ne_of_gt hpos_f]
          rw [hrew, hcancel, one_mul] at h1'
          exact h1'
        have hu_k : (u ^ k)⁻¹ = (Real.log y) ^ (-((k : ℝ) / 2)) := by
          dsimp only [u]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Real.log y) ^ ((1 : ℝ) / 2)) k,
              ← Real.rpow_mul (le_of_lt hlog_pos), ← Real.rpow_neg (le_of_lt hlog_pos)]
          congr 1; ring
        have hpow_le : (Real.log y) ^ (-((k : ℝ) / 2)) ≤ (Real.log y) ^ (-B) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hlogy1) (by linarith)
        calc Real.exp (-(c * Real.sqrt (Real.log y)))
            ≤ ((Nat.factorial k : ℕ) : ℝ) / (c * u) ^ k := hinv
          _ = (((Nat.factorial k : ℕ) : ℝ) / c ^ k) * (u ^ k)⁻¹ := by
              rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv]
          _ = (((Nat.factorial k : ℕ) : ℝ) / c ^ k) * (Real.log y) ^ (-((k : ℝ) / 2)) := by rw [hu_k]
          _ ≤ K_c * (Real.log y) ^ (-B) :=
              mul_le_mul (le_max_right _ _) hpow_le (Real.rpow_nonneg (le_of_lt hlog_pos) _)
                (le_trans zero_le_one (le_max_left _ _))
    calc ‖∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖
        ≤ C * y * Real.exp (-(c * Real.sqrt (Real.log y))) := h1
      _ ≤ C * y * (K_c * (Real.log y) ^ (-B)) := mul_le_mul_of_nonneg_left hexp_bd (by positivity)
      _ = (C * K_c) * y * (Real.log y) ^ (-B) := by ring

/-- Prime counting function in arithmetic progression `p ≡ c (mod m)` up to `z`:
`π(z; m, c) = #{2 ≤ p ≤ ⌊z⌋ : p prime, p % m = c % m}`. -/
def piAP (z : ℝ) (m c : ℕ) : ℝ :=
  (((Finset.Icc 2 (Nat.floor z)).filter (fun p => Nat.Prime p ∧ p % m = c % m)).card : ℝ)

/-- Logarithmic integral `li(z) = ∫_2^z dt / log t`. -/
def liApprox (z : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..z, (Real.log t)⁻¹

/-- **Classical unconditional Bombieri–Vinogradov theorem** (`IK2004` Thm. 17.1 / `MV2007` Thm. 17.1;
`paper/main.tex` Proposition 6.1(2) & Remark 1.6(3)):
for every `A > 0`, there exist `B > 0` and `C ≥ 0` such that for all `H ≥ 2`, `1 ≤ Q ≤ H^(1/2) / (log H)^B`,
and any choice of reduced residue classes `c m` (`Nat.Coprime (c m) m`) and endpoints `z m ∈ [2, H]`:
`∑_{1 ≤ m ≤ ⌊Q⌋} |π(z m; m, c m) - li(z m) / φ(m)| ≤ C * H / (log H)^A`. -/
def BombieriVinogradovInput : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧
      ∀ (H Q : ℝ), 2 ≤ H → 1 ≤ Q → Q ≤ H ^ ((1 : ℝ) / 2) / (Real.log H) ^ B →
        ∀ (c : ℕ → ℕ) (z : ℕ → ℝ),
          (∀ m ∈ Finset.Icc 1 (Nat.floor Q), Nat.Coprime (c m) m) →
          (∀ m ∈ Finset.Icc 1 (Nat.floor Q), 2 ≤ z m ∧ z m ≤ H) →
          ∑ m ∈ Finset.Icc 1 (Nat.floor Q),
            |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)| ≤
            C * H / (Real.log H) ^ A

/-- **Effective GRH prime-progression bound** (`EHP2022` Thm. 1; `paper/main.tex` line 1033):
for every modulus `m ≥ 1`, reduced class `c` (`Nat.Coprime c m`), and `z ≥ 2`,
`|π(z; m, c) - li(z) / φ(m)| ≤ C * z^(1/2) * (log(2 * m * z))^2`. -/
def GRHPrimeProgressionInput : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m c : ℕ) (z : ℝ), 1 ≤ m → Nat.Coprime c m → 2 ≤ z →
      |piAP z m c - liApprox z / (m.totient : ℝ)| ≤
        C * z ^ ((1 : ℝ) / 2) * (Real.log (2 * (m : ℝ) * z)) ^ 2

/-- **Effective GRH alternative for Type I (`paper/main.tex` lines 1033–1035):**
`GRHPrimeProgressionInput` implies `BombieriVinogradovInput` with explicit exponent `B = A + 2`
and explicit constant `(A + 5)^2 * C`. -/
theorem grh_progression_implies_bv :
    GRHPrimeProgressionInput → BombieriVinogradovInput := by
  rintro ⟨C, hC, hGRH⟩ A hA
  refine ⟨A + 2, (A + 5) ^ 2 * C, by linarith, by positivity, ?_⟩
  intro H Q hH2 hQ1 hQ_le c z hc hz
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h21 : (2 : ℕ) * ((1 : ℝ) / 2) = 1 := by norm_num
      rw [h21]; have := Real.exp_one_lt_d9; nlinarith
    have h1 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hlog2_le : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH2
  have hlogH_pos : 0 < Real.log H := by linarith
  have hH_pos : 0 < H := by linarith
  have hQ_ub : Q ≤ H ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (A + 2) := by
    have hpow_ge : ((1 : ℝ) / 2) ^ (A + 2) ≤ (Real.log H) ^ (A + 2) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
    have hinv : ((1 : ℝ) / 2) ^ (A + 2) = ((2 : ℝ) ^ (A + 2))⁻¹ := by
      rw [one_div, Real.inv_rpow (by norm_num)]
    calc Q ≤ H ^ ((1 : ℝ) / 2) / (Real.log H) ^ (A + 2) := hQ_le
      _ ≤ H ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) ^ (A + 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
      _ = H ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (A + 2) := by rw [hinv, div_inv_eq_mul]
  have hterm : ∀ m ∈ Finset.Icc 1 (Nat.floor Q),
      |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)| ≤
        C * H ^ ((1 : ℝ) / 2) * ((A + 5) * Real.log H) ^ 2 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmQ : (m : ℝ) ≤ Q := (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (by linarith))
    have hzm := hz m hm
    have h1 := hGRH m (c m) (z m) hm1 (hc m hm) hzm.1
    have hzp : (z m) ^ ((1 : ℝ) / 2) ≤ H ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by linarith) hzm.2 (by norm_num)
    have h2mz : 2 * (m : ℝ) * z m ≤ (2 : ℝ) ^ (A + 3) * H ^ (2 : ℝ) := by
      have hH12 : H ^ ((1 : ℝ) / 2) * H ≤ H ^ (2 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one H]
        rw [← Real.rpow_add hH_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2pow : 2 * (2 : ℝ) ^ (A + 2) = (2 : ℝ) ^ (A + 3) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      calc 2 * (m : ℝ) * z m
          ≤ 2 * Q * H := mul_le_mul (mul_le_mul_of_nonneg_left hmQ (by norm_num)) hzm.2 (by linarith) (by positivity)
        _ ≤ 2 * (H ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (A + 2)) * H :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_ub (by norm_num)) (le_of_lt hH_pos)
        _ = (2 * (2 : ℝ) ^ (A + 2)) * (H ^ ((1 : ℝ) / 2) * H) := by ring
        _ ≤ (2 : ℝ) ^ (A + 3) * H ^ (2 : ℝ) := by
            rw [h2pow]; exact mul_le_mul_of_nonneg_left hH12 (by positivity)
    have hlog_bd : Real.log (2 * (m : ℝ) * z m) ≤ (A + 5) * Real.log H := by
      have hpos_arg : 0 < 2 * (m : ℝ) * z m := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        linarith [mul_pos hm_pos (show 0 < z m by linarith)]
      calc Real.log (2 * (m : ℝ) * z m)
          ≤ Real.log ((2 : ℝ) ^ (A + 3) * H ^ (2 : ℝ)) := Real.log_le_log hpos_arg h2mz
        _ = Real.log ((2 : ℝ) ^ (A + 3)) + Real.log (H ^ (2 : ℝ)) :=
            Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity))
        _ = (A + 3) * Real.log 2 + 2 * Real.log H := by
            rw [Real.log_rpow (by norm_num), Real.log_rpow hH_pos]
        _ ≤ (A + 3) * Real.log H + 2 * Real.log H := by
            linarith [mul_le_mul_of_nonneg_left hlog2_le (by linarith : (0 : ℝ) ≤ A + 3)]
        _ = (A + 5) * Real.log H := by ring
    have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ) * z m) :=
      Real.log_nonneg (by
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith)
    have hlog_sq : (Real.log (2 * (m : ℝ) * z m)) ^ 2 ≤ ((A + 5) * Real.log H) ^ 2 :=
      sq_le_sq' (by linarith) hlog_bd
    calc |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)|
        ≤ C * (z m) ^ ((1 : ℝ) / 2) * (Real.log (2 * (m : ℝ) * z m)) ^ 2 := h1
      _ ≤ C * H ^ ((1 : ℝ) / 2) * ((A + 5) * Real.log H) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hzp hC) hlog_sq (sq_nonneg _) (by positivity)
  have hcard : ((Finset.Icc 1 (Nat.floor Q)).card : ℝ) ≤ Q := by
    rw [Nat.card_Icc]
    have hsub : Nat.floor Q + 1 - 1 = Nat.floor Q := by omega
    rw [hsub]; exact Nat.floor_le (by linarith)
  have hH_sqrt : H ^ ((1 : ℝ) / 2) * H ^ ((1 : ℝ) / 2) = H := by
    rw [← Real.rpow_add hH_pos]; norm_num
  have hlog_div : (Real.log H) ^ 2 / (Real.log H) ^ (A + 2) = ((Real.log H) ^ A)⁻¹ := by
    rw [← Real.rpow_natCast (Real.log H) 2, ← Real.rpow_sub hlogH_pos, ← Real.rpow_neg (le_of_lt hlogH_pos)]
    congr 1; push_cast; ring
  calc ∑ m ∈ Finset.Icc 1 (Nat.floor Q),
          |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)|
      ≤ ((Finset.Icc 1 (Nat.floor Q)).card : ℝ) * (C * H ^ ((1 : ℝ) / 2) * ((A + 5) * Real.log H) ^ 2) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ Q * (C * H ^ ((1 : ℝ) / 2) * ((A + 5) * Real.log H) ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ (H ^ ((1 : ℝ) / 2) / (Real.log H) ^ (A + 2)) * (C * H ^ ((1 : ℝ) / 2) * ((A + 5) * Real.log H) ^ 2) :=
        mul_le_mul_of_nonneg_right hQ_le (by positivity)
    _ = ((A + 5) ^ 2 * C) * (H ^ ((1 : ℝ) / 2) * H ^ ((1 : ℝ) / 2)) *
          ((Real.log H) ^ 2 / (Real.log H) ^ (A + 2)) := by ring
    _ = (A + 5) ^ 2 * C * H / (Real.log H) ^ A := by rw [hH_sqrt, hlog_div, div_eq_mul_inv]

/-- **Bundled Classical + `QRH(θ)` Input Package for Theorem 1.5 (`Ω(N - p) = 27`):**
collects the exact claimed analytic sources:
1. `hQRH : QRH θ` (`DirichletCharacter.LFunction` zero-free half-plane `Re s > θ`);
2. `hQRH_bridge : QRHToPrimeSumBridge θ` (classical explicit-formula prime-sum bridge);
3. `hPNT : MobiusPNTBound` (implied by `VinogradovKorobovMobius`);
4. `hBV : BombieriVinogradovInput` (unconditional Bombieri–Vinogradov, or implied by
   `GRHPrimeProgressionInput`). -/
structure Omega27ClassicalInputs (θ : ℝ) : Prop where
  hQRH : QRH θ
  hQRH_bridge : QRHToPrimeSumBridge θ
  hPNT : MobiusPNTBound
  hBV : BombieriVinogradovInput

/-- Construct `Omega27ClassicalInputs θ` from `QRH θ`, the explicit-formula bridge, classical
Vinogradov–Korobov Möbius bound, and classical unconditional Bombieri–Vinogradov. -/
theorem Omega27ClassicalInputs.ofVKAndBV {θ : ℝ}
    (hQRH : QRH θ) (hBridge : QRHToPrimeSumBridge θ)
    (hVK : VinogradovKorobovMobius) (hBV : BombieriVinogradovInput) :
    Omega27ClassicalInputs θ :=
  ⟨hQRH, hBridge, vinogradovKorobov_implies_mobiusPNT hVK, hBV⟩

/-- Construct `Omega27ClassicalInputs (1/2)` using the effective GRH progression bound
(`EHP2022` Thm. 1) in place of Bombieri–Vinogradov (`paper/main.tex` lines 1033–1035). -/
theorem Omega27ClassicalInputs.ofVKAndGRH
    (hGRH : QRH (1 / 2)) (hBridge : QRHToPrimeSumBridge (1 / 2))
    (hVK : VinogradovKorobovMobius) (hProg : GRHPrimeProgressionInput) :
    Omega27ClassicalInputs (1 / 2) :=
  ⟨hGRH, hBridge, vinogradovKorobov_implies_mobiusPNT hVK, grh_progression_implies_bv hProg⟩

end AnalyticSources

/-! ## Section 2: Aquila Lemma 4.5 — `m₀(y)` and `m₁(y)` Derived Purely from `MobiusPNTBound` -/

section MobiusReciprocalSeries

/-- Reciprocal Möbius partial sum `m₀(y) = ∑_{1 ≤ n ≤ ⌊y⌋} μ(n) / n`. -/
def m0Sum (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)

/-- Log-weighted reciprocal Möbius partial sum `m₁(y) = ∑_{1 ≤ n ≤ ⌊y⌋} μ(n) log n / n`. -/
def m1Sum (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log (n : ℝ) / (n : ℝ)

/-- Real-valued Möbius partial sum `M(K) = ∑_{1 ≤ n ≤ K} μ(n)`. -/
def mobiusPartial (K : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 K, ((ArithmeticFunction.moebius n : ℤ) : ℝ)

/-- Harmonic number `H_n = ∑_{k = 1}^n 1 / k`. -/
def harmonicReal (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹

lemma abs_moebius_le_one (n : ℕ) : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
  have habs : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 := by
    rcases eq_or_ne (ArithmeticFunction.moebius n) 0 with h0 | hne
    · simp [h0]
    · have h1 : (ArithmeticFunction.moebius n) ^ 2 = 1 := by
        have hsf := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have h2 : |(ArithmeticFunction.moebius n : ℤ)| ^ 2 = 1 := by rw [sq_abs]; exact h1
      nlinarith [abs_nonneg (ArithmeticFunction.moebius n : ℤ)]
  exact_mod_cast habs

lemma mobiusPartial_abs_eq_norm (K : ℕ) :
    |mobiusPartial K| =
      ‖∑ n ∈ Finset.Icc 1 K, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ := by
  unfold mobiusPartial
  have hcast : (∑ n ∈ Finset.Icc 1 K, ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
      (((∑ n ∈ Finset.Icc 1 K, ((ArithmeticFunction.moebius n : ℤ) : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

/-- Elementary bound `|m₀(y)| ≤ 1 + log y` for all `y ≥ 1`. -/
lemma m0Sum_abs_le {y : ℝ} (hy : 1 ≤ y) : |m0Sum y| ≤ 1 + Real.log y := by
  unfold m0Sum
  have hK1 : 1 ≤ Nat.floor y := Nat.le_floor (by exact_mod_cast hy)
  have h1 : |∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
      ∑ n ∈ Finset.Icc 1 (Nat.floor y), (n : ℝ)⁻¹ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), div_eq_mul_inv]
    calc |((ArithmeticFunction.moebius n : ℤ) : ℝ)| * (n : ℝ)⁻¹
        ≤ 1 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (abs_moebius_le_one n) (by positivity)
      _ = (n : ℝ)⁻¹ := one_mul _
  have h2 := ConcreteOmega27RE2Mobius.harmonic_sum_le_one_add_log hK1
  have hlog : Real.log (Nat.floor y : ℝ) ≤ Real.log y :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le (by linarith))
  linarith

/-- Elementary bound `|m₁(y)| ≤ (1 + log y)^2` for all `y ≥ 1`. -/
lemma m1Sum_abs_le {y : ℝ} (hy : 1 ≤ y) : |m1Sum y| ≤ (1 + Real.log y) ^ 2 := by
  unfold m1Sum
  have hK1 : 1 ≤ Nat.floor y := Nat.le_floor (by exact_mod_cast hy)
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  have h1 : |∑ n ∈ Finset.Icc 1 (Nat.floor y),
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log (n : ℝ) / (n : ℝ)| ≤
      (∑ n ∈ Finset.Icc 1 (Nat.floor y), (n : ℝ)⁻¹) * Real.log y := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hny : (n : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log y := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hny
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_of_nonneg hlogn_nn, div_eq_mul_inv]
    calc |((ArithmeticFunction.moebius n : ℤ) : ℝ)| * Real.log (n : ℝ) * (n : ℝ)⁻¹
        ≤ 1 * Real.log y * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (abs_moebius_le_one n) hlogn_le hlogn_nn zero_le_one) (by positivity)
      _ = (n : ℝ)⁻¹ * Real.log y := by ring
  have h2 := ConcreteOmega27RE2Mobius.harmonic_sum_le_one_add_log hK1
  have hlog : Real.log (Nat.floor y : ℝ) ≤ Real.log y :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le (by linarith))
  calc |∑ n ∈ Finset.Icc 1 (Nat.floor y),
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log (n : ℝ) / (n : ℝ)|
      ≤ (1 + Real.log y) * Real.log y := h1.trans (mul_le_mul_of_nonneg_right (by linarith) hlog_nn)
    _ ≤ (1 + Real.log y) * (1 + Real.log y) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = (1 + Real.log y) ^ 2 := (sq _).symm

/-- Elementary telescoping bound: for `B > 1` and `4 ≤ K₁`,
`∑_{K₁ ≤ n ≤ K₂} 1 / (n * (log n)^B) ≤ (2 ^ (B - 1) / (B - 1)) * (log K₁) ^ (-(B - 1))`. -/
private lemma sum_inv_mul_log_rpow_tail {B : ℝ} (hB : 1 < B) {K₁ K₂ : ℕ} (hK₁ : 4 ≤ K₁) :
    (∑ n ∈ Finset.Icc K₁ K₂, (1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ B)) ≤
      (2 ^ (B - 1) / (B - 1)) * (Real.log (K₁ : ℝ)) ^ (-(B - 1)) := by
  let F : ℝ → ℝ := fun t => -((B - 1)⁻¹ * (Real.log t) ^ (-(B - 1)))
  have hderiv : ∀ t : ℝ, 2 ≤ t → HasDerivAt F (1 / (t * (Real.log t) ^ B)) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have h1 : HasDerivAt (fun s : ℝ => (Real.log s) ^ (-(B - 1)))
        (-(B - 1) * (Real.log t) ^ (-(B - 1) - 1) * t⁻¹) t :=
      (Real.hasDerivAt_rpow_const (p := -(B - 1)) (Or.inl (ne_of_gt hlog_pos))).comp t
        (Real.hasDerivAt_log (ne_of_gt ht_pos))
    have h2 : HasDerivAt F (-((B - 1)⁻¹ * (-(B - 1) * (Real.log t) ^ (-(B - 1) - 1) * t⁻¹))) t :=
      (h1.const_mul (B - 1)⁻¹).neg
    convert h2 using 1
    have hBm1 : B - 1 ≠ 0 := by linarith
    have hpow : (Real.log t) ^ (-(B - 1) - 1) = ((Real.log t) ^ B)⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt hlog_pos)]; congr 1; ring
    rw [hpow]
    field_simp [hBm1, ne_of_gt ht_pos, ne_of_gt (Real.rpow_pos_of_pos hlog_pos B)]
  have hstep : ∀ n : ℕ, 3 ≤ n →
      (1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ B) ≤ F (n : ℝ) - F ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have hn_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by rw [hn_sub]; linarith
    have hcont : ContinuousOn F (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := fun t ht =>
      (hderiv t (by
        have h2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
        linarith [ht.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ),
        HasDerivAt F (1 / (t * (Real.log t) ^ B)) t := fun t ht =>
      hderiv t (by
        have h2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
        linarith [ht.1])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun t => 1 / (t * (Real.log t) ^ B)) hlt hcont hdiff
    have hden1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [hn_sub]; ring
    rw [hden1, div_one] at hslope
    rw [← hslope]
    have hc_ge2 : 2 ≤ c := by
      have h2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      linarith [hc.1]
    have hlogc_pos : 0 < Real.log c := Real.log_pos (by linarith)
    have hlog_le : Real.log c ≤ Real.log (n : ℝ) := Real.log_le_log (by linarith) (le_of_lt hc.2)
    have hpow_le : (Real.log c) ^ B ≤ (Real.log (n : ℝ)) ^ B :=
      Real.rpow_le_rpow (le_of_lt hlogc_pos) hlog_le (by linarith)
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul (le_of_lt hc.2) hpow_le (by positivity) (by positivity))
  have htele : ∀ K : ℕ, (∑ n ∈ Finset.Icc K₁ K, (1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ B)) ≤
      -F ((K₁ - 1 : ℕ) : ℝ) := by
    intro K
    by_cases hle : K₁ ≤ K
    · have hsum_F : (∑ n ∈ Finset.Icc K₁ K, (F (n : ℝ) - F ((n - 1 : ℕ) : ℝ))) =
          F (K : ℝ) - F ((K₁ - 1 : ℕ) : ℝ) := by
        induction K, hle using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          have hsub : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
          rw [hsub]; ring
      have hFK_le0 : F (K : ℝ) ≤ 0 := by
        dsimp only [F]
        have hK_ge4 : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 4 ≤ K by omega)
        have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by linarith)
        have hBm1_pos : 0 < B - 1 := by linarith
        have hpos : 0 ≤ (B - 1)⁻¹ * (Real.log (K : ℝ)) ^ (-(B - 1)) := by positivity
        linarith
      calc (∑ n ∈ Finset.Icc K₁ K, (1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ B))
          ≤ ∑ n ∈ Finset.Icc K₁ K, (F (n : ℝ) - F ((n - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum (fun n hn => hstep n (by have := (Finset.mem_Icc.mp hn).1; omega))
        _ = F (K : ℝ) - F ((K₁ - 1 : ℕ) : ℝ) := hsum_F
        _ ≤ -F ((K₁ - 1 : ℕ) : ℝ) := by linarith
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      dsimp only [F]
      have hlog : 0 < Real.log ((K₁ - 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < K₁ - 1 by omega))
      have hBm1_pos : 0 < B - 1 := by linarith
      have hpos : 0 ≤ (B - 1)⁻¹ * (Real.log ((K₁ - 1 : ℕ) : ℝ)) ^ (-(B - 1)) := by positivity
      linarith
  have hlog_half : (Real.log (K₁ : ℝ)) / 2 ≤ Real.log ((K₁ - 1 : ℕ) : ℝ) := by
    have hK₁_sq : (K₁ : ℝ) ≤ ((K₁ - 1 : ℕ) : ℝ) ^ 2 := by
      have hnat : K₁ ≤ (K₁ - 1) ^ 2 := by
        have h1 : 3 ≤ K₁ - 1 := by omega
        have h2 : 3 * (K₁ - 1) ≤ (K₁ - 1) * (K₁ - 1) := Nat.mul_le_mul_right _ h1
        rw [sq]; omega
      exact_mod_cast hnat
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hK₁_sq
    rw [Real.log_pow] at h1; norm_num at h1; linarith
  have hlogK₁_pos : 0 < Real.log (K₁ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K₁ by omega))
  have hpow_cmp : (Real.log ((K₁ - 1 : ℕ) : ℝ)) ^ (-(B - 1)) ≤
      2 ^ (B - 1) * (Real.log (K₁ : ℝ)) ^ (-(B - 1)) := by
    have hpos1 : 0 < Real.log (K₁ : ℝ) / 2 := by linarith
    have h1 := Real.rpow_le_rpow (le_of_lt hpos1) hlog_half (by linarith : 0 ≤ B - 1)
    rw [Real.rpow_neg (le_of_lt (lt_of_lt_of_le hpos1 hlog_half)),
        Real.rpow_neg (le_of_lt hlogK₁_pos)]
    have h2 := (inv_le_inv₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hpos1 hlog_half) (B - 1))
      (Real.rpow_pos_of_pos hpos1 (B - 1))).mpr h1
    have h3 : ((Real.log (K₁ : ℝ) / 2) ^ (B - 1))⁻¹ = 2 ^ (B - 1) * ((Real.log (K₁ : ℝ)) ^ (B - 1))⁻¹ := by
      rw [Real.div_rpow (le_of_lt hlogK₁_pos) (by norm_num), inv_div, div_eq_mul_inv]
    rwa [h3] at h2
  have hnegF : -F ((K₁ - 1 : ℕ) : ℝ) = (B - 1)⁻¹ * (Real.log ((K₁ - 1 : ℕ) : ℝ)) ^ (-(B - 1)) := by
    dsimp only [F]; ring
  have hBm1_pos : 0 < B - 1 := by linarith
  calc (∑ n ∈ Finset.Icc K₁ K₂, (1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ B))
      ≤ -F ((K₁ - 1 : ℕ) : ℝ) := htele K₂
    _ = (B - 1)⁻¹ * (Real.log ((K₁ - 1 : ℕ) : ℝ)) ^ (-(B - 1)) := hnegF
    _ ≤ (B - 1)⁻¹ * (2 ^ (B - 1) * (Real.log (K₁ : ℝ)) ^ (-(B - 1))) :=
        mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
    _ = (2 ^ (B - 1) / (B - 1)) * (Real.log (K₁ : ℝ)) ^ (-(B - 1)) := by ring

/-- Real discrete Abel summation on `Ioc A B` (`A ≤ B`). -/
lemma abel_sum_Ioc_real (f g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    (∑ n ∈ Finset.Ioc A B, f n * g n) =
      (∑ k ∈ Finset.Icc 1 B, f k) * g B - (∑ k ∈ Finset.Icc 1 A, f k) * g A +
        ∑ n ∈ Finset.Ico A B, (∑ k ∈ Finset.Icc 1 n, f k) * (g n - g (n + 1)) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIoc : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Ioc A m := by simp
    rw [hIoc, Finset.sum_insert hnot, ih, Finset.sum_Ico_succ_top hm,
        Finset.sum_Icc_succ_top (by omega)]
    ring

/-- Cauchy tail bound for `m₀`: from `MobiusPNTBound`, for any `B > 0`, there is `C ≥ 0`
such that `|m0Sum K₂ - m0Sum K₁| ≤ C * (log K₁)^(-B)` for all integers `4 ≤ K₁ ≤ K₂`. -/
private lemma m0Sum_sub_abs_le (hPNT : MobiusPNTBound) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ K₁ K₂ : ℕ, 4 ≤ K₁ → K₁ ≤ K₂ →
        |m0Sum (K₂ : ℝ) - m0Sum (K₁ : ℝ)| ≤ C * (Real.log (K₁ : ℝ)) ^ (-B) := by
  obtain ⟨C₁, hC₁_nn, hM⟩ := hPNT (B + 1)
  refine ⟨C₁ * (2 + 2 ^ B / B), by positivity, ?_⟩
  intro K₁ K₂ hK₁ hK₁₂
  have hlogK₁_gt1 : 1 < Real.log (K₁ : ℝ) := by
    have h4 : (4 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁
    have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he4 h4)
    rwa [Real.log_exp] at this
  have hM_nat : ∀ n : ℕ, 2 ≤ n →
      |mobiusPartial n| ≤ C₁ * (n : ℝ) * (Real.log (n : ℝ)) ^ (-(B + 1)) := by
    intro n hn
    rw [mobiusPartial_abs_eq_norm]
    have h := hM (n : ℝ) (by exact_mod_cast hn)
    simpa only [Nat.floor_natCast] using h
  have hdiff_eq : m0Sum (K₂ : ℝ) - m0Sum (K₁ : ℝ) =
      ∑ n ∈ Finset.Ioc K₁ K₂, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (n : ℝ)⁻¹ := by
    unfold m0Sum
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hsplit : Finset.Icc 1 K₂ = Finset.Icc 1 K₁ ∪ Finset.Ioc K₁ K₂ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K₁) (Finset.Ioc K₁ K₂) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    refine Finset.sum_congr rfl (fun n _ => div_eq_mul_inv _ _)
  rw [hdiff_eq, abel_sum_Ioc_real (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ))
    (fun n => (n : ℝ)⁻¹) hK₁₂]
  have hK₂_pos : (0 : ℝ) < (K₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbd2 : |mobiusPartial K₂ * (K₂ : ℝ)⁻¹| ≤ C₁ * (Real.log (K₁ : ℝ)) ^ (-B) := by
    rw [abs_mul, abs_inv, abs_of_pos hK₂_pos]
    have h1 := hM_nat K₂ (by omega)
    have h2 : (Real.log (K₂ : ℝ)) ^ (-(B + 1)) ≤ (Real.log (K₁ : ℝ)) ^ (-B) := by
      have hlog_le : Real.log (K₁ : ℝ) ≤ Real.log (K₂ : ℝ) :=
        Real.log_le_log hK₁_pos (by exact_mod_cast hK₁₂)
      have hlog2_pos : 0 < Real.log (K₂ : ℝ) := by linarith
      calc (Real.log (K₂ : ℝ)) ^ (-(B + 1))
          ≤ (Real.log (K₁ : ℝ)) ^ (-(B + 1)) := by
            rw [Real.rpow_neg (le_of_lt hlog2_pos), Real.rpow_neg (by linarith)]
            exact (inv_le_inv₀ (Real.rpow_pos_of_pos hlog2_pos _) (Real.rpow_pos_of_pos (by linarith) _)).mpr
              (Real.rpow_le_rpow (by linarith) hlog_le (by linarith))
        _ ≤ (Real.log (K₁ : ℝ)) ^ (-B) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hlogK₁_gt1) (by linarith)
    calc |mobiusPartial K₂| * (K₂ : ℝ)⁻¹
        ≤ (C₁ * (K₂ : ℝ) * (Real.log (K₂ : ℝ)) ^ (-(B + 1))) * (K₂ : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C₁ * (Real.log (K₂ : ℝ)) ^ (-(B + 1)) := by field_simp [ne_of_gt hK₂_pos]
      _ ≤ C₁ * (Real.log (K₁ : ℝ)) ^ (-B) := mul_le_mul_of_nonneg_left h2 hC₁_nn
  have hbd1 : |mobiusPartial K₁ * (K₁ : ℝ)⁻¹| ≤ C₁ * (Real.log (K₁ : ℝ)) ^ (-B) := by
    rw [abs_mul, abs_inv, abs_of_pos hK₁_pos]
    have h1 := hM_nat K₁ (by omega)
    have h2 : (Real.log (K₁ : ℝ)) ^ (-(B + 1)) ≤ (Real.log (K₁ : ℝ)) ^ (-B) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hlogK₁_gt1) (by linarith)
    calc |mobiusPartial K₁| * (K₁ : ℝ)⁻¹
        ≤ (C₁ * (K₁ : ℝ) * (Real.log (K₁ : ℝ)) ^ (-(B + 1))) * (K₁ : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C₁ * (Real.log (K₁ : ℝ)) ^ (-(B + 1)) := by field_simp [ne_of_gt hK₁_pos]
      _ ≤ C₁ * (Real.log (K₁ : ℝ)) ^ (-B) := mul_le_mul_of_nonneg_left h2 hC₁_nn
  have hbd_sum : |∑ n ∈ Finset.Ico K₁ K₂, mobiusPartial n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| ≤
      C₁ * (2 ^ B / B) * (Real.log (K₁ : ℝ)) ^ (-B) := by
    have h1 : |∑ n ∈ Finset.Ico K₁ K₂, mobiusPartial n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| ≤
        ∑ n ∈ Finset.Icc K₁ K₂, C₁ * ((1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ (B + 1))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun n hn => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self (fun _ _ _ => by positivity))
      have hn4 : 4 ≤ n := (Finset.mem_Ico.mp hn).1 |>.trans' hK₁
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub_nn : 0 ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
        have hlt : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ n + 1 by omega)
        linarith [(inv_le_inv₀ (by positivity) hn_pos).mpr hlt]
      have hsub_le : (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := by
        have h1' : (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ = ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ := by
          push_cast; field_simp [ne_of_gt hn_pos, (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
        rw [h1']
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by
          push_cast; nlinarith)
      rw [abs_mul, abs_of_nonneg hsub_nn]
      have hMn := hM_nat n (by omega)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      calc |mobiusPartial n| * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
          ≤ (C₁ * (n : ℝ) * (Real.log (n : ℝ)) ^ (-(B + 1))) * ((n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul hMn hsub_le hsub_nn (by positivity)
        _ = C₁ * ((1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ (B + 1))) := by
            rw [Real.rpow_neg (le_of_lt hlogn_pos)]
            field_simp [ne_of_gt hn_pos, ne_of_gt (Real.rpow_pos_of_pos hlogn_pos (B + 1))]
    rw [← Finset.mul_sum] at h1
    have htail := sum_inv_mul_log_rpow_tail (B := B + 1) (by linarith) (K₂ := K₂) hK₁
    simp only [add_sub_cancel_right] at htail
    calc |∑ n ∈ Finset.Ico K₁ K₂, mobiusPartial n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)|
        ≤ C₁ * ∑ n ∈ Finset.Icc K₁ K₂, (1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ (B + 1)) := h1
      _ ≤ C₁ * ((2 ^ B / B) * (Real.log (K₁ : ℝ)) ^ (-B)) := mul_le_mul_of_nonneg_left htail hC₁_nn
      _ = C₁ * (2 ^ B / B) * (Real.log (K₁ : ℝ)) ^ (-B) := by ring
  change |mobiusPartial K₂ * (K₂ : ℝ)⁻¹ - mobiusPartial K₁ * (K₁ : ℝ)⁻¹ +
      ∑ n ∈ Finset.Ico K₁ K₂, mobiusPartial n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)| ≤ _
  have htri1 := abs_add_le (mobiusPartial K₂ * (K₂ : ℝ)⁻¹ - mobiusPartial K₁ * (K₁ : ℝ)⁻¹)
    (∑ n ∈ Finset.Ico K₁ K₂, mobiusPartial n * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹))
  have htri2 := abs_sub (mobiusPartial K₂ * (K₂ : ℝ)⁻¹) (mobiusPartial K₁ * (K₁ : ℝ)⁻¹)
  linarith

/-- Cauchy tail bound for `m₁`: from `MobiusPNTBound`, for any `B > 0`, there is `C ≥ 0`
such that `|m1Sum K₂ - m1Sum K₁| ≤ C * (log K₁)^(-B)` for all integers `4 ≤ K₁ ≤ K₂`. -/
private lemma m1Sum_sub_abs_le (hPNT : MobiusPNTBound) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ K₁ K₂ : ℕ, 4 ≤ K₁ → K₁ ≤ K₂ →
        |m1Sum (K₂ : ℝ) - m1Sum (K₁ : ℝ)| ≤ C * (Real.log (K₁ : ℝ)) ^ (-B) := by
  obtain ⟨C₂, hC₂_nn, hM⟩ := hPNT (B + 2)
  refine ⟨C₂ * (2 + 2 ^ B / B), by positivity, ?_⟩
  intro K₁ K₂ hK₁ hK₁₂
  have hlogK₁_gt1 : 1 < Real.log (K₁ : ℝ) := by
    have h4 : (4 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁
    have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he4 h4)
    rwa [Real.log_exp] at this
  have hM_nat : ∀ n : ℕ, 2 ≤ n →
      |mobiusPartial n| ≤ C₂ * (n : ℝ) * (Real.log (n : ℝ)) ^ (-(B + 2)) := by
    intro n hn
    rw [mobiusPartial_abs_eq_norm]
    have h := hM (n : ℝ) (by exact_mod_cast hn)
    simpa only [Nat.floor_natCast] using h
  have hdiff_eq : m1Sum (K₂ : ℝ) - m1Sum (K₁ : ℝ) =
      ∑ n ∈ Finset.Ioc K₁ K₂, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by
    unfold m1Sum
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hsplit : Finset.Icc 1 K₂ = Finset.Icc 1 K₁ ∪ Finset.Ioc K₁ K₂ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K₁) (Finset.Ioc K₁ K₂) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    refine Finset.sum_congr rfl (fun n _ => mul_div_assoc _ _ _)
  rw [hdiff_eq, abel_sum_Ioc_real (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ))
    (fun n => Real.log (n : ℝ) / (n : ℝ)) hK₁₂]
  have hK₂_pos : (0 : ℝ) < (K₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK₁_pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbd2 : |mobiusPartial K₂ * (Real.log (K₂ : ℝ) / (K₂ : ℝ))| ≤ C₂ * (Real.log (K₁ : ℝ)) ^ (-B) := by
    have hlog2_pos : 0 < Real.log (K₂ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K₂ by omega))
    rw [abs_mul, abs_div, abs_of_pos hlog2_pos, abs_of_pos hK₂_pos]
    have h1 := hM_nat K₂ (by omega)
    have hpow_mul : (Real.log (K₂ : ℝ)) ^ (-(B + 2)) * Real.log (K₂ : ℝ) = (Real.log (K₂ : ℝ)) ^ (-(B + 1)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (Real.log (K₂ : ℝ))]
      rw [← Real.rpow_add hlog2_pos]; congr 1; ring
    have h2 : (Real.log (K₂ : ℝ)) ^ (-(B + 1)) ≤ (Real.log (K₁ : ℝ)) ^ (-B) := by
      have hlog_le : Real.log (K₁ : ℝ) ≤ Real.log (K₂ : ℝ) := Real.log_le_log hK₁_pos (by exact_mod_cast hK₁₂)
      calc (Real.log (K₂ : ℝ)) ^ (-(B + 1))
          ≤ (Real.log (K₁ : ℝ)) ^ (-(B + 1)) := by
            rw [Real.rpow_neg (le_of_lt hlog2_pos), Real.rpow_neg (by linarith)]
            exact (inv_le_inv₀ (Real.rpow_pos_of_pos hlog2_pos _) (Real.rpow_pos_of_pos (by linarith) _)).mpr
              (Real.rpow_le_rpow (by linarith) hlog_le (by linarith))
        _ ≤ (Real.log (K₁ : ℝ)) ^ (-B) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hlogK₁_gt1) (by linarith)
    calc |mobiusPartial K₂| * (Real.log (K₂ : ℝ) / (K₂ : ℝ))
        ≤ (C₂ * (K₂ : ℝ) * (Real.log (K₂ : ℝ)) ^ (-(B + 2))) * (Real.log (K₂ : ℝ) / (K₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C₂ * ((Real.log (K₂ : ℝ)) ^ (-(B + 2)) * Real.log (K₂ : ℝ)) := by field_simp [ne_of_gt hK₂_pos]
      _ = C₂ * (Real.log (K₂ : ℝ)) ^ (-(B + 1)) := by rw [hpow_mul]
      _ ≤ C₂ * (Real.log (K₁ : ℝ)) ^ (-B) := mul_le_mul_of_nonneg_left h2 hC₂_nn
  have hbd1 : |mobiusPartial K₁ * (Real.log (K₁ : ℝ) / (K₁ : ℝ))| ≤ C₂ * (Real.log (K₁ : ℝ)) ^ (-B) := by
    have hlog1_pos : 0 < Real.log (K₁ : ℝ) := by linarith
    rw [abs_mul, abs_div, abs_of_pos hlog1_pos, abs_of_pos hK₁_pos]
    have h1 := hM_nat K₁ (by omega)
    have hpow_mul : (Real.log (K₁ : ℝ)) ^ (-(B + 2)) * Real.log (K₁ : ℝ) = (Real.log (K₁ : ℝ)) ^ (-(B + 1)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (Real.log (K₁ : ℝ))]
      rw [← Real.rpow_add hlog1_pos]; congr 1; ring
    have h2 : (Real.log (K₁ : ℝ)) ^ (-(B + 1)) ≤ (Real.log (K₁ : ℝ)) ^ (-B) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hlogK₁_gt1) (by linarith)
    calc |mobiusPartial K₁| * (Real.log (K₁ : ℝ) / (K₁ : ℝ))
        ≤ (C₂ * (K₁ : ℝ) * (Real.log (K₁ : ℝ)) ^ (-(B + 2))) * (Real.log (K₁ : ℝ) / (K₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C₂ * ((Real.log (K₁ : ℝ)) ^ (-(B + 2)) * Real.log (K₁ : ℝ)) := by field_simp [ne_of_gt hK₁_pos]
      _ = C₂ * (Real.log (K₁ : ℝ)) ^ (-(B + 1)) := by rw [hpow_mul]
      _ ≤ C₂ * (Real.log (K₁ : ℝ)) ^ (-B) := mul_le_mul_of_nonneg_left h2 hC₂_nn
  have hbd_sum : |∑ n ∈ Finset.Ico K₁ K₂,
        mobiusPartial n * (Real.log (n : ℝ) / (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))| ≤
      C₂ * (2 ^ B / B) * (Real.log (K₁ : ℝ)) ^ (-B) := by
    have h1 : |∑ n ∈ Finset.Ico K₁ K₂,
          mobiusPartial n * (Real.log (n : ℝ) / (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))| ≤
        ∑ n ∈ Finset.Icc K₁ K₂, C₂ * ((1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ (B + 1))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun n hn => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self (fun _ _ _ => by positivity))
      have hn4 : 4 ≤ n := (Finset.mem_Ico.mp hn).1 |>.trans' hK₁
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
        have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he4 h4)
        rwa [Real.log_exp] at this
      have hlog_step : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (n : ℝ)⁻¹ := by
        have hdiv : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + (n : ℝ)⁻¹ := by
          push_cast; field_simp [ne_of_gt hn_pos]
        rw [← Real.log_div (by positivity) (ne_of_gt hn_pos), hdiv]
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (n : ℝ)⁻¹)
        linarith
      have hlog_inc : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        linarith [Real.log_le_log hn_pos (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast (show n ≤ n + 1 by omega))]
      have hdiff_id : Real.log (n : ℝ) / (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) =
          (Real.log (n : ℝ) - (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) /
            ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [ne_of_gt hn_pos, (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
      have hsub_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        rw [hdiff_id]
        refine div_nonneg ?_ (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hlog_step (le_of_lt hn_pos)
        rw [mul_inv_cancel₀ (ne_of_gt hn_pos)] at hmul
        linarith
      have hsub_le : Real.log (n : ℝ) / (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
          Real.log (n : ℝ) / (n : ℝ) ^ 2 := by
        rw [hdiff_id]
        have hnum : Real.log (n : ℝ) - (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤
            Real.log (n : ℝ) := by linarith [mul_nonneg (le_of_lt hn_pos) hlog_inc]
        have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
        exact div_le_div₀ (by linarith) hnum (by positivity) hden
      rw [abs_mul, abs_of_nonneg hsub_nn]
      have hMn := hM_nat n (by omega)
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      have hpow_mul : (Real.log (n : ℝ)) ^ (-(B + 2)) * Real.log (n : ℝ) = ((Real.log (n : ℝ)) ^ (B + 1))⁻¹ := by
        conv_lhs => arg 2; rw [← Real.rpow_one (Real.log (n : ℝ))]
        rw [← Real.rpow_add hlogn_pos, ← Real.rpow_neg (le_of_lt hlogn_pos)]; congr 1; ring
      calc |mobiusPartial n| * (Real.log (n : ℝ) / (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
          ≤ (C₂ * (n : ℝ) * (Real.log (n : ℝ)) ^ (-(B + 2))) * (Real.log (n : ℝ) / (n : ℝ) ^ 2) :=
            mul_le_mul hMn hsub_le hsub_nn (by positivity)
        _ = C₂ * ((Real.log (n : ℝ)) ^ (-(B + 2)) * Real.log (n : ℝ)) / (n : ℝ) := by
            field_simp [ne_of_gt hn_pos]
        _ = C₂ * ((1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ (B + 1))) := by
            rw [hpow_mul]; field_simp [ne_of_gt hn_pos, ne_of_gt (Real.rpow_pos_of_pos hlogn_pos (B + 1))]
    rw [← Finset.mul_sum] at h1
    have htail := sum_inv_mul_log_rpow_tail (B := B + 1) (by linarith) (K₂ := K₂) hK₁
    simp only [add_sub_cancel_right] at htail
    calc |∑ n ∈ Finset.Ico K₁ K₂,
            mobiusPartial n * (Real.log (n : ℝ) / (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))|
        ≤ C₂ * ∑ n ∈ Finset.Icc K₁ K₂, (1 : ℝ) / ((n : ℝ) * (Real.log (n : ℝ)) ^ (B + 1)) := h1
      _ ≤ C₂ * ((2 ^ B / B) * (Real.log (K₁ : ℝ)) ^ (-B)) := mul_le_mul_of_nonneg_left htail hC₂_nn
      _ = C₂ * (2 ^ B / B) * (Real.log (K₁ : ℝ)) ^ (-B) := by ring
  change |mobiusPartial K₂ * (Real.log (K₂ : ℝ) / (K₂ : ℝ)) -
      mobiusPartial K₁ * (Real.log (K₁ : ℝ) / (K₁ : ℝ)) +
      ∑ n ∈ Finset.Ico K₁ K₂,
        mobiusPartial n * (Real.log (n : ℝ) / (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))| ≤ _
  have htri1 := abs_add_le
    (mobiusPartial K₂ * (Real.log (K₂ : ℝ) / (K₂ : ℝ)) - mobiusPartial K₁ * (Real.log (K₁ : ℝ) / (K₁ : ℝ)))
    (∑ n ∈ Finset.Ico K₁ K₂,
      mobiusPartial n * (Real.log (n : ℝ) / (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
  have htri2 := abs_sub (mobiusPartial K₂ * (Real.log (K₂ : ℝ) / (K₂ : ℝ)))
    (mobiusPartial K₁ * (Real.log (K₁ : ℝ) / (K₁ : ℝ)))
  linarith

/-- Exact divisor sum of Möbius: `∑ d ∈ k.divisors, μ(d) = if k = 1 then 1 else 0`. -/
private lemma sum_moebius_divisors_eq_ite_int (k : ℕ) :
    (∑ d ∈ k.divisors, ArithmeticFunction.moebius d) = if k = 1 then 1 else 0 := by
  have hμζ := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta k
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hμζ
  have hdiv : (∑ x ∈ k.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2)) =
      ∑ d ∈ k.divisors, ArithmeticFunction.moebius d := by
    have h1 : (∑ x ∈ k.divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2)) =
        ∑ x ∈ k.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 :=
      Finset.sum_congr rfl (fun x hx => by
        have hx2 : x.2 ≠ 0 := by
          intro h0
          exact (Nat.mem_divisorsAntidiagonal.mp hx).2 (by rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, h0, mul_zero])
        simp [ArithmeticFunction.zeta_apply, hx2])
    rw [h1, Nat.sum_divisorsAntidiagonal (f := fun d _ => ArithmeticFunction.moebius d)]
  rw [← hdiv, hμζ]

/-- Exact elementary identity `∑_{1 ≤ d ≤ K} μ(d) * ⌊K / d⌋ = 1` for every `K ≥ 1`. -/
private lemma mobius_div_floor_sum_eq_one {K : ℕ} (hK : 1 ≤ K) :
    (∑ d ∈ Finset.Icc 1 K, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((K / d : ℕ) : ℝ)) = 1 := by
  have h1 : (∑ k ∈ Finset.Icc 1 K, ∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = 1 := by
    have hinner : ∀ k ∈ Finset.Icc 1 K,
        (∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = if k = 1 then 1 else 0 := by
      intro k _
      have := sum_moebius_divisors_eq_ite_int k
      have hcast : (∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
          (((∑ d ∈ k.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ)) := by push_cast; rfl
      rw [hcast, this]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp [Finset.mem_Icc.mpr ⟨le_rfl, hK⟩]
  rw [← h1]
  have hswap :
      (∑ k ∈ Finset.Icc 1 K, ∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      ∑ d ∈ Finset.Icc 1 K, ∑ _m ∈ Finset.Icc 1 (K / d), ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨k, d⟩ _ => ⟨d, k / d⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, d⟩ h
      rcases Finset.mem_sigma.mp h with ⟨hk, hd⟩
      have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
      have hd_dvd : d ∣ k := (Nat.mem_divisors.mp hd).1
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hd_dvd
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le.trans hk_le⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · exact Nat.div_pos hd_le (by omega)
      · exact Nat.div_le_div_right hk_le
    · rintro ⟨k₁, d₁⟩ h₁ ⟨k₂, d₂⟩ h₂ heq
      have hd_eq : d₁ = d₂ := congrArg Sigma.fst heq
      have hm_eq : k₁ / d₁ = k₂ / d₂ := by
        simpa only [Sigma.mk.inj_iff, hd_eq, heq_eq_eq, true_and] using heq
      have h1' : d₁ ∣ k₁ ∧ k₁ ≠ 0 := Nat.mem_divisors.mp (Finset.mem_sigma.mp h₁).2
      have h2' : d₂ ∣ k₂ ∧ k₂ ≠ 0 := Nat.mem_divisors.mp (Finset.mem_sigma.mp h₂).2
      have hk_eq : k₁ = k₂ := by
        rw [← Nat.mul_div_cancel' h1'.1, ← Nat.mul_div_cancel' h2'.1, hm_eq, hd_eq]
      exact Sigma.ext hk_eq (heq_of_eq hd_eq)
    · rintro ⟨d, m⟩ h
      rcases Finset.mem_sigma.mp h with ⟨hd, hm⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_le : m ≤ K / d := (Finset.mem_Icc.mp hm).2
      have hdm_le : d * m ≤ K := (Nat.le_div_iff_mul_le (by omega)).mp hm_le |> fun h' => by linarith [mul_comm d m]
      refine ⟨⟨d * m, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hdm_le⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right d m, by positivity⟩⟩, ?_⟩
      ext
      · rfl
      · simp [Nat.mul_div_cancel_left m (by omega : 0 < d)]
    · intro _ _; rfl
  rw [hswap]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

/-- Exact elementary harmonic identity `∑_{1 ≤ d ≤ K} (μ(d) / d) * H_{⌊K / d⌋} = 1` for `K ≥ 1`. -/
private lemma mobius_harmonic_sum_eq_one {K : ℕ} (hK : 1 ≤ K) :
    (∑ d ∈ Finset.Icc 1 K, (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d)) = 1 := by
  have h1 : (∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * ∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = 1 := by
    have hinner : ∀ k ∈ Finset.Icc 1 K,
        (k : ℝ)⁻¹ * (∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) = if k = 1 then 1 else 0 := by
      intro k _
      have := sum_moebius_divisors_eq_ite_int k
      have hcast : (∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
          (((∑ d ∈ k.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ)) := by push_cast; rfl
      rw [hcast, this]; split_ifs with hk <;> simp [hk]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp [Finset.mem_Icc.mpr ⟨le_rfl, hK⟩]
  rw [← h1]
  have hrew : (∑ k ∈ Finset.Icc 1 K, (k : ℝ)⁻¹ * ∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      ∑ k ∈ Finset.Icc 1 K, ∑ d ∈ k.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (k : ℝ)⁻¹ :=
    Finset.sum_congr rfl (fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _))
  rw [hrew]
  unfold harmonicReal
  have hrew2 : (∑ d ∈ Finset.Icc 1 K, (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (K / d), (m : ℝ)⁻¹) =
      ∑ d ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 (K / d),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((d * m : ℕ) : ℝ)⁻¹ :=
    Finset.sum_congr rfl (fun d _ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Nat.cast_mul, mul_inv, div_eq_mul_inv, mul_assoc])
  rw [hrew2, Finset.sum_sigma', Finset.sum_sigma']
  refine (Finset.sum_bij (fun ⟨k, d⟩ _ => ⟨d, k / d⟩) ?_ ?_ ?_ ?_).symm
  · rintro ⟨k, d⟩ h
    rcases Finset.mem_sigma.mp h with ⟨hk, hd⟩
    have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hd_dvd : d ∣ k := (Nat.mem_divisors.mp hd).1
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hd_dvd
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le.trans hk_le⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le (by omega), Nat.div_le_div_right hk_le⟩⟩
  · rintro ⟨k₁, d₁⟩ h₁ ⟨k₂, d₂⟩ h₂ heq
    have hd_eq : d₁ = d₂ := congrArg Sigma.fst heq
    have hm_eq : k₁ / d₁ = k₂ / d₂ := by
      simpa only [Sigma.mk.inj_iff, hd_eq, heq_eq_eq, true_and] using heq
    have h1' : d₁ ∣ k₁ ∧ k₁ ≠ 0 := Nat.mem_divisors.mp (Finset.mem_sigma.mp h₁).2
    have h2' : d₂ ∣ k₂ ∧ k₂ ≠ 0 := Nat.mem_divisors.mp (Finset.mem_sigma.mp h₂).2
    have hk_eq : k₁ = k₂ := by
      rw [← Nat.mul_div_cancel' h1'.1, ← Nat.mul_div_cancel' h2'.1, hm_eq, hd_eq]
    exact Sigma.ext hk_eq (heq_of_eq hd_eq)
  · rintro ⟨d, m⟩ h
    rcases Finset.mem_sigma.mp h with ⟨hd, hm⟩
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : m ≤ K / d := (Finset.mem_Icc.mp hm).2
    have hdm_le : d * m ≤ K := (Nat.le_div_iff_mul_le (by omega)).mp hm_le |> fun h' => by linarith [mul_comm d m]
    refine ⟨⟨d * m, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hdm_le⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right d m, by positivity⟩⟩, ?_⟩
    ext
    · rfl
    · simp [Nat.mul_div_cancel_left m (by omega : 0 < d)]
  · rintro ⟨k, d⟩ h
    have hd_dvd : d ∣ k := (Nat.mem_divisors.mp (Finset.mem_sigma.mp h).2).1
    dsimp only
    rw [Nat.mul_div_cancel' hd_dvd]

/-- Elementary existence and `O(1/n)` rate of Euler's constant `γ ∈ [0, 1]` for `H_n - log n`. -/
private lemma harmonic_euler_gamma :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧
      ∀ n : ℕ, 1 ≤ n → |harmonicReal n - Real.log (n : ℝ) - γ| ≤ (n : ℝ)⁻¹ := by
  let a : ℕ → ℝ := fun n => harmonicReal (n + 1) - Real.log ((n + 1 : ℕ) : ℝ)
  have hstep : ∀ k : ℕ, 0 ≤ a k - a (k + 1) ∧
      a k - a (k + 1) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹ := by
    intro k
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff : a k - a (k + 1) =
        Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) - ((k + 2 : ℕ) : ℝ)⁻¹ := by
      dsimp only [a]; unfold harmonicReal
      have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Real.log_div (ne_of_gt hk2_pos) (ne_of_gt hk1_pos)]
      ring
    rw [hdiff]
    have hlo : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk2_pos)
      rw [Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk2_pos)] at h1
      rw [Real.log_div (ne_of_gt hk2_pos) (ne_of_gt hk1_pos)]
      have heq : 1 - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [ne_of_gt hk2_pos]; ring
      linarith
    have hhi : Real.log (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
      have heq : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [ne_of_gt hk1_pos]; ring
      linarith
    exact ⟨by linarith, by linarith⟩
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := by
    intro k
    have hH_ge : ∀ m : ℕ, Real.log ((m + 1 : ℕ) : ℝ) ≤ harmonicReal m := by
      intro m
      induction m with
      | zero => unfold harmonicReal; simp
      | succ r ih =>
        unfold harmonicReal at ih ⊢
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hr1 : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hr2 : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hstep' : Real.log ((r + 2 : ℕ) : ℝ) - Real.log ((r + 1 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ)⁻¹ := by
          rw [← Real.log_div (ne_of_gt hr2) (ne_of_gt hr1)]
          have h1 := Real.log_le_sub_one_of_pos (div_pos hr2 hr1)
          have heq : ((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) - 1 = ((r + 1 : ℕ) : ℝ)⁻¹ := by
            push_cast; field_simp [ne_of_gt hr1]; ring
          linarith
        linarith
    have h1 := hH_ge (k + 1)
    have h2 : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show k + 1 ≤ k + 2 by omega))
    dsimp only [a]; linarith
  have ha_anti : Antitone a := antitone_nat_of_succ_le (fun k => by linarith [(hstep k).1])
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨k, rfl⟩; exact ha_nonneg k⟩
  let γ : ℝ := ⨅ k : ℕ, a k
  have hγ_nn : 0 ≤ γ := le_ciInf ha_nonneg
  have hγ_le1 : γ ≤ 1 := by
    have h0 : γ ≤ a 0 := ciInf_le hbdd 0
    have ha0 : a 0 = 1 := by dsimp only [a]; unfold harmonicReal; simp
    linarith
  refine ⟨γ, hγ_nn, hγ_le1, fun n hn => ?_⟩
  have hγ_le : γ ≤ a (n - 1) := ciInf_le hbdd (n - 1)
  have hle_γ : a (n - 1) - (n : ℝ)⁻¹ ≤ γ := by
    refine le_ciInf (fun m => ?_)
    by_cases hmn : m ≤ n - 1
    · have := ha_anti hmn; linarith [show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity]
    · push Not at hmn
      have hdiff_le : ∀ r : ℕ, n - 1 ≤ r →
          a (n - 1) - a r ≤ ((n : ℝ)⁻¹ - ((r + 1 : ℕ) : ℝ)⁻¹) := by
        intro r hr
        induction r, hr using Nat.le_induction with
        | base =>
          have hsub : n - 1 + 1 = n := by omega
          rw [hsub]; simp
        | succ s hs ih =>
          have hst := (hstep s).2
          linarith
      have h1 := hdiff_le m (by omega)
      linarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)⁻¹ by positivity]
  have hsub : n - 1 + 1 = n := by omega
  have ha_eq : a (n - 1) = harmonicReal n - Real.log (n : ℝ) := by
    dsimp only [a]; rw [hsub]
  rw [← ha_eq, abs_le]
  constructor <;> linarith

/-- Helper for `mobius_m0_lim_zero`: upper-hyperbola (`D < d ≤ K`) error bound. -/
private lemma mobius_m0_hi_err {K D : ℕ} {C₄ : ℝ} (hC₄_nn : 0 ≤ C₄)
    (hM4 : ∀ y : ℝ, 2 ≤ y → ‖∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
      C₄ * y * (Real.log y) ^ (-(4 : ℝ)))
    (hlogK_100 : 100 ≤ Real.log (K : ℝ)) (hK_pos : (0 : ℝ) < (K : ℝ))
    (hD_def : D = Nat.floor ((K : ℝ) / (Real.log (K : ℝ)) ^ 2))
    (hD_ge4 : 4 ≤ D)
    (hlogD_ge : Real.log (K : ℝ) / 4 ≤ Real.log (D : ℝ)) :
    |∑ d ∈ Finset.Ioc D K, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((K / d : ℕ) : ℝ)| ≤
      768 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by
  let M_hi : ℕ := K / (D + 1)
  have hMhi_le : (M_hi : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 := by
    have hD1 : (K : ℝ) / (Real.log (K : ℝ)) ^ 2 < ((D + 1 : ℕ) : ℝ) := by
      rw [hD_def]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : ((M_hi : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self K (D + 1)
    have h2 : (M_hi : ℝ) * ((K : ℝ) / (Real.log (K : ℝ)) ^ 2) ≤ (K : ℝ) :=
      (mul_le_mul_of_nonneg_left (le_of_lt hD1) (Nat.cast_nonneg _)).trans h1
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 / (K : ℝ))
    have hcancel1 : (M_hi : ℝ) * ((K : ℝ) / (Real.log (K : ℝ)) ^ 2) * ((Real.log (K : ℝ)) ^ 2 / (K : ℝ)) = (M_hi : ℝ) := by
      field_simp [ne_of_gt hK_pos, (by positivity : (Real.log (K : ℝ)) ^ 2 ≠ 0)]
    have hcancel2 : (K : ℝ) * ((Real.log (K : ℝ)) ^ 2 / (K : ℝ)) = (Real.log (K : ℝ)) ^ 2 := by
      field_simp [ne_of_gt hK_pos]
    linarith
  have hhi_eq :
      (∑ d ∈ Finset.Ioc D K, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((K / d : ℕ) : ℝ)) =
      ∑ m ∈ Finset.Icc 1 M_hi, (mobiusPartial (K / m) - mobiusPartial D) := by
    have hinner : ∀ d ∈ Finset.Ioc D K,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((K / d : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc 1 M_hi, if d ≤ K / m then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 := by
      intro d hd
      have hd_gt : D + 1 ≤ d := (Finset.mem_Ioc.mp hd).1
      have hkd_le : K / d ≤ M_hi := Nat.div_le_div_left hd_gt (by omega)
      have hfilt : (Finset.Icc 1 M_hi).filter (fun m => d ≤ K / m) = Finset.Icc 1 (K / d) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hm1, _⟩, hdm⟩
          have hmd : d * m ≤ K := by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hdm; linarith [mul_comm d m]
          exact ⟨hm1, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith [mul_comm d m])⟩
        · rintro ⟨hm1, hmk⟩
          have hmd : m * d ≤ K := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hmk
          exact ⟨⟨hm1, hmk.trans hkd_le⟩, (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by linarith [mul_comm d m])⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : m ≤ M_hi := (Finset.mem_Icc.mp hm).2
    have hD_le_Km : D ≤ K / m := by
      have h1 : m * (D + 1) ≤ K := (Nat.le_div_iff_mul_le (by omega : 0 < D + 1)).mp hm_le
      have h2 : D * m ≤ K := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr h2
    have hKm_le_K : K / m ≤ K := Nat.div_le_self K m
    have hfilt : (Finset.Ioc D K).filter (fun d => d ≤ K / m) = Finset.Ioc D (K / m) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [← Finset.sum_filter, hfilt]
    unfold mobiusPartial
    have hsp : Finset.Icc 1 (K / m) = Finset.Icc 1 D ∪ Finset.Ioc D (K / m) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hdj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D (K / m)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsp, Finset.sum_union hdj, add_sub_cancel_left]
  rw [hhi_eq]
  have h1 : |∑ m ∈ Finset.Icc 1 M_hi, (mobiusPartial (K / m) - mobiusPartial D)| ≤
      ∑ m ∈ Finset.Icc 1 M_hi,
        (256 * C₄ * ((K : ℝ) / (m : ℝ)) / (Real.log (K : ℝ)) ^ 4 +
         256 * C₄ * (D : ℝ) / (Real.log (K : ℝ)) ^ 4) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : m ≤ M_hi := (Finset.mem_Icc.mp hm).2
    have hD_le_Km : D ≤ K / m := by
      have h1' : m * (D + 1) ≤ K := (Nat.le_div_iff_mul_le (by omega : 0 < D + 1)).mp hm_le
      exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by nlinarith)
    have hKm_ge4 : 4 ≤ K / m := hD_ge4.trans hD_le_Km
    have hlogKm_ge : Real.log (K : ℝ) / 4 ≤ Real.log ((K / m : ℕ) : ℝ) :=
      hlogD_ge.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hD_le_Km))
    have hinv4 : ∀ t : ℝ, Real.log (K : ℝ) / 4 ≤ Real.log t →
        (Real.log t) ^ (-(4 : ℝ)) ≤ 256 / (Real.log (K : ℝ)) ^ 4 := by
      intro t ht
      have hpos1 : 0 < Real.log (K : ℝ) / 4 := by linarith
      have hpos2 : 0 < Real.log t := lt_of_lt_of_le hpos1 ht
      rw [Real.rpow_neg (le_of_lt hpos2)]
      have hpow := Real.rpow_le_rpow (le_of_lt hpos1) ht (by norm_num : (0 : ℝ) ≤ 4)
      have hinv := (inv_le_inv₀ (Real.rpow_pos_of_pos hpos2 4) (Real.rpow_pos_of_pos hpos1 4)).mpr hpow
      have heq : ((Real.log (K : ℝ) / 4) ^ (4 : ℝ))⁻¹ = 256 / (Real.log (K : ℝ)) ^ 4 := by
        rw [Real.div_rpow (by linarith) (by norm_num), inv_div,
            show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        norm_num
      rwa [heq] at hinv
    have hMKm : |mobiusPartial (K / m)| ≤ 256 * C₄ * ((K : ℝ) / (m : ℝ)) / (Real.log (K : ℝ)) ^ 4 := by
      rw [mobiusPartial_abs_eq_norm]
      have hraw := hM4 ((K / m : ℕ) : ℝ) (by exact_mod_cast (show 2 ≤ K / m by omega))
      rw [Nat.floor_natCast] at hraw
      have hKm_le : ((K / m : ℕ) : ℝ) ≤ (K : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
        exact_mod_cast Nat.div_mul_le_self K m
      calc ‖∑ n ∈ Finset.Icc 1 (K / m), ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖
          ≤ C₄ * ((K / m : ℕ) : ℝ) * (Real.log ((K / m : ℕ) : ℝ)) ^ (-(4 : ℝ)) := hraw
        _ ≤ C₄ * ((K : ℝ) / (m : ℝ)) * (256 / (Real.log (K : ℝ)) ^ 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hKm_le hC₄_nn) (hinv4 _ hlogKm_ge)
              (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ = 256 * C₄ * ((K : ℝ) / (m : ℝ)) / (Real.log (K : ℝ)) ^ 4 := by ring
    have hMD : |mobiusPartial D| ≤ 256 * C₄ * (D : ℝ) / (Real.log (K : ℝ)) ^ 4 := by
      rw [mobiusPartial_abs_eq_norm]
      have hraw := hM4 (D : ℝ) (by exact_mod_cast (show 2 ≤ D by omega))
      rw [Nat.floor_natCast] at hraw
      calc ‖∑ n ∈ Finset.Icc 1 D, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖
          ≤ C₄ * (D : ℝ) * (Real.log (D : ℝ)) ^ (-(4 : ℝ)) := hraw
        _ ≤ C₄ * (D : ℝ) * (256 / (Real.log (K : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_left (hinv4 _ hlogD_ge) (by positivity)
        _ = 256 * C₄ * (D : ℝ) / (Real.log (K : ℝ)) ^ 4 := by ring
    exact (abs_sub _ _).trans (add_le_add hMKm hMD)
  have hsum_harm : (∑ m ∈ Finset.Icc 1 M_hi, (m : ℝ)⁻¹) ≤ 2 * (Real.log (K : ℝ)) ^ 2 := by
    by_cases hM0 : M_hi = 0
    · rw [hM0]; simp; positivity
    · have hMpos : 1 ≤ M_hi := Nat.pos_of_ne_zero hM0
      have h1' := ConcreteOmega27RE2Mobius.harmonic_sum_le_one_add_log hMpos
      have hlogM : Real.log (M_hi : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 :=
        (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hMpos)).trans (by linarith)
      have h1_le_sq : (1 : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 := by nlinarith
      linarith
  have hcard_M : ((Finset.Icc 1 M_hi).card : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact hMhi_le
  have hD_le_div : (D : ℝ) ≤ (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by
    rw [hD_def]; exact Nat.floor_le (div_nonneg (le_of_lt hK_pos) (sq_nonneg _))
  rw [Finset.sum_add_distrib] at h1
  have hS1 : (∑ m ∈ Finset.Icc 1 M_hi, 256 * C₄ * ((K : ℝ) / (m : ℝ)) / (Real.log (K : ℝ)) ^ 4) ≤
      512 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by
    have hrew : (∑ m ∈ Finset.Icc 1 M_hi, 256 * C₄ * ((K : ℝ) / (m : ℝ)) / (Real.log (K : ℝ)) ^ 4) =
        (256 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 4) * ∑ m ∈ Finset.Icc 1 M_hi, (m : ℝ)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
    rw [hrew]
    calc (256 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 4) * ∑ m ∈ Finset.Icc 1 M_hi, (m : ℝ)⁻¹
        ≤ (256 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 4) * (2 * (Real.log (K : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_harm (by positivity)
      _ = 512 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by
          field_simp [(by positivity : Real.log (K : ℝ) ≠ 0)]; ring
  have hS2 : (∑ _m ∈ Finset.Icc 1 M_hi, 256 * C₄ * (D : ℝ) / (Real.log (K : ℝ)) ^ 4) ≤
      256 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hsq_le : (Real.log (K : ℝ)) ^ 2 ≤ (Real.log (K : ℝ)) ^ 4 := by
      have h1' : (1 : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log (K : ℝ))]
    calc ((Finset.Icc 1 M_hi).card : ℝ) * (256 * C₄ * (D : ℝ) / (Real.log (K : ℝ)) ^ 4)
        ≤ (Real.log (K : ℝ)) ^ 2 * (256 * C₄ * ((K : ℝ) / (Real.log (K : ℝ)) ^ 2) / (Real.log (K : ℝ)) ^ 4) :=
          mul_le_mul hcard_M (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD_le_div (by positivity)) (by positivity))
            (by positivity) (by positivity)
      _ = 256 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 4 := by
          field_simp [(by positivity : Real.log (K : ℝ) ≠ 0)]
      _ ≤ 256 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_le
  have h768 : 512 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 2 + 256 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 2 =
      768 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by ring
  linarith

/-- Auxiliary limit lemma for `m₀`: from `MobiusPNTBound`, there are arbitrarily large `D`
with `|m0Sum D| ≤ ε`. Extracted to keep proof terms well under the heartbeat limit. -/
private lemma mobius_m0_lim_zero (hPNT : MobiusPNTBound) (N_min : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, N_min ≤ D ∧ |m0Sum (D : ℝ)| ≤ ε := by
  obtain ⟨C₄, hC₄_nn, hM4⟩ := hPNT 4
  let M_c : ℝ := 2 + 768 * C₄
  obtain ⟨L₀, _, hL0⟩ := exists_exp_neg_rpow_le_rpow_neg (c := (1 : ℝ) / 2) (α := 1)
    (by norm_num) zero_lt_one 4
  let L_req : ℝ := max (max L₀ 100) (max (2 * M_c / ε + 1) (2 * Real.log (max (N_min : ℝ) 4 + 2) + 10))
  let K : ℕ := Nat.ceil (Real.exp L_req) + 100
  have hLreq_100 : 100 ≤ L_req := (le_max_right L₀ 100).trans (le_max_left _ _)
  have hK_ge_exp : Real.exp L_req ≤ (K : ℝ) := by
    have := Nat.le_ceil (Real.exp L_req)
    dsimp only [K]; push_cast; linarith
  have hlogK_ge : L_req ≤ Real.log (K : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hK_ge_exp
    rwa [Real.log_exp] at this
  have hlogK_100 : 100 ≤ Real.log (K : ℝ) := hLreq_100.trans hlogK_ge
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have := Real.exp_pos L_req; linarith
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ Real.exp L_req := Real.one_le_exp (by linarith)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (K : ℝ))
  let D : ℕ := Nat.floor ((K : ℝ) / (Real.log (K : ℝ)) ^ 2)
  have hlogK_sq_le_sqrtK : (Real.log (K : ℝ)) ^ 2 ≤ Real.sqrt (K : ℝ) := by
    have h1 := hL0 (Real.log (K : ℝ)) (((le_max_left L₀ 100).trans (le_max_left _ _)).trans hlogK_ge)
    rw [Real.rpow_one, Real.exp_neg, Real.rpow_neg (by linarith)] at h1
    have h2 : (Real.log (K : ℝ)) ^ (4 : ℝ) ≤ Real.exp ((1 : ℝ) / 2 * Real.log (K : ℝ)) :=
      (inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) 4)).mp h1
    have h3 : Real.exp ((1 : ℝ) / 2 * Real.log (K : ℝ)) = Real.sqrt (K : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hK_pos, ← Real.sqrt_eq_rpow]
    have h4 : (Real.log (K : ℝ)) ^ 2 ≤ (Real.log (K : ℝ)) ^ (4 : ℝ) := by
      rw [← Real.rpow_natCast (Real.log (K : ℝ)) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have hK_div_ge_sqrt : Real.sqrt (K : ℝ) ≤ (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.sqrt (K : ℝ) * (Real.log (K : ℝ)) ^ 2
        ≤ Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) :=
          mul_le_mul_of_nonneg_left hlogK_sq_le_sqrtK (Real.sqrt_nonneg _)
      _ = (K : ℝ) := Real.mul_self_sqrt (le_of_lt hK_pos)
  have hsqrt_ge : max (N_min : ℝ) 4 + 2 ≤ Real.sqrt (K : ℝ) := by
    have h1 : Real.log (max (N_min : ℝ) 4 + 2) ≤ (Real.log (K : ℝ)) / 2 := by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogK_ge
      linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity)] at h2
    have h3 : Real.exp (Real.log (K : ℝ) / 2) = Real.sqrt (K : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_def_of_pos hK_pos, ← one_div, ← Real.sqrt_eq_rpow]
    rwa [h3] at h2
  have hD_ge_Nmin : N_min ≤ D := by
    have h1 : (N_min : ℝ) ≤ (D : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((K : ℝ) / (Real.log (K : ℝ)) ^ 2)
      have hm := le_max_left (N_min : ℝ) 4
      linarith
    exact_mod_cast h1
  have hD_ge4 : 4 ≤ D := by
    have h1 : (4 : ℝ) ≤ (D : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((K : ℝ) / (Real.log (K : ℝ)) ^ 2)
      have hm := le_max_right (N_min : ℝ) 4
      linarith
    exact_mod_cast h1
  have hD_le_K : D ≤ K := by
    have h1 : (D : ℝ) ≤ (K : ℝ) := by
      have hfl : (D : ℝ) ≤ (K : ℝ) / (Real.log (K : ℝ)) ^ 2 :=
        Nat.floor_le (div_nonneg (le_of_lt hK_pos) (sq_nonneg _))
      have hdiv : (K : ℝ) / (Real.log (K : ℝ)) ^ 2 ≤ (K : ℝ) :=
        div_le_self (le_of_lt hK_pos) (by nlinarith)
      linarith
    exact_mod_cast h1
  have hid := mobius_div_floor_sum_eq_one hK1
  have hsplit : Finset.Icc 1 K = Finset.Icc 1 D ∪ Finset.Ioc D K := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D K) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj] at hid
  have hlo_err : |(∑ d ∈ Finset.Icc 1 D, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((K / d : ℕ) : ℝ)) -
      (K : ℝ) * m0Sum (D : ℝ)| ≤ (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by
    unfold m0Sum; rw [Nat.floor_natCast, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 : |∑ d ∈ Finset.Icc 1 D, (((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((K / d : ℕ) : ℝ) -
          (K : ℝ) * (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)))| ≤
        ∑ _d ∈ Finset.Icc 1 D, (1 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun d hd => ?_))
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrew : ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((K / d : ℕ) : ℝ) -
          (K : ℝ) * (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) =
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (((K / d : ℕ) : ℝ) - (K : ℝ) / (d : ℝ)) := by ring
      rw [hrew, abs_mul]
      have hfl_err : |((K / d : ℕ) : ℝ) - (K : ℝ) / (d : ℝ)| ≤ 1 := by
        have hle : ((K / d : ℕ) : ℝ) ≤ (K : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self K d
        have hgt : (K : ℝ) / (d : ℝ) - 1 < ((K / d : ℕ) : ℝ) := by
          have hlt : K < (K / d + 1) * d := by
            have := Nat.div_add_mod K d
            have := Nat.mod_lt K (by omega : 0 < d)
            nlinarith
          have hlt' : (K : ℝ) < (((K / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
          have := (div_lt_iff₀ hd_pos).mpr hlt'
          linarith
        rw [abs_le]; constructor <;> linarith
      exact mul_le_one₀ (abs_moebius_le_one d) (abs_nonneg _) hfl_err
    have hcard : (∑ _d ∈ Finset.Icc 1 D, (1 : ℝ)) = (D : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    exact h1.trans (by rw [hcard]; exact Nat.floor_le (div_nonneg (le_of_lt hK_pos) (sq_nonneg _)))
  have hlogD_ge : Real.log (K : ℝ) / 4 ≤ Real.log (D : ℝ) := by
    have hD_half : Real.sqrt (K : ℝ) / 2 ≤ (D : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((K : ℝ) / (Real.log (K : ℝ)) ^ 2)
      have hsq6 : (6 : ℝ) ≤ Real.sqrt (K : ℝ) := by linarith [le_max_right (N_min : ℝ) 4]
      linarith
    have hlog_half : Real.log (Real.sqrt (K : ℝ) / 2) ≤ Real.log (D : ℝ) :=
      Real.log_le_log (by positivity) hD_half
    have hlog_sqrt : Real.log (Real.sqrt (K : ℝ)) = Real.log (K : ℝ) / 2 := by
      rw [Real.log_sqrt (le_of_lt hK_pos)]
    have hlog2_lt : Real.log 2 ≤ 1 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at this
    rw [Real.log_div (ne_of_gt (Real.sqrt_pos.mpr hK_pos)) (by norm_num), hlog_sqrt] at hlog_half
    linarith
  have hhi_err := mobius_m0_hi_err hC₄_nn hM4 hlogK_100 hK_pos rfl hD_ge4 hlogD_ge
  have hK_m0 : |(K : ℝ) * m0Sum (D : ℝ)| ≤ M_c * (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by
    have h1_le : (1 : ℝ) ≤ (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by linarith [hK_div_ge_sqrt, le_max_right (N_min : ℝ) 4]
    have hident : (K : ℝ) * m0Sum (D : ℝ) =
        1 - ((∑ d ∈ Finset.Icc 1 D, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((K / d : ℕ) : ℝ)) -
            (K : ℝ) * m0Sum (D : ℝ)) -
          (∑ d ∈ Finset.Ioc D K, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((K / d : ℕ) : ℝ)) := by linarith
    rw [hident]
    have htri1 := abs_sub (1 - ((∑ d ∈ Finset.Icc 1 D, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((K / d : ℕ) : ℝ)) -
        (K : ℝ) * m0Sum (D : ℝ)))
      (∑ d ∈ Finset.Ioc D K, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((K / d : ℕ) : ℝ))
    have htri2 := abs_sub (1 : ℝ) ((∑ d ∈ Finset.Icc 1 D, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((K / d : ℕ) : ℝ)) -
        (K : ℝ) * m0Sum (D : ℝ))
    rw [abs_one] at htri2
    have hrew : M_c * (K : ℝ) / (Real.log (K : ℝ)) ^ 2 =
        (K : ℝ) / (Real.log (K : ℝ)) ^ 2 + (K : ℝ) / (Real.log (K : ℝ)) ^ 2 +
          768 * C₄ * (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by dsimp only [M_c]; ring
    linarith
  rw [abs_mul, abs_of_pos hK_pos] at hK_m0
  have hm0_le : |m0Sum (D : ℝ)| ≤ M_c / (Real.log (K : ℝ)) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hK_m0 (le_of_lt hK_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hK_pos)] at hdiv
    have hrew : M_c * (K : ℝ) / (Real.log (K : ℝ)) ^ 2 / (K : ℝ) = M_c / (Real.log (K : ℝ)) ^ 2 := by
      field_simp [ne_of_gt hK_pos]
    rwa [hrew] at hdiv
  have hMc_eps : M_c / (Real.log (K : ℝ)) ^ 2 ≤ ε := by
    have hlog_ge_Mc : 2 * M_c / ε ≤ Real.log (K : ℝ) := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogK_ge; linarith
    have hsq : Real.log (K : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 := by nlinarith
    have hMc_pos : 0 < M_c := by dsimp only [M_c]; positivity
    calc M_c / (Real.log (K : ℝ)) ^ 2
        ≤ M_c / Real.log (K : ℝ) := div_le_div_of_nonneg_left (le_of_lt hMc_pos) (by linarith) hsq
      _ ≤ M_c / (2 * M_c / ε) :=
          div_le_div_of_nonneg_left (le_of_lt hMc_pos) (by positivity) hlog_ge_Mc
      _ = ε / 2 := by field_simp [ne_of_gt hMc_pos, ne_of_gt hε]
      _ ≤ ε := by linarith
  exact ⟨D, hD_ge_Nmin, hm0_le.trans hMc_eps⟩

/-- **Aquila Lemma 4.5(1) (`m₀(y)`):** derived 100% from `MobiusPNTBound` alone!
For every `B > 0`, there is `C ≥ 0` such that `|m0Sum y| ≤ C * (Real.log y) ^ (-B)` for all `y ≥ 2`. -/
theorem mobius_m0_bound (hPNT : MobiusPNTBound) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, 2 ≤ y → |m0Sum y| ≤ C * (Real.log y) ^ (-B) := by
  obtain ⟨C_tail, hCt_nn, hTail⟩ := m0Sum_sub_abs_le hPNT hB
  have hK4_bd : ∀ K₁ : ℕ, 4 ≤ K₁ → |m0Sum (K₁ : ℝ)| ≤ C_tail * (Real.log (K₁ : ℝ)) ^ (-B) := by
    intro K₁ hK₁
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨D, hDK₁, hDε⟩ := mobius_m0_lim_zero hPNT K₁ hε
    have ht := hTail K₁ D hK₁ hDK₁
    have htri : |m0Sum (K₁ : ℝ)| ≤ |m0Sum (D : ℝ) - m0Sum (K₁ : ℝ)| + |m0Sum (D : ℝ)| := by
      have h := abs_sub (m0Sum (D : ℝ)) (m0Sum (D : ℝ) - m0Sum (K₁ : ℝ))
      have heq : m0Sum (D : ℝ) - (m0Sum (D : ℝ) - m0Sum (K₁ : ℝ)) = m0Sum (K₁ : ℝ) := by ring
      rw [heq] at h; linarith
    linarith
  -- Step 3: Extend from integers `K₁ ≥ 4` to all real `y ≥ 2`!
  let C_final : ℝ := max (C_tail * 2 ^ B) ((1 + Real.log 4) * (Real.log 4) ^ B)
  refine ⟨C_final, le_trans (by positivity) (le_max_left _ _), fun y hy => ?_⟩
  by_cases hy4 : 4 ≤ y
  · let K₁ : ℕ := Nat.floor y
    have hK₁4 : 4 ≤ K₁ := Nat.le_floor hy4
    have hm0_eq : m0Sum y = m0Sum (K₁ : ℝ) := by unfold m0Sum; rw [Nat.floor_natCast]
    have hlog_half : Real.log y / 2 ≤ Real.log (K₁ : ℝ) := by
      have hy_sq : y ≤ (K₁ : ℝ) ^ 2 := by
        have hlt := Nat.lt_floor_add_one y
        have hK4r : (4 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁4
        nlinarith
      have h1 := Real.log_le_log (by linarith) hy_sq
      rw [Real.log_pow] at h1; norm_num at h1; linarith
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hpow_cmp : (Real.log (K₁ : ℝ)) ^ (-B) ≤ 2 ^ B * (Real.log y) ^ (-B) := by
      have hpos1 : 0 < Real.log y / 2 := by linarith
      have hpos2 : 0 < Real.log (K₁ : ℝ) := lt_of_lt_of_le hpos1 hlog_half
      rw [Real.rpow_neg (le_of_lt hpos2), Real.rpow_neg (le_of_lt hlogy_pos)]
      have hinv := (inv_le_inv₀ (Real.rpow_pos_of_pos hpos2 B) (Real.rpow_pos_of_pos hpos1 B)).mpr
        (Real.rpow_le_rpow (le_of_lt hpos1) hlog_half (le_of_lt hB))
      have heq : ((Real.log y / 2) ^ B)⁻¹ = 2 ^ B * ((Real.log y) ^ B)⁻¹ := by
        rw [Real.div_rpow (le_of_lt hlogy_pos) (by norm_num), inv_div, div_eq_mul_inv]
      rwa [heq] at hinv
    rw [hm0_eq]
    calc |m0Sum (K₁ : ℝ)|
        ≤ C_tail * (Real.log (K₁ : ℝ)) ^ (-B) := hK4_bd K₁ hK₁4
      _ ≤ C_tail * (2 ^ B * (Real.log y) ^ (-B)) := mul_le_mul_of_nonneg_left hpow_cmp hCt_nn
      _ = (C_tail * 2 ^ B) * (Real.log y) ^ (-B) := by ring
      _ ≤ C_final * (Real.log y) ^ (-B) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hlogy_pos) _)
  · push Not at hy4
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog_le : Real.log y ≤ Real.log 4 := Real.log_le_log (by linarith) (le_of_lt hy4)
    have h1 : 1 ≤ (Real.log 4) ^ B * (Real.log y) ^ (-B) := by
      rw [Real.rpow_neg (le_of_lt hlogy_pos), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlogy_pos B)]
      exact Real.rpow_le_rpow (le_of_lt hlogy_pos) hlog_le (le_of_lt hB)
    calc |m0Sum y|
        ≤ 1 + Real.log y := m0Sum_abs_le (by linarith)
      _ ≤ 1 + Real.log 4 := by linarith
      _ ≤ (1 + Real.log 4) * ((Real.log 4) ^ B * (Real.log y) ^ (-B)) :=
          le_mul_of_one_le_right (by linarith) h1
      _ = ((1 + Real.log 4) * (Real.log 4) ^ B) * (Real.log y) ^ (-B) := by ring
      _ ≤ C_final * (Real.log y) ^ (-B) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hlogy_pos) _)

/-- Helper 1 for `mobius_m1_lim_neg_one`: lower-hyperbola (`d ≤ D`) error bound. -/
private lemma mobius_m1_lo_err {K D : ℕ} {γ : ℝ}
    (hγ : ∀ n : ℕ, 1 ≤ n → |harmonicReal n - Real.log (n : ℝ) - γ| ≤ (n : ℝ)⁻¹)
    (hlogK_100 : 100 ≤ Real.log (K : ℝ)) (hK_pos : (0 : ℝ) < (K : ℝ))
    (hD_def : D = Nat.floor ((K : ℝ) / (Real.log (K : ℝ)) ^ 2))
    (hD_le_K : D ≤ K) :
    |(∑ d ∈ Finset.Icc 1 D, (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d)) -
      ((Real.log (K : ℝ) + γ) * m0Sum (D : ℝ) - m1Sum (D : ℝ))| ≤
      4 / (Real.log (K : ℝ)) ^ 2 := by
  have hmain_rew :
      (Real.log (K : ℝ) + γ) * m0Sum (D : ℝ) - m1Sum (D : ℝ) =
      ∑ d ∈ Finset.Icc 1 D, (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) *
        (Real.log ((K : ℝ) / (d : ℝ)) + γ) := by
    unfold m0Sum m1Sum
    rw [Nat.floor_natCast, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
    rw [Real.log_div (ne_of_gt hK_pos) (ne_of_gt hd_pos)]; ring
  rw [hmain_rew, ← Finset.sum_sub_distrib]
  have hD_le_div : (D : ℝ) ≤ (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by
    rw [hD_def]; exact Nat.floor_le (div_nonneg (le_of_lt hK_pos) (sq_nonneg _))
  have h1 : |∑ d ∈ Finset.Icc 1 D,
        ((((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d) -
          (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * (Real.log ((K : ℝ) / (d : ℝ)) + γ))| ≤
      ∑ _d ∈ Finset.Icc 1 D, (4 / (K : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun d hd => ?_))
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_leD : d ≤ D := (Finset.mem_Icc.mp hd).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKd_ge2 : (2 : ℝ) ≤ (K : ℝ) / (d : ℝ) := by
      have hd_le_div : (d : ℝ) ≤ (K : ℝ) / (Real.log (K : ℝ)) ^ 2 :=
        (Nat.cast_le.mpr hd_leD).trans hD_le_div
      rw [le_div_iff₀ hd_pos]
      have hmul := mul_le_mul_of_nonneg_left hd_le_div (by norm_num : (0 : ℝ) ≤ 2)
      have h2le : 2 / (Real.log (K : ℝ)) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2le (le_of_lt hK_pos)
      have heq_mul : 2 * ((K : ℝ) / (Real.log (K : ℝ)) ^ 2) = (K : ℝ) * (2 / (Real.log (K : ℝ)) ^ 2) := by ring
      linarith
    have hKd_nat1 : 1 ≤ K / d := Nat.div_pos (hd_leD.trans hD_le_K) (by omega)
    have hKd_half : (K : ℝ) / (2 * (d : ℝ)) ≤ ((K / d : ℕ) : ℝ) := by
      have hlt : (K : ℝ) / (d : ℝ) - 1 < ((K / d : ℕ) : ℝ) := by
        have h1' : K < (K / d + 1) * d := by
          have := Nat.div_add_mod K d; have := Nat.mod_lt K (by omega : 0 < d); nlinarith
        have h2' : (K : ℝ) < (((K / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h1'
        linarith [(div_lt_iff₀ hd_pos).mpr h2']
      have hhalf : (K : ℝ) / (2 * (d : ℝ)) = (K : ℝ) / (d : ℝ) / 2 := by ring
      linarith
    have herr_H : |harmonicReal (K / d) - Real.log ((K / d : ℕ) : ℝ) - γ| ≤ 2 * (d : ℝ) / (K : ℝ) := by
      have h1' := hγ (K / d) hKd_nat1
      have h2' : (((K / d : ℕ) : ℝ))⁻¹ ≤ 2 * (d : ℝ) / (K : ℝ) := by
        have hinv := (inv_le_inv₀ (Nat.cast_pos.mpr (by omega)) (by positivity : (0 : ℝ) < (K : ℝ) / (2 * (d : ℝ)))).mpr hKd_half
        rwa [inv_div] at hinv
      exact h1'.trans h2'
    have herr_log : |Real.log ((K : ℝ) / (d : ℝ)) - Real.log ((K / d : ℕ) : ℝ)| ≤ 2 * (d : ℝ) / (K : ℝ) := by
      have hle : ((K / d : ℕ) : ℝ) ≤ (K : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self K d
      have hlt : (K : ℝ) / (d : ℝ) - ((K / d : ℕ) : ℝ) ≤ 1 := by
        have h1' : K < (K / d + 1) * d := by
          have := Nat.div_add_mod K d; have := Nat.mod_lt K (by omega : 0 < d); nlinarith
        have h2' : (K : ℝ) < (((K / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h1'
        linarith [(div_lt_iff₀ hd_pos).mpr h2']
      have hpos_kd : (0 : ℝ) < ((K / d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnn : 0 ≤ Real.log ((K : ℝ) / (d : ℝ)) - Real.log ((K / d : ℕ) : ℝ) := by
        linarith [Real.log_le_log hpos_kd hle]
      rw [abs_of_nonneg hnn, ← Real.log_div (by positivity) (ne_of_gt hpos_kd)]
      have hlog1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (K : ℝ) / (d : ℝ)) hpos_kd)
      have hsub_le : (K : ℝ) / (d : ℝ) / ((K / d : ℕ) : ℝ) - 1 ≤ (((K / d : ℕ) : ℝ))⁻¹ := by
        rw [div_sub_one (ne_of_gt hpos_kd), ← one_div]
        exact div_le_div_of_nonneg_right hlt (le_of_lt hpos_kd)
      have hinv2 : (((K / d : ℕ) : ℝ))⁻¹ ≤ 2 * (d : ℝ) / (K : ℝ) := by
        have hinv := (inv_le_inv₀ hpos_kd (by positivity : (0 : ℝ) < (K : ℝ) / (2 * (d : ℝ)))).mpr hKd_half
        rwa [inv_div] at hinv
      linarith
    have hrew : (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d) -
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * (Real.log ((K : ℝ) / (d : ℝ)) + γ) =
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) *
          ((harmonicReal (K / d) - Real.log ((K / d : ℕ) : ℝ) - γ) -
           (Real.log ((K : ℝ) / (d : ℝ)) - Real.log ((K / d : ℕ) : ℝ))) := by ring
    rw [hrew, abs_mul, abs_div, abs_of_pos hd_pos]
    have hdiff_le : |(harmonicReal (K / d) - Real.log ((K / d : ℕ) : ℝ) - γ) -
        (Real.log ((K : ℝ) / (d : ℝ)) - Real.log ((K / d : ℕ) : ℝ))| ≤ 4 * (d : ℝ) / (K : ℝ) := by
      have htri := abs_sub (harmonicReal (K / d) - Real.log ((K / d : ℕ) : ℝ) - γ)
        (Real.log ((K : ℝ) / (d : ℝ)) - Real.log ((K / d : ℕ) : ℝ))
      have h4 : 2 * (d : ℝ) / (K : ℝ) + 2 * (d : ℝ) / (K : ℝ) = 4 * (d : ℝ) / (K : ℝ) := by ring
      linarith
    calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| / (d : ℝ) *
          |(harmonicReal (K / d) - Real.log ((K / d : ℕ) : ℝ) - γ) -
           (Real.log ((K : ℝ) / (d : ℝ)) - Real.log ((K / d : ℕ) : ℝ))|
        ≤ (1 / (d : ℝ)) * (4 * (d : ℝ) / (K : ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one d) (le_of_lt hd_pos))
            hdiff_le (abs_nonneg _) (by positivity)
      _ = 4 / (K : ℝ) := by field_simp [ne_of_gt hd_pos, ne_of_gt hK_pos]
  have hcard : (∑ _d ∈ Finset.Icc 1 D, (4 / (K : ℝ))) = (D : ℝ) * (4 / (K : ℝ)) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  calc |∑ d ∈ Finset.Icc 1 D,
          ((((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d) -
            (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * (Real.log ((K : ℝ) / (d : ℝ)) + γ))|
      ≤ (D : ℝ) * (4 / (K : ℝ)) := h1.trans (le_of_eq hcard)
    _ ≤ ((K : ℝ) / (Real.log (K : ℝ)) ^ 2) * (4 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_right hD_le_div (by positivity)
    _ = 4 / (Real.log (K : ℝ)) ^ 2 := by field_simp [ne_of_gt hK_pos]

/-- Helper 2 for `mobius_m1_lim_neg_one`: upper-hyperbola (`D < d ≤ K`) error bound. -/
private lemma mobius_m1_hi_err {K D : ℕ} {C₀ : ℝ} (hC₀_nn : 0 ≤ C₀)
    (hm0_3 : ∀ y : ℝ, 2 ≤ y → |m0Sum y| ≤ C₀ * (Real.log y) ^ (-(3 : ℝ)))
    (hlogK_100 : 100 ≤ Real.log (K : ℝ)) (hK_pos : (0 : ℝ) < (K : ℝ))
    (hD_def : D = Nat.floor ((K : ℝ) / (Real.log (K : ℝ)) ^ 2))
    (hD_ge4 : 4 ≤ D)
    (hlogD_ge : Real.log (K : ℝ) / 4 ≤ Real.log (D : ℝ)) :
    |∑ d ∈ Finset.Ioc D K, (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d)| ≤
      256 * C₀ / Real.log (K : ℝ) := by
  let M_hi : ℕ := K / (D + 1)
  have hMhi_le : (M_hi : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 := by
    have hD1 : (K : ℝ) / (Real.log (K : ℝ)) ^ 2 < ((D + 1 : ℕ) : ℝ) := by
      rw [hD_def]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : ((M_hi : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self K (D + 1)
    have h2 : (M_hi : ℝ) * ((K : ℝ) / (Real.log (K : ℝ)) ^ 2) ≤ (K : ℝ) :=
      (mul_le_mul_of_nonneg_left (le_of_lt hD1) (Nat.cast_nonneg _)).trans h1
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 / (K : ℝ))
    have hcancel1 : (M_hi : ℝ) * ((K : ℝ) / (Real.log (K : ℝ)) ^ 2) * ((Real.log (K : ℝ)) ^ 2 / (K : ℝ)) = (M_hi : ℝ) := by
      field_simp [ne_of_gt hK_pos, (by positivity : (Real.log (K : ℝ)) ^ 2 ≠ 0)]
    have hcancel2 : (K : ℝ) * ((Real.log (K : ℝ)) ^ 2 / (K : ℝ)) = (Real.log (K : ℝ)) ^ 2 := by
      field_simp [ne_of_gt hK_pos]
    linarith
  have hhi_eq :
      (∑ d ∈ Finset.Ioc D K, (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d)) =
      ∑ m ∈ Finset.Icc 1 M_hi, (m : ℝ)⁻¹ * (m0Sum ((K / m : ℕ) : ℝ) - m0Sum (D : ℝ)) := by
    have hinner : ∀ d ∈ Finset.Ioc D K,
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d) =
        ∑ m ∈ Finset.Icc 1 M_hi,
          if d ≤ K / m then (m : ℝ)⁻¹ * (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) else 0 := by
      intro d hd
      have hd_gt : D + 1 ≤ d := (Finset.mem_Ioc.mp hd).1
      have hkd_le : K / d ≤ M_hi := Nat.div_le_div_left hd_gt (by omega)
      have hfilt : (Finset.Icc 1 M_hi).filter (fun m => d ≤ K / m) = Finset.Icc 1 (K / d) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hm1, _⟩, hdm⟩
          have hmd : d * m ≤ K := by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hdm; linarith [mul_comm d m]
          exact ⟨hm1, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith [mul_comm d m])⟩
        · rintro ⟨hm1, hmk⟩
          have hmd : m * d ≤ K := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hmk
          exact ⟨⟨hm1, hmk.trans hkd_le⟩, (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by linarith [mul_comm d m])⟩
      rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, mul_comm]; rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : m ≤ M_hi := (Finset.mem_Icc.mp hm).2
    have hD_le_Km : D ≤ K / m := by
      have h1' : m * (D + 1) ≤ K := (Nat.le_div_iff_mul_le (by omega : 0 < D + 1)).mp hm_le
      exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by nlinarith)
    have hKm_le_K : K / m ≤ K := Nat.div_le_self K m
    have hfilt : (Finset.Ioc D K).filter (fun d => d ≤ K / m) = Finset.Ioc D (K / m) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum]
    congr 1
    unfold m0Sum
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hsp : Finset.Icc 1 (K / m) = Finset.Icc 1 D ∪ Finset.Ioc D (K / m) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hdj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D (K / m)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsp, Finset.sum_union hdj, add_sub_cancel_left]
  have hinv3 : ∀ t : ℝ, Real.log (K : ℝ) / 4 ≤ Real.log t →
      (Real.log t) ^ (-(3 : ℝ)) ≤ 64 / (Real.log (K : ℝ)) ^ 3 := by
    intro t ht
    have hpos1 : 0 < Real.log (K : ℝ) / 4 := by linarith
    have hpos2 : 0 < Real.log t := lt_of_lt_of_le hpos1 ht
    rw [Real.rpow_neg (le_of_lt hpos2)]
    have hpow := Real.rpow_le_rpow (le_of_lt hpos1) ht (by norm_num : (0 : ℝ) ≤ 3)
    have hinv := (inv_le_inv₀ (Real.rpow_pos_of_pos hpos2 3) (Real.rpow_pos_of_pos hpos1 3)).mpr hpow
    have heq : ((Real.log (K : ℝ) / 4) ^ (3 : ℝ))⁻¹ = 64 / (Real.log (K : ℝ)) ^ 3 := by
      rw [Real.div_rpow (by linarith) (by norm_num), inv_div,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    rwa [heq] at hinv
  have hm0D_bd : |m0Sum (D : ℝ)| ≤ 64 * C₀ / (Real.log (K : ℝ)) ^ 3 := by
    have h1 := hm0_3 (D : ℝ) (by exact_mod_cast (show 2 ≤ D by omega))
    calc |m0Sum (D : ℝ)|
        ≤ C₀ * (Real.log (D : ℝ)) ^ (-(3 : ℝ)) := h1
      _ ≤ C₀ * (64 / (Real.log (K : ℝ)) ^ 3) := mul_le_mul_of_nonneg_left (hinv3 _ hlogD_ge) hC₀_nn
      _ = 64 * C₀ / (Real.log (K : ℝ)) ^ 3 := by ring
  rw [hhi_eq]
  have h1 : |∑ m ∈ Finset.Icc 1 M_hi, (m : ℝ)⁻¹ * (m0Sum ((K / m : ℕ) : ℝ) - m0Sum (D : ℝ))| ≤
      (128 * C₀ / (Real.log (K : ℝ)) ^ 3) * ∑ m ∈ Finset.Icc 1 M_hi, (m : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : m ≤ M_hi := (Finset.mem_Icc.mp hm).2
    have hD_le_Km : D ≤ K / m := by
      have h1' : m * (D + 1) ≤ K := (Nat.le_div_iff_mul_le (by omega : 0 < D + 1)).mp hm_le
      exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by nlinarith)
    have hlogKm_ge : Real.log (K : ℝ) / 4 ≤ Real.log ((K / m : ℕ) : ℝ) :=
      hlogD_ge.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hD_le_Km))
    have hm0Km : |m0Sum ((K / m : ℕ) : ℝ)| ≤ 64 * C₀ / (Real.log (K : ℝ)) ^ 3 := by
      have hraw := hm0_3 ((K / m : ℕ) : ℝ) (by exact_mod_cast (show 2 ≤ K / m by omega))
      calc |m0Sum ((K / m : ℕ) : ℝ)|
          ≤ C₀ * (Real.log ((K / m : ℕ) : ℝ)) ^ (-(3 : ℝ)) := hraw
        _ ≤ C₀ * (64 / (Real.log (K : ℝ)) ^ 3) := mul_le_mul_of_nonneg_left (hinv3 _ hlogKm_ge) hC₀_nn
        _ = 64 * C₀ / (Real.log (K : ℝ)) ^ 3 := by ring
    rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), mul_comm ((m : ℝ)⁻¹)]
    have h128 : 64 * C₀ / (Real.log (K : ℝ)) ^ 3 + 64 * C₀ / (Real.log (K : ℝ)) ^ 3 =
        128 * C₀ / (Real.log (K : ℝ)) ^ 3 := by ring
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (by positivity)
  have hsum_harm : (∑ m ∈ Finset.Icc 1 M_hi, (m : ℝ)⁻¹) ≤ 2 * (Real.log (K : ℝ)) ^ 2 := by
    by_cases hM0 : M_hi = 0
    · rw [hM0]; simp; positivity
    · have hMpos : 1 ≤ M_hi := Nat.pos_of_ne_zero hM0
      have h' := ConcreteOmega27RE2Mobius.harmonic_sum_le_one_add_log hMpos
      have hlogM : Real.log (M_hi : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 :=
        (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hMpos)).trans (by linarith)
      have h1_le_sq : (1 : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 := by nlinarith
      linarith
  calc |∑ m ∈ Finset.Icc 1 M_hi, (m : ℝ)⁻¹ * (m0Sum ((K / m : ℕ) : ℝ) - m0Sum (D : ℝ))|
      ≤ (128 * C₀ / (Real.log (K : ℝ)) ^ 3) * (2 * (Real.log (K : ℝ)) ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left hsum_harm (by positivity))
    _ = 256 * C₀ / Real.log (K : ℝ) := by field_simp [(by linarith : Real.log (K : ℝ) ≠ 0)]; ring

/-- Auxiliary limit lemma for `m₁`: from `MobiusPNTBound`, there are arbitrarily large `D`
with `|m1Sum D + 1| ≤ ε`. Extracted to keep proof terms well under the heartbeat limit. -/
private lemma mobius_m1_lim_neg_one (hPNT : MobiusPNTBound) (N_min : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, N_min ≤ D ∧ |m1Sum (D : ℝ) + 1| ≤ ε := by
  obtain ⟨C₀, hC₀_nn, hm0_3⟩ := mobius_m0_bound hPNT (B := 3) (by norm_num)
  obtain ⟨γ, hγ_nn, hγ_le1, hγ⟩ := harmonic_euler_gamma
  let M_c : ℝ := 4 + 128 * C₀ + 256 * C₀
  obtain ⟨L₀, _, hL0⟩ := exists_exp_neg_rpow_le_rpow_neg (c := (1 : ℝ) / 2) (α := 1)
    (by norm_num) zero_lt_one 4
  let L_req : ℝ := max (max L₀ 100) (max (2 * M_c / ε + 1) (2 * Real.log (max (N_min : ℝ) 4 + 2) + 10))
  let K : ℕ := Nat.ceil (Real.exp L_req) + 100
  have hLreq_100 : 100 ≤ L_req := (le_max_right L₀ 100).trans (le_max_left _ _)
  have hK_ge_exp : Real.exp L_req ≤ (K : ℝ) := by
    have := Nat.le_ceil (Real.exp L_req); dsimp only [K]; push_cast; linarith
  have hlogK_ge : L_req ≤ Real.log (K : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hK_ge_exp; rwa [Real.log_exp] at this
  have hlogK_100 : 100 ≤ Real.log (K : ℝ) := hLreq_100.trans hlogK_ge
  have hK_pos : (0 : ℝ) < (K : ℝ) := by have := Real.exp_pos L_req; linarith
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ Real.exp L_req := Real.one_le_exp (by linarith)
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (K : ℝ))
  let D : ℕ := Nat.floor ((K : ℝ) / (Real.log (K : ℝ)) ^ 2)
  have hlogK_sq_le_sqrtK : (Real.log (K : ℝ)) ^ 2 ≤ Real.sqrt (K : ℝ) := by
    have h1 := hL0 (Real.log (K : ℝ)) (((le_max_left L₀ 100).trans (le_max_left _ _)).trans hlogK_ge)
    rw [Real.rpow_one, Real.exp_neg, Real.rpow_neg (by linarith)] at h1
    have h2 : (Real.log (K : ℝ)) ^ (4 : ℝ) ≤ Real.exp ((1 : ℝ) / 2 * Real.log (K : ℝ)) :=
      (inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) 4)).mp h1
    have h3 : Real.exp ((1 : ℝ) / 2 * Real.log (K : ℝ)) = Real.sqrt (K : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hK_pos, ← Real.sqrt_eq_rpow]
    have h4 : (Real.log (K : ℝ)) ^ 2 ≤ (Real.log (K : ℝ)) ^ (4 : ℝ) := by
      rw [← Real.rpow_natCast (Real.log (K : ℝ)) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have hK_div_ge_sqrt : Real.sqrt (K : ℝ) ≤ (K : ℝ) / (Real.log (K : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.sqrt (K : ℝ) * (Real.log (K : ℝ)) ^ 2
        ≤ Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) :=
          mul_le_mul_of_nonneg_left hlogK_sq_le_sqrtK (Real.sqrt_nonneg _)
      _ = (K : ℝ) := Real.mul_self_sqrt (le_of_lt hK_pos)
  have hsqrt_ge : max (N_min : ℝ) 4 + 2 ≤ Real.sqrt (K : ℝ) := by
    have h1 : Real.log (max (N_min : ℝ) 4 + 2) ≤ (Real.log (K : ℝ)) / 2 := by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogK_ge; linarith
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log (by positivity)] at h2
    have h3 : Real.exp (Real.log (K : ℝ) / 2) = Real.sqrt (K : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_def_of_pos hK_pos, ← one_div, ← Real.sqrt_eq_rpow]
    rwa [h3] at h2
  have hD_ge_Nmin : N_min ≤ D := by
    have h1 : (N_min : ℝ) ≤ (D : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((K : ℝ) / (Real.log (K : ℝ)) ^ 2)
      linarith [le_max_left (N_min : ℝ) 4]
    exact_mod_cast h1
  have hD_ge4 : 4 ≤ D := by
    have h1 : (4 : ℝ) ≤ (D : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((K : ℝ) / (Real.log (K : ℝ)) ^ 2)
      linarith [le_max_right (N_min : ℝ) 4]
    exact_mod_cast h1
  have hD_le_K : D ≤ K := by
    have h1 : (D : ℝ) ≤ (K : ℝ) := by
      have hfl : (D : ℝ) ≤ (K : ℝ) / (Real.log (K : ℝ)) ^ 2 :=
        Nat.floor_le (div_nonneg (le_of_lt hK_pos) (sq_nonneg _))
      have hdiv : (K : ℝ) / (Real.log (K : ℝ)) ^ 2 ≤ (K : ℝ) :=
        div_le_self (le_of_lt hK_pos) (by nlinarith)
      linarith
    exact_mod_cast h1
  have hlogD_ge : Real.log (K : ℝ) / 4 ≤ Real.log (D : ℝ) := by
    have hD_half : Real.sqrt (K : ℝ) / 2 ≤ (D : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((K : ℝ) / (Real.log (K : ℝ)) ^ 2)
      have hsq6 : (6 : ℝ) ≤ Real.sqrt (K : ℝ) := by linarith [le_max_right (N_min : ℝ) 4]
      linarith
    have hlog_half := Real.log_le_log (by positivity) hD_half
    have hlog2_lt : Real.log 2 ≤ 1 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have := Real.log_le_log (by norm_num) h1; rwa [Real.log_exp] at this
    rw [Real.log_div (ne_of_gt (Real.sqrt_pos.mpr hK_pos)) (by norm_num), Real.log_sqrt (le_of_lt hK_pos)] at hlog_half
    linarith
  have hid := mobius_harmonic_sum_eq_one hK1
  have hsplit : Finset.Icc 1 K = Finset.Icc 1 D ∪ Finset.Ioc D K := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D K) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj] at hid
  have hlo_err := mobius_m1_lo_err hγ hlogK_100 hK_pos rfl hD_le_K
  have hhi_err := mobius_m1_hi_err hC₀_nn hm0_3 hlogK_100 hK_pos rfl hD_ge4 hlogD_ge
  have hterm_m0 : |(Real.log (K : ℝ) + γ) * m0Sum (D : ℝ)| ≤ 128 * C₀ / (Real.log (K : ℝ)) ^ 2 := by
    have hinv3 : (Real.log (D : ℝ)) ^ (-(3 : ℝ)) ≤ 64 / (Real.log (K : ℝ)) ^ 3 := by
      have hpos1 : 0 < Real.log (K : ℝ) / 4 := by linarith
      have hpos2 : 0 < Real.log (D : ℝ) := lt_of_lt_of_le hpos1 hlogD_ge
      rw [Real.rpow_neg (le_of_lt hpos2)]
      have hpow := Real.rpow_le_rpow (le_of_lt hpos1) hlogD_ge (by norm_num : (0 : ℝ) ≤ 3)
      have hinv := (inv_le_inv₀ (Real.rpow_pos_of_pos hpos2 3) (Real.rpow_pos_of_pos hpos1 3)).mpr hpow
      have heq : ((Real.log (K : ℝ) / 4) ^ (3 : ℝ))⁻¹ = 64 / (Real.log (K : ℝ)) ^ 3 := by
        rw [Real.div_rpow (by linarith) (by norm_num), inv_div,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        norm_num
      rwa [heq] at hinv
    have hm0D_bd : |m0Sum (D : ℝ)| ≤ 64 * C₀ / (Real.log (K : ℝ)) ^ 3 := by
      have h1 := hm0_3 (D : ℝ) (by exact_mod_cast (show 2 ≤ D by omega))
      calc |m0Sum (D : ℝ)|
          ≤ C₀ * (Real.log (D : ℝ)) ^ (-(3 : ℝ)) := h1
        _ ≤ C₀ * (64 / (Real.log (K : ℝ)) ^ 3) := mul_le_mul_of_nonneg_left hinv3 hC₀_nn
        _ = 64 * C₀ / (Real.log (K : ℝ)) ^ 3 := by ring
    rw [abs_mul, abs_of_pos (by linarith)]
    calc (Real.log (K : ℝ) + γ) * |m0Sum (D : ℝ)|
        ≤ (2 * Real.log (K : ℝ)) * (64 * C₀ / (Real.log (K : ℝ)) ^ 3) :=
          mul_le_mul (by linarith) hm0D_bd (abs_nonneg _) (by positivity)
      _ = 128 * C₀ / (Real.log (K : ℝ)) ^ 2 := by field_simp [(by linarith : Real.log (K : ℝ) ≠ 0)]; ring
  have hm1_bd : |m1Sum (D : ℝ) + 1| ≤ M_c / Real.log (K : ℝ) := by
    have hident : m1Sum (D : ℝ) + 1 =
        ((∑ d ∈ Finset.Icc 1 D, (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d)) -
          ((Real.log (K : ℝ) + γ) * m0Sum (D : ℝ) - m1Sum (D : ℝ))) +
        (Real.log (K : ℝ) + γ) * m0Sum (D : ℝ) +
        (∑ d ∈ Finset.Ioc D K, (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d)) := by
      linarith
    rw [hident]
    have htri1 := abs_add_le
      (((∑ d ∈ Finset.Icc 1 D, (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d)) -
          ((Real.log (K : ℝ) + γ) * m0Sum (D : ℝ) - m1Sum (D : ℝ))) +
        (Real.log (K : ℝ) + γ) * m0Sum (D : ℝ))
      (∑ d ∈ Finset.Ioc D K, (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d))
    have htri2 := abs_add_le
      ((∑ d ∈ Finset.Icc 1 D, (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)) * harmonicReal (K / d)) -
          ((Real.log (K : ℝ) + γ) * m0Sum (D : ℝ) - m1Sum (D : ℝ)))
      ((Real.log (K : ℝ) + γ) * m0Sum (D : ℝ))
    have hsq : Real.log (K : ℝ) ≤ (Real.log (K : ℝ)) ^ 2 := by nlinarith
    have h4_le : 4 / (Real.log (K : ℝ)) ^ 2 ≤ 4 / Real.log (K : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hsq
    have h128_le : 128 * C₀ / (Real.log (K : ℝ)) ^ 2 ≤ 128 * C₀ / Real.log (K : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hsq
    have hrew : M_c / Real.log (K : ℝ) =
        4 / Real.log (K : ℝ) + 128 * C₀ / Real.log (K : ℝ) + 256 * C₀ / Real.log (K : ℝ) := by
      dsimp only [M_c]; ring
    linarith
  have hMc_eps : M_c / Real.log (K : ℝ) ≤ ε := by
    have hlog_ge_Mc : 2 * M_c / ε ≤ Real.log (K : ℝ) := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogK_ge; linarith
    have hMc_pos : 0 < M_c := by dsimp only [M_c]; positivity
    calc M_c / Real.log (K : ℝ)
        ≤ M_c / (2 * M_c / ε) := div_le_div_of_nonneg_left (le_of_lt hMc_pos) (by positivity) hlog_ge_Mc
      _ = ε / 2 := by field_simp [ne_of_gt hMc_pos, ne_of_gt hε]
      _ ≤ ε := by linarith
  exact ⟨D, hD_ge_Nmin, hm1_bd.trans hMc_eps⟩

/-- **Aquila Lemma 4.5(2) (`m₁(y)`):** derived 100% from `MobiusPNTBound` alone!
For every `B > 0`, there is `C ≥ 0` such that `|m1Sum y + 1| ≤ C * (Real.log y) ^ (-B)` for all `y ≥ 2`. -/
theorem mobius_m1_bound (hPNT : MobiusPNTBound) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, 2 ≤ y → |m1Sum y + 1| ≤ C * (Real.log y) ^ (-B) := by
  obtain ⟨C_tail, hCt_nn, hTail⟩ := m1Sum_sub_abs_le hPNT hB
  have hK4_bd : ∀ K₁ : ℕ, 4 ≤ K₁ → |m1Sum (K₁ : ℝ) + 1| ≤ C_tail * (Real.log (K₁ : ℝ)) ^ (-B) := by
    intro K₁ hK₁
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨D, hDK₁, hDε⟩ := mobius_m1_lim_neg_one hPNT K₁ hε
    have ht := hTail K₁ D hK₁ hDK₁
    have htri : |m1Sum (K₁ : ℝ) + 1| ≤ |m1Sum (D : ℝ) - m1Sum (K₁ : ℝ)| + |m1Sum (D : ℝ) + 1| := by
      have h := abs_sub (m1Sum (D : ℝ) + 1) (m1Sum (D : ℝ) - m1Sum (K₁ : ℝ))
      have heq : (m1Sum (D : ℝ) + 1) - (m1Sum (D : ℝ) - m1Sum (K₁ : ℝ)) = m1Sum (K₁ : ℝ) + 1 := by ring
      rw [heq] at h; linarith
    linarith
  let C_final : ℝ := max (C_tail * 2 ^ B) (((1 + Real.log 4) ^ 2 + 1) * (Real.log 4) ^ B)
  refine ⟨C_final, le_trans (by positivity) (le_max_left _ _), fun y hy => ?_⟩
  by_cases hy4 : 4 ≤ y
  · let K₁ : ℕ := Nat.floor y
    have hK₁4 : 4 ≤ K₁ := Nat.le_floor hy4
    have hm1_eq : m1Sum y = m1Sum (K₁ : ℝ) := by unfold m1Sum; rw [Nat.floor_natCast]
    have hlog_half : Real.log y / 2 ≤ Real.log (K₁ : ℝ) := by
      have hy_sq : y ≤ (K₁ : ℝ) ^ 2 := by
        have hlt := Nat.lt_floor_add_one y
        have hK4r : (4 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁4
        nlinarith
      have h1 := Real.log_le_log (by linarith) hy_sq
      rw [Real.log_pow] at h1; norm_num at h1; linarith
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hpow_cmp : (Real.log (K₁ : ℝ)) ^ (-B) ≤ 2 ^ B * (Real.log y) ^ (-B) := by
      have hpos1 : 0 < Real.log y / 2 := by linarith
      have hpos2 : 0 < Real.log (K₁ : ℝ) := lt_of_lt_of_le hpos1 hlog_half
      rw [Real.rpow_neg (le_of_lt hpos2), Real.rpow_neg (le_of_lt hlogy_pos)]
      have hinv := (inv_le_inv₀ (Real.rpow_pos_of_pos hpos2 B) (Real.rpow_pos_of_pos hpos1 B)).mpr
        (Real.rpow_le_rpow (le_of_lt hpos1) hlog_half (le_of_lt hB))
      have heq : ((Real.log y / 2) ^ B)⁻¹ = 2 ^ B * ((Real.log y) ^ B)⁻¹ := by
        rw [Real.div_rpow (le_of_lt hlogy_pos) (by norm_num), inv_div, div_eq_mul_inv]
      rwa [heq] at hinv
    rw [hm1_eq]
    calc |m1Sum (K₁ : ℝ) + 1|
        ≤ C_tail * (Real.log (K₁ : ℝ)) ^ (-B) := hK4_bd K₁ hK₁4
      _ ≤ C_tail * (2 ^ B * (Real.log y) ^ (-B)) := mul_le_mul_of_nonneg_left hpow_cmp hCt_nn
      _ = (C_tail * 2 ^ B) * (Real.log y) ^ (-B) := by ring
      _ ≤ C_final * (Real.log y) ^ (-B) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hlogy_pos) _)
  · push Not at hy4
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hlog_le : Real.log y ≤ Real.log 4 := Real.log_le_log (by linarith) (le_of_lt hy4)
    have h1 : 1 ≤ (Real.log 4) ^ B * (Real.log y) ^ (-B) := by
      rw [Real.rpow_neg (le_of_lt hlogy_pos), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlogy_pos B)]
      exact Real.rpow_le_rpow (le_of_lt hlogy_pos) hlog_le (le_of_lt hB)
    have htriv : |m1Sum y + 1| ≤ (1 + Real.log 4) ^ 2 + 1 := by
      have h1' := m1Sum_abs_le (by linarith : 1 ≤ y)
      have hsq : (1 + Real.log y) ^ 2 ≤ (1 + Real.log 4) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      have htri := abs_add_le (m1Sum y) 1
      rw [abs_one] at htri; linarith
    calc |m1Sum y + 1|
        ≤ (1 + Real.log 4) ^ 2 + 1 := htriv
      _ ≤ ((1 + Real.log 4) ^ 2 + 1) * ((Real.log 4) ^ B * (Real.log y) ^ (-B)) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = (((1 + Real.log 4) ^ 2 + 1) * (Real.log 4) ^ B) * (Real.log y) ^ (-B) := by ring
      _ ≤ C_final * (Real.log y) ^ (-B) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hlogy_pos) _)

end MobiusReciprocalSeries

/-! ## Section 3: Unconditional Chebyshev Bounds, `concretePsi0` Partition of Unity, & Singular Series -/

section ChebyshevPartitionAndSingularSeries

/-- **Unconditional Chebyshev prime-counting upper bound (`paper/main.tex` §6 Type II Cauchy–Schwarz):**
for all `X ≥ 2`, `π(X) ≤ 10 * X / Real.log X`. -/
theorem chebyshev_pi_le {X : ℝ} (hX : 2 ≤ X) :
    (((Finset.Icc 2 (Nat.floor X)).filter Nat.Prime).card : ℝ) ≤ 10 * X / Real.log X := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  let S : Finset ℕ := (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime
  let S_lo : Finset ℕ := S.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt X)
  let S_hi : Finset ℕ := S.filter (fun p : ℕ => Real.sqrt X < (p : ℝ))
  have hcard_split : (S.card : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun p : ℕ => (p : ℝ) ≤ Real.sqrt X)
    have hnot : S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt X) = S_hi := by
      ext p; simp [S_hi, not_le]
    rw [hnot] at h; exact_mod_cast h.symm
  have hlo : (S_lo.card : ℝ) ≤ 2 * X / Real.log X := by
    have hsub : S_lo ⊆ Finset.Icc 1 (Nat.floor (Real.sqrt X)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hS, hle⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2.one_le, Nat.le_floor hle⟩
    have hc : (S_lo.card : ℝ) ≤ Real.sqrt X := by
      have h1 : S_lo.card ≤ Nat.floor (Real.sqrt X) :=
        (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.sqrt_nonneg X))
    have hlog_sqrt : Real.log X ≤ 2 * Real.sqrt X := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hX_pos)
      rw [Real.log_sqrt (le_of_lt hX_pos)] at h1; linarith
    have hsq_bd : Real.sqrt X ≤ 2 * X / Real.log X := by
      rw [le_div_iff₀ hlogX_pos]
      calc Real.sqrt X * Real.log X
          ≤ Real.sqrt X * (2 * Real.sqrt X) := mul_le_mul_of_nonneg_left hlog_sqrt (Real.sqrt_nonneg X)
        _ = 2 * (Real.sqrt X * Real.sqrt X) := by ring
        _ = 2 * X := by rw [Real.mul_self_sqrt (le_of_lt hX_pos)]
    exact hc.trans hsq_bd
  have hhi : (S_hi.card : ℝ) ≤ 8 * X / Real.log X := by
    have hsum_lo : (S_hi.card : ℝ) * (Real.log X / 2) ≤ Chebyshev.theta X := by
      have hsub : S_hi ⊆ (Finset.Ioc 0 (Nat.floor X)).filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hS, _⟩
        rcases Finset.mem_filter.mp hS with ⟨hIcc, hpr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hIcc).1; omega,
          (Finset.mem_Icc.mp hIcc).2⟩, hpr⟩
      have h1 : (S_hi.card : ℝ) * (Real.log X / 2) ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hgt : Real.sqrt X < (p : ℝ) := (Finset.mem_filter.mp hp).2
        have h2 := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) (le_of_lt hgt)
        rwa [Real.log_sqrt (le_of_lt hX_pos)] at h2
      unfold Chebyshev.theta
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)))
    have htheta := Chebyshev.theta_le_log4_mul_x (le_of_lt hX_pos)
    have hlog4 : Real.log 4 ≤ 4 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
    have h2 : (S_hi.card : ℝ) * (Real.log X / 2) ≤ 4 * X := by
      calc (S_hi.card : ℝ) * (Real.log X / 2) ≤ Chebyshev.theta X := hsum_lo
        _ ≤ Real.log 4 * X := htheta
        _ ≤ 4 * X := mul_le_mul_of_nonneg_right hlog4 (le_of_lt hX_pos)
    rw [le_div_iff₀ hlogX_pos]; linarith
  have h10 : 2 * X / Real.log X + 8 * X / Real.log X = 10 * X / Real.log X := by ring
  linarith

/-- **Unconditional prime-power removal on `(x, 2 x]` (`paper/main.tex` line 1081):**
`∑_{k ∈ Ioc ⌊x⌋ ⌊2x⌋, ¬ Prime k} Λ(k) ≤ 2 * √(2 x) * log(2 x)` for all `x ≥ 1`. -/
theorem chebyshev_prime_powers_Ioc_le {x : ℝ} (hx : 1 ≤ x) :
    (∑ k ∈ (Finset.Ioc (Nat.floor x) (Nat.floor (2 * x))).filter (fun k => ¬ Nat.Prime k),
      ArithmeticFunction.vonMangoldt k) ≤ 2 * Real.sqrt (2 * x) * Real.log (2 * x) := by
  have hdiff : Chebyshev.psi (2 * x) - Chebyshev.theta (2 * x) =
      ∑ k ∈ (Finset.Ioc 0 (Nat.floor (2 * x))).filter (fun k => ¬ Nat.Prime k),
        ArithmeticFunction.vonMangoldt k := by
    unfold Chebyshev.psi Chebyshev.theta
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc 0 (Nat.floor (2 * x))) Nat.Prime
      (fun k => ArithmeticFunction.vonMangoldt k)).symm
    have hpr : (∑ k ∈ (Finset.Ioc 0 (Nat.floor (2 * x))).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt k) =
        ∑ p ∈ (Finset.Ioc 0 (Nat.floor (2 * x))).filter Nat.Prime, Real.log (p : ℝ) :=
      Finset.sum_congr rfl (fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2)
    rw [hsp, hpr, add_sub_cancel_left]
  have hsub : (Finset.Ioc (Nat.floor x) (Nat.floor (2 * x))).filter (fun k => ¬ Nat.Prime k) ⊆
      (Finset.Ioc 0 (Nat.floor (2 * x))).filter (fun k => ¬ Nat.Prime k) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hIoc, hnp⟩
    have hx1 : 1 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hIoc).1; omega,
      (Finset.mem_Ioc.mp hIoc).2⟩, hnp⟩
  have hle1 :
      (∑ k ∈ (Finset.Ioc (Nat.floor x) (Nat.floor (2 * x))).filter (fun k => ¬ Nat.Prime k),
        ArithmeticFunction.vonMangoldt k) ≤ Chebyshev.psi (2 * x) - Chebyshev.theta (2 * x) := by
    rw [hdiff]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hle2 := (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : (1 : ℝ) ≤ 2 * x))
  exact hle1.trans hle2

/-- **Exact dyadic partition of unity for `concretePsi0` (`paper/main.tex` line 129):**
for every `u > 0` and integers `K₁ ≤ K₂` with `(2 : ℝ) ^ K₁ ≤ u / 4` and `u ≤ (2 : ℝ) ^ K₂`:
`∑ j ∈ Finset.Icc K₁ K₂, concretePsi0 (u / (2 : ℝ) ^ j) = 1`. -/
theorem sum_concretePsi0_dyadic_eq_one {u : ℝ} (hu : 0 < u) {K₁ K₂ : ℤ}
    (hK₁ : (2 : ℝ) ^ K₁ ≤ u / 4) (hK₂ : u ≤ (2 : ℝ) ^ K₂) :
    (∑ j ∈ Finset.Icc K₁ K₂, concretePsi0 (u / (2 : ℝ) ^ j)) = 1 := by
  set k₀ : ℤ := ⌊Real.log u / Real.log 2⌋
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2k_pos : ∀ k : ℤ, (0 : ℝ) < (2 : ℝ) ^ k := fun k => zpow_pos (by norm_num) k
  have h2k_le : (2 : ℝ) ^ k₀ ≤ u := by
    have h1 : (k₀ : ℝ) * Real.log 2 ≤ Real.log u := (le_div_iff₀ hlog2).mp (Int.floor_le _)
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hu] at h2
    have h3 : Real.exp ((k₀ : ℝ) * Real.log 2) = (2 : ℝ) ^ k₀ := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
    rwa [h3] at h2
  have hu_lt : u < (2 : ℝ) ^ (k₀ + 1) := by
    have h1 : Real.log u < ((k₀ : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _)
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log hu] at h2
    have h3 : Real.exp (((k₀ : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ (k₀ + 1) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          show ((k₀ : ℝ) + 1) = ((k₀ + 1 : ℤ) : ℝ) by push_cast; rfl, Real.rpow_intCast]
    rwa [h3] at h2
  have hK₁_le : K₁ ≤ k₀ - 1 := by
    by_contra hgt; push Not at hgt
    have hk0_le : k₀ ≤ K₁ := by omega
    have h2_le : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ (K₁ + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4K : (2 : ℝ) ^ (K₁ + 1) = 2 * (2 : ℝ) ^ K₁ := by rw [zpow_add_one₀ (by norm_num)]; ring
    linarith [h2k_pos K₁]
  have hk0_le_K₂ : k₀ ≤ K₂ := by
    by_contra hgt; push Not at hgt
    have h2_le : (2 : ℝ) ^ K₂ < (2 : ℝ) ^ k₀ := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hzero : ∀ j : ℤ, j ≠ k₀ - 1 → j ≠ k₀ → concretePsi0 (u / (2 : ℝ) ^ j) = 0 := by
    intro j h1 h2
    apply concretePsi0_eq_zero_of_not_mem
    rintro ⟨hlo, hhi⟩
    by_cases hlt : j ≤ k₀ - 2
    · have hpow : 4 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k₀ := by
        have h := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show j + 2 ≤ k₀ by omega)
        rw [zpow_add₀ (by norm_num)] at h; norm_num at h; linarith
      have hdiv := (div_lt_iff₀ (h2k_pos j)).mp hhi; linarith
    · have hpow : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hdiv := (one_lt_div (h2k_pos j)).mp hlo; linarith
  have hbase_zero : ∀ j : ℤ, j ≠ k₀ - 1 → j ≠ k₀ → psi0BaseBump (u / (2 : ℝ) ^ j) = 0 := by
    intro j h1 h2
    apply psi0BaseBump_zero_of_not_mem
    rintro ⟨hlo, hhi⟩
    by_cases hlt : j ≤ k₀ - 2
    · have hpow : 4 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k₀ := by
        have h := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show j + 2 ≤ k₀ by omega)
        rw [zpow_add₀ (by norm_num)] at h; norm_num at h; linarith
      have hdiv := (div_lt_iff₀ (h2k_pos j)).mp hhi; linarith
    · have hpow : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ j := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hdiv := (one_lt_div (h2k_pos j)).mp hlo; linarith
  have hsub : ({k₀ - 1, k₀} : Finset ℤ) ⊆ Finset.Icc K₁ K₂ := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_eq : (∑ j ∈ Finset.Icc K₁ K₂, concretePsi0 (u / (2 : ℝ) ^ j)) =
      concretePsi0 (u / (2 : ℝ) ^ (k₀ - 1)) + concretePsi0 (u / (2 : ℝ) ^ k₀) := by
    rw [← Finset.sum_subset hsub (fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hzero j hj.1 hj.2), Finset.sum_pair (by omega : k₀ - 1 ≠ k₀)]
  rw [hsum_eq]
  have hdiv_pow : ∀ a b : ℤ, (u / (2 : ℝ) ^ a) / (2 : ℝ) ^ b = u / (2 : ℝ) ^ (a + b) := fun a b => by
    rw [div_div, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hfloor_shift : ∀ j : ℤ, ⌊Real.log (u / (2 : ℝ) ^ j) / Real.log 2⌋ = k₀ - j := fun j => by
    rw [Real.log_div (ne_of_gt hu) (ne_of_gt (h2k_pos j)), Real.log_zpow, sub_div,
        mul_div_cancel_right₀ _ (ne_of_gt hlog2), Int.floor_sub_intCast]
  have hden_pos : 0 < psi0BaseBump (u / (2 : ℝ) ^ (k₀ - 1)) + psi0BaseBump (u / (2 : ℝ) ^ k₀) := by
    have hmem : 1 < u / (2 : ℝ) ^ (k₀ - 1) ∧ u / (2 : ℝ) ^ (k₀ - 1) < 4 := by
      have h1 : (2 : ℝ) ^ k₀ = 2 * (2 : ℝ) ^ (k₀ - 1) := by
        have h : k₀ = (k₀ - 1) + 1 := by omega
        calc (2 : ℝ) ^ k₀ = (2 : ℝ) ^ ((k₀ - 1) + 1) := by rw [← h]
          _ = (2 : ℝ) ^ (k₀ - 1) * 2 := zpow_add_one₀ (by norm_num) (k₀ - 1)
          _ = 2 * (2 : ℝ) ^ (k₀ - 1) := by ring
      have h2 : (2 : ℝ) ^ (k₀ + 1) = 4 * (2 : ℝ) ^ (k₀ - 1) := by
        have h : k₀ + 1 = (k₀ - 1) + 2 := by omega
        calc (2 : ℝ) ^ (k₀ + 1) = (2 : ℝ) ^ ((k₀ - 1) + 2) := by rw [← h]
          _ = (2 : ℝ) ^ (k₀ - 1) * (2 : ℝ) ^ (2 : ℤ) := zpow_add₀ (by norm_num) (k₀ - 1) 2
          _ = 4 * (2 : ℝ) ^ (k₀ - 1) := by norm_num; ring
      exact ⟨(one_lt_div (h2k_pos _)).mpr (by linarith [h2k_pos (k₀ - 1)]),
             (div_lt_iff₀ (h2k_pos _)).mpr (by linarith)⟩
    linarith [psi0BaseBump_pos_of_mem hmem.1 hmem.2, psi0BaseBump.nonneg (x := u / (2 : ℝ) ^ k₀)]
  have hterm1 : concretePsi0 (u / (2 : ℝ) ^ (k₀ - 1)) =
      psi0BaseBump (u / (2 : ℝ) ^ (k₀ - 1)) /
        (psi0BaseBump (u / (2 : ℝ) ^ (k₀ - 1)) + psi0BaseBump (u / (2 : ℝ) ^ k₀)) := by
    unfold concretePsi0
    rw [if_pos (div_pos hu (h2k_pos _)), hfloor_shift (k₀ - 1)]
    simp only [sub_sub_cancel, hdiv_pow]
    have h1 : k₀ - 1 + (1 - 2) = k₀ - 2 := by omega
    have h2 : k₀ - 1 + (1 - 1) = k₀ - 1 := by omega
    have h3 : k₀ - 1 + 1 = k₀ := by omega
    have h4 : k₀ - 1 + (1 + 1) = k₀ + 1 := by omega
    rw [h1, h2, h3, h4, hbase_zero (k₀ - 2) (by omega) (by omega),
        hbase_zero (k₀ + 1) (by omega) (by omega), zero_add, add_zero]
  have hterm2 : concretePsi0 (u / (2 : ℝ) ^ k₀) =
      psi0BaseBump (u / (2 : ℝ) ^ k₀) /
        (psi0BaseBump (u / (2 : ℝ) ^ (k₀ - 1)) + psi0BaseBump (u / (2 : ℝ) ^ k₀)) := by
    unfold concretePsi0
    rw [if_pos (div_pos hu (h2k_pos _)), hfloor_shift k₀]
    simp only [sub_self, hdiv_pow]
    have h1 : k₀ + (0 - 2) = k₀ - 2 := by omega
    have h2 : k₀ + (0 - 1) = k₀ - 1 := by omega
    have h3 : k₀ + 0 = k₀ := by omega
    have h4 : k₀ + (0 + 1) = k₀ + 1 := by omega
    rw [h1, h2, h3, h4, hbase_zero (k₀ - 2) (by omega) (by omega),
        hbase_zero (k₀ + 1) (by omega) (by omega), zero_add, add_zero]
  rw [hterm1, hterm2, ← add_div, div_self (ne_of_gt hden_pos)]

/-- Twin-prime constant `C₂ = ∏_{p > 2} (1 - (p - 1)^(-2)) = exp(∑'_{p > 2} log(1 - (p - 1)^(-2)))`. -/
def twinPrimeConst : ℝ :=
  Real.exp (∑' p : ℕ, if Nat.Prime p ∧ 2 < p then Real.log (1 - ((p : ℝ) - 1)⁻¹ ^ 2) else 0)

/-- Hardy–Littlewood singular series `𝔖(n) = 2 * C₂ * ∏_{p ∣ n, p > 2} (p - 1) / (p - 2)` for even `n ≥ 2`. -/
def singularSeries (n : ℕ) : ℝ :=
  2 * twinPrimeConst * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Odd-prime sieve product `V_Z(n) = ∏_{3 ≤ p ≤ ⌊Z⌋, p prime, p ∤ n} (1 - 1 / (p - 1))`
(`Aquila2026` §4.3, line 3002). -/
def sieveFactorZ (Z : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 3 (Nat.floor Z)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ n),
    (1 - ((p : ℝ) - 1)⁻¹)

/-- Summability of the log-Euler-factor series defining `twinPrimeConst`. -/
lemma summable_log_twinPrime_term :
    Summable (fun p : ℕ => if Nat.Prime p ∧ 2 < p then Real.log (1 - ((p : ℝ) - 1)⁻¹ ^ 2) else 0) := by
  have hsum_sq : Summable (fun p : ℕ => (2 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    have h2 : Summable (fun n : ℕ => (2 : ℝ) * ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 2
    rw [← summable_nat_add_iff 1]
    refine h2.congr (fun n => ?_)
    push_cast; simp [div_eq_mul_inv]
  refine Summable.of_norm_bounded hsum_sq (fun p => ?_)
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
    set u : ℝ := ((p : ℝ) - 1)⁻¹ ^ 2
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    have hu_le : u ≤ 1 / 4 := by
      dsimp only [u]
      have h1 : ((p : ℝ) - 1)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact (inv_le_inv₀ hp1_pos (by norm_num)).mpr (by linarith)
      have h1_nn : 0 ≤ ((p : ℝ) - 1)⁻¹ := inv_nonneg.mpr (le_of_lt hp1_pos)
      calc ((p : ℝ) - 1)⁻¹ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith) h1
        _ = 1 / 4 := by norm_num
    have hneg : Real.log (1 - u) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hlo : -2 * u ≤ Real.log (1 - u) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - u))
      rw [Real.log_inv] at h1
      have hinv : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [(by linarith : 1 - u ≠ 0)]; ring
      rw [hinv] at h1
      have h2 : u / (1 - u) ≤ 2 * u := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    rw [Real.norm_eq_abs, abs_of_nonpos hneg]
    dsimp only [u] at hlo ⊢
    rw [inv_pow] at hlo ⊢
    have heq : 2 / ((p : ℝ) - 1) ^ 2 = 2 * (((p : ℝ) - 1) ^ 2)⁻¹ := by ring
    linarith
  · simp; positivity

/-- Explicit positive lower bound `twinPrimeConst ≥ 1 / 2`. -/
lemma twinPrimeConst_ge_half : (1 : ℝ) / 2 ≤ twinPrimeConst := by
  unfold twinPrimeConst
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then Real.log (1 - ((p : ℝ) - 1)⁻¹ ^ 2) else 0
  let g : ℕ → ℝ := fun n =>
    if n = 3 then Real.log (3 / 4)
    else if n = 5 then Real.log (15 / 16)
    else if 7 ≤ n then -(11 / 10 : ℝ) * (((n - 2 : ℕ) : ℝ)⁻¹ - ((n - 1 : ℕ) : ℝ)⁻¹)
    else 0
  have hg_sum : HasSum g (Real.log (3 / 4) + Real.log (15 / 16) - (11 / 10 : ℝ) * (5 : ℝ)⁻¹) := by
    have htele : HasSum (fun k : ℕ => (((k + 5 : ℕ) : ℝ)⁻¹ - ((k + 6 : ℕ) : ℝ)⁻¹)) ((5 : ℝ)⁻¹) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
        have h1 : ((k + 5 : ℕ) : ℝ) ≤ ((k + 6 : ℕ) : ℝ) := by exact_mod_cast (show k + 5 ≤ k + 6 by omega)
        linarith [(inv_le_inv₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))).mpr h1])]
      have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range N, (((k + 5 : ℕ) : ℝ)⁻¹ - ((k + 6 : ℕ) : ℝ)⁻¹)) =
          (5 : ℝ)⁻¹ - ((N + 5 : ℕ) : ℝ)⁻¹ := fun N => by
        induction N with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      simp_rw [hpart]
      have h0 : Filter.Tendsto (fun N : ℕ => ((N + 5 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [Function.comp_def, Nat.cast_add] using h1.comp (Filter.tendsto_add_atTop_nat 5)
      simpa using tendsto_const_nhds.sub h0
    have htail : HasSum (fun n : ℕ => if 7 ≤ n then -(11 / 10 : ℝ) * (((n - 2 : ℕ) : ℝ)⁻¹ - ((n - 1 : ℕ) : ℝ)⁻¹) else 0)
        (-(11 / 10 : ℝ) * (5 : ℝ)⁻¹) := by
      rw [← hasSum_nat_add_iff' 7]
      have hfin : (∑ i ∈ Finset.range 7,
          if 7 ≤ i then -(11 / 10 : ℝ) * (((i - 2 : ℕ) : ℝ)⁻¹ - ((i - 1 : ℕ) : ℝ)⁻¹) else 0) = 0 :=
        Finset.sum_eq_zero (fun i hi => if_neg (by have := Finset.mem_range.mp hi; omega))
      rw [hfin, sub_zero]
      have hrew : (fun n : ℕ => if 7 ≤ n + 7 then -(11 / 10 : ℝ) * (((n + 7 - 2 : ℕ) : ℝ)⁻¹ - ((n + 7 - 1 : ℕ) : ℝ)⁻¹) else 0) =
          fun n : ℕ => -(11 / 10 : ℝ) * (((n + 5 : ℕ) : ℝ)⁻¹ - ((n + 6 : ℕ) : ℝ)⁻¹) := by
        funext n; rw [if_pos (by omega), show n + 7 - 2 = n + 5 by omega, show n + 7 - 1 = n + 6 by omega]
      rw [hrew]
      exact htele.mul_left _
    have h3 : HasSum (fun n : ℕ => if n = 3 then Real.log (3 / 4) else 0) (Real.log (3 / 4)) := hasSum_ite_eq 3 _
    have h5 : HasSum (fun n : ℕ => if n = 5 then Real.log (15 / 16) else 0) (Real.log (15 / 16)) := hasSum_ite_eq 5 _
    have hg_eq : g = fun n => (if n = 3 then Real.log (3 / 4) else 0) +
        (if n = 5 then Real.log (15 / 16) else 0) +
        (if 7 ≤ n then -(11 / 10 : ℝ) * (((n - 2 : ℕ) : ℝ)⁻¹ - ((n - 1 : ℕ) : ℝ)⁻¹) else 0) := by
      funext n; dsimp only [g]
      by_cases h3' : n = 3
      · subst h3'; norm_num
      · by_cases h5' : n = 5
        · subst h5'; norm_num
        · by_cases h7' : 7 ≤ n <;> simp [h3', h5', h7']
    rw [hg_eq]
    convert (h3.add h5).add htail using 1; ring
  have hle_pt : ∀ n : ℕ, g n ≤ f n := by
    intro n
    dsimp only [f, g]
    by_cases h3 : n = 3
    · subst h3; norm_num [Nat.prime_three]
    · by_cases h5 : n = 5
      · subst h5; norm_num [Nat.prime_five]
      · by_cases h7 : 7 ≤ n
        · rw [if_neg h3, if_neg h5, if_pos h7]
          split_ifs with hp
          · have hn7 : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h7
            have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
            have hn2_pos : 0 < (n : ℝ) - 2 := by linarith
            set u : ℝ := ((n : ℝ) - 1)⁻¹ ^ 2
            have hu_pos : 0 < u := by dsimp only [u]; positivity
            have hu_le : u ≤ 1 / 36 := by
              dsimp only [u]
              have h1 : ((n : ℝ) - 1)⁻¹ ≤ 1 / 6 := by
                rw [one_div]; exact (inv_le_inv₀ hn1_pos (by norm_num)).mpr (by linarith)
              have h1_nn : 0 ≤ ((n : ℝ) - 1)⁻¹ := inv_nonneg.mpr (le_of_lt hn1_pos)
              calc ((n : ℝ) - 1)⁻¹ ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := sq_le_sq' (by linarith) h1
                _ = 1 / 36 := by norm_num
            have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - u))
            rw [Real.log_inv] at h1
            have hinv : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [(by linarith : 1 - u ≠ 0)]; ring
            rw [hinv] at h1
            have h2 : u / (1 - u) ≤ (11 / 10 : ℝ) * u := by
              rw [div_le_iff₀ (by linarith)]; nlinarith
            have h3' : u ≤ ((n - 2 : ℕ) : ℝ)⁻¹ - ((n - 1 : ℕ) : ℝ)⁻¹ := by
              have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
              have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
              rw [hsub2, hsub1]
              have hdiff : ((n : ℝ) - 2)⁻¹ - ((n : ℝ) - 1)⁻¹ = (((n : ℝ) - 2) * ((n : ℝ) - 1))⁻¹ := by
                field_simp [(by linarith : (n : ℝ) - 2 ≠ 0), (by linarith : (n : ℝ) - 1 ≠ 0)]; ring
              rw [hdiff]; dsimp only [u]; rw [inv_pow]
              exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith)
            linarith
          · have h1 : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show n - 2 ≤ n - 1 by omega)
            have h2 := (inv_le_inv₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))).mpr h1
            nlinarith
        · rw [if_neg h3, if_neg h5, if_neg h7]
          split_ifs with hp
          · exfalso
            have : n = 4 ∨ n = 6 := by omega
            rcases this with rfl | rfl <;> norm_num at hp
          · exact le_rfl
  have htsum_ge : Real.log (3 / 4) + Real.log (15 / 16) - (11 / 10 : ℝ) * (5 : ℝ)⁻¹ ≤ ∑' p : ℕ, f p := by
    rw [← hg_sum.tsum_eq]
    exact Summable.tsum_le_tsum hle_pt hg_sum.summable summable_log_twinPrime_term
  have hval : Real.log (1 / 2) ≤ Real.log (3 / 4) + Real.log (15 / 16) - (11 / 10 : ℝ) * (5 : ℝ)⁻¹ := by
    have hcomb : Real.log (3 / 4) + Real.log (15 / 16) - Real.log (1 / 2) = Real.log (45 / 32) := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have h45 : (11 / 10 : ℝ) * (5 : ℝ)⁻¹ ≤ Real.log (45 / 32) := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32 / 45)
      have hinv : Real.log (32 / 45) = -Real.log (45 / 32) := by
        rw [← Real.log_inv]; norm_num
      rw [hinv] at h1; linarith
    linarith
  calc (1 : ℝ) / 2 = Real.exp (Real.log (1 / 2)) := (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp (∑' p : ℕ, f p) := Real.exp_le_exp.mpr (hval.trans htsum_ge)

/-- Unconditional lower bound `1 ≤ singularSeries n` for every `n : ℕ`. -/
lemma singularSeries_ge_one (n : ℕ) : (1 : ℝ) ≤ singularSeries n := by
  unfold singularSeries
  have hprod : (1 : ℝ) ≤ ∏ p ∈ n.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.one_le_prod (fun p hp => ?_)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 3 ≤ p by omega)
    rw [one_le_div (by linarith)]; linarith
  have h2C : (1 : ℝ) ≤ 2 * twinPrimeConst := by linarith [twinPrimeConst_ge_half]
  exact one_le_mul_of_one_le_of_one_le h2C hprod

/-- Multiplicativity of `singularSeries` when multiplying `N` by an odd coprime integer `a`. -/
lemma singularSeries_mul_odd_coprime {a N : ℕ} (ha : a ≠ 0) (hN : N ≠ 0)
    (hodd : ¬ 2 ∣ a) (hcop : Nat.Coprime a N) :
    singularSeries (a * N) =
      singularSeries N * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  unfold singularSeries
  have hpf : (a * N).primeFactors = a.primeFactors ∪ N.primeFactors := Nat.primeFactors_mul ha hN
  have hdisj : Disjoint a.primeFactors N.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpN
    have hp_pr := Nat.prime_of_mem_primeFactors hpa
    have hdvd : p ∣ Nat.gcd a N := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpN)
    rw [hcop.gcd_eq_one] at hdvd
    exact hp_pr.ne_one (Nat.dvd_one.mp hdvd)
  have ha_gt2 : a.primeFactors.filter (2 < ·) = a.primeFactors := by
    refine Finset.filter_true_of_mem (fun p hp => ?_)
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h2 : p ≠ 2 := fun h2 => hodd (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
    have := hpr.two_le; omega
  rw [hpf, Finset.filter_union, Finset.prod_union (Finset.disjoint_filter_filter hdisj), ha_gt2]
  ring

/-- Exact Euler-factor ratio identity (`Aquila2026` §4.3 line 3418; `paper/main.tex` line 1028):
for odd `a` coprime to `N` whose prime factors are all `≤ Z`:
`singularSeries N * (sieveFactorZ Z (a * N) / sieveFactorZ Z N) = singularSeries (a * N)`. -/
lemma singularSeries_mul_sieveFactorZ_ratio {Z : ℝ} {a N : ℕ}
    (ha : a ≠ 0) (hN : N ≠ 0) (hodd : ¬ 2 ∣ a) (hcop : Nat.Coprime a N)
    (ha_leZ : ∀ p : ℕ, Nat.Prime p → p ∣ a → (p : ℝ) ≤ Z) :
    singularSeries N * (sieveFactorZ Z (a * N) / sieveFactorZ Z N) = singularSeries (a * N) := by
  rw [singularSeries_mul_odd_coprime ha hN hodd hcop]
  congr 1
  unfold sieveFactorZ
  let S_N := (Finset.Icc 3 (Nat.floor Z)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N)
  let S_aN := (Finset.Icc 3 (Nat.floor Z)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ a * N)
  have hsplit : S_N = S_aN ∪ a.primeFactors := by
    ext p
    simp only [S_N, S_aN, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp3, hpZ⟩, hpr, hndN⟩
      by_cases hpa : p ∣ a
      · exact Or.inr ⟨hpr, hpa, ha⟩
      · exact Or.inl ⟨⟨hp3, hpZ⟩, hpr, fun h => (hpr.dvd_mul.mp h).elim hpa hndN⟩
    · rintro (⟨⟨hp3, hpZ⟩, hpr, hndaN⟩ | ⟨hpr, hpa, _⟩)
      · exact ⟨⟨hp3, hpZ⟩, hpr, fun h => hndaN (dvd_mul_of_dvd_right h a)⟩
      · have hp2 : p ≠ 2 := fun h2 => hodd (h2 ▸ hpa)
        have hndN : ¬ p ∣ N := fun hN' => by
          have hdvd : p ∣ Nat.gcd a N := Nat.dvd_gcd hpa hN'
          rw [hcop.gcd_eq_one] at hdvd; exact hpr.ne_one (Nat.dvd_one.mp hdvd)
        exact ⟨⟨by have := hpr.two_le; omega, Nat.le_floor (ha_leZ p hpr hpa)⟩, hpr, hndN⟩
  have hdisj : Disjoint S_aN a.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp1).2.2 (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp2) N)
  have hprod_pos : ∀ s : Finset ℕ, (∀ p ∈ s, 3 ≤ p) →
      0 < ∏ p ∈ s, (1 - ((p : ℝ) - 1)⁻¹) := fun s hs =>
    Finset.prod_pos (fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hs p hp
      have h1 : ((p : ℝ) - 1)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith)
  have hS_aN_pos : 0 < ∏ p ∈ S_aN, (1 - ((p : ℝ) - 1)⁻¹) :=
    hprod_pos S_aN (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
  have hinv_eq : (∏ p ∈ a.primeFactors, (1 - ((p : ℝ) - 1)⁻¹))⁻¹ =
      ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h2 : p ≠ 2 := fun h2 => hodd (h2 ▸ Nat.dvd_of_mem_primeFactors hp)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
    have hsub : 1 - ((p : ℝ) - 1)⁻¹ = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
      field_simp [(by linarith : (p : ℝ) - 1 ≠ 0)]; ring
    rw [hsub, inv_div]
  change (∏ p ∈ S_aN, (1 - ((p : ℝ) - 1)⁻¹)) / (∏ p ∈ S_N, (1 - ((p : ℝ) - 1)⁻¹)) = _
  rw [hsplit, Finset.prod_union hdisj, div_mul_eq_div_div, div_self (ne_of_gt hS_aN_pos), one_div, hinv_eq]

end ChebyshevPartitionAndSingularSeries

end

end ConcreteOmega27AnalyticSources

#print axioms ConcreteOmega27AnalyticSources.vinogradovKorobov_implies_mobiusPNT
#print axioms ConcreteOmega27AnalyticSources.grh_progression_implies_bv
#print axioms ConcreteOmega27AnalyticSources.Omega27ClassicalInputs.ofVKAndBV
#print axioms ConcreteOmega27AnalyticSources.Omega27ClassicalInputs.ofVKAndGRH
#print axioms ConcreteOmega27AnalyticSources.mobius_m0_bound
#print axioms ConcreteOmega27AnalyticSources.mobius_m1_bound
#print axioms ConcreteOmega27AnalyticSources.chebyshev_pi_le
#print axioms ConcreteOmega27AnalyticSources.chebyshev_prime_powers_Ioc_le
#print axioms ConcreteOmega27AnalyticSources.sum_concretePsi0_dyadic_eq_one
#print axioms ConcreteOmega27AnalyticSources.twinPrimeConst_ge_half
#print axioms ConcreteOmega27AnalyticSources.singularSeries_ge_one
#print axioms ConcreteOmega27AnalyticSources.singularSeries_mul_sieveFactorZ_ratio
