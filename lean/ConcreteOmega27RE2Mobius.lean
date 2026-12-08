import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import ConcreteOmega27RE2Parseval

/-!
# Section 2 (`RE2`) Part 2: Principal and Nonprincipal Rough Möbius Bounds (Lemmas 2.2 & 2.4)

This module proves the two rough Möbius character-sum estimates of Section 2 (`RE2`) of
`paper/main.tex` (lines 285–390) for the manuscript's exact `InMobiusCoeffClass` sequences
and `re2Sseq` character sums:

1. **Explicit Analytic Interfaces:**
   - `MobiusPNTBound`: classical unconditional Prime Number Theorem in Möbius form
     (`∀ B, ∃ C_B ≥ 0, ∀ y ≥ 2, ‖∑_{n ≤ ⌊y⌋} μ(n)‖ ≤ C_B * y * (log y)^(-B)`).
   - `QRHPrimeSumInput θ`: prime-sum consequence of $\mathrm{QRH}(\theta)$ for primitive
     nonprincipal Dirichlet characters (`paper/main.tex` eq. on line 363).
2. **Section 1 — Elementary Arithmetic & Abel Summation (100% unconditional):**
   - `harmonic_sum_le_one_add_log`: `∑_{1 ≤ n ≤ K} 1/n ≤ 1 + log K`.
   - `moebius_rough_eq_sum_smooth_divisors`: exact arithmetic identity
     `∑_{d ∣ m, P^+(d) ≤ Z} μ(m / d) = if IsZRough Z m then μ(m) else 0`.
   - `abel_sum_cpow_I_bound` and `abel_sum_rpow_neg_bound`: discrete Abel partial summation
     for `n^(i u)` and `n^(-σ)`.
3. **Section 2 — Lemma 2.2 (`re2_lemma22_principal`):**
   Principal-character rough Möbius bound `‖re2Sseq M α (k * N) 1 t‖ ≤ C * M * L ^ (-A')`
   proved completely from `MobiusPNTBound` via removing `(m, N) = 1`, exact smooth-rough
   factorization, Rankin's trick at `η₀ = L^(-0.24)` for `d > √M`, and Abel partial summation
   for `d ≤ √M`.
4. **Section 3 — First-Principles Truncated Perron Inversion (`truncated_perron_half_int`):**
   Complete proof from Cauchy's rectangle theorem (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`
   and `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`) and direct
   `arctan` evaluation of `∮_{∂([-R, c₀] × [-T, T])} (1/s) ds = 2 π i`.
5. **Section 4 — Lemma 2.4 (`re2_lemma24_perron`):**
   Nonprincipal rough Möbius bound `‖re2Sseq M α (k * N) ψ t‖ ≤ C * M ^ σ * L` proved
   completely from `QRHPrimeSumInput θ` via `ψ.primitiveCharacter`, finite Euler product
   `F(s) = ∏_{Z < p ≤ 2M} (1 - ψ(p) p^(i u - s))`, elementary pointwise bound
   `‖1 - z‖ ≤ exp(‖z‖^2 - z.re)`, `truncated_perron_half_int` at `⌊M₂⌋ + 1/2` and `⌊M₁⌋ + 1/2`,
   and Cauchy shift to `Re s = σ`.
-/

namespace ConcreteOmega27RE2Mobius

open scoped Real ComplexConjugate
open Classical
open MeasureTheory
open ConcreteOmega27AnalyticIngredients
open ConcreteOmega27MinorArc
open ConcreteOmega27RE2Parseval

noncomputable section

/-! ## Section 1: Analytic Interfaces, Harmonic Sum, Smooth-Rough Identity, and Abel Summation -/

section InterfacesAndElementary

/-- Classical unconditional Prime Number Theorem in Möbius partial-sum form
(`paper/main.tex` line 301, e.g., de la Vallée Poussin / Vinogradov–Korobov):
for every `B : ℝ`, `‖∑_{1 ≤ n ≤ ⌊y⌋} μ(n)‖ ≤ C_B * y * (log y)^(-B)` for all `y ≥ 2`. -/
def MobiusPNTBound : Prop :=
  ∀ B : ℝ, ∃ C_B : ℝ, 0 ≤ C_B ∧
    ∀ y : ℝ, 2 ≤ y →
      ‖∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        C_B * y * (Real.log y) ^ (-B)

/-- Prime-sum consequence of $\mathrm{QRH}(\theta)$ (`paper/main.tex` line 363) for primitive
nonprincipal Dirichlet characters `ψ mod f` (`f > 1`). -/
def QRHPrimeSumInput (θ : ℝ) : Prop :=
  ∀ σ₀ : ℝ, θ < σ₀ → σ₀ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : ℕ) [NeZero f], 1 < f →
        ∀ (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 →
          ∀ (y : ℝ), 2 ≤ y → ∀ (w : ℝ),
            ‖∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime,
              ψ (p : ZMod f) * ((p : ℂ) ^ (-(Complex.I * (w : ℂ))))‖ ≤
              C * y ^ σ₀ * (Real.log ((f : ℝ) * (2 + |w| + y))) ^ 2

/-- `Z`-smoothness predicate `P^+(d) ≤ Z`: every prime divisor of `d` is at most `Z`. -/
def IsZSmooth (Z : ℝ) (d : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ d → (p : ℝ) ≤ Z

/-- Elementary harmonic sum bound: `∑_{n = 1}^K 1 / n ≤ 1 + log K` for `K ≥ 1`. -/
lemma harmonic_sum_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    (∑ n ∈ Finset.Icc 1 K, (n : ℝ)⁻¹) ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos)] at hlog
        have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
          push_cast; field_simp [ne_of_gt hk1_pos]; ring
        linarith
      linarith [ih hk1]

/-- For any `a > 0`, `e^(-x) * x^a ≤ (a / e)^a`? Simpler: for any `c > 0`, `α > 0`, `B : ℝ`,
there exists `L₀ ≥ 2` such that for all `L ≥ L₀`, `Real.exp (-c * L^α) ≤ L^(-B)`. -/
lemma exists_exp_neg_rpow_le_rpow_neg {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (B : ℝ) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → Real.exp (-(c * L ^ α)) ≤ L ^ (-B) := by
  -- Use `L^(α/2)` grows faster than `log L`: for `x ≥ 1`, `log x ≤ (2/α) * x^(α/2)`.
  -- Choose `L₀` large enough that `(max B 0) * log L ≤ c * L^α`.
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K : ℝ := (2 * B' / (c * α))
  have hK_pos : 0 < K := by positivity
  let L₀ : ℝ := max 2 ((K + 1) ^ (2 / α))
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlog_le : Real.log L ≤ (2 / α) * L ^ (α / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (α / 2))
    rw [Real.log_rpow hL_pos] at h1
    have h2 : (α / 2) * Real.log L ≤ L ^ (α / 2) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / α)
    have h4 : (2 / α) * ((α / 2) * Real.log L) = Real.log L := by field_simp [ne_of_gt hα]
    linarith
  have hL_half : K ≤ L ^ (α / 2) := by
    have hbase : (K + 1) ^ (2 / α) ≤ L := (le_max_right _ _).trans hL
    have hpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : 0 ≤ α / 2)
    rw [← Real.rpow_mul (by positivity : 0 ≤ K + 1),
        show (2 / α) * (α / 2) = 1 by field_simp [ne_of_gt hα], Real.rpow_one] at hpow
    linarith
  have hexp_ge : B' * Real.log L ≤ c * L ^ α := by
    have h1 : B' * Real.log L ≤ B' * ((2 / α) * L ^ (α / 2)) :=
      mul_le_mul_of_nonneg_left hlog_le (le_of_lt hB'_pos)
    have h2 : B' * ((2 / α) * L ^ (α / 2)) = c * K * L ^ (α / 2) := by
      dsimp only [K]; field_simp [ne_of_gt hc, ne_of_gt hα]
    have h3 : c * K * L ^ (α / 2) ≤ c * L ^ (α / 2) * L ^ (α / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_half (le_of_lt hc)) (by positivity)
    have h4 : c * L ^ (α / 2) * L ^ (α / 2) = c * L ^ α := by
      rw [mul_assoc, ← Real.rpow_add hL_pos, add_halves]
    linarith
  have hBlog : B * Real.log L ≤ B' * Real.log L :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hL1)
  conv_rhs => rw [Real.rpow_def_of_pos hL_pos]
  apply Real.exp_le_exp.mpr
  linarith

private lemma nat_prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) {ι : Type*} {s : Finset ι}
    {f : ι → ℕ} (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd (Nat.le_of_dvd zero_lt_one h) (by have := hp.two_le; omega)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · rcases ih hps with ⟨i, hi, hpi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- Exact smooth-rough coprime factorization: every `m ≥ 1` factors as `m = s * r` with
`IsZSmooth Z s`, `IsZRough Z r`, and `Nat.Coprime s r`. -/
lemma exists_smooth_rough_factorization (Z : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ s r : ℕ, 1 ≤ s ∧ 1 ≤ r ∧ m = s * r ∧ IsZSmooth Z s ∧ IsZRough Z r ∧ Nat.Coprime s r := by
  have hm0 : m ≠ 0 := by omega
  let P_s := m.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z)
  let P_r := m.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Z)
  let s : ℕ := ∏ p ∈ P_s, p ^ m.factorization p
  let r : ℕ := ∏ p ∈ P_r, p ^ m.factorization p
  have hs_pos : 1 ≤ s :=
    Finset.one_le_prod' (fun p hp => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
  have hr_pos : 1 ≤ r :=
    Finset.one_le_prod' (fun p hp => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos)
  have hprod : m = s * r := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm0).symm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    rw [hfac]
    exact (Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p : ℕ => (p : ℝ) ≤ Z)
      (fun p => p ^ m.factorization p)).symm
  have hs_sm : IsZSmooth Z s := by
    intro p hp hpd
    rcases nat_prime_dvd_finset_prod hp hpd with ⟨q, hq, hpq⟩
    have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow hpq)
    subst hpeq; exact (Finset.mem_filter.mp hq).2
  have hr_rg : IsZRough Z r := by
    intro p hp hpd
    rcases nat_prime_dvd_finset_prod hp hpd with ⟨q, hq, hpq⟩
    have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow hpq)
    subst hpeq; exact lt_of_not_ge (Finset.mem_filter.mp hq).2
  have hcop : Nat.Coprime s r := by
    refine Nat.coprime_of_dvd (fun p hp hps hpr => ?_)
    have h1 := hs_sm p hp hps
    have h2 := hr_rg p hp hpr
    linarith
  exact ⟨s, r, hs_pos, hr_pos, hprod, hs_sm, hr_rg, hcop⟩

/-- **Exact Möbius rough-indicator identity (`paper/main.tex` line 297):**
for every `m ≥ 1` and `Z : ℝ`,
`∑_{d ∣ m, P^+(d) ≤ Z} μ(m / d) = if IsZRough Z m then μ(m) else 0`. -/
lemma moebius_rough_eq_sum_smooth_divisors (Z : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ d ∈ m.divisors.filter (IsZSmooth Z), (ArithmeticFunction.moebius (m / d) : ℤ)) =
      if IsZRough Z m then (ArithmeticFunction.moebius m : ℤ) else 0 := by
  obtain ⟨s, r, hs1, hr1, hmr, hs_sm, hr_rg, hcop⟩ := exists_smooth_rough_factorization Z hm
  have hm0 : m ≠ 0 := by omega
  have hs0 : s ≠ 0 := by omega
  -- The `Z`-smooth divisors of `m = s * r` are precisely the divisors of `s`!
  have hfilt : m.divisors.filter (IsZSmooth Z) = s.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdm, _⟩, hd_sm⟩
      refine ⟨?_, hs0⟩
      have hcop_dr : Nat.Coprime d r :=
        Nat.coprime_of_dvd (fun p hp hpd hpr => by linarith [hd_sm p hp hpd, hr_rg p hp hpr])
      rw [hmr] at hdm
      exact hcop_dr.dvd_of_dvd_mul_right hdm
    · rintro ⟨hds, _⟩
      refine ⟨⟨hds.trans (hmr ▸ dvd_mul_right s r), hm0⟩, fun p hp hpd => hs_sm p hp (hpd.trans hds)⟩
  rw [hfilt]
  -- For `d ∣ s`, `m / d = (s / d) * r` with `Nat.Coprime (s / d) r`, so `μ(m / d) = μ(s / d) * μ(r)`.
  have hterm : ∀ d ∈ s.divisors,
      (ArithmeticFunction.moebius (m / d) : ℤ) =
        (ArithmeticFunction.moebius (s / d) : ℤ) * (ArithmeticFunction.moebius r : ℤ) := by
    intro d hd
    have hds : d ∣ s := (Nat.mem_divisors.mp hd).1
    have hdiv : m / d = (s / d) * r := by
      rw [hmr, mul_comm s r, Nat.mul_div_assoc r hds, mul_comm]
    have hcop_sd : Nat.Coprime (s / d) r := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hds)
    rw [hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_sd]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  -- Sum `∑_{d ∣ s} μ(s / d) = ∑_{d ∣ s} μ(d) = if s = 1 then 1 else 0` via `moebius_mul_coe_zeta`.
  have hsum_mu : (∑ d ∈ s.divisors, (ArithmeticFunction.moebius (s / d) : ℤ)) =
      if s = 1 then 1 else 0 := by
    have hbij : (∑ d ∈ s.divisors, (ArithmeticFunction.moebius (s / d) : ℤ)) =
        ∑ d ∈ s.divisors, (ArithmeticFunction.moebius d : ℤ) := by
      refine Finset.sum_bij (fun d _ => s / d)
        (fun d hd => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hs0⟩)
        (fun d₁ h1 d₂ h2 heq => by
          have hd1 := (Nat.mem_divisors.mp h1).1
          have hd2 := (Nat.mem_divisors.mp h2).1
          have h1' : s / (s / d₁) = d₁ := Nat.div_div_self hd1 hs0
          have h2' : s / (s / d₂) = d₂ := Nat.div_div_self hd2 hs0
          dsimp only at heq
          rw [← h1', ← h2', heq])
        (fun d hd => ⟨s / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hs0⟩,
          Nat.div_div_self (Nat.mem_divisors.mp hd).1 hs0⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hconv := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) s
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun x y =>
      (ArithmeticFunction.moebius x : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) y))] at hconv
    have hzeta : ∀ d ∈ s.divisors,
        (ArithmeticFunction.moebius d : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) (s / d)) =
          (ArithmeticFunction.moebius d : ℤ) := by
      intro d hd
      have hsd_ne : s / d ≠ 0 := by
        have hds := (Nat.mem_divisors.mp hd).1
        have hd_le : d ≤ s := Nat.le_of_dvd (by omega) hds
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hds (by omega)
        exact (Nat.div_pos hd_le hd_pos).ne'
      simp [ArithmeticFunction.zeta_apply, hsd_ne]
    rw [Finset.sum_congr rfl hzeta] at hconv
    rw [hconv, ArithmeticFunction.one_apply]
  rw [hsum_mu]
  by_cases hs_eq : s = 1
  · subst hs_eq
    have hmr' : m = r := by simpa using hmr
    subst hmr'
    rw [if_pos rfl, one_mul, if_pos hr_rg]
  · have hnot_r : ¬ IsZRough Z m := by
      intro hrg
      have hex_p : ∃ p : ℕ, Nat.Prime p ∧ p ∣ s :=
        ⟨Nat.minFac s, Nat.minFac_prime hs_eq, Nat.minFac_dvd s⟩
      rcases hex_p with ⟨p, hp, hps⟩
      have h1 := hs_sm p hp hps
      have h2 := hrg p hp (hps.trans (hmr ▸ dvd_mul_right s r))
      linarith
    rw [if_neg hs_eq, zero_mul, if_neg hnot_r]

/-- Elementary bound `‖e^(i θ) - 1‖ ≤ |θ|` for all `θ : ℝ`. -/
lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ∫ t in (0 : ℝ)..θ, Complex.I * Complex.exp ((t : ℂ) * Complex.I) := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := fun t => by
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
      simpa [mul_comm] using hlin.cexp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := θ)
      (fun t _ => hderiv t)
      ((by fun_prop : Continuous (fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I))).intervalIntegrable 0 θ)
    simpa using hftc.symm
  rw [h1]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := θ) (C := 1)
    (f := fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I)) (fun t _ => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I])
  simpa using hbd

/-- Consecutive difference bound `‖(n + 1 : ℂ)^(i u) - (n : ℂ)^(i u)‖ ≤ |u| / n` for `n ≥ 1`. -/
lemma norm_cpow_I_succ_sub_le {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    ‖(((n + 1 : ℕ) : ℂ) ^ (Complex.I * (u : ℂ))) - ((n : ℂ) ^ (Complex.I * (u : ℂ)))‖ ≤
      |u| / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (((n + 1 : ℕ) : ℂ) ^ (Complex.I * (u : ℂ))) =
      Complex.exp (((u * Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
    simpa only [Complex.ofReal_natCast] using cpow_I_mul_of_pos hn1_pos u
  have h2 : ((n : ℂ) ^ (Complex.I * (u : ℂ))) =
      Complex.exp (((u * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    simpa only [Complex.ofReal_natCast] using cpow_I_mul_of_pos hn_pos u
  rw [h1, h2]
  set δ : ℝ := u * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))
  have hfac : Complex.exp (((u * Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((u * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((u * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((δ : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; dsimp only [δ]
    rw [Real.log_div (ne_of_gt hn1_pos) (ne_of_gt hn_pos)]
    push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine (norm_exp_I_mul_sub_one_le δ).trans ?_
  dsimp only [δ]
  rw [abs_mul]
  have hlog_nn : 0 ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) :=
    Real.log_nonneg ((one_le_div hn_pos).mpr (by exact_mod_cast Nat.le_succ n))
  have hlog_le : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    have heq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      push_cast; field_simp [ne_of_gt hn_pos]; ring
    linarith
  rw [abs_of_nonneg hlog_nn]
  calc |u| * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))
      ≤ |u| * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (abs_nonneg u)
    _ = |u| / (n : ℝ) := by ring

/-- Exact discrete Abel partial summation identity on `[A + 1, B]`:
for any `f g : ℕ → ℂ` and `A ≤ B`, letting `S k = ∑ n ∈ Icc 1 k, f n`,
`∑ n ∈ Icc (A + 1) B, f n * g n = S B * g B - S A * g (A + 1) + ∑ n ∈ Icc (A + 1) (B - 1), S n * (g n - g (n + 1))`. -/
lemma abel_partial_sum_Icc (f g : ℕ → ℂ) {A B : ℕ} (hAB : A < B) :
    let S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Icc 1 k, f n
    (∑ n ∈ Finset.Icc (A + 1) B, f n * g n) =
      S B * g B - S A * g (A + 1) + ∑ n ∈ Finset.Icc (A + 1) (B - 1), S n * (g n - g (n + 1)) := by
  intro S
  have hstep : ∀ n : ℕ, 1 ≤ n → f n = S n - S (n - 1) := by
    intro n hn
    dsimp only [S]
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    ring
  have h1 : (∑ n ∈ Finset.Icc (A + 1) B, f n * g n) =
      (∑ n ∈ Finset.Icc (A + 1) B, S n * g n) - ∑ n ∈ Finset.Icc (A + 1) B, S (n - 1) * g n := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [hstep n (by have := (Finset.mem_Icc.mp hn).1; omega)]; ring
  have h2 : (∑ n ∈ Finset.Icc (A + 1) B, S n * g n) =
      S B * g B + ∑ n ∈ Finset.Icc (A + 1) (B - 1), S n * g n := by
    have hsp : Finset.Icc (A + 1) B = insert B (Finset.Icc (A + 1) (B - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp; omega)]
  have h3 : (∑ n ∈ Finset.Icc (A + 1) B, S (n - 1) * g n) =
      S A * g (A + 1) + ∑ n ∈ Finset.Icc (A + 1) (B - 1), S n * g (n + 1) := by
    have hsp : Finset.Icc (A + 1) B = insert (A + 1) (Finset.Icc (A + 2) B) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_bij (fun n _ => n - 1)
      (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun n₁ h1 n₂ h2 heq => by dsimp only at heq; simp only [Finset.mem_Icc] at h1 h2; omega)
      (fun m hm => ⟨m + 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by dsimp only; omega⟩)
      (fun n hn => by
        have := (Finset.mem_Icc.mp hn).1
        rw [show n - 1 + 1 = n by omega])
  rw [h1, h2, h3]
  have hsub : (∑ n ∈ Finset.Icc (A + 1) (B - 1), S n * g n) -
      (∑ n ∈ Finset.Icc (A + 1) (B - 1), S n * g (n + 1)) =
      ∑ n ∈ Finset.Icc (A + 1) (B - 1), S n * (g n - g (n + 1)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  linear_combination hsub

/-- Abel partial summation bound for `∑_{n ∈ (A, B]} f n * n^(i u)` given a uniform bound
`‖∑_{1 ≤ n ≤ k} f n‖ ≤ U * k` on `[A, B]` (with `1 ≤ A < B`):
`‖∑_{n ∈ Icc (A + 1) B} f n * n^(i u)‖ ≤ U * (2 + |u|) * B`. -/
lemma abel_sum_cpow_I_bound (f : ℕ → ℂ) {A B : ℕ} (hA : 1 ≤ A) (hAB : A < B)
    (u : ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hS : ∀ k : ℕ, A ≤ k → k ≤ B → ‖∑ n ∈ Finset.Icc 1 k, f n‖ ≤ U * (k : ℝ)) :
    ‖∑ n ∈ Finset.Icc (A + 1) B, f n * ((n : ℂ) ^ (Complex.I * (u : ℂ)))‖ ≤
      U * (2 + |u|) * (B : ℝ) := by
  let S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Icc 1 k, f n
  rw [abel_partial_sum_Icc f (fun n => (n : ℂ) ^ (Complex.I * (u : ℂ))) hAB]
  have ht1 : ‖S B * ((B : ℂ) ^ (Complex.I * (u : ℂ)))‖ ≤ U * (B : ℝ) := by
    rw [norm_mul, norm_cpow_I_mul_nat (by omega) u, mul_one]
    exact hS B (le_of_lt hAB) le_rfl
  have ht2 : ‖S A * (((A + 1 : ℕ) : ℂ) ^ (Complex.I * (u : ℂ)))‖ ≤ U * (B : ℝ) := by
    rw [norm_mul, norm_cpow_I_mul_nat (by omega) u, mul_one]
    exact (hS A le_rfl (le_of_lt hAB)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le_of_lt hAB) hU)
  have ht3 : ‖∑ n ∈ Finset.Icc (A + 1) (B - 1),
      S n * (((n : ℂ) ^ (Complex.I * (u : ℂ))) - (((n + 1 : ℕ) : ℂ) ^ (Complex.I * (u : ℂ))))‖ ≤
      U * |u| * (B : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Finset.Icc (A + 1) (B - 1),
        ‖S n * (((n : ℂ) ^ (Complex.I * (u : ℂ))) - (((n + 1 : ℕ) : ℂ) ^ (Complex.I * (u : ℂ))))‖ ≤
          U * |u| := by
      intro n hn
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hn2 := (Finset.mem_Icc.mp hn).2
      rw [norm_mul, norm_sub_rev]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      calc ‖S n‖ * ‖(((n + 1 : ℕ) : ℂ) ^ (Complex.I * (u : ℂ))) - ((n : ℂ) ^ (Complex.I * (u : ℂ)))‖
          ≤ (U * (n : ℝ)) * (|u| / (n : ℝ)) :=
            mul_le_mul (hS n (by omega) (by omega)) (norm_cpow_I_succ_sub_le (by omega) u) (norm_nonneg _) (by positivity)
        _ = U * |u| := by field_simp [ne_of_gt hn_pos]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hcard : ((B - 1 + 1 - (A + 1) : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show B - 1 + 1 - (A + 1) ≤ B by omega)
    calc ((B - 1 + 1 - (A + 1) : ℕ) : ℝ) * (U * |u|)
        ≤ (B : ℝ) * (U * |u|) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = U * |u| * (B : ℝ) := by ring
  have htri : ‖S B * ((B : ℂ) ^ (Complex.I * (u : ℂ))) - S A * (((A + 1 : ℕ) : ℂ) ^ (Complex.I * (u : ℂ))) +
      ∑ n ∈ Finset.Icc (A + 1) (B - 1),
        S n * (((n : ℂ) ^ (Complex.I * (u : ℂ))) - (((n + 1 : ℕ) : ℂ) ^ (Complex.I * (u : ℂ))))‖ ≤
      ‖S B * ((B : ℂ) ^ (Complex.I * (u : ℂ)))‖ + ‖S A * (((A + 1 : ℕ) : ℂ) ^ (Complex.I * (u : ℂ)))‖ +
      ‖∑ n ∈ Finset.Icc (A + 1) (B - 1),
        S n * (((n : ℂ) ^ (Complex.I * (u : ℂ))) - (((n + 1 : ℕ) : ℂ) ^ (Complex.I * (u : ℂ))))‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  linarith

/-- Abel partial summation bound for `∑_{n ∈ Icc (A + 1) B} f n * n^(-σ₁)` with `σ₁ > σ₀ > 0`
and `‖∑_{1 ≤ n ≤ k} f n‖ ≤ D * k^σ₀` for `A ≤ k ≤ B`:
`‖∑_{n ∈ Icc (A + 1) B} f n * n^(-σ₁)‖ ≤ D * (2 + σ₁ / (σ₁ - σ₀)) * A^(-(σ₁ - σ₀))`. -/
lemma abel_sum_rpow_neg_bound (f : ℕ → ℂ) {A B : ℕ} (hA : 1 ≤ A) (hAB : A < B)
    {σ₀ σ₁ D : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ₁) (hD : 0 ≤ D)
    (hS : ∀ k : ℕ, A ≤ k → k ≤ B → ‖∑ n ∈ Finset.Icc 1 k, f n‖ ≤ D * (k : ℝ) ^ σ₀) :
    ‖∑ n ∈ Finset.Icc (A + 1) B, f n * (((n : ℝ) ^ (-σ₁) : ℝ) : ℂ)‖ ≤
      D * (2 + σ₁ / (σ₁ - σ₀)) * (A : ℝ) ^ (-(σ₁ - σ₀)) := by
  let S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Icc 1 k, f n
  have hσ₁ : 0 < σ₁ := lt_trans hσ₀ hσ
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [abel_partial_sum_Icc f (fun n => (((n : ℝ) ^ (-σ₁) : ℝ) : ℂ)) hAB]
  have ht1 : ‖S B * (((B : ℝ) ^ (-σ₁) : ℝ) : ℂ)‖ ≤ D * (A : ℝ) ^ (-(σ₁ - σ₀)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hB_pos) _)]
    calc ‖S B‖ * (B : ℝ) ^ (-σ₁)
        ≤ (D * (B : ℝ) ^ σ₀) * (B : ℝ) ^ (-σ₁) :=
          mul_le_mul_of_nonneg_right (hS B (le_of_lt hAB) le_rfl) (Real.rpow_nonneg (le_of_lt hB_pos) _)
      _ = D * (B : ℝ) ^ (-(σ₁ - σ₀)) := by
          rw [mul_assoc, ← Real.rpow_add hB_pos]; congr 2; ring
      _ ≤ D * (A : ℝ) ^ (-(σ₁ - σ₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ hD
          rw [Real.rpow_neg (le_of_lt hB_pos), Real.rpow_neg (le_of_lt hA_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hA_pos _)
            (Real.rpow_le_rpow (le_of_lt hA_pos) (by exact_mod_cast le_of_lt hAB) (by linarith))
  have ht2 : ‖S A * ((((A + 1 : ℕ) : ℝ) ^ (-σ₁) : ℝ) : ℂ)‖ ≤ D * (A : ℝ) ^ (-(σ₁ - σ₀)) := by
    have hA1_pos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hA1_pos) _)]
    have hleA : ((A + 1 : ℕ) : ℝ) ^ (-σ₁) ≤ (A : ℝ) ^ (-σ₁) := by
      rw [Real.rpow_neg (le_of_lt hA1_pos), Real.rpow_neg (le_of_lt hA_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hA_pos _)
        (Real.rpow_le_rpow (le_of_lt hA_pos) (by exact_mod_cast Nat.le_succ A) (le_of_lt hσ₁))
    calc ‖S A‖ * ((A + 1 : ℕ) : ℝ) ^ (-σ₁)
        ≤ (D * (A : ℝ) ^ σ₀) * (A : ℝ) ^ (-σ₁) :=
          mul_le_mul (hS A le_rfl (le_of_lt hAB)) hleA (Real.rpow_nonneg (le_of_lt hA1_pos) _) (by positivity)
      _ = D * (A : ℝ) ^ (-(σ₁ - σ₀)) := by
          rw [mul_assoc, ← Real.rpow_add hA_pos]; congr 2; ring
  -- Bound the sum by a telescoping upper bound:
  -- `n^σ₀ * (n^(-σ₁) - (n+1)^(-σ₁)) ≤ (σ₁ / (σ₁ - σ₀)) * (n^(-(σ₁ - σ₀)) - (n+1)^(-(σ₁ - σ₀)))`!
  have ht3 : ‖∑ n ∈ Finset.Icc (A + 1) (B - 1),
      S n * ((((n : ℝ) ^ (-σ₁) : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ (-σ₁) : ℝ) : ℂ))‖ ≤
      D * (σ₁ / (σ₁ - σ₀)) * (A : ℝ) ^ (-(σ₁ - σ₀)) := by
    refine (norm_sum_le _ _).trans ?_
    -- For each `n ≥ 1`, use integral comparison `n^σ₀ * ∫_n^{n+1} σ₁ t^(-σ₁-1) dt ≤ ∫_n^{n+1} σ₁ t^(-(σ₁-σ₀)-1) dt`!
    have hterm : ∀ n ∈ Finset.Icc (A + 1) (B - 1),
        ‖S n * ((((n : ℝ) ^ (-σ₁) : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ (-σ₁) : ℝ) : ℂ))‖ ≤
          D * (σ₁ / (σ₁ - σ₀)) * ((n : ℝ) ^ (-(σ₁ - σ₀)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ₀))) := by
      intro n hn
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hn2 := (Finset.mem_Icc.mp hn).2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff_nn : 0 ≤ (n : ℝ) ^ (-σ₁) - ((n + 1 : ℕ) : ℝ) ^ (-σ₁) := by
        have hle : ((n + 1 : ℕ) : ℝ) ^ (-σ₁) ≤ (n : ℝ) ^ (-σ₁) := by
          rw [Real.rpow_neg (le_of_lt hn1_pos), Real.rpow_neg (le_of_lt hn_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
            (Real.rpow_le_rpow (le_of_lt hn_pos) (by exact_mod_cast Nat.le_succ n) (le_of_lt hσ₁))
        linarith
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
      have hkey : (n : ℝ) ^ σ₀ * ((n : ℝ) ^ (-σ₁) - ((n + 1 : ℕ) : ℝ) ^ (-σ₁)) ≤
          (σ₁ / (σ₁ - σ₀)) * ((n : ℝ) ^ (-(σ₁ - σ₀)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ₀))) := by
        -- Write both differences as integrals over `[n, n + 1]`.
        have hI1 : (n : ℝ) ^ (-σ₁) - ((n + 1 : ℕ) : ℝ) ^ (-σ₁) =
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), σ₁ * t ^ (-σ₁ - 1) := by
          have hd : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
              HasDerivAt (fun x : ℝ => -(x ^ (-σ₁))) (σ₁ * t ^ (-σ₁ - 1)) t := fun t ht => by
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at ht
            have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
            have h := (Real.hasDerivAt_rpow_const (p := -σ₁) (Or.inl (ne_of_gt ht_pos))).neg
            convert h using 1; ring
          have hc : ContinuousOn (fun t : ℝ => σ₁ * t ^ (-σ₁ - 1)) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)]
            exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
              (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hn_pos ht.1))))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
          linarith
        have hI2 : (n : ℝ) ^ (-(σ₁ - σ₀)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ₀)) =
            ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (σ₁ - σ₀) * t ^ (-(σ₁ - σ₀) - 1) := by
          have hd : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
              HasDerivAt (fun x : ℝ => -(x ^ (-(σ₁ - σ₀)))) ((σ₁ - σ₀) * t ^ (-(σ₁ - σ₀) - 1)) t := fun t ht => by
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at ht
            have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
            have h := (Real.hasDerivAt_rpow_const (p := -(σ₁ - σ₀)) (Or.inl (ne_of_gt ht_pos))).neg
            convert h using 1; ring
          have hc : ContinuousOn (fun t : ℝ => (σ₁ - σ₀) * t ^ (-(σ₁ - σ₀) - 1))
              (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)]
            exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
              (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hn_pos ht.1))))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
          linarith
        rw [hI1, hI2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ n) ?_ ?_ (fun t ht => ?_)
        · exact (continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hn_pos ht.1)))))).intervalIntegrable_of_Icc
            (by exact_mod_cast Nat.le_succ n)
        · exact (continuousOn_const.mul (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hn_pos ht.1)))))).intervalIntegrable_of_Icc
            (by exact_mod_cast Nat.le_succ n)
        · have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
          have hnt : (n : ℝ) ^ σ₀ ≤ t ^ σ₀ := Real.rpow_le_rpow (le_of_lt hn_pos) ht.1 (le_of_lt hσ₀)
          have hrhs : (σ₁ / (σ₁ - σ₀)) * ((σ₁ - σ₀) * t ^ (-(σ₁ - σ₀) - 1)) =
              t ^ σ₀ * (σ₁ * t ^ (-σ₁ - 1)) := by
            have hpow : t ^ σ₀ * t ^ (-σ₁ - 1) = t ^ (-(σ₁ - σ₀) - 1) := by
              rw [← Real.rpow_add ht_pos]; congr 1; ring
            have hne : σ₁ - σ₀ ≠ 0 := by linarith
            calc (σ₁ / (σ₁ - σ₀)) * ((σ₁ - σ₀) * t ^ (-(σ₁ - σ₀) - 1))
                = σ₁ * t ^ (-(σ₁ - σ₀) - 1) := by field_simp [hne]
              _ = σ₁ * (t ^ σ₀ * t ^ (-σ₁ - 1)) := by rw [hpow]
              _ = t ^ σ₀ * (σ₁ * t ^ (-σ₁ - 1)) := by ring
          rw [hrhs]
          exact mul_le_mul_of_nonneg_right hnt (by positivity)
      calc ‖S n‖ * ((n : ℝ) ^ (-σ₁) - ((n + 1 : ℕ) : ℝ) ^ (-σ₁))
          ≤ (D * (n : ℝ) ^ σ₀) * ((n : ℝ) ^ (-σ₁) - ((n + 1 : ℕ) : ℝ) ^ (-σ₁)) :=
            mul_le_mul_of_nonneg_right (hS n (by omega) (by omega)) hdiff_nn
        _ = D * ((n : ℝ) ^ σ₀ * ((n : ℝ) ^ (-σ₁) - ((n + 1 : ℕ) : ℝ) ^ (-σ₁))) := by ring
        _ ≤ D * ((σ₁ / (σ₁ - σ₀)) * ((n : ℝ) ^ (-(σ₁ - σ₀)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ₀)))) :=
            mul_le_mul_of_nonneg_left hkey hD
        _ = D * (σ₁ / (σ₁ - σ₀)) * ((n : ℝ) ^ (-(σ₁ - σ₀)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ₀))) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    -- Telescope `∑_{n = A+1}^{B-1} (g n - g (n+1)) ≤ g A`!
    have htele : (∑ n ∈ Finset.Icc (A + 1) (B - 1),
        ((n : ℝ) ^ (-(σ₁ - σ₀)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ₀)))) ≤ (A : ℝ) ^ (-(σ₁ - σ₀)) := by
      by_cases h1 : B - 1 < A + 1
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        exact Real.rpow_nonneg (le_of_lt hA_pos) _
      · have hle_ab : A + 1 ≤ B - 1 := by omega
        have hsum_t : ∀ m : ℕ, A + 1 ≤ m →
            (∑ n ∈ Finset.Icc (A + 1) m,
              ((n : ℝ) ^ (-(σ₁ - σ₀)) - ((n + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ₀)))) =
            ((A + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ₀)) - ((m + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ₀)) := by
          intro m hm
          induction m with
          | zero => omega
          | succ k ih =>
            by_cases hk : k < A + 1
            · have heq : k + 1 = A + 1 := by omega
              rw [heq, Finset.Icc_self, Finset.sum_singleton]
            · have hsp : Finset.Icc (A + 1) (k + 1) = insert (k + 1) (Finset.Icc (A + 1) k) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsp, Finset.sum_insert (by simp), ih (by omega)]; ring
        rw [hsum_t (B - 1) hle_ab]
        have hA1_pos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle1 : ((A + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ₀)) ≤ (A : ℝ) ^ (-(σ₁ - σ₀)) := by
          rw [Real.rpow_neg (le_of_lt hA1_pos), Real.rpow_neg (le_of_lt hA_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos hA_pos _)
            (Real.rpow_le_rpow (le_of_lt hA_pos) (by exact_mod_cast Nat.le_succ A) (by linarith))
        have hnn2 : 0 ≤ (((B - 1 + 1 : ℕ) : ℝ) ^ (-(σ₁ - σ₀))) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        linarith
    exact mul_le_mul_of_nonneg_left htele (mul_nonneg hD (div_nonneg (le_of_lt hσ₁) (by linarith)))
  have htri : ‖S B * (((B : ℝ) ^ (-σ₁) : ℝ) : ℂ) - S A * ((((A + 1 : ℕ) : ℝ) ^ (-σ₁) : ℝ) : ℂ) +
      ∑ n ∈ Finset.Icc (A + 1) (B - 1),
        S n * ((((n : ℝ) ^ (-σ₁) : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ (-σ₁) : ℝ) : ℂ))‖ ≤
      ‖S B * (((B : ℝ) ^ (-σ₁) : ℝ) : ℂ)‖ + ‖S A * ((((A + 1 : ℕ) : ℝ) ^ (-σ₁) : ℝ) : ℂ)‖ +
      ‖∑ n ∈ Finset.Icc (A + 1) (B - 1),
        S n * ((((n : ℝ) ^ (-σ₁) : ℝ) : ℂ) - ((((n + 1 : ℕ) : ℝ) ^ (-σ₁) : ℝ) : ℂ))‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  linarith

end InterfacesAndElementary

/-! ## Section 2: Lemma 2.2 (Principal-Character Rough Möbius Bound from `MobiusPNTBound`) -/

section Lemma22Principal

/-- Finite Euler-product upper bound for the smooth-integer sum:
for `Z ≥ 2`, `M_lim ≥ 1`, and `0 < η ≤ 1 / 2`, letting `P_Z = (Icc 1 ⌊Z⌋).filter Nat.Prime`,
`∑_{d ∈ Icc 1 M_lim, IsZSmooth Z d} d^(-(1 - η)) ≤ ∏_{p ∈ P_Z} (1 - p^(-(1 - η)))⁻¹`. -/
lemma smooth_sum_rpow_le_euler_prod {Z : ℝ} (_hZ : 2 ≤ Z) (M_lim : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    (∑ d ∈ (Finset.Icc 1 M_lim).filter (IsZSmooth Z), (d : ℝ) ^ (-(1 - η))) ≤
      ∏ p ∈ (Finset.Icc 1 (Nat.floor Z)).filter Nat.Prime,
        (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ := by
  let P_Z := (Finset.Icc 1 (Nat.floor Z)).filter Nat.Prime
  have h1m : 1 / 2 ≤ 1 - η := by linarith
  have h1m_pos : 0 < 1 - η := by linarith
  -- Bound each factor `(1 - p^(-(1-η)))⁻¹ ≥ ∑_{e = 0}^{M_lim} (p^e)^(-(1-η))`!
  have hgeom : ∀ p ∈ P_Z,
      (∑ e ∈ Finset.range (M_lim + 1), ((p ^ e : ℕ) : ℝ) ^ (-(1 - η))) ≤
        (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ := by
    intro p hp
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hr_lt1 : (p : ℝ) ^ (-(1 - η)) < 1 := by
      rw [Real.rpow_neg (by linarith)]
      have hgt1 : 1 < (p : ℝ) ^ (1 - η) := by
        calc (1 : ℝ) = (1 : ℝ) ^ (1 - η) := (Real.one_rpow _).symm
          _ < (p : ℝ) ^ (1 - η) := Real.rpow_lt_rpow zero_le_one (by linarith) h1m_pos
      exact inv_lt_one_of_one_lt₀ hgt1
    have hrew : ∀ e : ℕ, ((p ^ e : ℕ) : ℝ) ^ (-(1 - η)) = ((p : ℝ) ^ (-(1 - η))) ^ e := fun e => by
      push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm,
        Real.rpow_mul (by linarith), Real.rpow_natCast]
    simp_rw [hrew]
    rw [geom_sum_eq (ne_of_lt hr_lt1)]
    have hnum_le : 1 - ((p : ℝ) ^ (-(1 - η))) ^ (M_lim + 1) ≤ 1 := by
      have : 0 ≤ ((p : ℝ) ^ (-(1 - η))) ^ (M_lim + 1) := pow_nonneg (Real.rpow_nonneg (by linarith) _) _
      linarith
    have hden_pos : 0 < 1 - (p : ℝ) ^ (-(1 - η)) := by linarith
    have hflip : (((p : ℝ) ^ (-(1 - η))) ^ (M_lim + 1) - 1) / ((p : ℝ) ^ (-(1 - η)) - 1) =
        (1 - ((p : ℝ) ^ (-(1 - η))) ^ (M_lim + 1)) / (1 - (p : ℝ) ^ (-(1 - η))) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hflip, div_eq_mul_inv]
    calc (1 - ((p : ℝ) ^ (-(1 - η))) ^ (M_lim + 1)) * (1 - (p : ℝ) ^ (-(1 - η)))⁻¹
        ≤ 1 * (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ :=
          mul_le_mul_of_nonneg_right hnum_le (inv_nonneg.mpr (le_of_lt hden_pos))
      _ = (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ := one_mul _
  -- Expand the product of finite geometric sums over `Fintype.piFinset` and inject `d ↦ d.factorization`!
  let E_pi := P_Z.pi (fun _ => Finset.range (M_lim + 1))
  have hprod_ge : (∑ d ∈ (Finset.Icc 1 M_lim).filter (IsZSmooth Z), (d : ℝ) ^ (-(1 - η))) ≤
      ∏ p ∈ P_Z, ∑ e ∈ Finset.range (M_lim + 1), ((p ^ e : ℕ) : ℝ) ^ (-(1 - η)) := by
    rw [Finset.prod_sum]
    -- Map each `d ∈ (Icc 1 M_lim).filter (IsZSmooth Z)` injectively to `fun p _ => d.factorization p ∈ E_pi`!
    let φ : ℕ → (p : ℕ) → p ∈ P_Z → ℕ := fun d p _ => d.factorization p
    have hmaps : ∀ d ∈ (Finset.Icc 1 M_lim).filter (IsZSmooth Z), φ d ∈ E_pi := by
      intro d hd
      rw [Finset.mem_pi]
      intro p hp
      rw [Finset.mem_range]
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hdM : d ≤ M_lim := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hpow_le : p ^ d.factorization p ≤ d :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p)
      have hlt : d.factorization p < p ^ d.factorization p := Nat.lt_pow_self hpr.one_lt
      dsimp only [φ]
      omega
    have hinj : Set.InjOn φ (((Finset.Icc 1 M_lim).filter (IsZSmooth Z) : Finset ℕ) : Set ℕ) := by
      intro d₁ h1 d₂ h2 heq
      have hd1_ne : d₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1; omega
      have hd2_ne : d₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
      have hsub1 : d₁.primeFactors ⊆ P_Z := fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hle := (Finset.mem_filter.mp h1).2 p hpr (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_floor hle⟩, hpr⟩
      have hsub2 : d₂.primeFactors ⊆ P_Z := fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hle := (Finset.mem_filter.mp h2).2 p hpr (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_floor hle⟩, hpr⟩
      have hfac1 : d₁ = ∏ p ∈ P_Z, p ^ d₁.factorization p := by
        calc d₁ = ∏ p ∈ d₁.primeFactors, p ^ d₁.factorization p := by
              have h := (Nat.prod_factorization_pow_eq_self hd1_ne).symm
              rwa [Finsupp.prod, Nat.support_factorization] at h
          _ = ∏ p ∈ P_Z, p ^ d₁.factorization p :=
              Finset.prod_subset hsub1 (fun p hpZ hp => by
                rw [Nat.factorization_eq_zero_of_not_dvd (fun hdvd => hp (Nat.mem_primeFactors.mpr
                  ⟨(Finset.mem_filter.mp hpZ).2, hdvd, hd1_ne⟩)), pow_zero])
      have hfac2 : d₂ = ∏ p ∈ P_Z, p ^ d₂.factorization p := by
        calc d₂ = ∏ p ∈ d₂.primeFactors, p ^ d₂.factorization p := by
              have h := (Nat.prod_factorization_pow_eq_self hd2_ne).symm
              rwa [Finsupp.prod, Nat.support_factorization] at h
          _ = ∏ p ∈ P_Z, p ^ d₂.factorization p :=
              Finset.prod_subset hsub2 (fun p hpZ hp => by
                rw [Nat.factorization_eq_zero_of_not_dvd (fun hdvd => hp (Nat.mem_primeFactors.mpr
                  ⟨(Finset.mem_filter.mp hpZ).2, hdvd, hd2_ne⟩)), pow_zero])
      rw [hfac1, hfac2]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hval : d₁.factorization p = d₂.factorization p := by
        have := congrFun (congrFun heq p) hp
        exact this
      rw [hval]
    have hterm_eq : ∀ d ∈ (Finset.Icc 1 M_lim).filter (IsZSmooth Z),
        (d : ℝ) ^ (-(1 - η)) = ∏ p ∈ P_Z.attach, ((p.1 ^ φ d p.1 p.2 : ℕ) : ℝ) ^ (-(1 - η)) := by
      intro d hd
      have hd_ne : d ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
      have hsub : d.primeFactors ⊆ P_Z := fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hle := (Finset.mem_filter.mp hd).2 p hpr (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_floor hle⟩, hpr⟩
      have hfac : d = ∏ p ∈ P_Z, p ^ d.factorization p := by
        calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
              have h := (Nat.prod_factorization_pow_eq_self hd_ne).symm
              rwa [Finsupp.prod, Nat.support_factorization] at h
          _ = ∏ p ∈ P_Z, p ^ d.factorization p :=
              Finset.prod_subset hsub (fun p hpZ hp => by
                rw [Nat.factorization_eq_zero_of_not_dvd (fun hdvd => hp (Nat.mem_primeFactors.mpr
                  ⟨(Finset.mem_filter.mp hpZ).2, hdvd, hd_ne⟩)), pow_zero])
      conv_lhs => rw [hfac, Nat.cast_prod, ← Real.finset_prod_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
      exact (Finset.prod_attach P_Z (fun p => ((p ^ d.factorization p : ℕ) : ℝ) ^ (-(1 - η)))).symm
    rw [Finset.sum_congr rfl hterm_eq]
    have hsum_img :
        (∑ d ∈ (Finset.Icc 1 M_lim).filter (IsZSmooth Z),
          ∏ p ∈ P_Z.attach, ((p.1 ^ φ d p.1 p.2 : ℕ) : ℝ) ^ (-(1 - η))) =
        ∑ f ∈ ((Finset.Icc 1 M_lim).filter (IsZSmooth Z)).image φ,
          ∏ p ∈ P_Z.attach, ((p.1 ^ f p.1 p.2 : ℕ) : ℝ) ^ (-(1 - η)) :=
      (Finset.sum_image (f := fun g : (p : ℕ) → p ∈ P_Z → ℕ =>
        ∏ p ∈ P_Z.attach, ((p.1 ^ g p.1 p.2 : ℕ) : ℝ) ^ (-(1 - η))) (fun d₁ h1 d₂ h2 h => hinj h1 h2 h)).symm
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun f hf => by rcases Finset.mem_image.mp hf with ⟨d, hd, rfl⟩; exact hmaps d hd)
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
  refine hprod_ge.trans (Finset.prod_le_prod (fun p _ =>
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)) hgeom)

/-- Explicit elementary bound on the Euler product `∏_{p ≤ Z} (1 - p^(-(1 - 1/log Z)))⁻¹`:
for `Z ≥ exp 2`, it is at most `256 * exp (2 * e * (1 + log Z))`. -/
lemma smooth_euler_prod_le {Z : ℝ} (hZ : Real.exp 2 ≤ Z) :
    (∏ p ∈ (Finset.Icc 1 (Nat.floor Z)).filter Nat.Prime,
      (1 - (p : ℝ) ^ (-(1 - (Real.log Z)⁻¹)))⁻¹) ≤
      256 * Real.exp (2 * Real.exp 1 * (1 + Real.log Z)) := by
  let P_Z := (Finset.Icc 1 (Nat.floor Z)).filter Nat.Prime
  let η : ℝ := (Real.log Z)⁻¹
  have hlogZ_ge2 : 2 ≤ Real.log Z := by
    have := Real.log_le_log (Real.exp_pos 2) hZ
    rwa [Real.log_exp] at this
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos 2) hZ
  have hη_pos : 0 < η := inv_pos.mpr (by linarith)
  have hη_le : η ≤ 1 / 2 := by
    dsimp only [η]; rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num; linarith
  -- Split `P_Z` into `p ≤ 7` (at most 4 primes: 2, 3, 5, 7) and `p > 7` (`p ≥ 11`).
  rw [← Finset.prod_filter_mul_prod_filter_not P_Z (fun p => p ≤ 7)]
  have hsmall : (∏ p ∈ P_Z.filter (fun p => p ≤ 7), (1 - (p : ℝ) ^ (-(1 - η)))⁻¹) ≤ 256 := by
    have hfac : ∀ p ∈ P_Z.filter (fun p => p ≤ 7), (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ ≤ 4 := by
      intro p hp
      have hpr : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hpow_le : (p : ℝ) ^ (-(1 - η)) ≤ 3 / 4 := by
        rw [Real.rpow_neg (by linarith)]
        have hge : (4 / 3 : ℝ) ≤ (p : ℝ) ^ (1 - η) := by
          have hsq : ((4 / 3 : ℝ) ^ (2 : ℕ)) ≤ (2 : ℝ) := by norm_num
          have h2le : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (p : ℝ) ^ (1 - η) :=
            (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)).trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          have h43 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by
            have h1 := Real.rpow_le_rpow (by norm_num) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
            norm_num at h1; exact h1
          linarith
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) hge
        norm_num at hinv; exact hinv
      have hden_ge : (1 / 4 : ℝ) ≤ 1 - (p : ℝ) ^ (-(1 - η)) := by linarith
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hden_ge
      rw [show ((1 / 4 : ℝ)⁻¹) = 4 by norm_num] at hinv
      exact hinv
    have hcard : (P_Z.filter (fun p => p ≤ 7)).card ≤ 4 := by
      have hsub : P_Z.filter (fun p => p ≤ 7) ⊆ {2, 3, 5, 7} := by
        intro p hp
        have hpr : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hle7 : p ≤ 7 := (Finset.mem_filter.mp hp).2
        have h2 : 2 ≤ p := hpr.two_le
        have h4 : p ≠ 4 := fun h => by subst h; norm_num at hpr
        have h6 : p ≠ 6 := fun h => by subst h; norm_num at hpr
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact (Finset.card_le_card hsub).trans (by decide)
    calc (∏ p ∈ P_Z.filter (fun p => p ≤ 7), (1 - (p : ℝ) ^ (-(1 - η)))⁻¹)
        ≤ ∏ _p ∈ P_Z.filter (fun p => p ≤ 7), (4 : ℝ) :=
          Finset.prod_le_prod (fun p hp => inv_nonneg.mpr (by
            have hpr : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
            have hle1 : (p : ℝ) ^ (-(1 - η)) ≤ 1 := by
              rw [Real.rpow_neg (by linarith)]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hp1 (by linarith))
            linarith)) hfac
      _ = (4 : ℝ) ^ (P_Z.filter (fun p => p ≤ 7)).card := by rw [Finset.prod_const]
      _ ≤ (4 : ℝ) ^ (4 : ℕ) := pow_le_pow_right₀ (by norm_num) hcard
      _ = 256 := by norm_num
  have hbig : (∏ p ∈ P_Z.filter (fun p => ¬ p ≤ 7), (1 - (p : ℝ) ^ (-(1 - η)))⁻¹) ≤
      Real.exp (2 * Real.exp 1 * (1 + Real.log Z)) := by
    have hfac : ∀ p ∈ P_Z.filter (fun p => ¬ p ≤ 7),
        (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ ≤ Real.exp (2 * Real.exp 1 * (p : ℝ)⁻¹) := by
      intro p hp
      have hpZ := (Finset.mem_filter.mp hp).1
      have hpr : Nat.Prime p := (Finset.mem_filter.mp hpZ).2
      have hp_gt7 : 7 < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hp_ge8 : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 8 ≤ p by omega)
      have hp_leZ : (p : ℝ) ≤ Z :=
        (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpZ).1).2 : (p : ℝ) ≤ (Nat.floor Z : ℝ)).trans
          (Nat.floor_le (le_of_lt hZ_pos))
      have hp_eta : (p : ℝ) ^ η ≤ Real.exp 1 := by
        calc (p : ℝ) ^ η ≤ Z ^ η := Real.rpow_le_rpow (by linarith) hp_leZ (le_of_lt hη_pos)
          _ = Real.exp (Real.log Z * (Real.log Z)⁻¹) := by rw [Real.rpow_def_of_pos hZ_pos]
          _ = Real.exp 1 := by rw [mul_inv_cancel₀ (by linarith)]
      have hterm_le : (p : ℝ) ^ (-(1 - η)) ≤ Real.exp 1 * (p : ℝ)⁻¹ := by
        rw [show -(1 - η) = (-1 : ℝ) + η by ring, Real.rpow_add (by linarith),
            Real.rpow_neg_one, mul_comm]
        exact mul_le_mul_of_nonneg_right hp_eta (inv_nonneg.mpr (by linarith))
      have hterm_half : (p : ℝ) ^ (-(1 - η)) ≤ 1 / 2 := by
        have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h1 : Real.exp 1 * (p : ℝ)⁻¹ ≤ 3 * (8 : ℝ)⁻¹ :=
          mul_le_mul (le_of_lt he3) (inv_anti₀ (by norm_num) hp_ge8) (by positivity) (by norm_num)
        linarith
      -- For `0 ≤ x ≤ 1/2`, `(1 - x)⁻¹ ≤ 1 + 2 x ≤ exp (2 x)`!
      have hx_nn : 0 ≤ (p : ℝ) ^ (-(1 - η)) := Real.rpow_nonneg (by linarith) _
      have h1mx_pos : 0 < 1 - (p : ℝ) ^ (-(1 - η)) := by linarith
      have hinv_le : (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ ≤ 1 + 2 * (p : ℝ) ^ (-(1 - η)) := by
        rw [inv_le_iff_one_le_mul₀' h1mx_pos]
        nlinarith
      calc (1 - (p : ℝ) ^ (-(1 - η)))⁻¹
          ≤ 1 + 2 * (p : ℝ) ^ (-(1 - η)) := hinv_le
        _ ≤ Real.exp (2 * (p : ℝ) ^ (-(1 - η))) := by linarith [Real.add_one_le_exp (2 * (p : ℝ) ^ (-(1 - η)))]
        _ ≤ Real.exp (2 * (Real.exp 1 * (p : ℝ)⁻¹)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hterm_le (by norm_num))
        _ = Real.exp (2 * Real.exp 1 * (p : ℝ)⁻¹) := by ring_nf
    calc (∏ p ∈ P_Z.filter (fun p => ¬ p ≤ 7), (1 - (p : ℝ) ^ (-(1 - η)))⁻¹)
        ≤ ∏ p ∈ P_Z.filter (fun p => ¬ p ≤ 7), Real.exp (2 * Real.exp 1 * (p : ℝ)⁻¹) :=
          Finset.prod_le_prod (fun p hp => inv_nonneg.mpr (by
            have hpr : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
            have hle1 : (p : ℝ) ^ (-(1 - η)) ≤ 1 := by
              rw [Real.rpow_neg (by linarith)]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hp1 (by linarith))
            linarith)) hfac
      _ = Real.exp (∑ p ∈ P_Z.filter (fun p => ¬ p ≤ 7), 2 * Real.exp 1 * (p : ℝ)⁻¹) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (2 * Real.exp 1 * (1 + Real.log Z)) := by
          apply Real.exp_le_exp.mpr
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : P_Z.filter (fun p => ¬ p ≤ 7) ⊆ Finset.Icc 1 (Nat.floor Z) :=
            (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          have hfl_ge1 : 1 ≤ Nat.floor Z := Nat.le_floor (by
            have h1 : (1 : ℝ) < Real.exp 2 := by
              rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
            rw [Nat.cast_one]; linarith)
          have hsum_le := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            (harmonic_sum_le_one_add_log hfl_ge1)
          have hlog_le : Real.log (Nat.floor Z : ℝ) ≤ Real.log Z :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le (le_of_lt hZ_pos))
          linarith
  exact mul_le_mul hsmall hbig (Finset.prod_nonneg (fun p hp => inv_nonneg.mpr (by
    have hpr : Nat.Prime p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
    have hle1 : (p : ℝ) ^ (-(1 - η)) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hp1 (by linarith))
    linarith))) (by norm_num)

private lemma re2_lemma22_small_d_bound
    {C_B B₀ A' D_u C_N C_X M M₁ M₂ L u : ℝ} {N : ℕ}
    (hCN : 1 ≤ C_N) (hCX : 1 ≤ C_X) (hDu_ge1 : 1 ≤ D_u) (hA' : 0 < A')
    (hCB_nn : 0 ≤ C_B) (hB₀_eq : B₀ = A' + D_u + 2)
    (hCB : ∀ y : ℝ, 2 ≤ y → ‖∑ n ∈ Finset.Icc 1 (Nat.floor y), ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
      C_B * y * (Real.log y) ^ (-B₀))
    (hN2 : 2 ≤ N) (hL200 : 200 ≤ L) (hlogCX_L : Real.log (2 * C_X) ≤ L)
    (hlogN : Real.log (N : ℝ) ≤ C_N * L) (hM_leN : M ≤ C_X * (N : ℝ))
    (hM_ge_exp : Real.exp (L / 5) / 2 ≤ M) (hM_ge_e2 : Real.exp (L / 10) ≤ M)
    (hM_ge4 : 4 ≤ M) (hM₁_lo : M ≤ M₁) (hM₁₂ : M₁ ≤ M₂) (hM₂_hi : M₂ ≤ 2 * M) (hu_le : |u| ≤ 2 * L ^ D_u) :
    let A_nat : ℕ := Nat.floor M₁
    let B_nat : ℕ := Nat.floor M₂
    let D_cut : ℕ := Nat.floor (Real.sqrt M)
    let SmoothD := (Finset.Icc 1 B_nat).filter (IsZSmooth (omega27Z L))
    ‖∑ d ∈ SmoothD.filter (fun d => d ≤ D_cut),
        ((d : ℂ) ^ (Complex.I * (u : ℂ))) *
          ∑ n ∈ Finset.Icc (A_nat / d + 1) (B_nat / d),
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ((n : ℂ) ^ (Complex.I * (u : ℂ)))‖ ≤
      (2 * C_B * (20 : ℝ) ^ B₀ * 4 * (2 * C_N + 2)) * M * L ^ (-A') := by
  intro A_nat B_nat D_cut SmoothD
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hM_pos : 0 < M := by linarith
  refine (norm_sum_le _ _).trans ?_
  have hterm_d : ∀ d ∈ SmoothD.filter (fun d => d ≤ D_cut),
      ‖((d : ℂ) ^ (Complex.I * (u : ℂ))) *
        ∑ n ∈ Finset.Icc (A_nat / d + 1) (B_nat / d),
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ((n : ℂ) ^ (Complex.I * (u : ℂ)))‖ ≤
      (2 * C_B * (20 : ℝ) ^ B₀ * 4) * M * L ^ (-(A' + 1)) * (d : ℝ)⁻¹ := by
    intro d hd
    have hdS := (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdS).1).1
    have hd_le : d ≤ D_cut := (Finset.mem_filter.mp hd).2
    have hd_le_sq : (d : ℝ) ≤ Real.sqrt M :=
      (by exact_mod_cast hd_le : (d : ℝ) ≤ (D_cut : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg M))
    rw [norm_mul, norm_cpow_I_mul_nat (by omega) u, one_mul]
    by_cases hAdBd : A_nat / d < B_nat / d
    swap
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
    have hM_ge16 : 16 ≤ M := by
      have h16 : (16 : ℝ) ≤ Real.exp (L / 10) := by
        calc (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (L / 10) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hsq4 : 4 ≤ Real.sqrt M := by
      have := Real.sqrt_le_sqrt hM_ge16
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this; exact this
    have hAd_ge : Real.sqrt M / 2 ≤ ((A_nat / d : ℕ) : ℝ) := by
      have hA_ge : M - 1 ≤ (A_nat : ℝ) := by linarith [Nat.lt_floor_add_one M₁]
      have hdiv_ge : (A_nat : ℝ) / (d : ℝ) - 1 ≤ ((A_nat / d : ℕ) : ℝ) := by
        have hlt : A_nat < (A_nat / d + 1) * d := by
          rw [mul_comm]; exact Nat.lt_mul_div_succ A_nat (by omega)
        have hltR : (A_nat : ℝ) < (((A_nat / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have := (div_lt_iff₀ hd_pos).mpr hltR
        linarith
      have hsqM : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (le_of_lt hM_pos)
      have hMd : Real.sqrt M ≤ M / (d : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
        calc Real.sqrt M * (d : ℝ) ≤ Real.sqrt M * Real.sqrt M :=
              mul_le_mul_of_nonneg_left hd_le_sq (Real.sqrt_nonneg M)
          _ = M := hsqM
      have h1d : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd1) (Nat.cast_nonneg d)
      have hsub_ge : M / (d : ℝ) - 1 / (d : ℝ) ≤ (A_nat : ℝ) / (d : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right hA_ge (Nat.cast_nonneg d)
      linarith
    have hAd_ge2 : 2 ≤ A_nat / d := by
      have h2 : (2 : ℝ) ≤ ((A_nat / d : ℕ) : ℝ) := by linarith
      exact_mod_cast h2
    have hlog_Ad : L / 20 ≤ Real.log ((A_nat / d : ℕ) : ℝ) := by
      have h4e : 4 * Real.exp (L / 10) ≤ M := by
        have h8 : (8 : ℝ) ≤ Real.exp (L / 10) := by
          calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp (L / 10) := Real.exp_le_exp.mpr (by linarith)
        have hmul : 8 * Real.exp (L / 10) ≤ Real.exp (L / 5) := by
          calc 8 * Real.exp (L / 10) ≤ Real.exp (L / 10) * Real.exp (L / 10) :=
                mul_le_mul_of_nonneg_right h8 (le_of_lt (Real.exp_pos _))
            _ = Real.exp (L / 5) := by rw [← Real.exp_add]; congr 1; ring
        linarith
      have hsq4e := Real.sqrt_le_sqrt h4e
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
          show L / 10 = (L / 20) * 2 by ring, Real.exp_mul,
          show Real.exp (L / 20) ^ (2 : ℝ) = (Real.exp (L / 20)) ^ (2 : ℕ) by exact Real.rpow_natCast _ 2,
          Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at hsq4e
      have h1 : Real.exp (L / 20) ≤ Real.sqrt M / 2 := by linarith
      have := Real.log_le_log (Real.exp_pos (L / 20)) (h1.trans hAd_ge)
      rwa [Real.log_exp] at this
    have hS_bd : ∀ k : ℕ, A_nat / d ≤ k → k ≤ B_nat / d →
        ‖∑ n ∈ Finset.Icc 1 k, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
          (C_B * (20 : ℝ) ^ B₀ * L ^ (-B₀)) * (k : ℝ) := by
      intro k hk1' _
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hAd_ge2.trans hk1')
      have hpnt := hCB (k : ℝ) hk2
      rw [Nat.floor_natCast] at hpnt
      have hlogk : L / 20 ≤ Real.log (k : ℝ) :=
        hlog_Ad.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < A_nat / d)) (by exact_mod_cast hk1'))
      have hrpow_le : (Real.log (k : ℝ)) ^ (-B₀) ≤ (20 : ℝ) ^ B₀ * L ^ (-B₀) := by
        have hB₀_pos : 0 < B₀ := by linarith
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (le_of_lt hL_pos)]
        have h1 : (L / 20) ^ B₀ ≤ (Real.log (k : ℝ)) ^ B₀ :=
          Real.rpow_le_rpow (by positivity) hlogk (le_of_lt hB₀_pos)
        have h2 := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) B₀) h1
        rw [Real.div_rpow (le_of_lt hL_pos) (by norm_num), inv_div, div_eq_mul_inv] at h2
        exact h2
      calc ‖∑ n ∈ Finset.Icc 1 k, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖
          ≤ C_B * (k : ℝ) * (Real.log (k : ℝ)) ^ (-B₀) := hpnt
        _ ≤ C_B * (k : ℝ) * ((20 : ℝ) ^ B₀ * L ^ (-B₀)) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = (C_B * (20 : ℝ) ^ B₀ * L ^ (-B₀)) * (k : ℝ) := by ring
    have habel := abel_sum_cpow_I_bound (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
      (by omega) hAdBd u (by positivity) hS_bd
    refine habel.trans ?_
    have h2u : 2 + |u| ≤ 4 * L ^ D_u := by
      have h1 : 1 ≤ L ^ D_u := Real.one_le_rpow hL1 (by linarith)
      linarith
    have hBd : ((B_nat / d : ℕ) : ℝ) ≤ 2 * M * (d : ℝ)⁻¹ := by
      have h1 : ((B_nat / d : ℕ) : ℝ) ≤ (B_nat : ℝ) / (d : ℝ) := Nat.cast_div_le
      have h2 : (B_nat : ℝ) ≤ 2 * M := (Nat.floor_le (by linarith)).trans hM₂_hi
      rw [← div_eq_mul_inv]
      exact h1.trans (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg d))
    have hpow_comb : L ^ (-B₀) * L ^ D_u = L ^ (-(A' + 2)) := by
      rw [← Real.rpow_add hL_pos]; congr 1; linarith
    have hpow_le : L ^ (-(A' + 2)) ≤ L ^ (-(A' + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc C_B * (20 : ℝ) ^ B₀ * L ^ (-B₀) * (2 + |u|) * ((B_nat / d : ℕ) : ℝ)
        ≤ C_B * (20 : ℝ) ^ B₀ * L ^ (-B₀) * (4 * L ^ D_u) * (2 * M * (d : ℝ)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2u (by positivity)) hBd (Nat.cast_nonneg _) (by positivity)
      _ = (2 * C_B * (20 : ℝ) ^ B₀ * 4) * M * (L ^ (-B₀) * L ^ D_u) * (d : ℝ)⁻¹ := by ring
      _ ≤ (2 * C_B * (20 : ℝ) ^ B₀ * 4) * M * L ^ (-(A' + 1)) * (d : ℝ)⁻¹ := by
          rw [hpow_comb]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
  refine (Finset.sum_le_sum hterm_d).trans ?_
  rw [← Finset.mul_sum]
  have hharm : (∑ d ∈ SmoothD.filter (fun d => d ≤ D_cut), (d : ℝ)⁻¹) ≤ (2 * C_N + 2) * L := by
    have hsq2 : 2 ≤ Real.sqrt M := by
      have := Real.sqrt_le_sqrt hM_ge4
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this; exact this
    have hDcut1 : 1 ≤ D_cut := Nat.le_floor (by rw [Nat.cast_one]; linarith)
    have hsub : SmoothD.filter (fun d => d ≤ D_cut) ⊆ Finset.Icc 1 D_cut := fun d hd =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1,
        (Finset.mem_filter.mp hd).2⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (harmonic_sum_le_one_add_log hDcut1)
    have hlogM_le : Real.log (D_cut : ℝ) ≤ (C_N + 1) * L := by
      have hDc_le : (D_cut : ℝ) ≤ M := by
        have h1' : (D_cut : ℝ) ≤ Real.sqrt M := Nat.floor_le (Real.sqrt_nonneg M)
        have h2' : Real.sqrt M ≤ M := by
          have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (le_of_lt hM_pos)
          have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ Real.sqrt M) (Real.sqrt_nonneg M)
          linarith
        linarith
      have hM_le2 : M ≤ (2 * C_X) * (N : ℝ) := by linarith
      calc Real.log (D_cut : ℝ)
          ≤ Real.log ((2 * C_X) * (N : ℝ)) := Real.log_le_log (Nat.cast_pos.mpr (by omega)) (hDc_le.trans hM_le2)
        _ = Real.log (2 * C_X) + Real.log (N : ℝ) :=
            Real.log_mul (by positivity) (Nat.cast_pos.mpr (by omega)).ne'
        _ ≤ L + C_N * L := add_le_add hlogCX_L hlogN
        _ = (C_N + 1) * L := by ring
    have hCNL_nn : 0 ≤ C_N * L := by positivity
    linarith
  have hpow_cancel : L ^ (-(A' + 1)) * L = L ^ (-A') := by
    calc L ^ (-(A' + 1)) * L = L ^ (-(A' + 1)) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = L ^ (-(A' + 1) + 1) := (Real.rpow_add hL_pos _ _).symm
      _ = L ^ (-A') := by congr 1; ring
  calc (2 * C_B * (20 : ℝ) ^ B₀ * 4) * M * L ^ (-(A' + 1)) *
        ∑ d ∈ SmoothD.filter (fun d => d ≤ D_cut), (d : ℝ)⁻¹
      ≤ (2 * C_B * (20 : ℝ) ^ B₀ * 4) * M * L ^ (-(A' + 1)) * ((2 * C_N + 2) * L) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = (2 * C_B * (20 : ℝ) ^ B₀ * 4 * (2 * C_N + 2)) * M * (L ^ (-(A' + 1)) * L) := by ring
    _ = (2 * C_B * (20 : ℝ) ^ B₀ * 4 * (2 * C_N + 2)) * M * L ^ (-A') := by rw [hpow_cancel]

private lemma re2_lemma22_big_d_bound
    {A' M M₁ M₂ L u : ℝ} (hL200 : 200 ≤ L) (hM_ge4 : 4 ≤ M)
    (hlogM_ge : L / 10 ≤ Real.log M) (hZ_ge_e2 : Real.exp 2 ≤ omega27Z L)
    (hM₁_lo : M ≤ M₁) (hM₁₂ : M₁ ≤ M₂) (hM₂_hi : M₂ ≤ 2 * M)
    (hL_dom : (200 * Real.exp 1) ^ ((1 : ℝ) / 0.52) ≤ L)
    (hLrk : Real.exp (-((1 / 50 : ℝ) * L ^ (0.76 : ℝ))) ≤ L ^ (-A')) :
    let A_nat : ℕ := Nat.floor M₁
    let B_nat : ℕ := Nat.floor M₂
    let D_cut : ℕ := Nat.floor (Real.sqrt M)
    let SmoothD := (Finset.Icc 1 B_nat).filter (IsZSmooth (omega27Z L))
    ‖∑ d ∈ SmoothD.filter (fun d => ¬ d ≤ D_cut),
        ((d : ℂ) ^ (Complex.I * (u : ℂ))) *
          ∑ n ∈ Finset.Icc (A_nat / d + 1) (B_nat / d),
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ((n : ℂ) ^ (Complex.I * (u : ℂ)))‖ ≤
      (3 * 256) * M * L ^ (-A') := by
  intro A_nat B_nat D_cut SmoothD
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hM_pos : 0 < M := by linarith
  let η : ℝ := (Real.log (omega27Z L))⁻¹
  have hlogZ : Real.log (omega27Z L) = L ^ (0.24 : ℝ) := Real.log_exp _
  have hlogZ_ge2 : 2 ≤ Real.log (omega27Z L) := by
    have := Real.log_le_log (Real.exp_pos 2) hZ_ge_e2; rwa [Real.log_exp] at this
  have hη_pos : 0 < η := inv_pos.mpr (by linarith)
  have hη_le : η ≤ 1 / 2 := by
    dsimp only [η]; rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num; linarith
  refine (norm_sum_le _ _).trans ?_
  have hterm_d : ∀ d ∈ SmoothD.filter (fun d => ¬ d ≤ D_cut),
      ‖((d : ℂ) ^ (Complex.I * (u : ℂ))) *
        ∑ n ∈ Finset.Icc (A_nat / d + 1) (B_nat / d),
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ((n : ℂ) ^ (Complex.I * (u : ℂ)))‖ ≤
      3 * M * (Real.sqrt M) ^ (-η) * (d : ℝ) ^ (-(1 - η)) := by
    intro d hd
    have hdS := (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdS).1).1
    have hd_gt : D_cut < d := Nat.lt_of_not_ge (Finset.mem_filter.mp hd).2
    have hd_gt_sq : Real.sqrt M < (d : ℝ) := by
      have h1 : Real.sqrt M < (D_cut : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (D_cut : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd_gt
      linarith
    rw [norm_mul, norm_cpow_I_mul_nat (by omega) u, one_mul]
    have hinner : ‖∑ n ∈ Finset.Icc (A_nat / d + 1) (B_nat / d),
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ((n : ℂ) ^ (Complex.I * (u : ℂ)))‖ ≤
        3 * M / (d : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ n ∈ Finset.Icc (A_nat / d + 1) (B_nat / d),
          ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) * ((n : ℂ) ^ (Complex.I * (u : ℂ)))‖ ≤ 1 := fun n hn => by
        have hn1 : 1 ≤ n := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Finset.mem_Icc.mp hn).1
        rw [norm_mul, norm_cpow_I_mul_nat (by omega) u, mul_one,
            Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
      have hle_Bd : ((B_nat / d + 1 - (A_nat / d + 1) : ℕ) : ℝ) ≤ ((B_nat / d : ℕ) : ℝ) := by
        exact_mod_cast (show B_nat / d + 1 - (A_nat / d + 1) ≤ B_nat / d by
          have := Nat.zero_le (A_nat / d); have := Nat.zero_le (B_nat / d); omega)
      have hBd : ((B_nat / d : ℕ) : ℝ) ≤ (B_nat : ℝ) / (d : ℝ) := Nat.cast_div_le
      have hB2M : (B_nat : ℝ) ≤ 2 * M := (Nat.floor_le (by linarith)).trans hM₂_hi
      calc ((B_nat / d + 1 - (A_nat / d + 1) : ℕ) : ℝ)
          ≤ (B_nat : ℝ) / (d : ℝ) := hle_Bd.trans hBd
        _ ≤ 2 * M / (d : ℝ) := div_le_div_of_nonneg_right hB2M (Nat.cast_nonneg d)
        _ ≤ 3 * M / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg d)
    refine hinner.trans ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hpow_le : (d : ℝ) ^ (-η) ≤ (Real.sqrt M) ^ (-η) := by
      rw [Real.rpow_neg (le_of_lt hd_pos), Real.rpow_neg (le_of_lt hsq_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hsq_pos _)
        (Real.rpow_le_rpow (le_of_lt hsq_pos) (le_of_lt hd_gt_sq) (le_of_lt hη_pos))
    have hd_eq : (d : ℝ)⁻¹ = (d : ℝ) ^ (-η) * (d : ℝ) ^ (-(1 - η)) := by
      rw [← Real.rpow_add hd_pos]; ring_nf; exact (Real.rpow_neg_one (d : ℝ)).symm
    calc 3 * M / (d : ℝ) = 3 * M * ((d : ℝ) ^ (-η) * (d : ℝ) ^ (-(1 - η))) := by rw [div_eq_mul_inv, hd_eq]
      _ ≤ 3 * M * ((Real.sqrt M) ^ (-η) * (d : ℝ) ^ (-(1 - η))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (le_of_lt hd_pos) _)) (by positivity)
      _ = 3 * M * (Real.sqrt M) ^ (-η) * (d : ℝ) ^ (-(1 - η)) := by ring
  refine (Finset.sum_le_sum hterm_d).trans ?_
  rw [← Finset.mul_sum]
  have hsum_sm : (∑ d ∈ SmoothD.filter (fun d => ¬ d ≤ D_cut), (d : ℝ) ^ (-(1 - η))) ≤
      256 * Real.exp (2 * Real.exp 1 * (1 + Real.log (omega27Z L))) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
      ((smooth_sum_rpow_le_euler_prod (by linarith [Real.add_one_le_exp (2 : ℝ)]) B_nat hη_pos hη_le).trans
        (smooth_euler_prod_le hZ_ge_e2))
  have hsq_exp : (Real.sqrt M) ^ (-η) ≤ Real.exp (-((1 / 20 : ℝ) * L ^ (0.76 : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hM_pos), Real.rpow_def_of_pos hM_pos]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log M * ((1 / 2) * -η) = -(Real.log M / (2 * L ^ (0.24 : ℝ))) := by
      dsimp only [η]; rw [hlogZ]; ring
    rw [h1]
    have h2 : (1 / 20 : ℝ) * L ^ (0.76 : ℝ) ≤ Real.log M / (2 * L ^ (0.24 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hpow : L ^ (0.76 : ℝ) * L ^ (0.24 : ℝ) = L := by
        rw [← Real.rpow_add hL_pos]; norm_num
      calc (1 / 20 : ℝ) * L ^ (0.76 : ℝ) * (2 * L ^ (0.24 : ℝ))
          = (1 / 10 : ℝ) * (L ^ (0.76 : ℝ) * L ^ (0.24 : ℝ)) := by ring
        _ = L / 10 := by rw [hpow]; ring
        _ ≤ Real.log M := hlogM_ge
    linarith
  have hdom_L : 2 * Real.exp 1 * (1 + L ^ (0.24 : ℝ)) ≤ (1 / 50 : ℝ) * L ^ (0.76 : ℝ) := by
    have h1L24 : 1 ≤ L ^ (0.24 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have hpow52 : 200 * Real.exp 1 ≤ L ^ (0.52 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hL_dom (by norm_num : (0 : ℝ) ≤ 0.52)
      rw [← Real.rpow_mul (by positivity), show ((1 : ℝ) / 0.52) * 0.52 = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hprod76 : L ^ (0.52 : ℝ) * L ^ (0.24 : ℝ) = L ^ (0.76 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; norm_num
    calc 2 * Real.exp 1 * (1 + L ^ (0.24 : ℝ))
        ≤ 2 * Real.exp 1 * (2 * L ^ (0.24 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 / 50 : ℝ) * ((200 * Real.exp 1) * L ^ (0.24 : ℝ)) := by ring
      _ ≤ (1 / 50 : ℝ) * (L ^ (0.52 : ℝ) * L ^ (0.24 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow52 (Real.rpow_nonneg (le_of_lt hL_pos) _)) (by norm_num)
      _ = (1 / 50 : ℝ) * L ^ (0.76 : ℝ) := by rw [hprod76]
  have hexp_comb : (Real.sqrt M) ^ (-η) * Real.exp (2 * Real.exp 1 * (1 + Real.log (omega27Z L))) ≤
      L ^ (-A') := by
    rw [hlogZ]
    calc (Real.sqrt M) ^ (-η) * Real.exp (2 * Real.exp 1 * (1 + L ^ (0.24 : ℝ)))
        ≤ Real.exp (-((1 / 20 : ℝ) * L ^ (0.76 : ℝ))) * Real.exp ((1 / 50 : ℝ) * L ^ (0.76 : ℝ)) :=
          mul_le_mul hsq_exp (Real.exp_le_exp.mpr hdom_L) (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-((3 / 100 : ℝ) * L ^ (0.76 : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((1 / 50 : ℝ) * L ^ (0.76 : ℝ))) :=
          Real.exp_le_exp.mpr (by
            have hpos76 : 0 ≤ L ^ (0.76 : ℝ) := Real.rpow_nonneg (le_of_lt hL_pos) _
            linarith)
      _ ≤ L ^ (-A') := hLrk
  calc 3 * M * (Real.sqrt M) ^ (-η) *
        ∑ d ∈ SmoothD.filter (fun d => ¬ d ≤ D_cut), (d : ℝ) ^ (-(1 - η))
      ≤ 3 * M * (Real.sqrt M) ^ (-η) *
          (256 * Real.exp (2 * Real.exp 1 * (1 + Real.log (omega27Z L)))) :=
        mul_le_mul_of_nonneg_left hsum_sm (by positivity)
    _ = (3 * 256) * M * ((Real.sqrt M) ^ (-η) * Real.exp (2 * Real.exp 1 * (1 + Real.log (omega27Z L)))) := by ring
    _ ≤ (3 * 256) * M * L ^ (-A') := mul_le_mul_of_nonneg_left hexp_comb (by positivity)

/-- **Lemma 2.2 (`paper/main.tex` eq. `(eq:principal-bound)`):**
assuming the classical unconditional PNT Möbius bound `MobiusPNTBound`, for every
`C_N, C_X ≥ 1`, `B_Mel ≥ 0`, `D_T ≥ 1`, and arbitrarily large target saving `A' > 0`,
there exist constants `C_pr ≥ 1` and `L₀ ≥ 2` such that for all `L ≥ L₀`, `x ≥ exp L`,
`log N ≤ C_N * L`, `M ≥ x^(1/5)/2`, `M ≤ C_X * N`, `1 ≤ k ≤ L^7`, `|t| ≤ L^D_T`,
and `α ∈ InMobiusCoeffClass N M (omega27Z L) B_Mel L`,
`‖re2Sseq M α (k * N) 1 t‖ ≤ C_pr * M * L ^ (-A')`. -/
theorem re2_lemma22_principal (hPNT : MobiusPNTBound)
    (C_N C_X B_Mel D_T A' : ℝ) (hCN : 1 ≤ C_N) (hCX : 1 ≤ C_X)
    (_hBMel : 0 ≤ B_Mel) (hDT : 1 ≤ D_T) (hA' : 0 < A') :
    ∃ (C_pr L₀ : ℝ), 1 ≤ C_pr ∧ 2 ≤ L₀ ∧
      ∀ {N k : ℕ} [NeZero N] [NeZero k], 2 ≤ N → 1 ≤ k →
        ∀ {M x L t : ℝ},
          L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
          x ^ ((1 : ℝ) / 5) / 2 ≤ M → M ≤ C_X * (N : ℝ) →
          (k : ℝ) ≤ L ^ (7 : ℝ) → |t| ≤ L ^ D_T →
          ∀ {α : ℕ → ℂ}, InMobiusCoeffClass N M (omega27Z L) B_Mel L α →
            ‖re2Sseq M α (k * N) 1 t‖ ≤ C_pr * M * L ^ (-A') := by
  let D_u : ℝ := max (2 * B_Mel) D_T
  have hDu_ge1 : 1 ≤ D_u := le_max_of_le_right hDT
  let B₀ : ℝ := A' + D_u + 2
  obtain ⟨C_B, hCB_nn, hCB⟩ := hPNT B₀
  -- Thresholds for exponential vs polynomial inequalities in `L`:
  obtain ⟨L_kZ, hLkZ2, hLkZ⟩ := exists_exp_neg_rpow_le_rpow_neg (c := 1) (α := (0.24 : ℝ))
    zero_lt_one (by norm_num) (A' + 9)
  obtain ⟨L_rank, hLrk2, hLrk⟩ := exists_exp_neg_rpow_le_rpow_neg (c := (1 : ℝ) / 50) (α := (0.76 : ℝ))
    (by norm_num) (by norm_num) A'
  obtain ⟨L_pow, hLpow2, hLpow⟩ := exists_exp_neg_rpow_le_rpow_neg (c := (1 : ℝ) / 20) (α := (1 : ℝ))
    (by norm_num) zero_lt_one (A' + 2)
  -- Also ensure `2 * e * (1 + L^0.24) ≤ (1/50) * L^0.76` (since `0.76 - 0.24 = 0.52 > 0`).
  let L_dom : ℝ := max 200 ((200 * Real.exp 1) ^ ((1 : ℝ) / 0.52) + 1)
  let L_log : ℝ := max 200 (20 * Real.log (2 * C_X) + 20)
  let L₀ : ℝ := max (max L_kZ L_rank) (max L_pow (max L_dom L_log))
  have hL₀_200 : 200 ≤ L₀ := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hL₀_2 : 2 ≤ L₀ := by linarith
  -- Choose `C_pr` large enough to absorb all three pieces (coprime removal, Rankin tail, PNT sum).
  let C_pnt_fac : ℝ := 2 * C_B * (20 : ℝ) ^ B₀ * 4 * (2 * C_N + 2)
  let C_pr : ℝ := max 1 (8 * C_N + 4 + 3 * 256 + C_pnt_fac)
  refine ⟨C_pr, L₀, le_max_left _ _, hL₀_2, ?_⟩
  intro N k _ _ hN2 hk1 M x L t hL hx_exp hlogN hMx hM_leN hkL ht α hα
  have hL200 : 200 ≤ L := hL₀_200.trans hL
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hM_ge_exp : Real.exp (L / 5) / 2 ≤ M := by
    have hx_pow : Real.exp (L / 5) ≤ x ^ ((1 : ℝ) / 5) := by
      have h1 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos L)) hx_exp (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.exp_mul] at h1
      simpa [div_eq_mul_inv] using h1
    linarith
  have hM_ge_e2 : Real.exp (L / 10) ≤ M := by
    -- Since `L ≥ 200`, `exp(L / 10) ≥ 2`, so `exp(L / 5) / 2 ≥ exp(L / 10)`.
    have h2le : (2 : ℝ) ≤ Real.exp (L / 10) := by
      calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Real.exp (L / 10) := Real.exp_le_exp.mpr (by linarith)
    have hmul : 2 * Real.exp (L / 10) ≤ Real.exp (L / 5) := by
      calc 2 * Real.exp (L / 10) ≤ Real.exp (L / 10) * Real.exp (L / 10) :=
            mul_le_mul_of_nonneg_right h2le (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L / 5) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hM_ge4 : 4 ≤ M := by
    have h4 : (4 : ℝ) ≤ Real.exp (L / 10) := by
      calc (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (L / 10) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hM_pos : 0 < M := by linarith
  have hlogM_ge : L / 10 ≤ Real.log M := by
    have := Real.log_le_log (Real.exp_pos (L / 10)) hM_ge_e2
    rwa [Real.log_exp] at this
  have hZ_ge_e2 : Real.exp 2 ≤ omega27Z L := by
    unfold omega27Z; apply Real.exp_le_exp.mpr
    have h2 : (2 : ℝ) ^ (4 : ℕ) ≤ L := by linarith
    have hpow := Real.rpow_le_rpow (by norm_num) (show (2 : ℝ) ^ (5 : ℕ) ≤ L by linarith) (by norm_num : (0 : ℝ) ≤ 0.24)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
    have h12 : (2 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) * 0.24) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((5 : ℝ) * 0.24) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith
  have hZ_pos : 0 < omega27Z L := Real.exp_pos _
  have hZ_ge1 : 1 ≤ omega27Z L := by
    have := Real.exp_pos 2; linarith [Real.add_one_le_exp (2 : ℝ)]
  have hLk_lt_Z : (k : ℝ) < omega27Z L := by
    have h1 := hLkZ L (((le_max_left _ _).trans (le_max_left _ _)).trans hL)
    have hZ_inv : (omega27Z L)⁻¹ = Real.exp (-(1 * L ^ (0.24 : ℝ))) := by
      unfold omega27Z; rw [← Real.exp_neg, one_mul]
    rw [← hZ_inv] at h1
    have hL9 : L ^ (-(A' + 9)) < L ^ (-(7 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    have hinv_lt : (omega27Z L)⁻¹ < (L ^ (7 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt hL_pos)]; exact lt_of_le_of_lt h1 hL9
    have hgt : L ^ (7 : ℝ) < omega27Z L := (inv_lt_inv₀ hZ_pos (Real.rpow_pos_of_pos hL_pos _)).mp hinv_lt
    linarith
  -- Unpack `α ∈ InMobiusCoeffClass N M (omega27Z L) B_Mel L`.
  rcases hα with ⟨M₁, M₂, v, hM₁_lo, hM₁₂, hM₂_hi, hv_le, hα_eq⟩
  let u : ℝ := v + t
  have hu_le : |u| ≤ 2 * L ^ D_u := by
    have hv' : |v| ≤ L ^ D_u := hv_le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
    have ht' : |t| ≤ L ^ D_u := ht.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _))
    calc |v + t| ≤ |v| + |t| := abs_add_le v t
      _ ≤ L ^ D_u + L ^ D_u := add_le_add hv' ht'
      _ = 2 * L ^ D_u := by ring
  let A_nat : ℕ := Nat.floor M₁
  let B_nat : ℕ := Nat.floor M₂
  -- Step 1: Rewrite `re2Sseq M α (k * N) 1 t` as `∑_{m ∈ Icc (A_nat + 1) B_nat, R_Z(m), (m,N)=1} μ(m) m^(i u)`.
  have hS_eq : re2Sseq M α (k * N) 1 t =
      ∑ m ∈ Finset.Icc (A_nat + 1) B_nat,
        if IsZRough (omega27Z L) m ∧ Nat.Coprime m N then
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (u : ℂ)))
        else 0 := by
    unfold re2Sseq
    have hsub : Finset.Icc (A_nat + 1) B_nat ⊆ Finset.Icc 1 (Nat.floor (2 * M)) := fun m hm => by
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hm2 := (Finset.mem_Icc.mp hm).2
      exact Finset.mem_Icc.mpr ⟨by omega, hm2.trans (Nat.floor_mono hM₂_hi)⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun m hm => ?_)
      have hm_lo : M₁ < (m : ℝ) := by
        have h1 : (A_nat + 1 : ℕ) ≤ m := (Finset.mem_Icc.mp hm).1
        have h2 : M₁ < (A_nat : ℝ) + 1 := Nat.lt_floor_add_one M₁
        have h3 : (A_nat : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
        linarith
      have hm_hi : (m : ℝ) ≤ M₂ :=
        (by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m : ℝ) ≤ (B_nat : ℝ)).trans (Nat.floor_le (by linarith))
      rw [hα_eq m]
      by_cases hcond : IsZRough (omega27Z L) m ∧ Nat.Coprime m N
      · rw [if_pos ⟨hm_lo, hm_hi, hcond.1, hcond.2⟩, if_pos hcond]
        have hcopk : Nat.Coprime m k := Nat.coprime_of_dvd (fun p hp hpm hpk => by
          have hpZ := hcond.1 p hp hpm
          have hpk' : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hpk
          linarith)
        have hcop_kN : Nat.Coprime m (k * N) := Nat.Coprime.mul_right hcopk hcond.2
        have h1val : (1 : DirichletCharacter ℂ (k * N)) (m : ZMod (k * N)) = 1 :=
          MulChar.one_apply ((ZMod.isUnit_iff_coprime m (k * N)).mpr hcop_kN)
        rw [h1val, mul_one, mul_assoc]
        congr 1
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
        have hmul : ((m : ℂ) ^ (Complex.I * (v : ℂ))) * ((m : ℂ) ^ (Complex.I * (t : ℂ))) =
            ((m : ℂ) ^ (Complex.I * (u : ℂ))) := by
          have h1 := cpow_I_mul_of_pos hm_pos v
          have h2 := cpow_I_mul_of_pos hm_pos t
          have h3 := cpow_I_mul_of_pos hm_pos u
          simp only [Complex.ofReal_natCast] at h1 h2 h3
          rw [h1, h2, h3, ← Complex.exp_add]; congr 1; dsimp only [u]; push_cast; ring
        exact hmul
      · rw [if_neg (fun h => hcond ⟨h.2.2.1, h.2.2.2⟩), if_neg hcond, zero_mul, zero_mul]
    · intro m hm hnot
      rw [hα_eq m]
      have hnot_int : ¬ (M₁ < (m : ℝ) ∧ (m : ℝ) ≤ M₂) := by
        rintro ⟨h1, h2⟩
        apply hnot
        refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h2⟩
        have hlt : A_nat < m := by
          have hfl : (A_nat : ℝ) ≤ M₁ := Nat.floor_le (by linarith)
          exact_mod_cast (lt_of_le_of_lt hfl h1)
        omega
      rw [if_neg (fun h => hnot_int ⟨h.1, h.2.1⟩), zero_mul, zero_mul]
  rw [hS_eq]
  -- If `B_nat ≤ A_nat`, the sum is empty and vanishes trivially.
  by_cases hAB : A_nat < B_nat
  swap
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
  -- Step 2: Remove `(m, N) = 1`!
  let S_noN : ℂ := ∑ m ∈ Finset.Icc (A_nat + 1) B_nat,
    if IsZRough (omega27Z L) m then
      ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (u : ℂ)))
    else 0
  have hrem_N : ‖(∑ m ∈ Finset.Icc (A_nat + 1) B_nat,
        if IsZRough (omega27Z L) m ∧ Nat.Coprime m N then
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (u : ℂ)))
        else 0) - S_noN‖ ≤ (8 * C_N + 4) * M * L ^ (-A') := by
    dsimp only [S_noN]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    let Bad := (Finset.Icc (A_nat + 1) B_nat).filter (fun m => IsZRough (omega27Z L) m ∧ ¬ Nat.Coprime m N)
    have hterm_le : ∀ m ∈ Finset.Icc (A_nat + 1) B_nat,
        ‖(if IsZRough (omega27Z L) m ∧ Nat.Coprime m N then
            ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (u : ℂ)))
          else 0) -
         (if IsZRough (omega27Z L) m then
            ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (u : ℂ)))
          else 0)‖ ≤ if m ∈ Bad then (1 : ℝ) else 0 := by
      intro m hm
      by_cases hr : IsZRough (omega27Z L) m
      · by_cases hc : Nat.Coprime m N
        · rw [if_pos ⟨hr, hc⟩, if_pos hr, sub_self, norm_zero, if_neg (by simp [Bad, hc])]
        · rw [if_neg (fun h => hc h.2), if_pos hr, zero_sub, norm_neg, if_pos (Finset.mem_filter.mpr ⟨hm, hr, hc⟩)]
          rw [norm_mul, norm_cpow_I_mul_nat (by have := (Finset.mem_Icc.mp hm).1; omega) u, mul_one,
              Complex.norm_intCast, ← Int.cast_abs]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
      · rw [if_neg (fun h => hr h.1), if_neg hr, sub_self, norm_zero, if_neg (by simp [Bad, hr])]
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    -- Every `m ∈ Bad` is divisible by some prime `p ∈ N.primeFactors` with `omega27Z L < p`.
    let P_N := N.primeFactors.filter (fun p : ℕ => omega27Z L < (p : ℝ))
    have hBad_sub : (Finset.Icc (A_nat + 1) B_nat).filter (fun m => m ∈ Bad) ⊆
        P_N.biUnion (fun p => (Finset.Icc 1 B_nat).filter (fun m => p ∣ m)) := by
      intro m hm
      have hB := (Finset.mem_filter.mp hm).2
      rcases Finset.mem_filter.mp hB with ⟨hmI, hrg, hnc⟩
      have hgt1 : 1 < Nat.gcd m N := by
        have hpos : 0 < Nat.gcd m N := Nat.gcd_pos_of_pos_right m (by omega)
        have hne1 : Nat.gcd m N ≠ 1 := hnc
        omega
      let p := Nat.minFac (Nat.gcd m N)
      have hpr : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hpN : p ∣ N := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpN, by omega⟩,
        hrg p hpr hpm⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hmI).1; omega,
          (Finset.mem_Icc.mp hmI).2⟩, hpm⟩⟩
    have hcard_le : (((Finset.Icc (A_nat + 1) B_nat).filter (fun m => m ∈ Bad)).card : ℝ) ≤
        ∑ p ∈ P_N, (2 * M / (p : ℝ)) := by
      have hc := (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
      have hcR : (((Finset.Icc (A_nat + 1) B_nat).filter (fun m => m ∈ Bad)).card : ℝ) ≤
          ∑ p ∈ P_N, (((Finset.Icc 1 B_nat).filter (fun m => p ∣ m)).card : ℝ) := by exact_mod_cast hc
      refine hcR.trans (Finset.sum_le_sum (fun p hp => ?_))
      have hpr : Nat.Prime p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      have hsub_mult : (Finset.Icc 1 B_nat).filter (fun m => p ∣ m) ⊆
          (Finset.Icc 1 (B_nat / p)).image (fun q => p * q) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmI, ⟨q, rfl⟩⟩
        have hq1 : 1 ≤ q := by
          have := (Finset.mem_Icc.mp hmI).1; nlinarith [hpr.pos]
        have hq2 : q ≤ B_nat / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by
          rw [mul_comm]; exact (Finset.mem_Icc.mp hmI).2)
        exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hq2⟩, rfl⟩
      have hcard_p : ((Finset.Icc 1 B_nat).filter (fun m => p ∣ m)).card ≤ B_nat / p :=
        (Finset.card_le_card hsub_mult).trans (Finset.card_image_le.trans (by
          rw [Nat.card_Icc]; have := Nat.zero_le (B_nat / p); omega))
      have hBp : ((B_nat / p : ℕ) : ℝ) ≤ (B_nat : ℝ) / (p : ℝ) := Nat.cast_div_le
      have hB2M : (B_nat : ℝ) ≤ 2 * M := (Nat.floor_le (by linarith)).trans hM₂_hi
      calc (((Finset.Icc 1 B_nat).filter (fun m => p ∣ m)).card : ℝ)
          ≤ ((B_nat / p : ℕ) : ℝ) := by exact_mod_cast hcard_p
        _ ≤ (B_nat : ℝ) / (p : ℝ) := hBp
        _ ≤ 2 * M / (p : ℝ) := div_le_div_of_nonneg_right hB2M (Nat.cast_nonneg p)
    refine hcard_le.trans ?_
    have hPN_card : (P_N.card : ℝ) ≤ 2 * C_N * L := by
      have h1 : (P_N.card : ℝ) ≤ (N.primeFactors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h2 := primeFactors_card_le_two_log (by omega : 1 ≤ N)
      linarith
    have hZ_inv_le : (omega27Z L)⁻¹ ≤ L ^ (-(A' + 9)) := by
      have h := hLkZ L (((le_max_left _ _).trans (le_max_left _ _)).trans hL)
      unfold omega27Z; rwa [← Real.exp_neg, ← one_mul (L ^ (0.24 : ℝ))]
    have hterm_Z : ∀ p ∈ P_N, 2 * M / (p : ℝ) ≤ 2 * M * L ^ (-(A' + 9)) := fun p hp => by
      have hpZ : omega27Z L < (p : ℝ) := (Finset.mem_filter.mp hp).2
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_anti₀ hZ_pos (le_of_lt hpZ)).trans hZ_inv_le) (by positivity)
    refine (Finset.sum_le_sum hterm_Z).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hL_pow_le : L * L ^ (-(A' + 9)) ≤ L ^ (-A') := by
      calc L * L ^ (-(A' + 9)) = L ^ (1 : ℝ) * L ^ (-(A' + 9)) := by rw [Real.rpow_one]
        _ = L ^ ((1 : ℝ) + -(A' + 9)) := (Real.rpow_add hL_pos _ _).symm
        _ ≤ L ^ (-A') := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc (P_N.card : ℝ) * (2 * M * L ^ (-(A' + 9)))
        ≤ (2 * C_N * L) * (2 * M * L ^ (-(A' + 9))) :=
          mul_le_mul_of_nonneg_right hPN_card (by positivity)
      _ = 4 * C_N * M * (L * L ^ (-(A' + 9))) := by ring
      _ ≤ 4 * C_N * M * L ^ (-A') := mul_le_mul_of_nonneg_left hL_pow_le (by positivity)
      _ ≤ (8 * C_N + 4) * M * L ^ (-A') := by
          have hnn : 0 ≤ M * L ^ (-A') := by positivity
          nlinarith
  -- Step 3: Apply `moebius_rough_eq_sum_smooth_divisors` to `S_noN` and swap the sum over `d`!
  let SmoothD := (Finset.Icc 1 B_nat).filter (IsZSmooth (omega27Z L))
  have hS_noN_swap : S_noN =
      ∑ d ∈ SmoothD, ((d : ℂ) ^ (Complex.I * (u : ℂ))) *
        ∑ n ∈ Finset.Icc (A_nat / d + 1) (B_nat / d),
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ((n : ℂ) ^ (Complex.I * (u : ℂ))) := by
    dsimp only [S_noN]
    have hrew : ∀ m ∈ Finset.Icc (A_nat + 1) B_nat,
        (if IsZRough (omega27Z L) m then
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (u : ℂ)))
        else 0) =
        ∑ d ∈ m.divisors.filter (IsZSmooth (omega27Z L)),
          ((ArithmeticFunction.moebius (m / d) : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (u : ℂ))) := by
      intro m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hid := moebius_rough_eq_sum_smooth_divisors (omega27Z L) hm1
      have hidC : (∑ d ∈ m.divisors.filter (IsZSmooth (omega27Z L)),
            ((ArithmeticFunction.moebius (m / d) : ℤ) : ℂ)) =
          if IsZRough (omega27Z L) m then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0 := by
        have h := congrArg (fun z : ℤ => (z : ℂ)) hid
        push_cast at h
        split_ifs at h ⊢ <;> simpa using h
      rw [← Finset.sum_mul, hidC]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hrew]
    -- Expand `d ∈ m.divisors.filter (IsZSmooth Z)` into `d ∈ SmoothD` with `d ∣ m` and swap sums!
    have hsub_d : ∀ m ∈ Finset.Icc (A_nat + 1) B_nat,
        (∑ d ∈ m.divisors.filter (IsZSmooth (omega27Z L)),
          ((ArithmeticFunction.moebius (m / d) : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (u : ℂ)))) =
        ∑ d ∈ SmoothD, if d ∣ m then
          ((ArithmeticFunction.moebius (m / d) : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (u : ℂ)))
        else 0 := by
      intro m hm
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [SmoothD, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hmB : m ≤ B_nat := (Finset.mem_Icc.mp hm).2
      constructor
      · rintro ⟨⟨hdm, _⟩, hsm⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdm (by omega), (Nat.le_of_dvd (by omega) hdm).trans hmB⟩, hsm⟩, hdm⟩
      · rintro ⟨⟨_, hsm⟩, hdm⟩
        exact ⟨⟨hdm, by omega⟩, hsm⟩
    rw [Finset.sum_congr rfl hsub_d, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun m _ => m / d)
      (fun m hm => by
        rcases Finset.mem_filter.mp hm with ⟨hmI, hdm⟩
        have hm1 := (Finset.mem_Icc.mp hmI).1
        have hm2 := (Finset.mem_Icc.mp hmI).2
        refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hm2⟩
        have hlt : A_nat / d < m / d := by
          rcases hdm with ⟨q, rfl⟩
          rw [Nat.mul_div_cancel_left q (by omega)]
          have : A_nat < d * q := by omega
          exact Nat.div_lt_of_lt_mul this
        dsimp only; omega)
      (fun m₁ h1 m₂ h2 heq => by
        have hd1' := (Finset.mem_filter.mp h1).2
        have hd2' := (Finset.mem_filter.mp h2).2
        dsimp only at heq
        rw [← Nat.mul_div_cancel' hd1', ← Nat.mul_div_cancel' hd2', heq])
      (fun n hn => by
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hn2 := (Finset.mem_Icc.mp hn).2
        refine ⟨d * n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d n⟩,
          Nat.mul_div_cancel_left n (by omega)⟩
        · have hge : A_nat < d * n := by
            have := Nat.lt_mul_div_succ A_nat (by omega : 0 < d)
            nlinarith
          omega
        · rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hn2)
      (fun m hm => by
        rcases Finset.mem_filter.mp hm with ⟨hmI, hdm⟩
        have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp hmI).1; omega
        have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm_pos hdm) (by omega)
        have hmul : m = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
        have hpow : ((m : ℂ) ^ (Complex.I * (u : ℂ))) =
            ((d : ℂ) ^ (Complex.I * (u : ℂ))) * (((m / d : ℕ) : ℂ) ^ (Complex.I * (u : ℂ))) := by
          conv_lhs => rw [hmul]
          exact cpow_I_mul_natCast_mul (by omega) hq_pos u
        rw [hpow]; ring)
  -- Step 4: Split `SmoothD` at `d ≤ ⌊√M⌋` vs `d > ⌊√M⌋`!
  let D_cut : ℕ := Nat.floor (Real.sqrt M)
  have hS_noN_bd : ‖S_noN‖ ≤ (3 * 256 + C_pnt_fac) * M * L ^ (-A') := by
    rw [hS_noN_swap, ← Finset.sum_filter_add_sum_filter_not SmoothD (fun d => d ≤ D_cut)]
    refine (norm_add_le _ _).trans ?_
    -- Piece 4a (`d > D_cut`, i.e., `d > √M`): via `re2_lemma22_big_d_bound`!
    have hL_dom : (200 * Real.exp 1) ^ ((1 : ℝ) / 0.52) ≤ L := by
      have h := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
      linarith
    have hBigD : ‖∑ d ∈ SmoothD.filter (fun d => ¬ d ≤ D_cut),
        ((d : ℂ) ^ (Complex.I * (u : ℂ))) *
          ∑ n ∈ Finset.Icc (A_nat / d + 1) (B_nat / d),
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ((n : ℂ) ^ (Complex.I * (u : ℂ)))‖ ≤
        (3 * 256) * M * L ^ (-A') :=
      re2_lemma22_big_d_bound hL200 hM_ge4 hlogM_ge hZ_ge_e2 hM₁_lo hM₁₂ hM₂_hi hL_dom
        (hLrk L (((le_max_right _ _).trans (le_max_left _ _)).trans hL))
    -- Piece 4b (`d ≤ D_cut`, i.e., `d ≤ √M`): via `re2_lemma22_small_d_bound`!
    have hlogCX_L : Real.log (2 * C_X) ≤ L := by
      have h := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
      linarith
    have hSmallD : ‖∑ d ∈ SmoothD.filter (fun d => d ≤ D_cut),
        ((d : ℂ) ^ (Complex.I * (u : ℂ))) *
          ∑ n ∈ Finset.Icc (A_nat / d + 1) (B_nat / d),
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ((n : ℂ) ^ (Complex.I * (u : ℂ)))‖ ≤
        C_pnt_fac * M * L ^ (-A') :=
      re2_lemma22_small_d_bound hCN hCX hDu_ge1 hA' hCB_nn rfl hCB hN2 hL200 hlogCX_L
        hlogN hM_leN hM_ge_exp hM_ge_e2 hM_ge4 hM₁_lo hM₁₂ hM₂_hi hu_le
    linarith
  -- Combine Step 2 (`hrem_N`) and Step 4 (`hS_noN_bd`)!
  have htri := norm_le_norm_add_norm_sub'
    (∑ m ∈ Finset.Icc (A_nat + 1) B_nat,
      if IsZRough (omega27Z L) m ∧ Nat.Coprime m N then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (u : ℂ)))
      else 0) S_noN
  have hC_le : 8 * C_N + 4 + 3 * 256 + C_pnt_fac ≤ C_pr := le_max_right _ _
  have hnn : 0 ≤ M * L ^ (-A') := by positivity
  calc ‖∑ m ∈ Finset.Icc (A_nat + 1) B_nat,
          if IsZRough (omega27Z L) m ∧ Nat.Coprime m N then
            ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (u : ℂ)))
          else 0‖
      ≤ ‖S_noN‖ + ‖(∑ m ∈ Finset.Icc (A_nat + 1) B_nat,
          if IsZRough (omega27Z L) m ∧ Nat.Coprime m N then
            ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (u : ℂ)))
          else 0) - S_noN‖ := htri
    _ ≤ (8 * C_N + 4 + 3 * 256 + C_pnt_fac) * M * L ^ (-A') := by linarith
    _ ≤ C_pr * M * L ^ (-A') := by
        have := mul_le_mul_of_nonneg_right hC_le hnn
        linarith

end Lemma22Principal

/-! ## Section 3: First-Principles Truncated Perron Inversion via Cauchy's Rectangle Theorem -/

section TruncatedPerron

/-- Elementary `arctan` integral on `[-a, b]`: for `T > 0`,
`∫ x in (-a)..b, T / (x^2 + T^2) = Real.arctan (b / T) + Real.arctan (a / T)`. -/
lemma integral_div_sq_add_sq {a b T : ℝ} (hT : 0 < T) :
    ∫ x in (-a)..b, T / (x ^ 2 + T ^ 2) = Real.arctan (b / T) + Real.arctan (a / T) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.arctan (t / T)) (T / (x ^ 2 + T ^ 2)) x := fun x => by
    have hlin : HasDerivAt (fun t : ℝ => t / T) T⁻¹ x := by
      simpa using (hasDerivAt_id x).div_const T
    have hcomp := (Real.hasDerivAt_arctan (x / T)).comp x hlin
    convert hcomp using 1
    have hTne : T ≠ 0 := ne_of_gt hT
    have hden : x ^ 2 + T ^ 2 ≠ 0 := by positivity
    field_simp [hTne, hden]
    ring
  have hc : Continuous (fun x : ℝ => T / (x ^ 2 + T ^ 2)) :=
    continuous_const.div (continuous_pow 2 |>.add continuous_const) (fun x => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable (-a) b),
      neg_div, Real.arctan_neg, sub_neg_eq_add]

/-- Odd integral vanishes on `[-T, T]`: `∫ y in (-T)..T, y / (a^2 + y^2) = 0`. -/
lemma integral_odd_div_sq_add_sq {a T : ℝ} :
    ∫ y in (-T)..T, y / (a ^ 2 + y ^ 2) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (f := fun y : ℝ => y / (a ^ 2 + y ^ 2)) (a := -T) (b := T)
  simp only [neg_neg, neg_sq, neg_div] at hcomp
  rw [intervalIntegral.integral_neg] at hcomp
  linarith

/-- **Exact Cauchy rectangle integral of `1 / s` around `[-R, c₀] × [-T, T]` (`R, c₀, T > 0`):**
evaluated directly in closed form via `arctan` + `Real.arctan_inv_of_pos`, giving `2 π i`! -/
lemma boundary_rect_integral_inv_eq {R c₀ T : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) (hT : 0 < T) :
    ((∫ x in (-R)..c₀, ((x : ℂ) + (-T : ℂ) * Complex.I)⁻¹) -
      (∫ x in (-R)..c₀, ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) +
      Complex.I • (∫ y in (-T)..T, ((c₀ : ℂ) + (y : ℂ) * Complex.I)⁻¹) -
      Complex.I • (∫ y in (-T)..T, ((-R : ℂ) + (y : ℂ) * Complex.I)⁻¹)) =
      2 * ↑π * Complex.I := by
  -- 1. Horizontal pair: `((x - iT)⁻¹ - (x + iT)⁻¹) = 2 i * T / (x^2 + T^2)` (real parts cancel pointwise!).
  have hhoriz : (∫ x in (-R)..c₀, ((x : ℂ) + (-T : ℂ) * Complex.I)⁻¹) -
      (∫ x in (-R)..c₀, ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) =
      2 * Complex.I * (((Real.arctan (c₀ / T) + Real.arctan (R / T) : ℝ) : ℂ)) := by
    have hc1 : Continuous (fun x : ℝ => ((x : ℂ) + (-T : ℂ) * Complex.I)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun x => by
        intro h0; have him := congrArg Complex.im h0; simp at him; linarith)
    have hc2 : Continuous (fun x : ℝ => ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun x => by
        intro h0; have him := congrArg Complex.im h0; simp at him; linarith)
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) c₀) (hc2.intervalIntegrable (-R) c₀)]
    have hpt : ∀ x : ℝ, ((x : ℂ) + (-T : ℂ) * Complex.I)⁻¹ - ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ =
        (2 * Complex.I) * (((T / (x ^ 2 + T ^ 2) : ℝ) : ℂ)) := fun x => by
      have h1 : (x : ℂ) - (T : ℂ) * Complex.I ≠ 0 := by
        intro h0; have him := congrArg Complex.im h0; simp at him; linarith
      have h2 : (x : ℂ) + (T : ℂ) * Complex.I ≠ 0 := by
        intro h0; have him := congrArg Complex.im h0; simp at him; linarith
      have h3 : ((x ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast at h3 ⊢
      have h1' : (x : ℂ) + -(T : ℂ) * Complex.I = (x : ℂ) - (T : ℂ) * Complex.I := by ring
      rw [h1']
      field_simp [h1, h2, h3]
      ring_nf; simp
    simp_rw [hpt]
    have hcm : (∫ x in (-R)..c₀, (2 * Complex.I) * (((T / (x ^ 2 + T ^ 2) : ℝ) : ℂ))) =
        (2 * Complex.I) * (∫ x in (-R)..c₀, (((T / (x ^ 2 + T ^ 2) : ℝ) : ℂ))) :=
      intervalIntegral.integral_const_mul _ _
    rw [hcm, intervalIntegral.integral_ofReal, integral_div_sq_add_sq hT]
  -- 2. Vertical side helper: for `a > 0`, `∫ y in (-T)..T, (a + y I)⁻¹ = 2 * arctan (T / a)`.
  have hvert : ∀ a : ℝ, 0 < a →
      (∫ y in (-T)..T, ((a : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
        (((2 * Real.arctan (T / a) : ℝ) : ℂ)) := by
    intro a ha
    have hpt : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
        (((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) - Complex.I * (((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) := fun y => by
      have h1 : (a : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith
      have h2 : ((a ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast at h2 ⊢
      field_simp [h1, h2]
      ring_nf; simp
    simp_rw [hpt]
    have hc1 : Continuous (fun y : ℝ => (((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp (continuous_const.div (continuous_const.add (continuous_pow 2))
        (fun y => by positivity))
    have hc2 : Continuous (fun y : ℝ => Complex.I * (((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div
        (continuous_const.add (continuous_pow 2)) (fun y => by positivity)))
    have hcm2 : (∫ y in (-T)..T, Complex.I * (((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ))) =
        Complex.I * (∫ y in (-T)..T, (((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ))) :=
      intervalIntegral.integral_const_mul _ _
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-T) T) (hc2.intervalIntegrable (-T) T),
        hcm2, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
        integral_odd_div_sq_add_sq, Complex.ofReal_zero, mul_zero, sub_zero]
    have hrew : (fun y : ℝ => a / (a ^ 2 + y ^ 2)) = fun y : ℝ => a / (y ^ 2 + a ^ 2) :=
      funext (fun y => by rw [add_comm])
    rw [hrew, integral_div_sq_add_sq ha]
    push_cast; ring
  have hv_right := hvert c₀ hc₀
  have hv_left : (∫ y in (-T)..T, ((-R : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
      -(((2 * Real.arctan (T / R) : ℝ) : ℂ)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ => ((-R : ℂ) + (y : ℂ) * Complex.I)⁻¹) (a := -T) (b := T)
    simp only [neg_neg] at hcomp
    rw [← hcomp]
    have hpt : ∀ y : ℝ, ((-R : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)⁻¹ = -(((R : ℂ) + (y : ℂ) * Complex.I)⁻¹) := fun y => by
      rw [← inv_neg]; congr 1; push_cast; ring
    simp_rw [hpt, intervalIntegral.integral_neg, hvert R hR]
  rw [hhoriz, hv_right, hv_left, smul_eq_mul, smul_eq_mul]
  -- Combine `arctan(x) + arctan(1/x) = π/2` for `x = c₀ / T > 0` and `x = R / T > 0`!
  have harc1 : ((Real.arctan (c₀ / T) : ℂ) + (Real.arctan (T / c₀) : ℂ)) = (π : ℂ) / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hc₀ hT)
    rw [inv_div] at h
    exact_mod_cast (by linarith : Real.arctan (c₀ / T) + Real.arctan (T / c₀) = π / 2)
  have harc2 : ((Real.arctan (R / T) : ℂ) + (Real.arctan (T / R) : ℂ)) = (π : ℂ) / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hR hT)
    rw [inv_div] at h
    exact_mod_cast (by linarith : Real.arctan (R / T) + Real.arctan (T / R) = π / 2)
  push_cast
  linear_combination (2 * Complex.I) * harc1 + (2 * Complex.I) * harc2

/-- **Single-term truncated Perron kernel bound (`paper/main.tex` line 389):**
for any `y > 0` with `y ≠ 1`, `c₀ > 0`, `T > 0`,
`‖(1 / (2 π)) * ∫ t in (-T)..T, (y : ℂ)^(c₀ + i t) / (c₀ + i t) - (if 1 < y then 1 else 0)‖ ≤ y^c₀ / (π * T * |Real.log y|)`. -/
lemma perron_single_term_bound {y c₀ T : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (hc₀ : 0 < c₀) (hT : 0 < T) :
    ‖(1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, ((y : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) -
      (if 1 < y then (1 : ℂ) else 0)‖ ≤
      y ^ c₀ / (π * T * |Real.log y|) := by
  have hlog_ne : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have h2pi_ne : (2 * ↑π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  -- Express `y^s` via `Complex.exp (s * log y)` (entire in `s`!).
  have hcpow_eq : ∀ s : ℂ, (y : ℂ) ^ s = Complex.exp (s * ((Real.log y : ℝ) : ℂ)) := fun s => by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hy)),
        ← Complex.ofReal_log (le_of_lt hy), mul_comm]
  have hnorm_y : ∀ s : ℂ, ‖(y : ℂ) ^ s‖ = y ^ s.re := fun s => by
    rw [hcpow_eq, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Real.rpow_def_of_pos hy, mul_comm]
  -- Prove bound via `≤ y^c₀ / (π * T * |log y|) + ε` for every `ε > 0` by taking `R` large!
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  by_cases hgt : 1 < y
  · -- Case `y > 1`: shift contour LEFT to `-R` (`R > 0` large), picking up residue `1` at `s = 0`!
    rw [if_pos hgt]
    have hlog_pos : 0 < Real.log y := Real.log_pos hgt
    -- Choose `R ≥ 1` so `(T / (π * R)) * y^(-R) ≤ ε`.
    let R : ℝ := max 1 (max (T / (π * ε)) (1 / Real.log y))
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR_ge1 : 1 ≤ R := le_max_left _ _
    -- Apply `integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` to
    -- `g(s) = if s = 0 then log y else (y^s - 1) / s` on `[-R, c₀] × [-T, T]` with `s_exc = {0}`!
    let g : ℂ → ℂ := fun s => if s = 0 then ((Real.log y : ℝ) : ℂ) else (Complex.exp (s * ((Real.log y : ℝ) : ℂ)) - 1) / s
    have hg_cont : ContinuousOn g (Set.uIcc (-R) c₀ ×ℂ Set.uIcc (-T) T) := by
      refine Continuous.continuousOn ?_
      rw [continuous_iff_continuousAt]
      intro s
      by_cases hs0 : s = 0
      · subst hs0
        have hderiv : HasDerivAt (fun z : ℂ => Complex.exp (z * ((Real.log y : ℝ) : ℂ))) ((Real.log y : ℝ) : ℂ) 0 := by
          have h1 : HasDerivAt (fun z : ℂ => z * ((Real.log y : ℝ) : ℂ)) ((Real.log y : ℝ) : ℂ) 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).mul_const ((Real.log y : ℝ) : ℂ)
          simpa using h1.cexp
        have htend := hderiv.tendsto_slope_zero
        rw [Metric.continuousAt_iff]
        intro δ hδ
        have h1 := (Metric.tendsto_nhdsWithin_nhds.mp htend) δ hδ
        rcases h1 with ⟨r, hr, hball⟩
        refine ⟨r, hr, fun z hz => ?_⟩
        by_cases hz0 : z = 0
        · subst hz0; simpa using hδ
        · have hmem : z ∈ ({0} : Set ℂ)ᶜ := hz0
          have hdist := hball hmem hz
          simp only [g, if_neg hz0, if_pos rfl]
          rw [div_eq_inv_mul]
          simpa [smul_eq_mul] using hdist
      · have hne_nhds : ∀ᶠ z in nhds s, z ≠ 0 := isOpen_ne.mem_nhds hs0
        have hc_div : ContinuousAt (fun z : ℂ => (Complex.exp (z * ((Real.log y : ℝ) : ℂ)) - 1) / z) s :=
          ((Complex.continuous_exp.comp (continuous_id.mul continuous_const)).sub continuous_const).continuousAt.div
            continuousAt_id hs0
        exact hc_div.congr (hne_nhds.mono (fun z hz => by simp [g, hz]))
    have hg_diff : ∀ s ∈ (Set.uIoo (-R) c₀ ×ℂ Set.uIoo (-T) T) \ ({0} : Set ℂ), DifferentiableAt ℂ g s := by
      intro s hs
      have hs0 : s ≠ 0 := fun h => hs.2 (Set.mem_singleton_iff.mpr h)
      have hne_nhds : ∀ᶠ z in nhds s, z ≠ 0 := isOpen_ne.mem_nhds hs0
      have hd : DifferentiableAt ℂ (fun z : ℂ => (Complex.exp (z * ((Real.log y : ℝ) : ℂ)) - 1) / z) s :=
        (((differentiableAt_id.mul (differentiableAt_const _)).cexp).sub (differentiableAt_const _)).div
          differentiableAt_id hs0
      exact hd.congr_of_eventuallyEq (hne_nhds.mono (fun z hz => by simp [g, hz]))
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      g (⟨-R, -T⟩ : ℂ) (⟨c₀, T⟩ : ℂ) ({0} : Set ℂ) (Set.countable_singleton 0) hg_cont hg_diff
    -- On all 4 boundary segments `s ≠ 0`, so `g s = y^s / s - s⁻¹`.
    have hsplit_int : ∀ (γ : ℝ → ℂ) (a b : ℝ),
        (∀ t : ℝ, γ t ≠ 0) → Continuous γ →
        (∫ t in a..b, g (γ t)) = (∫ t in a..b, (y : ℂ) ^ (γ t) / (γ t)) - (∫ t in a..b, (γ t)⁻¹) := by
      intro γ a b hne hcont
      have hpt : ∀ t : ℝ, g (γ t) = (y : ℂ) ^ (γ t) / (γ t) - (γ t)⁻¹ := fun t => by
        simp only [g, if_neg (hne t), hcpow_eq, sub_div, one_div]
      simp_rw [hpt]
      have hc1 : Continuous (fun t : ℝ => (y : ℂ) ^ (γ t) / (γ t)) := by
        simp_rw [hcpow_eq]
        exact (Complex.continuous_exp.comp (hcont.mul continuous_const)).div hcont hne
      have hc2 : Continuous (fun t : ℝ => (γ t)⁻¹) := hcont.inv₀ hne
      exact intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b)
    simp only [Complex.ofReal_neg] at hcauchy
    have hbot := hsplit_int (fun x : ℝ => (x : ℂ) + (-T : ℂ) * Complex.I) (-R) c₀
      (fun x h0 => by have := congrArg Complex.im h0; simp at this; linarith) (by fun_prop)
    have htop := hsplit_int (fun x : ℝ => (x : ℂ) + (T : ℂ) * Complex.I) (-R) c₀
      (fun x h0 => by have := congrArg Complex.im h0; simp at this; linarith) (by fun_prop)
    have hright := hsplit_int (fun t : ℝ => (c₀ : ℂ) + (t : ℂ) * Complex.I) (-T) T
      (fun t h0 => by have := congrArg Complex.re h0; simp at this; linarith) (by fun_prop)
    have hleft := hsplit_int (fun t : ℝ => (-R : ℂ) + (t : ℂ) * Complex.I) (-T) T
      (fun t h0 => by have := congrArg Complex.re h0; simp at this; linarith) (by fun_prop)
    have hinv_rect := boundary_rect_integral_inv_eq hR_pos hc₀ hT
    -- Rearrange `hcauchy` + `hinv_rect`:
    -- `(1 / (2 π)) * ∫_{-T}^T y^(c₀ + it) / (c₀ + it) - 1 = (1/(2π)) * (I_left + i * I_bot - i * I_top)`!
    have hdiff_eq :
        (1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, ((y : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) - 1 =
        (1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, ((y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I)) / ((-R : ℂ) + (t : ℂ) * Complex.I)) +
        (Complex.I / (2 * ↑π : ℂ)) * (∫ x in (-R)..c₀, ((y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I)) / ((x : ℂ) + (-T : ℂ) * Complex.I)) -
        (Complex.I / (2 * ↑π : ℂ)) * (∫ x in (-R)..c₀, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) := by
      have hcomb :
          (∫ x in (-R)..c₀, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) / ((x : ℂ) + (-T : ℂ) * Complex.I)) -
          (∫ x in (-R)..c₀, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I) / ((x : ℂ) + (T : ℂ) * Complex.I)) +
          Complex.I * (∫ t in (-T)..T, (y : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) -
          Complex.I * (∫ t in (-T)..T, (y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I) / ((-R : ℂ) + (t : ℂ) * Complex.I)) =
          2 * ↑π * Complex.I := by
        simp only [smul_eq_mul] at hbot htop hright hleft hinv_rect hcauchy
        linear_combination hcauchy + hinv_rect - hbot + htop - Complex.I * hright + Complex.I * hleft
      have hI_ne : (2 * ↑π * Complex.I : ℂ) ≠ 0 := mul_ne_zero h2pi_ne Complex.I_ne_zero
      apply mul_left_cancel₀ hI_ne
      linear_combination (by field_simp [h2pi_ne, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring :
        (2 * ↑π * Complex.I) * ((1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, (y : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) - 1) -
        (2 * ↑π * Complex.I) * ((1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, (y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I) / ((-R : ℂ) + (t : ℂ) * Complex.I)) +
          (Complex.I / (2 * ↑π : ℂ)) * (∫ x in (-R)..c₀, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) / ((x : ℂ) + (-T : ℂ) * Complex.I)) -
          (Complex.I / (2 * ↑π : ℂ)) * (∫ x in (-R)..c₀, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I) / ((x : ℂ) + (T : ℂ) * Complex.I))) =
        (∫ x in (-R)..c₀, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) / ((x : ℂ) + (-T : ℂ) * Complex.I)) -
        (∫ x in (-R)..c₀, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I) / ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ t in (-T)..T, (y : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I * (∫ t in (-T)..T, (y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I) / ((-R : ℂ) + (t : ℂ) * Complex.I)) -
        2 * ↑π * Complex.I) + hcomb
    rw [hdiff_eq]
    -- Bound the left vertical side by `ε` and each horizontal side by `y^c₀ / (2 π T log y)`!
    have hbd_left : ‖(1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, ((y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I)) / ((-R : ℂ) + (t : ℂ) * Complex.I))‖ ≤ ε := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T) (C := y ^ (-R) / R)
        (f := fun t : ℝ => ((y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I)) / ((-R : ℂ) + (t : ℂ) * Complex.I))
        (fun t _ => by
          rw [norm_div, hnorm_y]
          have hre : ((-R : ℂ) + (t : ℂ) * Complex.I).re = -R := by simp
          rw [hre]
          have hden : R ≤ ‖(-R : ℂ) + (t : ℂ) * Complex.I‖ := by
            have := Complex.abs_re_le_norm ((-R : ℂ) + (t : ℂ) * Complex.I)
            rw [hre, abs_neg, abs_of_pos hR_pos] at this; exact this
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hy) _) hR_pos hden)
      rw [show |T - -T| = 2 * T by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hint_le
      have hyR_le1 : y ^ (-R) ≤ 1 := by
        rw [Real.rpow_neg (le_of_lt hy)]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow (le_of_lt hgt) (le_of_lt hR_pos))
      have hT_le : T / (π * R) ≤ ε := by
        have hR_ge : T / (π * ε) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ (by positivity)] at hR_ge ⊢
        linarith
      calc 1 / (2 * π) * ‖∫ t in (-T)..T, (y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I) / ((-R : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ 1 / (2 * π) * (y ^ (-R) / R * (2 * T)) := mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (T / (π * R)) * y ^ (-R) := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hR_pos]
        _ ≤ ε * 1 := mul_le_mul hT_le hyR_le1 (Real.rpow_nonneg (le_of_lt hy) _) (le_of_lt hε)
        _ = ε := mul_one ε
    have hbd_hor : ∀ σs : ℝ, |σs| = T →
        ‖(Complex.I / (2 * ↑π : ℂ)) * (∫ x in (-R)..c₀, ((y : ℂ) ^ ((x : ℂ) + (σs : ℂ) * Complex.I)) / ((x : ℂ) + (σs : ℂ) * Complex.I))‖ ≤
        y ^ c₀ / (2 * π * T * Real.log y) := by
      intro σs hσs
      rw [norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
      have hint_le : ‖∫ x in (-R)..c₀, ((y : ℂ) ^ ((x : ℂ) + (σs : ℂ) * Complex.I)) / ((x : ℂ) + (σs : ℂ) * Complex.I)‖ ≤
          ∫ x in (-R)..c₀, y ^ x / T := by
        refine intervalIntegral.norm_integral_le_of_norm_le (a := -R) (b := c₀) (by linarith) ?_ ?_
        · refine Filter.Eventually.of_forall (fun x _ => ?_)
          rw [norm_div, hnorm_y]
          have hre : ((x : ℂ) + (σs : ℂ) * Complex.I).re = x := by simp
          have him : ((x : ℂ) + (σs : ℂ) * Complex.I).im = σs := by simp
          rw [hre]
          have hden : T ≤ ‖(x : ℂ) + (σs : ℂ) * Complex.I‖ := by
            have := Complex.abs_im_le_norm ((x : ℂ) + (σs : ℂ) * Complex.I)
            rwa [him, hσs] at this
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hy) _) hT hden
        · exact ((Continuous.rpow continuous_const continuous_id (fun _ => Or.inl (ne_of_gt hy))).div_const T).intervalIntegrable (-R) c₀
      have hI_val : ∫ x in (-R)..c₀, y ^ x / T = (y ^ c₀ - y ^ (-R)) / (T * Real.log y) := by
        rw [intervalIntegral.integral_div]
        have hd : ∀ x : ℝ, HasDerivAt (fun u : ℝ => y ^ u / Real.log y) (y ^ x) x := fun x => by
          have hrew_y : (fun u : ℝ => y ^ u / Real.log y) = fun u : ℝ => Real.exp (Real.log y * u) / Real.log y :=
            funext (fun u => by rw [Real.rpow_def_of_pos hy])
          rw [hrew_y]
          have h1 := ((hasDerivAt_id x).const_mul (Real.log y)).exp.div_const (Real.log y)
          convert h1 using 1
          rw [Real.rpow_def_of_pos hy]; simp only [id]; field_simp [ne_of_gt hlog_pos]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          ((Continuous.rpow continuous_const continuous_id (fun _ => Or.inl (ne_of_gt hy))).intervalIntegrable (-R) c₀)]
        field_simp [ne_of_gt hT, ne_of_gt hlog_pos]
      have hsub_le : (y ^ c₀ - y ^ (-R)) / (T * Real.log y) ≤ y ^ c₀ / (T * Real.log y) :=
        div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (le_of_lt hy) (-R)]) (by positivity)
      calc 1 / (2 * π) * ‖∫ x in (-R)..c₀, (y : ℂ) ^ ((x : ℂ) + (σs : ℂ) * Complex.I) / ((x : ℂ) + (σs : ℂ) * Complex.I)‖
          ≤ 1 / (2 * π) * (y ^ c₀ / (T * Real.log y)) :=
            mul_le_mul_of_nonneg_left (hint_le.trans (hI_val ▸ hsub_le)) (by positivity)
        _ = y ^ c₀ / (2 * π * T * Real.log y) := by ring
    have hbot_bd := hbd_hor (-T) (by rw [abs_neg, abs_of_pos hT])
    rw [Complex.ofReal_neg] at hbot_bd
    have htop_bd := hbd_hor T (abs_of_pos hT)
    have htri : ‖(1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, ((y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I)) / ((-R : ℂ) + (t : ℂ) * Complex.I)) +
        (Complex.I / (2 * ↑π : ℂ)) * (∫ x in (-R)..c₀, ((y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I)) / ((x : ℂ) + (-T : ℂ) * Complex.I)) -
        (Complex.I / (2 * ↑π : ℂ)) * (∫ x in (-R)..c₀, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I))‖ ≤
        ‖(1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, ((y : ℂ) ^ ((-R : ℂ) + (t : ℂ) * Complex.I)) / ((-R : ℂ) + (t : ℂ) * Complex.I))‖ +
        ‖(Complex.I / (2 * ↑π : ℂ)) * (∫ x in (-R)..c₀, ((y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I)) / ((x : ℂ) + (-T : ℂ) * Complex.I))‖ +
        ‖(Complex.I / (2 * ↑π : ℂ)) * (∫ x in (-R)..c₀, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I))‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [abs_of_pos hlog_pos]
    have hsum_hor : y ^ c₀ / (2 * π * T * Real.log y) + y ^ c₀ / (2 * π * T * Real.log y) =
        y ^ c₀ / (π * T * Real.log y) := by ring
    linarith
  · -- Case `0 < y < 1`: shift contour RIGHT to `+R` (`R > c₀` large), ZERO poles inside `[c₀, R] × [-T, T]`!
    rw [if_neg hgt, sub_zero]
    have hlt1 : y < 1 := lt_of_le_of_ne (not_lt.mp hgt) hy1
    have hlog_neg : Real.log y < 0 := Real.log_neg hy hlt1
    have habs_log : |Real.log y| = -Real.log y := abs_of_neg hlog_neg
    let R : ℝ := max (c₀ + 1) (T / (π * ε))
    have hR_gt : c₀ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hR_pos : 0 < R := lt_trans hc₀ hR_gt
    let f : ℂ → ℂ := fun s => Complex.exp (s * ((Real.log y : ℝ) : ℂ)) / s
    have hf_diff : DifferentiableOn ℂ f (Set.uIcc c₀ R ×ℂ Set.uIcc (-T) T) := by
      intro s hs
      have hs_re : c₀ ≤ s.re := by
        have h1 := hs.1; rw [Set.uIcc_of_le (le_of_lt hR_gt)] at h1; exact h1.1
      have hs0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs_re; linarith
      exact (((differentiableAt_id.mul (differentiableAt_const _)).cexp).div differentiableAt_id hs0).differentiableWithinAt
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (⟨c₀, -T⟩ : ℂ) (⟨R, T⟩ : ℂ) hf_diff
    simp only [f, Complex.ofReal_neg, smul_eq_mul] at hcauchy
    simp_rw [← hcpow_eq] at hcauchy
    have hmain_eq :
        (1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, ((y : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) =
        (1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, ((y : ℂ) ^ ((R : ℂ) + (t : ℂ) * Complex.I)) / ((R : ℂ) + (t : ℂ) * Complex.I)) -
        (Complex.I / (2 * ↑π : ℂ)) * (∫ x in c₀..R, ((y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I)) / ((x : ℂ) + (-T : ℂ) * Complex.I)) +
        (Complex.I / (2 * ↑π : ℂ)) * (∫ x in c₀..R, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I)) := by
      have hI_ne : (2 * ↑π * Complex.I : ℂ) ≠ 0 := mul_ne_zero h2pi_ne Complex.I_ne_zero
      apply mul_left_cancel₀ hI_ne
      linear_combination (by field_simp [h2pi_ne, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring :
        (2 * ↑π * Complex.I) * ((1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, (y : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I) / ((c₀ : ℂ) + (t : ℂ) * Complex.I))) -
        (2 * ↑π * Complex.I) * ((1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, (y : ℂ) ^ ((R : ℂ) + (t : ℂ) * Complex.I) / ((R : ℂ) + (t : ℂ) * Complex.I)) -
          (Complex.I / (2 * ↑π : ℂ)) * (∫ x in c₀..R, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) / ((x : ℂ) + (-T : ℂ) * Complex.I)) +
          (Complex.I / (2 * ↑π : ℂ)) * (∫ x in c₀..R, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I) / ((x : ℂ) + (T : ℂ) * Complex.I))) =
        -((∫ x in c₀..R, (y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I) / ((x : ℂ) + (-T : ℂ) * Complex.I)) -
          (∫ x in c₀..R, (y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I) / ((x : ℂ) + (T : ℂ) * Complex.I)) +
          Complex.I * (∫ t in (-T)..T, (y : ℂ) ^ ((R : ℂ) + (t : ℂ) * Complex.I) / ((R : ℂ) + (t : ℂ) * Complex.I)) -
          Complex.I * (∫ t in (-T)..T, (y : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)))) - hcauchy
    rw [hmain_eq]
    have hbd_right : ‖(1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, ((y : ℂ) ^ ((R : ℂ) + (t : ℂ) * Complex.I)) / ((R : ℂ) + (t : ℂ) * Complex.I))‖ ≤ ε := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T) (C := y ^ R / R)
        (f := fun t : ℝ => ((y : ℂ) ^ ((R : ℂ) + (t : ℂ) * Complex.I)) / ((R : ℂ) + (t : ℂ) * Complex.I))
        (fun t _ => by
          rw [norm_div, hnorm_y]
          have hre : ((R : ℂ) + (t : ℂ) * Complex.I).re = R := by simp
          rw [hre]
          have hden : R ≤ ‖(R : ℂ) + (t : ℂ) * Complex.I‖ := by
            have := Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * Complex.I)
            rwa [hre, abs_of_pos hR_pos] at this
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hy) _) hR_pos hden)
      rw [show |T - -T| = 2 * T by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hint_le
      have hyR_le1 : y ^ R ≤ 1 := Real.rpow_le_one (le_of_lt hy) (le_of_lt hlt1) (le_of_lt hR_pos)
      have hT_le : T / (π * R) ≤ ε := by
        have hR_ge : T / (π * ε) ≤ R := le_max_right _ _
        rw [div_le_iff₀ (by positivity)] at hR_ge ⊢; linarith
      calc 1 / (2 * π) * ‖∫ t in (-T)..T, (y : ℂ) ^ ((R : ℂ) + (t : ℂ) * Complex.I) / ((R : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ 1 / (2 * π) * (y ^ R / R * (2 * T)) := mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (T / (π * R)) * y ^ R := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hR_pos]
        _ ≤ ε * 1 := mul_le_mul hT_le hyR_le1 (Real.rpow_nonneg (le_of_lt hy) _) (le_of_lt hε)
        _ = ε := mul_one ε
    have hbd_hor : ∀ σs : ℝ, |σs| = T →
        ‖(Complex.I / (2 * ↑π : ℂ)) * (∫ x in c₀..R, ((y : ℂ) ^ ((x : ℂ) + (σs : ℂ) * Complex.I)) / ((x : ℂ) + (σs : ℂ) * Complex.I))‖ ≤
        y ^ c₀ / (2 * π * T * |Real.log y|) := by
      intro σs hσs
      rw [norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
      have hint_le : ‖∫ x in c₀..R, ((y : ℂ) ^ ((x : ℂ) + (σs : ℂ) * Complex.I)) / ((x : ℂ) + (σs : ℂ) * Complex.I)‖ ≤
          ∫ x in c₀..R, y ^ x / T := by
        refine intervalIntegral.norm_integral_le_of_norm_le (a := c₀) (b := R) (le_of_lt hR_gt) ?_ ?_
        · refine Filter.Eventually.of_forall (fun x _ => ?_)
          rw [norm_div, hnorm_y]
          have hre : ((x : ℂ) + (σs : ℂ) * Complex.I).re = x := by simp
          have him : ((x : ℂ) + (σs : ℂ) * Complex.I).im = σs := by simp
          rw [hre]
          have hden : T ≤ ‖(x : ℂ) + (σs : ℂ) * Complex.I‖ := by
            have := Complex.abs_im_le_norm ((x : ℂ) + (σs : ℂ) * Complex.I)
            rwa [him, hσs] at this
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hy) _) hT hden
        · exact ((Continuous.rpow continuous_const continuous_id (fun _ => Or.inl (ne_of_gt hy))).div_const T).intervalIntegrable c₀ R
      have hI_val : ∫ x in c₀..R, y ^ x / T = (y ^ c₀ - y ^ R) / (T * |Real.log y|) := by
        rw [intervalIntegral.integral_div]
        have hd : ∀ x : ℝ, HasDerivAt (fun u : ℝ => y ^ u / Real.log y) (y ^ x) x := fun x => by
          have hrew_y : (fun u : ℝ => y ^ u / Real.log y) = fun u : ℝ => Real.exp (Real.log y * u) / Real.log y :=
            funext (fun u => by rw [Real.rpow_def_of_pos hy])
          rw [hrew_y]
          have h1 := ((hasDerivAt_id x).const_mul (Real.log y)).exp.div_const (Real.log y)
          convert h1 using 1
          rw [Real.rpow_def_of_pos hy]; simp only [id]; field_simp [hlog_ne]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          ((Continuous.rpow continuous_const continuous_id (fun _ => Or.inl (ne_of_gt hy))).intervalIntegrable c₀ R),
          habs_log]
        field_simp [ne_of_gt hT, hlog_ne]; ring
      have hsub_le : (y ^ c₀ - y ^ R) / (T * |Real.log y|) ≤ y ^ c₀ / (T * |Real.log y|) :=
        div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (le_of_lt hy) R]) (by positivity)
      calc 1 / (2 * π) * ‖∫ x in c₀..R, (y : ℂ) ^ ((x : ℂ) + (σs : ℂ) * Complex.I) / ((x : ℂ) + (σs : ℂ) * Complex.I)‖
          ≤ 1 / (2 * π) * (y ^ c₀ / (T * |Real.log y|)) :=
            mul_le_mul_of_nonneg_left (hint_le.trans (hI_val ▸ hsub_le)) (by positivity)
        _ = y ^ c₀ / (2 * π * T * |Real.log y|) := by ring
    have hbot_bd := hbd_hor (-T) (by rw [abs_neg, abs_of_pos hT])
    rw [Complex.ofReal_neg] at hbot_bd
    have htop_bd := hbd_hor T (abs_of_pos hT)
    have htri : ‖(1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, ((y : ℂ) ^ ((R : ℂ) + (t : ℂ) * Complex.I)) / ((R : ℂ) + (t : ℂ) * Complex.I)) -
        (Complex.I / (2 * ↑π : ℂ)) * (∫ x in c₀..R, ((y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I)) / ((x : ℂ) + (-T : ℂ) * Complex.I)) +
        (Complex.I / (2 * ↑π : ℂ)) * (∫ x in c₀..R, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I))‖ ≤
        ‖(1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, ((y : ℂ) ^ ((R : ℂ) + (t : ℂ) * Complex.I)) / ((R : ℂ) + (t : ℂ) * Complex.I))‖ +
        ‖(Complex.I / (2 * ↑π : ℂ)) * (∫ x in c₀..R, ((y : ℂ) ^ ((x : ℂ) + (-T : ℂ) * Complex.I)) / ((x : ℂ) + (-T : ℂ) * Complex.I))‖ +
        ‖(Complex.I / (2 * ↑π : ℂ)) * (∫ x in c₀..R, ((y : ℂ) ^ ((x : ℂ) + (T : ℂ) * Complex.I)) / ((x : ℂ) + (T : ℂ) * Complex.I))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hsum_hor : y ^ c₀ / (2 * π * T * |Real.log y|) + y ^ c₀ / (2 * π * T * |Real.log y|) =
        y ^ c₀ / (π * T * |Real.log y|) := by ring
    linarith

/-- **Truncated Perron inversion for a finite Dirichlet polynomial at a half-integer `H = K + 1/2`:**
for any finite set `S ⊆ ℕ` of positive integers, coefficients `c : ℕ → ℂ` with `‖c n‖ ≤ 1`,
`K ≥ 1`, `H = K + 1/2`, `c₀ > 1`, `T > 0`, letting `F(s) = ∑ n ∈ S, c n * (n : ℂ)^(-s)`:
`‖(∑ n ∈ S.filter (· ≤ K), c n) - (1 / (2 π)) * ∫ t in (-T)..T, F (c₀ + i t) * H^(c₀ + i t) / (c₀ + i t)‖`
`≤ (H^c₀ / (π * T)) * (4 * H * (1 + Real.log (2 * H)) + 4 * (1 / (c₀ - 1)))`
(even cleaner: split `n ∈ S` into `n ≤ 2 * K` with `1 / |log(H / n)| ≤ 2 * H / |H - n|`, and `n > 2 * K`
with `|log(H / n)| ≥ log 2 ≥ 1/2`!). -/
lemma truncated_perron_half_int {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n)
    (c : ℕ → ℂ) (hc : ∀ n ∈ S, ‖c n‖ ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) {c₀ T : ℝ} (hc₀ : 1 < c₀) (hT : 0 < T) :
    let H : ℝ := (K : ℝ) + 1 / 2
    let F : ℂ → ℂ := fun s => ∑ n ∈ S, c n * ((n : ℂ) ^ (-s))
    ‖(∑ n ∈ S.filter (fun n => n ≤ K), c n) -
      (1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, F ((c₀ : ℂ) + (t : ℂ) * Complex.I) *
        ((H : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      (H ^ c₀ / (π * T)) * (16 * H * (1 + Real.log (2 * (K : ℝ))) + 2 / (c₀ - 1) + 2) := by
  intro H F
  have hH_pos : 0 < H := by dsimp only [H]; positivity
  have hc₀_pos : 0 < c₀ := by linarith
  -- Expand `F(c₀ + i t)` and push the finite sum outside the integral!
  have hexpand : (1 / (2 * ↑π : ℂ)) * (∫ t in (-T)..T, F ((c₀ : ℂ) + (t : ℂ) * Complex.I) *
      ((H : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) =
      ∑ n ∈ S, c n * ((1 / (2 * ↑π : ℂ)) *
        ∫ t in (-T)..T, (((H / (n : ℝ) : ℝ) : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) := by
    have hpt : ∀ t : ℝ, F ((c₀ : ℂ) + (t : ℂ) * Complex.I) *
        ((H : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I) =
        ∑ n ∈ S, c n * ((((H / (n : ℝ) : ℝ) : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) := by
      intro t
      dsimp only [F]
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hS n hn)
      have hpow : ((n : ℂ) ^ (-((c₀ : ℂ) + (t : ℂ) * Complex.I))) *
          ((H : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) =
          (((H / (n : ℝ) : ℝ) : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := hS n hn; omega)),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hH_pos)),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos hH_pos hn_pos))),
            ← Complex.exp_add]
        congr 1
        have h1 : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
          simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (le_of_lt hn_pos)).symm
        have h2 : Complex.log (H : ℂ) = ((Real.log H : ℝ) : ℂ) := (Complex.ofReal_log (le_of_lt hH_pos)).symm
        have h3 : Complex.log ((H / (n : ℝ) : ℝ) : ℂ) = ((Real.log (H / (n : ℝ)) : ℝ) : ℂ) :=
          (Complex.ofReal_log (le_of_lt (div_pos hH_pos hn_pos))).symm
        rw [h1, h2, h3, Real.log_div (ne_of_gt hH_pos) (ne_of_gt hn_pos)]
        push_cast; ring
      rw [mul_assoc, hpow, mul_div_assoc]
    simp_rw [hpt]
    have hint_n : ∀ n ∈ S, IntervalIntegrable (fun t : ℝ =>
        c n * ((((H / (n : ℝ) : ℝ) : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)))
        volume (-T) T := fun n hn => by
      have hpos : 0 < H / (n : ℝ) := div_pos hH_pos (Nat.cast_pos.mpr (hS n hn))
      have hcont : Continuous (fun t : ℝ =>
          c n * ((((H / (n : ℝ) : ℝ) : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I))) := by
        have hrew : (fun t : ℝ =>
              c n * ((((H / (n : ℝ) : ℝ) : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I))) =
            fun t : ℝ =>
              c n * (Complex.exp (Complex.log ((H / (n : ℝ) : ℝ) : ℂ) * ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) :=
          funext (fun t => by rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))])
        rw [hrew]
        refine continuous_const.mul ((Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).div
          (by fun_prop) (fun t h0 => by have := congrArg Complex.re h0; simp at this; linarith))
      exact hcont.intervalIntegrable (-T) T
    rw [intervalIntegral.integral_finset_sum hint_n, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hcm : (∫ x in (-T)..T, c n * ((((H / (n : ℝ) : ℝ) : ℂ) ^ ((c₀ : ℂ) + (x : ℂ) * Complex.I)) / ((c₀ : ℂ) + (x : ℂ) * Complex.I))) =
        c n * (∫ x in (-T)..T, ((((H / (n : ℝ) : ℝ) : ℂ) ^ ((c₀ : ℂ) + (x : ℂ) * Complex.I)) / ((c₀ : ℂ) + (x : ℂ) * Complex.I))) :=
      intervalIntegral.integral_const_mul _ _
    rw [hcm]; ring
  rw [hexpand, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  -- Apply `perron_single_term_bound` to every `n ∈ S`!
  have hterm : ∀ n ∈ S,
      ‖(if n ≤ K then c n else 0) - c n * ((1 / (2 * ↑π : ℂ)) *
        ∫ t in (-T)..T, (((H / (n : ℝ) : ℝ) : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      (H ^ c₀ / (π * T)) * ((n : ℝ) ^ (-c₀) / |Real.log (H / (n : ℝ))|) := by
    intro n hn
    have hn1 : 1 ≤ n := hS n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hyn_pos : 0 < H / (n : ℝ) := div_pos hH_pos hn_pos
    have hyn_ne1 : H / (n : ℝ) ≠ 1 := by
      intro h1
      have hHn : H = (n : ℝ) := (div_eq_one_iff_eq (ne_of_gt hn_pos)).mp h1
      have h2 : (2 * K + 1 : ℕ) = 2 * n := by
        have hR : ((2 * K + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by
          dsimp only [H] at hHn; push_cast; linarith
        exact_mod_cast hR
      omega
    have hiff : n ≤ K ↔ 1 < H / (n : ℝ) := by
      rw [one_lt_div hn_pos]; dsimp only [H]
      constructor
      · intro h; have h1 : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast h
        linarith
      · intro h; by_contra hgt; have h1 : (K + 1 : ℕ) ≤ n := by omega
        have h2 : (K : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
    have hfac : (if n ≤ K then c n else 0) - c n * ((1 / (2 * ↑π : ℂ)) *
        ∫ t in (-T)..T, (((H / (n : ℝ) : ℝ) : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) =
        -(c n * ((1 / (2 * ↑π : ℂ)) *
          (∫ t in (-T)..T, (((H / (n : ℝ) : ℝ) : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) -
          (if 1 < H / (n : ℝ) then (1 : ℂ) else 0))) := by
      by_cases hle : n ≤ K
      · rw [if_pos hle, if_pos (hiff.mp hle)]; ring
      · rw [if_neg hle, if_neg (fun h => hle (hiff.mpr h))]; ring
    rw [hfac, norm_neg, norm_mul]
    have hper := perron_single_term_bound hyn_pos hyn_ne1 hc₀_pos hT
    calc ‖c n‖ * ‖(1 / (2 * ↑π : ℂ)) *
            (∫ t in (-T)..T, (((H / (n : ℝ) : ℝ) : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) / ((c₀ : ℂ) + (t : ℂ) * Complex.I)) -
            (if 1 < H / (n : ℝ) then (1 : ℂ) else 0)‖
        ≤ 1 * ((H / (n : ℝ)) ^ c₀ / (π * T * |Real.log (H / (n : ℝ))|)) :=
          mul_le_mul (hc n hn) hper (norm_nonneg _) zero_le_one
      _ = (H ^ c₀ / (π * T)) * ((n : ℝ) ^ (-c₀) / |Real.log (H / (n : ℝ))|) := by
          rw [one_mul, Real.div_rpow (le_of_lt hH_pos) (le_of_lt hn_pos), Real.rpow_neg (le_of_lt hn_pos)]
          field_simp [ne_of_gt Real.pi_pos, ne_of_gt hT, ne_of_gt (Real.rpow_pos_of_pos hn_pos c₀)]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Split `n ∈ S` into `n ≤ 2 * K` and `n > 2 * K`!
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n => n ≤ 2 * K)]
  -- Part A (`n ≤ 2 * K`): `|log(H / n)| ≥ |H - n| / (2 * H)` (from `log(1 + u) ≥ u / (1 + u)`), so `∑ ≤ 16 H (1 + log(2K))`!
  have hPartA : (∑ n ∈ S.filter (fun n => n ≤ 2 * K), (n : ℝ) ^ (-c₀) / |Real.log (H / (n : ℝ))|) ≤
      16 * H * (1 + Real.log (2 * (K : ℝ))) := by
    have hsub : S.filter (fun n => n ≤ 2 * K) ⊆ Finset.Icc 1 (2 * K) := fun n hn =>
      Finset.mem_Icc.mpr ⟨hS n (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    have hbd_n : ∀ n ∈ Finset.Icc 1 (2 * K),
        (n : ℝ) ^ (-c₀) / |Real.log (H / (n : ℝ))| ≤ 4 * H / |H - (n : ℝ)| := by
      intro n hn
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hn2 := (Finset.mem_Icc.mp hn).2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_le2H : (n : ℝ) ≤ 2 * H := by
        have : (n : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hn2
        dsimp only [H]; linarith
      have hnc0 : (n : ℝ) ^ (-c₀) ≤ 1 := by
        rw [Real.rpow_neg (le_of_lt hn_pos)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hn1) (le_of_lt hc₀_pos))
      have hlog_lo : |H - (n : ℝ)| / (2 * H) ≤ |Real.log (H / (n : ℝ))| := by
        by_cases hlt : (n : ℝ) < H
        · -- `H / n > 1`: `log(H / n) = -log(n / H) ≥ 1 - n / H = (H - n) / H ≥ (H - n) / (2 H)`.
          have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hH_pos)
          rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hH_pos)] at h1
          have h2 : Real.log (H / (n : ℝ)) = Real.log H - Real.log (n : ℝ) := Real.log_div (ne_of_gt hH_pos) (ne_of_gt hn_pos)
          have h3 : (H - (n : ℝ)) / H ≤ Real.log (H / (n : ℝ)) := by
            have : 1 - (n : ℝ) / H = (H - (n : ℝ)) / H := by field_simp [ne_of_gt hH_pos]
            linarith
          have h4 : (H - (n : ℝ)) / (2 * H) ≤ (H - (n : ℝ)) / H :=
            div_le_div_of_nonneg_left (by linarith) hH_pos (by linarith)
          rw [abs_of_pos (by linarith : 0 < H - (n : ℝ)), abs_of_pos (Real.log_pos ((one_lt_div hn_pos).mpr hlt))]
          linarith
        · -- `H < n ≤ 2 H`: `-log(H / n) = log(n / H) = -log(H / n) ≥ 1 - H / n = (n - H) / n ≥ (n - H) / (2 H)`.
          have hgt : H < (n : ℝ) := by
            have hne : H ≠ (n : ℝ) := by
              intro heq; have : (2 * K + 1 : ℕ) = 2 * n := by
                have hR : ((2 * K + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by dsimp only [H] at heq; push_cast; linarith
                exact_mod_cast hR
              omega
            exact lt_of_le_of_ne (not_lt.mp hlt) hne
          have h1 := Real.log_le_sub_one_of_pos (div_pos hH_pos hn_pos)
          have h2 : (n - H) / (n : ℝ) ≤ -Real.log (H / (n : ℝ)) := by
            have : 1 - H / (n : ℝ) = ((n : ℝ) - H) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
            linarith
          have h3 : ((n : ℝ) - H) / (2 * H) ≤ ((n : ℝ) - H) / (n : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hn_pos hn_le2H
          rw [abs_of_neg (by linarith : H - (n : ℝ) < 0), abs_of_neg (Real.log_neg (div_pos hH_pos hn_pos) ((div_lt_one hn_pos).mpr hgt))]
          have hneg_eq : -(H - (n : ℝ)) / (2 * H) = ((n : ℝ) - H) / (2 * H) := by ring
          linarith
      have hH_ne : 0 < |H - (n : ℝ)| := abs_pos.mpr (by
        intro h0; have heq : H = (n : ℝ) := sub_eq_zero.mp h0
        have : (2 * K + 1 : ℕ) = 2 * n := by
          have hR : ((2 * K + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by dsimp only [H] at heq; push_cast; linarith
          exact_mod_cast hR
        omega)
      calc (n : ℝ) ^ (-c₀) / |Real.log (H / (n : ℝ))|
          ≤ 1 / (|H - (n : ℝ)| / (2 * H)) :=
            div_le_div₀ zero_le_one hnc0 (by positivity) hlog_lo
        _ = 2 * H / |H - (n : ℝ)| := by field_simp [ne_of_gt hH_pos, ne_of_gt hH_ne]
        _ ≤ 4 * H / |H - (n : ℝ)| := div_le_div_of_nonneg_right (by linarith) (le_of_lt hH_ne)
    refine (Finset.sum_le_sum hbd_n).trans ?_
    -- Split `Finset.Icc 1 (2 * K)` into `1 ≤ n ≤ K` (`|H - n| ≥ K - n + 1/2 ≥ (K - n + 1)/2`) and `K + 1 ≤ n ≤ 2 K` (`|H - n| ≥ (n - K)/2`)!
    have hsplit : Finset.Icc 1 (2 * K) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (2 * K) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (2 * K)) := by
      rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hlo : (∑ n ∈ Finset.Icc 1 K, 4 * H / |H - (n : ℝ)|) ≤ 8 * H * (1 + Real.log (2 * (K : ℝ))) := by
      have h1 : (∑ n ∈ Finset.Icc 1 K, 4 * H / |H - (n : ℝ)|) ≤
          ∑ j ∈ Finset.Icc 1 K, 8 * H * (j : ℝ)⁻¹ := by
        have hbij : (∑ j ∈ Finset.Icc 1 K, 8 * H * (j : ℝ)⁻¹) =
            ∑ n ∈ Finset.Icc 1 K, 8 * H * ((K + 1 - n : ℕ) : ℝ)⁻¹ :=
          Finset.sum_bij (fun j _ => K + 1 - j)
            (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
            (fun j₁ h1 j₂ h2 heq => by dsimp only at heq; simp only [Finset.mem_Icc] at h1 h2; omega)
            (fun n hn => ⟨K + 1 - n, by simp only [Finset.mem_Icc] at hn ⊢; omega, by dsimp only; simp only [Finset.mem_Icc] at hn; omega⟩)
            (fun j hj => by simp only [Finset.mem_Icc] at hj; rw [show K + 1 - (K + 1 - j) = j by omega])
        rw [hbij]
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hnK : n ≤ K := (Finset.mem_Icc.mp hn).2
        have hnK_R : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hnK
        have hge : ((K + 1 - n : ℕ) : ℝ) / 2 ≤ |H - (n : ℝ)| := by
          have hsub : H - (n : ℝ) = (K : ℝ) - (n : ℝ) + 1 / 2 := by dsimp only [H]; ring
          have hcast : ((K + 1 - n : ℕ) : ℝ) = (K : ℝ) + 1 - (n : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hpos : 0 < H - (n : ℝ) := by linarith
          rw [abs_of_pos hpos, hsub, hcast]; linarith
        rw [← div_eq_mul_inv]
        calc 4 * H / |H - (n : ℝ)|
            ≤ 4 * H / (((K + 1 - n : ℕ) : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by
                have : (0 : ℝ) < ((K + 1 - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity) hge
          _ = 8 * H / ((K + 1 - n : ℕ) : ℝ) := by ring
      refine h1.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((harmonic_sum_le_one_add_log hK).trans ?_) (by positivity)
      have : Real.log (K : ℝ) ≤ Real.log (2 * (K : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by linarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K])
      linarith
    have hhi : (∑ n ∈ Finset.Icc (K + 1) (2 * K), 4 * H / |H - (n : ℝ)|) ≤ 8 * H * (1 + Real.log (2 * (K : ℝ))) := by
      have h1 : (∑ n ∈ Finset.Icc (K + 1) (2 * K), 4 * H / |H - (n : ℝ)|) ≤
          ∑ j ∈ Finset.Icc 1 K, 8 * H * (j : ℝ)⁻¹ := by
        have hbij : (∑ j ∈ Finset.Icc 1 K, 8 * H * (j : ℝ)⁻¹) =
            ∑ n ∈ Finset.Icc (K + 1) (2 * K), 8 * H * ((n - K : ℕ) : ℝ)⁻¹ :=
          Finset.sum_bij (fun j _ => K + j)
            (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
            (fun j₁ _ j₂ _ heq => by dsimp only at heq; omega)
            (fun n hn => ⟨n - K, by simp only [Finset.mem_Icc] at hn ⊢; omega, by dsimp only; simp only [Finset.mem_Icc] at hn; omega⟩)
            (fun j _ => by rw [Nat.add_sub_cancel_left])
        rw [hbij]
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hn1 : K + 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn1_R : (K : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
        have hge : ((n - K : ℕ) : ℝ) / 2 ≤ |H - (n : ℝ)| := by
          have hsub : (n : ℝ) - H = (n : ℝ) - (K : ℝ) - 1 / 2 := by dsimp only [H]; ring
          have hcast : ((n - K : ℕ) : ℝ) = (n : ℝ) - (K : ℝ) := by rw [Nat.cast_sub (by omega)]
          have hneg : H - (n : ℝ) < 0 := by dsimp only [H]; linarith
          rw [abs_of_neg hneg, show -(H - (n : ℝ)) = (n : ℝ) - H by ring, hsub, hcast]
          linarith
        rw [← div_eq_mul_inv]
        calc 4 * H / |H - (n : ℝ)|
            ≤ 4 * H / (((n - K : ℕ) : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by
                have : (0 : ℝ) < ((n - K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity) hge
          _ = 8 * H / ((n - K : ℕ) : ℝ) := by ring
      refine h1.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((harmonic_sum_le_one_add_log hK).trans ?_) (by positivity)
      have : Real.log (K : ℝ) ≤ Real.log (2 * (K : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by linarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K])
      linarith
    linarith
  -- Part B (`n > 2 * K`): `|log(H / n)| ≥ log(4/3) ≥ 1/4` (actually `n ≥ 2 K + 1 = 2 H`, so `n / H ≥ 2`, `|log(H/n)| ≥ log 2 ≥ 1/2`!)
  -- and `∑_{n ≥ 2} n^(-c₀) ≤ ∫_1^∞ t^(-c₀) dt = 1 / (c₀ - 1)`!
  have hPartB : (∑ n ∈ S.filter (fun n => ¬ n ≤ 2 * K), (n : ℝ) ^ (-c₀) / |Real.log (H / (n : ℝ))|) ≤
      2 / (c₀ - 1) + 2 := by
    have hterm_B : ∀ n ∈ S.filter (fun n => ¬ n ≤ 2 * K),
        (n : ℝ) ^ (-c₀) / |Real.log (H / (n : ℝ))| ≤ 2 * (n : ℝ) ^ (-c₀) := by
      intro n hn
      have hn_gt : 2 * K + 1 ≤ n := by have := (Finset.mem_filter.mp hn).2; omega
      have hn_ge2H : 2 * H ≤ (n : ℝ) := by
        have : (2 * K + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gt
        dsimp only [H]; linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog_ge : (1 / 2 : ℝ) ≤ |Real.log (H / (n : ℝ))| := by
        have h1 : H / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
          rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at this; linarith
        have hneg : Real.log (H / (n : ℝ)) ≤ -Real.log 2 := by
          have := Real.log_le_log (div_pos hH_pos hn_pos) h1
          rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at this; exact this
        rw [abs_of_neg (by linarith)]
        linarith
      calc (n : ℝ) ^ (-c₀) / |Real.log (H / (n : ℝ))|
          ≤ (n : ℝ) ^ (-c₀) / (1 / 2) := div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hn_pos) _) (by norm_num) hlog_ge
        _ = 2 * (n : ℝ) ^ (-c₀) := by ring
    refine (Finset.sum_le_sum hterm_B).trans ?_
    rw [← Finset.mul_sum]
    -- Bound any finite sum of `n^(-c₀)` over `n ≥ 2` by `1 / (c₀ - 1)` via integral comparison `n^(-c₀) ≤ ∫_{n-1}^n t^(-c₀) dt`!
    let M_max : ℕ := S.sup id
    have hsub : S.filter (fun n => ¬ n ≤ 2 * K) ⊆ Finset.Icc 2 (max 2 M_max) := fun n hn => by
      have hnS := (Finset.mem_filter.mp hn).1
      have hn_gt : 2 * K < n := Nat.lt_of_not_ge (Finset.mem_filter.mp hn).2
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.le_sup (f := id) hnS).trans (le_max_right _ _)⟩
    have hsum_le : (∑ n ∈ S.filter (fun n => ¬ n ≤ 2 * K), (n : ℝ) ^ (-c₀)) ≤
        1 / (c₀ - 1) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
      have hstep : ∀ n ∈ Finset.Icc 2 (max 2 M_max),
          (n : ℝ) ^ (-c₀) ≤ (((n - 1 : ℕ) : ℝ) ^ (-(c₀ - 1)) - (n : ℝ) ^ (-(c₀ - 1))) / (c₀ - 1) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hI : (((n - 1 : ℕ) : ℝ) ^ (-(c₀ - 1)) - (n : ℝ) ^ (-(c₀ - 1))) / (c₀ - 1) =
            ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-c₀) := by
          have hd : ∀ t ∈ Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ),
              HasDerivAt (fun x : ℝ => -(x ^ (-(c₀ - 1)) / (c₀ - 1))) (t ^ (-c₀)) t := fun t ht => by
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.sub_le n 1)] at ht
            have ht_pos : 0 < t := lt_of_lt_of_le hn1_pos ht.1
            have h := ((Real.hasDerivAt_rpow_const (p := -(c₀ - 1)) (Or.inl (ne_of_gt ht_pos))).div_const (c₀ - 1)).neg
            convert h using 1
            have hne : c₀ - 1 ≠ 0 := by linarith
            rw [show -(c₀ - 1) - 1 = -c₀ by ring]
            field_simp [hne]
          have hc : ContinuousOn (fun t : ℝ => t ^ (-c₀)) (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.sub_le n 1)]
            exact ContinuousOn.rpow_const continuousOn_id
              (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hn1_pos ht.1)))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
          rw [hftc]; ring
        rw [hI]
        have hconst : (n : ℝ) ^ (-c₀) = ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (-c₀) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hlen, one_mul]
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.sub_le n 1) intervalIntegrable_const ?_ (fun t ht => ?_)
        · exact (ContinuousOn.rpow_const continuousOn_id
            (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hn1_pos ht.1)))).intervalIntegrable_of_Icc
            (by exact_mod_cast Nat.sub_le n 1)
        · have ht_pos : 0 < t := lt_of_lt_of_le hn1_pos ht.1
          rw [Real.rpow_neg (le_of_lt hn_pos), Real.rpow_neg (le_of_lt ht_pos)]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
            (Real.rpow_le_rpow (le_of_lt ht_pos) ht.2 (le_of_lt hc₀_pos))
      refine (Finset.sum_le_sum hstep).trans ?_
      rw [← Finset.sum_div]
      -- Telescope `∑_{n = 2}^M ((n-1)^(-(c₀-1)) - n^(-(c₀-1))) = 1 - M^(-(c₀-1)) ≤ 1`!
      have htele : ∀ m : ℕ, 2 ≤ m →
          (∑ n ∈ Finset.Icc 2 m, (((n - 1 : ℕ) : ℝ) ^ (-(c₀ - 1)) - (n : ℝ) ^ (-(c₀ - 1)))) =
          1 - (m : ℝ) ^ (-(c₀ - 1)) := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          by_cases hk : k < 2
          · have hk1 : k + 1 = 2 := by omega
            rw [hk1, Finset.Icc_self, Finset.sum_singleton]; norm_num
          · have hsp : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp), ih (by omega), Nat.add_sub_cancel]; ring
      rw [htele (max 2 M_max) (le_max_left _ _)]
      exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (Nat.cast_nonneg (max 2 M_max)) (-(c₀ - 1))]) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)
    rw [mul_one_div] at h2
    linarith
  linarith

end TruncatedPerron

/-! ## Section 4: Lemma 2.4 (Nonprincipal Rough Möbius Bound from `QRHPrimeSumInput θ`) -/

section Lemma24Perron

/-- Elementary pointwise Euler-factor inequality for EVERY `z : ℂ`:
`‖1 - z‖ ≤ Real.exp (‖z‖ ^ 2 - z.re)`. -/
lemma norm_one_sub_le_exp_sq_sub_re (z : ℂ) :
    ‖1 - z‖ ≤ Real.exp (‖z‖ ^ 2 - z.re) := by
  have hsq : ‖1 - z‖ ^ 2 ≤ (Real.exp (‖z‖ ^ 2 - z.re)) ^ 2 := by
    have hnorm : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im, zero_sub, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hexp : (Real.exp (‖z‖ ^ 2 - z.re)) ^ 2 = Real.exp (2 * (‖z‖ ^ 2 - z.re)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hnorm, hexp]
    have h1 := Real.add_one_le_exp (2 * (‖z‖ ^ 2 - z.re))
    nlinarith [sq_nonneg ‖z‖]
  have hle := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at hle

/-- **Finite Euler product expansion (`paper/main.tex` line 378):**
for any finite set `P_M` of primes with `∀ p ∈ P_M, Z < p`, and any `ψ : DirichletCharacter ℂ q`,
`u : ℝ`, let `N_M := P_M.powerset.image (fun T => ∏ p ∈ T, p)` and
`c n := if n ∈ N_M then ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ψ (n : ZMod q) * ((n : ℂ)^(i u)) else 0`.
Then for every `s : ℂ`:
`∏ p ∈ P_M, (1 - ψ (p : ZMod q) * ((p : ℂ)^(Complex.I * u - s))) = ∑ n ∈ N_M, c n * ((n : ℂ)^(-s))`!
Moreover `∀ n ∈ N_M, 1 ≤ n ∧ ‖c n‖ ≤ 1`, and if `P_M = (Icc 1 ⌊2 M⌋).filter (fun p => Nat.Prime p ∧ Z < p)`,
then for every `1 ≤ m ≤ ⌊2 M⌋`,
`if m ∈ N_M then c m else 0 = if IsZRough Z m then μ(m) * ψ(m) * m^(i u) else 0`! -/
lemma finite_euler_product_expansion {q : ℕ} (P_M : Finset ℕ) (hP : ∀ p ∈ P_M, Nat.Prime p)
    (ψ : DirichletCharacter ℂ q) (u : ℝ) :
    let N_M : Finset ℕ := P_M.powerset.image (fun T => ∏ p ∈ T, p)
    let c : ℕ → ℂ := fun n =>
      ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ψ (n : ZMod q) * ((n : ℂ) ^ (Complex.I * (u : ℂ)))
    (∀ n ∈ N_M, 1 ≤ n ∧ ‖c n‖ ≤ 1) ∧
    (∀ s : ℂ, (∏ p ∈ P_M, (1 - ψ (p : ZMod q) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s)))) =
      ∑ n ∈ N_M, c n * ((n : ℂ) ^ (-s))) := by
  intro N_M c
  -- Injectivity of `T ↦ ∏ p ∈ T, p` on `P_M.powerset` (unique prime factorization!).
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (P_M.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have h1 : T₁ ⊆ P_M := Finset.mem_powerset.mp hT₁
    have h2 : T₂ ⊆ P_M := Finset.mem_powerset.mp hT₂
    ext p
    constructor
    · intro hp
      have hpr := hP p (h1 hp)
      have hdvd : p ∣ ∏ r ∈ T₂, r := heq ▸ Finset.dvd_prod_of_mem _ hp
      rcases nat_prime_dvd_finset_prod hpr hdvd with ⟨r, hr, hpr_dvd⟩
      have hpeq := (Nat.prime_dvd_prime_iff_eq hpr (hP r (h2 hr))).mp hpr_dvd
      rwa [hpeq]
    · intro hp
      have hpr := hP p (h2 hp)
      have hdvd : p ∣ ∏ r ∈ T₁, r := heq.symm ▸ Finset.dvd_prod_of_mem _ hp
      rcases nat_prime_dvd_finset_prod hpr hdvd with ⟨r, hr, hpr_dvd⟩
      have hpeq := (Nat.prime_dvd_prime_iff_eq hpr (hP r (h1 hr))).mp hpr_dvd
      rwa [hpeq]
  -- For any `T ⊆ P_M`, `μ(∏ p ∈ T, p) = (-1)^(#T)`!
  have hmu_prod : ∀ T ∈ P_M.powerset,
      (ArithmeticFunction.moebius (∏ p ∈ T, p) : ℤ) = (-1 : ℤ) ^ T.card := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hpT ih =>
      have hsub := Finset.mem_powerset.mp hT
      have hsubT : T ⊆ P_M := (Finset.subset_insert p T).trans hsub
      have hpr : Nat.Prime p := hP p (hsub (Finset.mem_insert_self p T))
      have hcop : Nat.Coprime p (∏ r ∈ T, r) :=
        Nat.coprime_prod_right_iff.mpr (fun r hr =>
          (Nat.coprime_primes hpr (hP r (hsubT hr))).mpr (fun heq => hpT (heq ▸ hr)))
      rw [Finset.prod_insert hpT, Finset.card_insert_of_notMem hpT, pow_succ',
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hpr, ih (Finset.mem_powerset.mpr hsubT)]
  refine ⟨fun n hn => ?_, fun s => ?_⟩
  · rcases Finset.mem_image.mp hn with ⟨T, hT, rfl⟩
    have hn1 : 1 ≤ ∏ p ∈ T, p := Finset.one_le_prod' (fun p hp => (hP p (Finset.mem_powerset.mp hT hp)).pos)
    refine ⟨hn1, ?_⟩
    dsimp only [c]
    rw [norm_mul, norm_mul, norm_cpow_I_mul_nat (by omega) u, mul_one,
        Complex.norm_intCast, ← Int.cast_abs]
    have h1 : ((|(ArithmeticFunction.moebius (∏ p ∈ T, p) : ℤ)| : ℤ) : ℝ) ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := ∏ p ∈ T, p)
    exact mul_le_one₀ h1 (norm_nonneg _) (ψ.norm_le_one _)
  · -- Expand `∏ p ∈ P_M, (1 + (-a_p)) = ∑ T ∈ P_M.powerset, ∏ p ∈ T, (-a_p)`!
    let a : ℕ → ℂ := fun p => ψ (p : ZMod q) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))
    have hrew_prod : (∏ p ∈ P_M, (1 - a p)) = ∏ p ∈ P_M, (-a p + 1) :=
      Finset.prod_congr rfl (fun p _ => by ring)
    rw [hrew_prod, Finset.prod_add_one]
    rw [show N_M = P_M.powerset.image (fun T => ∏ p ∈ T, p) from rfl,
        Finset.sum_image (fun T₁ h1 T₂ h2 h => hinj h1 h2 h)]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    have hsub := Finset.mem_powerset.mp hT
    have hprod_neg : (∏ p ∈ T, (-a p)) = ((-1 : ℂ) ^ T.card) * ∏ p ∈ T, a p := by
      clear hT hsub
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p T hpT ih =>
        rw [Finset.prod_insert hpT, Finset.prod_insert hpT, Finset.card_insert_of_notMem hpT,
            pow_succ', ih]
        ring
    have hprod_a : (∏ p ∈ T, a p) =
        ψ ((∏ p ∈ T, p : ℕ) : ZMod q) * (((∏ p ∈ T, p : ℕ) : ℂ) ^ (Complex.I * (u : ℂ))) *
          (((∏ p ∈ T, p : ℕ) : ℂ) ^ (-s)) := by
      -- Prove by induction on `T`!
      clear hT hprod_neg
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p T hpT ih =>
        have hsubT : T ⊆ P_M := (Finset.subset_insert p T).trans hsub
        have hpr : Nat.Prime p := hP p (hsub (Finset.mem_insert_self p T))
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
        have hT_ge1 : 1 ≤ ∏ r ∈ T, r := Finset.one_le_prod' (fun r hr => (hP r (hsubT hr)).pos)
        have hT_pos : (0 : ℝ) < ((∏ r ∈ T, r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [Finset.prod_insert hpT, Finset.prod_insert hpT, ih hsubT, Nat.cast_mul, map_mul]
        dsimp only [a]
        have hp_split : ((p : ℂ) ^ (Complex.I * (u : ℂ) - s)) =
            ((p : ℂ) ^ (Complex.I * (u : ℂ))) * ((p : ℂ) ^ (-s)) := by
          rw [sub_eq_add_neg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hpr.ne_zero)]
        have hmul1 : (((p * ∏ r ∈ T, r : ℕ) : ℂ) ^ (Complex.I * (u : ℂ))) =
            ((p : ℂ) ^ (Complex.I * (u : ℂ))) * (((∏ r ∈ T, r : ℕ) : ℂ) ^ (Complex.I * (u : ℂ))) :=
          cpow_I_mul_natCast_mul hpr.pos (by omega : 0 < ∏ r ∈ T, r) u
        have hmul2 : (((p * ∏ r ∈ T, r : ℕ) : ℂ) ^ (-s)) =
            ((p : ℂ) ^ (-s)) * (((∏ r ∈ T, r : ℕ) : ℂ) ^ (-s)) := by
          have h1 : (((p * ∏ r ∈ T, r : ℕ) : ℝ) : ℂ) = ((p : ℝ) : ℂ) * (((∏ r ∈ T, r : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (mul_ne_zero hpr.ne_zero
                (Nat.pos_iff_ne_zero.mp (by omega : 0 < ∏ r ∈ T, r)))),
              Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hpr.ne_zero),
              Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr
                (Nat.pos_iff_ne_zero.mp (by omega : 0 < ∏ r ∈ T, r))),
              ← Complex.exp_add]
          congr 1
          have hlog : Complex.log ((p * ∏ r ∈ T, r : ℕ) : ℂ) =
              Complex.log (p : ℂ) + Complex.log ((∏ r ∈ T, r : ℕ) : ℂ) := by
            have hA : Complex.log ((p * ∏ r ∈ T, r : ℕ) : ℂ) = ((Real.log ((p * ∏ r ∈ T, r : ℕ) : ℝ) : ℝ) : ℂ) := by
              simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (by positivity)).symm
            have hB : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
              simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (le_of_lt hp_pos)).symm
            have hC : Complex.log ((∏ r ∈ T, r : ℕ) : ℂ) = ((Real.log ((∏ r ∈ T, r : ℕ) : ℝ) : ℝ) : ℂ) := by
              simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (le_of_lt hT_pos)).symm
            rw [hA, hB, hC, Nat.cast_mul, Real.log_mul (ne_of_gt hp_pos) (ne_of_gt hT_pos), Complex.ofReal_add]
          rw [hlog]; ring
        rw [hp_split, hmul1, hmul2]; ring
    rw [hprod_neg, hprod_a]
    dsimp only [c]
    rw [hmu_prod T hT]; push_cast; ring

/-- Matching of `N_M` against squarefree `Z`-rough integers `≤ B`:
if `P_M = (Icc 1 B).filter (fun p => Nat.Prime p ∧ Z < p)` and `N_M = P_M.powerset.image (fun T => ∏ p ∈ T, p)`,
then for any `1 ≤ K ≤ B` and any `f : ℕ → ℂ` vanishing on non-squarefree integers (`μ(m) = 0`),
`∑ n ∈ N_M.filter (· ≤ K), μ(n) * f n = ∑ m ∈ Icc 1 K, if IsZRough Z m then μ(m) * f m else 0`. -/
lemma sum_euler_N_M_eq_rough_Icc (Z : ℝ) {B K : ℕ} (hKB : K ≤ B) (f : ℕ → ℂ) :
    let P_M := (Finset.Icc 1 B).filter (fun p => Nat.Prime p ∧ Z < (p : ℝ))
    let N_M := P_M.powerset.image (fun T => ∏ p ∈ T, p)
    (∑ n ∈ N_M.filter (fun n => n ≤ K), ((ArithmeticFunction.moebius n : ℤ) : ℂ) * f n) =
      ∑ m ∈ Finset.Icc 1 K, if IsZRough Z m then ((ArithmeticFunction.moebius m : ℤ) : ℂ) * f m else 0 := by
  intro P_M N_M
  have hsub : N_M.filter (fun n => n ≤ K) ⊆ Finset.Icc 1 K := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hnN, hnK⟩
    rcases Finset.mem_image.mp hnN with ⟨T, hT, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Finset.one_le_prod' (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2.1.pos), hnK⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hn).1 with ⟨T, hT, rfl⟩
    have hrg : IsZRough Z (∏ p ∈ T, p) := fun p hp hpd => by
      rcases nat_prime_dvd_finset_prod hp hpd with ⟨q, hq, hpq⟩
      have hqP := Finset.mem_powerset.mp hT hq
      have hpeq := (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp hqP).2.1).mp hpq
      subst hpeq; exact (Finset.mem_filter.mp hqP).2.2
    rw [if_pos hrg]
  · intro m hm hnot
    by_cases hrg : IsZRough Z m
    · rw [if_pos hrg]
      -- If `Squarefree m`, then `m.primeFactors ⊆ P_M` and `∏ p ∈ m.primeFactors, p = m`, contradicting `hnot`!
      have hnot_sqf : ¬ Squarefree m := by
        intro hsqf
        apply hnot
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m.primeFactors, Finset.mem_powerset.mpr ?_, ?_⟩,
          (Finset.mem_Icc.mp hm).2⟩
        · intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hpm := Nat.dvd_of_mem_primeFactors hp
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, (Nat.le_of_dvd (by omega) hpm).trans
            ((Finset.mem_Icc.mp hm).2.trans hKB)⟩, hpr, hrg p hpr hpm⟩
        · exact Nat.prod_primeFactors_of_squarefree hsqf
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sqf]; simp
    · rw [if_neg hrg]

private lemma re2_prime_sum_sq_small {σ M L u : ℝ} {q : ℕ}
    (hθσ : 1 / 2 < σ) (hσ1 : σ < 1) (hL200 : 200 ≤ L) (_hM_pos : 0 < M)
    (hZ_ge4 : 4 ≤ omega27Z L)
    (hL₂ : Real.exp (-((2 * σ - 1) * L ^ (0.24 : ℝ))) ≤ L ^ (-(2 : ℝ)))
    (hL_ge : 8 / (2 * σ - 1) + 10 ≤ L)
    (ψ : DirichletCharacter ℂ q) (s : ℂ) (hs_lo : σ ≤ s.re) :
    let P_M := (Finset.Icc 1 (Nat.floor (2 * M))).filter (fun p => Nat.Prime p ∧ omega27Z L < (p : ℝ))
    (∑ p ∈ P_M, ‖ψ (p : ZMod q) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))‖ ^ 2) ≤ 1 / 4 := by
  intro P_M
  have h2σ1 : 0 < 2 * σ - 1 := by linarith
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hZ_pos : 0 < omega27Z L := by linarith
  let A_Z : ℕ := Nat.floor (omega27Z L)
  let B_M : ℕ := Nat.floor (2 * M)
  have hAZ_ge4 : 4 ≤ A_Z := Nat.le_floor hZ_ge4
  have hterm : ∀ p ∈ P_M, ‖ψ (p : ZMod q) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))‖ ^ 2 ≤ (p : ℝ) ^ (-(2 * σ)) := by
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
    have hre : (Complex.I * (u : ℂ) - s).re = -s.re := by simp
    rw [hre]
    have hpow_le : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp1) (by linarith)
    have h1 : ‖ψ (p : ZMod q)‖ * (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-σ) := by
      calc ‖ψ (p : ZMod q)‖ * (p : ℝ) ^ (-s.re)
          ≤ 1 * (p : ℝ) ^ (-σ) := mul_le_mul (ψ.norm_le_one _) hpow_le (Real.rpow_nonneg (le_of_lt hp_pos) _) zero_le_one
        _ = (p : ℝ) ^ (-σ) := one_mul _
    have hsq := sq_le_sq' (by linarith [mul_nonneg (norm_nonneg (ψ (p : ZMod q))) (Real.rpow_nonneg (le_of_lt hp_pos) (-s.re))]) h1
    calc (‖ψ (p : ZMod q)‖ * (p : ℝ) ^ (-s.re)) ^ 2
        ≤ ((p : ℝ) ^ (-σ)) ^ 2 := hsq
      _ = (p : ℝ) ^ (-(2 * σ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]; congr 1; push_cast; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  by_cases hAB : A_Z < B_M
  swap
  · have hemp : P_M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by
      have hpB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hpZ := (Finset.mem_filter.mp hp).2.2
      have hp_gt : A_Z < p := by
        have : (A_Z : ℝ) ≤ omega27Z L := Nat.floor_le (le_of_lt hZ_pos)
        exact_mod_cast (lt_of_le_of_lt this hpZ)
      omega)
    rw [hemp, Finset.sum_empty]; norm_num
  have hsub : P_M ⊆ Finset.Icc (A_Z + 1) B_M := fun p hp => by
    have hpB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hpZ := (Finset.mem_filter.mp hp).2.2
    have hp_gt : A_Z < p := by
      have : (A_Z : ℝ) ≤ omega27Z L := Nat.floor_le (le_of_lt hZ_pos)
      exact_mod_cast (lt_of_le_of_lt this hpZ)
    exact Finset.mem_Icc.mpr ⟨by omega, hpB⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans ?_
  have hstep : ∀ n ∈ Finset.Icc (A_Z + 1) B_M,
      (n : ℝ) ^ (-(2 * σ)) ≤ (((n - 1 : ℕ) : ℝ) ^ (-(2 * σ - 1)) - (n : ℝ) ^ (-(2 * σ - 1))) / (2 * σ - 1) := by
    intro n hn
    have hn1 : A_Z + 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hI : (((n - 1 : ℕ) : ℝ) ^ (-(2 * σ - 1)) - (n : ℝ) ^ (-(2 * σ - 1))) / (2 * σ - 1) =
        ∫ t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), t ^ (-(2 * σ)) := by
      have hd : ∀ t ∈ Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ),
          HasDerivAt (fun x : ℝ => -(x ^ (-(2 * σ - 1)) / (2 * σ - 1))) (t ^ (-(2 * σ))) t := fun t ht => by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.sub_le n 1)] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hn1_pos ht.1
        have h := ((Real.hasDerivAt_rpow_const (p := -(2 * σ - 1)) (Or.inl (ne_of_gt ht_pos))).div_const (2 * σ - 1)).neg
        convert h using 1
        rw [show -(2 * σ - 1) - 1 = -(2 * σ) by ring]
        field_simp [ne_of_gt h2σ1]
      have hc : ContinuousOn (fun t : ℝ => t ^ (-(2 * σ))) (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.sub_le n 1)]
        exact ContinuousOn.rpow_const continuousOn_id
          (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hn1_pos ht.1)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; ring
    rw [hI]
    have hconst : (n : ℝ) ^ (-(2 * σ)) = ∫ _t in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (-(2 * σ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hlen, one_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.sub_le n 1) intervalIntegrable_const ?_ (fun t ht => ?_)
    · exact (ContinuousOn.rpow_const continuousOn_id
        (fun t ht => Or.inl (ne_of_gt (lt_of_lt_of_le hn1_pos ht.1)))).intervalIntegrable_of_Icc
        (by exact_mod_cast Nat.sub_le n 1)
    · have ht_pos : 0 < t := lt_of_lt_of_le hn1_pos ht.1
      rw [Real.rpow_neg (le_of_lt hn_pos), Real.rpow_neg (le_of_lt ht_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
        (Real.rpow_le_rpow (le_of_lt ht_pos) ht.2 (by linarith))
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.sum_div]
  have htele : ∀ m : ℕ, A_Z + 1 ≤ m →
      (∑ n ∈ Finset.Icc (A_Z + 1) m, (((n - 1 : ℕ) : ℝ) ^ (-(2 * σ - 1)) - (n : ℝ) ^ (-(2 * σ - 1)))) =
      (A_Z : ℝ) ^ (-(2 * σ - 1)) - (m : ℝ) ^ (-(2 * σ - 1)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr : r < A_Z + 1
      · have heq : r + 1 = A_Z + 1 := by omega
        rw [heq, Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel]
      · have hsp : Finset.Icc (A_Z + 1) (r + 1) = insert (r + 1) (Finset.Icc (A_Z + 1) r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ih (by omega), Nat.add_sub_cancel]; ring
  rw [htele B_M (by omega)]
  have hAZ_half : omega27Z L / 2 ≤ (A_Z : ℝ) := by linarith [Nat.lt_floor_add_one (omega27Z L)]
  have hAZ_pow : (A_Z : ℝ) ^ (-(2 * σ - 1)) ≤ 2 * (omega27Z L) ^ (-(2 * σ - 1)) := by
    rw [Real.rpow_neg (Nat.cast_nonneg A_Z), Real.rpow_neg (le_of_lt hZ_pos)]
    have h1 : (omega27Z L / 2) ^ (2 * σ - 1) ≤ (A_Z : ℝ) ^ (2 * σ - 1) :=
      Real.rpow_le_rpow (by positivity) hAZ_half (le_of_lt h2σ1)
    have h2 := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (2 * σ - 1)) h1
    rw [Real.div_rpow (le_of_lt hZ_pos) (by norm_num), inv_div, div_eq_mul_inv] at h2
    have h2p : (2 : ℝ) ^ (2 * σ - 1) ≤ 2 := by
      calc (2 : ℝ) ^ (2 * σ - 1) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    exact h2.trans (mul_le_mul_of_nonneg_right h2p (by positivity))
  have hZ_exp : (omega27Z L) ^ (-(2 * σ - 1)) ≤ L ^ (-(2 : ℝ)) := by
    unfold omega27Z
    rw [← Real.exp_mul, show L ^ (0.24 : ℝ) * -(2 * σ - 1) = -((2 * σ - 1) * L ^ (0.24 : ℝ)) by ring]
    exact hL₂
  have hL2_inv : L ^ (-(2 : ℝ)) ≤ 1 / (L * 1) := by
    rw [mul_one, Real.rpow_neg (le_of_lt hL_pos), one_div]
    exact inv_anti₀ hL_pos (by
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  calc ((A_Z : ℝ) ^ (-(2 * σ - 1)) - (B_M : ℝ) ^ (-(2 * σ - 1))) / (2 * σ - 1)
      ≤ (A_Z : ℝ) ^ (-(2 * σ - 1)) / (2 * σ - 1) :=
        div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (Nat.cast_nonneg B_M) (-(2 * σ - 1))]) (le_of_lt h2σ1)
    _ ≤ 2 * (omega27Z L) ^ (-(2 * σ - 1)) / (2 * σ - 1) := div_le_div_of_nonneg_right hAZ_pow (le_of_lt h2σ1)
    _ ≤ 2 * (1 / (L * 1)) / (2 * σ - 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hZ_exp.trans hL2_inv) (by norm_num)) (le_of_lt h2σ1)
    _ ≤ 1 / 4 := by
        rw [mul_one, mul_one_div, div_div, div_le_iff₀ (by positivity)]
        have h1 : 8 ≤ (2 * σ - 1) * L := by
          have := (div_le_iff₀ h2σ1).mp (by linarith : 8 / (2 * σ - 1) ≤ L)
          linarith
        linarith

private lemma re2_prime_sum_prim_bound
    {σ₀ σ C_q C_N C_X M L u : ℝ} {N k f : ℕ} [NeZero N] [NeZero k] [NeZero f]
    (hσ₀_pos : 0 < σ₀) (hσ₀σ : σ₀ < σ) (hCq_nn : 0 ≤ C_q) (hCN : 1 ≤ C_N) (hCX : 1 ≤ C_X)
    (hN2 : 2 ≤ N) (hk1 : 1 ≤ k) (hL200 : 200 ≤ L) (hlogCX_L : Real.log (2 * C_X) ≤ L)
    (hlogN : Real.log (N : ℝ) ≤ C_N * L) (hM_ge4 : 4 ≤ M) (hM_leN : M ≤ C_X * (N : ℝ))
    (hkL : (k : ℝ) ≤ L ^ (7 : ℝ)) (hu : |u| ≤ M) (hZ_ge4 : 4 ≤ omega27Z L)
    (hf_dvd : f ∣ k * N) (hf_gt1 : 1 < f)
    (ψs : DirichletCharacter ℂ f) (_hψs_prim : ψs.IsPrimitive) (_hψs_ne1 : ψs ≠ 1)
    (hCq : ∀ y : ℝ, 2 ≤ y → ∀ w : ℝ,
      ‖∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime,
          ψs (p : ZMod f) * ((p : ℂ) ^ (-(Complex.I * (w : ℂ))))‖ ≤
        C_q * y ^ σ₀ * (Real.log ((f : ℝ) * (2 + |w| + y))) ^ 2)
    (s : ℂ) (hs_lo : σ ≤ s.re) (hs_hi : s.re ≤ 1 + 1 / L) (hs_im : |s.im| ≤ M ^ (2 : ℕ))
    (hAB : Nat.floor (omega27Z L) < Nat.floor (2 * M)) :
    let P_M := (Finset.Icc 1 (Nat.floor (2 * M))).filter (fun p => Nat.Prime p ∧ omega27Z L < (p : ℝ))
    let A_Z : ℕ := Nat.floor (omega27Z L)
    ‖∑ p ∈ P_M, ψs (p : ZMod f) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))‖ ≤
      C_q * (4 * C_N + 40) ^ 2 * L ^ (2 : ℕ) * (2 + 2 / (σ - σ₀)) * (A_Z : ℝ) ^ (-(σ - σ₀)) := by
  intro P_M A_Z
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hM_pos : 0 < M := by linarith
  have hZ_pos : 0 < omega27Z L := by linarith
  have hδ_pos : 0 < σ - σ₀ := by linarith
  have hf_pos : 0 < f := by omega
  let B_M : ℕ := Nat.floor (2 * M)
  have hAZ_ge4 : 4 ≤ A_Z := Nat.le_floor hZ_ge4
  let w : ℝ := s.im - u
  have hpow_rew : ∀ p : ℕ, 1 ≤ p →
      ((p : ℂ) ^ (Complex.I * (u : ℂ) - s)) =
      ((p : ℂ) ^ (-(Complex.I * (w : ℂ)))) * ((((p : ℝ) ^ (-s.re)) : ℝ) : ℂ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (((p : ℝ) ^ (-s.re) : ℝ) : ℂ) = ((p : ℂ) ^ ((-s.re : ℝ) : ℂ)) := by
      rw [Complex.ofReal_cpow (le_of_lt hp_pos)]; simp
    rw [h1, ← Complex.cpow_add _ _ hne]
    congr 1
    apply Complex.ext
    · simp [w]
    · simp [w]
  let g_p : ℕ → ℂ := fun n => if Nat.Prime n then ψs (n : ZMod f) * ((n : ℂ) ^ (-(Complex.I * (w : ℂ)))) else 0
  have hrew_S : (∑ p ∈ P_M, ψs (p : ZMod f) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))) =
      ∑ n ∈ Finset.Icc (A_Z + 1) B_M, g_p n * ((((n : ℝ) ^ (-s.re)) : ℝ) : ℂ) := by
    have hsub : P_M ⊆ Finset.Icc (A_Z + 1) B_M := fun p hp => by
      have hpB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hpZ := (Finset.mem_filter.mp hp).2.2
      have hp_gt : A_Z < p := by
        have : (A_Z : ℝ) ≤ omega27Z L := Nat.floor_le (le_of_lt hZ_pos)
        exact_mod_cast (lt_of_le_of_lt this hpZ)
      exact Finset.mem_Icc.mpr ⟨by omega, hpB⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun p hp => ?_)
      have hpr := (Finset.mem_filter.mp hp).2.1
      dsimp only [g_p]; rw [if_pos hpr, hpow_rew p hpr.pos, mul_assoc]
    · intro n hn hnot
      have hnot_pr : ¬ Nat.Prime n := by
        intro hpr; apply hnot
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, (Finset.mem_Icc.mp hn).2⟩, hpr, ?_⟩
        have h1 : omega27Z L < (A_Z : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (A_Z : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        linarith
      dsimp only [g_p]; rw [if_neg hnot_pr, zero_mul]
  rw [hrew_S]
  have hlog_qrh : ∀ k' : ℕ, A_Z ≤ k' → k' ≤ B_M →
      Real.log ((f : ℝ) * (2 + |w| + (k' : ℝ))) ≤ (4 * C_N + 40) * L := by
    intro k' _ hk'B
    haveI : NeZero (k * N) := ⟨mul_ne_zero (NeZero.ne k) (NeZero.ne N)⟩
    have hf_le : (f : ℝ) ≤ ((k * N : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne (k * N))) hf_dvd
    have hlog_f : Real.log (f : ℝ) ≤ (C_N + 10) * L := by
      have h1 : Real.log (f : ℝ) ≤ Real.log ((k * N : ℕ) : ℝ) := Real.log_le_log (Nat.cast_pos.mpr hf_pos) hf_le
      have hlogk : Real.log (k : ℝ) ≤ 7 * L := by
        have hk_le : (k : ℝ) ≤ Real.exp (7 * L) := by
          calc (k : ℝ) ≤ L ^ (7 : ℝ) := hkL
            _ = Real.exp (7 * Real.log L) := by rw [Real.rpow_def_of_pos hL_pos, mul_comm]
            _ ≤ Real.exp (7 * L) := Real.exp_le_exp.mpr (by linarith [Real.log_le_sub_one_of_pos hL_pos])
        have := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hk_le; rwa [Real.log_exp] at this
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr (by omega)).ne'] at h1
      linarith
    have hlogM : Real.log M ≤ (C_N + 1) * L := by
      have hM_le2 : M ≤ (2 * C_X) * (N : ℝ) := by linarith
      calc Real.log M ≤ Real.log ((2 * C_X) * (N : ℝ)) := Real.log_le_log hM_pos hM_le2
        _ = Real.log (2 * C_X) + Real.log (N : ℝ) := Real.log_mul (by positivity) (Nat.cast_pos.mpr (by omega)).ne'
        _ ≤ L + C_N * L := add_le_add hlogCX_L hlogN
        _ = (C_N + 1) * L := by ring
    have h2wk : 2 + |w| + (k' : ℝ) ≤ 4 * M ^ (2 : ℕ) := by
      have hw_bd : |w| ≤ M ^ (2 : ℕ) + M := by
        dsimp only [w]; calc |s.im - u| ≤ |s.im| + |u| := abs_sub _ _
          _ ≤ M ^ (2 : ℕ) + M := add_le_add hs_im hu
      have hk'_le : (k' : ℝ) ≤ 2 * M :=
        (by exact_mod_cast hk'B : (k' : ℝ) ≤ (B_M : ℝ)).trans (Nat.floor_le (by positivity))
      have h4M_le : 4 * M ≤ M ^ (2 : ℕ) := by rw [sq]; exact mul_le_mul_of_nonneg_right hM_ge4 (le_of_lt hM_pos)
      linarith
    have hlog_2wk : Real.log (2 + |w| + (k' : ℝ)) ≤ 2 + 2 * (C_N + 1) * L := by
      calc Real.log (2 + |w| + (k' : ℝ))
          ≤ Real.log (4 * M ^ (2 : ℕ)) := Real.log_le_log (by positivity) h2wk
        _ = Real.log 4 + 2 * Real.log M := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
        _ ≤ 2 + 2 * ((C_N + 1) * L) := by
            have hlog4 : Real.log 4 ≤ 2 := by
              have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
                calc (4 : ℝ) = 2 ^ 2 := by norm_num
                  _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
                  _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
              have := Real.log_le_log (by norm_num) h4e2; rwa [Real.log_exp] at this
            linarith
        _ = 2 + 2 * (C_N + 1) * L := by ring
    rw [Real.log_mul (Nat.cast_pos.mpr hf_pos).ne' (by positivity)]
    have hCNL_nn : 0 ≤ C_N * L := by positivity
    linarith
  have hS_qrh : ∀ k' : ℕ, A_Z ≤ k' → k' ≤ B_M →
      ‖∑ n ∈ Finset.Icc 1 k', g_p n‖ ≤ (C_q * ((4 * C_N + 40) * L) ^ 2) * (k' : ℝ) ^ σ₀ := by
    intro k' hk1' hk2'
    have hrew_sum : (∑ n ∈ Finset.Icc 1 k', g_p n) =
        ∑ p ∈ (Finset.Icc 1 (Nat.floor (k' : ℝ))).filter Nat.Prime,
          ψs (p : ZMod f) * ((p : ℂ) ^ (-(Complex.I * (w : ℂ)))) := by
      rw [Nat.floor_natCast, Finset.sum_filter]
    rw [hrew_sum]
    have hk'_ge2 : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (by omega : 2 ≤ k')
    have hq := hCq (k' : ℝ) hk'_ge2 w
    have hlog_nn : 0 ≤ Real.log ((f : ℝ) * (2 + |w| + (k' : ℝ))) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hf_pos)
        (by linarith [abs_nonneg w, show (0 : ℝ) ≤ (k' : ℝ) from Nat.cast_nonneg k']))
    have hlog_sq : (Real.log ((f : ℝ) * (2 + |w| + (k' : ℝ)))) ^ 2 ≤ ((4 * C_N + 40) * L) ^ 2 := by
      have hpos_rhs : 0 ≤ (4 * C_N + 40) * L := by positivity
      exact sq_le_sq' (by linarith) (hlog_qrh k' hk1' hk2')
    calc ‖∑ p ∈ (Finset.Icc 1 (Nat.floor (k' : ℝ))).filter Nat.Prime,
            ψs (p : ZMod f) * ((p : ℂ) ^ (-(Complex.I * (w : ℂ))))‖
        ≤ C_q * (k' : ℝ) ^ σ₀ * (Real.log ((f : ℝ) * (2 + |w| + (k' : ℝ)))) ^ 2 := hq
      _ ≤ C_q * (k' : ℝ) ^ σ₀ * ((4 * C_N + 40) * L) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog_sq (mul_nonneg hCq_nn (Real.rpow_nonneg (Nat.cast_nonneg k') σ₀))
      _ = (C_q * ((4 * C_N + 40) * L) ^ 2) * (k' : ℝ) ^ σ₀ := by ring
  have habel := abel_sum_rpow_neg_bound g_p (by omega) hAB hσ₀_pos (lt_of_lt_of_le hσ₀σ hs_lo)
    (mul_nonneg hCq_nn (sq_nonneg _)) hS_qrh
  refine habel.trans ?_
  have hsre_le2 : s.re ≤ 2 := by
    have : 1 / L ≤ 1 := div_le_one_of_le₀ hL1 (le_of_lt hL_pos)
    linarith
  have hrat_le : s.re / (s.re - σ₀) ≤ 2 / (σ - σ₀) :=
    div_le_div₀ (by norm_num) hsre_le2 hδ_pos (by linarith)
  have hpow_le : (A_Z : ℝ) ^ (-(s.re - σ₀)) ≤ (A_Z : ℝ) ^ (-(σ - σ₀)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ A_Z)) (by linarith)
  calc C_q * ((4 * C_N + 40) * L) ^ 2 * (2 + s.re / (s.re - σ₀)) * (A_Z : ℝ) ^ (-(s.re - σ₀))
      ≤ C_q * ((4 * C_N + 40) * L) ^ 2 * (2 + 2 / (σ - σ₀)) * (A_Z : ℝ) ^ (-(σ - σ₀)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCq_nn (sq_nonneg _))) hpow_le
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _ = C_q * (4 * C_N + 40) ^ 2 * L ^ (2 : ℕ) * (2 + 2 / (σ - σ₀)) * (A_Z : ℝ) ^ (-(σ - σ₀)) := by ring

/-- **Prime Dirichlet polynomial bound on `σ ≤ s.re ≤ c₀, |s.im| ≤ T_P` (`paper/main.tex` line 372):**
from `QRHPrimeSumInput θ` applied to `ψ.primitiveCharacter`, for `θ < σ < 1`, `ψ ≠ 1 mod (k * N)`,
and `L ≥ L₀`, we have `‖∑_{Z < p ≤ 2M} ψ(p) p^(i u - s)‖ ≤ 1/4` and `∑_{Z < p ≤ 2M} p^(-2σ) ≤ 1/4`! -/
lemma re2_prime_sum_small {θ σ : ℝ} (hθ : 1 / 2 ≤ θ) (hθσ : θ < σ) (hσ1 : σ < 1)
    (hQRH : QRHPrimeSumInput θ) (C_N C_X : ℝ) (hCN : 1 ≤ C_N) (hCX : 1 ≤ C_X) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N k : ℕ} [NeZero N] [NeZero k], 2 ≤ N → 1 ≤ k →
        ∀ {M x L u : ℝ},
          L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
          x ^ ((1 : ℝ) / 5) / 2 ≤ M → M ≤ C_X * (N : ℝ) →
          (k : ℝ) ≤ L ^ (7 : ℝ) → |u| ≤ M →
          ∀ (ψ : DirichletCharacter ℂ (k * N)), ψ ≠ 1 →
            ∀ s : ℂ, σ ≤ s.re → s.re ≤ 1 + 1 / L → |s.im| ≤ M ^ (2 : ℕ) →
              let P_M := (Finset.Icc 1 (Nat.floor (2 * M))).filter (fun p => Nat.Prime p ∧ omega27Z L < (p : ℝ))
              ‖∑ p ∈ P_M, ψ (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))‖ ≤ 1 / 4 ∧
              (∑ p ∈ P_M, ‖ψ (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))‖ ^ 2) ≤ 1 / 4 := by
  let σ₀ : ℝ := (θ + σ) / 2
  have hθσ₀ : θ < σ₀ := by dsimp only [σ₀]; linarith
  have hσ₀σ : σ₀ < σ := by dsimp only [σ₀]; linarith
  have hσ₀_pos : 0 < σ₀ := by linarith
  have hσ₀_lt1 : σ₀ < 1 := by linarith
  have hδ_pos : 0 < σ - σ₀ := by linarith
  obtain ⟨C_q, hCq_nn, hCq⟩ := hQRH σ₀ hθσ₀ hσ₀_lt1
  let K_ab : ℝ := (C_q + 1) * (2 + 2 / (σ - σ₀)) * (4 * C_N + 40) ^ 2 + 4 * C_N + 40
  have hKab_pos : 0 < K_ab := by positivity
  -- Need `K_ab * L^2 * exp(-(σ - σ₀) * L^0.24) ≤ 1 / 4` and `(2 * σ - 1)⁻¹ * exp(-(2 * σ - 1) * L^0.24) ≤ 1 / 4`!
  obtain ⟨L₁, hL₁2, hL₁⟩ := exists_exp_neg_rpow_le_rpow_neg (c := σ - σ₀) (α := (0.24 : ℝ))
    hδ_pos (by norm_num) 4
  have h2σ1 : 0 < 2 * σ - 1 := by linarith
  obtain ⟨L₂, hL₂2, hL₂⟩ := exists_exp_neg_rpow_le_rpow_neg (c := 2 * σ - 1) (α := (0.24 : ℝ))
    h2σ1 (by norm_num) 2
  let L_c : ℝ := max (max (4 * K_ab + 10) (8 / (2 * σ - 1) + 10)) (max 200 (20 * Real.log (2 * C_X) + 20))
  let L₀ : ℝ := max (max L₁ L₂) L_c
  have hL₀_200 : 200 ≤ L₀ :=
    ((le_max_left (200 : ℝ) _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨L₀, by linarith, ?_⟩
  intro N k _ _ hN2 hk1 M x L u hL hx_exp hlogN hMx hM_leN hkL hu ψ hψ_ne1 s hs_lo hs_hi hs_im
  haveI : NeZero (k * N) := ⟨mul_ne_zero (NeZero.ne k) (NeZero.ne N)⟩
  have hL200 : 200 ≤ L := ((le_max_left (200 : ℝ) _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hL)
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hM_ge4 : 4 ≤ M := by
    have hx_pow : Real.exp (L / 5) ≤ x ^ ((1 : ℝ) / 5) := by
      have h1 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos L)) hx_exp (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.exp_mul] at h1; simpa [div_eq_mul_inv] using h1
    have h8 : (8 : ℝ) ≤ Real.exp (L / 5) := by
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (L / 5) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hM_pos : 0 < M := by linarith
  have hZ_ge4 : 4 ≤ omega27Z L := by
    unfold omega27Z
    have hpow := Real.rpow_le_rpow (by norm_num) (show (2 : ℝ) ^ (5 : ℕ) ≤ L by linarith) (by norm_num : (0 : ℝ) ≤ 0.24)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
    have h2le : (2 : ℝ) ≤ L ^ (0.24 : ℝ) := by
      have h21 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      calc (2 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) * 0.24) := by
            conv_lhs => rw [h21]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ L ^ (0.24 : ℝ) := hpow
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (L ^ (0.24 : ℝ)) := Real.exp_le_exp.mpr h2le
  have hZ_pos : 0 < omega27Z L := by linarith
  let P_M := (Finset.Icc 1 (Nat.floor (2 * M))).filter (fun p => Nat.Prime p ∧ omega27Z L < (p : ℝ))
  let A_Z : ℕ := Nat.floor (omega27Z L)
  let B_M : ℕ := Nat.floor (2 * M)
  have hAZ_ge4 : 4 ≤ A_Z := Nat.le_floor hZ_ge4
  -- Part 2: via `re2_prime_sum_sq_small`!
  have hPart2 : (∑ p ∈ P_M, ‖ψ (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))‖ ^ 2) ≤ 1 / 4 :=
    re2_prime_sum_sq_small (by linarith) hσ1 hL200 hM_pos hZ_ge4
      (hL₂ L (((le_max_right _ _).trans (le_max_left _ _)).trans hL))
      (((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL))
      ψ s hs_lo
  refine ⟨?_, hPart2⟩
  -- Part 1: pass from `ψ` to `ψ* = ψ.primitiveCharacter` of conductor `f = ψ.conductor` (`1 < f`, `f ∣ k * N`)!
  by_cases hAB : A_Z < B_M
  swap
  · have hemp : P_M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by
      have hpB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hpZ := (Finset.mem_filter.mp hp).2.2
      have hp_gt : A_Z < p := by
        have : (A_Z : ℝ) ≤ omega27Z L := Nat.floor_le (le_of_lt hZ_pos)
        exact_mod_cast (lt_of_le_of_lt this hpZ)
      omega)
    change ‖∑ p ∈ P_M, ψ (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))‖ ≤ 1 / 4
    rw [hemp, Finset.sum_empty, norm_zero]; norm_num
  let f : ℕ := ψ.conductor
  let ψs : DirichletCharacter ℂ f := ψ.primitiveCharacter
  have hf_dvd : f ∣ k * N := ψ.conductor_dvd_level
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hf_dvd (Nat.pos_of_ne_zero (NeZero.ne (k * N)))
  haveI : NeZero f := ⟨by omega⟩
  have hf_gt1 : 1 < f := by
    have hne1 : f ≠ 1 := fun h => hψ_ne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
    omega
  have hψs_prim : ψs.IsPrimitive := ψ.primitiveCharacter_isPrimitive
  have hψs_ne1 : ψs ≠ 1 := by
    intro h1
    apply hψ_ne1
    have hch : (DirichletCharacter.changeLevel hf_dvd) ψs = ψ := ψ.changeLevel_primitiveCharacter
    rw [h1, map_one] at hch
    exact hch.symm
  -- For any prime `p` coprime to `k * N`, `ψ(p) = ψ*(p)`!
  have hψ_eq_ψs : ∀ p : ℕ, Nat.Coprime p (k * N) → ψ (p : ZMod (k * N)) = ψs (p : ZMod f) := by
    intro p hcop
    have hch : (DirichletCharacter.changeLevel hf_dvd) ψs (p : ZMod (k * N)) = ψ (p : ZMod (k * N)) :=
      congrArg (fun χ : DirichletCharacter ℂ (k * N) => χ (p : ZMod (k * N))) ψ.changeLevel_primitiveCharacter
    have hval := DirichletCharacter.changeLevel_eq_cast_of_dvd ψs hf_dvd (ZMod.unitOfCoprime p hcop)
    simp only [ZMod.coe_unitOfCoprime, hf_dvd, ZMod.cast_natCast] at hval
    rw [← hch, hval]
  -- Split `∑_{p ∈ P_M} ψ(p) p^(i u - s)` into `∑_{p ∈ P_M} ψ*(p) p^(i u - s)` + diff over `p ∣ k * N` (`p > Z`)!
  let w : ℝ := s.im - u
  have hpow_rew : ∀ p : ℕ, 1 ≤ p →
      ((p : ℂ) ^ (Complex.I * (u : ℂ) - s)) =
      ((p : ℂ) ^ (-(Complex.I * (w : ℂ)))) * ((((p : ℝ) ^ (-s.re)) : ℝ) : ℂ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : (((p : ℝ) ^ (-s.re) : ℝ) : ℂ) = ((p : ℂ) ^ ((-s.re : ℝ) : ℂ)) := by
      rw [Complex.ofReal_cpow (le_of_lt hp_pos)]; simp
    rw [h1, ← Complex.cpow_add _ _ hne]
    congr 1
    apply Complex.ext
    · simp [w]
    · simp [w]
  let S_prim : ℂ := ∑ p ∈ P_M, ψs (p : ZMod f) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))
  -- Difference between `ψ` and `ψ*` on `P_M`: at most `2 * #(k*N).primeFactors * Z^(-σ)`!
  have hdiff_kN : ‖(∑ p ∈ P_M, ψ (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))) - S_prim‖ ≤
      (4 * C_N + 40) * L * (omega27Z L) ^ (-σ) := by
    dsimp only [S_prim]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ P_M,
        ‖ψ (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s)) -
          ψs (p : ZMod f) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))‖ ≤
        if p ∣ k * N then 2 * (omega27Z L) ^ (-σ) else 0 := by
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2.1
      have hpZ := (Finset.mem_filter.mp hp).2.2
      by_cases hdvd : p ∣ k * N
      · rw [if_pos hdvd, ← sub_mul, norm_mul, ← Complex.ofReal_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hpr.pos)]
        have hre : (Complex.I * (u : ℂ) - s).re = -s.re := by simp
        rw [hre]
        have h1 : ‖ψ (p : ZMod (k * N)) - ψs (p : ZMod f)‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [ψ.norm_le_one (p : ZMod (k * N)), ψs.norm_le_one (p : ZMod f)])
        have h2 : (p : ℝ) ^ (-s.re) ≤ (omega27Z L) ^ (-σ) := by
          calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-σ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_le) (by linarith)
            _ ≤ (omega27Z L) ^ (-σ) := by
                rw [Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_neg (le_of_lt hZ_pos)]
                exact inv_anti₀ (Real.rpow_pos_of_pos hZ_pos σ)
                  (Real.rpow_le_rpow (le_of_lt hZ_pos) (le_of_lt hpZ) (by linarith))
        exact mul_le_mul h1 h2 (Real.rpow_nonneg (Nat.cast_nonneg p) _) (by norm_num)
      · rw [if_neg hdvd]
        have hcop : Nat.Coprime p (k * N) := hpr.coprime_iff_not_dvd.mpr hdvd
        rw [hψ_eq_ψs p hcop, sub_self, norm_zero]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : P_M.filter (fun p => p ∣ k * N) ⊆ (k * N).primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1,
        (Finset.mem_filter.mp hp).2, NeZero.ne (k * N)⟩
    have hcard : ((P_M.filter (fun p => p ∣ k * N)).card : ℝ) ≤ (2 * C_N + 20) * L := by
      have h1 : ((P_M.filter (fun p => p ∣ k * N)).card : ℝ) ≤ ((k * N).primeFactors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 := primeFactors_card_le_two_log (Nat.pos_of_ne_zero (NeZero.ne (k * N)))
      have hlog_kN : Real.log ((k * N : ℕ) : ℝ) ≤ (C_N + 10) * L := by
        rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr (by omega)).ne']
        have hlogk : Real.log (k : ℝ) ≤ 7 * L := by
          have hk_le : (k : ℝ) ≤ Real.exp (7 * L) := by
            calc (k : ℝ) ≤ L ^ (7 : ℝ) := hkL
              _ = Real.exp (7 * Real.log L) := by rw [Real.rpow_def_of_pos hL_pos, mul_comm]
              _ ≤ Real.exp (7 * L) := Real.exp_le_exp.mpr (by linarith [Real.log_le_sub_one_of_pos hL_pos])
          have := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hk_le
          rwa [Real.log_exp] at this
        linarith
      linarith
    calc ((P_M.filter (fun p => p ∣ k * N)).card : ℝ) * (2 * (omega27Z L) ^ (-σ))
        ≤ ((2 * C_N + 20) * L) * (2 * (omega27Z L) ^ (-σ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (4 * C_N + 40) * L * (omega27Z L) ^ (-σ) := by ring
  -- Bound `‖S_prim‖` via `re2_prime_sum_prim_bound`!
  have hlogCX_L : Real.log (2 * C_X) ≤ L := by
    have h := ((le_max_right (200 : ℝ) _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hL)
    linarith
  have hS_prim_bd : ‖S_prim‖ ≤
      C_q * (4 * C_N + 40) ^ 2 * L ^ (2 : ℕ) * (2 + 2 / (σ - σ₀)) * (A_Z : ℝ) ^ (-(σ - σ₀)) :=
    re2_prime_sum_prim_bound hσ₀_pos hσ₀σ hCq_nn hCN hCX hN2 hk1 hL200 hlogCX_L hlogN
      hM_ge4 hM_leN hkL hu hZ_ge4 hf_dvd hf_gt1 ψs hψs_prim hψs_ne1
      (fun y hy w => hCq f hf_gt1 ψs hψs_prim hψs_ne1 y hy w) s hs_lo hs_hi hs_im hAB
  -- Combine `hdiff_kN` and `hS_prim_bd`, using `(A_Z)^(-(σ - σ₀)) ≤ 2 * (omega27Z L)^(-(σ - σ₀)) ≤ 2 * L^(-4)`!
  have hAZ_pow : (A_Z : ℝ) ^ (-(σ - σ₀)) ≤ 2 * (omega27Z L) ^ (-(σ - σ₀)) := by
    have hAZ_half : omega27Z L / 2 ≤ (A_Z : ℝ) := by linarith [Nat.lt_floor_add_one (omega27Z L)]
    rw [Real.rpow_neg (Nat.cast_nonneg A_Z), Real.rpow_neg (le_of_lt hZ_pos)]
    have h1 : (omega27Z L / 2) ^ (σ - σ₀) ≤ (A_Z : ℝ) ^ (σ - σ₀) :=
      Real.rpow_le_rpow (by positivity) hAZ_half (le_of_lt hδ_pos)
    have h2 := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (σ - σ₀)) h1
    rw [Real.div_rpow (le_of_lt hZ_pos) (by norm_num), inv_div, div_eq_mul_inv] at h2
    have h2p : (2 : ℝ) ^ (σ - σ₀) ≤ 2 := by
      calc (2 : ℝ) ^ (σ - σ₀) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    exact h2.trans (mul_le_mul_of_nonneg_right h2p (by positivity))
  have hZ_pow : (omega27Z L) ^ (-(σ - σ₀)) ≤ L ^ (-(4 : ℝ)) := by
    have h := hL₁ L (((le_max_left _ _).trans (le_max_left _ _)).trans hL)
    unfold omega27Z
    rw [← Real.exp_mul, show L ^ (0.24 : ℝ) * -(σ - σ₀) = -((σ - σ₀) * L ^ (0.24 : ℝ)) by ring]
    exact h
  have hZ_sig : (omega27Z L) ^ (-σ) ≤ (omega27Z L) ^ (-(σ - σ₀)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have htri := norm_le_norm_add_norm_sub'
    (∑ p ∈ P_M, ψ (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))) S_prim
  have hL_ge : 4 * K_ab + 10 ≤ L :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL)
  have hL2_nn : 0 ≤ (4 * C_N + 40) * L := mul_nonneg (by linarith) (le_of_lt hL_pos)
  have hfac_nn : 0 ≤ C_q * (4 * C_N + 40) ^ 2 * L ^ (2 : ℕ) * (2 + 2 / (σ - σ₀)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCq_nn (sq_nonneg _)) (sq_nonneg L))
      (add_nonneg (by norm_num) (div_nonneg (by norm_num) (le_of_lt hδ_pos)))
  calc ‖∑ p ∈ P_M, ψ (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))‖
      ≤ ‖S_prim‖ + ‖(∑ p ∈ P_M, ψ (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))) - S_prim‖ := htri
    _ ≤ C_q * (4 * C_N + 40) ^ 2 * L ^ (2 : ℕ) * (2 + 2 / (σ - σ₀)) * (2 * L ^ (-(4 : ℝ))) +
        (4 * C_N + 40) * L * L ^ (-(4 : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left (hAZ_pow.trans (mul_le_mul_of_nonneg_left hZ_pow (by norm_num))) hfac_nn
          have h2 := mul_le_mul_of_nonneg_left (hZ_sig.trans hZ_pow) hL2_nn
          linarith
    _ ≤ (2 * C_q * (4 * C_N + 40) ^ 2 * (2 + 2 / (σ - σ₀)) + (4 * C_N + 40)) * (L ^ (2 : ℕ) * L ^ (-(4 : ℝ))) := by
          have hL_le2 : L ≤ L ^ (2 : ℕ) := by rw [sq]; exact le_mul_of_one_le_right (le_of_lt hL_pos) hL1
          have h1 : (4 * C_N + 40) * L * L ^ (-(4 : ℝ)) ≤ (4 * C_N + 40) * (L ^ (2 : ℕ) * L ^ (-(4 : ℝ))) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le2 (by linarith : 0 ≤ 4 * C_N + 40))
              (Real.rpow_nonneg (le_of_lt hL_pos) (-(4 : ℝ)))
            linarith
          linarith
    _ ≤ K_ab * (1 / L) := by
          have hle_K : 2 * C_q * (4 * C_N + 40) ^ 2 * (2 + 2 / (σ - σ₀)) + (4 * C_N + 40) ≤ 2 * K_ab := by
            have hterm_nn : 0 ≤ (2 + 2 / (σ - σ₀)) * (4 * C_N + 40) ^ 2 :=
              mul_nonneg (add_nonneg (by norm_num) (div_nonneg (by norm_num) (le_of_lt hδ_pos))) (sq_nonneg _)
            have h1 : 2 * C_q * (4 * C_N + 40) ^ 2 * (2 + 2 / (σ - σ₀)) ≤
                2 * ((C_q + 1) * (2 + 2 / (σ - σ₀)) * (4 * C_N + 40) ^ 2) := by
              have := mul_le_mul_of_nonneg_right (by linarith : 2 * C_q ≤ 2 * (C_q + 1)) hterm_nn
              linarith
            dsimp only [K_ab]; linarith
          have hL200' : L ^ (2 : ℕ) * L ^ (-(4 : ℝ)) ≤ 1 / (200 * L) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hL_pos, show ((2 : ℕ) : ℝ) + -(4 : ℝ) = -(2 : ℝ) by norm_num,
                Real.rpow_neg (le_of_lt hL_pos),
                show L ^ (2 : ℝ) = L * L by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
            rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
            exact mul_le_mul_of_nonneg_right hL200 (le_of_lt hL_pos)
          have hprod_le := mul_le_mul hle_K hL200' (mul_nonneg (sq_nonneg L) (Real.rpow_nonneg (le_of_lt hL_pos) _))
            (by linarith)
          calc (2 * C_q * (4 * C_N + 40) ^ 2 * (2 + 2 / (σ - σ₀)) + (4 * C_N + 40)) * (L ^ (2 : ℕ) * L ^ (-(4 : ℝ)))
              ≤ (2 * K_ab) * (1 / (200 * L)) := hprod_le
            _ = (K_ab / 100) * (1 / L) := by ring
            _ ≤ K_ab * (1 / L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 1 / 4 := by
          rw [mul_one_div, div_le_iff₀ hL_pos]; linarith

private lemma re2_perron_contour_shift_bound
    {σ C_N M L H : ℝ} (hσ_lo : 1 / 2 < σ) (hσ1 : σ < 1) (hCN : 1 ≤ C_N)
    (hL200 : 200 ≤ L) (hM_ge4 : 4 ≤ M) (hlogM_le : Real.log M ≤ (C_N + 1) * L)
    (hH_ge1 : 1 ≤ H) (hH_le3M : H ≤ 3 * M)
    (F : ℂ → ℂ) (hF_diff : ∀ s : ℂ, DifferentiableAt ℂ F s)
    (hF_bd : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 1 + 1 / L → |s.im| ≤ M ^ (2 : ℕ) → ‖F s‖ ≤ Real.exp (1 / 2)) :
    let c₀ : ℝ := 1 + 1 / L
    let T_P : ℝ := M ^ (2 : ℕ)
    let C_vert : ℝ := 4 * Real.exp (1 / 2) * (1 / σ + 4 * (C_N + 2))
    ‖(1 / (2 * ↑π : ℂ)) * (∫ t in (-T_P)..T_P,
        F ((c₀ : ℂ) + (t : ℂ) * Complex.I) * ((H : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) /
          ((c₀ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      (C_vert + 20 * Real.exp (1 / 2)) * M ^ σ * L := by
  intro c₀ T_P C_vert
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hM_pos : 0 < M := by linarith
  have hH_pos : 0 < H := by linarith
  have hσ_pos : 0 < σ := by linarith
  have hc₀_gt1 : 1 < c₀ := by dsimp only [c₀]; linarith [div_pos zero_lt_one hL_pos]
  have hTP_pos : 0 < T_P := by dsimp only [T_P]; positivity
  have hTP_ge1 : 1 ≤ T_P := by
    dsimp only [T_P]; rw [sq]; exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hHc0_54 : H ^ c₀ ≤ 9 * M ^ ((5 : ℝ) / 4) := by
    have hc₀_le : c₀ ≤ (5 : ℝ) / 4 := by
      dsimp only [c₀]
      have : 1 / L ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    calc H ^ c₀ ≤ H ^ ((5 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hH_ge1 hc₀_le
      _ ≤ (3 * M) ^ ((5 : ℝ) / 4) := Real.rpow_le_rpow (le_of_lt hH_pos) hH_le3M (by norm_num)
      _ = (3 : ℝ) ^ ((5 : ℝ) / 4) * M ^ ((5 : ℝ) / 4) := Real.mul_rpow (by norm_num) (le_of_lt hM_pos)
      _ ≤ 9 * M ^ ((5 : ℝ) / 4) := by
          have h3 : (3 : ℝ) ^ ((5 : ℝ) / 4) ≤ 9 := by
            calc (3 : ℝ) ^ ((5 : ℝ) / 4) ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 9 := by norm_num
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
  let G : ℂ → ℂ := fun s => F s * ((H : ℂ) ^ s) / s
  have hG_diff : DifferentiableOn ℂ G (Set.uIcc σ c₀ ×ℂ Set.uIcc (-T_P) T_P) := by
    intro s hs
    have hs_re : σ ≤ s.re := by
      have h1 := hs.1; rw [Set.uIcc_of_le (by linarith)] at h1; exact h1.1
    have hs0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs_re; linarith
    have hH_diff : DifferentiableAt ℂ (fun z : ℂ => (H : ℂ) ^ z) s := by
      have hrew : (fun z : ℂ => (H : ℂ) ^ z) = fun z : ℂ => Complex.exp (Complex.log (H : ℂ) * z) :=
        funext (fun z => Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hH_pos)) z)
      rw [hrew]
      exact ((differentiableAt_const _).mul differentiableAt_id).cexp
    exact (((hF_diff s).mul hH_diff).div differentiableAt_id hs0).differentiableWithinAt
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G (⟨σ, -T_P⟩ : ℂ) (⟨c₀, T_P⟩ : ℂ) hG_diff
  simp only [Complex.ofReal_neg, smul_eq_mul] at hcauchy
  have hshift_eq :
      (1 / (2 * ↑π : ℂ)) * (∫ t in (-T_P)..T_P, G ((c₀ : ℂ) + (t : ℂ) * Complex.I)) =
      (1 / (2 * ↑π : ℂ)) * (∫ t in (-T_P)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I)) +
      (Complex.I / (2 * ↑π : ℂ)) * (∫ x in σ..c₀, G ((x : ℂ) + (-T_P : ℂ) * Complex.I)) -
      (Complex.I / (2 * ↑π : ℂ)) * (∫ x in σ..c₀, G ((x : ℂ) + (T_P : ℂ) * Complex.I)) := by
    have h2pi_ne : (2 * ↑π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    have hI_ne : (2 * ↑π * Complex.I : ℂ) ≠ 0 := mul_ne_zero h2pi_ne Complex.I_ne_zero
    apply mul_left_cancel₀ hI_ne
    linear_combination (by field_simp [h2pi_ne, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]; ring :
      (2 * ↑π * Complex.I) * ((1 / (2 * ↑π : ℂ)) * (∫ t in (-T_P)..T_P, G ((c₀ : ℂ) + (t : ℂ) * Complex.I))) -
      (2 * ↑π * Complex.I) * ((1 / (2 * ↑π : ℂ)) * (∫ t in (-T_P)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I)) +
        (Complex.I / (2 * ↑π : ℂ)) * (∫ x in σ..c₀, G ((x : ℂ) + (-T_P : ℂ) * Complex.I)) -
        (Complex.I / (2 * ↑π : ℂ)) * (∫ x in σ..c₀, G ((x : ℂ) + (T_P : ℂ) * Complex.I))) =
      (∫ x in σ..c₀, G ((x : ℂ) + (-T_P : ℂ) * Complex.I)) -
      (∫ x in σ..c₀, G ((x : ℂ) + (T_P : ℂ) * Complex.I)) +
      Complex.I * (∫ t in (-T_P)..T_P, G ((c₀ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.I * (∫ t in (-T_P)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I))) + hcauchy
  have hvert_bd : ‖(1 / (2 * ↑π : ℂ)) * (∫ t in (-T_P)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      C_vert * M ^ σ * L := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hG_int_v : ∀ a b : ℝ, -T_P ≤ a → a ≤ b → b ≤ T_P →
        IntervalIntegrable (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) volume a b := fun a b ha hab hb =>
      (hG_diff.continuousOn.comp (by fun_prop) (fun t ht => by
        rw [Set.uIcc_of_le hab] at ht
        constructor
        · rw [Set.uIcc_of_le (by linarith)]; simp; linarith
        · rw [Set.uIcc_of_le (by linarith)]; simp; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).intervalIntegrable
    have hsplit_v : (∫ t in (-T_P)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (∫ t in (-T_P)..(-1 : ℝ), G ((σ : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ t in (-1 : ℝ)..1, G ((σ : ℂ) + (t : ℂ) * Complex.I)) +
        (∫ t in (1 : ℝ)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hG_int_v (-T_P) (-1) le_rfl (by linarith) (by linarith))
        (hG_int_v (-1) 1 (by linarith) (by norm_num) (by linarith))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hG_int_v (-T_P) 1 le_rfl (by linarith) (by linarith))
        (hG_int_v 1 T_P (by linarith) hTP_ge1 le_rfl)
      rw [h1, h2]
    have hnorm_G : ∀ t : ℝ, |t| ≤ T_P →
        ‖G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ Real.exp (1 / 2) * H ^ σ / ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
      intro t ht
      dsimp only [G]
      rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hH_pos]
      have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
      have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      rw [hre]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hF_bd _ (by rw [hre]) (by rw [hre]; linarith) (by rwa [him])) (Real.rpow_nonneg (le_of_lt hH_pos) σ))
        (norm_nonneg _)
    have hmid : ‖∫ t in (-1 : ℝ)..1, G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 * (Real.exp (1 / 2) * H ^ σ / σ) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
        (C := Real.exp (1 / 2) * H ^ σ / σ)
        (f := fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * Complex.I)) (fun t ht => by
          rw [Set.uIoc_of_le (by norm_num)] at ht
          have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩
          refine (hnorm_G t (ht_abs.trans hTP_ge1)).trans (div_le_div_of_nonneg_left (by positivity) hσ_pos ?_)
          have := Complex.abs_re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
          simpa [abs_of_pos hσ_pos] using this)
      rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at h; linarith
    have hpos_tail : ‖∫ t in (1 : ℝ)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.exp (1 / 2) * H ^ σ * Real.log T_P := by
      have h := intervalIntegral.norm_integral_le_of_norm_le (a := (1 : ℝ)) (b := T_P) (μ := volume)
        (g := fun t : ℝ => Real.exp (1 / 2) * (H ^ σ / t)) hTP_ge1
        (Filter.Eventually.of_forall (fun t ht => by
          have ht1 : 1 ≤ t := le_of_lt ht.1
          have htT : t ≤ T_P := ht.2
          refine (hnorm_G t (by rw [abs_of_pos (by linarith)]; exact htT)).trans ?_
          have hden : t ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
            have := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
            simpa [abs_of_pos (by linarith : 0 < t)] using this
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hH_pos) σ) (by linarith) hden)
            (le_of_lt (Real.exp_pos _))))
        ((continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun t ht => by
          rw [Set.uIcc_of_le hTP_ge1] at ht; dsimp only [id]; linarith [ht.1]))).intervalIntegrable (μ := volume))
      refine h.trans (le_of_eq ?_)
      have hrew : (fun t : ℝ => Real.exp (1 / 2) * (H ^ σ / t)) = fun t : ℝ => (Real.exp (1 / 2) * H ^ σ) * t⁻¹ :=
        funext (fun t => by ring)
      rw [hrew, intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hTP_pos, div_one]
    have hneg_tail : ‖∫ t in (-T_P)..(-1 : ℝ), G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        Real.exp (1 / 2) * H ^ σ * Real.log T_P := by
      have h := intervalIntegral.norm_integral_le_of_norm_le (a := -T_P) (b := (-1 : ℝ)) (μ := volume)
        (g := fun t : ℝ => Real.exp (1 / 2) * (H ^ σ / -t)) (by linarith)
        (Filter.Eventually.of_forall (fun t ht => by
          have ht_lo : -T_P ≤ t := le_of_lt ht.1
          have ht_hi : t ≤ -1 := ht.2
          refine (hnorm_G t (by rw [abs_of_neg (by linarith)]; linarith)).trans ?_
          have hden : -t ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
            have := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I)
            simpa [abs_of_neg (by linarith : t < 0)] using this
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hH_pos) σ) (by linarith) hden)
            (le_of_lt (Real.exp_pos _))))
        ((continuousOn_const.mul (continuousOn_const.div continuousOn_id.neg (fun t ht => by
          rw [Set.uIcc_of_le (by linarith)] at ht; dsimp only [id]; linarith [ht.2]))).intervalIntegrable (μ := volume))
      refine h.trans (le_of_eq ?_)
      have hrew : (fun t : ℝ => Real.exp (1 / 2) * (H ^ σ / -t)) = fun t : ℝ => (Real.exp (1 / 2) * H ^ σ) * (-t)⁻¹ :=
        funext (fun t => by ring)
      rw [hrew, intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_neg (f := fun t : ℝ => t⁻¹) (a := -T_P) (b := (-1 : ℝ))
      simp only [neg_neg] at hcomp
      rw [hcomp, integral_inv_of_pos zero_lt_one hTP_pos, div_one]
    have htot_v : ‖∫ t in (-T_P)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        2 * Real.exp (1 / 2) * H ^ σ * (1 / σ + Real.log T_P) := by
      rw [hsplit_v]
      have htri : ‖(∫ t in (-T_P)..(-1 : ℝ), G ((σ : ℂ) + (t : ℂ) * Complex.I)) +
          (∫ t in (-1 : ℝ)..1, G ((σ : ℂ) + (t : ℂ) * Complex.I)) +
          (∫ t in (1 : ℝ)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          ‖∫ t in (-T_P)..(-1 : ℝ), G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
          ‖∫ t in (-1 : ℝ)..1, G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ +
          ‖∫ t in (1 : ℝ)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsum_eq : 2 * (Real.exp (1 / 2) * H ^ σ / σ) + Real.exp (1 / 2) * H ^ σ * Real.log T_P +
          Real.exp (1 / 2) * H ^ σ * Real.log T_P =
          2 * Real.exp (1 / 2) * H ^ σ * (1 / σ + Real.log T_P) := by ring
      linarith
    have hH_sig : H ^ σ ≤ 3 * M ^ σ := by
      calc H ^ σ ≤ (3 * M) ^ σ := Real.rpow_le_rpow (le_of_lt hH_pos) hH_le3M (le_of_lt hσ_pos)
        _ = 3 ^ σ * M ^ σ := Real.mul_rpow (by norm_num) (le_of_lt hM_pos)
        _ ≤ 3 * M ^ σ := mul_le_mul_of_nonneg_right
            (by calc (3 : ℝ) ^ σ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hσ1)
              _ = 3 := Real.rpow_one 3) (by positivity)
    have hlogTP : Real.log T_P ≤ 2 * (C_N + 1) * L := by
      dsimp only [T_P]; rw [Real.log_pow]; push_cast; linarith
    have h1pi : 1 / (2 * π) ≤ 1 / 6 := by
      have := Real.pi_gt_three
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    calc 1 / (2 * π) * ‖∫ t in (-T_P)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (1 / 6) * (2 * Real.exp (1 / 2) * (3 * M ^ σ) * (1 / σ + 2 * (C_N + 1) * L)) :=
          mul_le_mul h1pi (htot_v.trans (mul_le_mul (mul_le_mul_of_nonneg_left hH_sig (by positivity))
            (by linarith) (add_nonneg (by positivity) (Real.log_nonneg hTP_ge1)) (by positivity))) (norm_nonneg _) (by norm_num)
      _ = Real.exp (1 / 2) * (1 / σ + 2 * (C_N + 1) * L) * M ^ σ := by ring
      _ ≤ C_vert * M ^ σ * L := by
          have h1 : 1 / σ + 2 * (C_N + 1) * L ≤ 4 * (1 / σ + 4 * (C_N + 2)) * L := by
            have h1s : 1 / σ ≤ (1 / σ) * L := le_mul_of_one_le_right (by positivity) hL1
            have h1s_nn : 0 ≤ (1 / σ) * L := by positivity
            have hcnL : 0 ≤ C_N * L := by positivity
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (1 / 2 : ℝ)))
          have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (le_of_lt hM_pos) σ)
          dsimp only [C_vert]; linarith
  have hhor_bd : ∀ σs : ℝ, |σs| = T_P →
      ‖(Complex.I / (2 * ↑π : ℂ)) * (∫ x in σ..c₀, G ((x : ℂ) + (σs : ℂ) * Complex.I))‖ ≤
      10 * Real.exp (1 / 2) * M ^ σ * L := by
    intro σs hσs
    rw [norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hlen : |c₀ - σ| ≤ 2 := by
      rw [abs_of_pos (by linarith)]
      have : 1 / L ≤ 1 := div_le_one_of_le₀ hL1 (le_of_lt hL_pos)
      dsimp only [c₀]; linarith
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ) (b := c₀)
      (C := Real.exp (1 / 2) * H ^ c₀ / T_P)
      (f := fun x : ℝ => G ((x : ℂ) + (σs : ℂ) * Complex.I)) (fun x hx => by
        rw [Set.uIoc_of_le (by linarith)] at hx
        dsimp only [G]
        rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hH_pos]
        have hre : ((x : ℂ) + (σs : ℂ) * Complex.I).re = x := by simp
        have him : ((x : ℂ) + (σs : ℂ) * Complex.I).im = σs := by simp
        rw [hre]
        have hden : T_P ≤ ‖(x : ℂ) + (σs : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (σs : ℂ) * Complex.I)
          rwa [him, hσs] at this
        have hHx : H ^ x ≤ H ^ c₀ := Real.rpow_le_rpow_of_exponent_le hH_ge1 hx.2
        exact div_le_div₀ (by positivity)
          (mul_le_mul (hF_bd _ (by rw [hre]; exact le_of_lt hx.1) (by rw [hre]; exact hx.2) (by rw [him, hσs]))
            hHx (Real.rpow_nonneg (le_of_lt hH_pos) x) (le_of_lt (Real.exp_pos _))) hTP_pos hden)
    have hM_dec : M ^ ((5 : ℝ) / 4) / T_P ≤ M ^ σ := by
      dsimp only [T_P]
      rw [← Real.rpow_natCast M 2, ← Real.rpow_sub hM_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
    have h1pi : 1 / (2 * π) ≤ 1 := by
      have := Real.pi_gt_three; exact div_le_one_of_le₀ (by linarith) (by linarith)
    calc 1 / (2 * π) * ‖∫ x in σ..c₀, G ((x : ℂ) + (σs : ℂ) * Complex.I)‖
        ≤ 1 * (Real.exp (1 / 2) * (9 * M ^ ((5 : ℝ) / 4)) / T_P * 2) := by
          refine mul_le_mul h1pi (hint_le.trans ?_) (norm_nonneg _) zero_le_one
          exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHc0_54 (le_of_lt (Real.exp_pos _)))
            (le_of_lt hTP_pos)) hlen (abs_nonneg _) (by positivity)
      _ = 18 * Real.exp (1 / 2) * (M ^ ((5 : ℝ) / 4) / T_P) := by ring
      _ ≤ 18 * Real.exp (1 / 2) * M ^ σ := mul_le_mul_of_nonneg_left hM_dec (by positivity)
      _ ≤ 10 * Real.exp (1 / 2) * M ^ σ * L := by
          have : (18 : ℝ) ≤ 10 * L := by linarith
          have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ Real.exp (1 / 2) * M ^ σ)
          linarith
  change ‖(1 / (2 * ↑π : ℂ)) * (∫ t in (-T_P)..T_P, G ((c₀ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
    (C_vert + 20 * Real.exp (1 / 2)) * M ^ σ * L
  rw [hshift_eq]
  have ht : ‖(1 / (2 * ↑π : ℂ)) * (∫ t in (-T_P)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I)) +
      (Complex.I / (2 * ↑π : ℂ)) * (∫ x in σ..c₀, G ((x : ℂ) + (-T_P : ℂ) * Complex.I)) -
      (Complex.I / (2 * ↑π : ℂ)) * (∫ x in σ..c₀, G ((x : ℂ) + (T_P : ℂ) * Complex.I))‖ ≤
      ‖(1 / (2 * ↑π : ℂ)) * (∫ t in (-T_P)..T_P, G ((σ : ℂ) + (t : ℂ) * Complex.I))‖ +
      ‖(Complex.I / (2 * ↑π : ℂ)) * (∫ x in σ..c₀, G ((x : ℂ) + (-T_P : ℂ) * Complex.I))‖ +
      ‖(Complex.I / (2 * ↑π : ℂ)) * (∫ x in σ..c₀, G ((x : ℂ) + (T_P : ℂ) * Complex.I))‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hb1 := hhor_bd (-T_P) (by rw [abs_neg, abs_of_pos hTP_pos])
  rw [Complex.ofReal_neg] at hb1
  have hb2 := hhor_bd T_P (abs_of_pos hTP_pos)
  linarith

/-- **Lemma 2.4 (`paper/main.tex` eq. `(eq:RE2-perron)`):**
assuming `QRHPrimeSumInput θ` with `1/2 ≤ θ < 1`, for every `σ ∈ (θ, 1)`, `C_N, C_X ≥ 1`,
there exist constants `C_per ≥ 1` and `L₀ ≥ 2` such that for all `L ≥ L₀`, `x ≥ exp L`,
`log N ≤ C_N * L`, `M ≥ x^(1/5)/2`, `M ≤ C_X * N`, `1 ≤ k ≤ L^7`, nonprincipal
`ψ : DirichletCharacter ℂ (k * N)` (`ψ ≠ 1`), `α ∈ InMobiusCoeffClass N M (omega27Z L) B_Mel L`,
and `t : ℝ` with `|v + t| ≤ M` (for the frequency `v` of `α` — or simply whenever `L^(2 B_Mel) + |t| ≤ M`):
`‖re2Sseq M α (k * N) ψ t‖ ≤ C_per * M ^ σ * L`. -/
theorem re2_lemma24_perron {θ σ : ℝ} (hθ : 1 / 2 ≤ θ) (hθσ : θ < σ) (hσ1 : σ < 1)
    (hQRH : QRHPrimeSumInput θ) (C_N C_X : ℝ) (hCN : 1 ≤ C_N) (hCX : 1 ≤ C_X) :
    ∃ (C_per L₀ : ℝ), 1 ≤ C_per ∧ 2 ≤ L₀ ∧
      ∀ {N k : ℕ} [NeZero N] [NeZero k], 2 ≤ N → 1 ≤ k →
        ∀ {M x L B_Mel t : ℝ},
          L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
          x ^ ((1 : ℝ) / 5) / 2 ≤ M → M ≤ C_X * (N : ℝ) →
          (k : ℝ) ≤ L ^ (7 : ℝ) → L ^ (2 * B_Mel) + |t| ≤ M →
          ∀ {α : ℕ → ℂ}, InMobiusCoeffClass N M (omega27Z L) B_Mel L α →
            ∀ (ψ : DirichletCharacter ℂ (k * N)), ψ ≠ 1 →
              ‖re2Sseq M α (k * N) ψ t‖ ≤ C_per * M ^ σ * L := by
  obtain ⟨L_ps, hLps2, hPS⟩ := re2_prime_sum_small hθ hθσ hσ1 hQRH C_N C_X hCN hCX
  obtain ⟨L_kZ, hLkZ2, hLkZ⟩ := exists_exp_neg_rpow_le_rpow_neg (c := 1) (α := (0.24 : ℝ))
    zero_lt_one (by norm_num) 9
  let L_log : ℝ := max 200 (20 * Real.log (2 * C_X) + 20)
  let L₀ : ℝ := max (max L_ps L_kZ) L_log
  have hL₀_200 : 200 ≤ L₀ := (le_max_left _ _).trans (le_max_right _ _)
  let C_vert : ℝ := 4 * Real.exp (1 / 2) * (1 / σ + 4 * (C_N + 2))
  let C_per : ℝ := max 1 (2 * (200 * (C_N + 3) + C_vert + 20 * Real.exp (1 / 2)))
  refine ⟨C_per, L₀, le_max_left _ _, by linarith, ?_⟩
  intro N k _ _ hN2 hk1 M x L B_Mel t hL hx_exp hlogN hMx hM_leN hkL hBMt α hα ψ hψ_ne1
  haveI : NeZero (k * N) := ⟨mul_ne_zero (NeZero.ne k) (NeZero.ne N)⟩
  have hL200 : 200 ≤ L := hL₀_200.trans hL
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hσ_pos : 0 < σ := by linarith
  have hM_ge4 : 4 ≤ M := by
    have hx_pow : Real.exp (L / 5) ≤ x ^ ((1 : ℝ) / 5) := by
      have h1 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos L)) hx_exp (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.exp_mul] at h1; simpa [div_eq_mul_inv] using h1
    have h8 : (8 : ℝ) ≤ Real.exp (L / 5) := by
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (L / 5) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hM_pos : 0 < M := by linarith
  have hlogM_le : Real.log M ≤ (C_N + 1) * L := by
    have hM_le2 : M ≤ (2 * C_X) * (N : ℝ) := by linarith
    have hlogCX : Real.log (2 * C_X) ≤ L := by
      have h := (le_max_right (200 : ℝ) _).trans ((le_max_right _ _).trans hL)
      linarith
    calc Real.log M ≤ Real.log ((2 * C_X) * (N : ℝ)) := Real.log_le_log hM_pos hM_le2
      _ = Real.log (2 * C_X) + Real.log (N : ℝ) := Real.log_mul (by positivity) (Nat.cast_pos.mpr (by omega)).ne'
      _ ≤ L + C_N * L := add_le_add hlogCX hlogN
      _ = (C_N + 1) * L := by ring
  -- Also `k < Z = omega27Z L` so `IsZRough Z m → Nat.Coprime m k`!
  have hk_lt_Z : (k : ℝ) < omega27Z L := by
    have h1 := hLkZ L (((le_max_right _ _).trans (le_max_left _ _)).trans hL)
    have hZ_inv : (omega27Z L)⁻¹ = Real.exp (-(1 * L ^ (0.24 : ℝ))) := by
      unfold omega27Z; rw [← Real.exp_neg, one_mul]
    rw [← hZ_inv] at h1
    have hL9 : L ^ (-(9 : ℝ)) < L ^ (-(7 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    have hinv_lt : (omega27Z L)⁻¹ < (L ^ (7 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg (le_of_lt hL_pos)]; exact lt_of_le_of_lt h1 hL9
    have hgt : L ^ (7 : ℝ) < omega27Z L := (inv_lt_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hL_pos _)).mp hinv_lt
    linarith
  -- Unpack `α ∈ InMobiusCoeffClass N M (omega27Z L) B_Mel L`.
  rcases hα with ⟨M₁, M₂, v, hM₁_lo, hM₁₂, hM₂_hi, hv_le, hα_eq⟩
  let u : ℝ := v + t
  have hu_le : |u| ≤ M := by
    calc |v + t| ≤ |v| + |t| := abs_add_le v t
      _ ≤ L ^ (2 * B_Mel) + |t| := add_le_add hv_le le_rfl
      _ ≤ M := hBMt
  let B_M : ℕ := Nat.floor (2 * M)
  let K₁ : ℕ := Nat.floor M₁
  let K₂ : ℕ := Nat.floor M₂
  have hK₁_ge1 : 1 ≤ K₁ := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hK₁₂ : K₁ ≤ K₂ := Nat.floor_mono hM₁₂
  have hK₂_leB : K₂ ≤ B_M := Nat.floor_mono hM₂_hi
  -- Step 1: Identify `re2Sseq M α (k * N) ψ t` as difference of two partial sums of `c n` from `F(s)`!
  let P_M := (Finset.Icc 1 B_M).filter (fun p => Nat.Prime p ∧ omega27Z L < (p : ℝ))
  let N_M := P_M.powerset.image (fun T => ∏ p ∈ T, p)
  let c : ℕ → ℂ := fun n =>
    ((ArithmeticFunction.moebius n : ℤ) : ℂ) * ψ (n : ZMod (k * N)) * ((n : ℂ) ^ (Complex.I * (u : ℂ)))
  let F : ℂ → ℂ := fun s => ∑ n ∈ N_M, c n * ((n : ℂ) ^ (-s))
  have hEuler := finite_euler_product_expansion P_M (fun p hp => (Finset.mem_filter.mp hp).2.1) ψ u
  have hS_diff : re2Sseq M α (k * N) ψ t =
      (∑ n ∈ N_M.filter (fun n => n ≤ K₂), c n) - (∑ n ∈ N_M.filter (fun n => n ≤ K₁), c n) := by
    have hmatch2 := sum_euler_N_M_eq_rough_Icc (omega27Z L) hK₂_leB
      (fun n => ψ (n : ZMod (k * N)) * ((n : ℂ) ^ (Complex.I * (u : ℂ))))
    have hmatch1 := sum_euler_N_M_eq_rough_Icc (omega27Z L) (hK₁₂.trans hK₂_leB)
      (fun n => ψ (n : ZMod (k * N)) * ((n : ℂ) ^ (Complex.I * (u : ℂ))))
    simp_rw [← mul_assoc] at hmatch1 hmatch2
    change re2Sseq M α (k * N) ψ t = (∑ n ∈ N_M.filter (fun n => n ≤ K₂), c n) - (∑ n ∈ N_M.filter (fun n => n ≤ K₁), c n)
    rw [hmatch2, hmatch1]
    -- `∑_{1 ≤ m ≤ K₂} - ∑_{1 ≤ m ≤ K₁} = ∑_{K₁ + 1 ≤ m ≤ K₂}`!
    have hsplit_Icc : Finset.Icc 1 K₂ = Finset.Icc 1 K₁ ∪ Finset.Icc (K₁ + 1) K₂ := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_Icc : Disjoint (Finset.Icc 1 K₁) (Finset.Icc (K₁ + 1) K₂) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit_Icc, Finset.sum_union hdisj_Icc, add_sub_cancel_left]
    unfold re2Sseq
    have hsub : Finset.Icc (K₁ + 1) K₂ ⊆ Finset.Icc 1 B_M := fun m hm =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2.trans hK₂_leB⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun m hm => ?_)
      have hm_lo : M₁ < (m : ℝ) := by
        have h1 : (K₁ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        linarith [Nat.lt_floor_add_one M₁]
      have hm_hi : (m : ℝ) ≤ M₂ :=
        (by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m : ℝ) ≤ (K₂ : ℝ)).trans (Nat.floor_le (by linarith))
      rw [hα_eq m]
      by_cases hrg : IsZRough (omega27Z L) m
      · rw [if_pos hrg]
        by_cases hcopN : Nat.Coprime m N
        · rw [if_pos ⟨hm_lo, hm_hi, hrg, hcopN⟩]
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
          have hmul : ((m : ℂ) ^ (Complex.I * (v : ℂ))) * ((m : ℂ) ^ (Complex.I * (t : ℂ))) =
              ((m : ℂ) ^ (Complex.I * (u : ℂ))) := by
            have h1 := cpow_I_mul_of_pos hm_pos v
            have h2 := cpow_I_mul_of_pos hm_pos t
            have h3 := cpow_I_mul_of_pos hm_pos u
            simp only [Complex.ofReal_natCast] at h1 h2 h3
            rw [h1, h2, h3, ← Complex.exp_add]; congr 1; dsimp only [u]; push_cast; ring
          calc ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (v : ℂ))) *
                  ψ (m : ZMod (k * N)) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))
              = ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ψ (m : ZMod (k * N)) *
                  (((m : ℂ) ^ (Complex.I * (v : ℂ))) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))) := by ring
            _ = ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ψ (m : ZMod (k * N)) *
                  ((m : ℂ) ^ (Complex.I * (u : ℂ))) := by rw [hmul]
        · rw [if_neg (fun h => hcopN h.2.2.2), zero_mul, zero_mul]
          -- Since `¬ Nat.Coprime m N`, `¬ Nat.Coprime m (k * N)`, so `ψ (m : ZMod (k * N)) = 0`!
          have hnu : ¬ IsUnit (m : ZMod (k * N)) := fun hu =>
            hcopN (Nat.coprime_mul_iff_right.mp ((ZMod.isUnit_iff_coprime m (k * N)).mp hu)).2
          rw [ψ.map_nonunit hnu, mul_zero, zero_mul]
      · rw [if_neg hrg, if_neg (fun h => hrg h.2.2.1), zero_mul, zero_mul]
    · intro m _ hnot
      rw [hα_eq m]
      have hnot_int : ¬ (M₁ < (m : ℝ) ∧ (m : ℝ) ≤ M₂) := by
        rintro ⟨h1, h2⟩
        apply hnot
        refine Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h2⟩
        have hlt : K₁ < m := by exact_mod_cast (lt_of_le_of_lt (Nat.floor_le (by linarith)) h1)
        omega
      rw [if_neg (fun h => hnot_int ⟨h.1, h.2.1⟩), zero_mul, zero_mul]
  -- Step 2: Uniform bound `‖F s‖ ≤ Real.exp (1 / 2)` on `σ ≤ s.re ≤ c₀ = 1 + 1 / L`, `|s.im| ≤ T_P = M^2`!
  let c₀ : ℝ := 1 + 1 / L
  let T_P : ℝ := M ^ (2 : ℕ)
  have hc₀_gt1 : 1 < c₀ := by dsimp only [c₀]; linarith [div_pos zero_lt_one hL_pos]
  have hTP_pos : 0 < T_P := by dsimp only [T_P]; positivity
  have hF_bd : ∀ s : ℂ, σ ≤ s.re → s.re ≤ c₀ → |s.im| ≤ T_P → ‖F s‖ ≤ Real.exp (1 / 2) := by
    intro s hs1 hs2 hs3
    have hps := hPS hN2 hk1 (((le_max_left _ _).trans (le_max_left _ _)).trans hL)
      hx_exp hlogN hMx hM_leN hkL hu_le ψ hψ_ne1 s hs1 hs2 hs3
    dsimp only [F]
    rw [← hEuler.2 s, norm_prod]
    let z : ℕ → ℂ := fun p => ψ (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * (u : ℂ) - s))
    calc (∏ p ∈ P_M, ‖1 - z p‖)
        ≤ ∏ p ∈ P_M, Real.exp (‖z p‖ ^ 2 - (z p).re) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun p _ => norm_one_sub_le_exp_sq_sub_re (z p))
      _ = Real.exp (∑ p ∈ P_M, (‖z p‖ ^ 2 - (z p).re)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / 2) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.sum_sub_distrib, ← Complex.re_sum]
          have hre_ge : -(1 / 4 : ℝ) ≤ (∑ p ∈ P_M, z p).re := by
            have := neg_abs_le (∑ p ∈ P_M, z p).re
            have h2 := (Complex.abs_re_le_norm (∑ p ∈ P_M, z p)).trans hps.1
            linarith
          linarith [hps.2]
  -- Step 3: Bound `‖∑_{n ∈ N_M, n ≤ K} c n‖ ≤ (200 * (C_N + 3) + C_vert + 20 * exp(1/2)) * M^σ * L` for `K ∈ {K₁, K₂}`!
  have hpartial_bd : ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ 2 * M →
      ‖∑ n ∈ N_M.filter (fun n => n ≤ K), c n‖ ≤
        (200 * (C_N + 3) + C_vert + 20 * Real.exp (1 / 2)) * M ^ σ * L := by
    intro K hK1 hK2M
    let H : ℝ := (K : ℝ) + 1 / 2
    have hH_pos : 0 < H := by dsimp only [H]; positivity
    have hH_le3M : H ≤ 3 * M := by dsimp only [H]; linarith
    -- 3a. Truncated Perron error at `H = K + 1/2`:
    have hper := truncated_perron_half_int (fun n hn => (hEuler.1 n hn).1) c
      (fun n hn => (hEuler.1 n hn).2) hK1 hc₀_gt1 hTP_pos
    -- Completely uniform `H^c₀ ≤ 9 * M^(5/4)` (since `1/L ≤ 1/4`)!
    have hHc0_54 : H ^ c₀ ≤ 9 * M ^ ((5 : ℝ) / 4) := by
      have hH_ge1 : 1 ≤ H := by dsimp only [H]; linarith [show (1 : ℝ) ≤ (K : ℝ) from by exact_mod_cast hK1]
      have hc₀_le : c₀ ≤ (5 : ℝ) / 4 := by
        dsimp only [c₀]
        have : 1 / L ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
        linarith
      calc H ^ c₀ ≤ H ^ ((5 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hH_ge1 hc₀_le
        _ ≤ (3 * M) ^ ((5 : ℝ) / 4) := Real.rpow_le_rpow (le_of_lt hH_pos) hH_le3M (by norm_num)
        _ = (3 : ℝ) ^ ((5 : ℝ) / 4) * M ^ ((5 : ℝ) / 4) := Real.mul_rpow (by norm_num) (le_of_lt hM_pos)
        _ ≤ 9 * M ^ ((5 : ℝ) / 4) := by
            have h3 : (3 : ℝ) ^ ((5 : ℝ) / 4) ≤ 9 := by
              calc (3 : ℝ) ^ ((5 : ℝ) / 4) ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 9 := by norm_num
            exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have hlog2K : 1 + Real.log (2 * (K : ℝ)) ≤ (C_N + 3) * L := by
      have h2K : 2 * (K : ℝ) ≤ 4 * M := by linarith
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4e2 : (4 : ℝ) ≤ Real.exp 2 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        have := Real.log_le_log (by norm_num) h4e2; rwa [Real.log_exp] at this
      calc 1 + Real.log (2 * (K : ℝ))
          ≤ 1 + Real.log (4 * M) := by linarith [Real.log_le_log (by positivity) h2K]
        _ = 1 + Real.log 4 + Real.log M := by rw [Real.log_mul (by norm_num) (ne_of_gt hM_pos)]; ring
        _ ≤ 3 + (C_N + 1) * L := by linarith
        _ ≤ (C_N + 3) * L := by linarith
    -- 3b. Shift contour to `Re s = σ` via `re2_perron_contour_shift_bound`!
    have hF_diff : ∀ s : ℂ, DifferentiableAt ℂ F s := fun s => by
      dsimp only [F]
      refine DifferentiableAt.fun_sum (fun n hn => ?_)
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (hEuler.1 n hn).1; omega)
      have hrew : (fun z : ℂ => c n * ((n : ℂ) ^ (-z))) =
          fun z : ℂ => c n * Complex.exp (Complex.log (n : ℂ) * (-z)) :=
        funext (fun z => by rw [Complex.cpow_def_of_ne_zero hne])
      rw [hrew]
      exact (differentiableAt_const _).mul ((differentiableAt_const _).mul differentiableAt_id.neg).cexp
    have hH_ge1 : 1 ≤ H := by dsimp only [H]; linarith [show (1 : ℝ) ≤ (K : ℝ) from by exact_mod_cast hK1]
    have htri2 := re2_perron_contour_shift_bound (by linarith) hσ1 hCN hL200 hM_ge4 hlogM_le
      hH_ge1 hH_le3M F hF_diff hF_bd
    have hper_rhs : (H ^ c₀ / (π * T_P)) * (16 * H * (1 + Real.log (2 * (K : ℝ))) + 2 / (c₀ - 1) + 2) ≤
        200 * (C_N + 3) * M ^ σ * L := by
      have h1 : H ^ c₀ / (π * T_P) ≤ 3 * M ^ (-(3 : ℝ) / 4) := by
        have hpi3 : (3 : ℝ) ≤ π := le_of_lt Real.pi_gt_three
        have hdiv : M ^ ((5 : ℝ) / 4) / T_P = M ^ (-(3 : ℝ) / 4) := by
          dsimp only [T_P]; rw [← Real.rpow_natCast M 2, ← Real.rpow_sub hM_pos]; congr 1; norm_num
        calc H ^ c₀ / (π * T_P)
            ≤ 9 * M ^ ((5 : ℝ) / 4) / (3 * T_P) :=
              div_le_div₀ (by positivity) hHc0_54 (by positivity) (mul_le_mul_of_nonneg_right hpi3 (le_of_lt hTP_pos))
          _ = 3 * (M ^ ((5 : ℝ) / 4) / T_P) := by ring
          _ = 3 * M ^ (-(3 : ℝ) / 4) := by rw [hdiv]
      have hlog2K_nn : 0 ≤ 1 + Real.log (2 * (K : ℝ)) :=
        add_nonneg zero_le_one (Real.log_nonneg (by
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          linarith))
      have h2 : 16 * H * (1 + Real.log (2 * (K : ℝ))) + 2 / (c₀ - 1) + 2 ≤
          52 * (C_N + 3) * M * L := by
        have hc0_inv : 2 / (c₀ - 1) = 2 * L := by
          dsimp only [c₀]; rw [add_sub_cancel_left]; field_simp [ne_of_gt hL_pos]
        have h16 : 16 * H * (1 + Real.log (2 * (K : ℝ))) ≤ 48 * (C_N + 3) * M * L := by
          calc 16 * H * (1 + Real.log (2 * (K : ℝ)))
              ≤ 16 * (3 * M) * ((C_N + 3) * L) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hH_le3M (by norm_num)) hlog2K hlog2K_nn (by positivity)
            _ = 48 * (C_N + 3) * M * L := by ring
        rw [hc0_inv]
        have hML : 2 * L + 2 ≤ 4 * (C_N + 3) * M * L := by
          have h1' : (1 : ℝ) ≤ (C_N + 3) * M := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
          have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by norm_num : (0 : ℝ) ≤ 4)) (le_of_lt hL_pos)
          linarith
        linarith
      have hM_14 : M ^ (-(3 : ℝ) / 4) * M ≤ M ^ σ := by
        calc M ^ (-(3 : ℝ) / 4) * M = M ^ (-(3 : ℝ) / 4) * M ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = M ^ (-(3 : ℝ) / 4 + 1) := (Real.rpow_add hM_pos _ _).symm
          _ ≤ M ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
      have hrhs_nn : 0 ≤ 16 * H * (1 + Real.log (2 * (K : ℝ))) + 2 / (c₀ - 1) + 2 :=
        add_nonneg (add_nonneg (mul_nonneg (by positivity) hlog2K_nn) (div_nonneg (by norm_num) (by linarith))) (by norm_num)
      calc (H ^ c₀ / (π * T_P)) * (16 * H * (1 + Real.log (2 * (K : ℝ))) + 2 / (c₀ - 1) + 2)
          ≤ (3 * M ^ (-(3 : ℝ) / 4)) * (52 * (C_N + 3) * M * L) :=
            mul_le_mul h1 h2 hrhs_nn (by positivity)
        _ = 156 * (C_N + 3) * (M ^ (-(3 : ℝ) / 4) * M) * L := by ring
        _ ≤ 156 * (C_N + 3) * M ^ σ * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_14 (by positivity)) (le_of_lt hL_pos)
        _ ≤ 200 * (C_N + 3) * M ^ σ * L := by
            have hnn : 0 ≤ (C_N + 3) * M ^ σ * L := by positivity
            linarith
    have htri1 := norm_le_norm_add_norm_sub'
      (∑ n ∈ N_M.filter (fun n => n ≤ K), c n)
      ((1 / (2 * ↑π : ℂ)) * (∫ t in (-T_P)..T_P,
        F ((c₀ : ℂ) + (t : ℂ) * Complex.I) * ((H : ℂ) ^ ((c₀ : ℂ) + (t : ℂ) * Complex.I)) /
          ((c₀ : ℂ) + (t : ℂ) * Complex.I)))
    have hper_c := hper.trans hper_rhs
    linarith [htri1, htri2, hper_c]
  rw [hS_diff]
  have h1 := hpartial_bd K₂ (hK₁_ge1.trans hK₁₂) ((Nat.floor_le (by linarith)).trans hM₂_hi)
  have h2 := hpartial_bd K₁ hK₁_ge1 ((Nat.floor_le (by linarith)).trans (hM₁₂.trans hM₂_hi))
  have htri := norm_sub_le (∑ n ∈ N_M.filter (fun n => n ≤ K₂), c n) (∑ n ∈ N_M.filter (fun n => n ≤ K₁), c n)
  have hC_le : 2 * (200 * (C_N + 3) + C_vert + 20 * Real.exp (1 / 2)) ≤ C_per := le_max_right _ _
  have hnn : 0 ≤ M ^ σ * L := by positivity
  calc ‖(∑ n ∈ N_M.filter (fun n => n ≤ K₂), c n) - (∑ n ∈ N_M.filter (fun n => n ≤ K₁), c n)‖
      ≤ 2 * (200 * (C_N + 3) + C_vert + 20 * Real.exp (1 / 2)) * M ^ σ * L := by linarith
    _ ≤ C_per * M ^ σ * L := by
        have := mul_le_mul_of_nonneg_right hC_le hnn
        linarith

end Lemma24Perron

end

end ConcreteOmega27RE2Mobius

#print axioms ConcreteOmega27RE2Mobius.harmonic_sum_le_one_add_log
#print axioms ConcreteOmega27RE2Mobius.moebius_rough_eq_sum_smooth_divisors
#print axioms ConcreteOmega27RE2Mobius.re2_lemma22_principal
#print axioms ConcreteOmega27RE2Mobius.boundary_rect_integral_inv_eq
#print axioms ConcreteOmega27RE2Mobius.truncated_perron_half_int
#print axioms ConcreteOmega27RE2Mobius.finite_euler_product_expansion
#print axioms ConcreteOmega27RE2Mobius.re2_lemma24_perron
