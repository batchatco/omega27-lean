import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import GoodStateAndLatticeBox
import ReturnMomentOperatorBounds

/-!
# Concrete Analytic Ingredients for a Single Active Dyad at `K = 26` (`Ω(N - p) = 27`)

This module constructs and verifies from first principles (using only Mathlib and standard Lean
axioms) the three analytic building blocks of the manuscript (`paper/main.tex` §1.1 & §4) for the
`K = 26` conservative regime:

1. **Section 1 — Mertens' First & Second Theorems on Punctured Prime Bands (`paper/main.tex` (1.2)):**
   - Legendre's factorial identity and Stirling-free bounds `n log n - n ≤ log(n!) ≤ n log n`.
   - Mertens' First Theorem `|∑_{p ≤ n} (log p)/p - log n| ≤ 5` from `Chebyshev.theta_le_log4_mul_x`.
   - Discrete Abel summation proving Mertens' Second Theorem on `(X, X^2]`:
     `|∑_{X < p ≤ X^2} 1/p - log 2| ≤ 16 / log X` for all `X ≥ 4`.
   - Uniform punctured-band mass bounds `1/2 ≤ V_i^N < 1` and pairwise disjointness for the
     manuscript's `K = 26` bands `P_i^N = {p prime : exp(L^{a_i}) < p ≤ exp(2 L^{a_i}), p ∤ N}`
     with `a_i = 0.001 + (i + 1) / 27000`.

2. **Section 2 — Smooth Cutoffs `ψ₀, ψ₁` and Schwartz Fourier Decay (`paper/main.tex` line 129):**
   - Smooth dyadic partition of unity `concretePsi0 : ℝ → ℝ` supported in `(1, 4)` with
     `0 ≤ ψ₀(t) ≤ 1` and `∑_{k ∈ ℤ} ψ₀(t / 2^k) = 1` for all `t > 0`.
   - Smooth compactly supported cutoff `concretePsi1 : ℝ → ℝ` with `0 ≤ ψ₁(t) ≤ 1`,
     `ψ₁(t) = 1` for `|t| ≤ 4`, `ψ₁(t) = 0` for `|t| ≥ 5` (`R_ψ₁ = 5`).
   - Exact Schwartz Fourier transform `concretePsi1Hat : ℝ → ℂ` with Fourier inversion
     `(ψ₁ t : ℂ) = ∫ v, ψ₁_hat v * eC (v * t)`, uniform `L¹` bound `C_hat`, and tail bound
     `∫_{|v| > L^7/2} ‖ψ₁_hat v‖ ≤ C_tail * L^(-7)`.

3. **Section 3 — Symmetric Major/Minor Arcs & Real Signed Arc Kernel (`paper/main.tex` line 133):**
   - Exact symmetric major-arc set `concreteMajorArc L Y ⊆ [0, 1]` and minor-arc complement
     `concreteMinorArc L Y := [0, 1] \ concreteMajorArc L Y`.
   - Real major-arc kernel `concreteKmaj L Y n` with `|concreteKmaj L Y n| ≤ 8 L^21 / Y`,
     real minor-arc kernel `concreteKarc L Y n = 1_{n=0} - concreteKmaj L Y n`,
     exact integral identity `∫ φ in concreteMinorArc L Y, eC (φ * n) = (concreteKarc L Y n : ℂ)`,
     and full Diophantine separation `2 L^7 / Y < |φ - c/d|` for all `1 ≤ d ≤ L^7` and `c : ℤ`.
-/

noncomputable section

open scoped BigOperators Real FourierTransform SchwartzMap
open Finset Real MeasureTheory
open GoodStateAndLatticeBox Goldbach.ReturnMomentOperatorBounds

namespace ConcreteOmega27AnalyticIngredients

/-! ## Section 1: Elementary Mertens' First & Second Theorems on Punctured Bands -/

section MertensPuncturedBands

/-- Prime harmonic-log partial sum `A(n) = ∑_{p ≤ n, p prime} (log p) / p`. -/
def mertensLogSum (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

/-- Prime reciprocal sum on `(N₁, N₂]`. -/
def primeRecipSum (N₁ N₂ : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc N₁ N₂).filter Nat.Prime, ((p : ℝ)⁻¹)

/-- Elementary upper bound `log (n!) ≤ n * log n` (since `n! ≤ n^n`). -/
lemma log_factorial_le (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc
    Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hpos hle
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

/-- Elementary lower bound `n * log n - n ≤ log (n!)` (from one Taylor term `n^n / n! ≤ exp n`). -/
lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have htaylor : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
    Real.pow_div_factorial_le_exp (n : ℝ) (le_of_lt hn_pos) n
  have hmul : (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (n.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp htaylor
  have hlog := Real.log_le_log (pow_pos hn_pos n) hmul
  rw [Real.log_pow, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hfac_pos), Real.log_exp] at hlog
  linarith

/-- Legendre's logarithmic factorial identity:
`log(n!) = ∑_{p ≤ n prime} (padicValNat p n!) * log p`. -/
lemma log_factorial_eq_sum_padicVal (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n.factorial = ∏ p ∈ n.factorial.primeFactors, p ^ padicValNat p n.factorial := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hne]
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    haveI : Fact p.Prime := ⟨hprime⟩
    rw [Nat.factorization_def _ hprime]
  have hsub : n.factorial.primeFactors ⊆ (Finset.Ioc 0 n).filter Nat.Prime := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n.factorial := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ n := (hprime.dvd_factorial).mp hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hprime.pos, hle⟩, hprime⟩
  have hprod2 : n.factorial = ∏ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, p ^ padicValNat p n.factorial := by
    conv_lhs => rw [hprod]
    refine Finset.prod_subset hsub (fun p hp hnot => ?_)
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hndvd : ¬ p ∣ n.factorial := fun hd => hnot (Nat.mem_primeFactors.mpr ⟨hprime, hd, hne⟩)
    rw [padicValNat.eq_zero_of_not_dvd hndvd, pow_zero]
  have hcast : (n.factorial : ℝ) =
      ∏ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, ((p : ℝ) ^ padicValNat p n.factorial) := by
    exact_mod_cast hprod2
  rw [hcast, Real.log_prod]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Real.log_pow]
  · intro p hp
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    exact pow_ne_zero _ (by exact_mod_cast hprime.ne_zero)

/-- Legendre bound for a single prime `p`:
`⌊n/p⌋ ≤ padicValNat p (n!)` and `(padicValNat p (n!) : ℝ) ≤ (n : ℝ) / p + (n : ℝ) / (p * (p - 1))`. -/
lemma padicValNat_factorial_bounds {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    ((n / p : ℕ) : ℝ) ≤ (padicValNat p n.factorial : ℝ) ∧
    (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
    linarith
  let b : ℕ := Nat.log p n + 2
  have hleg : padicValNat p n.factorial = ∑ k ∈ Finset.Ico 1 b, n / p ^ k :=
    padicValNat_factorial (p := p) (n := n) (b := b) (by omega)
  constructor
  · rw [hleg]
    have h1mem : (1 : ℕ) ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hle : n / p ^ 1 ≤ ∑ k ∈ Finset.Ico 1 b, n / p ^ k :=
      Finset.single_le_sum (f := fun k => n / p ^ k) (fun _ _ => Nat.zero_le _) h1mem
    simpa [pow_one] using (show ((n / p ^ 1 : ℕ) : ℝ) ≤ _ by exact_mod_cast hle)
  · rw [hleg]
    push_cast
    have hterm : ∀ k ∈ Finset.Ico 1 b,
        ((n / p ^ k : ℕ) : ℝ) ≤ (n : ℝ) * ((p : ℝ)⁻¹) ^ k := by
      intro k _
      have h1 : ((n / p ^ k : ℕ) : ℝ) ≤ (n : ℝ) / ((p ^ k : ℕ) : ℝ) := Nat.cast_div_le
      simpa [div_eq_mul_inv, inv_pow] using h1
    have hsum_le :
        (∑ k ∈ Finset.Ico 1 b, ((n / p ^ k : ℕ) : ℝ)) ≤
          (n : ℝ) * ∑ k ∈ Finset.Ico 1 b, ((p : ℝ)⁻¹) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    -- Bound the geometric sum `∑_{k=1}^{b-1} p^{-k} ≤ p^{-1} + (p(p-1))^{-1} = 1/(p-1)`.
    have hgeom : ∑ k ∈ Finset.Ico 1 b, ((p : ℝ)⁻¹) ^ k ≤ 1 / ((p : ℝ) - 1) := by
      have hshift :
          ∑ k ∈ Finset.Ico 1 b, ((p : ℝ)⁻¹) ^ k =
            (p : ℝ)⁻¹ * ∑ j ∈ Finset.range (b - 1), ((p : ℝ)⁻¹) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; dsimp only; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; dsimp only at heq; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro k hk
          rw [Finset.mem_Ico] at hk
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1, pow_succ']
      rw [hshift]
      have hr_ne : (p : ℝ)⁻¹ ≠ 1 := by
        have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
        have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        exact ne_of_lt hlt
      rw [geom_sum_eq hr_ne]
      have hdenom_pos : 0 < 1 - (p : ℝ)⁻¹ := by
        have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
        have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      have hnum_le : 1 - ((p : ℝ)⁻¹) ^ (b - 1) ≤ 1 := by
        have : 0 ≤ ((p : ℝ)⁻¹) ^ (b - 1) := by positivity
        linarith
      have hrew : ((p : ℝ)⁻¹ ^ (b - 1) - 1) / ((p : ℝ)⁻¹ - 1) = (1 - (p : ℝ)⁻¹ ^ (b - 1)) / (1 - (p : ℝ)⁻¹) := by
        have h1 : (p : ℝ)⁻¹ - 1 = -(1 - (p : ℝ)⁻¹) := by ring
        have h2 : (p : ℝ)⁻¹ ^ (b - 1) - 1 = -(1 - (p : ℝ)⁻¹ ^ (b - 1)) := by ring
        rw [h1, h2, neg_div_neg_eq]
      rw [hrew]
      calc
        (p : ℝ)⁻¹ * ((1 - (p : ℝ)⁻¹ ^ (b - 1)) / (1 - (p : ℝ)⁻¹))
            ≤ (p : ℝ)⁻¹ * (1 / (1 - (p : ℝ)⁻¹)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum_le (le_of_lt hdenom_pos)) (by positivity)
        _ = 1 / ((p : ℝ) - 1) := by
              field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos]
    have hsplit : (n : ℝ) * (1 / ((p : ℝ) - 1)) = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos]; ring
    exact hsum_le.trans ((mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n)).trans (le_of_eq hsplit))

/-- Finite telescoping tail bound `∑_{m=2}^n (log m) / (m * (m - 1)) ≤ 4`. -/
lemma sum_log_div_mul_sub_one_le_four (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 4 := by
  have hterm : ∀ m ∈ Finset.Icc 2 n,
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        4 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
    rw [hm1_cast]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsm1_pos : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr hm1_pos
    -- `log m = 2 log(√m) ≤ 2 (√m - 1) ≤ 2 √(m - 1)`.
    have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) - 1) := by
      have hsq : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
        rw [show (2 : ℝ) * Real.log (Real.sqrt (m : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (m : ℝ)) by norm_num,
          ← Real.log_pow, Real.sq_sqrt (le_of_lt hm_pos)]
      have h1 : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsm_pos
      have h2 : Real.sqrt (m : ℝ) - 1 ≤ Real.sqrt ((m : ℝ) - 1) := by
        have hsm_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (le_of_lt hm_pos)]; linarith
        have hsq_le : (Real.sqrt (m : ℝ) - 1) ^ 2 ≤ (Real.sqrt ((m : ℝ) - 1)) ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt hm1_pos)]
          have hsm2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hm_pos)
          nlinarith
        exact le_of_sq_le_sq hsq_le (le_of_lt hsm1_pos)
      linarith
    have hdiff_ge :
        2 / ((m : ℝ) * Real.sqrt ((m : ℝ) - 1)) ≤
          4 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := by
      have hsm1_le : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by linarith)
      have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) := by linarith
      have hident :
          1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ) =
            1 / (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) - 1) * (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1))) := by
        have hsq_diff :
            (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) * (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) = 1 := by
          have := Real.sq_sqrt (le_of_lt hm_pos)
          have := Real.sq_sqrt (le_of_lt hm1_pos)
          nlinarith
        field_simp [ne_of_gt hsm_pos, ne_of_gt hsm1_pos, ne_of_gt hsum_pos]
        linarith
      rw [hident]
      have hden_le :
          Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) - 1) * (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) ≤
            2 * ((m : ℝ) * Real.sqrt ((m : ℝ) - 1)) := by
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hm_pos)
        nlinarith [mul_nonneg (le_of_lt hsm_pos) (le_of_lt hsm1_pos)]
      have hinv := one_div_le_one_div_of_le (by positivity) hden_le
      calc
        2 / ((m : ℝ) * Real.sqrt ((m : ℝ) - 1))
            = 4 * (1 / (2 * ((m : ℝ) * Real.sqrt ((m : ℝ) - 1)))) := by ring
        _ ≤ 4 * (1 / (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) - 1) * (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)))) :=
              mul_le_mul_of_nonneg_left hinv (by norm_num)
    calc
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
          ≤ (2 * Real.sqrt ((m : ℝ) - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) :=
            div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = 2 / ((m : ℝ) * Real.sqrt ((m : ℝ) - 1)) := by
            have hsq : Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1) = (m : ℝ) - 1 :=
              Real.mul_self_sqrt (le_of_lt hm1_pos)
            field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos, ne_of_gt hsm1_pos]
            nlinarith
      _ ≤ 4 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt (m : ℝ)) := hdiff_ge
  calc
    ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
        ≤ ∑ m ∈ Finset.Icc 2 n, 4 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum hterm
    _ = 4 * ∑ m ∈ Finset.Icc 2 n, (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
          rw [← Finset.mul_sum]
    _ ≤ 4 := by
          have htele :
              ∑ m ∈ Finset.Icc 2 n, (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) ≤ 1 := by
            induction n with
            | zero => simp
            | succ k ih =>
              by_cases hk : k = 0
              · subst hk; simp
              · by_cases hk1 : k = 1
                · subst hk1; norm_num
                · have hk2 : 2 ≤ k := by omega
                  have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
                    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  have hnot : (k + 1) ∉ Finset.Icc 2 k := by simp
                  -- Prove exact telescoping `= 1 - 1 / √(k+1)` by induction on `k ≥ 1`
                  have hexact : ∀ t : ℕ, 1 ≤ t →
                      ∑ m ∈ Finset.Icc 2 t, (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) =
                        1 - 1 / Real.sqrt (t : ℝ) := by
                    intro t ht
                    induction t with
                    | zero => omega
                    | succ r ihr =>
                      by_cases hr : r = 0
                      · subst hr; simp
                      · have hr1 : 1 ≤ r := by omega
                        have hs : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                        rw [hs, Finset.sum_insert (by simp), ihr hr1]
                        simp only [Nat.add_sub_cancel]; ring
                  rw [hexact (k + 1) (by omega)]
                  have : 0 ≤ 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
                  linarith
          linarith

/-- **Mertens' First Theorem (explicit constant `5`):**
for every `n ≥ 1`, `|∑_{p ≤ n} (log p) / p - log n| ≤ 5`. -/
theorem mertens_first_nat (n : ℕ) (hn : 1 ≤ n) :
    |mertensLogSum n - Real.log (n : ℝ)| ≤ 5 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Upper bound: `n * mertensLogSum n ≤ log(n!) + θ(n) ≤ n log n + (log 4) * n`.
  have hup : mertensLogSum n ≤ Real.log (n : ℝ) + Real.log 4 := by
    have hmul : (n : ℝ) * mertensLogSum n ≤ (n : ℝ) * (Real.log (n : ℝ) + Real.log 4) := by
      have h1 : (n : ℝ) * mertensLogSum n ≤ Real.log (n.factorial : ℝ) + Chebyshev.theta (n : ℝ) := by
        rw [log_factorial_eq_sum_padicVal, Chebyshev.theta, Nat.floor_natCast, ← Finset.sum_add_distrib]
        unfold mertensLogSum
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
        have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
        have hdiv_lt : (n : ℝ) / (p : ℝ) ≤ ((n / p : ℕ) : ℝ) + 1 := by
          have hmod : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
          have hlt : n % p < p := Nat.mod_lt n hprime.pos
          have hcast : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by
            have : n < p * (n / p + 1) := by nlinarith
            exact_mod_cast this
          exact le_of_lt ((div_lt_iff₀ hp_pos).mpr (by linarith))
        have hleg := (padicValNat_factorial_bounds hprime n).1
        have hstep : (n : ℝ) / (p : ℝ) ≤ (padicValNat p n.factorial : ℝ) + 1 := by linarith
        calc
          (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ))
              = ((n : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by ring
          _ ≤ ((padicValNat p n.factorial : ℝ) + 1) * Real.log (p : ℝ) :=
                mul_le_mul_of_nonneg_right hstep hlog_nn
          _ = (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) + Real.log (p : ℝ) := by ring
      have h2 := log_factorial_le n
      have h3 : Chebyshev.theta (n : ℝ) ≤ Real.log 4 * (n : ℝ) :=
        Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos
  -- Lower bound: `log(n!) ≤ n * mertensLogSum n + 4 * n`, so `mertensLogSum n ≥ log n - 5`.
  have hlo : Real.log (n : ℝ) - 5 ≤ mertensLogSum n := by
    have hmul : (n : ℝ) * (Real.log (n : ℝ) - 5) ≤ (n : ℝ) * mertensLogSum n := by
      have h1 : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * mertensLogSum n + 4 * (n : ℝ) := by
        rw [log_factorial_eq_sum_padicVal]
        unfold mertensLogSum
        have hsplit :
            ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) ≤
              (n : ℝ) * (∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
                (n : ℝ) * (∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
                  Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
          have hleg := (padicValNat_factorial_bounds hprime n).2
          calc
            (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ)
                ≤ ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
                  mul_le_mul_of_nonneg_right hleg hlog_nn
            _ = (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
                  (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
        have hsub : (Finset.Ioc 0 n).filter Nat.Prime ⊆ Finset.Icc 2 n := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hIoc, hpr⟩
          exact Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Ioc.mp hIoc).2⟩
        have htail :
            ∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
                Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 := by
          have hnn : ∀ m ∈ Finset.Icc 2 n, 0 ≤ Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
            intro m hm
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
            exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnn m hm)).trans
            (sum_log_div_mul_sub_one_le_four n)
        have hmul4 : (n : ℝ) * (∑ p ∈ (Finset.Ioc 0 n).filter Nat.Prime,
            Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 4 * (n : ℝ) := by
          have := mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg n)
          linarith
        linarith
      have h2 := log_factorial_ge n hn
      linarith
    exact le_of_mul_le_mul_left hmul hn_pos
  have hlog4 : Real.log 4 < 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    have := Real.log_two_lt_d9
    norm_num at this ⊢; linarith
  rw [abs_le]
  constructor <;> linarith

/-- Discrete Abel summation (summation by parts) for `primeRecipSum N₁ N₂` on `2 ≤ N₁ < N₂`. -/
lemma primeRecipSum_abel_identity {N₁ N₂ : ℕ} (hN₁ : 2 ≤ N₁) (hlt : N₁ < N₂) :
    primeRecipSum N₁ N₂ =
      mertensLogSum N₂ / Real.log (N₂ : ℝ) - mertensLogSum N₁ / Real.log ((N₁ + 1 : ℕ) : ℝ) +
        ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
          mertensLogSum n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
  -- Express `primeRecipSum N₁ N₂` as `∑_{n ∈ Ioc N₁ N₂} (A(n) - A(n-1)) / log n`.
  have hstep : ∀ n : ℕ, 1 ≤ n →
      mertensLogSum n - mertensLogSum (n - 1) =
        if Nat.Prime n then Real.log (n : ℝ) / (n : ℝ) else 0 := by
    intro n hn
    unfold mertensLogSum
    have hIoc : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Ioc 0 (n - 1) := by simp only [Finset.mem_Ioc]; omega
    rw [hIoc, Finset.filter_insert]
    split_ifs with hpr
    · rw [Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]; ring
    · ring
  have hlhs :
      primeRecipSum N₁ N₂ =
        ∑ n ∈ Finset.Ioc N₁ N₂, (mertensLogSum n - mertensLogSum (n - 1)) / Real.log (n : ℝ) := by
    unfold primeRecipSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [hstep n hn1]
    split_ifs with hpr
    · have hlog_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hpr.one_lt))
      field_simp [hlog_ne]
    · simp
  rw [hlhs]
  -- Prove the pure summation-by-parts identity by induction on `N₂ ≥ N₁ + 1`.
  have hab : ∀ (A f : ℕ → ℝ) (a b : ℕ), a < b →
      ∑ n ∈ Finset.Ioc a b, (A n - A (n - 1)) * f n =
        A b * f b - A a * f (a + 1) + ∑ n ∈ Finset.Ico (a + 1) b, A n * (f n - f (n + 1)) := by
    intro A f a b hab_lt
    induction b with
    | zero => omega
    | succ k ih =>
      by_cases hka : k = a
      · subst hka
        have hIoc1 : Finset.Ioc k (k + 1) = {k + 1} := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        have hIco0 : Finset.Ico (k + 1) (k + 1) = ∅ := Finset.Ico_self _
        rw [hIoc1, hIco0, Finset.sum_singleton, Finset.sum_empty]
        simp only [Nat.add_sub_cancel]; ring
      · have hlt_k : a < k := by omega
        have hIoc_s : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIco_s : Finset.Ico (a + 1) (k + 1) = insert k (Finset.Ico (a + 1) k) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIoc_s, Finset.sum_insert (by simp), ih hlt_k, hIco_s, Finset.sum_insert (by simp)]
        simp only [Nat.add_sub_cancel]; ring
  have h0 := hab mertensLogSum (fun n => 1 / Real.log (n : ℝ)) N₁ N₂ hlt
  simpa [div_eq_mul_inv] using h0

/-- **Mertens' Second Theorem on `(X, X^2]` (explicit constant `16`):**
for every real `X ≥ 4`, `|∑_{X < p ≤ X^2} 1/p - log 2| ≤ 16 / log X`. -/
theorem mertens_second_dyadic {X : ℝ} (hX : 4 ≤ X) :
    |primeRecipSum ⌊X⌋₊ ⌊X ^ 2⌋₊ - Real.log 2| ≤ 16 / Real.log X := by
  let N₁ : ℕ := ⌊X⌋₊
  let N₂ : ℕ := ⌊X ^ 2⌋₊
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hN₁_ge4 : 4 ≤ N₁ := Nat.le_floor (by norm_num; linarith)
  have hN₁_ge2 : 2 ≤ N₁ := by omega
  have hN₁_le : (N₁ : ℝ) ≤ X := Nat.floor_le (le_of_lt hX_pos)
  have hX_lt_N₁1 : X < ((N₁ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one X
  have hN₂_le : (N₂ : ℝ) ≤ X ^ 2 := Nat.floor_le (by positivity)
  have hX2_lt_N₂1 : X ^ 2 < ((N₂ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one (X ^ 2)
  have hN₁_lt_N₂ : N₁ < N₂ := by
    have h1 : ((N₁ + 1 : ℕ) : ℝ) ≤ X ^ 2 := by push_cast; nlinarith
    have h2 : N₁ + 1 ≤ N₂ := Nat.le_floor h1
    omega
  rw [primeRecipSum_abel_identity hN₁_ge2 hN₁_lt_N₂]
  -- Write `mertensLogSum n = log n + E n` with `|E n| ≤ 5`.
  let E : ℕ → ℝ := fun n => mertensLogSum n - Real.log (n : ℝ)
  have hE_bd : ∀ n, 1 ≤ n → |E n| ≤ 5 := fun n hn => mertens_first_nat n hn
  have hlog_pos : ∀ n : ℕ, 2 ≤ n → 0 < Real.log (n : ℝ) := fun n hn =>
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_mono : ∀ n : ℕ, 2 ≤ n → 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have h1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    have h2 := one_div_le_one_div_of_le (hlog_pos n hn) h1
    linarith
  -- Telescoping helper `∑_{n ∈ Ico a b} (g n - g (n + 1)) = g a - g b`.
  have htele : ∀ (g : ℕ → ℝ) (a b : ℕ), a ≤ b →
      ∑ n ∈ Finset.Ico a b, (g n - g (n + 1)) = g a - g b := by
    intro g a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha; simp
    | succ k ih =>
      by_cases hka : a = k + 1
      · subst hka; simp
      · have hak : a ≤ k := by omega
        have hs : Finset.Ico a (k + 1) = insert k (Finset.Ico a k) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), ih hak]; ring
  -- Split the Abel sum into main term `M_sum` and error term `E_sum`.
  let M_sum : ℝ :=
    Real.log (N₂ : ℝ) / Real.log (N₂ : ℝ) - Real.log (N₁ : ℝ) / Real.log ((N₁ + 1 : ℕ) : ℝ) +
      ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
        Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
  let E_sum : ℝ :=
    E N₂ / Real.log (N₂ : ℝ) - E N₁ / Real.log ((N₁ + 1 : ℕ) : ℝ) +
      ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
        E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
  have hdecomp :
      mertensLogSum N₂ / Real.log (N₂ : ℝ) - mertensLogSum N₁ / Real.log ((N₁ + 1 : ℕ) : ℝ) +
          ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
            mertensLogSum n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        M_sum + E_sum := by
    dsimp only [M_sum, E_sum, E]
    have hsum_eq :
        (∑ n ∈ Finset.Ico (N₁ + 1) N₂,
            Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) +
          (∑ n ∈ Finset.Ico (N₁ + 1) N₂,
            (mertensLogSum n - Real.log (n : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) =
          ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
            mertensLogSum n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => by ring)
    rw [← hsum_eq]; ring
  rw [hdecomp]
  -- Bound `|E_sum| ≤ 10 / log X`.
  have hE_sum_bd : |E_sum| ≤ 10 / Real.log X := by
    have hlogN11_ge : Real.log X ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) :=
      Real.log_le_log hX_pos (le_of_lt hX_lt_N₁1)
    have hlogN11_pos : 0 < Real.log ((N₁ + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogX_pos hlogN11_ge
    have hlogN2_pos : 0 < Real.log (N₂ : ℝ) := hlog_pos N₂ (by omega)
    have h1 : |E N₂ / Real.log (N₂ : ℝ)| ≤ 5 / Real.log (N₂ : ℝ) := by
      rw [abs_div, abs_of_pos hlogN2_pos]
      exact div_le_div_of_nonneg_right (hE_bd N₂ (by omega)) (le_of_lt hlogN2_pos)
    have h2 : |E N₁ / Real.log ((N₁ + 1 : ℕ) : ℝ)| ≤ 5 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
      rw [abs_div, abs_of_pos hlogN11_pos]
      exact div_le_div_of_nonneg_right (hE_bd N₁ (by omega)) (le_of_lt hlogN11_pos)
    have h3 :
        |∑ n ∈ Finset.Ico (N₁ + 1) N₂,
            E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
          5 * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ) - 1 / Real.log (N₂ : ℝ)) := by
      calc
        |∑ n ∈ Finset.Ico (N₁ + 1) N₂,
            E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))|
            ≤ ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
                |E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
              5 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum (fun n hn => ?_)
              have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
              rw [abs_mul, abs_of_nonneg (hlog_mono n hn2)]
              exact mul_le_mul_of_nonneg_right (hE_bd n (by omega)) (hlog_mono n hn2)
        _ = 5 * ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by rw [← Finset.mul_sum]
        _ = 5 * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ) - 1 / Real.log (N₂ : ℝ)) := by
              rw [htele (fun n => 1 / Real.log (n : ℝ)) (N₁ + 1) N₂ (by omega)]
    have htri : |E_sum| ≤ |E N₂ / Real.log (N₂ : ℝ)| + |E N₁ / Real.log ((N₁ + 1 : ℕ) : ℝ)| +
        |∑ n ∈ Finset.Ico (N₁ + 1) N₂,
          E n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| := by
      dsimp only [E_sum]
      calc
        |E N₂ / Real.log (N₂ : ℝ) - E N₁ / Real.log ((N₁ + 1 : ℕ) : ℝ) + _|
            ≤ |E N₂ / Real.log (N₂ : ℝ) - E N₁ / Real.log ((N₁ + 1 : ℕ) : ℝ)| + |_| := abs_add_le _ _
        _ ≤ |E N₂ / Real.log (N₂ : ℝ)| + |E N₁ / Real.log ((N₁ + 1 : ℕ) : ℝ)| + |_| := by
              linarith [abs_sub (E N₂ / Real.log (N₂ : ℝ)) (E N₁ / Real.log ((N₁ + 1 : ℕ) : ℝ))]
    have h10 : 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ 10 / Real.log X :=
      div_le_div_of_nonneg_left (by norm_num) hlogX_pos hlogN11_ge
    calc
      |E_sum| ≤ 5 / Real.log (N₂ : ℝ) + 5 / Real.log ((N₁ + 1 : ℕ) : ℝ) +
          5 * (1 / Real.log ((N₁ + 1 : ℕ) : ℝ) - 1 / Real.log (N₂ : ℝ)) := by linarith
      _ = 10 / Real.log ((N₁ + 1 : ℕ) : ℝ) := by ring
      _ ≤ 10 / Real.log X := h10
  -- Bound `|M_sum - log 2| ≤ 6 / log X` via exact `log log` telescoping.
  have hM_sum_bd : |M_sum - Real.log 2| ≤ 6 / Real.log X := by
    have hlogN11_ge : Real.log X ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) :=
      Real.log_le_log hX_pos (le_of_lt hX_lt_N₁1)
    have hlogN11_pos : 0 < Real.log ((N₁ + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogX_pos hlogN11_ge
    have hlogN2_pos : 0 < Real.log (N₂ : ℝ) := hlog_pos N₂ (by omega)
    -- Step 1: compare each summand with `log(log(n+1)) - log(log n)`.
    have hterm_le : ∀ n ∈ Finset.Ico (N₁ + 1) N₂,
        Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have ha : 0 < Real.log (n : ℝ) := hlog_pos n hn2
      have hb : 0 < Real.log ((n + 1 : ℕ) : ℝ) := hlog_pos (n + 1) (by omega)
      have hlog_ineq : Real.log (Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos ha hb)
      rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at hlog_ineq
      have hrew : Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
          1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt ha, ne_of_gt hb]
      rw [hrew]; linarith
    have hterm_ge : ∀ n ∈ Finset.Ico (N₁ + 1) N₂,
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      intro n hn
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have ha : 0 < Real.log (n : ℝ) := hlog_pos n hn2
      have hb : 0 < Real.log ((n + 1 : ℕ) : ℝ) := hlog_pos (n + 1) (by omega)
      have hlog_ineq : Real.log (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ)) ≤
          Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hb ha)
      rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at hlog_ineq
      -- `log(n+1) - log n = log(1 + 1/n) ≤ 1/n ≤ 1`.
      have hstep_le1 : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have h1 : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (by positivity) (ne_of_gt hn_pos)] at h1
        have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
          push_cast; field_simp [ne_of_gt hn_pos]; ring
        have h3 : 1 / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]; exact_mod_cast (show 1 ≤ n by omega)
        linarith
      have hdiff_id :
          (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1) -
            Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
            (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
        field_simp [ne_of_gt ha, ne_of_gt hb]
      have hprod_le :
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
            1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right hstep_le1 (hlog_mono n hn2)
        rwa [one_mul] at this
      linarith
    have htele_ll :
        ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
            (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
          Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
      have h := htele (fun n => -Real.log (Real.log (n : ℝ))) (N₁ + 1) N₂ (by omega)
      have hcongr :
          ∑ n ∈ Finset.Ico (N₁ + 1) N₂, (-Real.log (Real.log (n : ℝ)) - -Real.log (Real.log ((n + 1 : ℕ) : ℝ))) =
            ∑ n ∈ Finset.Ico (N₁ + 1) N₂, (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      rw [← hcongr, h]; ring
    have htele_inv :
        ∑ n ∈ Finset.Ico (N₁ + 1) N₂, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
          1 / Real.log ((N₁ + 1 : ℕ) : ℝ) - 1 / Real.log (N₂ : ℝ) :=
      htele (fun n => 1 / Real.log (n : ℝ)) (N₁ + 1) N₂ (by omega)
    have hsum_hi :
        ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
            Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
      rw [← htele_ll]; exact Finset.sum_le_sum hterm_le
    have hsum_lo :
        (Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ))) -
            (1 / Real.log ((N₁ + 1 : ℕ) : ℝ) - 1 / Real.log (N₂ : ℝ)) ≤
          ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
            Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      rw [← htele_ll, ← htele_inv, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum hterm_ge
    -- Step 2: boundary difference `0 ≤ 1 - log N₁ / log(N₁ + 1) ≤ 1 / log X`.
    have hbdry_nn : 0 ≤ 1 - Real.log (N₁ : ℝ) / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
      have hle : Real.log (N₁ : ℝ) ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ N₁)
      have := (div_le_one hlogN11_pos).mpr hle
      linarith
    have hbdry_le : 1 - Real.log (N₁ : ℝ) / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ 1 / Real.log X := by
      have h1 : Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ) ≤ 1 := by
        have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (show 0 < N₁ by omega)
        have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((N₁ + 1 : ℕ) : ℝ)) hN₁_pos)
        rw [Real.log_div (by positivity) (ne_of_gt hN₁_pos)] at hle
        have h2 : ((N₁ + 1 : ℕ) : ℝ) / (N₁ : ℝ) - 1 = 1 / (N₁ : ℝ) := by
          push_cast; field_simp [ne_of_gt hN₁_pos]; ring
        have h3 : 1 / (N₁ : ℝ) ≤ 1 := by rw [div_le_one hN₁_pos]; exact_mod_cast (show 1 ≤ N₁ by omega)
        linarith
      calc
        1 - Real.log (N₁ : ℝ) / Real.log ((N₁ + 1 : ℕ) : ℝ)
            = (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log (N₁ : ℝ)) / Real.log ((N₁ + 1 : ℕ) : ℝ) := by
              field_simp [ne_of_gt hlogN11_pos]
        _ ≤ 1 / Real.log ((N₁ + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hlogN11_pos)
        _ ≤ 1 / Real.log X := one_div_le_one_div_of_le hlogX_pos hlogN11_ge
    -- Step 3: `|log(log N₂) - log(log(N₁ + 1)) - log 2| ≤ 2 / log X`.
    have hll_upper : Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) ≤ Real.log 2 := by
      have hlogN2_le : Real.log (N₂ : ℝ) ≤ 2 * Real.log X := by
        calc
          Real.log (N₂ : ℝ) ≤ Real.log (X ^ 2) := Real.log_le_log (by exact_mod_cast (show 0 < N₂ by omega)) hN₂_le
          _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
      have h1 : Real.log (Real.log (N₂ : ℝ)) ≤ Real.log (2 * Real.log X) :=
        Real.log_le_log hlogN2_pos hlogN2_le
      have h2 : Real.log (Real.log X) ≤ Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) :=
        Real.log_le_log hlogX_pos hlogN11_ge
      rw [Real.log_mul (by norm_num) (ne_of_gt hlogX_pos)] at h1
      linarith
    have hll_lower : Real.log 2 - 2 / Real.log X ≤
        Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) := by
      -- Lower bound `log N₂ ≥ 2 log X - 1` (since `N₂ ≥ X^2 - 1 ≥ X^2 / 2` for `X ≥ 4`),
      -- and upper bound `log(N₁ + 1) ≤ log X + 1` (since `N₁ + 1 ≤ X + 1 ≤ 2 X`).
      have hlogN2_ge : 2 * Real.log X - 1 ≤ Real.log (N₂ : ℝ) := by
        have hhalf : X ^ 2 / 2 ≤ (N₂ : ℝ) := by push_cast at hX2_lt_N₂1; nlinarith
        have h1 : Real.log (X ^ 2 / 2) ≤ Real.log (N₂ : ℝ) :=
          Real.log_le_log (by positivity) hhalf
        rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h1
        have := Real.log_two_lt_d9
        norm_num at h1 ⊢; linarith
      have hlogN11_le : Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ Real.log X + 1 := by
        have hle2X : ((N₁ + 1 : ℕ) : ℝ) ≤ 2 * X := by
          push_cast; linarith
        have h1 : Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ Real.log (2 * X) :=
          Real.log_le_log (by positivity) hle2X
        rw [Real.log_mul (by norm_num) (ne_of_gt hX_pos)] at h1
        have := Real.log_two_lt_d9; linarith
      have hdiff1 : Real.log (2 * Real.log X) - Real.log (Real.log (N₂ : ℝ)) ≤ 1 / Real.log X := by
        have h1 : Real.log (2 * Real.log X / Real.log (N₂ : ℝ)) ≤ 2 * Real.log X / Real.log (N₂ : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith) hlogN2_pos)
        rw [Real.log_div (by linarith) (ne_of_gt hlogN2_pos)] at h1
        have hlogX_ge1 : 1 < Real.log X := by
          have h2 : Real.log (2 ^ 2 : ℝ) ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
          rw [Real.log_pow] at h2
          have := Real.log_two_gt_d9; norm_num at h2 ⊢; linarith
        have hlogN2_ge_logX : Real.log X ≤ Real.log (N₂ : ℝ) := by linarith
        have h2 : 2 * Real.log X / Real.log (N₂ : ℝ) - 1 =
            (2 * Real.log X - Real.log (N₂ : ℝ)) / Real.log (N₂ : ℝ) := by
          field_simp [ne_of_gt hlogN2_pos]
        rw [h2] at h1
        have h3 : (2 * Real.log X - Real.log (N₂ : ℝ)) / Real.log (N₂ : ℝ) ≤ 1 / Real.log (N₂ : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hlogN2_pos)
        exact h1.trans (h3.trans (one_div_le_one_div_of_le hlogX_pos hlogN2_ge_logX))
      have hdiff2 : Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ)) - Real.log (Real.log X) ≤ 1 / Real.log X := by
        have h1 : Real.log (Real.log ((N₁ + 1 : ℕ) : ℝ) / Real.log X) ≤
            Real.log ((N₁ + 1 : ℕ) : ℝ) / Real.log X - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hlogN11_pos hlogX_pos)
        rw [Real.log_div (ne_of_gt hlogN11_pos) (ne_of_gt hlogX_pos)] at h1
        have h2 : Real.log ((N₁ + 1 : ℕ) : ℝ) / Real.log X - 1 =
            (Real.log ((N₁ + 1 : ℕ) : ℝ) - Real.log X) / Real.log X := by
          field_simp [ne_of_gt hlogX_pos]
        rw [h2] at h1
        exact h1.trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hlogX_pos))
      have hlog2_id : Real.log (2 * Real.log X) - Real.log (Real.log X) = Real.log 2 := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hlogX_pos)]; ring
      have h2div : 1 / Real.log X + 1 / Real.log X = 2 / Real.log X := by ring
      linarith
    have hM_eq : M_sum = (1 - Real.log (N₁ : ℝ) / Real.log ((N₁ + 1 : ℕ) : ℝ)) +
        ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
          Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      dsimp only [M_sum]; rw [div_self (ne_of_gt hlogN2_pos)]
    have hinv_le : 1 / Real.log ((N₁ + 1 : ℕ) : ℝ) - 1 / Real.log (N₂ : ℝ) ≤ 1 / Real.log X := by
      have h1 : 1 / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ 1 / Real.log X :=
        one_div_le_one_div_of_le hlogX_pos hlogN11_ge
      have h2 : 0 ≤ 1 / Real.log (N₂ : ℝ) := by positivity
      linarith
    have h126 : 1 / Real.log X + 2 / Real.log X ≤ 6 / Real.log X := by
      have h36 : (3 : ℝ) / Real.log X ≤ 6 / Real.log X := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hlogX_pos)
      have hadd : 1 / Real.log X + 2 / Real.log X = 3 / Real.log X := by ring
      linarith
    have h16 : 1 / Real.log X ≤ 6 / Real.log X := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hlogX_pos)
    rw [hM_eq, abs_le]
    constructor <;> linarith
  calc
    |M_sum + E_sum - Real.log 2| = |(M_sum - Real.log 2) + E_sum| := by ring_nf
    _ ≤ |M_sum - Real.log 2| + |E_sum| := abs_add_le _ _
    _ ≤ 6 / Real.log X + 10 / Real.log X := add_le_add hM_sum_bd hE_sum_bd
    _ = 16 / Real.log X := by ring

/-- Elementary bound on distinct prime factors: `ω(N) ≤ 2 * log N` for every `N ≥ 1`. -/
lemma primeFactors_card_le_two_log {N : ℕ} (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h2pow : 2 ^ N.primeFactors.card ≤ N := by
    calc
      2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, p :=
            Finset.prod_le_prod (fun _ _ => by norm_num) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero (by omega)) (Nat.prod_primeFactors_dvd N)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ N.primeFactors.card)
    (show ((2 : ℝ) ^ N.primeFactors.card) ≤ (N : ℝ) by exact_mod_cast h2pow)
  rw [Real.log_pow] at hlog
  have hlog2 := Real.log_two_gt_d9
  nlinarith

/-- The manuscript's `K = 26` band exponents `a_i = 0.001 + (i + 1) / 27000 ∈ (0.001, 0.002)`
(`paper/main.tex` line 194). -/
def omega27BandExp (i : Fin 26) : ℝ :=
  (0.001 : ℝ) + ((i.1 + 1 : ℕ) : ℝ) / 27000

lemma omega27BandExp_bounds (i : Fin 26) :
    (0.001 : ℝ) < omega27BandExp i ∧ omega27BandExp i < (0.002 : ℝ) := by
  unfold omega27BandExp
  have hi : i.1 < 26 := i.2
  have hi_r : ((i.1 + 1 : ℕ) : ℝ) ≤ 26 := by exact_mod_cast (show i.1 + 1 ≤ 26 by omega)
  have hi_pos : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.1 + 1 by omega)
  constructor <;> linarith

lemma omega27BandExp_step {i₁ i₂ : Fin 26} (hlt : i₁ < i₂) :
    omega27BandExp i₁ + (1 : ℝ) / 27000 ≤ omega27BandExp i₂ := by
  unfold omega27BandExp
  have h1 : i₁.1 + 1 ≤ i₂.1 := hlt
  have h1r : ((i₁.1 + 1 : ℕ) : ℝ) + 1 ≤ ((i₂.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show i₁.1 + 2 ≤ i₂.1 + 1 by omega)
  linarith

/-- The manuscript's concrete punctured prime bands (`paper/main.tex` line 113):
`P_i^N = {p prime : exp(L^{a_i}) < p ≤ exp(2 L^{a_i}), p ∤ N}`. -/
def omega27Band (N : ℕ) (L : ℝ) (i : Fin 26) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp (L ^ omega27BandExp i)⌋₊ ⌊Real.exp (2 * L ^ omega27BandExp i)⌋₊).filter
    (fun p => Nat.Prime p ∧ ¬ (p ∣ N))

/-- The manuscript's exact punctured band mass `V_i^N = ∑_{p ∈ P_i^N} 1/p`. -/
def omega27BandMass (N : ℕ) (L : ℝ) (i : Fin 26) : ℝ :=
  ∑ p ∈ omega27Band N L i, (p : ℝ)⁻¹

lemma mem_omega27Band_iff {N : ℕ} {L : ℝ} {i : Fin 26} {p : ℕ} :
    p ∈ omega27Band N L i ↔
      Nat.Prime p ∧ ¬ (p ∣ N) ∧
        Real.exp (L ^ omega27BandExp i) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * L ^ omega27BandExp i) := by
  unfold omega27Band
  rw [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hpr, hnd⟩
    have hlo' : Real.exp (L ^ omega27BandExp i) < (p : ℝ) :=
      (Nat.floor_lt (le_of_lt (Real.exp_pos _))).mp hlo
    have hhi' : (p : ℝ) ≤ Real.exp (2 * L ^ omega27BandExp i) :=
      (Nat.le_floor_iff (le_of_lt (Real.exp_pos _))).mp hhi
    exact ⟨hpr, hnd, hlo', hhi'⟩
  · rintro ⟨hpr, hnd, hlo', hhi'⟩
    have hlo : ⌊Real.exp (L ^ omega27BandExp i)⌋₊ < p :=
      (Nat.floor_lt (le_of_lt (Real.exp_pos _))).mpr hlo'
    have hhi : p ≤ ⌊Real.exp (2 * L ^ omega27BandExp i)⌋₊ :=
      (Nat.le_floor_iff (le_of_lt (Real.exp_pos _))).mpr hhi'
    exact ⟨⟨hlo, hhi⟩, hpr, hnd⟩

/-- Pairwise disjointness of the 26 punctured bands once `2 < L^(1/27000)` (`paper/main.tex` line 115). -/
lemma omega27Band_pairwise_disjoint {N : ℕ} {L : ℝ} (hL1 : 1 < L)
    (hsep : 2 < L ^ ((1 : ℝ) / 27000)) :
    Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)) := by
  have hL0 : 0 < L := lt_trans zero_lt_one hL1
  have hord : ∀ i₁ i₂ : Fin 26, i₁ < i₂ → Disjoint (omega27Band N L i₁) (omega27Band N L i₂) := by
    intro i₁ i₂ hlt
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_omega27Band_iff.mp hp1).2.2.2
    have h2 := (mem_omega27Band_iff.mp hp2).2.2.1
    have hexp_step : 2 * L ^ omega27BandExp i₁ < L ^ omega27BandExp i₂ := by
      calc
        2 * L ^ omega27BandExp i₁
            < L ^ ((1 : ℝ) / 27000) * L ^ omega27BandExp i₁ :=
              mul_lt_mul_of_pos_right hsep (Real.rpow_pos_of_pos hL0 _)
        _ = L ^ (omega27BandExp i₁ + (1 : ℝ) / 27000) := by
              rw [mul_comm, ← Real.rpow_add hL0]
        _ ≤ L ^ omega27BandExp i₂ :=
              Real.rpow_le_rpow_of_exponent_le (le_of_lt hL1) (omega27BandExp_step hlt)
    have hlt_exp : Real.exp (2 * L ^ omega27BandExp i₁) < Real.exp (L ^ omega27BandExp i₂) :=
      Real.exp_lt_exp.mpr hexp_step
    linarith
  intro i₁ i₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hord i₁ i₂ hlt
  · exact (hord i₂ i₁ hgt).symm

/-- **Uniform Mertens Punctured-Band Mass Theorem (`paper/main.tex` (1.2)):**
for any `C_N ≥ 1`, there exists `L₀ ≥ 2` such that for all `L ≥ L₀` and every `N ≥ 1` with
`log N ≤ C_N * L`, the 26 bands `omega27Band N L i` are pairwise disjoint, every prime in them
exceeds `exp(L^0.001)`, and every punctured band mass satisfies `1/2 ≤ omega27BandMass N L i < 1`
(and hence every band is nonempty!). -/
theorem omega27Band_mertens_threshold (C_N : ℝ) (hCN : 1 ≤ C_N) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N : ℕ} {L : ℝ}, 1 ≤ N → L₀ ≤ L → Real.log (N : ℝ) ≤ C_N * L →
        Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)) ∧
        (∀ i : Fin 26, ∀ p ∈ omega27Band N L i, Real.exp (L ^ (0.001 : ℝ)) ≤ (p : ℝ)) ∧
        (∀ i : Fin 26, (1 : ℝ) / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1) ∧
        (∀ i : Fin 26, (omega27Band N L i).Nonempty) := by
  -- Choose `L₀` large enough for:
  -- (a) `L^(1/27000) > 2`, (b) `L^0.001 ≥ 100`, (c) `2 * C_N * L / exp(L^0.001) ≤ 0.01`.
  -- Note `exp(t) ≥ t^2000 / 2000!` or simpler: `exp(u) ≥ u^k / k!` with `k = 1001`?
  -- Even simpler: `exp(u / 2) ≥ 1`, and for `u ≥ 2000 * log(2000) + ...`:
  -- Use `u = L^0.001`: `L = u^1000`, and `2 * C_N * u^1000 ≤ 0.01 * exp u` ↔ `200 * C_N * u^1000 ≤ exp u`!
  -- From `Real.pow_div_factorial_le_exp u _ 1001`: `u^1001 / 1001! ≤ exp u`, so for `u ≥ 200 * C_N * 1001!`,
  -- `200 * C_N * u^1000 ≤ u^1001 / 1001! ≤ exp u`!!
  let U₀ : ℝ := max 100 (200 * C_N * ((Nat.factorial 1001 : ℕ) : ℝ))
  let L₀ : ℝ := max (3 ^ (27000 : ℕ) : ℝ) (U₀ ^ (1000 : ℕ))
  have hU₀_ge100 : 100 ≤ U₀ := le_max_left _ _
  have hL₀_ge2 : 2 ≤ L₀ := by
    have h1 : (2 : ℝ) ≤ (3 : ℝ) ^ (27000 : ℕ) := by
      have : (2 : ℝ) ≤ 3 ^ 1 := by norm_num
      exact this.trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 27000))
    exact h1.trans (le_max_left _ _)
  refine ⟨L₀, hL₀_ge2, ?_⟩
  intro N L hN hL hlogN
  have hL_ge2 : 2 ≤ L := le_trans hL₀_ge2 hL
  have hL1 : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  have hsep : 2 < L ^ ((1 : ℝ) / 27000) := by
    have h3 : (3 : ℝ) ^ (27000 : ℕ) ≤ L := le_trans (le_max_left _ _) hL
    have hr := Real.rpow_le_rpow (by positivity) h3 (by norm_num : (0 : ℝ) ≤ 1 / 27000)
    rw [← Real.rpow_natCast (3 : ℝ) 27000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at hr
    norm_num at hr; linarith
  have hU_ge : U₀ ≤ L ^ (0.001 : ℝ) := by
    have hU : U₀ ^ (1000 : ℕ) ≤ L := le_trans (le_max_right _ _) hL
    have hr := Real.rpow_le_rpow (by positivity) hU (by norm_num : (0 : ℝ) ≤ 0.001)
    rw [← Real.rpow_natCast U₀ 1000, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ U₀)] at hr
    have h1 : ((1000 : ℕ) : ℝ) * (0.001 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one] at hr; exact hr
  have hL001_ge100 : 100 ≤ L ^ (0.001 : ℝ) := le_trans hU₀_ge100 hU_ge
  have hdisj := omega27Band_pairwise_disjoint (N := N) hL1 hsep
  have hp_ge : ∀ i : Fin 26, ∀ p ∈ omega27Band N L i, Real.exp (L ^ (0.001 : ℝ)) ≤ (p : ℝ) := by
    intro i p hp
    have h1 := (mem_omega27Band_iff.mp hp).2.2.1
    have h2 : L ^ (0.001 : ℝ) ≤ L ^ omega27BandExp i :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hL1) (le_of_lt (omega27BandExp_bounds i).1)
    exact (Real.exp_le_exp.mpr h2).trans (le_of_lt h1)
  have hmass : ∀ i : Fin 26, (1 : ℝ) / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1 := by
    intro i
    let X : ℝ := Real.exp (L ^ omega27BandExp i)
    have hLai_ge100 : 100 ≤ L ^ omega27BandExp i :=
      hL001_ge100.trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hL1) (le_of_lt (omega27BandExp_bounds i).1))
    have hX_ge4 : 4 ≤ X := by
      have : 4 ≤ 1 + L ^ omega27BandExp i := by linarith
      exact this.trans (by linarith [Real.add_one_le_exp (L ^ omega27BandExp i)])
    have hX2 : X ^ 2 = Real.exp (2 * L ^ omega27BandExp i) := by
      dsimp only [X]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hmert := mertens_second_dyadic hX_ge4
    rw [Real.log_exp] at hmert
    -- Compare full prime band `P_full` and punctured band `omega27Band N L i = P_full \ B`.
    let P_full : Finset ℕ := (Finset.Ioc ⌊X⌋₊ ⌊X ^ 2⌋₊).filter Nat.Prime
    let B : Finset ℕ := P_full.filter (fun p => p ∣ N)
    have hBP : B ⊆ P_full := Finset.filter_subset _ _
    have hsdiff : omega27Band N L i = P_full \ B := by
      ext p
      simp only [omega27Band, P_full, B, hX2, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    have hB_card : (B.card : ℝ) ≤ 2 * C_N * L := by
      have hsubN : B ⊆ N.primeFactors := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hPf, hdvd⟩
        exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hPf).2, hdvd, by omega⟩
      have h1 : (B.card : ℝ) ≤ (N.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsubN
      exact h1.trans ((primeFactors_card_le_two_log hN).trans (by linarith))
    have hB_ge : ∀ p ∈ B, X ≤ (p : ℝ) := by
      intro p hp
      have hIoc := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      exact le_of_lt ((Nat.floor_lt (le_of_lt (Real.exp_pos _))).mp (Finset.mem_Ioc.mp hIoc).1)
    have hpunc := GoodStateAndLatticeBox.punctured_mass_diff_le P_full B hBP (Real.exp_pos _) hB_ge
    have hfull_eq : (∑ p ∈ P_full, (1 : ℝ) / (p : ℝ)) = primeRecipSum ⌊X⌋₊ ⌊X ^ 2⌋₊ := by
      unfold primeRecipSum; refine Finset.sum_congr rfl (fun p _ => one_div _)
    have hpunc_eq : (∑ p ∈ P_full \ B, (1 : ℝ) / (p : ℝ)) = omega27BandMass N L i := by
      rw [← hsdiff]; unfold omega27BandMass; refine Finset.sum_congr rfl (fun p _ => one_div _)
    rw [hfull_eq, hpunc_eq] at hpunc
    -- Bound `(B.card : ℝ) / X ≤ 0.01`.
    have htail_punc : (B.card : ℝ) / X ≤ 0.01 := by
      let u : ℝ := L ^ (0.001 : ℝ)
      have hu_pos : 0 < u := by dsimp only [u]; linarith [hL001_ge100]
      have hu_pow : u ^ (1000 : ℕ) = L := by
        dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL0)]; norm_num
      have htaylor : u ^ (1001 : ℕ) / ((Nat.factorial 1001 : ℕ) : ℝ) ≤ Real.exp u :=
        Real.pow_div_factorial_le_exp u (le_of_lt hu_pos) 1001
      have h200 : 200 * C_N * ((Nat.factorial 1001 : ℕ) : ℝ) ≤ u := le_trans (le_max_right _ _) hU_ge
      have hfac_pos : (0 : ℝ) < ((Nat.factorial 1001 : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos 1001
      have h200_L : 200 * C_N * L ≤ Real.exp u := by
        calc
          200 * C_N * L = 200 * C_N * u ^ (1000 : ℕ) := by rw [hu_pow]
          _ = (200 * C_N * ((Nat.factorial 1001 : ℕ) : ℝ)) * (u ^ (1000 : ℕ) / ((Nat.factorial 1001 : ℕ) : ℝ)) := by
                field_simp [ne_of_gt hfac_pos]
          _ ≤ u * (u ^ (1000 : ℕ) / ((Nat.factorial 1001 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right h200 (by positivity)
          _ = u ^ (1001 : ℕ) / ((Nat.factorial 1001 : ℕ) : ℝ) := by rw [pow_succ']; ring
          _ ≤ Real.exp u := htaylor
      have hexp_le_X : Real.exp u ≤ X :=
        Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le (le_of_lt hL1) (le_of_lt (omega27BandExp_bounds i).1))
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith
    have h16_le : 16 / L ^ omega27BandExp i ≤ 0.16 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hlog2_lo := Real.log_two_gt_d9
    have hlog2_hi := Real.log_two_lt_d9
    rw [abs_le] at hmert
    constructor <;> linarith [hpunc.1, hpunc.2]
  have hne : ∀ i : Fin 26, (omega27Band N L i).Nonempty := by
    intro i
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : omega27BandMass N L i = 0 := by unfold omega27BandMass; rw [hemp]; simp
    linarith [(hmass i).1]
  exact ⟨hdisj, hp_ge, hmass, hne⟩

end MertensPuncturedBands

/-! ## Section 2: Smooth Cutoffs `ψ₀, ψ₁` and Schwartz Fourier Decay (`paper/main.tex` line 129) -/

section SmoothCutoffs

/-- Base smooth bump function supported in `(1, 4)` (`c = 5/2`, `rIn = 1/2`, `rOut = 3/2`). -/
def psi0BaseBump : ContDiffBump ((5 : ℝ) / 2) where
  rIn := 1 / 2
  rOut := 3 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth dyadic cutoff `ψ₀ : ℝ → ℝ` (`paper/main.tex` line 129):
supported in `(1, 4)`, taking values in `[0, 1]`, with exact dyadic partition of unity
`∑_{k ∈ ℤ} ψ₀(t / 2^k) = 1` for all `t > 0`. -/
def concretePsi0 (t : ℝ) : ℝ :=
  if 0 < t then
    let k₀ : ℤ := ⌊Real.log t / Real.log 2⌋
    psi0BaseBump t / (psi0BaseBump (t / (2 : ℝ) ^ (k₀ - 2)) + psi0BaseBump (t / (2 : ℝ) ^ (k₀ - 1)) +
      psi0BaseBump (t / (2 : ℝ) ^ k₀) + psi0BaseBump (t / (2 : ℝ) ^ (k₀ + 1)))
  else 0

lemma psi0BaseBump_zero_of_not_mem {u : ℝ} (hu : ¬ (1 < u ∧ u < 4)) :
    psi0BaseBump u = 0 := by
  apply psi0BaseBump.zero_of_le_dist
  rw [Real.dist_eq]
  change (3 : ℝ) / 2 ≤ |u - 5 / 2|
  by_cases h1 : u ≤ 1
  · rw [abs_of_nonpos (by linarith)]; linarith
  · have h4 : 4 ≤ u := by
      by_contra hlt; exact hu ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg (by linarith)]; linarith

lemma psi0BaseBump_pos_of_mem {u : ℝ} (h1 : 1 < u) (h4 : u < 4) :
    0 < psi0BaseBump u := by
  apply psi0BaseBump.pos_of_mem_ball
  rw [Metric.mem_ball, Real.dist_eq]
  change |u - 5 / 2| < 3 / 2
  rw [abs_lt]; constructor <;> linarith

lemma concretePsi0_bounds (t : ℝ) : 0 ≤ concretePsi0 t ∧ concretePsi0 t ≤ 1 := by
  unfold concretePsi0
  split_ifs with ht
  · dsimp only
    set k₀ : ℤ := ⌊Real.log t / Real.log 2⌋
    have hnn : ∀ k : ℤ, 0 ≤ psi0BaseBump (t / (2 : ℝ) ^ k) := fun k => psi0BaseBump.nonneg
    have hden_nn : 0 ≤ psi0BaseBump (t / (2 : ℝ) ^ (k₀ - 2)) + psi0BaseBump (t / (2 : ℝ) ^ (k₀ - 1)) +
        psi0BaseBump (t / (2 : ℝ) ^ k₀) + psi0BaseBump (t / (2 : ℝ) ^ (k₀ + 1)) := by
      linarith [hnn (k₀ - 2), hnn (k₀ - 1), hnn k₀, hnn (k₀ + 1)]
    -- Note `t / 2^k₀ ∈ [1, 2)` and `t / 2^(k₀ - 1) ∈ [2, 4) ⊂ (1, 4)`, so denominator is strictly positive!
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk_lo : (k₀ : ℝ) ≤ Real.log t / Real.log 2 := Int.floor_le _
    have hk_hi : Real.log t / Real.log 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2k_pos : ∀ k : ℤ, (0 : ℝ) < (2 : ℝ) ^ k := fun k => zpow_pos (by norm_num) k
    have h2k_le : (2 : ℝ) ^ k₀ ≤ t := by
      have h1 : (k₀ : ℝ) * Real.log 2 ≤ Real.log t := (le_div_iff₀ hlog2).mp hk_lo
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log ht] at h2
      have h3 : Real.exp ((k₀ : ℝ) * Real.log 2) = (2 : ℝ) ^ k₀ := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
      rwa [h3] at h2
    have ht_lt : t < (2 : ℝ) ^ (k₀ + 1) := by
      have h1 : Real.log t < ((k₀ : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hk_hi
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log ht] at h2
      have h3 : Real.exp (((k₀ : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ (k₀ + 1) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : ((k₀ : ℝ) + 1) = ((k₀ + 1 : ℤ) : ℝ) := by push_cast; rfl
        rw [this, Real.rpow_intCast]
      rwa [h3] at h2
    have hmem_km1 : 1 < t / (2 : ℝ) ^ (k₀ - 1) ∧ t / (2 : ℝ) ^ (k₀ - 1) < 4 := by
      have hpow1 : (2 : ℝ) ^ k₀ = 2 * (2 : ℝ) ^ (k₀ - 1) := by
        have : k₀ = (k₀ - 1) + 1 := by omega
        conv_lhs => rw [this, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      have hpow2 : (2 : ℝ) ^ (k₀ + 1) = 4 * (2 : ℝ) ^ (k₀ - 1) := by
        have : k₀ + 1 = (k₀ - 1) + 2 := by omega
        conv_lhs => rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num; ring
      constructor
      · rw [one_lt_div (h2k_pos (k₀ - 1))]; linarith [h2k_pos (k₀ - 1)]
      · rw [div_lt_iff₀ (h2k_pos (k₀ - 1))]; linarith
    have hden_pos : 0 < psi0BaseBump (t / (2 : ℝ) ^ (k₀ - 2)) + psi0BaseBump (t / (2 : ℝ) ^ (k₀ - 1)) +
        psi0BaseBump (t / (2 : ℝ) ^ k₀) + psi0BaseBump (t / (2 : ℝ) ^ (k₀ + 1)) := by
      linarith [psi0BaseBump_pos_of_mem hmem_km1.1 hmem_km1.2, hnn (k₀ - 2), hnn k₀, hnn (k₀ + 1)]
    constructor
    · exact div_nonneg psi0BaseBump.nonneg (le_of_lt hden_pos)
    · rw [div_le_one hden_pos]
      -- If `t ∈ (1, 4)`, then `k₀ ∈ {0, 1}`, so `0 ∈ {k₀ - 2, k₀ - 1, k₀, k₀ + 1}` and `psi0BaseBump t` is one of the 4 terms!
      by_cases ht14 : 1 < t ∧ t < 4
      · have hk0_ge0 : 0 ≤ k₀ := by
          apply Int.floor_nonneg.mpr
          exact div_nonneg (Real.log_nonneg (le_of_lt ht14.1)) (le_of_lt hlog2)
        have hk0_le1 : k₀ ≤ 1 := by
          have hlt2 : Real.log t / Real.log 2 < 2 := by
            rw [div_lt_iff₀ hlog2]
            have h1 : Real.log t < Real.log (2 ^ 2 : ℝ) := Real.log_lt_log ht (by norm_num; linarith)
            rw [Real.log_pow] at h1; norm_num at h1; linarith
          have hlt2' : k₀ < 2 := Int.floor_lt.mpr (by exact_mod_cast hlt2)
          omega
        have hcases : k₀ = 0 ∨ k₀ = 1 := by omega
        rcases hcases with hk0 | hk1
        · have hterm : psi0BaseBump t = psi0BaseBump (t / (2 : ℝ) ^ k₀) := by rw [hk0]; simp
          linarith [hnn (k₀ - 2), hnn (k₀ - 1), hnn (k₀ + 1)]
        · have hterm : psi0BaseBump t = psi0BaseBump (t / (2 : ℝ) ^ (k₀ - 1)) := by rw [hk1]; simp
          linarith [hnn (k₀ - 2), hnn k₀, hnn (k₀ + 1)]
      · rw [psi0BaseBump_zero_of_not_mem ht14]; exact le_of_lt hden_pos
  · norm_num

lemma concretePsi0_eq_zero_of_not_mem {t : ℝ} (ht : ¬ (1 < t ∧ t < 4)) :
    concretePsi0 t = 0 := by
  unfold concretePsi0
  split_ifs with hpos
  · simp [psi0BaseBump_zero_of_not_mem ht]
  · rfl

/-- Smooth compactly supported cutoff `ψ₁ : ℝ → ℝ` (`paper/main.tex` line 129):
`0 ≤ ψ₁(t) ≤ 1`, `ψ₁(t) = 1` for `|t| ≤ 4`, `ψ₁(t) = 0` for `|t| ≥ 5` (`R_ψ₁ = 5`). -/
def psi1Bump : ContDiffBump (0 : ℝ) where
  rIn := (8 : ℝ) / 2
  rOut := (10 : ℝ) / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def concretePsi1 (t : ℝ) : ℝ := psi1Bump t

lemma concretePsi1_bounds (t : ℝ) : 0 ≤ concretePsi1 t ∧ concretePsi1 t ≤ 1 :=
  ⟨psi1Bump.nonneg, psi1Bump.le_one⟩

lemma concretePsi1_abs_le_one (t : ℝ) : |concretePsi1 t| ≤ 1 := by
  rw [abs_of_nonneg (concretePsi1_bounds t).1]; exact (concretePsi1_bounds t).2

lemma concretePsi1_eq_one {t : ℝ} (ht : |t| ≤ 4) : concretePsi1 t = 1 := by
  apply psi1Bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  change |t| ≤ (8 : ℝ) / 2; linarith

lemma concretePsi1_eq_zero {t : ℝ} (ht : 5 < |t|) : concretePsi1 t = 0 := by
  apply psi1Bump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  change (10 : ℝ) / 2 ≤ |t|; linarith

/-- `concretePsi1` lifted to a genuine Schwartz function `𝓢(ℝ, ℂ)`. -/
def concretePsi1Schwartz : 𝓢(ℝ, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun t : ℝ => (concretePsi1 t : ℂ))
    (psi1Bump.hasCompactSupport.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp psi1Bump.contDiff)

/-- Exact Schwartz Fourier transform `ψ₁_hat = 𝓕 (concretePsi1Schwartz) : 𝓢(ℝ, ℂ)`. -/
def concretePsi1HatSchwartz : 𝓢(ℝ, ℂ) := 𝓕 concretePsi1Schwartz

/-- Underlying function `ψ₁_hat : ℝ → ℂ`. -/
def concretePsi1Hat (v : ℝ) : ℂ := concretePsi1HatSchwartz v

lemma concretePsi1Hat_integrable : Integrable concretePsi1Hat volume :=
  concretePsi1HatSchwartz.integrable

/-- Exact Fourier inversion formula `(concretePsi1 t : ℂ) = ∫ v, concretePsi1Hat v * eC (v * t)`. -/
theorem concretePsi1_fourier_inversion (t : ℝ) :
    ((concretePsi1 t : ℝ) : ℂ) = ∫ v : ℝ, concretePsi1Hat v * eC (v * t) := by
  have hinv : (𝓕⁻ (𝓕 (concretePsi1Schwartz : ℝ → ℂ))) t = (concretePsi1Schwartz : ℝ → ℂ) t :=
    congrFun (concretePsi1Schwartz.continuous.fourierInv_fourier_eq
      concretePsi1Schwartz.integrable concretePsi1HatSchwartz.integrable) t
  have hlhs : (𝓕⁻ (𝓕 (concretePsi1Schwartz : ℝ → ℂ))) t =
      ∫ v : ℝ, concretePsi1Hat v * eC (v * t) := by
    rw [Real.fourierInv_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      concretePsi1Hat, concretePsi1HatSchwartz, SchwartzMap.fourier_coe, eC]
    rw [mul_comm]
    congr 2
    have hinner : inner ℝ v t = t * v := rfl
    rw [hinner]
    push_cast; ring
  have hrhs : (concretePsi1Schwartz : ℝ → ℂ) t = ((concretePsi1 t : ℝ) : ℂ) := rfl
  rw [← hrhs, ← hlhs]
  exact hinv.symm

/-- Tail integral of `1 / v^2` over `{v : ℝ | M < |v|}` is `2 / M`. -/
lemma lintegral_inv_sq_tail {M : ℝ} (hM : 0 < M) :
    ∫ v in {v : ℝ | M < |v|}, (1 : ℝ) / v ^ 2 ≤ 2 / M := by
  have hsplit : {v : ℝ | M < |v|} = Set.Ioi M ∪ Set.Iio (-M) := by
    ext v; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor <;> (intro h; rcases h with h | h <;> [left; right] <;> linarith)
  have hdisj : Disjoint (Set.Ioi M) (Set.Iio (-M)) :=
    Set.disjoint_left.mpr (fun _ h1 h2 => by linarith [Set.mem_Ioi.mp h1, Set.mem_Iio.mp h2])
  have hint_pos : IntegrableOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (Set.Ioi M) volume := by
    have h := integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (c := M) (by norm_num) hM
    refine h.congr_fun (fun v hv => ?_) measurableSet_Ioi
    have hv0 : 0 < v := lt_trans hM hv
    rw [one_div, ← Real.rpow_natCast v 2, ← Real.rpow_neg (le_of_lt hv0)]; norm_num
  have hint_neg : IntegrableOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (Set.Iio (-M)) volume := by
    have hcomp : IntegrableOn (fun v : ℝ => (1 : ℝ) / (-v) ^ 2) (-Set.Ioi M) volume := hint_pos.comp_neg
    rw [Set.neg_Ioi] at hcomp
    refine hcomp.congr_fun (fun v _ => by simp) measurableSet_Iio
  have hval_pos : ∫ v in Set.Ioi M, (1 : ℝ) / v ^ 2 = 1 / M := by
    have heq : Set.EqOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (fun v : ℝ => v ^ (-(2 : ℝ))) (Set.Ioi M) := by
      intro v hv
      have hv0 : 0 < v := lt_trans hM hv
      dsimp only
      rw [one_div, ← Real.rpow_natCast v 2, ← Real.rpow_neg (le_of_lt hv0)]; norm_num
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_rpow_of_lt (by norm_num) hM]
    rw [show (-(2 : ℝ) + 1) = -1 by norm_num, Real.rpow_neg_one]
    field_simp [ne_of_gt hM]
  have hval_neg : ∫ v in Set.Iio (-M), (1 : ℝ) / v ^ 2 = 1 / M := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio, ← MeasureTheory.integral_neg_eq_self]
    have hcongr : (fun v : ℝ => (Set.Iio (-M)).indicator (fun x => (1 : ℝ) / x ^ 2) (-v)) =
        (Set.Ioi M).indicator (fun x => (1 : ℝ) / x ^ 2) := by
      funext v; simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi, neg_sq]
      by_cases hv : M < v
      · rw [if_pos (by linarith), if_pos hv]
      · rw [if_neg (by linarith), if_neg hv]
    rw [hcongr, MeasureTheory.integral_indicator measurableSet_Ioi]
    exact hval_pos
  rw [hsplit, setIntegral_union hdisj measurableSet_Iio hint_pos hint_neg, hval_pos, hval_neg]
  ring_nf; exact le_rfl

/-- Existence of dyad-independent constants `C_hat ≥ 1, C_tail ≥ 1` giving the `L¹` and
`L^(-7)` tail bounds for `concretePsi1Hat` for every `L ≥ 2`. -/
theorem concretePsi1Hat_bounds :
    ∃ C_hat C_tail : ℝ, 1 ≤ C_hat ∧ 1 ≤ C_tail ∧
      ∀ L : ℝ, 2 ≤ L →
        (∫ v in {v : ℝ | |v| ≤ L ^ (7 : ℝ) / 2}, ‖concretePsi1Hat v‖ ≤ C_hat) ∧
        (∫ v in {v : ℝ | L ^ (7 : ℝ) / 2 < |v|}, ‖concretePsi1Hat v‖ ≤ C_tail * L ^ (-(7 : ℝ))) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := concretePsi1HatSchwartz.decay 2 0
  let C_hat : ℝ := max 1 (∫ v : ℝ, ‖concretePsi1Hat v‖)
  let C_tail : ℝ := max 1 (4 * C₂)
  refine ⟨C_hat, C_tail, le_max_left _ _, le_max_left _ _, ?_⟩
  intro L hL
  have hL_pos : 0 < L := by linarith
  have hM_pos : 0 < L ^ (7 : ℝ) / 2 := by positivity
  constructor
  · calc
      ∫ v in {v : ℝ | |v| ≤ L ^ (7 : ℝ) / 2}, ‖concretePsi1Hat v‖
          ≤ ∫ v : ℝ, ‖concretePsi1Hat v‖ :=
            setIntegral_le_integral concretePsi1Hat_integrable.norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      _ ≤ C_hat := le_max_right _ _
  · have hmeas : MeasurableSet {v : ℝ | L ^ (7 : ℝ) / 2 < |v|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hpt : ∀ v ∈ {v : ℝ | L ^ (7 : ℝ) / 2 < |v|},
        ‖concretePsi1Hat v‖ ≤ C₂ * ((1 : ℝ) / v ^ 2) := by
      intro v hv
      have hv_ne : v ≠ 0 := by
        intro h0; subst h0; simp only [Set.mem_setOf_eq, abs_zero] at hv; linarith
      have hdec := hC₂ v
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at hdec
      have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv_ne
      calc
        ‖concretePsi1Hat v‖ = (v ^ 2 * ‖concretePsi1Hat v‖) / v ^ 2 := by field_simp [ne_of_gt hv2_pos]
        _ ≤ C₂ / v ^ 2 := div_le_div_of_nonneg_right hdec (le_of_lt hv2_pos)
        _ = C₂ * (1 / v ^ 2) := by ring
    have hint_rhs : IntegrableOn (fun v : ℝ => C₂ * ((1 : ℝ) / v ^ 2)) {v : ℝ | L ^ (7 : ℝ) / 2 < |v|} volume := by
      have hsplit : {v : ℝ | L ^ (7 : ℝ) / 2 < |v|} = Set.Ioi (L ^ (7 : ℝ) / 2) ∪ Set.Iio (-(L ^ (7 : ℝ) / 2)) := by
        ext v; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
        constructor <;> (intro h; rcases h with h | h <;> [left; right] <;> linarith)
      rw [hsplit]
      have hint_pos : IntegrableOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (Set.Ioi (L ^ (7 : ℝ) / 2)) volume := by
        have h := integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (c := L ^ (7 : ℝ) / 2) (by norm_num) hM_pos
        refine h.congr_fun (fun v hv => ?_) measurableSet_Ioi
        have hv0 : 0 < v := lt_trans hM_pos hv
        rw [one_div, ← Real.rpow_natCast v 2, ← Real.rpow_neg (le_of_lt hv0)]; norm_num
      have hint_neg : IntegrableOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (Set.Iio (-(L ^ (7 : ℝ) / 2))) volume := by
        have hcomp : IntegrableOn (fun v : ℝ => (1 : ℝ) / (-v) ^ 2) (-Set.Ioi (L ^ (7 : ℝ) / 2)) volume := hint_pos.comp_neg
        rw [Set.neg_Ioi] at hcomp
        exact hcomp.congr_fun (fun _ _ => by simp) measurableSet_Iio
      exact (hint_pos.union hint_neg).const_mul C₂
    have hle := setIntegral_mono_on concretePsi1Hat_integrable.norm.integrableOn hint_rhs hmeas hpt
    rw [integral_const_mul] at hle
    calc
      ∫ v in {v : ℝ | L ^ (7 : ℝ) / 2 < |v|}, ‖concretePsi1Hat v‖
          ≤ C₂ * (2 / (L ^ (7 : ℝ) / 2)) :=
            hle.trans (mul_le_mul_of_nonneg_left (lintegral_inv_sq_tail hM_pos) (le_of_lt hC₂_pos))
      _ = (4 * C₂) * L ^ (-(7 : ℝ)) := by
            rw [Real.rpow_neg (le_of_lt hL_pos)]; field_simp [ne_of_gt (Real.rpow_pos_of_pos hL_pos (7 : ℝ))]; ring
      _ ≤ C_tail * L ^ (-(7 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt hL_pos) _)

end SmoothCutoffs

/-! ## Section 3: Symmetric Major/Minor Arcs & Real Signed Arc Kernel (`paper/main.tex` line 133) -/

section MajorMinorArcs

/-- Exact symmetric major-arc set on `[0, 1]` at `A₀ = 7` (`paper/main.tex` line 133):
union of all intervals `|φ - c/d| ≤ 2 L^7 / Y` over `1 ≤ d ≤ ⌊L^7⌋` and `0 ≤ c ≤ d`, intersected
with `[0, 1]`. -/
def concreteMajorArc (L Y : ℝ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 ∩
    ⋃ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊,
      ⋃ c ∈ Finset.Icc 0 d,
        Set.Icc ((c : ℝ) / (d : ℝ) - 2 * L ^ (7 : ℝ) / Y) ((c : ℝ) / (d : ℝ) + 2 * L ^ (7 : ℝ) / Y)

/-- Exact minor-arc complement `S_minor = [0, 1] \ concreteMajorArc L Y`. -/
def concreteMinorArc (L Y : ℝ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 \ concreteMajorArc L Y

lemma concreteMajorArc_measurableSet (L Y : ℝ) : MeasurableSet (concreteMajorArc L Y) := by
  unfold concreteMajorArc
  exact measurableSet_Icc.inter
    (Finset.measurableSet_biUnion _ (fun _ _ =>
      Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc)))

lemma concreteMinorArc_measurableSet (L Y : ℝ) : MeasurableSet (concreteMinorArc L Y) :=
  measurableSet_Icc.diff (concreteMajorArc_measurableSet L Y)

lemma concreteMinorArc_subset (L Y : ℝ) : concreteMinorArc L Y ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.diff_subset

/-- Exact reflection symmetry `1 - φ ∈ concreteMajorArc L Y ↔ φ ∈ concreteMajorArc L Y`. -/
lemma concreteMajorArc_symm (L Y φ : ℝ) :
    1 - φ ∈ concreteMajorArc L Y ↔ φ ∈ concreteMajorArc L Y := by
  have haux : ∀ ψ, ψ ∈ concreteMajorArc L Y → 1 - ψ ∈ concreteMajorArc L Y := by
    intro ψ hψ
    rcases hψ with ⟨⟨h0, h1⟩, hU⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [Set.mem_iUnion₂] at hU ⊢
    rcases hU with ⟨d, hd, hU2⟩
    rw [Set.mem_iUnion₂] at hU2
    rcases hU2 with ⟨c, hc, hlo, hhi⟩
    refine ⟨d, hd, ?_⟩
    rw [Set.mem_iUnion₂]
    have hcd : c ≤ d := (Finset.mem_Icc.mp hc).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by have := (Finset.mem_Icc.mp hd).1; omega)
    refine ⟨d - c, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le d c⟩, ?_⟩
    have hfrac : ((d - c : ℕ) : ℝ) / (d : ℝ) = 1 - (c : ℝ) / (d : ℝ) := by
      rw [Nat.cast_sub hcd, sub_div, div_self (ne_of_gt hd_pos)]
    rw [hfrac]
    exact ⟨by linarith, by linarith⟩
  exact ⟨fun h => by simpa using haux (1 - φ) h, haux φ⟩

/-- Exact Diophantine separation on `concreteMinorArc L Y` for ALL `1 ≤ d ≤ L^7` and ALL `c : ℤ`
whenever `2 * L^14 < Y` (`paper/main.tex` line 656). -/
theorem concreteMinorArc_diophantine {L Y : ℝ} (hL : 1 ≤ L) (hY : 2 * L ^ (14 : ℝ) < Y)
    {φ : ℝ} (hφ : φ ∈ concreteMinorArc L Y) {d : ℕ} {c : ℤ}
    (hd1 : 1 ≤ d) (hdL : (d : ℝ) ≤ L ^ (7 : ℝ)) :
    2 * L ^ (7 : ℝ) / Y < |φ - (c : ℝ) / (d : ℝ)| := by
  have hL_pos : 0 < L := by linarith
  have hY_pos : 0 < Y := lt_trans (by positivity) hY
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  rcases hφ with ⟨⟨hφ0, hφ1⟩, hnot⟩
  by_cases hc0 : c < 0
  · have hc_le : (c : ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
    have hsep1 : (1 : ℝ) / (d : ℝ) ≤ |φ - (c : ℝ) / (d : ℝ)| := by
      have hcd_neg : (c : ℝ) / (d : ℝ) ≤ -(1 / (d : ℝ)) := by
        have := div_le_div_of_nonneg_right hc_le (le_of_lt hd_pos)
        rw [neg_div] at this; exact this
      have hpos : 0 ≤ φ - (c : ℝ) / (d : ℝ) := by linarith [div_pos zero_lt_one hd_pos]
      rw [abs_of_nonneg hpos]; linarith
    have hsep2 : 2 * L ^ (7 : ℝ) / Y < 1 / (d : ℝ) := by
      rw [div_lt_div_iff₀ hY_pos hd_pos]
      have hmul : 2 * L ^ (7 : ℝ) * (d : ℝ) ≤ 2 * L ^ (14 : ℝ) := by
        have hpow : L ^ (7 : ℝ) * L ^ (7 : ℝ) = L ^ (14 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
        calc
          2 * L ^ (7 : ℝ) * (d : ℝ) ≤ 2 * L ^ (7 : ℝ) * L ^ (7 : ℝ) :=
            mul_le_mul_of_nonneg_left hdL (by positivity)
          _ = 2 * (L ^ (7 : ℝ) * L ^ (7 : ℝ)) := by ring
          _ = 2 * L ^ (14 : ℝ) := by rw [hpow]
      linarith
    exact lt_of_lt_of_le hsep2 hsep1
  · by_cases hcd : (d : ℤ) < c
    · have hc_ge : (d : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast (show (d : ℤ) + 1 ≤ c by omega)
      have hsep1 : (1 : ℝ) / (d : ℝ) ≤ |φ - (c : ℝ) / (d : ℝ)| := by
        have hcd_ge : 1 + 1 / (d : ℝ) ≤ (c : ℝ) / (d : ℝ) := by
          have := div_le_div_of_nonneg_right hc_ge (le_of_lt hd_pos)
          rw [add_div, div_self (ne_of_gt hd_pos)] at this; exact this
        have hneg : φ - (c : ℝ) / (d : ℝ) ≤ 0 := by linarith [div_pos zero_lt_one hd_pos]
        rw [abs_of_nonpos hneg]; linarith
      have hsep2 : 2 * L ^ (7 : ℝ) / Y < 1 / (d : ℝ) := by
        rw [div_lt_div_iff₀ hY_pos hd_pos]
        have hpow : L ^ (7 : ℝ) * L ^ (7 : ℝ) = L ^ (14 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
        have hmul : 2 * L ^ (7 : ℝ) * (d : ℝ) ≤ 2 * L ^ (14 : ℝ) := by
          calc
            2 * L ^ (7 : ℝ) * (d : ℝ) ≤ 2 * L ^ (7 : ℝ) * L ^ (7 : ℝ) :=
              mul_le_mul_of_nonneg_left hdL (by positivity)
            _ = 2 * (L ^ (7 : ℝ) * L ^ (7 : ℝ)) := by ring
            _ = 2 * L ^ (14 : ℝ) := by rw [hpow]
        linarith
      exact lt_of_lt_of_le hsep2 hsep1
    · push Not at hc0 hcd
      by_contra hle
      push Not at hle
      apply hnot
      refine ⟨⟨hφ0, hφ1⟩, ?_⟩
      rw [Set.mem_iUnion₂]
      refine ⟨d, Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdL⟩, ?_⟩
      rw [Set.mem_iUnion₂]
      refine ⟨c.toNat, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
      have hcast : (c.toNat : ℝ) = (c : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hc0
      rw [hcast]
      rw [abs_le] at hle
      exact ⟨by linarith, by linarith⟩

/-- Lebesgue measure bound `volume (concreteMajorArc L Y) ≤ 8 L^21 / Y` for `L ≥ 1, Y > 0`. -/
lemma volume_concreteMajorArc_le {L Y : ℝ} (hL : 1 ≤ L) (hY : 0 < Y) :
    volume (concreteMajorArc L Y) ≤ ENNReal.ofReal (8 * L ^ (21 : ℝ) / Y) := by
  have hL_pos : 0 < L := by linarith
  have hsub : concreteMajorArc L Y ⊆
      ⋃ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊,
        ⋃ c ∈ Finset.Icc 0 d,
          Set.Icc ((c : ℝ) / (d : ℝ) - 2 * L ^ (7 : ℝ) / Y) ((c : ℝ) / (d : ℝ) + 2 * L ^ (7 : ℝ) / Y) :=
    Set.inter_subset_right
  have h1 : volume (concreteMajorArc L Y) ≤
      ∑ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊,
        ∑ c ∈ Finset.Icc 0 d, ENNReal.ofReal (4 * L ^ (7 : ℝ) / Y) := by
    calc
      volume (concreteMajorArc L Y)
          ≤ volume (⋃ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊,
              ⋃ c ∈ Finset.Icc 0 d,
                Set.Icc ((c : ℝ) / (d : ℝ) - 2 * L ^ (7 : ℝ) / Y)
                  ((c : ℝ) / (d : ℝ) + 2 * L ^ (7 : ℝ) / Y)) := measure_mono hsub
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊,
            volume (⋃ c ∈ Finset.Icc 0 d,
              Set.Icc ((c : ℝ) / (d : ℝ) - 2 * L ^ (7 : ℝ) / Y)
                ((c : ℝ) / (d : ℝ) + 2 * L ^ (7 : ℝ) / Y)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊,
            ∑ c ∈ Finset.Icc 0 d,
              volume (Set.Icc ((c : ℝ) / (d : ℝ) - 2 * L ^ (7 : ℝ) / Y)
                ((c : ℝ) / (d : ℝ) + 2 * L ^ (7 : ℝ) / Y)) :=
            Finset.sum_le_sum (fun _ _ => measure_biUnion_finset_le _ _)
      _ = ∑ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊,
            ∑ _c ∈ Finset.Icc 0 d, ENNReal.ofReal (4 * L ^ (7 : ℝ) / Y) := by
            refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun c _ => ?_))
            rw [Real.volume_Icc]; congr 1; ring
  have hcount :
      (∑ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊, (d + 1 : ℕ) : ℝ) ≤ 2 * L ^ (14 : ℝ) := by
    have hfl : (⌊L ^ (7 : ℝ)⌋₊ : ℝ) ≤ L ^ (7 : ℝ) := Nat.floor_le (by positivity)
    have hterm : ∀ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊, ((d + 1 : ℕ) : ℝ) ≤ 2 * L ^ (7 : ℝ) := by
      intro d hd
      have hd_le : (d : ℝ) ≤ L ^ (7 : ℝ) :=
        (by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ ⌊L ^ (7 : ℝ)⌋₊).trans hfl
      have h1L : (1 : ℝ) ≤ L ^ (7 : ℝ) := Real.one_le_rpow hL (by norm_num)
      push_cast; linarith
    have hpow : L ^ (7 : ℝ) * L ^ (7 : ℝ) = L ^ (14 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
    calc
      (∑ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊, ((d + 1 : ℕ) : ℝ))
          ≤ ∑ _d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊, (2 * L ^ (7 : ℝ)) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊).card : ℝ) * (2 * L ^ (7 : ℝ)) := by simp
      _ ≤ L ^ (7 : ℝ) * (2 * L ^ (7 : ℝ)) := by
            have hcard : ((Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊).card : ℝ) ≤ L ^ (7 : ℝ) := by
              rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]; exact hfl
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * L ^ (14 : ℝ) := by rw [← hpow]; ring
  calc
    volume (concreteMajorArc L Y)
        ≤ ∑ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊,
            ((d + 1 : ℕ) : ENNReal) * ENNReal.ofReal (4 * L ^ (7 : ℝ) / Y) := by
          refine h1.trans (le_of_eq ?_)
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
    _ = ((∑ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊, (d + 1 : ℕ) : ℕ) : ENNReal) *
          ENNReal.ofReal (4 * L ^ (7 : ℝ) / Y) := by
          rw [← Finset.sum_mul]; push_cast; rfl
    _ = ENNReal.ofReal (((∑ d ∈ Finset.Icc 1 ⌊L ^ (7 : ℝ)⌋₊, ((d + 1 : ℕ) : ℝ))) * (4 * L ^ (7 : ℝ) / Y)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; push_cast; rfl
    _ ≤ ENNReal.ofReal ((2 * L ^ (14 : ℝ)) * (4 * L ^ (7 : ℝ) / Y)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcount (by positivity))
    _ = ENNReal.ofReal (8 * L ^ (21 : ℝ) / Y) := by
          congr 1
          have hpow : L ^ (14 : ℝ) * L ^ (7 : ℝ) = L ^ (21 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
          rw [← hpow]; ring

/-- Real-valued major-arc kernel `K_maj(n) = Re ∫_{M_arc} e(φ n) dφ`. -/
def concreteKmaj (L Y : ℝ) (n : ℤ) : ℝ :=
  (∫ φ in concreteMajorArc L Y, eC (φ * (n : ℝ))).re

/-- Real-valued signed minor-arc kernel `K_arc(n) = 1_{n=0} - K_maj(n)`. -/
def concreteKarc (L Y : ℝ) (n : ℤ) : ℝ :=
  (if n = 0 then (1 : ℝ) else 0) - concreteKmaj L Y n

/-- Reflection symmetry implies `∫_{M_arc} e(φ n) dφ` is purely real (`paper/main.tex` line 135). -/
lemma integral_eC_concreteMajorArc_eq_real (L Y : ℝ) (n : ℤ) :
    (∫ φ in concreteMajorArc L Y, eC (φ * (n : ℝ))) = ((concreteKmaj L Y n : ℝ) : ℂ) := by
  have hI_conj : starRingEnd ℂ (∫ φ in concreteMajorArc L Y, eC (φ * (n : ℝ))) =
      ∫ φ in concreteMajorArc L Y, eC (φ * (n : ℝ)) := by
    have hconj_int : starRingEnd ℂ (∫ φ in concreteMajorArc L Y, eC (φ * (n : ℝ))) =
        ∫ φ in concreteMajorArc L Y, starRingEnd ℂ (eC (φ * (n : ℝ))) :=
      (integral_conj (f := fun φ : ℝ => eC (φ * (n : ℝ))) (μ := volume.restrict (concreteMajorArc L Y))).symm
    rw [hconj_int]
    -- Change variables `φ ↦ 1 - φ` (`integral_sub_left_eq_self` on `ℝ`, preserving `concreteMajorArc L Y`).
    have hsub : ∫ φ in concreteMajorArc L Y, starRingEnd ℂ (eC (φ * (n : ℝ))) =
        ∫ φ in concreteMajorArc L Y, starRingEnd ℂ (eC ((1 - φ) * (n : ℝ))) := by
      rw [← MeasureTheory.integral_indicator (concreteMajorArc_measurableSet L Y),
          ← MeasureTheory.integral_indicator (concreteMajorArc_measurableSet L Y)]
      rw [← MeasureTheory.integral_sub_left_eq_self
        (f := (concreteMajorArc L Y).indicator (fun φ : ℝ => starRingEnd ℂ (eC (φ * (n : ℝ))))) volume (1 : ℝ)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun φ => ?_))
      dsimp only
      by_cases h : φ ∈ concreteMajorArc L Y
      · rw [Set.indicator_of_mem ((concreteMajorArc_symm L Y φ).mpr h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (mt (concreteMajorArc_symm L Y φ).mp h), Set.indicator_of_notMem h]
    rw [hsub]
    refine MeasureTheory.setIntegral_congr_fun (concreteMajorArc_measurableSet L Y) (fun φ _ => ?_)
    -- `conj (eC ((1 - φ) * n)) = eC (-(1 - φ) * n) = eC (-n) * eC (φ * n) = eC (φ * n)`.
    unfold eC
    rw [← Complex.exp_conj]
    have harg : (starRingEnd ℂ) (2 * ↑π * Complex.I * ↑((1 - φ) * ↑n)) =
        2 * ↑π * Complex.I * ↑(φ * ↑n) + (-(n : ℤ) : ℤ) * (2 * ↑π * Complex.I) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact (Complex.conj_eq_iff_re.mp hI_conj).symm

/-- Exact integral of `eC (φ * n)` over `[0, 1]` equals `1_{n = 0}`. -/
lemma integral_eC_Icc_zero_one (n : ℤ) :
    (∫ φ in Set.Icc (0 : ℝ) 1, eC (φ * (n : ℝ))) = if n = 0 then (1 : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hn : n = 0
  · subst hn; simp [eC]
  · rw [if_neg hn]
    let c : ℂ := 2 * ↑π * Complex.I * (n : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Int.cast_ne_zero.mpr hn)
    have hftc : ∫ φ in (0 : ℝ)..1, Complex.exp (c * (φ : ℂ)) =
        (Complex.exp (c * (1 : ℂ)) - Complex.exp (c * (0 : ℂ))) / c := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (x : ℂ)) * c) x :=
          h1.cexp
        simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
      have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume 0 1 :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]; simp
    have heq : (fun φ : ℝ => eC (φ * (n : ℝ))) = (fun φ : ℝ => Complex.exp (c * (φ : ℂ))) := by
      funext φ; unfold eC; dsimp only [c]; congr 1; push_cast; ring
    rw [heq, hftc]
    have h1 : Complex.exp (c * (1 : ℂ)) = 1 := by
      dsimp only [c]; rw [mul_one]
      have : 2 * ↑π * Complex.I * (n : ℂ) = (n : ℤ) * (2 * ↑π * Complex.I) := by ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1]; simp

/-- Exact minor-arc integral identity:
`((concreteKarc L Y n : ℝ) : ℂ) = ∫ φ in concreteMinorArc L Y, eC (φ * n)`. -/
theorem concreteKarc_eq_integral_minorArc (L Y : ℝ) (n : ℤ) :
    ((concreteKarc L Y n : ℝ) : ℂ) = ∫ φ in concreteMinorArc L Y, eC (φ * (n : ℝ)) := by
  have hcont : Continuous (fun φ : ℝ => eC (φ * (n : ℝ))) := by
    unfold eC
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  have hint_Icc : IntegrableOn (fun φ : ℝ => eC (φ * (n : ℝ))) (Set.Icc (0 : ℝ) 1) volume :=
    hcont.integrableOn_Icc
  have hsub : concreteMajorArc L Y ⊆ Set.Icc (0 : ℝ) 1 := Set.inter_subset_left
  have hunion : Set.Icc (0 : ℝ) 1 = concreteMajorArc L Y ∪ concreteMinorArc L Y :=
    (Set.union_diff_cancel hsub).symm
  have hdisj : Disjoint (concreteMajorArc L Y) (concreteMinorArc L Y) := disjoint_sdiff_self_right
  have hsplit := MeasureTheory.setIntegral_union hdisj (concreteMinorArc_measurableSet L Y)
    (hint_Icc.mono_set hsub) (hint_Icc.mono_set Set.diff_subset)
  rw [← hunion, integral_eC_Icc_zero_one, integral_eC_concreteMajorArc_eq_real] at hsplit
  unfold concreteKarc
  push_cast
  have hite : (if n = 0 then (1 : ℂ) else 0) = ((if n = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    split_ifs <;> simp
  rw [hite] at hsplit
  linear_combination hsplit

/-- Uniform major-arc kernel bound `|concreteKmaj L Y n| ≤ 8 * L^21 / Y` (`C_arc = 8`). -/
theorem concreteKmaj_abs_le {L Y : ℝ} (hL : 1 ≤ L) (hY : 0 < Y) (n : ℤ) :
    |concreteKmaj L Y n| ≤ 8 * L ^ (21 : ℝ) / Y := by
  have hre : |concreteKmaj L Y n| ≤ ‖∫ φ in concreteMajorArc L Y, eC (φ * (n : ℝ))‖ :=
    Complex.abs_re_le_norm _
  have hnorm1 : ∀ φ : ℝ, ‖eC (φ * (n : ℝ))‖ = 1 := by
    intro φ; unfold eC
    have harg : (2 * ↑π * Complex.I * ↑(φ * ↑n) : ℂ) = ((2 * π * (φ * (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hfin : volume (concreteMajorArc L Y) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have hint_bd : ‖∫ φ in concreteMajorArc L Y, eC (φ * (n : ℝ))‖ ≤ (volume (concreteMajorArc L Y)).toReal := by
    calc
      ‖∫ φ in concreteMajorArc L Y, eC (φ * (n : ℝ))‖
          ≤ ∫ φ in concreteMajorArc L Y, ‖eC (φ * (n : ℝ))‖ := norm_integral_le_integral_norm _
      _ = ∫ _φ in concreteMajorArc L Y, (1 : ℝ) :=
            MeasureTheory.setIntegral_congr_fun (concreteMajorArc_measurableSet L Y) (fun φ _ => hnorm1 φ)
      _ = (volume (concreteMajorArc L Y)).toReal := by simp [Measure.real]
  have hvol := volume_concreteMajorArc_le hL hY
  have htoReal : (volume (concreteMajorArc L Y)).toReal ≤ 8 * L ^ (21 : ℝ) / Y := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  exact hre.trans (hint_bd.trans htoReal)

end MajorMinorArcs

end ConcreteOmega27AnalyticIngredients

#print axioms ConcreteOmega27AnalyticIngredients.mertens_first_nat
#print axioms ConcreteOmega27AnalyticIngredients.mertens_second_dyadic
#print axioms ConcreteOmega27AnalyticIngredients.omega27Band_mertens_threshold
#print axioms ConcreteOmega27AnalyticIngredients.concretePsi0_bounds
#print axioms ConcreteOmega27AnalyticIngredients.concretePsi1_fourier_inversion
#print axioms ConcreteOmega27AnalyticIngredients.concretePsi1Hat_bounds
#print axioms ConcreteOmega27AnalyticIngredients.concreteMinorArc_diophantine
#print axioms ConcreteOmega27AnalyticIngredients.concreteKarc_eq_integral_minorArc
#print axioms ConcreteOmega27AnalyticIngredients.concreteKmaj_abs_le
