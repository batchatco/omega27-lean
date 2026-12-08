import KloostermanFourthMoment
import RootCountAndLineEquidist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Concrete Fixed-`u` Rectangle Discrepancy on `R_u` (Lemma 3.1, Step 1)

This file closes the gap between `KloostermanFourthMoment.lean` and
`RootCountAndLineEquidist.lean` to prove the completely concrete, unconditional
fixed-`u` torus-rectangle discrepancy bound of Lemma 3.1 (`paper/main.tex`,
lines 432–443):

  `‖#{(c, v) ∈ R_u : P₁(c / (u S)) ∧ P₂(v / (u S))} - |R_u| · |I₁| · |I₂|‖`
    `≤ C₀ · u^(7/8) · S² · gcd(u, |H|)^(1/4)`,

with an absolute constant `C₀ > 0` independent of `u, S, H, G₀` and the interval
endpoints. No abstract majorant/minorant or exponential-sum hypotheses remain.

## Main Components

1. **Concrete Exponential-Sum Bound on `R_u`** (`exp_sum_Ru_bound_concrete`,
   `exp_sum_Ru_power_bound`):
   Combines `RootCountAndLineEquidist.exp_sum_Ru_le_kloosterman_avg`,
   `KloostermanFourthMoment.kloosterman_three_fourths_bound`,
   `KloostermanFourthMoment.lemma31_gcd_freq_bound`, and the elementary divisor
   bound `τ(n) ≤ C(ε) · n^ε` (`divisor_card_le_C_rpow`) to bound the actual
   exponential sum over `localRoots` for `0 < max(|m|, |n|) ≤ T ≤ u^(1/5)`.

2. **Explicit 1D Jackson Kernel & Finite Trigonometric Majorant/Minorant**
   (`fejerKernel`, `jacksonKernel`, `jackson_tail_bound`, `trig_majorant_minorant_1d`):
   Constructs finite trigonometric polynomials `F⁺, F⁻` of degree `≤ 2L` via the
   squared Fejér (Jackson) kernel `J_L = K_L² / c_L` (no smooth bump functions
   and no infinite Fourier series) with mean error `≤ 3 L^(-3/4)` and Fourier
   coefficients `O(1 / max(1, |m|))`.

3. **Unconditional 2D Finite-Frequency Erdős–Turán–Koksma Inequality**
   (`torus_rect_discrepancy_2d_ETK`):
   Uses the 3-term 2D minorant identity `f₁⁻ f₂⁺ + f₁⁺ f₂⁻ - f₁⁺ f₂⁺ ≤ 1_{I₁} 1_{I₂} ≤ f₁⁺ f₂⁺`
   (which holds even when `fᵢ⁻` takes small negative values) to bound the 2D torus
   rectangle discrepancy purely in terms of finite exponential sums on `[-2L, 2L]²`.

4. **Fixed-`u` Concrete Rectangle Discrepancy on `R_u`** (`fixed_u_rect_discrepancy_Ru`,
   `fixed_u_unit_box_discrepancy_Ru`):
   Sets `L = ⌊⌊u^(1/5)⌋ / 2⌋` for `u ≥ 6⁵` (and uses the trivial bound for `u < 6⁵`),
   balancing the truncation error `O(u^(17/20))` and frequency sum
   `O(u^(17/20) log²(2u) S² h^(1/4))` cleanly inside `O(u^(7/8) S² h^(1/4))`.
-/

noncomputable section

open scoped BigOperators
open Real Complex MeasureTheory

namespace FixedURectangleDiscrepancy

open RootCountAndLineEquidist

/-!
## Section 1: Concrete Exponential-Sum Bound on `R_u`
-/

/-- `gcd(|u * d₀ - H|, u) = gcd(u, |H|)`. -/
lemma gcd_xi_u_eq (u : ℕ) (d₀ H : ℤ) :
    Nat.gcd ((u : ℤ) * d₀ - H).natAbs u = Nat.gcd u H.natAbs := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
    have hd_u : ((Nat.gcd ((u : ℤ) * d₀ - H).natAbs u : ℕ) : ℤ) ∣ (u : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hd_xi : ((Nat.gcd ((u : ℤ) * d₀ - H).natAbs u : ℕ) : ℤ) ∣ ((u : ℤ) * d₀ - H) :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd_H : ((Nat.gcd ((u : ℤ) * d₀ - H).natAbs u : ℕ) : ℤ) ∣ H := by
      have hsub := dvd_sub (dvd_mul_of_dvd_left hd_u d₀) hd_xi
      simpa using hsub
    exact Int.natCast_dvd.mp hd_H
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left _ _)
    have hd_u : ((Nat.gcd u H.natAbs : ℕ) : ℤ) ∣ (u : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hd_H : ((Nat.gcd u H.natAbs : ℕ) : ℤ) ∣ H :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd.mp (dvd_sub (dvd_mul_of_dvd_left hd_u d₀) hd_H)

/-- For squarefree `S` with `g = gcd(u, S)`, `b = S / g`, `t = u * g`, there exists `γ : ℤ`
satisfying both `γ * b ≡ 1 [ZMOD t]` and `Nat.Coprime γ.natAbs t`. -/
lemma exists_gamma_inv_mod_ug {u S : ℕ} [NeZero u] [NeZero S] (hS_sqf : Squarefree S) :
    let g := Nat.gcd u S
    let b := S / g
    let t := u * g
    ∃ γ : ℤ, γ * (b : ℤ) ≡ 1 [ZMOD (t : ℤ)] ∧ Nat.Coprime γ.natAbs t := by
  intro g b t
  have hg_dvd_S : g ∣ S := Nat.gcd_dvd_right u S
  have hgb_eq : g * b = S := Nat.mul_div_cancel' hg_dvd_S
  have hcop_gb : Nat.Coprime g b := by
    have hsq : Squarefree (g * b) := hgb_eq ▸ hS_sqf
    exact (Nat.squarefree_mul_iff.mp hsq).1
  have hcop_bu : Nat.Coprime b u := by
    by_contra hnc
    obtain ⟨p, hp, hpb, hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpS : p ∣ S := dvd_trans hpb (by rw [← hgb_eq]; exact dvd_mul_left b g)
    have hpg : p ∣ g := Nat.dvd_gcd hpu hpS
    have h1 := Nat.dvd_gcd hpg hpb
    rw [hcop_gb.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hcop_bt : Nat.Coprime b t := (Nat.Coprime.mul_left hcop_bu.symm hcop_gb).symm
  -- Bézout identity `Nat.gcd_eq_gcd_ab b t`: `1 = b * gcdA b t + t * gcdB b t`.
  refine ⟨Nat.gcdA b t, ?_, ?_⟩
  · have hbez : (1 : ℤ) = (b : ℤ) * Nat.gcdA b t + (t : ℤ) * Nat.gcdB b t := by
      have h := Nat.gcd_eq_gcd_ab b t
      rw [hcop_bt.gcd_eq_one] at h
      simpa using h
    refine Int.modEq_iff_dvd.mpr ?_
    refine ⟨Nat.gcdB b t, ?_⟩
    linarith
  · -- From `b * gcdA b t + t * gcdB b t = 1`, any common prime divisor of `|gcdA b t|` and `t` divides `1`.
    have hbez : (1 : ℤ) = (b : ℤ) * Nat.gcdA b t + (t : ℤ) * Nat.gcdB b t := by
      have h := Nat.gcd_eq_gcd_ab b t
      rw [hcop_bt.gcd_eq_one] at h
      simpa using h
    by_contra hnc
    obtain ⟨p, hp, hpγ, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpγ' : (p : ℤ) ∣ Nat.gcdA b t := Int.natCast_dvd.mpr hpγ
    have hpt' : (p : ℤ) ∣ (t : ℤ) := Int.natCast_dvd_natCast.mpr hpt
    have hp1 : (p : ℤ) ∣ (1 : ℤ) := by
      rw [hbez]
      exact dvd_add (dvd_mul_of_dvd_right hpγ' _) (dvd_mul_of_dvd_left hpt' _)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)

/-- Concrete Kloosterman exponential-sum bound on `localRoots u S c₀ v₀ d₀ H`:
combining `RootCountAndLineEquidist.exp_sum_Ru_le_kloosterman_avg`,
`KloostermanFourthMoment.kloosterman_three_fourths_bound`, and
`KloostermanFourthMoment.lemma31_gcd_freq_bound` (using that both files define
`kloosterman` identically by `rfl`). -/
theorem exp_sum_Ru_bound_concrete {u S T : ℕ} [NeZero u] [NeZero S]
    {u₀ c₀ v₀ d₀ H : ℤ}
    (hS_sqf : Squarefree S)
    (hu_mod : (u : ZMod S) = (u₀ : ZMod S))
    (hdet0 : ((u₀ * d₀ - c₀ * v₀ : ℤ) : ZMod S) = (H : ZMod S))
    {m n : ℤ} (hmn_nz : m ≠ 0 ∨ n ≠ 0)
    (hm_le : m.natAbs ≤ T) (hn_le : n.natAbs ≤ T) :
    let g := Nat.gcd u S
    let t := u * g
    let h := Nat.gcd u H.natAbs
    ‖∑ cv ∈ localRoots u S c₀ v₀ d₀ H,
        eC (((m * (cv.1.val : ℤ) + n * (cv.2.val : ℤ) : ℤ) : ℝ) / ((u * S : ℕ) : ℝ))‖ ≤
      2 * (t.divisors.card : ℝ) * (t : ℝ) ^ ((3 : ℝ) / 4) *
        ((g * h * T : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  intro g t h
  obtain ⟨γ, hγ_mod, hγ_cop⟩ := exists_gamma_inv_mod_ug (u := u) (S := S) hS_sqf
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left S (NeZero.pos u)
  have hu_ge1 : 1 ≤ u := NeZero.pos u
  have hg_ge1 : 1 ≤ g := hg_pos
  have ht_ge1 : 1 ≤ t := Nat.mul_pos hu_ge1 hg_ge1
  haveI : NeZero g := ⟨Nat.ne_of_gt hg_pos⟩
  haveI : NeZero t := ⟨Nat.ne_of_gt ht_ge1⟩
  have havg := RootCountAndLineEquidist.exp_sum_Ru_le_kloosterman_avg
    (u := u) (S := S) (u₀ := u₀) (c₀ := c₀) (v₀ := v₀) (d₀ := d₀) (H := H) (γ := γ)
    hS_sqf hu_mod hdet0 m n hγ_mod
  have hterm : ∀ j : ZMod g,
      ‖RootCountAndLineEquidist.kloosterman t (γ * n + (j.val : ℤ) * (u : ℤ))
          (γ * m * ((u : ℤ) * d₀ - H))‖ ≤
        2 * (t.divisors.card : ℝ) * (t : ℝ) ^ ((3 : ℝ) / 4) *
          ((g * h * T : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
    intro j
    have hk_eq :
        RootCountAndLineEquidist.kloosterman t (γ * n + (j.val : ℤ) * (u : ℤ))
          (γ * m * ((u : ℤ) * d₀ - H)) =
        KloostermanFourthMoment.kloosterman t (γ * n + (j.val : ℤ) * (u : ℤ))
          (γ * m * ((u : ℤ) * d₀ - H)) := rfl
    rw [hk_eq]
    have hkb := KloostermanFourthMoment.kloosterman_three_fourths_bound
      t (γ * n + (j.val : ℤ) * (u : ℤ)) (γ * m * ((u : ℤ) * d₀ - H))
    have hgcd_le := KloostermanFourthMoment.lemma31_gcd_freq_bound
      (u := u) (g := g) (T := T) (γ := γ) (m := m) (n := n) (j := (j.val : ℤ))
      (ξ := (u : ℤ) * d₀ - H) hu_ge1 hg_ge1 hγ_cop hmn_nz hm_le hn_le
    rw [gcd_xi_u_eq] at hgcd_le
    have hrpow :
        ((Nat.gcd (Int.gcd (γ * n + (j.val : ℤ) * (u : ℤ))
          (γ * m * ((u : ℤ) * d₀ - H))) t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤
        ((g * h * T : ℕ) : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hgcd_le) (by norm_num)
    exact le_trans hkb (mul_le_mul_of_nonneg_left hrpow (by positivity))
  calc
    ‖∑ cv ∈ localRoots u S c₀ v₀ d₀ H,
        eC (((m * (cv.1.val : ℤ) + n * (cv.2.val : ℤ) : ℤ) : ℝ) / ((u * S : ℕ) : ℝ))‖
        ≤ (1 / (g : ℝ)) * ∑ j : ZMod g,
            ‖RootCountAndLineEquidist.kloosterman t (γ * n + (j.val : ℤ) * (u : ℤ))
              (γ * m * ((u : ℤ) * d₀ - H))‖ := havg
    _ ≤ (1 / (g : ℝ)) * ∑ _j : ZMod g,
            (2 * (t.divisors.card : ℝ) * (t : ℝ) ^ ((3 : ℝ) / 4) *
              ((g * h * T : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hterm j)) (by positivity)
    _ = 2 * (t.divisors.card : ℝ) * (t : ℝ) ^ ((3 : ℝ) / 4) *
          ((g * h * T : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          have hg_r : (g : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg_pos)
          field_simp [hg_r]

/-!
## Section 2: Elementary Divisor, Harmonic, and Log-Power Bounds
-/

/-- For every `ε ∈ (0, 1]`, there exists `C > 0` such that `τ(n) ≤ C · n^ε` for all `n ≥ 1`. -/
theorem divisor_card_le_C_rpow {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let B : ℕ := Nat.ceil (Real.exp (Real.log 2 / ε))
  let M : ℝ := 1 / (ε * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hεlog2_pos : 0 < ε * Real.log 2 := mul_pos hε_pos hlog2_pos
  have hεlog2_le_one : ε * Real.log 2 ≤ 1 := by nlinarith
  have hM_ge_one : 1 ≤ M := by
    dsimp only [M]
    rw [one_le_div hεlog2_pos]
    exact hεlog2_le_one
  refine ⟨M ^ B, by positivity, ?_⟩
  intro n hn
  have hn_ne : n ≠ 0 := by omega
  have hcard_eq : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors hn_ne
  have hn_prod : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hn_ne).symm
  have hn_rpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    conv_lhs => rw [hn_prod]
    rw [Nat.cast_prod, ← Real.finset_prod_rpow n.primeFactors (fun p => ((p ^ n.factorization p : ℕ) : ℝ))
      (fun p _ => by positivity)]
    refine Finset.prod_congr rfl (fun p _ => by rw [Nat.cast_pow])
  -- Per-prime ratio bound: `(k + 1) / (p^k)^ε ≤ 1` if `p ≥ B`, and `≤ M` always.
  have hprime_ge : ∀ p : ℕ, Nat.Prime p → B ≤ p → ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ) ≤ ((p : ℝ) ^ k) ^ ε := by
    intro p hp hpB k
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hpe_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have h1 : Real.exp (Real.log 2 / ε) ≤ (p : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hpB)
      have hlog : Real.log 2 / ε ≤ Real.log (p : ℝ) := by
        calc
          Real.log 2 / ε = Real.log (Real.exp (Real.log 2 / ε)) := (Real.log_exp _).symm
          _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos _) h1
      have hmul : Real.log 2 ≤ Real.log (p : ℝ) * ε := by
        have := (div_le_iff₀ hε_pos).mp hlog
        linarith
      rw [Real.rpow_def_of_pos hp_rpos]
      calc
        (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (Real.log (p : ℝ) * ε) := Real.exp_le_exp.mpr hmul
    have hpow_eq : ((p : ℝ) ^ k) ^ ε = ((p : ℝ) ^ ε) ^ k := by
      rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (le_of_lt hp_rpos),
        mul_comm, Real.rpow_mul (le_of_lt hp_rpos), Real.rpow_natCast]
    rw [hpow_eq]
    have h2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.lt_two_pow_self (n := k)
    exact le_trans h2k (pow_le_pow_left₀ (by norm_num) hpe_ge2 k)
  have hprime_all : ∀ p : ℕ, Nat.Prime p → ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ) ≤ M * ((p : ℝ) ^ k) ^ ε := by
    intro p hp k
    have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hlogp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp_ge2
    have hpow_eq : ((p : ℝ) ^ k) ^ ε = Real.exp ((k : ℝ) * ε * Real.log (p : ℝ)) := by
      rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (le_of_lt hp_rpos),
        Real.rpow_def_of_pos hp_rpos]
      ring_nf
    rw [hpow_eq]
    have hexp : 1 + (k : ℝ) * (ε * Real.log 2) ≤ Real.exp ((k : ℝ) * ε * Real.log (p : ℝ)) := by
      have h1 : 1 + (k : ℝ) * ε * Real.log (p : ℝ) ≤ Real.exp ((k : ℝ) * ε * Real.log (p : ℝ)) := by
        linarith [Real.add_one_le_exp ((k : ℝ) * ε * Real.log (p : ℝ))]
      have h2 : (k : ℝ) * (ε * Real.log 2) ≤ (k : ℝ) * ε * Real.log (p : ℝ) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) * ε := by positivity
        nlinarith
      linarith
    have hlin : (ε * Real.log 2) * ((k + 1 : ℕ) : ℝ) ≤ 1 + (k : ℝ) * (ε * Real.log 2) := by
      push_cast
      nlinarith
    dsimp only [M]
    rw [one_div_mul_eq_div, le_div_iff₀ hεlog2_pos]
    linarith
  -- Multiply across `n.primeFactors`, splitting by `p < B` vs `B ≤ p`.
  rw [hcard_eq, Nat.cast_prod, hn_rpow]
  have hsplit := Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < B)
    (fun p => ((n.factorization p + 1 : ℕ) : ℝ))
  have hsplit_r := Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < B)
    (fun p => ((p : ℝ) ^ (n.factorization p)) ^ ε)
  rw [← hsplit, ← hsplit_r]
  have hlt_bound :
      ∏ p ∈ n.primeFactors.filter (fun p => p < B), ((n.factorization p + 1 : ℕ) : ℝ) ≤
        M ^ B * ∏ p ∈ n.primeFactors.filter (fun p => p < B), ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    calc
      ∏ p ∈ n.primeFactors.filter (fun p => p < B), ((n.factorization p + 1 : ℕ) : ℝ)
          ≤ ∏ p ∈ n.primeFactors.filter (fun p => p < B),
              (M * ((p : ℝ) ^ (n.factorization p)) ^ ε) := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => ?_)
            exact hprime_all p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _
      _ = M ^ (n.primeFactors.filter (fun p => p < B)).card *
            ∏ p ∈ n.primeFactors.filter (fun p => p < B), ((p : ℝ) ^ (n.factorization p)) ^ ε := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ M ^ B *
            ∏ p ∈ n.primeFactors.filter (fun p => p < B), ((p : ℝ) ^ (n.factorization p)) ^ ε := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg (fun _ _ => by positivity))
            have hcard_le : (n.primeFactors.filter (fun p => p < B)).card ≤ B := by
              have hsub : n.primeFactors.filter (fun p => p < B) ⊆ Finset.range B := by
                intro p hp
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
              simpa [Finset.card_range] using Finset.card_le_card hsub
            exact pow_le_pow_right₀ hM_ge_one hcard_le
  have hge_bound :
      ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < B), ((n.factorization p + 1 : ℕ) : ℝ) ≤
        ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < B), ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => ?_)
    have hp_mem := Finset.mem_filter.mp hp
    exact hprime_ge p (Nat.prime_of_mem_primeFactors hp_mem.1) (Nat.not_lt.mp hp_mem.2) _
  calc
    (∏ p ∈ n.primeFactors.filter (fun p => p < B), ((n.factorization p + 1 : ℕ) : ℝ)) *
        (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < B), ((n.factorization p + 1 : ℕ) : ℝ))
        ≤ (M ^ B * ∏ p ∈ n.primeFactors.filter (fun p => p < B), ((p : ℝ) ^ (n.factorization p)) ^ ε) *
            (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < B), ((p : ℝ) ^ (n.factorization p)) ^ ε) :=
          mul_le_mul hlt_bound hge_bound (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = M ^ B * ((∏ p ∈ n.primeFactors.filter (fun p => p < B), ((p : ℝ) ^ (n.factorization p)) ^ ε) *
          (∏ p ∈ n.primeFactors.filter (fun p => ¬ p < B), ((p : ℝ) ^ (n.factorization p)) ^ ε)) := by
          ring

/-- Elementary harmonic-sum upper bound: `∑_{k=1}^N 1/k ≤ 1 + log N` for every `N ≥ 1`. -/
lemma harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ r =>
      have hm1 : 1 ≤ r + 1 := by omega
      have hih := ih hm1
      have hsplit : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : (r + 2) ∉ Finset.Icc 1 (r + 1) := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      -- `1 / (r + 2) ≤ log(r + 2) - log(r + 1)` via `1 - 1/y ≤ log y` at `y = (r+2)/(r+1)`.
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hr2_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ≤
          Real.log ((r + 2 : ℕ) : ℝ) - Real.log ((r + 1 : ℕ) : ℝ) := by
        have hinv := Real.log_le_sub_one_of_pos (div_pos hr1_pos hr2_pos)
        rw [Real.log_div (ne_of_gt hr1_pos) (ne_of_gt hr2_pos)] at hinv
        have hsub : (1 : ℝ) - ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) =
            (1 : ℝ) / ((r + 2 : ℕ) : ℝ) := by
          push_cast
          field_simp [ne_of_gt hr2_pos]
          ring
        linarith
      linarith

/-- Symmetric frequency-weight sum bound:
`∑_{m ∈ Icc (-M) M} 1 / max(1, |m|) ≤ 3 + 2 log M` for every `M ≥ 1`. -/
lemma symm_freq_weight_sum_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (1 : ℝ) / (max 1 m.natAbs : ℝ) ≤
      3 + 2 * Real.log (M : ℝ) := by
  have hdecomp :
      Finset.Icc (-(M : ℤ)) (M : ℤ) =
        insert (0 : ℤ) (((Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ))) ∪
          ((Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ)))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        rcases lt_or_gt_of_ne hx0 with hneg | hpos
        · right; refine ⟨(-x).toNat, ⟨by omega, by omega⟩, by omega⟩
        · left; refine ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
  have h0_notmem : (0 : ℤ) ∉ ((Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ))) ∪
      ((Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ))) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
    constructor <;> (intro k ⟨hk1, _⟩ hk0; omega)
  have hdisj : Disjoint ((Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨k2, hk2, hk_eq⟩
    rw [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hdecomp, Finset.sum_insert h0_notmem, Finset.sum_union hdisj]
  have hpos_sum :
      ∑ m ∈ (Finset.Icc 1 M).image (fun k : ℕ => (k : ℤ)), (1 : ℝ) / (max 1 m.natAbs : ℝ) =
        ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
    rw [Finset.sum_image (f := fun m : ℤ => (1 : ℝ) / (max (1 : ℝ) (m.natAbs : ℝ)))
      (fun a _ b _ hab => by exact_mod_cast hab)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    simp [max_eq_right hk1_r]
  have hneg_sum :
      ∑ m ∈ (Finset.Icc 1 M).image (fun k : ℕ => -(k : ℤ)), (1 : ℝ) / (max 1 m.natAbs : ℝ) =
        ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
    rw [Finset.sum_image (f := fun m : ℤ => (1 : ℝ) / (max (1 : ℝ) (m.natAbs : ℝ)))
      (fun a _ b _ hab => by omega)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    simp [max_eq_right hk1_r]
  rw [hpos_sum, hneg_sum]
  have hharm := harmonic_sum_le_one_add_log hM
  have h0_term : (1 : ℝ) / (max (1 : ℝ) ((0 : ℤ).natAbs : ℝ)) = 1 := by simp
  rw [h0_term]
  linarith

/-- Explicit power bound on the exponential sum over `localRoots`:
there exists an absolute constant `C₁ > 0` such that for all `u, S ≥ 1` with `S` squarefree,
`u ≡ u₀ [ZMOD S]`, `u₀ d₀ - c₀ v₀ ≡ H [ZMOD S]`, `T ≥ 1` with `(T : ℝ) ≤ u^(1/5)`, and
`0 < max(|m|, |n|) ≤ T`,
`‖∑_{(c,v) ∈ R_u} e((m c + n v)/(u S))‖ ≤ C₁ · u^(17/20) · S² · gcd(u, |H|)^(1/4)`. -/
theorem exp_sum_Ru_power_bound :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {u S T : ℕ} [NeZero u] [NeZero S] {u₀ c₀ v₀ d₀ H : ℤ},
        Squarefree S →
        (u : ZMod S) = (u₀ : ZMod S) →
        ((u₀ * d₀ - c₀ * v₀ : ℤ) : ZMod S) = (H : ZMod S) →
        (T : ℝ) ≤ (u : ℝ) ^ ((1 : ℝ) / 5) →
        ∀ {m n : ℤ}, (m ≠ 0 ∨ n ≠ 0) → m.natAbs ≤ T → n.natAbs ≤ T →
          ‖∑ cv ∈ localRoots u S c₀ v₀ d₀ H,
              eC (((m * (cv.1.val : ℤ) + n * (cv.2.val : ℤ) : ℤ) : ℝ) / ((u * S : ℕ) : ℝ))‖ ≤
            C₁ * (u : ℝ) ^ ((17 : ℝ) / 20) * (S : ℝ) ^ 2 *
              ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨Cdiv, hCdiv_pos, hdiv⟩ := divisor_card_le_C_rpow (ε := (1 : ℝ) / 20) (by norm_num) (by norm_num)
  refine ⟨2 * Cdiv, by positivity, ?_⟩
  intro u S T _ _ u₀ c₀ v₀ d₀ H hS_sqf hu_mod hdet0 hT_le m n hmn hm hn
  set g := Nat.gcd u S
  set t := u * g
  set h := Nat.gcd u H.natAbs
  have hu_pos : 0 < u := NeZero.pos u
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left S hu_pos
  have ht_pos : 0 < t := Nat.mul_pos hu_pos hg_pos
  have hg_le_S : (g : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.le_of_dvd (NeZero.pos S) (Nat.gcd_dvd_right u S)
  have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast NeZero.pos S
  have h1 := exp_sum_Ru_bound_concrete (u := u) (S := S) (T := T)
    (u₀ := u₀) (c₀ := c₀) (v₀ := v₀) (d₀ := d₀) (H := H) hS_sqf hu_mod hdet0 hmn hm hn
  dsimp only at h1
  have htau : (t.divisors.card : ℝ) ≤ Cdiv * (t : ℝ) ^ ((1 : ℝ) / 20) := hdiv t ht_pos
  have ht_rpow : (t : ℝ) ^ ((1 : ℝ) / 20) * (t : ℝ) ^ ((3 : ℝ) / 4) =
      (u : ℝ) ^ ((4 : ℝ) / 5) * (g : ℝ) ^ ((4 : ℝ) / 5) := by
    have ht_rpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    rw [← Real.rpow_add ht_rpos]
    norm_num
    have ht_cast : (t : ℝ) = (u : ℝ) * (g : ℝ) := by push_cast [t]; rfl
    rw [ht_cast, Real.mul_rpow (by positivity) (by positivity)]
  have hghT : ((g * h * T : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤
      (g : ℝ) ^ ((1 : ℝ) / 4) * (h : ℝ) ^ ((1 : ℝ) / 4) * (u : ℝ) ^ ((1 : ℝ) / 20) := by
    have hcast : ((g * h * T : ℕ) : ℝ) = ((g : ℝ) * (h : ℝ)) * (T : ℝ) := by push_cast; ring
    rw [hcast, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have hT_rpow : (T : ℝ) ^ ((1 : ℝ) / 4) ≤ (u : ℝ) ^ ((1 : ℝ) / 20) := by
      calc
        (T : ℝ) ^ ((1 : ℝ) / 4) ≤ ((u : ℝ) ^ ((1 : ℝ) / 5)) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hT_le (by norm_num)
        _ = (u : ℝ) ^ (((1 : ℝ) / 5) * ((1 : ℝ) / 4)) := (Real.rpow_mul (by positivity) _ _).symm
        _ = (u : ℝ) ^ ((1 : ℝ) / 20) := by norm_num
    exact mul_le_mul_of_nonneg_left hT_rpow (by positivity)
  have hu_comb : (u : ℝ) ^ ((4 : ℝ) / 5) * (u : ℝ) ^ ((1 : ℝ) / 20) = (u : ℝ) ^ ((17 : ℝ) / 20) := by
    rw [← Real.rpow_add (by exact_mod_cast hu_pos : (0 : ℝ) < (u : ℝ))]
    norm_num
  have hg_comb : (g : ℝ) ^ ((4 : ℝ) / 5) * (g : ℝ) ^ ((1 : ℝ) / 4) ≤ (S : ℝ) ^ 2 := by
    rw [← Real.rpow_add (by exact_mod_cast hg_pos : (0 : ℝ) < (g : ℝ))]
    calc
      (g : ℝ) ^ ((4 : ℝ) / 5 + (1 : ℝ) / 4) ≤ (g : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hg_ge1 (by norm_num)
      _ = (g : ℝ) ^ (2 : ℕ) := Real.rpow_natCast (g : ℝ) 2
      _ ≤ (S : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hg_le_S 2
  calc
    ‖∑ cv ∈ localRoots u S c₀ v₀ d₀ H,
        eC (((m * (cv.1.val : ℤ) + n * (cv.2.val : ℤ) : ℤ) : ℝ) / ((u * S : ℕ) : ℝ))‖
        ≤ 2 * (t.divisors.card : ℝ) * (t : ℝ) ^ ((3 : ℝ) / 4) *
            ((g * h * T : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := h1
    _ ≤ 2 * (Cdiv * (t : ℝ) ^ ((1 : ℝ) / 20)) * (t : ℝ) ^ ((3 : ℝ) / 4) *
            ((g * h * T : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
          gcongr
    _ = (2 * Cdiv) * ((t : ℝ) ^ ((1 : ℝ) / 20) * (t : ℝ) ^ ((3 : ℝ) / 4)) *
            ((g * h * T : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by ring
    _ = (2 * Cdiv) * ((u : ℝ) ^ ((4 : ℝ) / 5) * (g : ℝ) ^ ((4 : ℝ) / 5)) *
            ((g * h * T : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by rw [ht_rpow]
    _ ≤ (2 * Cdiv) * ((u : ℝ) ^ ((4 : ℝ) / 5) * (g : ℝ) ^ ((4 : ℝ) / 5)) *
            ((g : ℝ) ^ ((1 : ℝ) / 4) * (h : ℝ) ^ ((1 : ℝ) / 4) * (u : ℝ) ^ ((1 : ℝ) / 20)) := by
          exact mul_le_mul_of_nonneg_left hghT (by positivity)
    _ = (2 * Cdiv) * ((u : ℝ) ^ ((4 : ℝ) / 5) * (u : ℝ) ^ ((1 : ℝ) / 20)) *
            ((g : ℝ) ^ ((4 : ℝ) / 5) * (g : ℝ) ^ ((1 : ℝ) / 4)) * (h : ℝ) ^ ((1 : ℝ) / 4) := by
          ring
    _ = (2 * Cdiv) * (u : ℝ) ^ ((17 : ℝ) / 20) *
            ((g : ℝ) ^ ((4 : ℝ) / 5) * (g : ℝ) ^ ((1 : ℝ) / 4)) * (h : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [hu_comb]
    _ ≤ (2 * Cdiv) * (u : ℝ) ^ ((17 : ℝ) / 20) * (S : ℝ) ^ 2 * (h : ℝ) ^ ((1 : ℝ) / 4) := by
          gcongr

/-!
## Section 3: Explicit 1D Jackson Kernel and Finite Trigonometric Majorant/Minorant
-/

/-- Fejér triangular weight `w_L(m) = max(0, 1 - |m|/L)`. -/
def fejerWeight (L : ℕ) (m : ℤ) : ℝ :=
  if m.natAbs < L then 1 - (m.natAbs : ℝ) / (L : ℝ) else 0

/-- Fejér kernel `K_L(t) = (1 / L) * ‖∑_{k=0}^{L-1} e(k t)‖²`. -/
def fejerKernel (L : ℕ) (t : ℝ) : ℝ :=
  (1 / (L : ℝ)) * ‖∑ k ∈ Finset.range L, eC ((k : ℝ) * t)‖ ^ 2

/-- Normalization constant `c_L = ∑_{|m| < L} (1 - |m|/L)²`. -/
def jacksonNorm (L : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), (fejerWeight L m) ^ 2

/-- Fourier coefficient `Ĵ_L(m)` of the Jackson kernel `J_L = K_L² / c_L`. -/
def jacksonCoeff (L : ℕ) (m : ℤ) : ℝ :=
  (1 / jacksonNorm L) *
    ∑ m₁ ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1),
      fejerWeight L m₁ * fejerWeight L (m - m₁)

/-- Squared Fejér (Jackson) kernel `J_L(t) = K_L(t)² / c_L`. -/
def jacksonKernel (L : ℕ) (t : ℝ) : ℝ :=
  (fejerKernel L t) ^ 2 / jacksonNorm L

private lemma eC_zero : eC 0 = 1 := by
  simp [eC]

private lemma eC_neg (x : ℝ) : eC (-x) = starRingEnd ℂ (eC x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

private lemma eC_add_int (x : ℝ) (k : ℤ) : eC (x + (k : ℝ)) = eC x := by
  rw [eC_add, eC_int, mul_one]

private lemma eC_mul_int (m : ℤ) (x : ℝ) : eC ((m : ℝ) * x) = eC (x * (m : ℝ)) := by
  rw [mul_comm]

private lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

private lemma eC_continuous (m : ℤ) : Continuous (fun t : ℝ => eC ((m : ℝ) * t)) := by
  unfold eC
  fun_prop

/-- Exact Fourier expansion of the Fejér kernel:
`((fejerKernel L t : ℝ) : ℂ) = ∑_{m ∈ Icc (-(L-1)) (L-1)} fejerWeight L m * e(m t)`. -/
lemma fejerKernel_fourier {L : ℕ} (hL : 1 ≤ L) (t : ℝ) :
    ((fejerKernel L t : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1),
        ((fejerWeight L m : ℝ) : ℂ) * eC ((m : ℝ) * t) := by
  have hL_r : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hL_c : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hnorm_sq : ((‖∑ k ∈ Finset.range L, eC ((k : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
      (∑ j ∈ Finset.range L, eC ((j : ℝ) * t)) *
        (∑ k ∈ Finset.range L, eC (-((k : ℝ) * t))) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => (eC_neg _).symm)
  unfold fejerKernel
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, hnorm_sq]
  -- Group pairs `(j, k) ∈ range L × range L` by `m = j - k ∈ Icc (-(L-1)) (L-1)`.
  have hpair :
      (∑ j ∈ Finset.range L, eC ((j : ℝ) * t)) * (∑ k ∈ Finset.range L, eC (-((k : ℝ) * t))) =
        ∑ m ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1),
          ((L - m.natAbs : ℕ) : ℂ) * eC ((m : ℝ) * t) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hmap : ∀ p ∈ Finset.range L ×ˢ Finset.range L,
        ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1) := by
      intro ⟨j, k⟩ hjk
      rcases Finset.mem_product.mp hjk with ⟨hj, hk⟩
      rw [Finset.mem_range] at hj hk
      rw [Finset.mem_Icc]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hconst : ∀ p ∈ (Finset.range L ×ˢ Finset.range L).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = m),
        eC ((p.1 : ℝ) * t) * eC (-((p.2 : ℝ) * t)) = eC ((m : ℝ) * t) := by
      intro ⟨j, k⟩ hp
      have hjk : (j : ℤ) - (k : ℤ) = m := (Finset.mem_filter.mp hp).2
      rw [← eC_add]
      congr 1
      have hjk_r : (j : ℝ) - (k : ℝ) = (m : ℝ) := by exact_mod_cast hjk
      dsimp only
      linear_combination t * hjk_r
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count pairs `(j, k) ∈ range L × range L` with `j - k = m`: exactly `L - |m|`.
    have hm_lt : m.natAbs < L := by
      rw [Finset.mem_Icc] at hm; omega
    have hcard : ((Finset.range L ×ˢ Finset.range L).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = m)).card =
        L - m.natAbs := by
      rcases le_or_gt 0 m with hm_nn | hm_neg
      · -- `m ≥ 0`: `k ↦ (k + m.natAbs, k)` bijects `range (L - m.natAbs)` onto the fiber.
        symm
        rw [← Finset.card_range (L - m.natAbs)]
        refine Finset.card_bij (fun k _ => (k + m.natAbs, k)) ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          dsimp only
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · intro k₁ _ k₂ _ heq
          exact (Prod.mk.inj heq).2
        · intro ⟨j, k⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hprod, hjk⟩
          rcases Finset.mem_product.mp hprod with ⟨hj, hk⟩
          rw [Finset.mem_range] at hj hk
          refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only
          exact Prod.ext (by omega) rfl
      · -- `m < 0`: `j ↦ (j, j + m.natAbs)` bijects `range (L - m.natAbs)` onto the fiber.
        symm
        rw [← Finset.card_range (L - m.natAbs)]
        refine Finset.card_bij (fun j _ => (j, j + m.natAbs)) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_range] at hj
          dsimp only
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · intro j₁ _ j₂ _ heq
          exact (Prod.mk.inj heq).1
        · intro ⟨j, k⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hprod, hjk⟩
          rcases Finset.mem_product.mp hprod with ⟨hj, hk⟩
          rw [Finset.mem_range] at hj hk
          refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only
          exact Prod.ext rfl (by omega)
    rw [hcard]
  rw [hpair, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm_lt : m.natAbs < L := by rw [Finset.mem_Icc] at hm; omega
  have hw : fejerWeight L m = 1 - (m.natAbs : ℝ) / (L : ℝ) := if_pos hm_lt
  rw [hw, ← mul_assoc]
  congr 1
  have hcast : ((L - m.natAbs : ℕ) : ℂ) = (L : ℂ) - (m.natAbs : ℂ) := by
    rw [Nat.cast_sub (le_of_lt hm_lt)]
  rw [hcast]
  push_cast
  field_simp [hL_c]

/-- Pointwise decay of the Fejér kernel: for `0 < |t| ≤ 1/2`, `fejerKernel L t ≤ 1 / (4 L t²)`. -/
lemma fejerKernel_le_inv_sq {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht_pos : 0 < |t|) (ht_le : |t| ≤ 1 / 2) :
    fejerKernel L t ≤ 1 / (4 * (L : ℝ) * t ^ 2) := by
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  -- Geometric series identity: `(e(t) - 1) * ∑_{k<L} e(kt) = e(Lt) - 1`.
  have hgeom : (eC t - 1) * (∑ k ∈ Finset.range L, eC ((k : ℝ) * t)) = eC ((L : ℝ) * t) - 1 := by
    have hpow : ∀ k : ℕ, eC ((k : ℝ) * t) = (eC t) ^ k := by
      intro k
      induction k with
      | zero => simp [eC_zero]
      | succ r ih =>
        push_cast
        rw [add_mul, one_mul, eC_add, ih, pow_succ]
    simp_rw [hpow]
    rw [mul_comm]
    simpa [mul_comm] using geom_sum_mul (eC t) L
  -- Lower bound `‖e(t) - 1‖ = 2 |sin(π t)| ≥ 4 |t|`.
  have hden : 4 * |t| ≤ ‖eC t - 1‖ := by
    have he_diff : ‖eC t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
      have hfactor : eC t - 1 = eC (t / 2) * (eC (t / 2) - eC (-(t / 2))) := by
        rw [mul_sub, ← eC_add, ← eC_add]
        have h1 : t / 2 + t / 2 = t := by ring
        have h2 : t / 2 + -(t / 2) = 0 := by ring
        rw [h1, h2, eC_zero]
      have hsin : eC (t / 2) - eC (-(t / 2)) = 2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
        unfold eC
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((t / 2 : ℝ) : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(t / 2) : ℝ) : ℂ) = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
        rw [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
        ring
      rw [hfactor, norm_mul, norm_eC, one_mul, hsin, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
      norm_num
    rw [he_diff]
    have hθ_nn : 0 ≤ Real.pi * |t| := by positivity
    have hθ_le : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin_ge := Real.mul_le_sin hθ_nn hθ_le
    have habs_sin : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by nlinarith [Real.pi_pos, abs_le.mp ht_le]))]
      · rw [abs_of_neg ht0, show Real.pi * t = -(Real.pi * (-t)) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
            (by nlinarith [Real.pi_pos, abs_le.mp ht_le]))]
    rw [habs_sin]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [hpi_ne]
    linarith
  have hnum : ‖eC ((L : ℝ) * t) - 1‖ ≤ 2 := by
    calc
      ‖eC ((L : ℝ) * t) - 1‖ ≤ ‖eC ((L : ℝ) * t)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eC, norm_one]; norm_num
  have hsum_le : ‖∑ k ∈ Finset.range L, eC ((k : ℝ) * t)‖ ≤ 1 / (2 * |t|) := by
    have hprod : 4 * |t| * ‖∑ k ∈ Finset.range L, eC ((k : ℝ) * t)‖ ≤ 2 := by
      calc
        4 * |t| * ‖∑ k ∈ Finset.range L, eC ((k : ℝ) * t)‖
            ≤ ‖eC t - 1‖ * ‖∑ k ∈ Finset.range L, eC ((k : ℝ) * t)‖ :=
              mul_le_mul_of_nonneg_right hden (norm_nonneg _)
        _ = ‖(eC t - 1) * ∑ k ∈ Finset.range L, eC ((k : ℝ) * t)‖ := (norm_mul _ _).symm
        _ = ‖eC ((L : ℝ) * t) - 1‖ := by rw [hgeom]
        _ ≤ 2 := hnum
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold fejerKernel
  have hsq : ‖∑ k ∈ Finset.range L, eC ((k : ℝ) * t)‖ ^ 2 ≤ (1 / (2 * |t|)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
  have hsq_eq : (1 / (2 * |t|)) ^ 2 = 1 / (4 * t ^ 2) := by
    rw [div_pow, one_pow, mul_pow, sq_abs]
    ring
  calc
    (1 / (L : ℝ)) * ‖∑ k ∈ Finset.range L, eC ((k : ℝ) * t)‖ ^ 2
        ≤ (1 / (L : ℝ)) * (1 / (4 * t ^ 2)) := by
          rw [← hsq_eq]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (4 * (L : ℝ) * t ^ 2) := by ring

/-- Lower bound on the Jackson normalization constant: `jacksonNorm L ≥ L / 4` for all `L ≥ 1`. -/
lemma jacksonNorm_ge {L : ℕ} (hL : 1 ≤ L) : (L : ℝ) / 4 ≤ jacksonNorm L := by
  unfold jacksonNorm
  by_cases hL1 : L = 1
  · subst hL1
    norm_num [fejerWeight]
  · have hL2 : 2 ≤ L := by omega
    let H : Finset ℤ := Finset.Icc (-((L / 2 : ℕ) : ℤ)) ((L / 2 : ℕ) : ℤ)
    have hsub : H ⊆ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1) := by
      intro m hm
      rw [Finset.mem_Icc] at hm ⊢
      omega
    have hterm : ∀ m ∈ H, (1 : ℝ) / 4 ≤ (fejerWeight L m) ^ 2 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_le : m.natAbs ≤ L / 2 := by omega
      have hm_lt : m.natAbs < L := by omega
      have hw : fejerWeight L m = 1 - (m.natAbs : ℝ) / (L : ℝ) := if_pos hm_lt
      rw [hw]
      have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have hhalf : (1 : ℝ) / 2 ≤ 1 - (m.natAbs : ℝ) / (L : ℝ) := by
        have h2m : 2 * (m.natAbs : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 2 * m.natAbs ≤ L by omega)
        have : (m.natAbs : ℝ) / (L : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hL_rpos (by norm_num)]
          linarith
        linarith
      nlinarith
    have hcardH : L ≤ H.card := by
      have hc : H.card = 2 * (L / 2) + 1 := by
        dsimp only [H]
        rw [Int.card_Icc]
        omega
      omega
    calc
      (L : ℝ) / 4 ≤ (H.card : ℝ) * ((1 : ℝ) / 4) := by
        have : (L : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hcardH
        linarith
      _ = ∑ _m ∈ H, ((1 : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ H, (fejerWeight L m) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ m ∈ Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1), (fejerWeight L m) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

lemma jacksonNorm_pos {L : ℕ} (hL : 1 ≤ L) : 0 < jacksonNorm L := by
  have h1 := jacksonNorm_ge hL
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  linarith

lemma jacksonKernel_nonneg {L : ℕ} (hL : 1 ≤ L) (t : ℝ) : 0 ≤ jacksonKernel L t := by
  unfold jacksonKernel
  exact div_nonneg (sq_nonneg _) (le_of_lt (jacksonNorm_pos hL))

lemma jacksonKernel_even (L : ℕ) (t : ℝ) : jacksonKernel L (-t) = jacksonKernel L t := by
  unfold jacksonKernel fejerKernel
  congr 2
  have hconj : ∑ k ∈ Finset.range L, eC ((k : ℝ) * (-t)) =
      starRingEnd ℂ (∑ k ∈ Finset.range L, eC ((k : ℝ) * t)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_neg, eC_neg]
  rw [hconj, RCLike.norm_conj]

lemma jacksonKernel_periodic (L : ℕ) (t : ℝ) (k : ℤ) :
    jacksonKernel L (t + (k : ℝ)) = jacksonKernel L t := by
  unfold jacksonKernel fejerKernel
  have hsum : ∑ j ∈ Finset.range L, eC ((j : ℝ) * (t + (k : ℝ))) =
      ∑ j ∈ Finset.range L, eC ((j : ℝ) * t) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_add, ← Int.cast_natCast j, ← Int.cast_mul, eC_add_int]
  rw [hsum]

/-- Fourier coefficients of `J_L`: `Ĵ_L(0) = 1` and `0 ≤ Ĵ_L(m) ≤ 1` for all `m : ℤ`. -/
lemma jacksonCoeff_zero {L : ℕ} (hL : 1 ≤ L) : jacksonCoeff L 0 = 1 := by
  unfold jacksonCoeff
  have heven : ∀ m₁ : ℤ, fejerWeight L (0 - m₁) = fejerWeight L m₁ := by
    intro m₁
    simp [fejerWeight]
  simp_rw [heven, ← sq]
  have hne : jacksonNorm L ≠ 0 := ne_of_gt (jacksonNorm_pos hL)
  change (1 / jacksonNorm L) * jacksonNorm L = 1
  exact one_div_mul_cancel hne

lemma jacksonCoeff_bounds {L : ℕ} (hL : 1 ≤ L) (m : ℤ) :
    0 ≤ jacksonCoeff L m ∧ jacksonCoeff L m ≤ 1 := by
  have hnorm_pos := jacksonNorm_pos hL
  have hw_nn : ∀ x : ℤ, 0 ≤ fejerWeight L x := by
    intro x
    unfold fejerWeight
    split_ifs with hx
    · have h1 : (x.natAbs : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt hx
      have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have : (x.natAbs : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_rpos).mpr h1
      linarith
    · exact le_rfl
  constructor
  · unfold jacksonCoeff
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun m₁ _ => mul_nonneg (hw_nn _) (hw_nn _)))
  · unfold jacksonCoeff
    rw [one_div_mul_eq_div, div_le_one hnorm_pos]
    let S := Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1)
    have h2ab : ∑ m₁ ∈ S, (2 * (fejerWeight L m₁ * fejerWeight L (m - m₁))) ≤
        ∑ m₁ ∈ S, ((fejerWeight L m₁) ^ 2 + (fejerWeight L (m - m₁)) ^ 2) := by
      refine Finset.sum_le_sum (fun m₁ _ => ?_)
      nlinarith [sq_nonneg (fejerWeight L m₁ - fejerWeight L (m - m₁))]
    have hshift : ∑ m₁ ∈ S, (fejerWeight L (m - m₁)) ^ 2 ≤ jacksonNorm L := by
      let S' := S.filter (fun m₁ => (m - m₁) ∈ S)
      have hzero : ∑ m₁ ∈ S, (fejerWeight L (m - m₁)) ^ 2 = ∑ m₁ ∈ S', (fejerWeight L (m - m₁)) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun m₁ hm₁ hnot => ?_)
        have hnotS : (m - m₁) ∉ S := fun hmem => hnot (Finset.mem_filter.mpr ⟨hm₁, hmem⟩)
        have hge : ¬ (m - m₁).natAbs < L := by
          intro hlt
          apply hnotS
          rw [Finset.mem_Icc]
          omega
        simp [fejerWeight, hge]
      rw [hzero]
      have hbij : ∑ m₁ ∈ S', (fejerWeight L (m - m₁)) ^ 2 =
          ∑ m₂ ∈ S'.image (fun m₁ => m - m₁), (fejerWeight L m₂) ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ hab => by omega)]
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m₁, hm₁, rfl⟩
      exact (Finset.mem_filter.mp hm₁).2
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2ab
    have hS_eq : ∑ m₁ ∈ S, (fejerWeight L m₁) ^ 2 = jacksonNorm L := rfl
    linarith

/-- Exact finite Fourier expansion of the Jackson kernel on `Icc (-2L) (2L)`:
`((jacksonKernel L t : ℝ) : ℂ) = ∑_{m ∈ Icc (-2L) (2L)} Ĵ_L(m) · e(m t)`. -/
lemma jacksonKernel_fourier {L : ℕ} (hL : 1 ≤ L) (t : ℝ) :
    ((jacksonKernel L t : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)),
        ((jacksonCoeff L m : ℝ) : ℂ) * eC ((m : ℝ) * t) := by
  let S := Finset.Icc (-((L : ℤ) - 1)) ((L : ℤ) - 1)
  have hnorm_ne : (jacksonNorm L : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (jacksonNorm_pos hL)
  unfold jacksonKernel
  rw [Complex.ofReal_div, Complex.ofReal_pow, fejerKernel_fourier hL t, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hmap : ∀ p ∈ S ×ˢ S, p.1 + p.2 ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)) := by
    intro ⟨m₁, m₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    rw [Finset.mem_Icc] at h1 h2 ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_div]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hinner :
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = m),
          ((fejerWeight L p.1 : ℝ) : ℂ) * eC ((p.1 : ℝ) * t) *
            (((fejerWeight L p.2 : ℝ) : ℂ) * eC ((p.2 : ℝ) * t)) =
        ((∑ m₁ ∈ S, fejerWeight L m₁ * fejerWeight L (m - m₁) : ℝ) : ℂ) * eC ((m : ℝ) * t) := by
    have hpt : ∀ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = m),
        ((fejerWeight L p.1 : ℝ) : ℂ) * eC ((p.1 : ℝ) * t) *
          (((fejerWeight L p.2 : ℝ) : ℂ) * eC ((p.2 : ℝ) * t)) =
        (((fejerWeight L p.1 * fejerWeight L p.2 : ℝ) : ℂ)) * eC ((m : ℝ) * t) := by
      intro ⟨m₁, m₂⟩ hp
      have hm_eq : m₁ + m₂ = m := (Finset.mem_filter.mp hp).2
      have hphase : eC ((m₁ : ℝ) * t) * eC ((m₂ : ℝ) * t) = eC ((m : ℝ) * t) := by
        rw [← eC_add]
        congr 1
        have : (m₁ : ℝ) + (m₂ : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
        linear_combination t * this
      calc
        ((fejerWeight L m₁ : ℝ) : ℂ) * eC ((m₁ : ℝ) * t) *
            (((fejerWeight L m₂ : ℝ) : ℂ) * eC ((m₂ : ℝ) * t))
            = (((fejerWeight L m₁ : ℝ) : ℂ) * ((fejerWeight L m₂ : ℝ) : ℂ)) *
                (eC ((m₁ : ℝ) * t) * eC ((m₂ : ℝ) * t)) := by ring
        _ = ((fejerWeight L m₁ * fejerWeight L m₂ : ℝ) : ℂ) * eC ((m : ℝ) * t) := by
              rw [hphase]; push_cast; rfl
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
    congr 1
    rw [Complex.ofReal_sum]
    -- Reindex `(S ×ˢ S).filter (m₁ + m₂ = m)` onto `S.filter (m - m₁ ∈ S)`.
    let S' := S.filter (fun m₁ => (m - m₁) ∈ S)
    have hbij :
        ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = m), ((fejerWeight L p.1 * fejerWeight L p.2 : ℝ) : ℂ) =
          ∑ m₁ ∈ S', ((fejerWeight L m₁ * fejerWeight L (m - m₁) : ℝ) : ℂ) := by
      refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
      · intro ⟨m₁, m₂⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, heq⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        have hm2 : m - m₁ = m₂ := by omega
        exact Finset.mem_filter.mpr ⟨h1, hm2 ▸ h2⟩
      · intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        exact Prod.ext hab (by omega)
      · intro m₁ hm₁
        rcases Finset.mem_filter.mp hm₁ with ⟨h1, h2⟩
        exact ⟨(m₁, m - m₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, by omega⟩, rfl⟩
      · intro ⟨m₁, m₂⟩ hp
        have heq := (Finset.mem_filter.mp hp).2
        have hm2 : m - m₁ = m₂ := by omega
        rw [hm2]
    rw [hbij]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun m₁ hm₁ hnot => ?_)
    have hnotS : (m - m₁) ∉ S := fun hmem => hnot (Finset.mem_filter.mpr ⟨hm₁, hmem⟩)
    have hge : ¬ (m - m₁).natAbs < L := by
      intro hlt; apply hnotS; rw [Finset.mem_Icc]; omega
    simp [fejerWeight, hge]
  rw [hinner]
  unfold jacksonCoeff
  push_cast
  field_simp [hnorm_ne]
  rw [mul_comm]

lemma jacksonKernel_continuous {L : ℕ} (hL : 1 ≤ L) : Continuous (jacksonKernel L) := by
  have h1 : Continuous (fun t : ℝ => ((jacksonKernel L t : ℝ) : ℂ)) := by
    simp_rw [jacksonKernel_fourier hL]
    exact continuous_finset_sum _ (fun m _ => continuous_const.mul (eC_continuous m))
  exact Complex.continuous_re.comp h1

private lemma integral_complex_const_mul (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ y in a..b, c * f y = c * ∫ y in a..b, f y := by
  simpa only [smul_eq_mul] using intervalIntegral.integral_smul c f (a := a) (b := b) (μ := volume)

/-- Exact interval integral of `e(m (x - y))` over `y ∈ [α, β]`. -/
lemma integral_eC_sub (m : ℤ) (x α β : ℝ) :
    ∫ y in α..β, eC ((m : ℝ) * (x - y)) =
      if m = 0 then ((β - α : ℝ) : ℂ)
      else ((eC (-(m : ℝ) * α) - eC (-(m : ℝ) * β)) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))) *
        eC ((m : ℝ) * x) := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, eC_zero, ↓reduceIte]
    rw [← Complex.ofReal_one, intervalIntegral.integral_ofReal, intervalIntegral.integral_const,
      smul_eq_mul, mul_one]
  · rw [if_neg hm]
    have hm_c : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have ha_ne : -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 := by
      refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) hm_c)
      exact_mod_cast ne_of_gt Real.pi_pos
    have hrewrite : ∀ y : ℝ, eC ((m : ℝ) * (x - y)) = eC ((m : ℝ) * x) * eC (-(m : ℝ) * y) := by
      intro y
      rw [← eC_add]
      congr 1; ring
    simp_rw [hrewrite]
    rw [integral_complex_const_mul]
    rw [mul_comm]
    congr 1
    -- Compute `∫ y in α..β, e(-m y) = (e(-m α) - e(-m β)) / (2 π i m)`.
    let a : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))
    have hderiv : ∀ y ∈ Set.uIcc α β,
        HasDerivAt (fun y : ℝ => Complex.exp (a * (y : ℂ)) / a) (eC (-(m : ℝ) * y)) y := by
      intro y _
      have hlin : HasDerivAt (fun y : ℝ => a * (y : ℂ)) a y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul a
      have hexp := hlin.cexp
      have hdiv := hexp.div_const a
      refine hdiv.congr_deriv ?_
      rw [mul_div_cancel_right₀ _ ha_ne]
      unfold eC
      congr 1
      dsimp only [a]; push_cast; ring
    have hcont : Continuous (fun y : ℝ => eC (-(m : ℝ) * y)) := by
      simpa using eC_continuous (-m)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hα : Complex.exp (a * (α : ℂ)) = eC (-(m : ℝ) * α) := by
      unfold eC; congr 1; dsimp only [a]; push_cast; ring
    have hβ : Complex.exp (a * (β : ℂ)) = eC (-(m : ℝ) * β) := by
      unfold eC; congr 1; dsimp only [a]; push_cast; ring
    rw [hα, hβ]
    dsimp only [a]
    ring

/-- The Jackson kernel integrates to `1` over any unit interval `[α, α + 1]`. -/
lemma jacksonKernel_integral_unit {L : ℕ} (hL : 1 ≤ L) (α : ℝ) :
    ∫ y in α..(α + 1), jacksonKernel L y = 1 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [jacksonKernel_fourier hL]
  rw [intervalIntegral.integral_finset_sum
    (f := fun m y => ((jacksonCoeff L m : ℝ) : ℂ) * eC ((m : ℝ) * y))
    (fun m _ => (continuous_const.mul (eC_continuous m)).intervalIntegrable α (α + 1))]
  have hterm : ∀ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)),
      (∫ y in α..(α + 1), ((jacksonCoeff L m : ℝ) : ℂ) * eC ((m : ℝ) * y)) =
        if m = 0 then (1 : ℂ) else 0 := by
    intro m _
    rw [integral_complex_const_mul]
    by_cases hm : m = 0
    · subst hm
      simp [jacksonCoeff_zero hL, eC_zero]
    · rw [if_neg hm]
      -- `∫_α^{α+1} e(m y) dy = 0` for `m ≠ 0`.
      have hsub := integral_eC_sub (-m) 0 α (α + 1)
      have heq : (fun y : ℝ => eC (((-m : ℤ) : ℝ) * (0 - y))) = (fun y : ℝ => eC ((m : ℝ) * y)) := by
        ext y; congr 1; push_cast; ring
      rw [heq, if_neg (neg_ne_zero.mpr hm)] at hsub
      have hper : eC (-((-m : ℤ) : ℝ) * (α + 1)) = eC (-((-m : ℤ) : ℝ) * α) := by
        have h1 : -((-m : ℤ) : ℝ) * (α + 1) = -((-m : ℤ) : ℝ) * α + (m : ℝ) := by push_cast; ring
        rw [h1, eC_add_int]
      rw [hper, sub_self, zero_div, zero_mul] at hsub
      rw [hsub, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)) := by
    rw [Finset.mem_Icc]; omega
  simp [h0_mem]

/-- Tail bound for the Jackson kernel: for `L ≥ 1` and `0 < δ ≤ 1/2`,
`∫_{δ}^{1/2} J_L(t) dt ≤ 1 / (12 (L δ)³)` and hence
`∫_{-1/2}^{-δ} J_L + ∫_{δ}^{1/2} J_L ≤ 1 / (6 (L δ)³)`. -/
lemma jackson_tail_bound {L : ℕ} (hL : 1 ≤ L) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2) :
    (∫ t in (-(1 / 2 : ℝ))..(-δ), jacksonKernel L t) +
      (∫ t in δ..(1 / 2 : ℝ), jacksonKernel L t) ≤ 1 / (6 * ((L : ℝ) * δ) ^ 3) := by
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hright : ∫ t in δ..(1 / 2 : ℝ), jacksonKernel L t ≤ 1 / (12 * ((L : ℝ) * δ) ^ 3) := by
    have hpw : ∀ t ∈ Set.uIcc δ (1 / 2 : ℝ), jacksonKernel L t ≤ (1 / (4 * (L : ℝ) ^ 3)) * (1 / t ^ 4) := by
      intro t ht
      rw [Set.uIcc_of_le hδ_le] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
      have hK := fejerKernel_le_inv_sq hL (by rwa [abs_of_pos ht_pos]) (by rw [abs_of_pos ht_pos]; exact ht.2)
      have hK_nn : 0 ≤ fejerKernel L t := by unfold fejerKernel; positivity
      have hK_sq : (fejerKernel L t) ^ 2 ≤ (1 / (4 * (L : ℝ) * t ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hK_nn hK 2
      have hc := jacksonNorm_ge hL
      have hc_pos := jacksonNorm_pos hL
      unfold jacksonKernel
      calc
        (fejerKernel L t) ^ 2 / jacksonNorm L
            ≤ (1 / (4 * (L : ℝ) * t ^ 2)) ^ 2 / ((L : ℝ) / 4) :=
              div_le_div₀ (by positivity) hK_sq (by positivity) hc
        _ = (1 / (4 * (L : ℝ) ^ 3)) * (1 / t ^ 4) := by
              have ht_ne : t ≠ 0 := ne_of_gt ht_pos
              have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hL_rpos
              field_simp [ht_ne, hL_ne]
    have hcont_rhs : ContinuousOn (fun t : ℝ => (1 / (4 * (L : ℝ) ^ 3)) * (1 / t ^ 4)) (Set.uIcc δ (1 / 2 : ℝ)) := by
      rw [Set.uIcc_of_le hδ_le]
      refine ContinuousOn.mul continuousOn_const (continuousOn_const.div (continuousOn_pow 4) ?_)
      intro t ht
      exact pow_ne_zero 4 (ne_of_gt (lt_of_lt_of_le hδ_pos ht.1))
    have hint_le := intervalIntegral.integral_mono_on hδ_le
      ((jacksonKernel_continuous hL).intervalIntegrable (μ := volume) _ _)
      (hcont_rhs.intervalIntegrable)
      (fun t ht => hpw t (by rwa [Set.uIcc_of_le hδ_le]))
    have hint_inv4 : ∫ t in δ..(1 / 2 : ℝ), (1 / t ^ 4) = 1 / (3 * δ ^ 3) - 8 / 3 := by
      have hderiv : ∀ t ∈ Set.uIcc δ (1 / 2 : ℝ),
          HasDerivAt (fun x : ℝ => -((3 * x ^ 3)⁻¹)) (1 / t ^ 4) t := by
        intro t ht
        rw [Set.uIcc_of_le hδ_le] at ht
        have ht_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ_pos ht.1)
        have h3 : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (3 * (3 * t ^ 2)) t := by
          simpa using (hasDerivAt_pow 3 t).const_mul (3 : ℝ)
        have hinv : HasDerivAt (fun x : ℝ => -((3 * x ^ 3)⁻¹)) _ t := (h3.inv (by positivity)).neg
        refine hinv.congr_deriv ?_
        field_simp [ht_ne]
      have hcont4 : ContinuousOn (fun t : ℝ => 1 / t ^ 4) (Set.uIcc δ (1 / 2 : ℝ)) := by
        rw [Set.uIcc_of_le hδ_le]
        exact continuousOn_const.div (continuousOn_pow 4)
          (fun t ht => pow_ne_zero 4 (ne_of_gt (lt_of_lt_of_le hδ_pos ht.1)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont4.intervalIntegrable]
      have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
      field_simp [hδ_ne]
      ring
    calc
      ∫ t in δ..(1 / 2 : ℝ), jacksonKernel L t
          ≤ ∫ t in δ..(1 / 2 : ℝ), (1 / (4 * (L : ℝ) ^ 3)) * (1 / t ^ 4) := hint_le
      _ = (1 / (4 * (L : ℝ) ^ 3)) * (∫ t in δ..(1 / 2 : ℝ), (1 / t ^ 4)) :=
            intervalIntegral.integral_const_mul _ _
      _ = (1 / (4 * (L : ℝ) ^ 3)) * (1 / (3 * δ ^ 3) - 8 / 3) := by rw [hint_inv4]
      _ ≤ (1 / (4 * (L : ℝ) ^ 3)) * (1 / (3 * δ ^ 3)) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / (12 * ((L : ℝ) * δ) ^ 3) := by ring
  have hleft : ∫ t in (-(1 / 2 : ℝ))..(-δ), jacksonKernel L t =
      ∫ t in δ..(1 / 2 : ℝ), jacksonKernel L t := by
    have hcomp := intervalIntegral.integral_comp_neg (f := jacksonKernel L) (a := -(1 / 2 : ℝ)) (b := -δ)
    simp only [neg_neg, jacksonKernel_even] at hcomp
    exact hcomp
  rw [hleft]
  have h2 : (2 : ℝ) * (1 / (12 * ((L : ℝ) * δ) ^ 3)) = 1 / (6 * ((L : ℝ) * δ) ^ 3) := by ring
  linarith

/-- Periodic convolution `S_{α,β,L}(x) = ∫_α^β J_L(x - y) dy` expressed as a finite
trigonometric polynomial of degree `≤ 2L`. -/
def jacksonConv (α β : ℝ) (L : ℕ) (x : ℝ) : ℝ :=
  ∫ y in α..β, jacksonKernel L (x - y)

/-- Fourier coefficient of `jacksonConv α β L`. -/
def jacksonConvCoeff (α β : ℝ) (L : ℕ) (m : ℤ) : ℂ :=
  if m = 0 then ((β - α : ℝ) : ℂ)
  else ((jacksonCoeff L m : ℝ) : ℂ) *
    ((eC (-(m : ℝ) * α) - eC (-(m : ℝ) * β)) / (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)))

lemma jacksonConv_fourier (α β : ℝ) {L : ℕ} (hL : 1 ≤ L) (x : ℝ) :
    ((jacksonConv α β L x : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)),
        jacksonConvCoeff α β L m * eC ((m : ℝ) * x) := by
  unfold jacksonConv
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [jacksonKernel_fourier hL]
  rw [intervalIntegral.integral_finset_sum
    (f := fun m y => ((jacksonCoeff L m : ℝ) : ℂ) * eC ((m : ℝ) * (x - y)))]
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [integral_complex_const_mul ((jacksonCoeff L m : ℝ) : ℂ) (fun y : ℝ => eC ((m : ℝ) * (x - y))),
      integral_eC_sub]
    unfold jacksonConvCoeff
    split_ifs with hm
    · subst hm; simp [jacksonCoeff_zero hL, eC_zero]
    · ring
  · intro m _
    have hcont : Continuous (fun y : ℝ => ((jacksonCoeff L m : ℝ) : ℂ) * eC ((m : ℝ) * (x - y))) := by
      unfold eC; fun_prop
    exact hcont.intervalIntegrable _ _

lemma jacksonConvCoeff_norm_le (α β : ℝ) {L : ℕ} (hL : 1 ≤ L) {m : ℤ} (hm : m ≠ 0) :
    ‖jacksonConvCoeff α β L m‖ ≤ 1 / (m.natAbs : ℝ) := by
  unfold jacksonConvCoeff
  rw [if_neg hm, norm_mul, norm_div]
  have hj := jacksonCoeff_bounds hL m
  have hj_norm : ‖((jacksonCoeff L m : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hj.1]
    exact hj.2
  have hnum : ‖eC (-(m : ℝ) * α) - eC (-(m : ℝ) * β)‖ ≤ 2 := by
    calc
      ‖eC (-(m : ℝ) * α) - eC (-(m : ℝ) * β)‖
          ≤ ‖eC (-(m : ℝ) * α)‖ + ‖eC (-(m : ℝ) * β)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eC, norm_eC]; norm_num
  have hden : ‖2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)‖ = 2 * Real.pi * (m.natAbs : ℝ) := by
    rw [norm_mul, norm_mul, norm_mul]
    simp [Complex.norm_I, abs_of_pos Real.pi_pos]
  rw [hden]
  have hm_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
  have hpi_ge1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  calc
    ‖((jacksonCoeff L m : ℝ) : ℂ)‖ * (‖eC (-(m : ℝ) * α) - eC (-(m : ℝ) * β)‖ / (2 * Real.pi * (m.natAbs : ℝ)))
        ≤ 1 * (2 / (2 * Real.pi * (m.natAbs : ℝ))) := by
          exact mul_le_mul hj_norm (div_le_div_of_nonneg_right hnum (by positivity))
            (by positivity) zero_le_one
    _ = 1 / (Real.pi * (m.natAbs : ℝ)) := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hm_pos]
    _ ≤ 1 / (1 * (m.natAbs : ℝ)) := by
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hpi_ge1 (le_of_lt hm_pos))
    _ = 1 / (m.natAbs : ℝ) := by rw [one_mul]

/-- Basic bounds `0 ≤ jacksonConv α β L x ≤ 1` whenever `α ≤ β ≤ α + 1`. -/
lemma jacksonConv_bounds {α β : ℝ} (hαβ : α ≤ β) (hβα : β ≤ α + 1) {L : ℕ} (hL : 1 ≤ L) (x : ℝ) :
    0 ≤ jacksonConv α β L x ∧ jacksonConv α β L x ≤ 1 := by
  unfold jacksonConv
  have hcont : Continuous (fun y : ℝ => jacksonKernel L (x - y)) :=
    (jacksonKernel_continuous hL).comp (continuous_const.sub continuous_id)
  constructor
  · exact intervalIntegral.integral_nonneg hαβ (fun y _ => jacksonKernel_nonneg hL _)
  · have hle : ∫ y in α..β, jacksonKernel L (x - y) ≤ ∫ y in α..(α + 1), jacksonKernel L (x - y) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) α β) (hcont.intervalIntegrable (μ := volume) β (α + 1))
      have htail : 0 ≤ ∫ y in β..(α + 1), jacksonKernel L (x - y) :=
        intervalIntegral.integral_nonneg hβα (fun y _ => jacksonKernel_nonneg hL _)
      linarith
    have hunit : ∫ y in α..(α + 1), jacksonKernel L (x - y) = 1 := by
      have hsub := intervalIntegral.integral_comp_sub_left (f := jacksonKernel L) x (a := α) (b := α + 1)
      have h1 : x - (α + 1) + 1 = x - α := by ring
      rw [hsub, ← h1]
      exact jacksonKernel_integral_unit hL (x - (α + 1))
    linarith

/-- Lower bound for `jacksonConv` when `x` lies inside `[α + δ, β - δ] (mod 1)`. -/
lemma jacksonConv_ge_of_mem {α β δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    {L : ℕ} (hL : 1 ≤ L)
    {x : ℝ} {k : ℤ} (hx1 : α + δ ≤ x + (k : ℝ)) (hx2 : x + (k : ℝ) ≤ β - δ) :
    1 - 1 / (6 * ((L : ℝ) * δ) ^ 3) ≤ jacksonConv α β L x := by
  set y₀ : ℝ := x + (k : ℝ)
  have hper : jacksonConv α β L x = ∫ y in α..β, jacksonKernel L (y₀ - y) := by
    unfold jacksonConv
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    have h1 : y₀ - y = (x - y) + (k : ℝ) := by dsimp only [y₀]; ring
    rw [h1, jacksonKernel_periodic]
  rw [hper]
  have hcont : Continuous (fun y : ℝ => jacksonKernel L (y₀ - y)) :=
    (jacksonKernel_continuous hL).comp (continuous_const.sub continuous_id)
  have hsub_int : ∫ y in (y₀ - δ)..(y₀ + δ), jacksonKernel L (y₀ - y) ≤
      ∫ y in α..β, jacksonKernel L (y₀ - y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) α (y₀ - δ)) (hcont.intervalIntegrable (μ := volume) (y₀ - δ) (y₀ + δ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) α (y₀ + δ)) (hcont.intervalIntegrable (μ := volume) (y₀ + δ) β)
    have hnn1 : 0 ≤ ∫ y in α..(y₀ - δ), jacksonKernel L (y₀ - y) :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => jacksonKernel_nonneg hL _)
    have hnn2 : 0 ≤ ∫ y in (y₀ + δ)..β, jacksonKernel L (y₀ - y) :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => jacksonKernel_nonneg hL _)
    linarith
  have hshift : ∫ y in (y₀ - δ)..(y₀ + δ), jacksonKernel L (y₀ - y) =
      ∫ t in (-δ)..δ, jacksonKernel L t := by
    have h := intervalIntegral.integral_comp_sub_left (f := jacksonKernel L) y₀ (a := y₀ - δ) (b := y₀ + δ)
    have h1 : y₀ - (y₀ + δ) = -δ := by ring
    have h2 : y₀ - (y₀ - δ) = δ := by ring
    rwa [h1, h2] at h
  have hfull : ∫ t in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), jacksonKernel L t = 1 := by
    have h := jacksonKernel_integral_unit hL (-(1 / 2 : ℝ))
    have heq : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rwa [heq] at h
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    ((jacksonKernel_continuous hL).intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (-δ))
    ((jacksonKernel_continuous hL).intervalIntegrable (μ := volume) (-δ) δ)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    ((jacksonKernel_continuous hL).intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) δ)
    ((jacksonKernel_continuous hL).intervalIntegrable (μ := volume) δ (1 / 2 : ℝ))
  have htail := jackson_tail_bound hL hδ_pos hδ_le
  linarith

/-- Upper bound for `jacksonConv` when `x` lies outside `(α - δ, β + δ) (mod 1)`. -/
lemma jacksonConv_le_of_not_mem {α β δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    {L : ℕ} (hL : 1 ≤ L)
    {x : ℝ} (hnot : ∀ k : ℤ, ¬ (α - δ < x + (k : ℝ) ∧ x + (k : ℝ) < β + δ)) :
    jacksonConv α β L x ≤ 1 / (6 * ((L : ℝ) * δ) ^ 3) := by
  -- Pick `y₀ = x + k ∈ [β + δ, β + δ + 1)` via `Int.floor`.
  -- Since `hnot (k - 1)` says `¬ (α - δ < y₀ - 1 ∧ y₀ - 1 < β + δ)` and `y₀ - 1 < β + δ`,
  -- we immediately get `y₀ ≤ α - δ + 1`.
  set k : ℤ := -⌊x - (β + δ)⌋
  set y₀ : ℝ := x + (k : ℝ)
  have hy₀_ge : β + δ ≤ y₀ := by
    have := Int.floor_le (x - (β + δ))
    dsimp only [y₀, k]; push_cast; linarith
  have hy₀_lt : y₀ < β + δ + 1 := by
    have := Int.lt_floor_add_one (x - (β + δ))
    dsimp only [y₀, k]; push_cast; linarith
  have hy₀_le : y₀ ≤ α - δ + 1 := by
    have hnot' := hnot (k - 1)
    have hlt' : x + ((k - 1 : ℤ) : ℝ) < β + δ := by push_cast; dsimp only [y₀] at hy₀_lt; linarith
    by_contra hgt
    push Not at hgt
    apply hnot'
    refine ⟨?_, hlt'⟩
    push_cast; dsimp only [y₀] at hgt; linarith
  -- Now `y ∈ [α, β]` implies `y₀ - y ∈ [δ, 1 - δ]`!
  have hper : jacksonConv α β L x = ∫ t in (y₀ - β)..(y₀ - α), jacksonKernel L t := by
    unfold jacksonConv
    have h1 : (∫ y in α..β, jacksonKernel L (x - y)) = ∫ y in α..β, jacksonKernel L (y₀ - y) := by
      refine intervalIntegral.integral_congr (fun y _ => ?_)
      have : y₀ - y = (x - y) + (k : ℝ) := by dsimp only [y₀]; ring
      rw [this, jacksonKernel_periodic]
    rw [h1]
    exact intervalIntegral.integral_comp_sub_left (f := jacksonKernel L) y₀ (a := α) (b := β)
  rw [hper]
  have hcont := jacksonKernel_continuous hL
  have hsub_int : ∫ t in (y₀ - β)..(y₀ - α), jacksonKernel L t ≤
      ∫ t in δ..(1 - δ), jacksonKernel L t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) δ (y₀ - β))
      (hcont.intervalIntegrable (μ := volume) (y₀ - β) (y₀ - α))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) δ (y₀ - α))
      (hcont.intervalIntegrable (μ := volume) (y₀ - α) (1 - δ))
    have hnn1 : 0 ≤ ∫ t in δ..(y₀ - β), jacksonKernel L t :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => jacksonKernel_nonneg hL _)
    have hnn2 : 0 ≤ ∫ t in (y₀ - α)..(1 - δ), jacksonKernel L t :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => jacksonKernel_nonneg hL _)
    linarith
  have hsplit : ∫ t in δ..(1 - δ), jacksonKernel L t =
      (∫ t in (-(1 / 2 : ℝ))..(-δ), jacksonKernel L t) + (∫ t in δ..(1 / 2 : ℝ), jacksonKernel L t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) δ (1 / 2 : ℝ))
      (hcont.intervalIntegrable (μ := volume) (1 / 2 : ℝ) (1 - δ))
    have hshift : ∫ t in (1 / 2 : ℝ)..(1 - δ), jacksonKernel L t =
        ∫ t in (-(1 / 2 : ℝ))..(-δ), jacksonKernel L t := by
      have hcomp := intervalIntegral.integral_comp_add_right (f := jacksonKernel L) (1 : ℝ)
        (a := -(1 / 2 : ℝ)) (b := -δ)
      have heq : (fun t : ℝ => jacksonKernel L (t + 1)) = jacksonKernel L := by
        ext t; simpa using jacksonKernel_periodic L t 1
      rw [heq] at hcomp
      have ha : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      have hb : -δ + 1 = 1 - δ := by ring
      rw [ha, hb] at hcomp
      exact hcomp.symm
    linarith
  exact le_trans hsub_int (by rw [hsplit]; exact jackson_tail_bound hL hδ_pos hδ_le)

/-- 1D finite trigonometric majorant and minorant of degree `≤ 2L` for any torus interval
`[α, β]` of length `ℓ = β - α ∈ [0, 1]` and any `L ≥ 3`. -/
theorem trig_majorant_minorant_1d {L : ℕ} (hL : 3 ≤ L) {α β : ℝ}
    (hαβ : α ≤ β) (hβα : β - α ≤ 1)
    {P : ℝ → Prop} [DecidablePred P]
    (hP_open : ∀ x : ℝ, (∃ k : ℤ, α < x + (k : ℝ) ∧ x + (k : ℝ) < β) → P x)
    (hP_closed : ∀ x : ℝ, P x → ∃ k : ℤ, α ≤ x + (k : ℝ) ∧ x + (k : ℝ) ≤ β) :
    ∃ (cP cM : ℤ → ℂ),
      (∀ x : ℝ, 0 ≤ (∑ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)), cP m * eC ((m : ℝ) * x)).re) ∧
      (∀ x : ℝ,
        (∑ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)), cM m * eC ((m : ℝ) * x)).re ≤
          (if P x then (1 : ℝ) else 0)) ∧
      (∀ x : ℝ,
        (if P x then (1 : ℝ) else 0) ≤
          (∑ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)), cP m * eC ((m : ℝ) * x)).re) ∧
      ((cP 0).re - (β - α) ≤ 3 * (L : ℝ) ^ (-(3 : ℝ) / 4)) ∧
      (0 ≤ (cP 0).re - (β - α)) ∧
      ((β - α) - (cM 0).re ≤ 3 * (L : ℝ) ^ (-(3 : ℝ) / 4)) ∧
      (0 ≤ (β - α) - (cM 0).re) ∧
      (∀ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)),
        ‖cP m‖ ≤ (5 / 2 : ℝ) / (max 1 m.natAbs : ℝ)) ∧
      (∀ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)),
        ‖cM m‖ ≤ (1 : ℝ) / (max 1 m.natAbs : ℝ)) := by
  have hL1 : 1 ≤ L := by omega
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  set δ : ℝ := (L : ℝ) ^ (-(3 : ℝ) / 4)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hL_rpos _
  -- `L ≥ 3` implies `L^(3/4) ≥ 2`, i.e., `δ ≤ 1/2`.
  have hL34_ge2 : (2 : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := by
    have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hpow4 : (2 : ℝ) ^ (4 : ℕ) ≤ ((L : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((L : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul (le_of_lt hL_rpos)]
      have h1 : (3 : ℝ) / 4 * (4 : ℕ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h1, Real.rpow_natCast]
      have h3 : (3 : ℝ) ^ (3 : ℕ) ≤ (L : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hL3 3
      norm_num at h3 ⊢
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4
  have hδ_le : δ ≤ 1 / 2 := by
    have hinv : δ = ((L : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
      dsimp only [δ]
      rw [← Real.rpow_neg (le_of_lt hL_rpos)]
      congr 1; norm_num
    rw [hinv, one_div]
    exact inv_anti₀ (by norm_num) hL34_ge2
  set ε : ℝ := 1 / (6 * ((L : ℝ) * δ) ^ 3)
  have hLδ_eq : (L : ℝ) * δ = (L : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp only [δ]
    conv_lhs => arg 1; rw [← Real.rpow_one (L : ℝ)]
    rw [← Real.rpow_add hL_rpos]
    congr 1; norm_num
  have hε_eq : ε = δ / 6 := by
    dsimp only [ε]
    rw [hLδ_eq, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (le_of_lt hL_rpos)]
    have h34 : (1 : ℝ) / 4 * (3 : ℕ) = (3 : ℝ) / 4 := by norm_num
    rw [h34]
    have hinv : δ = ((L : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
      dsimp only [δ]; rw [← Real.rpow_neg (le_of_lt hL_rpos)]; congr 1; norm_num
    rw [hinv]
    have hne : (L : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := ne_of_gt (by positivity)
    field_simp [hne]
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hε_le_half : ε ≤ 1 / 2 := by rw [hε_eq]; linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mε_ge_half : 1 / 2 ≤ 1 - ε := by linarith
  -- Construct majorant `cP`: constant `1` if `β - α + 2 δ ≥ 1`, else `(1 - ε)⁻¹ * jacksonConv (α - δ) (β + δ) L`.
  let cP : ℤ → ℂ :=
    if β - α + 2 * δ ≥ 1 then (fun m => if m = 0 then (1 : ℂ) else 0)
    else (fun m => (((1 - ε)⁻¹ : ℝ) : ℂ) * jacksonConvCoeff (α - δ) (β + δ) L m)
  -- Construct minorant `cM`: constant `0` if `β - α ≤ 2 δ`, else `jacksonConv (α + δ) (β - δ) L - ε`.
  let cM : ℤ → ℂ :=
    if β - α ≤ 2 * δ then (fun _ => 0)
    else (fun m => jacksonConvCoeff (α + δ) (β - δ) L m - (if m = 0 then (ε : ℂ) else 0))
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)) := by
    rw [Finset.mem_Icc]; omega
  -- Evaluate sums of `cP` and `cM`.
  have hsum_cP : ∀ x : ℝ,
      (∑ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)), cP m * eC ((m : ℝ) * x)).re =
        if β - α + 2 * δ ≥ 1 then 1 else (1 - ε)⁻¹ * jacksonConv (α - δ) (β + δ) L x := by
    intro x
    dsimp only [cP]
    split_ifs with hbig
    · have : ∑ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)),
          (if m = 0 then (1 : ℂ) else 0) * eC ((m : ℝ) * x) = 1 := by
        have hpt : ∀ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)),
            (if m = 0 then (1 : ℂ) else 0) * eC ((m : ℝ) * x) = if m = 0 then 1 else 0 := by
          intro m _; split_ifs with hm <;> simp [hm, eC_zero]
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
        simp [h0_mem]
      rw [this]; simp
    · simp_rw [mul_assoc, ← Finset.mul_sum, ← jacksonConv_fourier (α - δ) (β + δ) hL1 x]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hsum_cM : ∀ x : ℝ,
      (∑ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)), cM m * eC ((m : ℝ) * x)).re =
        if β - α ≤ 2 * δ then 0 else jacksonConv (α + δ) (β - δ) L x - ε := by
    intro x
    dsimp only [cM]
    split_ifs with hsmall
    · simp
    · simp_rw [sub_mul, Finset.sum_sub_distrib, ← jacksonConv_fourier (α + δ) (β - δ) hL1 x]
      have hε_sum : ∑ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)),
          (if m = 0 then (ε : ℂ) else 0) * eC ((m : ℝ) * x) = (ε : ℂ) := by
        have hpt : ∀ m ∈ Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ)),
            (if m = 0 then (ε : ℂ) else 0) * eC ((m : ℝ) * x) = if m = 0 then (ε : ℂ) else 0 := by
          intro m _; split_ifs with hm <;> simp [hm, eC_zero]
        rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
        simp [h0_mem]
      rw [hε_sum, ← Complex.ofReal_sub, Complex.ofReal_re]
  refine ⟨cP, cM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `cP` nonnegative
    intro x; rw [hsum_cP x]
    split_ifs with hbig
    · norm_num
    · have hbd := jacksonConv_bounds (α := α - δ) (β := β + δ) (by linarith) (by linarith) hL1 x
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1mε_pos)) hbd.1
  · -- `cM ≤ 1_P`
    intro x; rw [hsum_cM x]
    by_cases hsmall : β - α ≤ 2 * δ <;> by_cases hPx : P x <;> simp only [hsmall, hPx, ↓reduceIte]
    · norm_num
    · norm_num
    · have hbd := jacksonConv_bounds (α := α + δ) (β := β - δ) (by linarith) (by linarith) hL1 x
      linarith
    · have hnot : ∀ k : ℤ, ¬ ((α + δ) - δ < x + (k : ℝ) ∧ x + (k : ℝ) < (β - δ) + δ) := by
        intro k hk
        apply hPx
        exact hP_open x ⟨k, by linarith, by linarith⟩
      have hle := jacksonConv_le_of_not_mem (α := α + δ) (β := β - δ) (δ := δ)
        hδ_pos hδ_le hL1 hnot
      linarith
  · -- `1_P ≤ cP`
    intro x; rw [hsum_cP x]
    by_cases hPx : P x <;> by_cases hbig : β - α + 2 * δ ≥ 1 <;> simp only [hPx, hbig, ↓reduceIte]
    · norm_num
    · obtain ⟨k, hk1, hk2⟩ := hP_closed x hPx
      have hge := jacksonConv_ge_of_mem (α := α - δ) (β := β + δ) (δ := δ)
        hδ_pos hδ_le hL1 (x := x) (k := k) (by linarith) (by linarith)
      rw [one_le_inv_mul₀ h1mε_pos]
      exact hge
    · norm_num
    · have hbd := jacksonConv_bounds (α := α - δ) (β := β + δ) (by linarith) (by linarith) hL1 x
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1mε_pos)) hbd.1
  · -- `(cP 0).re - (β - α) ≤ 3 δ`
    dsimp only [cP]
    by_cases hbig : β - α + 2 * δ ≥ 1
    · simp only [hbig, ↓reduceIte, Complex.one_re]; linarith
    · simp only [hbig, ↓reduceIte, jacksonConvCoeff, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hnum : (β - α + 2 * δ) - (β - α) * (1 - ε) ≤ (13 / 6 : ℝ) * δ := by
        have : (β - α) * ε ≤ 1 * (δ / 6) := by
          rw [hε_eq]; exact mul_le_mul_of_nonneg_right hβα (by positivity)
        linarith
      have hden_ge : (11 / 12 : ℝ) ≤ 1 - ε := by rw [hε_eq]; linarith
      have h1 : (1 - ε)⁻¹ * ((β + δ) - (α - δ)) - (β - α) =
          ((β - α + 2 * δ) - (β - α) * (1 - ε)) / (1 - ε) := by
        field_simp [ne_of_gt h1mε_pos]; ring
      rw [h1, div_le_iff₀ h1mε_pos]
      nlinarith
  · -- `0 ≤ (cP 0).re - (β - α)`
    dsimp only [cP]
    by_cases hbig : β - α + 2 * δ ≥ 1
    · simp only [hbig, ↓reduceIte, Complex.one_re]; linarith
    · simp only [hbig, ↓reduceIte, jacksonConvCoeff, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h1 : (β - α) * (1 - ε) ≤ (β + δ) - (α - δ) := by nlinarith
      have : (β - α) ≤ (1 - ε)⁻¹ * ((β + δ) - (α - δ)) := by
        rw [inv_mul_eq_div, le_div_iff₀ h1mε_pos]; exact h1
      linarith
  · -- `(β - α) - (cM 0).re ≤ 3 δ`
    dsimp only [cM]
    by_cases hsmall : β - α ≤ 2 * δ
    · simp only [hsmall, ↓reduceIte, Complex.zero_re]; linarith
    · simp only [hsmall, ↓reduceIte, jacksonConvCoeff, ← Complex.ofReal_sub, Complex.ofReal_re]
      rw [hε_eq]; linarith
  · -- `0 ≤ (β - α) - (cM 0).re`
    dsimp only [cM]
    by_cases hsmall : β - α ≤ 2 * δ
    · simp only [hsmall, ↓reduceIte, Complex.zero_re]; linarith
    · simp only [hsmall, ↓reduceIte, jacksonConvCoeff, ← Complex.ofReal_sub, Complex.ofReal_re]
      linarith
  · -- `‖cP m‖ ≤ (5/2) / max(1, |m|)`
    intro m _
    dsimp only [cP]
    by_cases hbig : β - α + 2 * δ ≥ 1 <;> by_cases hm0 : m = 0 <;> simp only [hbig, hm0, ↓reduceIte]
    · norm_num
    · simp only [norm_zero]; positivity
    · simp only [jacksonConvCoeff, ↓reduceIte, ← Complex.ofReal_mul, Complex.norm_real]
      have hnn : 0 ≤ (1 - ε)⁻¹ * ((β + δ) - (α - δ)) := by
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1mε_pos)) (by linarith)
      rw [Real.norm_of_nonneg hnn]
      simp only [Int.natAbs_zero, Nat.cast_zero, max_eq_left zero_le_one, div_one]
      have hden_ge : (11 / 12 : ℝ) ≤ 1 - ε := by rw [hε_eq]; linarith
      rw [inv_mul_eq_div, div_le_iff₀ h1mε_pos]
      nlinarith
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt h1mε_pos))]
      have hinv_le : (1 - ε)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ h1mε_pos (by norm_num)]
        linarith
      have hcoeff := jacksonConvCoeff_norm_le (α - δ) (β + δ) hL1 hm0
      have hm_ge1 : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm0
      rw [max_eq_right hm_ge1]
      calc
        (1 - ε)⁻¹ * ‖jacksonConvCoeff (α - δ) (β + δ) L m‖
            ≤ 2 * (1 / (m.natAbs : ℝ)) := mul_le_mul hinv_le hcoeff (norm_nonneg _) (by norm_num)
        _ ≤ (5 / 2 : ℝ) / (m.natAbs : ℝ) := by
            have hm_pos : (0 : ℝ) < (m.natAbs : ℝ) := lt_of_lt_of_le zero_lt_one hm_ge1
            rw [mul_one_div, div_le_div_iff_of_pos_right hm_pos]
            norm_num
  · -- `‖cM m‖ ≤ 1 / max(1, |m|)`
    intro m _
    dsimp only [cM]
    by_cases hsmall : β - α ≤ 2 * δ <;> by_cases hm0 : m = 0 <;> simp only [hsmall, hm0, ↓reduceIte]
    · simp only [norm_zero]; positivity
    · simp only [norm_zero]; positivity
    · simp only [jacksonConvCoeff, ↓reduceIte, ← Complex.ofReal_sub, Complex.norm_real,
        Int.natAbs_zero, Nat.cast_zero, max_eq_left zero_le_one, div_one]
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [sub_zero]
      have hm_ge1 : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm0
      rw [max_eq_right hm_ge1]
      exact jacksonConvCoeff_norm_le (α + δ) (β - δ) hL1 hm0

/-!
## Section 4: Unconditional 2D Finite-Frequency Erdős–Turán–Koksma Inequality
-/

/-- Purely algebraic 2D minorant identity (valid even when `f₁⁻, f₂⁻` are negative!):
if `f₁⁻ ≤ a ≤ f₁⁺`, `f₂⁻ ≤ b ≤ f₂⁺`, and `0 ≤ a, b, f₁⁺, f₂⁺`, then
`f₁⁻ f₂⁺ + f₁⁺ f₂⁻ - f₁⁺ f₂⁺ ≤ a b ≤ f₁⁺ f₂⁺`. -/
lemma rect_indicator_sandwich {a b f₁M f₁P f₂M f₂P : ℝ}
    (hb0 : 0 ≤ b) (hf₁P0 : 0 ≤ f₁P) (hf₂P0 : 0 ≤ f₂P)
    (h1M : f₁M ≤ a) (h1P : a ≤ f₁P) (h2M : f₂M ≤ b) (h2P : b ≤ f₂P) :
    f₁M * f₂P + f₁P * f₂M - f₁P * f₂P ≤ a * b ∧ a * b ≤ f₁P * f₂P := by
  constructor
  · have hident : a * b - (f₁M * f₂P + f₁P * f₂M - f₁P * f₂P) =
        (f₁P - a) * (f₂P - b) + (a - f₁M) * f₂P + f₁P * (b - f₂M) := by ring
    have hnn : 0 ≤ (f₁P - a) * (f₂P - b) + (a - f₁M) * f₂P + f₁P * (b - f₂M) := by
      have h1 : 0 ≤ (f₁P - a) * (f₂P - b) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (a - f₁M) * f₂P := mul_nonneg (by linarith) hf₂P0
      have h3 : 0 ≤ f₁P * (b - f₂M) := mul_nonneg hf₁P0 (by linarith)
      linarith
    linarith
  · exact mul_le_mul h1P h2P hb0 hf₁P0

/-- Unconditional 2D finite-frequency Erdős–Turán–Koksma discrepancy inequality:
for any finite point set `A`, any two torus intervals `[α₁, β₁]` and `[α₂, β₂]` of lengths
`ℓ₁, ℓ₂ ∈ [0, 1]`, any predicates `P₁, P₂` sandwiched between the open and closed torus intervals,
and any integer `L ≥ 3`,
`|#{a ∈ A : P₁(x a) ∧ P₂(y a)} - |A| · ℓ₁ · ℓ₂|`
  `≤ 25 · |A| · L^(-3/4) + 12 · ∑_{(m, n) ∈ [-2L, 2L]² \ {(0,0)}} (max(1,|m|) max(1,|n|))⁻¹ ‖∑_{a ∈ A} e(m x_a + n y_a)‖`. -/
theorem torus_rect_discrepancy_2d_ETK {ι : Type*} (A : Finset ι) (x y : ι → ℝ)
    {L : ℕ} (hL : 3 ≤ L)
    {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ ≤ β₁) (h1len : β₁ - α₁ ≤ 1)
    (h2 : α₂ ≤ β₂) (h2len : β₂ - α₂ ≤ 1)
    {P₁ P₂ : ℝ → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (hP₁_open : ∀ t : ℝ, (∃ k : ℤ, α₁ < t + (k : ℝ) ∧ t + (k : ℝ) < β₁) → P₁ t)
    (hP₁_closed : ∀ t : ℝ, P₁ t → ∃ k : ℤ, α₁ ≤ t + (k : ℝ) ∧ t + (k : ℝ) ≤ β₁)
    (hP₂_open : ∀ t : ℝ, (∃ k : ℤ, α₂ < t + (k : ℝ) ∧ t + (k : ℝ) < β₂) → P₂ t)
    (hP₂_closed : ∀ t : ℝ, P₂ t → ∃ k : ℤ, α₂ ≤ t + (k : ℝ) ∧ t + (k : ℝ) ≤ β₂) :
    let B := Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ))
    |((A.filter (fun a => P₁ (x a) ∧ P₂ (y a))).card : ℝ) -
        (A.card : ℝ) * (β₁ - α₁) * (β₂ - α₂)| ≤
      25 * (A.card : ℝ) * (L : ℝ) ^ (-(3 : ℝ) / 4) +
        12 * ∑ mn ∈ (B ×ˢ B).erase (0, 0),
          ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ))) *
            ‖∑ a ∈ A, eC ((mn.1 : ℝ) * x a + (mn.2 : ℝ) * y a)‖ := by
  intro B
  obtain ⟨c1P, c1M, h1P_nn, h1M_le, h1P_ge, h1P0_ub, h1P0_lb, h1M0_ub, h1M0_lb, h1P_bd, h1M_bd⟩ :=
    trig_majorant_minorant_1d hL h1 h1len hP₁_open hP₁_closed
  obtain ⟨c2P, c2M, h2P_nn, h2M_le, h2P_ge, h2P0_ub, h2P0_lb, h2M0_ub, h2M0_lb, h2P_bd, h2M_bd⟩ :=
    trig_majorant_minorant_1d hL h2 h2len hP₂_open hP₂_closed
  -- Auxiliary: for any `f, g : ℤ → ℂ`, evaluating `∑_{a ∈ A} (∑_m f m e(m x_a)).re * (∑_n g n e(n y_a)).re`
  -- when both trigonometric polynomials are real-valued!
  -- Actually, notice `trig_majorant_minorant_1d` produces REAL sums (wait: we only exposed `.re`!).
  -- Even better: for ANY `u, v : ℂ`, `u.re * v.re` equals `(u * v).re` whenever `u.im = 0` or `v.im = 0`.
  -- Wait: here we didn't export `im = 0` from `trig_majorant_minorant_1d`, so use `(u.re * v.re)` via
  -- `u.re = (u + conj u)/2`! Wait: `∑_m c m e(m t)` IS real ONLY if `conj (c m) = c (-m)`.
  -- Instead, notice `u.re * v.re = ((u * v + u * conj v) / 2).re`!
  -- EVEN BETTER: check `∑_{m,n} (c1 m * c2 n * e(m x + n y) + c1 m * conj(c2 n) * e(m x - n y)) / 2`!
  -- Let's check: `conj (∑_n g n e(n y)) = ∑_n conj(g n) e(-n y) = ∑_n conj(g (-n)) e(n y)`!
  -- Since `B = Icc (-2L) (2L)` is symmetric (`n ∈ B ↔ -n ∈ B`), replacing `n ↦ -n` leaves `B` invariant
  -- AND leaves `max 1 n.natAbs` invariant!!
  have hre_mul : ∀ (f g : ℤ → ℂ) (K₁ K₂ : ℝ), 0 ≤ K₁ → 0 ≤ K₂ →
      (∀ m ∈ B, ‖f m‖ ≤ K₁ / (max 1 m.natAbs : ℝ)) →
      (∀ n ∈ B, ‖g n‖ ≤ K₂ / (max 1 n.natAbs : ℝ)) →
      |∑ a ∈ A, (∑ m ∈ B, f m * eC ((m : ℝ) * x a)).re * (∑ n ∈ B, g n * eC ((n : ℝ) * y a)).re -
          (A.card : ℝ) * ((f 0).re * (g 0).re)| ≤
        (K₁ * K₂) * ∑ mn ∈ (B ×ˢ B).erase (0, 0),
          ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ))) *
            ‖∑ a ∈ A, eC ((mn.1 : ℝ) * x a + (mn.2 : ℝ) * y a)‖ := by
    intro f g K₁ K₂ hK1 hK2 hf hg
    have h0_mem : (0 : ℤ) ∈ B := by dsimp only [B]; rw [Finset.mem_Icc]; omega
    have h00_mem : ((0 : ℤ), (0 : ℤ)) ∈ B ×ˢ B := Finset.mem_product.mpr ⟨h0_mem, h0_mem⟩
    -- Define symmetrized 2D coefficients `h(m, n) = (f m * g n + f m * conj(g (-n))) / 2`?
    -- Wait: `(u.re * v.re) = (1/2) * (u * v + u * conj v).re`? Check:
    -- `u * v + u * conj v = u * (v + conj v) = u * (2 v.re)`, whose `.re` is `2 u.re * v.re`!
    -- YES!! `u.re * v.re = ((u * v + u * starRingEnd ℂ v) / 2).re` for ALL `u, v : ℂ`!
    -- Wait: at `(0, 0)`, `((f 0 * g 0 + f 0 * conj (g 0)) / 2).re = (f 0).re * (g 0).re`!
    -- Check that! `(f 0 * (g 0 + conj (g 0)) / 2).re = (f 0 * (g 0).re).re = (f 0).re * (g 0).re`!!
    have hsym_pt : ∀ a : ι,
        (∑ m ∈ B, f m * eC ((m : ℝ) * x a)).re * (∑ n ∈ B, g n * eC ((n : ℝ) * y a)).re =
          (∑ mn ∈ B ×ˢ B,
            ((f mn.1 * g mn.2 + f mn.1 * starRingEnd ℂ (g (-mn.2))) / 2) *
              eC ((mn.1 : ℝ) * x a + (mn.2 : ℝ) * y a)).re := by
      intro a
      set u := ∑ m ∈ B, f m * eC ((m : ℝ) * x a)
      set v := ∑ n ∈ B, g n * eC ((n : ℝ) * y a)
      have huv : u.re * v.re = ((u * v + u * starRingEnd ℂ v) / 2).re := by
        simp [Complex.mul_re, Complex.add_re, Complex.conj_re, Complex.conj_im]
      rw [huv]
      congr 1
      have hconj_v : starRingEnd ℂ v = ∑ n ∈ B, starRingEnd ℂ (g (-n)) * eC ((n : ℝ) * y a) := by
        dsimp only [v]
        rw [map_sum]
        refine Finset.sum_nbij (fun n => -n) ?_ ?_ ?_ ?_
        · intro n hn; dsimp only [B] at hn ⊢; rw [Finset.mem_Icc] at hn ⊢; omega
        · intro a₁ _ a₂ _ h; dsimp only at h; omega
        · intro n hn
          rw [Finset.mem_coe] at hn
          refine ⟨-n, Finset.mem_coe.mpr ?_, neg_neg n⟩
          dsimp only [B] at hn ⊢; rw [Finset.mem_Icc] at hn ⊢; omega
        · intro n _
          rw [map_mul, neg_neg, ← eC_neg]
          congr 2; push_cast; ring
      have hsum_eq : u * v + u * starRingEnd ℂ v =
          u * (∑ n ∈ B, (g n + starRingEnd ℂ (g (-n))) * eC ((n : ℝ) * y a)) := by
        rw [← mul_add, hconj_v, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun n _ => by ring)
      rw [hsum_eq]
      dsimp only [u]
      rw [Finset.sum_mul, Finset.sum_div]
      simp_rw [Finset.mul_sum, Finset.sum_div]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl (fun ⟨m, n⟩ _ => ?_)
      rw [eC_add]
      ring
    simp_rw [hsym_pt]
    rw [← Complex.re_sum, Finset.sum_comm]
    -- Split off `(0, 0)` from `B ×ˢ B`.
    rw [← Finset.add_sum_erase _ _ h00_mem, Complex.add_re]
    have h00_val :
        (∑ _a ∈ A, ((f 0 * g 0 + f 0 * starRingEnd ℂ (g (-0))) / 2) *
          eC (((0 : ℤ) : ℝ) * x _a + ((0 : ℤ) : ℝ) * y _a)).re =
        (A.card : ℝ) * ((f 0).re * (g 0).re) := by
      have hterm0 : ∀ a ∈ A,
          ((f 0 * g 0 + f 0 * starRingEnd ℂ (g (-0))) / 2) *
            eC (((0 : ℤ) : ℝ) * x a + ((0 : ℤ) : ℝ) * y a) =
          (f 0 * g 0 + f 0 * starRingEnd ℂ (g 0)) / 2 := by
        intro a _
        simp [eC_zero]
      rw [Finset.sum_congr rfl hterm0, Finset.sum_const, nsmul_eq_mul, ← Complex.ofReal_natCast,
        Complex.re_ofReal_mul]
      congr 1
      simp [Complex.mul_re, Complex.add_re, Complex.conj_re, Complex.conj_im]
    rw [h00_val, add_sub_cancel_left]
    -- Bound the remaining sum over `(B ×ˢ B).erase (0, 0)`.
    calc
      |(∑ mn ∈ (B ×ˢ B).erase (0, 0),
          ∑ a ∈ A, ((f mn.1 * g mn.2 + f mn.1 * starRingEnd ℂ (g (-mn.2))) / 2) *
            eC ((mn.1 : ℝ) * x a + (mn.2 : ℝ) * y a)).re|
          ≤ ‖∑ mn ∈ (B ×ˢ B).erase (0, 0),
              ((f mn.1 * g mn.2 + f mn.1 * starRingEnd ℂ (g (-mn.2))) / 2) *
                ∑ a ∈ A, eC ((mn.1 : ℝ) * x a + (mn.2 : ℝ) * y a)‖ := by
            have hfac : ∀ mn ∈ (B ×ˢ B).erase (0, 0),
                ∑ a ∈ A, ((f mn.1 * g mn.2 + f mn.1 * starRingEnd ℂ (g (-mn.2))) / 2) *
                  eC ((mn.1 : ℝ) * x a + (mn.2 : ℝ) * y a) =
                ((f mn.1 * g mn.2 + f mn.1 * starRingEnd ℂ (g (-mn.2))) / 2) *
                  ∑ a ∈ A, eC ((mn.1 : ℝ) * x a + (mn.2 : ℝ) * y a) := fun _ _ => (Finset.mul_sum _ _ _).symm
            rw [Finset.sum_congr rfl hfac]
            exact Complex.abs_re_le_norm _
      _ ≤ ∑ mn ∈ (B ×ˢ B).erase (0, 0),
            ‖((f mn.1 * g mn.2 + f mn.1 * starRingEnd ℂ (g (-mn.2))) / 2)‖ *
              ‖∑ a ∈ A, eC ((mn.1 : ℝ) * x a + (mn.2 : ℝ) * y a)‖ := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun _ _ => by rw [norm_mul]))
      _ ≤ ∑ mn ∈ (B ×ˢ B).erase (0, 0),
            ((K₁ * K₂) * ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ)))) *
              ‖∑ a ∈ A, eC ((mn.1 : ℝ) * x a + (mn.2 : ℝ) * y a)‖ := by
            refine Finset.sum_le_sum (fun ⟨m, n⟩ hmn => ?_)
            have hmem := Finset.mem_product.mp (Finset.mem_of_mem_erase hmn)
            have hneg_n : -n ∈ B := by
              have hn := hmem.2; dsimp only [B] at hn ⊢; rw [Finset.mem_Icc] at hn ⊢; omega
            have hf_m := hf m hmem.1
            have hg_n := hg n hmem.2
            have hg_nn : ‖starRingEnd ℂ (g (-n))‖ ≤ K₂ / (max 1 n.natAbs : ℝ) := by
              rw [RCLike.norm_conj]
              simpa [Int.natAbs_neg] using hg (-n) hneg_n
            have hcoeff : ‖(f m * g n + f m * starRingEnd ℂ (g (-n))) / 2‖ ≤
                (K₁ * K₂) * ((1 : ℝ) / ((max 1 m.natAbs : ℝ) * (max 1 n.natAbs : ℝ))) := by
              rw [norm_div, Complex.norm_ofNat]
              have htri := norm_add_le (f m * g n) (f m * starRingEnd ℂ (g (-n)))
              rw [norm_mul, norm_mul] at htri
              have h1 : ‖f m‖ * ‖g n‖ ≤ (K₁ / (max 1 m.natAbs : ℝ)) * (K₂ / (max 1 n.natAbs : ℝ)) :=
                mul_le_mul hf_m hg_n (norm_nonneg _) (by positivity)
              have h2 : ‖f m‖ * ‖starRingEnd ℂ (g (-n))‖ ≤
                  (K₁ / (max 1 m.natAbs : ℝ)) * (K₂ / (max 1 n.natAbs : ℝ)) :=
                mul_le_mul hf_m hg_nn (norm_nonneg _) (by positivity)
              have hrhs : (K₁ / (max 1 m.natAbs : ℝ)) * (K₂ / (max 1 n.natAbs : ℝ)) =
                  (K₁ * K₂) * ((1 : ℝ) / ((max 1 m.natAbs : ℝ) * (max 1 n.natAbs : ℝ))) := by ring
              linarith
            exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ = (K₁ * K₂) * ∑ mn ∈ (B ×ˢ B).erase (0, 0),
            ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ))) *
              ‖∑ a ∈ A, eC ((mn.1 : ℝ) * x a + (mn.2 : ℝ) * y a)‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun _ _ => by ring)
  -- Apply `hre_mul` to `(c1P, c2P)`, `(c1M, c2P)`, `(c1P, c2M)`.
  set S_exp : ℝ := ∑ mn ∈ (B ×ˢ B).erase (0, 0),
    ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ))) *
      ‖∑ a ∈ A, eC ((mn.1 : ℝ) * x a + (mn.2 : ℝ) * y a)‖
  have hS_exp_nn : 0 ≤ S_exp := Finset.sum_nonneg (fun _ _ => by positivity)
  have hPP := hre_mul c1P c2P (5 / 2) (5 / 2) (by norm_num) (by norm_num) h1P_bd h2P_bd
  have hMP := hre_mul c1M c2P 1 (5 / 2) (by norm_num) (by norm_num) h1M_bd h2P_bd
  have hPM := hre_mul c1P c2M (5 / 2) 1 (by norm_num) (by norm_num) h1P_bd h2M_bd
  -- Pointwise sandwich on `A` using `rect_indicator_sandwich`.
  have hcount_eq :
      ((A.filter (fun a => P₁ (x a) ∧ P₂ (y a))).card : ℝ) =
        ∑ a ∈ A, (if P₁ (x a) then (1 : ℝ) else 0) * (if P₂ (y a) then (1 : ℝ) else 0) := by
    have hpt : ∀ a ∈ A,
        (if P₁ (x a) then (1 : ℝ) else 0) * (if P₂ (y a) then (1 : ℝ) else 0) =
          if (P₁ (x a) ∧ P₂ (y a)) then (1 : ℝ) else 0 := by
      intro a _
      by_cases h1a : P₁ (x a) <;> by_cases h2a : P₂ (y a) <;> simp [h1a, h2a]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  set sumPP : ℝ := ∑ a ∈ A, (∑ m ∈ B, c1P m * eC ((m : ℝ) * x a)).re * (∑ n ∈ B, c2P n * eC ((n : ℝ) * y a)).re
  set sumMP : ℝ := ∑ a ∈ A, (∑ m ∈ B, c1M m * eC ((m : ℝ) * x a)).re * (∑ n ∈ B, c2P n * eC ((n : ℝ) * y a)).re
  set sumPM : ℝ := ∑ a ∈ A, (∑ m ∈ B, c1P m * eC ((m : ℝ) * x a)).re * (∑ n ∈ B, c2M n * eC ((n : ℝ) * y a)).re
  have hupper : ((A.filter (fun a => P₁ (x a) ∧ P₂ (y a))).card : ℝ) ≤ sumPP := by
    rw [hcount_eq]
    refine Finset.sum_le_sum (fun a _ => ?_)
    exact (rect_indicator_sandwich (by split_ifs <;> norm_num)
      (h1P_nn (x a)) (h2P_nn (y a)) (h1M_le (x a)) (h1P_ge (x a)) (h2M_le (y a)) (h2P_ge (y a))).2
  have hlower : sumMP + sumPM - sumPP ≤ ((A.filter (fun a => P₁ (x a) ∧ P₂ (y a))).card : ℝ) := by
    rw [hcount_eq]
    have hcomb : sumMP + sumPM - sumPP =
        ∑ a ∈ A, ((∑ m ∈ B, c1M m * eC ((m : ℝ) * x a)).re * (∑ n ∈ B, c2P n * eC ((n : ℝ) * y a)).re +
          (∑ m ∈ B, c1P m * eC ((m : ℝ) * x a)).re * (∑ n ∈ B, c2M n * eC ((n : ℝ) * y a)).re -
          (∑ m ∈ B, c1P m * eC ((m : ℝ) * x a)).re * (∑ n ∈ B, c2P n * eC ((n : ℝ) * y a)).re) := by
      dsimp only [sumMP, sumPM, sumPP]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [hcomb]
    refine Finset.sum_le_sum (fun a _ => ?_)
    exact (rect_indicator_sandwich (by split_ifs <;> norm_num)
      (h1P_nn (x a)) (h2P_nn (y a)) (h1M_le (x a)) (h1P_ge (x a)) (h2M_le (y a)) (h2P_ge (y a))).1
  -- Mean error bounds: `L^(-3/4) ≤ 1/2`, so `(c1P 0).re, (c2P 0).re ≤ 5/2`.
  set δ : ℝ := (L : ℝ) ^ (-(3 : ℝ) / 4)
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hL_rpos _
  have hδ_le : δ ≤ 1 / 2 := by
    have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hL34 : (2 : ℝ) ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := by
      have hpow4 : (2 : ℝ) ^ (4 : ℕ) ≤ ((L : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((L : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul (le_of_lt hL_rpos)]
        have h1' : (3 : ℝ) / 4 * (4 : ℕ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [h1', Real.rpow_natCast]
        have h3 : (3 : ℝ) ^ (3 : ℕ) ≤ (L : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hL3 3
        norm_num at h3 ⊢
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4
    have hinv : δ = ((L : ℝ) ^ ((3 : ℝ) / 4))⁻¹ := by
      dsimp only [δ]; rw [← Real.rpow_neg (le_of_lt hL_rpos)]; congr 1; norm_num
    rw [hinv, one_div]
    exact inv_anti₀ (by norm_num) hL34
  have hℓ1_nn : 0 ≤ β₁ - α₁ := by linarith
  have hℓ2_nn : 0 ≤ β₂ - α₂ := by linarith
  have hc1P0_le : (c1P 0).re ≤ 5 / 2 := by linarith
  have hc2P0_le : (c2P 0).re ≤ 5 / 2 := by linarith
  have hmean_up : (c1P 0).re * (c2P 0).re - (β₁ - α₁) * (β₂ - α₂) ≤ 25 * δ := by
    have hident : (c1P 0).re * (c2P 0).re - (β₁ - α₁) * (β₂ - α₂) =
        ((c1P 0).re - (β₁ - α₁)) * (c2P 0).re + (β₁ - α₁) * ((c2P 0).re - (β₂ - α₂)) := by ring
    rw [hident]
    nlinarith
  have hmean_lo : (β₁ - α₁) * (β₂ - α₂) -
      ((c1M 0).re * (c2P 0).re + (c1P 0).re * (c2M 0).re - (c1P 0).re * (c2P 0).re) ≤ 25 * δ := by
    have hident : (β₁ - α₁) * (β₂ - α₂) -
        ((c1M 0).re * (c2P 0).re + (c1P 0).re * (c2M 0).re - (c1P 0).re * (c2P 0).re) =
        ((c1P 0).re - (β₁ - α₁)) * ((c2P 0).re - (β₂ - α₂)) +
        ((β₁ - α₁) - (c1M 0).re) * (c2P 0).re +
        (c1P 0).re * ((β₂ - α₂) - (c2M 0).re) := by ring
    rw [hident]
    nlinarith
  have hPP' := abs_le.mp hPP
  have hMP' := abs_le.mp hMP
  have hPM' := abs_le.mp hPM
  rw [abs_le]
  constructor
  · -- Lower discrepancy bound
    have h1 : (A.card : ℝ) * ((β₁ - α₁) * (β₂ - α₂) -
        ((c1M 0).re * (c2P 0).re + (c1P 0).re * (c2M 0).re - (c1P 0).re * (c2P 0).re)) ≤
        (A.card : ℝ) * (25 * δ) := mul_le_mul_of_nonneg_left hmean_lo (by positivity)
    linarith [hlower, h1, hPP'.2, hMP'.1, hPM'.1, hS_exp_nn]
  · -- Upper discrepancy bound
    have h1 : (A.card : ℝ) * ((c1P 0).re * (c2P 0).re - (β₁ - α₁) * (β₂ - α₂)) ≤
        (A.card : ℝ) * (25 * δ) := mul_le_mul_of_nonneg_left hmean_up (by positivity)
    linarith [hupper, h1, hPP'.2, hS_exp_nn]

/-!
## Section 5: Fixed-`u` Concrete Rectangle Discrepancy on `R_u`
-/

/-- Elementary log-squared bound: `(3 + 2 log u)² ≤ 100000 · u^(1/40)` for all `u ≥ 1`. -/
lemma three_add_two_log_sq_le_rpow {u : ℕ} (hu : 1 ≤ u) :
    (3 + 2 * Real.log (u : ℝ)) ^ 2 ≤ 100000 * (u : ℝ) ^ ((1 : ℝ) / 40) := by
  have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le zero_lt_one hu_ge1
  have hlog_le : Real.log (u : ℝ) ≤ 80 * (u : ℝ) ^ ((1 : ℝ) / 80) := by
    have h1 : Real.log ((u : ℝ) ^ ((1 : ℝ) / 80)) ≤ (u : ℝ) ^ ((1 : ℝ) / 80) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos _)
    rw [Real.log_rpow hu_pos] at h1
    linarith
  have hu80_ge1 : (1 : ℝ) ≤ (u : ℝ) ^ ((1 : ℝ) / 80) := Real.one_le_rpow hu_ge1 (by norm_num)
  have hlin : 3 + 2 * Real.log (u : ℝ) ≤ 163 * (u : ℝ) ^ ((1 : ℝ) / 80) := by linarith
  have hnn : 0 ≤ 3 + 2 * Real.log (u : ℝ) := by
    have : 0 ≤ Real.log (u : ℝ) := Real.log_nonneg hu_ge1
    linarith
  have hsq : (3 + 2 * Real.log (u : ℝ)) ^ 2 ≤ (163 * (u : ℝ) ^ ((1 : ℝ) / 80)) ^ 2 :=
    pow_le_pow_left₀ hnn hlin 2
  have hrpow_sq : ((u : ℝ) ^ ((1 : ℝ) / 80)) ^ 2 = (u : ℝ) ^ ((1 : ℝ) / 40) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hu_pos)]
    norm_num
  calc
    (3 + 2 * Real.log (u : ℝ)) ^ 2 ≤ 163 ^ 2 * ((u : ℝ) ^ ((1 : ℝ) / 80)) ^ 2 := by
      simpa [mul_pow] using hsq
    _ = 26569 * (u : ℝ) ^ ((1 : ℝ) / 40) := by rw [hrpow_sq]; norm_num
    _ ≤ 100000 * (u : ℝ) ^ ((1 : ℝ) / 40) := by
      have : 0 ≤ (u : ℝ) ^ ((1 : ℝ) / 40) := by positivity
      linarith

/-- **Main Theorem (Astra Assignment #1 — Fixed-`u` Concrete Rectangle Discrepancy on `R_u`):**
There exists an absolute constant `C₀ > 0` such that for EVERY `u, S ≥ 1` with `S` squarefree,
every `u₀, c₀, v₀, d₀, H : ℤ` with `(S, |H|) = 1`, `u ≡ u₀ (mod S)`, `u₀ d₀ - c₀ v₀ ≡ H (mod S)`,
and EVERY pair of torus intervals `[α₁, β₁]`, `[α₂, β₂]` of lengths `≤ 1` (with any open/closed
endpoint predicates `P₁, P₂` sandwiched between the open and closed torus intervals),
the concrete discrepancy of `localRoots u S c₀ v₀ d₀ H` on `P₁ × P₂` satisfies

  `|#{(c, v) ∈ R_u : P₁(c / (u S)) ∧ P₂(v / (u S))} - |R_u| · (β₁ - α₁) · (β₂ - α₂)|`
    `≤ C₀ · u^(7/8) · S² · gcd(u, |H|)^(1/4)`. -/
theorem fixed_u_rect_discrepancy_Ru :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {u S : ℕ} [NeZero u] [NeZero S] {u₀ c₀ v₀ d₀ H : ℤ},
        Squarefree S →
        Nat.Coprime S H.natAbs →
        (u : ZMod S) = (u₀ : ZMod S) →
        ((u₀ * d₀ - c₀ * v₀ : ℤ) : ZMod S) = (H : ZMod S) →
        ∀ {α₁ β₁ α₂ β₂ : ℝ}, α₁ ≤ β₁ → β₁ - α₁ ≤ 1 → α₂ ≤ β₂ → β₂ - α₂ ≤ 1 →
        ∀ {P₁ P₂ : ℝ → Prop} [DecidablePred P₁] [DecidablePred P₂],
          (∀ t : ℝ, (∃ k : ℤ, α₁ < t + (k : ℝ) ∧ t + (k : ℝ) < β₁) → P₁ t) →
          (∀ t : ℝ, P₁ t → ∃ k : ℤ, α₁ ≤ t + (k : ℝ) ∧ t + (k : ℝ) ≤ β₁) →
          (∀ t : ℝ, (∃ k : ℤ, α₂ < t + (k : ℝ) ∧ t + (k : ℝ) < β₂) → P₂ t) →
          (∀ t : ℝ, P₂ t → ∃ k : ℤ, α₂ ≤ t + (k : ℝ) ∧ t + (k : ℝ) ≤ β₂) →
          |(((localRoots u S c₀ v₀ d₀ H).filter
              (fun cv => P₁ ((cv.1.val : ℝ) / ((u * S : ℕ) : ℝ)) ∧
                P₂ ((cv.2.val : ℝ) / ((u * S : ℕ) : ℝ)))).card : ℝ) -
              ((localRoots u S c₀ v₀ d₀ H).card : ℝ) * (β₁ - α₁) * (β₂ - α₂)| ≤
            C₀ * (u : ℝ) ^ ((7 : ℝ) / 8) * (S : ℝ) ^ 2 *
              ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨C₁, hC₁_pos, hexp⟩ := exp_sum_Ru_power_bound
  refine ⟨100 + 1200000 * C₁, by positivity, ?_⟩
  intro u S _ _ u₀ c₀ v₀ d₀ H hS_sqf hSH hu_mod hdet0 α₁ β₁ α₂ β₂ h1 h1len h2 h2len
    P₁ P₂ _ _ hP₁_open hP₁_closed hP₂_open hP₂_closed
  set A := localRoots u S c₀ v₀ d₀ H
  set h := Nat.gcd u H.natAbs
  have hu_pos : 0 < u := NeZero.pos u
  have hu_rpos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast NeZero.pos S
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left H.natAbs hu_pos
  have hS2_ge1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
  have hh14_ge1 : (1 : ℝ) ≤ (h : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hh_ge1 (by norm_num)
  -- Exact cardinality upper bound `|R_u| ≤ u` from `card_Ru_eq`.
  have hcardA_le_u : (A.card : ℝ) ≤ (u : ℝ) := by
    have hcard := RootCountAndLineEquidist.card_Ru_eq (u := u) (S := S)
      (u₀ := u₀) (c₀ := c₀) (v₀ := v₀) (d₀ := d₀) (H := H) hS_sqf hSH hu_mod hdet0
    rw [hcard]
    have hprod_le : ∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
      refine Finset.prod_le_one (fun p hp => ?_) (fun p _ => ?_)
      · have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).one_le
        have : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hp_ge1
        linarith
      · have : 0 ≤ (1 : ℝ) / (p : ℝ) := by positivity
        linarith
    calc
      (u : ℝ) * ∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ))
          ≤ (u : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (u : ℝ) := mul_one _
  -- Split between small `u < 6^5 = 7776` (trivial bound) and large `u ≥ 7776` (2D ETK at `L = ⌊⌊u^(1/5)⌋/2⌋`).
  by_cases hu_small : u < 7776
  · have hfilt_le : ((A.filter (fun cv => P₁ ((cv.1.val : ℝ) / ((u * S : ℕ) : ℝ)) ∧
        P₂ ((cv.2.val : ℝ) / ((u * S : ℕ) : ℝ)))).card : ℝ) ≤ (A.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    have hprod_le1 : (β₁ - α₁) * (β₂ - α₂) ≤ 1 := by nlinarith
    have hprod_nn : 0 ≤ (β₁ - α₁) * (β₂ - α₂) := by nlinarith
    have htriv :
        |(((A.filter (fun cv => P₁ ((cv.1.val : ℝ) / ((u * S : ℕ) : ℝ)) ∧
          P₂ ((cv.2.val : ℝ) / ((u * S : ℕ) : ℝ)))).card : ℝ) -
            (A.card : ℝ) * (β₁ - α₁) * (β₂ - α₂))| ≤ (u : ℝ) := by
      rw [abs_le]
      constructor <;> nlinarith
    have hu18_le : (u : ℝ) ^ ((1 : ℝ) / 8) ≤ 4 := by
      have hu_lt : (u : ℝ) ≤ 4 ^ (8 : ℕ) := by
        have : u ≤ 65536 := by omega
        exact_mod_cast this
      calc
        (u : ℝ) ^ ((1 : ℝ) / 8) ≤ ((4 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) :=
          Real.rpow_le_rpow (by positivity) hu_lt (by norm_num)
        _ = (4 : ℝ) ^ ((8 : ℕ) * ((1 : ℝ) / 8)) := by
            rw [← Real.rpow_natCast (4 : ℝ) 8, ← Real.rpow_mul (by norm_num)]
        _ = 4 := by norm_num
    have hu_split : (u : ℝ) = (u : ℝ) ^ ((1 : ℝ) / 8) * (u : ℝ) ^ ((7 : ℝ) / 8) := by
      rw [← Real.rpow_add hu_rpos]; norm_num
    calc
      |(((A.filter (fun cv => P₁ ((cv.1.val : ℝ) / ((u * S : ℕ) : ℝ)) ∧
          P₂ ((cv.2.val : ℝ) / ((u * S : ℕ) : ℝ)))).card : ℝ) -
            (A.card : ℝ) * (β₁ - α₁) * (β₂ - α₂))|
          ≤ (u : ℝ) := htriv
      _ = (u : ℝ) ^ ((1 : ℝ) / 8) * (u : ℝ) ^ ((7 : ℝ) / 8) := hu_split
      _ ≤ 4 * (u : ℝ) ^ ((7 : ℝ) / 8) := mul_le_mul_of_nonneg_right hu18_le (by positivity)
      _ ≤ (100 + 1200000 * C₁) * (u : ℝ) ^ ((7 : ℝ) / 8) * 1 * 1 := by nlinarith [Real.rpow_pos_of_pos hu_rpos ((7 : ℝ) / 8)]
      _ ≤ (100 + 1200000 * C₁) * (u : ℝ) ^ ((7 : ℝ) / 8) * (S : ℝ) ^ 2 * (h : ℝ) ^ ((1 : ℝ) / 4) := by
            gcongr
  · -- Large case: `u ≥ 7776 = 6^5`, so `T = ⌊u^(1/5)⌋ ≥ 6` and `L = T / 2 ≥ 3`.
    have hu_ge : 7776 ≤ u := Nat.not_lt.mp hu_small
    set T : ℕ := Nat.floor ((u : ℝ) ^ ((1 : ℝ) / 5))
    have hu15_ge6 : (6 : ℝ) ≤ (u : ℝ) ^ ((1 : ℝ) / 5) := by
      have h6 : (6 : ℝ) ^ (5 : ℕ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
      calc
        (6 : ℝ) = ((6 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
          rw [← Real.rpow_natCast (6 : ℝ) 5, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (u : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) h6 (by norm_num)
    have hT_ge6 : 6 ≤ T := Nat.le_floor hu15_ge6
    have hT_le_u15 : (T : ℝ) ≤ (u : ℝ) ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
    set L : ℕ := T / 2
    have hL_ge3 : 3 ≤ L := by omega
    have h2L_le_T : 2 * L ≤ T := Nat.mul_div_le T 2
    have h2L_ge1 : 1 ≤ 2 * L := by omega
    -- Lower bound `(u : ℝ)^(1/5) / 4 ≤ L`: since `T + 1 > u^(1/5)` and `T ≥ 6`, `4 * (T / 2) ≥ T + 1`.
    have hL_ge_u15_4 : (u : ℝ) ^ ((1 : ℝ) / 5) / 4 ≤ (L : ℝ) := by
      have hlt : (u : ℝ) ^ ((1 : ℝ) / 5) < (T : ℝ) + 1 := Nat.lt_floor_add_one _
      have h4L : T + 1 ≤ 4 * L := by omega
      have h4L_r : (T : ℝ) + 1 ≤ 4 * (L : ℝ) := by exact_mod_cast h4L
      linarith
    -- Apply 2D ETK at `L`.
    have hetk := torus_rect_discrepancy_2d_ETK A
      (fun cv => (cv.1.val : ℝ) / ((u * S : ℕ) : ℝ))
      (fun cv => (cv.2.val : ℝ) / ((u * S : ℕ) : ℝ))
      hL_ge3 h1 h1len h2 h2len hP₁_open hP₁_closed hP₂_open hP₂_closed
    dsimp only at hetk
    -- Bound term 1: `25 * |A| * L^(-3/4) ≤ 100 * u^(17/20) ≤ 100 * u^(7/8) * S² * h^(1/4)`.
    have hL_neg34 : (L : ℝ) ^ (-(3 : ℝ) / 4) ≤ 4 * (u : ℝ) ^ (-(3 : ℝ) / 20) := by
      have h1 : (L : ℝ) ^ (-(3 : ℝ) / 4) ≤ ((u : ℝ) ^ ((1 : ℝ) / 5) / 4) ^ (-(3 : ℝ) / 4) := by
        rw [show (-(3 : ℝ) / 4) = -((3 : ℝ) / 4) by norm_num,
          Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hL_ge_u15_4 (by norm_num))
      have h2 : ((u : ℝ) ^ ((1 : ℝ) / 5) / 4) ^ (-(3 : ℝ) / 4) =
          (4 : ℝ) ^ ((3 : ℝ) / 4) * (u : ℝ) ^ (-(3 : ℝ) / 20) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num)]
        have h4eq : -(-(3 : ℝ) / 4) = (3 : ℝ) / 4 := by norm_num
        have hueq : (1 : ℝ) / 5 * (-(3 : ℝ) / 4) = -(3 : ℝ) / 20 := by norm_num
        rw [h4eq, hueq, mul_comm]
      have h4_le : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 4 := by
        calc
          (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := Real.rpow_one 4
      calc
        (L : ℝ) ^ (-(3 : ℝ) / 4) ≤ (4 : ℝ) ^ ((3 : ℝ) / 4) * (u : ℝ) ^ (-(3 : ℝ) / 20) := by
          rwa [← h2]
        _ ≤ 4 * (u : ℝ) ^ (-(3 : ℝ) / 20) := mul_le_mul_of_nonneg_right h4_le (by positivity)
    have hterm1 : 25 * (A.card : ℝ) * (L : ℝ) ^ (-(3 : ℝ) / 4) ≤
        100 * (u : ℝ) ^ ((7 : ℝ) / 8) * (S : ℝ) ^ 2 * (h : ℝ) ^ ((1 : ℝ) / 4) := by
      have hu17 : (u : ℝ) * (u : ℝ) ^ (-(3 : ℝ) / 20) = (u : ℝ) ^ ((17 : ℝ) / 20) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (u : ℝ)]
        rw [← Real.rpow_add hu_rpos]; norm_num
      have hu17_le : (u : ℝ) ^ ((17 : ℝ) / 20) ≤ (u : ℝ) ^ ((7 : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_le hu_ge1 (by norm_num)
      calc
        25 * (A.card : ℝ) * (L : ℝ) ^ (-(3 : ℝ) / 4)
            ≤ 25 * (u : ℝ) * (4 * (u : ℝ) ^ (-(3 : ℝ) / 20)) := by gcongr
        _ = 100 * ((u : ℝ) * (u : ℝ) ^ (-(3 : ℝ) / 20)) := by ring
        _ = 100 * (u : ℝ) ^ ((17 : ℝ) / 20) := by rw [hu17]
        _ ≤ 100 * (u : ℝ) ^ ((7 : ℝ) / 8) * 1 * 1 := by linarith
        _ ≤ 100 * (u : ℝ) ^ ((7 : ℝ) / 8) * (S : ℝ) ^ 2 * (h : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
    -- Bound term 2: apply `hexp` to every `(m, n) ∈ (B ×ˢ B).erase (0, 0)` and sum frequency weights!
    set B := Finset.Icc (-(2 * (L : ℤ))) (2 * (L : ℤ))
    set E_max : ℝ := C₁ * (u : ℝ) ^ ((17 : ℝ) / 20) * (S : ℝ) ^ 2 * (h : ℝ) ^ ((1 : ℝ) / 4)
    have hE_nn : 0 ≤ E_max := by positivity
    have hfreq_bd : ∀ mn ∈ (B ×ˢ B).erase (0, 0),
        ‖∑ cv ∈ A, eC ((mn.1 : ℝ) * ((cv.1.val : ℝ) / ((u * S : ℕ) : ℝ)) +
            (mn.2 : ℝ) * ((cv.2.val : ℝ) / ((u * S : ℕ) : ℝ)))‖ ≤ E_max := by
      intro ⟨m, n⟩ hmn
      have hne0 : m ≠ 0 ∨ n ≠ 0 := by
        have hne := (Finset.mem_erase.mp hmn).1
        by_contra hall
        push Not at hall
        exact hne (Prod.ext hall.1 hall.2)
      have hmem := Finset.mem_product.mp (Finset.mem_of_mem_erase hmn)
      have hm_le : m.natAbs ≤ T := by
        have hm' := Finset.mem_Icc.mp hmem.1; omega
      have hn_le : n.natAbs ≤ T := by
        have hn' := Finset.mem_Icc.mp hmem.2; omega
      have harg : ∀ cv ∈ A,
          (m : ℝ) * ((cv.1.val : ℝ) / ((u * S : ℕ) : ℝ)) +
              (n : ℝ) * ((cv.2.val : ℝ) / ((u * S : ℕ) : ℝ)) =
            (((m * (cv.1.val : ℤ) + n * (cv.2.val : ℤ) : ℤ) : ℝ) / ((u * S : ℕ) : ℝ)) := by
        intro cv _; push_cast; ring
      simp_rw [Finset.sum_congr rfl (fun cv hcv => congrArg eC (harg cv hcv))]
      exact hexp hS_sqf hu_mod hdet0 hT_le_u15 hne0 hm_le hn_le
    have hsum_w :
        ∑ mn ∈ (B ×ˢ B).erase (0, 0),
            ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ))) ≤
          (3 + 2 * Real.log (u : ℝ)) ^ 2 := by
      have h1 : ∑ mn ∈ (B ×ˢ B).erase (0, 0),
          ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ))) ≤
        ∑ mn ∈ B ×ˢ B, ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      have h2 : ∑ mn ∈ B ×ˢ B, ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ))) =
          (∑ m ∈ B, (1 : ℝ) / (max 1 m.natAbs : ℝ)) ^ 2 := by
        rw [Finset.sum_product, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => by ring)
      have h3 : ∑ m ∈ B, (1 : ℝ) / (max 1 m.natAbs : ℝ) ≤ 3 + 2 * Real.log ((2 * L : ℕ) : ℝ) := by
        have hB_eq : B = Finset.Icc (-((2 * L : ℕ) : ℤ)) ((2 * L : ℕ) : ℤ) := by
          dsimp only [B]; push_cast; rfl
        rw [hB_eq]
        exact symm_freq_weight_sum_le h2L_ge1
      have h2L_le_u : ((2 * L : ℕ) : ℝ) ≤ (u : ℝ) := by
        have h2L_r : ((2 * L : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast h2L_le_T
        have hu15_le_u : (u : ℝ) ^ ((1 : ℝ) / 5) ≤ (u : ℝ) := by
          calc
            (u : ℝ) ^ ((1 : ℝ) / 5) ≤ (u : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hu_ge1 (by norm_num)
            _ = (u : ℝ) := Real.rpow_one _
        linarith
      have hlog_le : Real.log ((2 * L : ℕ) : ℝ) ≤ Real.log (u : ℝ) :=
        Real.log_le_log (by exact_mod_cast h2L_ge1) h2L_le_u
      have hsum_nn : 0 ≤ ∑ m ∈ B, (1 : ℝ) / (max 1 m.natAbs : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      exact le_trans h1 (by rw [h2]; exact pow_le_pow_left₀ hsum_nn (by linarith) 2)
    have hterm2 :
        12 * ∑ mn ∈ (B ×ˢ B).erase (0, 0),
          ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ))) *
            ‖∑ cv ∈ A, eC ((mn.1 : ℝ) * ((cv.1.val : ℝ) / ((u * S : ℕ) : ℝ)) +
              (mn.2 : ℝ) * ((cv.2.val : ℝ) / ((u * S : ℕ) : ℝ)))‖ ≤
        1200000 * C₁ * (u : ℝ) ^ ((7 : ℝ) / 8) * (S : ℝ) ^ 2 * (h : ℝ) ^ ((1 : ℝ) / 4) := by
      have hlogsq := three_add_two_log_sq_le_rpow hu_pos
      have hu_exp : (u : ℝ) ^ ((1 : ℝ) / 40) * (u : ℝ) ^ ((17 : ℝ) / 20) = (u : ℝ) ^ ((7 : ℝ) / 8) := by
        rw [← Real.rpow_add hu_rpos]; norm_num
      calc
        12 * ∑ mn ∈ (B ×ˢ B).erase (0, 0),
            ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ))) *
              ‖∑ cv ∈ A, eC ((mn.1 : ℝ) * ((cv.1.val : ℝ) / ((u * S : ℕ) : ℝ)) +
                (mn.2 : ℝ) * ((cv.2.val : ℝ) / ((u * S : ℕ) : ℝ)))‖
            ≤ 12 * ∑ mn ∈ (B ×ˢ B).erase (0, 0),
                ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ))) * E_max := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun mn hmn =>
                mul_le_mul_of_nonneg_left (hfreq_bd mn hmn) (by positivity))) (by norm_num)
        _ = 12 * (∑ mn ∈ (B ×ˢ B).erase (0, 0),
              ((1 : ℝ) / ((max 1 mn.1.natAbs : ℝ) * (max 1 mn.2.natAbs : ℝ)))) * E_max := by
              rw [← Finset.sum_mul]; ring
        _ ≤ 12 * (3 + 2 * Real.log (u : ℝ)) ^ 2 * E_max := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_w (by norm_num)) hE_nn
        _ ≤ 12 * (100000 * (u : ℝ) ^ ((1 : ℝ) / 40)) * E_max := by
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogsq (by norm_num)) hE_nn
        _ = 1200000 * C₁ * ((u : ℝ) ^ ((1 : ℝ) / 40) * (u : ℝ) ^ ((17 : ℝ) / 20)) *
              (S : ℝ) ^ 2 * (h : ℝ) ^ ((1 : ℝ) / 4) := by
              dsimp only [E_max]; ring
        _ = 1200000 * C₁ * (u : ℝ) ^ ((7 : ℝ) / 8) * (S : ℝ) ^ 2 * (h : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [hu_exp]
    linarith

/-- Convenient specialization of `fixed_u_rect_discrepancy_Ru` to ordinary (non-wrapping)
subintervals `[α₁, β₁], [α₂, β₂] ⊆ [0, 1]` directly on the coordinates
`c / (u S) ∈ [0, 1)` and `v / (u S) ∈ [0, 1)` (accepting any endpoint openness via
`in1`, `in2` sandwiched between open and closed intervals in `[0, 1]`). -/
theorem fixed_u_unit_box_discrepancy_Ru :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {u S : ℕ} [NeZero u] [NeZero S] {u₀ c₀ v₀ d₀ H : ℤ},
        Squarefree S →
        Nat.Coprime S H.natAbs →
        (u : ZMod S) = (u₀ : ZMod S) →
        ((u₀ * d₀ - c₀ * v₀ : ℤ) : ZMod S) = (H : ZMod S) →
        ∀ {α₁ β₁ α₂ β₂ : ℝ}, 0 ≤ α₁ → α₁ ≤ β₁ → β₁ ≤ 1 → 0 ≤ α₂ → α₂ ≤ β₂ → β₂ ≤ 1 →
        ∀ {Q₁ Q₂ : ℝ → Prop} [DecidablePred Q₁] [DecidablePred Q₂],
          (∀ t : ℝ, α₁ < t → t < β₁ → Q₁ t) →
          (∀ t : ℝ, Q₁ t → α₁ ≤ t ∧ t ≤ β₁) →
          (∀ t : ℝ, α₂ < t → t < β₂ → Q₂ t) →
          (∀ t : ℝ, Q₂ t → α₂ ≤ t ∧ t ≤ β₂) →
          |(((localRoots u S c₀ v₀ d₀ H).filter
              (fun cv => Q₁ ((cv.1.val : ℝ) / ((u * S : ℕ) : ℝ)) ∧
                Q₂ ((cv.2.val : ℝ) / ((u * S : ℕ) : ℝ)))).card : ℝ) -
              ((localRoots u S c₀ v₀ d₀ H).card : ℝ) * (β₁ - α₁) * (β₂ - α₂)| ≤
            C₀ * (u : ℝ) ^ ((7 : ℝ) / 8) * (S : ℝ) ^ 2 *
              ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨C₀, hC₀_pos, hmain⟩ := fixed_u_rect_discrepancy_Ru
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro u S _ _ u₀ c₀ v₀ d₀ H hS_sqf hSH hu_mod hdet0 α₁ β₁ α₂ β₂ hα1 h1 hβ1 hα2 h2 hβ2
    Q₁ Q₂ _ _ hQ1o hQ1c hQ2o hQ2c
  -- Periodize `Q₁, Q₂` to `P₁, P₂` via `Int.fract`: for `t ∈ [0, 1)`, `Int.fract t = t`!
  let P₁ : ℝ → Prop := fun t => Q₁ (Int.fract t)
  let P₂ : ℝ → Prop := fun t => Q₂ (Int.fract t)
  have hP_open : ∀ {α β : ℝ} {Q : ℝ → Prop}, 0 ≤ α → β ≤ 1 →
      (∀ t, α < t → t < β → Q t) →
      ∀ t : ℝ, (∃ k : ℤ, α < t + (k : ℝ) ∧ t + (k : ℝ) < β) → Q (Int.fract t) := by
    intro α β Q hα hβ hQo t ⟨k, hk1, hk2⟩
    have hfr : Int.fract t = t + (k : ℝ) := by
      have h0 : 0 ≤ t + (k : ℝ) := by linarith
      have h1' : t + (k : ℝ) < 1 := by linarith
      have hfl : ⌊t + (k : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1'⟩
      have hfr1 : Int.fract (t + (k : ℝ)) = t + (k : ℝ) := by
        unfold Int.fract; rw [hfl]; simp
      rw [← hfr1, Int.fract_add_intCast]
    rw [hfr]
    exact hQo _ hk1 hk2
  have hP_closed : ∀ {α β : ℝ} {Q : ℝ → Prop},
      (∀ t, Q t → α ≤ t ∧ t ≤ β) →
      ∀ t : ℝ, Q (Int.fract t) → ∃ k : ℤ, α ≤ t + (k : ℝ) ∧ t + (k : ℝ) ≤ β := by
    intro α β Q hQc t hQt
    refine ⟨-⌊t⌋, ?_⟩
    have heq : t + ((-⌊t⌋ : ℤ) : ℝ) = Int.fract t := by unfold Int.fract; push_cast; ring
    rw [heq]
    exact hQc _ hQt
  have hfilt_eq :
      (localRoots u S c₀ v₀ d₀ H).filter
        (fun cv => Q₁ ((cv.1.val : ℝ) / ((u * S : ℕ) : ℝ)) ∧
          Q₂ ((cv.2.val : ℝ) / ((u * S : ℕ) : ℝ))) =
      (localRoots u S c₀ v₀ d₀ H).filter
        (fun cv => P₁ ((cv.1.val : ℝ) / ((u * S : ℕ) : ℝ)) ∧
          P₂ ((cv.2.val : ℝ) / ((u * S : ℕ) : ℝ))) := by
    haveI : NeZero (u * S) := ⟨mul_ne_zero (NeZero.ne u) (NeZero.ne S)⟩
    have hq_pos : (0 : ℝ) < ((u * S : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (u * S)
    refine Finset.filter_congr (fun cv _ => ?_)
    have hfr1 : Int.fract ((cv.1.val : ℝ) / ((u * S : ℕ) : ℝ)) =
        (cv.1.val : ℝ) / ((u * S : ℕ) : ℝ) := by
      have hlt : (cv.1.val : ℝ) / ((u * S : ℕ) : ℝ) < 1 :=
        (div_lt_one hq_pos).mpr (by exact_mod_cast cv.1.val_lt)
      exact Int.fract_eq_self.mpr ⟨by positivity, hlt⟩
    have hfr2 : Int.fract ((cv.2.val : ℝ) / ((u * S : ℕ) : ℝ)) =
        (cv.2.val : ℝ) / ((u * S : ℕ) : ℝ) := by
      have hlt : (cv.2.val : ℝ) / ((u * S : ℕ) : ℝ) < 1 :=
        (div_lt_one hq_pos).mpr (by exact_mod_cast cv.2.val_lt)
      exact Int.fract_eq_self.mpr ⟨by positivity, hlt⟩
    simp only [P₁, P₂, hfr1, hfr2]
  rw [hfilt_eq]
  exact hmain hS_sqf hSH hu_mod hdet0 h1 (by linarith) h2 (by linarith)
    (hP_open hα1 hβ1 hQ1o) (hP_closed hQ1c) (hP_open hα2 hβ2 hQ2o) (hP_closed hQ2c)

end FixedURectangleDiscrepancy

/-!
## Axiom audit
-/
#print axioms FixedURectangleDiscrepancy.gcd_xi_u_eq
#print axioms FixedURectangleDiscrepancy.exists_gamma_inv_mod_ug
#print axioms FixedURectangleDiscrepancy.exp_sum_Ru_bound_concrete
#print axioms FixedURectangleDiscrepancy.divisor_card_le_C_rpow
#print axioms FixedURectangleDiscrepancy.harmonic_sum_le_one_add_log
#print axioms FixedURectangleDiscrepancy.exp_sum_Ru_power_bound
#print axioms FixedURectangleDiscrepancy.fejerKernel_fourier
#print axioms FixedURectangleDiscrepancy.fejerKernel_le_inv_sq
#print axioms FixedURectangleDiscrepancy.jacksonNorm_ge
#print axioms FixedURectangleDiscrepancy.jacksonKernel_fourier
#print axioms FixedURectangleDiscrepancy.jacksonKernel_integral_unit
#print axioms FixedURectangleDiscrepancy.jackson_tail_bound
#print axioms FixedURectangleDiscrepancy.trig_majorant_minorant_1d
#print axioms FixedURectangleDiscrepancy.torus_rect_discrepancy_2d_ETK
#print axioms FixedURectangleDiscrepancy.fixed_u_rect_discrepancy_Ru
#print axioms FixedURectangleDiscrepancy.fixed_u_unit_box_discrepancy_Ru
