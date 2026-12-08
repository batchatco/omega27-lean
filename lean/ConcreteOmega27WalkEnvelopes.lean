import ConcreteOmega27Dyad
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete Walk Envelopes & Unconditional Single-Dyad Operator Root-Sum Bound (`K = 26`, `Ω = 27`)

This module derives from first principles (using only Mathlib and standard Lean axioms) ALL FOUR
walk-envelope bounds and ALL THREE final budget inequalities remaining as hypotheses in
`ConcreteOmega27Dyad.concreteOmega27Dyad_operator_root_sum`, establishing an unconditional
single-dyad reflected operator root-sum bound on the manuscript's concrete `K = 26` active dyad:

1. **Section 1 — Elementary Divisor & Combinatorial Bounds:**
   - `divisor_card_le_rpow`: for every `ε > 0`, `∃ C > 0, ∀ N ≥ 1, (N.divisors.card : ℝ) ≤ C * N ^ ε`.
   - `nat_choose_le_pow`: `Nat.choose n k ≤ n ^ k`.
   - `pow_div_factorial_le_e_div`: `E ^ B / B! ≤ (Real.exp 1 * E / B) ^ B` for `E ≥ 0, 1 ≤ B`.

2. **Section 2 — Walk-Weight Envelope `W_env` & Empty-Dyad Reduction:**
   - `sum_abs_walkWeight_le`: general `2R`-step induction bounding
     `∑ γ ∈ D.consistentWalks R, |D.walkWeight γ| ≤ D.σ * (#D.rootFiber) * M_step ^ (2 * R)`
     from uniform row and column bounds `M_step` on `|D.symGeomKernel s t|`.
   - `concreteOmega27Dyad_walkWeight_sum_le`: proves `W_env = exp(1212 * L^0.995)` on
     `concreteOmega27Dyad` whenever `d₀ ≤ exp(52 * L^0.497)` and `X ≤ C_X * N`.
   - `concreteOmega27Dyad_root_sum_eq_zero_of_large_d0`: when `exp(52 * L^0.497) < d₀`, every
     `pureGeomKernel` entry vanishes, so `A_op = 0` and the operator root sum is identically `0`.

3. **Section 3 — `hExp1`, `E_exp_sum`, and Boundary-Cube Envelope `B_bdry_max`:**
   - `concreteOmega27Dyad_walkExpH_le_one` (`hExp1`),
   - `concreteOmega27Dyad_exp_sum_le` (`E_exp_sum = 26 * (2 * R + 1)`),
   - `concreteOmega27Dyad_boundaryCubes_le` (`B_bdry_max = exp(400 * L^0.497)` via
     `RootToIntegral2R.boundaryCubes_walk_region_le`).

4. **Section 4 — Tuple & Discrepancy Envelopes (`S_tot_max`, `E_tuple_sum`) at `B = ⌈L^0.996⌉₊`:**
   - `concreteOmega27Dyad_tuple_sum_le`: proves `S_tot_max = exp(628 * L^0.998)` and
     `E_tuple_sum = exp(7 * L^0.998)` on `concreteOmega27Dyad`.

5. **Section 5 — Final Budgets (`hBonf`, `hbdry`, `hdisc`) & Unconditional Single-Dyad Root Sum:**
   - `concreteOmega27Dyad_operator_root_sum_unconditional`: discharges ALL walk-envelope and
     budget hypotheses of `concreteOmega27Dyad_operator_root_sum` at `K = 26`, proving the
     single-dyad reflected determinant-`N` operator root-sum bound
     `∑_{P ∈ primRoots} Re (σ * ⟨u_{(1,0)}, (A_{1, ℓ(P)} A_{1, ℓ(P)}^*)^R u_{(1,0)}⟩) ≤
        ((15 / (π^2 / 6) + 3) * C_M) * d₀ * X * Y * L ^ (-(2 * R * 5.75))`
     directly from the concrete box parameters `(N, U, V, d₀, Y, x, X, L)`.
-/

namespace ConcreteOmega27WalkEnvelopes

open scoped BigOperators InnerProductSpace
open Finset Real MeasureTheory
open ConcreteOmega27AnalyticIngredients
open ConcreteOmega27Dyad
open Goldbach.ReturnMomentOperatorBounds hiding det2 distZ
open Goldbach.ReturnMomentHistory
open Goldbach.ReturnMomentHistory.SlotExpansion
open Goldbach.ReturnMomentHistory.HighRank
open Goldbach.ReturnMomentHistory.FirstExcess
open Goldbach.ReturnMomentHistory.LowRank
open Goldbach.ReturnMomentHistory.UnmodifiedEdge
open Goldbach.ReturnMomentHistory.Proposition44Discharged
open ReflectedOperatorWalkMoment
open RootFiberWalk
open RootCountAndLineEquidist
open RootToIntegral2R
open Proposition45OneEdge
open Lemma31AndCor32Concrete
open GoodStateAndLatticeBox
open Goldbach.ReflectedBlockConjugacy
open ConservativeMinorArcAssembly

noncomputable section

/-! ## Section 1: Elementary Divisor & Combinatorial Bounds -/

section ElementaryBounds

/-- Elementary binomial upper bound `Nat.choose n k ≤ n ^ k`. -/
lemma nat_choose_le_pow (n k : ℕ) : Nat.choose n k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul := Nat.choose_succ_right_eq n k
    have h1 : Nat.choose n (k + 1) * (k + 1) ≤ n ^ (k + 1) * (k + 1) := by
      calc
        Nat.choose n (k + 1) * (k + 1)
            = Nat.choose n k * (n - k) := hmul
        _ ≤ n ^ k * n := Nat.mul_le_mul ih (Nat.sub_le n k)
        _ = n ^ (k + 1) := (pow_succ n k).symm
        _ ≤ n ^ (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos k)

/-- Elementary Stirling-free upper bound `E ^ B / B! ≤ (Real.exp 1 * E / B) ^ B` for `E ≥ 0`, `1 ≤ B`. -/
lemma pow_div_factorial_le_e_div {E : ℝ} (hE : 0 ≤ E) {B : ℕ} (hB : 1 ≤ B) :
    E ^ B / (B.factorial : ℝ) ≤ (Real.exp 1 * E / (B : ℝ)) ^ B := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hfac_pos : (0 : ℝ) < (B.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos B
  have htay : (B : ℝ) ^ B / (B.factorial : ℝ) ≤ Real.exp (B : ℝ) :=
    Real.pow_div_factorial_le_exp (B : ℝ) (le_of_lt hB_pos) B
  have hexpB : Real.exp (B : ℝ) = (Real.exp 1) ^ B := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexpB] at htay
  have hinv : (B.factorial : ℝ)⁻¹ ≤ (Real.exp 1 / (B : ℝ)) ^ B := by
    rw [div_pow, le_div_iff₀ (pow_pos hB_pos B)]
    have h1 := (div_le_iff₀ hfac_pos).mp htay
    have h2 : (B.factorial : ℝ)⁻¹ * (B : ℝ) ^ B = (B : ℝ) ^ B / (B.factorial : ℝ) := by ring
    rw [h2]
    exact (div_le_iff₀ hfac_pos).mpr h1
  calc
    E ^ B / (B.factorial : ℝ) = E ^ B * (B.factorial : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ E ^ B * (Real.exp 1 / (B : ℝ)) ^ B := mul_le_mul_of_nonneg_left hinv (pow_nonneg hE B)
    _ = (Real.exp 1 * E / (B : ℝ)) ^ B := by rw [← mul_pow]; congr 1; ring

/-- Multiplicative divisor split: for any `n ≥ 2` with `p = n.minFac`, `k = n.factorization p`,
and `m = n / p^k`, we have `n = p^k * m`, `1 ≤ m < n`, `p ∉ m.primeFactors`, and
`n.divisors.card ≤ (k + 1) * m.divisors.card`. -/
private lemma card_divisors_split_minFac {n : ℕ} (hn : 2 ≤ n) :
    let p := n.minFac
    let k := n.factorization p
    let m := n / p ^ k
    Nat.Prime p ∧ 1 ≤ k ∧ 1 ≤ m ∧ m < n ∧ n = p ^ k * m ∧
      p ∉ m.primeFactors ∧ m.primeFactors ⊆ n.primeFactors ∧
      n.divisors.card ≤ (k + 1) * m.divisors.card := by
  intro p k m
  have hn0 : n ≠ 0 := by omega
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd hn0 hp_dvd
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
  have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hnm; exact hn0 hnm
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have hm_lt : m < n := by
    calc
      m = 1 * m := (one_mul m).symm
      _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm1
      _ = n := hnm.symm
  have hp_ndvd_m : ¬ (p ∣ m) := by
    intro hpm
    have hdvd_succ : p ^ (k + 1) ∣ n := by
      rw [hnm, pow_succ]
      exact mul_dvd_mul_left (p ^ k) hpm
    exact (Nat.pow_succ_factorization_not_dvd hn0 hp) hdvd_succ
  have hp_not_mem : p ∉ m.primeFactors := fun h => hp_ndvd_m (Nat.dvd_of_mem_primeFactors h)
  have hpf_sub : m.primeFactors ⊆ n.primeFactors := by
    intro q hq
    rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hq_dvd, _⟩
    exact Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd.trans (hnm ▸ dvd_mul_left m (p ^ k)), hn0⟩
  -- Surjective map `(j, b) ↦ p^j * b` from `Finset.range (k + 1) ×ˢ m.divisors` onto `n.divisors`!
  have hsub : n.divisors ⊆ (Finset.range (k + 1) ×ˢ m.divisors).image (fun ab => p ^ ab.1 * ab.2) := by
    intro d hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
    let j : ℕ := d.factorization p
    let b : ℕ := d / p ^ j
    have hpj_dvd : p ^ j ∣ d := Nat.ordProj_dvd d p
    have hdb : d = p ^ j * b := (Nat.mul_div_cancel' hpj_dvd).symm
    have hj_le : j ≤ k := (Nat.factorization_le_iff_dvd hd0 hn0).mpr hd_dvd p
    have hcop_b : Nat.Coprime (p ^ k) b := by
      refine Nat.Coprime.pow_left k ?_
      exact hp.coprime_iff_not_dvd.mpr (fun hpb => by
        have : p ^ (j + 1) ∣ d := by rw [hdb, pow_succ]; exact mul_dvd_mul_left (p ^ j) hpb
        exact (Nat.pow_succ_factorization_not_dvd hd0 hp) this)
    have hb_dvd_n : b ∣ p ^ k * m := by
      rw [← hnm]; exact (hdb ▸ dvd_mul_left b (p ^ j)).trans hd_dvd
    have hb_dvd_m : b ∣ m := hcop_b.symm.dvd_of_dvd_mul_left hb_dvd_n
    refine Finset.mem_image.mpr ⟨(j, b), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), Nat.mem_divisors.mpr ⟨hb_dvd_m, hm0⟩⟩, ?_⟩
    exact hdb.symm
  have hcard : n.divisors.card ≤ (k + 1) * m.divisors.card := by
    calc
      n.divisors.card
          ≤ ((Finset.range (k + 1) ×ˢ m.divisors).image (fun ab => p ^ ab.1 * ab.2)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.range (k + 1) ×ˢ m.divisors).card := Finset.card_image_le
      _ = (k + 1) * m.divisors.card := by rw [Finset.card_product, Finset.card_range]
  exact ⟨hp, hk1, hm1, hm_lt, hnm, hp_not_mem, hpf_sub, hcard⟩

/-- **Classical Elementary Divisor Bound:**
for every `ε > 0`, there exists `C_ε > 0` such that `τ(N) = N.divisors.card ≤ C_ε * N ^ ε`
for all `N ≥ 1`. -/
theorem divisor_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N → (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε := by
  let c : ℝ := min 1 (ε * Real.log 2)
  have hc_pos : 0 < c := lt_min zero_lt_one (mul_pos hε (Real.log_pos (by norm_num)))
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc_le_eps : c ≤ ε * Real.log 2 := min_le_right _ _
  have hcinv_ge1 : 1 ≤ c⁻¹ := (one_le_inv₀ hc_pos).mpr hc_le1
  let P₀ : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  -- Stronger inductive bound with product over small prime factors `p < 2^(1/ε)`.
  have hrec : ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤
        (∏ _p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / ε)), c⁻¹) * (n : ℝ) ^ ε := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn1
      by_cases hn2 : n < 2
      · have hn_eq : n = 1 := by omega
        subst hn_eq
        simp
      · push Not at hn2
        obtain ⟨hp, hk1, hm1, hm_lt, hnm, hp_not_mem, _, hcard⟩ := card_divisors_split_minFac hn2
        set p := n.minFac
        set k := n.factorization p
        set m := n / p ^ k
        have ihm := ih m hm_lt hm1
        have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos k
        have hpow_mul : (n : ℝ) ^ ε = ((p ^ k : ℕ) : ℝ) ^ ε * (m : ℝ) ^ ε := by
          rw [hnm, Nat.cast_mul, Real.mul_rpow (le_of_lt hpk_pos) (le_of_lt hm_pos)]
        have hpf_eq : n.primeFactors = insert p m.primeFactors := by
          ext q
          simp only [Finset.mem_insert, Nat.mem_primeFactors, hnm, ne_eq, mul_eq_zero, not_or]
          constructor
          · rintro ⟨hq_pr, hq_dvd, hne⟩
            rcases hq_pr.dvd_mul.mp hq_dvd with h1 | h2
            · left; exact (Nat.prime_dvd_prime_iff_eq hq_pr hp).mp (hq_pr.dvd_of_dvd_pow h1)
            · right; exact ⟨hq_pr, h2, hne.2⟩
          · rintro (rfl | ⟨hq_pr, hq_dvd, _⟩)
            · refine ⟨hp, dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m,
                pow_ne_zero k hp.ne_zero, by omega⟩
            · exact ⟨hq_pr, dvd_mul_of_dvd_right hq_dvd _, pow_ne_zero k hp.ne_zero, by omega⟩
        by_cases hsmall : (p : ℝ) < (2 : ℝ) ^ (1 / ε)
        · -- Small prime `p < 2^(1/ε)`: `(k + 1) ≤ c⁻¹ * (p^k)^ε`.
          have hpk_eps : (k + 1 : ℝ) ≤ c⁻¹ * ((p ^ k : ℕ) : ℝ) ^ ε := by
            have h2k : (2 : ℝ) ^ (ε * (k : ℝ)) ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
              rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (le_of_lt hp_pos), mul_comm (k : ℝ) ε]
              exact Real.rpow_le_rpow (by norm_num) hp_ge2 (mul_nonneg (le_of_lt hε) (Nat.cast_nonneg k))
            have hexp_ge : 1 + (ε * Real.log 2) * (k : ℝ) ≤ (2 : ℝ) ^ (ε * (k : ℝ)) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
              have h1 := Real.add_one_le_exp (Real.log 2 * (ε * (k : ℝ)))
              linarith
            have hc_mul : c * ((k : ℝ) + 1) ≤ 1 + (ε * Real.log 2) * (k : ℝ) := by
              have h1 : c * (k : ℝ) ≤ (ε * Real.log 2) * (k : ℝ) :=
                mul_le_mul_of_nonneg_right hc_le_eps (Nat.cast_nonneg k)
              linarith
            have hc_le : c * ((k : ℝ) + 1) ≤ ((p ^ k : ℕ) : ℝ) ^ ε := hc_mul.trans (hexp_ge.trans h2k)
            have hmul := mul_le_mul_of_nonneg_left hc_le (inv_nonneg.mpr (le_of_lt hc_pos))
            rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc_pos), one_mul] at hmul
          have hfilt_eq : n.primeFactors.filter (fun q : ℕ => (q : ℝ) < (2 : ℝ) ^ (1 / ε)) =
              insert p (m.primeFactors.filter (fun q : ℕ => (q : ℝ) < (2 : ℝ) ^ (1 / ε))) := by
            rw [hpf_eq, Finset.filter_insert, if_pos hsmall]
          have hp_not_filt : p ∉ m.primeFactors.filter (fun q : ℕ => (q : ℝ) < (2 : ℝ) ^ (1 / ε)) :=
            fun h => hp_not_mem (Finset.mem_filter.mp h).1
          rw [hfilt_eq, Finset.prod_insert hp_not_filt, hpow_mul]
          calc
            (n.divisors.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (m.divisors.card : ℝ) := by exact_mod_cast hcard
            _ ≤ (c⁻¹ * ((p ^ k : ℕ) : ℝ) ^ ε) *
                  ((∏ _q ∈ m.primeFactors.filter (fun q : ℕ => (q : ℝ) < (2 : ℝ) ^ (1 / ε)), c⁻¹) * (m : ℝ) ^ ε) := by
                rw [Nat.cast_add, Nat.cast_one]
                exact mul_le_mul hpk_eps ihm (Nat.cast_nonneg _) (by positivity)
            _ = _ := by ring
        · -- Large prime `p ≥ 2^(1/ε)`: `2 ≤ p^ε`, so `k + 1 ≤ 2^k ≤ (p^k)^ε`!
          push Not at hsmall
          have h2_le_pe : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
            have h1 := Real.rpow_le_rpow (by positivity) hsmall (le_of_lt hε)
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one] at h1
            exact h1
          have hk_le_2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
            have hnat : k + 1 ≤ 2 ^ k := by
              induction k with
              | zero => norm_num
              | succ j ihj =>
                have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
                rw [pow_succ]; omega
            exact_mod_cast hnat
          have hpk_eps : ((k + 1 : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
            calc
              ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := hk_le_2k
              _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) h2_le_pe k
              _ = ((p ^ k : ℕ) : ℝ) ^ ε := by
                    rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℝ) ^ ε) k,
                      ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (le_of_lt hp_pos),
                      ← Real.rpow_mul (le_of_lt hp_pos), mul_comm]
          have hfilt_eq : n.primeFactors.filter (fun q : ℕ => (q : ℝ) < (2 : ℝ) ^ (1 / ε)) =
              m.primeFactors.filter (fun q : ℕ => (q : ℝ) < (2 : ℝ) ^ (1 / ε)) := by
            rw [hpf_eq, Finset.filter_insert, if_neg (not_lt.mpr hsmall)]
          rw [hfilt_eq, hpow_mul]
          calc
            (n.divisors.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (m.divisors.card : ℝ) := by exact_mod_cast hcard
            _ ≤ ((p ^ k : ℕ) : ℝ) ^ ε *
                  ((∏ _q ∈ m.primeFactors.filter (fun q : ℕ => (q : ℝ) < (2 : ℝ) ^ (1 / ε)), c⁻¹) * (m : ℝ) ^ ε) :=
                mul_le_mul hpk_eps ihm (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hpk_pos) _)
            _ = _ := by ring
  refine ⟨c⁻¹ ^ P₀, pow_pos (inv_pos.mpr hc_pos) P₀, ?_⟩
  intro N hN
  have h1 := hrec N hN
  have hsub : N.primeFactors.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / ε)) ⊆ Finset.range P₀ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hlt⟩
    exact Finset.mem_range.mpr (by
      have hceil : (2 : ℝ) ^ (1 / ε) ≤ (P₀ : ℝ) := Nat.le_ceil _
      exact_mod_cast lt_of_lt_of_le hlt hceil)
  have hprod_le : (∏ _p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / ε)), c⁻¹) ≤ c⁻¹ ^ P₀ := by
    rw [Finset.prod_const]
    have hcard_le : (N.primeFactors.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / ε))).card ≤ P₀ := by
      calc
        _ ≤ (Finset.range P₀).card := Finset.card_le_card hsub
        _ = P₀ := Finset.card_range P₀
    exact pow_le_pow_right₀ hcinv_ge1 hcard_le
  exact h1.trans (mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg (Nat.cast_nonneg N) _))

end ElementaryBounds

/-! ## Section 2: Walk-Weight Envelope `W_env` & Empty-Dyad Reduction -/

section WalkWeightEnvelope

/-- Inductive `2m`-step walk-sum bound from uniform row and column bounds `M_step` on `|symGeomKernel|`. -/
private lemma sum_abs_symGeomKernel_walk_le {K J : ℕ} (D : DyadOperatorData K J)
    {M_step : ℝ} (hM : 0 ≤ M_step)
    (hrow : ∀ s : D.State, ∑ t : D.State, |D.symGeomKernel s t| ≤ M_step)
    (hcol : ∀ t : D.State, ∑ s : D.State, |D.symGeomKernel s t| ≤ M_step) :
    ∀ (m : ℕ) (s₀ : D.State),
      ∑ γ ∈ (Finset.univ : Finset (Fin (2 * m + 1) → D.State)).filter (fun γ => γ 0 = s₀),
        ∏ j : Fin m,
          (|D.symGeomKernel (γ ⟨2 * j.1, by omega⟩) (γ ⟨2 * j.1 + 1, by omega⟩)| *
           |D.symGeomKernel (γ ⟨2 * j.1 + 2, by omega⟩) (γ ⟨2 * j.1 + 1, by omega⟩)|) ≤
      M_step ^ (2 * m) := by
  classical
  intro m
  induction m with
  | zero =>
    intro s₀
    have hcard : ((Finset.univ : Finset (Fin 1 → D.State)).filter (fun γ => γ 0 = s₀)).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨fun _ => s₀, ?_⟩
      ext γ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h0; funext j; rw [Fin.eq_zero j]; exact h0
      · intro h; rw [h]
    simp [hcard]
  | succ m ih =>
    intro s₀
    -- Biject `{γ : Fin (2(m+1)+1) → State | γ 0 = s₀}` with `({γ' : Fin (2m+1) → State | γ' 0 = s₀} × State) × State`!
    let Sprev : Finset (Fin (2 * m + 1) → D.State) :=
      (Finset.univ : Finset (Fin (2 * m + 1) → D.State)).filter (fun γ => γ 0 = s₀)
    let Scurr : Finset (Fin (2 * (m + 1) + 1) → D.State) :=
      (Finset.univ : Finset (Fin (2 * (m + 1) + 1) → D.State)).filter (fun γ => γ 0 = s₀)
    let extWalk (p : ((Fin (2 * m + 1) → D.State) × D.State) × D.State) :
        Fin (2 * (m + 1) + 1) → D.State := fun j =>
      if h1 : j.1 < 2 * m + 1 then p.1.1 ⟨j.1, h1⟩
      else if j.1 = 2 * m + 1 then p.1.2
      else p.2
    have hbij :
        ∑ γ ∈ Scurr,
          ∏ j : Fin (m + 1),
            (|D.symGeomKernel (γ ⟨2 * j.1, by omega⟩) (γ ⟨2 * j.1 + 1, by omega⟩)| *
             |D.symGeomKernel (γ ⟨2 * j.1 + 2, by omega⟩) (γ ⟨2 * j.1 + 1, by omega⟩)|) =
        ∑ γ' ∈ Sprev,
          (∏ j : Fin m,
            (|D.symGeomKernel (γ' ⟨2 * j.1, by omega⟩) (γ' ⟨2 * j.1 + 1, by omega⟩)| *
             |D.symGeomKernel (γ' ⟨2 * j.1 + 2, by omega⟩) (γ' ⟨2 * j.1 + 1, by omega⟩)|)) *
          ∑ s₁ : D.State, |D.symGeomKernel (γ' ⟨2 * m, by omega⟩) s₁| *
            ∑ s₂ : D.State, |D.symGeomKernel s₂ s₁| := by
      have hprod_sum :
          ∑ p ∈ (Sprev ×ˢ (Finset.univ : Finset D.State)) ×ˢ (Finset.univ : Finset D.State),
            ∏ j : Fin (m + 1),
              (|D.symGeomKernel (extWalk p ⟨2 * j.1, by omega⟩) (extWalk p ⟨2 * j.1 + 1, by omega⟩)| *
               |D.symGeomKernel (extWalk p ⟨2 * j.1 + 2, by omega⟩) (extWalk p ⟨2 * j.1 + 1, by omega⟩)|) =
          ∑ γ ∈ Scurr,
            ∏ j : Fin (m + 1),
              (|D.symGeomKernel (γ ⟨2 * j.1, by omega⟩) (γ ⟨2 * j.1 + 1, by omega⟩)| *
               |D.symGeomKernel (γ ⟨2 * j.1 + 2, by omega⟩) (γ ⟨2 * j.1 + 1, by omega⟩)|) := by
        refine Finset.sum_bij (fun p _ => extWalk p) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro p hp
          have hp0 : p.1.1 0 = s₀ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).1).1).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [extWalk]
          rw [dif_pos (by simp)]
          exact hp0
        · intro p₁ _ p₂ _ heq
          have h1 : p₁.1.1 = p₂.1.1 := by
            funext j
            have hj := congrFun heq ⟨j.1, by omega⟩
            dsimp only [extWalk] at hj
            rw [dif_pos j.2, dif_pos j.2] at hj
            exact hj
          have h2 : p₁.1.2 = p₂.1.2 := by
            have hj := congrFun heq ⟨2 * m + 1, by omega⟩
            dsimp only [extWalk] at hj
            rw [dif_neg (by omega), if_pos rfl, dif_neg (by omega), if_pos rfl] at hj
            exact hj
          have h3 : p₁.2 = p₂.2 := by
            have hj := congrFun heq ⟨2 * m + 2, by omega⟩
            dsimp only [extWalk] at hj
            rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), if_neg (by omega)] at hj
            exact hj
          exact Prod.ext (Prod.ext h1 h2) h3
        · intro γ hγ
          have hγ0 : γ 0 = s₀ := (Finset.mem_filter.mp hγ).2
          let p : ((Fin (2 * m + 1) → D.State) × D.State) × D.State :=
            ((fun j => γ ⟨j.1, by omega⟩, γ ⟨2 * m + 1, by omega⟩), γ ⟨2 * m + 2, by omega⟩)
          refine ⟨p, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ0⟩, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩
          funext j
          dsimp only [extWalk, p]
          split_ifs with hlt heq
          · rfl
          · exact congrArg γ (Fin.ext heq.symm)
          · have hj2 : j.1 = 2 * m + 2 := by have := j.2; omega
            exact congrArg γ (Fin.ext hj2.symm)
      rw [← hprod_sum, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl (fun γ' _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s₁ _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s₂ _ => ?_)
      rw [Fin.prod_univ_castSucc]
      have hfront :
          (∏ j : Fin m,
            (|D.symGeomKernel (extWalk ((γ', s₁), s₂) ⟨2 * j.castSucc.1, by omega⟩)
                (extWalk ((γ', s₁), s₂) ⟨2 * j.castSucc.1 + 1, by omega⟩)| *
             |D.symGeomKernel (extWalk ((γ', s₁), s₂) ⟨2 * j.castSucc.1 + 2, by omega⟩)
                (extWalk ((γ', s₁), s₂) ⟨2 * j.castSucc.1 + 1, by omega⟩)|)) =
          ∏ j : Fin m,
            (|D.symGeomKernel (γ' ⟨2 * j.1, by omega⟩) (γ' ⟨2 * j.1 + 1, by omega⟩)| *
             |D.symGeomKernel (γ' ⟨2 * j.1 + 2, by omega⟩) (γ' ⟨2 * j.1 + 1, by omega⟩)|) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        have hj : j.1 < m := j.2
        have h1 : extWalk ((γ', s₁), s₂) ⟨2 * j.castSucc.1, by omega⟩ = γ' ⟨2 * j.1, by omega⟩ := by
          dsimp only [extWalk]; rw [dif_pos (by dsimp only [Fin.val_castSucc]; omega)]; rfl
        have h2 : extWalk ((γ', s₁), s₂) ⟨2 * j.castSucc.1 + 1, by omega⟩ = γ' ⟨2 * j.1 + 1, by omega⟩ := by
          dsimp only [extWalk]; rw [dif_pos (by dsimp only [Fin.val_castSucc]; omega)]; rfl
        have h3 : extWalk ((γ', s₁), s₂) ⟨2 * j.castSucc.1 + 2, by omega⟩ = γ' ⟨2 * j.1 + 2, by omega⟩ := by
          dsimp only [extWalk]; rw [dif_pos (by dsimp only [Fin.val_castSucc]; omega)]; rfl
        rw [h1, h2, h3]
      have hlast :
          (|D.symGeomKernel (extWalk ((γ', s₁), s₂) ⟨2 * (Fin.last m).1, by omega⟩)
              (extWalk ((γ', s₁), s₂) ⟨2 * (Fin.last m).1 + 1, by omega⟩)| *
           |D.symGeomKernel (extWalk ((γ', s₁), s₂) ⟨2 * (Fin.last m).1 + 2, by omega⟩)
              (extWalk ((γ', s₁), s₂) ⟨2 * (Fin.last m).1 + 1, by omega⟩)|) =
          |D.symGeomKernel (γ' ⟨2 * m, by omega⟩) s₁| * |D.symGeomKernel s₂ s₁| := by
        have h1 : extWalk ((γ', s₁), s₂) ⟨2 * (Fin.last m).1, by omega⟩ = γ' ⟨2 * m, by omega⟩ := by
          dsimp only [extWalk, Fin.val_last]; rw [dif_pos (by omega)]
        have h2 : extWalk ((γ', s₁), s₂) ⟨2 * (Fin.last m).1 + 1, by omega⟩ = s₁ := by
          dsimp only [extWalk, Fin.val_last]; rw [dif_neg (by omega), if_pos rfl]
        have h3 : extWalk ((γ', s₁), s₂) ⟨2 * (Fin.last m).1 + 2, by omega⟩ = s₂ := by
          dsimp only [extWalk, Fin.val_last]; rw [dif_neg (by omega), if_neg (by omega)]
        rw [h1, h2, h3]
      rw [hfront, hlast]
    rw [hbij]
    have hstep2 : ∀ u : D.State,
        ∑ s₁ : D.State, |D.symGeomKernel u s₁| *
          ∑ s₂ : D.State, |D.symGeomKernel s₂ s₁| ≤ M_step ^ 2 := by
      intro u
      calc
        ∑ s₁ : D.State, |D.symGeomKernel u s₁| *
            ∑ s₂ : D.State, |D.symGeomKernel s₂ s₁|
            ≤ ∑ s₁ : D.State, |D.symGeomKernel u s₁| * M_step :=
              Finset.sum_le_sum (fun s₁ _ => mul_le_mul_of_nonneg_left (hcol s₁) (abs_nonneg _))
        _ = (∑ s₁ : D.State, |D.symGeomKernel u s₁|) * M_step :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ M_step * M_step := mul_le_mul_of_nonneg_right (hrow u) hM
        _ = M_step ^ 2 := (sq M_step).symm
    calc
      ∑ γ' ∈ Sprev,
          (∏ j : Fin m,
            (|D.symGeomKernel (γ' ⟨2 * j.1, by omega⟩) (γ' ⟨2 * j.1 + 1, by omega⟩)| *
             |D.symGeomKernel (γ' ⟨2 * j.1 + 2, by omega⟩) (γ' ⟨2 * j.1 + 1, by omega⟩)|)) *
          ∑ s₁ : D.State, |D.symGeomKernel (γ' ⟨2 * m, by omega⟩) s₁| *
            ∑ s₂ : D.State, |D.symGeomKernel s₂ s₁|
          ≤ ∑ γ' ∈ Sprev,
              (∏ j : Fin m,
                (|D.symGeomKernel (γ' ⟨2 * j.1, by omega⟩) (γ' ⟨2 * j.1 + 1, by omega⟩)| *
                 |D.symGeomKernel (γ' ⟨2 * j.1 + 2, by omega⟩) (γ' ⟨2 * j.1 + 1, by omega⟩)|)) *
              M_step ^ 2 :=
            Finset.sum_le_sum (fun γ' _ => mul_le_mul_of_nonneg_left (hstep2 (γ' ⟨2 * m, by omega⟩))
              (Finset.prod_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))))
      _ = (∑ γ' ∈ Sprev,
            ∏ j : Fin m,
              (|D.symGeomKernel (γ' ⟨2 * j.1, by omega⟩) (γ' ⟨2 * j.1 + 1, by omega⟩)| *
               |D.symGeomKernel (γ' ⟨2 * j.1 + 2, by omega⟩) (γ' ⟨2 * j.1 + 1, by omega⟩)|)) *
            M_step ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ M_step ^ (2 * m) * M_step ^ 2 := mul_le_mul_of_nonneg_right (ih s₀) (sq_nonneg M_step)
      _ = M_step ^ (2 * (m + 1)) := by rw [← pow_add, show 2 * m + 2 = 2 * (m + 1) by omega]

/-- **General Walk-Weight Sum Envelope:**
for any active dyad `D`, if every row and column `ℓ¹`-sum of `D.symGeomKernel` is at most `M_step`,
then `∑ γ ∈ D.consistentWalks R, |D.walkWeight γ| ≤ D.σ * (#D.rootFiber) * M_step ^ (2 * R)`. -/
theorem sum_abs_walkWeight_le {K J : ℕ} (D : DyadOperatorData K J) (R : ℕ)
    {M_step : ℝ} (hM : 0 ≤ M_step)
    (hrow : ∀ s : D.State, ∑ t : D.State, |D.symGeomKernel s t| ≤ M_step)
    (hcol : ∀ t : D.State, ∑ s : D.State, |D.symGeomKernel s t| ≤ M_step) :
    ∑ γ ∈ D.consistentWalks R, |D.walkWeight γ| ≤
      D.σ * (D.rootFiber.card : ℝ) * M_step ^ (2 * R) := by
  classical
  let Sall : Finset (Fin (2 * R + 1) → D.State) :=
    (Finset.univ : Finset (Fin (2 * R + 1) → D.State)).filter (fun γ => γ 0 ∈ D.rootFiber)
  have hsub : D.consistentWalks R ⊆ Sall := by
    intro γ hγ
    have hcl := (Finset.mem_filter.mp hγ).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcl).2.1⟩
  have hpart : Sall = D.rootFiber.biUnion (fun s₀ =>
      (Finset.univ : Finset (Fin (2 * R + 1) → D.State)).filter (fun γ => γ 0 = s₀)) := by
    ext γ
    simp only [Sall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h => ⟨γ 0, h, rfl⟩, fun ⟨s₀, hs₀, heq⟩ => heq ▸ hs₀⟩
  have hdisj : Set.PairwiseDisjoint (D.rootFiber : Set D.State) (fun s₀ =>
      (Finset.univ : Finset (Fin (2 * R + 1) → D.State)).filter (fun γ => γ 0 = s₀)) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro γ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have habs_eq : ∀ γ : Fin (2 * R + 1) → D.State,
      |D.walkWeight γ| = D.σ * ∏ m : Fin R,
        (|D.symGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)| *
         |D.symGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)|) := by
    intro γ
    unfold DyadOperatorData.walkWeight
    rw [abs_mul, abs_of_pos D.σ_pos, Finset.abs_prod]
    congr 1
    refine Finset.prod_congr rfl (fun m _ => abs_mul _ _)
  calc
    ∑ γ ∈ D.consistentWalks R, |D.walkWeight γ|
        ≤ ∑ γ ∈ Sall, |D.walkWeight γ| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    _ = ∑ s₀ ∈ D.rootFiber,
          ∑ γ ∈ (Finset.univ : Finset (Fin (2 * R + 1) → D.State)).filter (fun γ => γ 0 = s₀),
            |D.walkWeight γ| := by rw [hpart, Finset.sum_biUnion hdisj]
    _ = ∑ s₀ ∈ D.rootFiber, D.σ *
          ∑ γ ∈ (Finset.univ : Finset (Fin (2 * R + 1) → D.State)).filter (fun γ => γ 0 = s₀),
            ∏ m : Fin R,
              (|D.symGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)| *
               |D.symGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)|) := by
          refine Finset.sum_congr rfl (fun s₀ _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun γ _ => habs_eq γ)
    _ ≤ ∑ _s₀ ∈ D.rootFiber, D.σ * M_step ^ (2 * R) :=
          Finset.sum_le_sum (fun s₀ _ => mul_le_mul_of_nonneg_left
            (sum_abs_symGeomKernel_walk_le D hM hrow hcol R s₀) (le_of_lt D.σ_pos))
    _ = D.σ * (D.rootFiber.card : ℝ) * M_step ^ (2 * R) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Uniform row and column `ℓ¹`-sum bound on `D.symGeomKernel` from a pointwise supremum `M_ker`
on `|D.pureGeomKernel|`. -/
lemma symGeomKernel_row_col_sum_le {K J : ℕ} (D : DyadOperatorData K J)
    {M_ker : ℝ} (hMker : 0 ≤ M_ker)
    (hker : ∀ s t : D.State, |D.pureGeomKernel s t| ≤ M_ker) :
    let M_step : ℝ := (∏ i : Fin K, (D.V_band i)⁻¹) * M_ker * (D.Z_box.card : ℝ) *
      ∏ i : Fin K, ((D.P_band i).card : ℝ)
    (∀ s : D.State, ∑ t : D.State, |D.symGeomKernel s t| ≤ M_step) ∧
    (∀ t : D.State, ∑ s : D.State, |D.symGeomKernel s t| ≤ M_step) := by
  classical
  -- First bound `∑ t, |pureGeomKernel s t|` and `∑ s, |pureGeomKernel s t|`.
  have hcompat_fwd : ∀ p : D.PrimeList,
      ((Finset.univ : Finset D.PrimeList).filter (fun q => D.EdgeCompat p q)).card ≤
        ∏ i : Fin K, (D.P_band i).card := by
    intro p
    let f : D.PrimeList → (∀ i : Fin K, {q : ℕ // q ∈ D.P_band i}) := fun q i => q.1 i (Fin.last J)
    have hinj : Set.InjOn f ((Finset.univ : Finset D.PrimeList).filter (fun q => D.EdgeCompat p q) : Set _) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hc1 := (Finset.mem_filter.mp hq₁).2
      have hc2 := (Finset.mem_filter.mp hq₂).2
      apply Subtype.ext; funext i j
      by_cases hlast : j = Fin.last J
      · rw [hlast]; exact congrFun heq i
      · have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun h => hlast (Fin.ext h); omega
        let j' : Fin J := ⟨j.1, hlt⟩
        have hcs : j'.castSucc = j := Fin.ext rfl
        rw [← hcs, ← (hc1 i).1 j', (hc2 i).1 j']
    calc
      ((Finset.univ : Finset D.PrimeList).filter (fun q => D.EdgeCompat p q)).card
          = (((Finset.univ : Finset D.PrimeList).filter (fun q => D.EdgeCompat p q)).image f).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = ∏ i : Fin K, (D.P_band i).card := by simp [Fintype.card_pi, Fintype.card_coe]
  have hcompat_bwd : ∀ q : D.PrimeList,
      ((Finset.univ : Finset D.PrimeList).filter (fun p => D.EdgeCompat p q)).card ≤
        ∏ i : Fin K, (D.P_band i).card := by
    intro q
    let f : D.PrimeList → (∀ i : Fin K, {r : ℕ // r ∈ D.P_band i}) := fun p i => p.1 i (Fin.last J)
    have hinj : Set.InjOn f ((Finset.univ : Finset D.PrimeList).filter (fun p => D.EdgeCompat p q) : Set _) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hc1 := (Finset.mem_filter.mp hp₁).2
      have hc2 := (Finset.mem_filter.mp hp₂).2
      apply Subtype.ext; funext i j
      by_cases hlast : j = Fin.last J
      · rw [hlast]; exact congrFun heq i
      · have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun h => hlast (Fin.ext h); omega
        let j' : Fin J := ⟨j.1, hlt⟩
        have hcs : j'.castSucc = j := Fin.ext rfl
        rw [← hcs, (hc1 i).1 j', ← (hc2 i).1 j']
    calc
      ((Finset.univ : Finset D.PrimeList).filter (fun p => D.EdgeCompat p q)).card
          = (((Finset.univ : Finset D.PrimeList).filter (fun p => D.EdgeCompat p q)).image f).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (∀ i : Fin K, {r : ℕ // r ∈ D.P_band i})).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = ∏ i : Fin K, (D.P_band i).card := by simp [Fintype.card_pi, Fintype.card_coe]
  have hpure_row : ∀ u : D.State,
      ∑ t : D.State, |D.pureGeomKernel u t| ≤
        M_ker * (D.Z_box.card : ℝ) * ∏ i : Fin K, ((D.P_band i).card : ℝ) := by
    intro u
    rw [Fintype.sum_prod_type]
    have hinner : ∀ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        ∑ q : D.PrimeList, |D.pureGeomKernel u (z', q)| ≤
          M_ker * ∏ i : Fin K, ((D.P_band i).card : ℝ) := by
      intro z'
      have hfilt :
          ∑ q : D.PrimeList, |D.pureGeomKernel u (z', q)| =
            ∑ q ∈ (Finset.univ : Finset D.PrimeList).filter (fun q => D.EdgeCompat u.2 q),
              |D.pureGeomKernel u (z', q)| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        by_cases hc : D.EdgeCompat u.2 q
        · rw [if_pos hc]
        · rw [if_neg hc]; unfold DyadOperatorData.pureGeomKernel; simp [hc]
      rw [hfilt]
      calc
        ∑ q ∈ (Finset.univ : Finset D.PrimeList).filter (fun q => D.EdgeCompat u.2 q),
            |D.pureGeomKernel u (z', q)|
            ≤ ∑ _q ∈ (Finset.univ : Finset D.PrimeList).filter (fun q => D.EdgeCompat u.2 q), M_ker :=
              Finset.sum_le_sum (fun q _ => hker u (z', q))
        _ = (((Finset.univ : Finset D.PrimeList).filter (fun q => D.EdgeCompat u.2 q)).card : ℝ) * M_ker := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (∏ i : Fin K, ((D.P_band i).card : ℝ)) * M_ker := by
              refine mul_le_mul_of_nonneg_right ?_ hMker
              have hcast : ((∏ i : Fin K, (D.P_band i).card : ℕ) : ℝ) = ∏ i : Fin K, ((D.P_band i).card : ℝ) := by
                push_cast; rfl
              rw [← hcast]; exact_mod_cast hcompat_fwd u.2
        _ = M_ker * ∏ i : Fin K, ((D.P_band i).card : ℝ) := mul_comm _ _
    calc
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box}, ∑ q : D.PrimeList, |D.pureGeomKernel u (z', q)|
          ≤ ∑ _z' : {z : ℤ × ℤ // z ∈ D.Z_box}, M_ker * ∏ i : Fin K, ((D.P_band i).card : ℝ) :=
            Finset.sum_le_sum (fun z' _ => hinner z')
      _ = (D.Z_box.card : ℝ) * (M_ker * ∏ i : Fin K, ((D.P_band i).card : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = M_ker * (D.Z_box.card : ℝ) * ∏ i : Fin K, ((D.P_band i).card : ℝ) := by ring
  have hpure_col : ∀ v : D.State,
      ∑ s : D.State, |D.pureGeomKernel s v| ≤
        M_ker * (D.Z_box.card : ℝ) * ∏ i : Fin K, ((D.P_band i).card : ℝ) := by
    intro v
    rw [Fintype.sum_prod_type]
    have hinner : ∀ z : {z : ℤ × ℤ // z ∈ D.Z_box},
        ∑ p : D.PrimeList, |D.pureGeomKernel (z, p) v| ≤
          M_ker * ∏ i : Fin K, ((D.P_band i).card : ℝ) := by
      intro z
      have hfilt :
          ∑ p : D.PrimeList, |D.pureGeomKernel (z, p) v| =
            ∑ p ∈ (Finset.univ : Finset D.PrimeList).filter (fun p => D.EdgeCompat p v.2),
              |D.pureGeomKernel (z, p) v| := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hc : D.EdgeCompat p v.2
        · rw [if_pos hc]
        · rw [if_neg hc]; unfold DyadOperatorData.pureGeomKernel; simp [hc]
      rw [hfilt]
      calc
        ∑ p ∈ (Finset.univ : Finset D.PrimeList).filter (fun p => D.EdgeCompat p v.2),
            |D.pureGeomKernel (z, p) v|
            ≤ ∑ _p ∈ (Finset.univ : Finset D.PrimeList).filter (fun p => D.EdgeCompat p v.2), M_ker :=
              Finset.sum_le_sum (fun p _ => hker (z, p) v)
        _ = (((Finset.univ : Finset D.PrimeList).filter (fun p => D.EdgeCompat p v.2)).card : ℝ) * M_ker := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (∏ i : Fin K, ((D.P_band i).card : ℝ)) * M_ker := by
              refine mul_le_mul_of_nonneg_right ?_ hMker
              have hcast : ((∏ i : Fin K, (D.P_band i).card : ℕ) : ℝ) = ∏ i : Fin K, ((D.P_band i).card : ℝ) := by
                push_cast; rfl
              rw [← hcast]; exact_mod_cast hcompat_bwd v.2
        _ = M_ker * ∏ i : Fin K, ((D.P_band i).card : ℝ) := mul_comm _ _
    calc
      ∑ z : {z : ℤ × ℤ // z ∈ D.Z_box}, ∑ p : D.PrimeList, |D.pureGeomKernel (z, p) v|
          ≤ ∑ _z : {z : ℤ × ℤ // z ∈ D.Z_box}, M_ker * ∏ i : Fin K, ((D.P_band i).card : ℝ) :=
            Finset.sum_le_sum (fun z _ => hinner z)
      _ = (D.Z_box.card : ℝ) * (M_ker * ∏ i : Fin K, ((D.P_band i).card : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = M_ker * (D.Z_box.card : ℝ) * ∏ i : Fin K, ((D.P_band i).card : ℝ) := by ring
  -- Average over `PermK K J × PermK K J`.
  have hperm_card : (Fintype.card (DyadOperatorData.PermK K J) : ℝ) = ((J + 1).factorial : ℝ) ^ K := by
    rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have hfac_pos : (0 : ℝ) < ((J + 1).factorial : ℝ) ^ K :=
    pow_pos (by exact_mod_cast Nat.factorial_pos (J + 1)) K
  have hV_prod_nn : 0 ≤ ∏ i : Fin K, (D.V_band i)⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (le_of_lt (D.hV_band_pos i)))
  have hperm_bij : ∀ (σ : DyadOperatorData.PermK K J) (f : D.State → ℝ),
      ∑ t : D.State, f (t.1, D.permAct σ t.2) = ∑ t : D.State, f t := by
    intro σ f
    let e : D.State ≃ D.State :=
      { toFun := fun t => (t.1, D.permAct σ t.2)
        invFun := fun t => (t.1, D.permAct (fun i => (σ i).symm) t.2)
        left_inv := fun t => Prod.ext rfl (Subtype.ext (by funext i j; simp [DyadOperatorData.permAct]))
        right_inv := fun t => Prod.ext rfl (Subtype.ext (by funext i j; simp [DyadOperatorData.permAct])) }
    exact Fintype.sum_equiv e (fun t => f (e t)) f (fun _ => rfl)
  constructor
  · intro s
    have htri : ∀ t : D.State, |D.symGeomKernel s t| ≤
        (∏ i : Fin K, (D.V_band i)⁻¹) * ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
          ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
            |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)| := by
      intro t
      unfold DyadOperatorData.symGeomKernel DyadOperatorData.symPureGeomKernel
      rw [abs_mul, abs_of_nonneg hV_prod_nn, abs_mul, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hV_prod_nn (sq_nonneg _))
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    calc
      ∑ t : D.State, |D.symGeomKernel s t|
          ≤ ∑ t : D.State, (∏ i : Fin K, (D.V_band i)⁻¹) * ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
              ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
                |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)| :=
            Finset.sum_le_sum (fun t _ => htri t)
      _ = (∏ i : Fin K, (D.V_band i)⁻¹) * ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
            ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
              ∑ t : D.State, |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)| := by
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun σ₁ _ => Finset.sum_comm)
      _ ≤ (∏ i : Fin K, (D.V_band i)⁻¹) * ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
            ∑ _σ₁ : DyadOperatorData.PermK K J, ∑ _σ₂ : DyadOperatorData.PermK K J,
              (M_ker * (D.Z_box.card : ℝ) * ∏ i : Fin K, ((D.P_band i).card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ₁ _ => Finset.sum_le_sum (fun σ₂ _ => ?_)))
              (mul_nonneg hV_prod_nn (sq_nonneg _))
            rw [hperm_bij σ₂ (fun t => |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) t|)]
            exact hpure_row _
      _ = (∏ i : Fin K, (D.V_band i)⁻¹) * M_ker * (D.Z_box.card : ℝ) * ∏ i : Fin K, ((D.P_band i).card : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hperm_card]
            field_simp [ne_of_gt hfac_pos]
  · intro t
    have htri : ∀ s : D.State, |D.symGeomKernel s t| ≤
        (∏ i : Fin K, (D.V_band i)⁻¹) * ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
          ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
            |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)| := by
      intro s
      unfold DyadOperatorData.symGeomKernel DyadOperatorData.symPureGeomKernel
      rw [abs_mul, abs_of_nonneg hV_prod_nn, abs_mul, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hV_prod_nn (sq_nonneg _))
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    calc
      ∑ s : D.State, |D.symGeomKernel s t|
          ≤ ∑ s : D.State, (∏ i : Fin K, (D.V_band i)⁻¹) * ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
              ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
                |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)| :=
            Finset.sum_le_sum (fun s _ => htri s)
      _ = (∏ i : Fin K, (D.V_band i)⁻¹) * ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
            ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
              ∑ s : D.State, |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)| := by
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun σ₁ _ => Finset.sum_comm)
      _ ≤ (∏ i : Fin K, (D.V_band i)⁻¹) * ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
            ∑ _σ₁ : DyadOperatorData.PermK K J, ∑ _σ₂ : DyadOperatorData.PermK K J,
              (M_ker * (D.Z_box.card : ℝ) * ∏ i : Fin K, ((D.P_band i).card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ₁ _ => Finset.sum_le_sum (fun σ₂ _ => ?_)))
              (mul_nonneg hV_prod_nn (sq_nonneg _))
            rw [hperm_bij σ₁ (fun s => |D.pureGeomKernel s (t.1, D.permAct σ₂ t.2)|)]
            exact hpure_col _
      _ = (∏ i : Fin K, (D.V_band i)⁻¹) * M_ker * (D.Z_box.card : ℝ) * ∏ i : Fin K, ((D.P_band i).card : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hperm_card]
            field_simp [ne_of_gt hfac_pos]

/-- Helper: every prime in `omega27Band N L i` is at most `exp(2 * L^0.002)` for `L ≥ 1`, and
`#(omega27Band N L i) ≤ exp(2 * L^0.002)`. -/
lemma omega27Band_prime_and_card_le {N : ℕ} {L : ℝ} (hL1 : 1 ≤ L) (i : Fin 26) :
    (∀ p ∈ omega27Band N L i, (p : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ))) ∧
    ((omega27Band N L i).card : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ)) := by
  have hexp_le : Real.exp (2 * L ^ omega27BandExp i) ≤ Real.exp (2 * L ^ (0.002 : ℝ)) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.rpow_le_rpow_of_exponent_le hL1 (le_of_lt (omega27BandExp_bounds i).2)
  have hpr : ∀ p ∈ omega27Band N L i, (p : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ)) :=
    fun p hp => (mem_omega27Band_iff.mp hp).2.2.2.trans hexp_le
  have hsub : omega27Band N L i ⊆ Finset.Ioc 0 ⌊Real.exp (2 * L ^ (0.002 : ℝ))⌋₊ := by
    intro p hp
    exact Finset.mem_Ioc.mpr ⟨(mem_omega27Band_iff.mp hp).1.pos, Nat.le_floor (hpr p hp)⟩
  have hcard : ((omega27Band N L i).card : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ)) := by
    have h1 : (omega27Band N L i).card ≤ ⌊Real.exp (2 * L ^ (0.002 : ℝ))⌋₊ :=
      (Finset.card_le_card hsub).trans (by simp)
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (le_of_lt (Real.exp_pos _)))
  exact ⟨hpr, hcard⟩

/-- Helper: `D_of_list p ≤ exp(52 * L^0.497)` for every `p : D.PrimeList` on `concreteOmega27Dyad`. -/
lemma concreteOmega27Dyad_D_of_list_le {N : ℕ} (hN : 1 ≤ N) {U V d₀ Y L : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀) (hY : 0 < Y) (hL1 : 1 ≤ L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (p : (concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos).PrimeList) :
    ((concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos).D_of_list p : ℝ) ≤
      Real.exp (52 * L ^ (0.497 : ℝ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  unfold DyadOperatorData.D_of_list
  push_cast
  have hband : ∀ i : Fin 26,
      (∏ j : Fin (concreteJ L), ((p.1 i j.castSucc).1 : ℝ)) ≤
        Real.exp (2 * L ^ (0.497 : ℝ)) := by
    intro i
    calc
      ∏ j : Fin (concreteJ L), ((p.1 i j.castSucc).1 : ℝ)
          ≤ ∏ _j : Fin (concreteJ L), Real.exp (2 * L ^ (0.002 : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
              (fun j _ => (omega27Band_prime_and_card_le hL1 i).1 _ (p.1 i j.castSucc).2)
      _ = Real.exp ((concreteJ L : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      _ ≤ Real.exp (2 * L ^ (0.497 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hJ : (concreteJ L : ℝ) ≤ L ^ (0.495 : ℝ) :=
              Nat.floor_le (Real.rpow_nonneg (le_of_lt hL0) _)
            have hpow : L ^ (0.495 : ℝ) * L ^ (0.002 : ℝ) = L ^ (0.497 : ℝ) := by
              rw [← Real.rpow_add hL0]; norm_num
            calc
              (concreteJ L : ℝ) * (2 * L ^ (0.002 : ℝ))
                  ≤ L ^ (0.495 : ℝ) * (2 * L ^ (0.002 : ℝ)) :=
                    mul_le_mul_of_nonneg_right hJ (by positivity)
              _ = 2 * (L ^ (0.495 : ℝ) * L ^ (0.002 : ℝ)) := by ring
              _ = 2 * L ^ (0.497 : ℝ) := by rw [hpow]
  calc
    ∏ i : Fin 26, ∏ j : Fin (concreteJ L), ((p.1 i j.castSucc).1 : ℝ)
        ≤ ∏ _i : Fin 26, Real.exp (2 * L ^ (0.497 : ℝ)) :=
          Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
            (fun i _ => hband i)
    _ = Real.exp (52 * L ^ (0.497 : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; norm_num; ring

/-- **Empty-Dyad Reduction:** when `exp(52 * L^0.497) < d₀`, every `pureGeomKernel` entry vanishes,
so `A_op p3 ℓ = 0` and the operator root sum is identically `0`! -/
theorem concreteOmega27Dyad_root_sum_eq_zero_of_large_d0 {N : ℕ} (hN : 1 ≤ N) {U V d₀ Y L : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀) (hY : 0 < Y) (hL1 : 1 ≤ L)
    (hd₀_gt : Real.exp (52 * L ^ (0.497 : ℝ)) < d₀)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) {R : ℕ} (hR : 1 ≤ R) :
    let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
    ∀ (p3 : ℝ × ℝ × ℝ) (ℓ : D.LineTuple),
      ((D.σ : ℂ) * ⟪rootVector D.rootFiber,
          (((D.A_op p3 ℓ).toEuclideanLin ∘ₗ (D.A_op p3 ℓ).toEuclideanLin.adjoint) ^ R)
            (rootVector D.rootFiber)⟫_ℂ).re = 0 := by
  intro D p3 ℓ
  have hpure0 : ∀ s t : D.State, D.pureGeomKernel s t = 0 := by
    intro s t
    unfold DyadOperatorData.pureGeomKernel
    have hlt : (D.D_of_list s.2 : ℝ) < D.d₀ :=
      lt_of_le_of_lt (concreteOmega27Dyad_D_of_list_le hN hU hV hd₀ hY hL1 hP_disj hV_pos s.2) hd₀_gt
    have hnot : ¬ (D.EdgeCompat s.2 t.2 ∧ ((D.D_of_list s.2 : ℕ) : ℤ) ∣ det2 s.1.1 t.1.1 ∧
        D.d₀ ≤ (D.D_of_list s.2 : ℝ) ∧ (D.D_of_list s.2 : ℝ) < 2 * D.d₀) := fun h => not_le_of_gt hlt h.2.2.1
    rw [if_neg hnot]
  have hA0 : D.A_op p3 ℓ = 0 := by
    ext s t
    rw [D.A_op_apply]
    have hsym0 : D.symGeomKernel s t = 0 := by
      unfold DyadOperatorData.symGeomKernel DyadOperatorData.symPureGeomKernel
      simp [hpure0]
    simp [hsym0]
  have hlin0 : (D.A_op p3 ℓ).toEuclideanLin = 0 := by rw [hA0, map_zero]
  have hpow0 : (((D.A_op p3 ℓ).toEuclideanLin ∘ₗ (D.A_op p3 ℓ).toEuclideanLin.adjoint) ^ R) = 0 := by
    rw [hlin0, LinearMap.zero_comp, zero_pow (by omega)]
  simp [hpow0]

/-- **Concrete Walk-Weight Envelope `W_env = exp(1212 * L^0.995)`:**
for any `C_X ≥ 1`, there exists `L₀ ≥ 2` such that for all `L ≥ L₀` and every active dyad
(`d₀ ≤ exp(52 * L^0.497)`, `U * V = d₀ * X * Y`, `X ≤ C_X * N`),
`∑ γ ∈ D.consistentWalks (concreteR L), |D.walkWeight γ| ≤ Real.exp (1212 * L ^ (0.995 : ℝ))`. -/
theorem concreteOmega27Dyad_walkWeight_sum_le (C_X : ℝ) (hCX : 1 ≤ C_X) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {U V d₀ Y X L : ℝ}
        (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀) (hY : 0 < Y)
        (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
        (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i),
        L₀ ≤ L →
        Real.exp (25 * L ^ (0.001 : ℝ)) ≤ Y → Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)) →
        d₀ ≤ Real.exp (52 * L ^ (0.497 : ℝ)) →
        U * V = d₀ * X * Y → 0 < X → X ≤ C_X * (N : ℝ) →
        (∀ i : Fin 26, (1 : ℝ) / 2 ≤ omega27BandMass N L i) →
        let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
        ∑ γ ∈ D.consistentWalks (concreteR L), |D.walkWeight γ| ≤
          Real.exp (1212 * L ^ (0.995 : ℝ)) := by
  -- Thresholds needed:
  -- (1) `8 * L^21 ≤ exp(25 * L^0.001)` (so `|K_arc n| ≤ 2`, hence `M_ker = 2`),
  -- (2) `544 * C_X ≤ exp(L^0.497)` (so `Kmax ≤ exp(105 * L^0.497)`),
  -- (3) `(4 + 33)^2 ≤ exp(L^0.497)` and `2^27 ≤ exp(L^0.497)` (i.e. `L^0.497 ≥ 27`, e.g. `L ≥ 27^3`!).
  obtain ⟨L1, hL1_2, hL1⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le 8 21 25 0.001 0 (by norm_num) (by norm_num) (by norm_num)
  let A_CX : ℝ := max 27 (544 * C_X)
  let L2 : ℝ := A_CX ^ (3 : ℕ)
  let L₀ : ℝ := max L1 L2
  refine ⟨L₀, le_trans hL1_2 (le_max_left _ _), ?_⟩
  intro N hN U V d₀ Y X L hU hV hd₀ hY hP_disj hV_pos hL hY_lo hY_hi hd₀_le hUV hX_pos hX_le hV_lo
  have hL_1 : L1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_2 : L2 ≤ L := le_trans (le_max_right _ _) hL
  have hL2_ge : 2 ≤ L := le_trans hL1_2 hL_1
  have hL1_ge : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hA_le : A_CX ≤ L ^ (0.497 : ℝ) := by
    have hA_ge1 : 1 ≤ A_CX := le_trans (by norm_num) (le_max_left _ _)
    have h1 : A_CX ≤ L ^ ((1 : ℝ) / 3) := by
      have hr := Real.rpow_le_rpow (by positivity) hL_2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      dsimp only [L2] at hr
      rw [← Real.rpow_natCast A_CX 3, ← Real.rpow_mul (by positivity : 0 ≤ A_CX)] at hr
      norm_num at hr; exact hr
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num))
  have hL497_27 : 27 ≤ L ^ (0.497 : ℝ) := (le_max_left _ _).trans hA_le
  have h544_CX : 544 * C_X ≤ L ^ (0.497 : ℝ) := (le_max_right _ _).trans hA_le
  -- 1. `8 * L^21 ≤ Y`, so `|pureGeomKernel s t| ≤ 2`.
  have h8L21 : 8 * L ^ (21 : ℝ) ≤ Y := by
    have h := hL1 L hL_1; rw [Real.rpow_zero] at h
    have hexp : 8 * L ^ (21 : ℝ) ≤ Real.exp (25 * L ^ (0.001 : ℝ)) := by
      calc
        8 * L ^ (21 : ℝ)
            = (8 * L ^ (21 : ℝ) * Real.exp (-25 * L ^ (0.001 : ℝ))) * Real.exp (25 * L ^ (0.001 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (25 * L ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos _))
        _ = Real.exp (25 * L ^ (0.001 : ℝ)) := one_mul _
    exact hexp.trans hY_lo
  let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
  have hker2 : ∀ s t : D.State, |D.pureGeomKernel s t| ≤ 2 := by
    intro s t
    unfold DyadOperatorData.pureGeomKernel
    dsimp only
    split_ifs with hcond
    · have hd0_div : D.d₀ / (D.D_of_list s.2 : ℝ) ≤ 1 :=
        (div_le_one (lt_of_lt_of_le hd₀ hcond.2.2.1)).mpr hcond.2.2.1
      have hd0_nn : 0 ≤ D.d₀ / (D.D_of_list s.2 : ℝ) :=
        div_nonneg (le_of_lt hd₀) (le_of_lt (lt_of_lt_of_le hd₀ hcond.2.2.1))
      have hψ0_a : |D.ψ₀ ((D.a_of_list t.2 : ℝ) / D.Y)| ≤ 1 := by
        change |concretePsi0 _| ≤ 1
        rw [abs_of_nonneg (concretePsi0_bounds _).1]; exact (concretePsi0_bounds _).2
      have hψ0_b : |D.ψ₀ ((D.b_of_list s.2 : ℝ) / D.Y)| ≤ 1 := by
        change |concretePsi0 _| ≤ 1
        rw [abs_of_nonneg (concretePsi0_bounds _).1]; exact (concretePsi0_bounds _).2
      have hψ1 : ∀ t : ℝ, |D.ψ₁ t| ≤ 1 := concretePsi1_abs_le_one
      have hKarc : ∀ n : ℤ, |D.K_arc n| ≤ 2 := by
        intro n
        change |concreteKarc L Y n| ≤ 2
        unfold concreteKarc
        have hm := concreteKmaj_abs_le hL1_ge hY n
        have hm1 : |concreteKmaj L Y n| ≤ 1 := hm.trans ((div_le_one hY).mpr h8L21)
        have h1 : |(if n = 0 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        exact (abs_sub _ _).trans (by linarith)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hd0_nn]
      calc
        (D.d₀ / (D.D_of_list s.2 : ℝ)) * |D.ψ₀ _| * |D.ψ₀ _| * |D.ψ₁ _| * |D.K_arc _|
            ≤ 1 * 1 * 1 * 1 * 2 :=
              mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hd0_div hψ0_a (abs_nonneg _) zero_le_one)
                hψ0_b (abs_nonneg _) (by norm_num)) (hψ1 _) (abs_nonneg _) (by norm_num))
                (hKarc _) (abs_nonneg _) (by norm_num)
        _ = 2 := by ring
    · simp
  -- 2. Bound `concreteZBox` cardinality `≤ exp(211 * L^0.497)`.
  have hKmax_le : ((Nat.floor (544 * U * V / (N : ℝ)) : ℕ) : ℝ) ≤ Real.exp (105 * L ^ (0.497 : ℝ)) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hL002_le : L ^ (0.002 : ℝ) ≤ L ^ (0.497 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)
    have h544_exp : 544 * C_X ≤ Real.exp (L ^ (0.497 : ℝ)) :=
      h544_CX.trans (by linarith [Real.add_one_le_exp (L ^ (0.497 : ℝ))])
    have hXN : X / (N : ℝ) ≤ C_X := (div_le_iff₀ hN_pos).mpr hX_le
    calc
      ((Nat.floor (544 * U * V / (N : ℝ)) : ℕ) : ℝ)
          ≤ 544 * U * V / (N : ℝ) := Nat.floor_le (by positivity)
      _ = 544 * (X / (N : ℝ)) * (d₀ * Y) := by rw [mul_assoc 544 U V, hUV]; ring
      _ ≤ (544 * C_X) * (Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.002 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hXN (by norm_num))
              (mul_le_mul hd₀_le hY_hi (le_of_lt hY) (le_of_lt (Real.exp_pos _)))
              (mul_nonneg (le_of_lt hd₀) (le_of_lt hY)) (by positivity)
      _ ≤ Real.exp (L ^ (0.497 : ℝ)) * (Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ))) :=
            mul_le_mul h544_exp (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)))
              (by positivity) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (105 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hZbox_card : (D.Z_box.card : ℝ) ≤ Real.exp (211 * L ^ (0.497 : ℝ)) := by
    change ((concreteZBox N U V).card : ℝ) ≤ _
    let Kmax : ℤ := (Nat.floor (544 * U * V / (N : ℝ)) : ℤ)
    let Hmax : ℤ := 16 + Kmax
    have hK_nn : (0 : ℤ) ≤ Kmax := Int.natCast_nonneg _
    have hcard_nat : (concreteZBox N U V).card ≤ (2 * Hmax + 1).toNat * (2 * Kmax + 1).toNat := by
      unfold concreteZBox
      calc
        _ ≤ ((Finset.Icc (-Hmax) Hmax) ×ˢ (Finset.Icc (-Kmax) Kmax)).card := Finset.card_filter_le _ _
        _ = (Finset.Icc (-Hmax) Hmax).card * (Finset.Icc (-Kmax) Kmax).card := Finset.card_product _ _
        _ = (2 * Hmax + 1).toNat * (2 * Kmax + 1).toNat := by
              rw [Int.card_Icc, Int.card_Icc]; congr 1 <;> omega
    have hcast_H : ((2 * Hmax + 1).toNat : ℝ) = 2 * ((Nat.floor (544 * U * V / (N : ℝ)) : ℕ) : ℝ) + 33 := by
      have hnn : 0 ≤ 2 * Hmax + 1 := by omega
      have h1 : ((2 * Hmax + 1).toNat : ℤ) = 2 * Hmax + 1 := Int.toNat_of_nonneg hnn
      have h2 : (((2 * Hmax + 1).toNat : ℤ) : ℝ) = ((2 * Hmax + 1 : ℤ) : ℝ) := by rw [h1]
      dsimp only [Hmax, Kmax] at h2; push_cast at h2; linarith
    have hcast_K : ((2 * Kmax + 1).toNat : ℝ) = 2 * ((Nat.floor (544 * U * V / (N : ℝ)) : ℕ) : ℝ) + 1 := by
      have hnn : 0 ≤ 2 * Kmax + 1 := by omega
      have h1 : ((2 * Kmax + 1).toNat : ℤ) = 2 * Kmax + 1 := Int.toNat_of_nonneg hnn
      have h2 : (((2 * Kmax + 1).toNat : ℤ) : ℝ) = ((2 * Kmax + 1 : ℤ) : ℝ) := by rw [h1]
      dsimp only [Kmax] at h2; push_cast at h2; linarith
    have h1_le_exp105 : (1 : ℝ) ≤ Real.exp (105 * L ^ (0.497 : ℝ)) :=
      Real.one_le_exp (by positivity)
    have h35_sq : (35 : ℝ) * 3 ≤ Real.exp (L ^ (0.497 : ℝ)) := by
      have htay := Real.pow_div_factorial_le_exp (27 : ℝ) (by norm_num) 2
      have h27 : (35 : ℝ) * 3 ≤ 27 ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) := by norm_num
      exact (h27.trans htay).trans (Real.exp_le_exp.mpr hL497_27)
    calc
      ((concreteZBox N U V).card : ℝ)
          ≤ ((2 * Hmax + 1).toNat : ℝ) * ((2 * Kmax + 1).toNat : ℝ) := by exact_mod_cast hcard_nat
      _ = (2 * ((Nat.floor (544 * U * V / (N : ℝ)) : ℕ) : ℝ) + 33) *
            (2 * ((Nat.floor (544 * U * V / (N : ℝ)) : ℕ) : ℝ) + 1) := by rw [hcast_H, hcast_K]
      _ ≤ (35 * Real.exp (105 * L ^ (0.497 : ℝ))) * (3 * Real.exp (105 * L ^ (0.497 : ℝ))) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = (35 * 3) * (Real.exp (105 * L ^ (0.497 : ℝ)) * Real.exp (105 * L ^ (0.497 : ℝ))) := by ring
      _ ≤ Real.exp (L ^ (0.497 : ℝ)) * (Real.exp (105 * L ^ (0.497 : ℝ)) * Real.exp (105 * L ^ (0.497 : ℝ))) :=
            mul_le_mul_of_nonneg_right h35_sq (by positivity)
      _ = Real.exp (211 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  -- 3. Bound `M_step ≤ exp(264 * L^0.497)`.
  have hprod_Vinv : ∏ i : Fin 26, (D.V_band i)⁻¹ ≤ (2 : ℝ) ^ 26 := by
    calc
      ∏ i : Fin 26, (D.V_band i)⁻¹
          ≤ ∏ _i : Fin 26, (2 : ℝ) :=
            Finset.prod_le_prod (fun i _ => inv_nonneg.mpr (le_of_lt (D.hV_band_pos i))) (fun i _ => by
              have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (hV_lo i)
              norm_num at h; exact h)
      _ = (2 : ℝ) ^ 26 := by simp
  have hprod_Pcard : ∏ i : Fin 26, ((D.P_band i).card : ℝ) ≤ Real.exp (52 * L ^ (0.002 : ℝ)) := by
    calc
      ∏ i : Fin 26, ((D.P_band i).card : ℝ)
          ≤ ∏ _i : Fin 26, Real.exp (2 * L ^ (0.002 : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => (omega27Band_prime_and_card_le hL1_ge i).2)
      _ = Real.exp (52 * L ^ (0.002 : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; congr 1; norm_num; ring
  have h2_27 : (2 : ℝ) ^ 27 ≤ Real.exp (L ^ (0.497 : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (2 : ℝ) ^ 27 ≤ (Real.exp 1) ^ 27 := pow_le_pow_left₀ (by norm_num) h2e 27
      _ = Real.exp 27 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (L ^ (0.497 : ℝ)) := Real.exp_le_exp.mpr hL497_27
  have hL002_le : L ^ (0.002 : ℝ) ≤ L ^ (0.497 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)
  have hMstep_le :
      (∏ i : Fin 26, (D.V_band i)⁻¹) * 2 * (D.Z_box.card : ℝ) * ∏ i : Fin 26, ((D.P_band i).card : ℝ) ≤
        Real.exp (264 * L ^ (0.497 : ℝ)) := by
    calc
      _ ≤ ((2 : ℝ) ^ 26 * 2) * Real.exp (211 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.002 : ℝ)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hprod_Vinv (by norm_num)) hZbox_card
              (Nat.cast_nonneg _) (by positivity)) hprod_Pcard
              (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
      _ = (2 : ℝ) ^ 27 * (Real.exp (211 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.002 : ℝ))) := by ring
      _ ≤ Real.exp (L ^ (0.497 : ℝ)) * (Real.exp (211 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ))) :=
            mul_le_mul h2_27 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)))
              (by positivity) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (264 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  -- 4. Bound `D.σ * #D.rootFiber ≤ exp(156 * L^0.497)`.
  have hJ1_le : ((concreteJ L + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ) := by
    have h1L : 1 ≤ L ^ (0.495 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    change ((Nat.floor (L ^ (0.495 : ℝ)) + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ)
    push_cast; linarith [Nat.floor_le (Real.rpow_nonneg (le_of_lt hL0) (0.495 : ℝ))]
  have hσ_le : D.σ ≤ Real.exp (52 * L ^ (0.495 : ℝ)) := by
    unfold DyadOperatorData.σ
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      ∏ i : Fin 26, (D.V_band i)⁻¹ ^ (concreteJ L + 1)
          ≤ ∏ _i : Fin 26, (2 : ℝ) ^ (concreteJ L + 1) :=
            Finset.prod_le_prod (fun i _ => pow_nonneg (inv_nonneg.mpr (le_of_lt (D.hV_band_pos i))) _)
              (fun i _ => pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt (D.hV_band_pos i))) (by
                have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (hV_lo i); norm_num at h; exact h) _)
      _ = ((2 : ℝ) ^ (concreteJ L + 1)) ^ 26 := by simp
      _ ≤ ((Real.exp 1) ^ (concreteJ L + 1)) ^ 26 := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2e _) 26
      _ = Real.exp (26 * ((concreteJ L + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (52 * L ^ (0.495 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hroot_card : (D.rootFiber.card : ℝ) ≤ Real.exp (104 * L ^ (0.497 : ℝ)) := by
    have hcard_nat : D.rootFiber.card ≤ ∏ i : Fin 26, ((D.P_band i).card ^ (concreteJ L + 1)) := by
      let f : D.State → (∀ i : Fin 26, Fin (concreteJ L + 1) → {q : ℕ // q ∈ D.P_band i}) := fun s => s.2.1
      have hinj : Set.InjOn f (D.rootFiber : Set D.State) := by
        intro s₁ hs₁ s₂ hs₂ heq
        have hz1 : s₁.1.1 = (1, 0) := (Finset.mem_filter.mp hs₁).2
        have hz2 : s₂.1.1 = (1, 0) := (Finset.mem_filter.mp hs₂).2
        exact Prod.ext (Subtype.ext (hz1.trans hz2.symm)) (Subtype.ext heq)
      calc
        D.rootFiber.card = (D.rootFiber.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (∀ i : Fin 26, Fin (concreteJ L + 1) → {q : ℕ // q ∈ D.P_band i})).card :=
              Finset.card_le_card (Finset.subset_univ _)
        _ = ∏ i : Fin 26, ((D.P_band i).card ^ (concreteJ L + 1)) := by
              simp [Fintype.card_pi, Fintype.card_coe]
    have hcast : ((∏ i : Fin 26, (D.P_band i).card ^ (concreteJ L + 1) : ℕ) : ℝ) =
        ∏ i : Fin 26, ((D.P_band i).card : ℝ) ^ (concreteJ L + 1) := by push_cast; rfl
    have h1 : (D.rootFiber.card : ℝ) ≤ ∏ i : Fin 26, ((D.P_band i).card : ℝ) ^ (concreteJ L + 1) := by
      rw [← hcast]; exact_mod_cast hcard_nat
    have hpow : L ^ (0.495 : ℝ) * L ^ (0.002 : ℝ) = L ^ (0.497 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    calc
      (D.rootFiber.card : ℝ)
          ≤ ∏ i : Fin 26, (Real.exp (2 * L ^ (0.002 : ℝ))) ^ (concreteJ L + 1) :=
            h1.trans (Finset.prod_le_prod (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
              (fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (omega27Band_prime_and_card_le hL1_ge i).2 _))
      _ = Real.exp (52 * ((concreteJ L + 1 : ℕ) : ℝ) * L ^ (0.002 : ℝ)) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1; push_cast; ring
      _ ≤ Real.exp (104 * L ^ (0.497 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have := mul_le_mul_of_nonneg_right hJ1_le (Real.rpow_nonneg (le_of_lt hL0) (0.002 : ℝ))
            calc
              52 * ((concreteJ L + 1 : ℕ) : ℝ) * L ^ (0.002 : ℝ)
                  = 52 * (((concreteJ L + 1 : ℕ) : ℝ) * L ^ (0.002 : ℝ)) := by ring
              _ ≤ 52 * (2 * L ^ (0.495 : ℝ) * L ^ (0.002 : ℝ)) := by linarith
              _ = 104 * (L ^ (0.495 : ℝ) * L ^ (0.002 : ℝ)) := by ring
              _ = 104 * L ^ (0.497 : ℝ) := by rw [hpow]
  -- 5. Assemble via `sum_abs_walkWeight_le`!
  obtain ⟨hrow, hcol⟩ := symGeomKernel_row_col_sum_le D (by norm_num) hker2
  have hrow' : ∀ s : D.State, ∑ t : D.State, |D.symGeomKernel s t| ≤ Real.exp (264 * L ^ (0.497 : ℝ)) :=
    fun s => (hrow s).trans hMstep_le
  have hcol' : ∀ t : D.State, ∑ s : D.State, |D.symGeomKernel s t| ≤ Real.exp (264 * L ^ (0.497 : ℝ)) :=
    fun t => (hcol t).trans hMstep_le
  have hsum := sum_abs_walkWeight_le D (concreteR L) (le_of_lt (Real.exp_pos _)) hrow' hcol'
  have hR_le : (concreteR L : ℝ) ≤ 2 * L ^ (0.498 : ℝ) := by
    have h1L : 1 ≤ L ^ (0.498 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    have hlt := Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg (le_of_lt hL0) (0.498 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2))
    change (Nat.ceil (L ^ (0.498 : ℝ) / 2) : ℝ) ≤ _; linarith
  have hpow995 : L ^ (0.498 : ℝ) * L ^ (0.497 : ℝ) = L ^ (0.995 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hL495_le : L ^ (0.495 : ℝ) ≤ L ^ (0.995 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)
  have hL497_le : L ^ (0.497 : ℝ) ≤ L ^ (0.995 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)
  calc
    ∑ γ ∈ D.consistentWalks (concreteR L), |D.walkWeight γ|
        ≤ D.σ * (D.rootFiber.card : ℝ) * (Real.exp (264 * L ^ (0.497 : ℝ))) ^ (2 * concreteR L) := hsum
    _ ≤ (Real.exp (52 * L ^ (0.495 : ℝ)) * Real.exp (104 * L ^ (0.497 : ℝ))) *
          Real.exp ((2 * concreteR L : ℕ) * (264 * L ^ (0.497 : ℝ))) := by
          rw [← Real.exp_nat_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hσ_le hroot_card (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
            (le_of_lt (Real.exp_pos _))
    _ = Real.exp (52 * L ^ (0.495 : ℝ) + 104 * L ^ (0.497 : ℝ) + 528 * (concreteR L : ℝ) * L ^ (0.497 : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ Real.exp (1212 * L ^ (0.995 : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 := mul_le_mul_of_nonneg_right hR_le (Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ))
          rw [mul_assoc, hpow995] at h1
          linarith

end WalkWeightEnvelope

/-! ## Section 3: `hExp1`, `E_exp_sum`, and Boundary-Cube Envelope `B_bdry_max` -/

section ExpAndBoundaryEnvelopes

/-- **`hExp1` (`walkExpH ≤ 1`):** on `concreteOmega27Dyad`, every unlisted prime satisfies
`q ≥ exp(L^0.001) ≥ 4 (2 R + 1)`, so `walkExpH ≤ (2 R + 1) / (q + 1) ≤ 1`. -/
theorem concreteOmega27Dyad_walkExpH_le_one {N : ℕ} (hN : 1 ≤ N) {U V d₀ Y L : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (hp_ge : ∀ i : Fin 26, ∀ p ∈ omega27Band N L i, Real.exp (L ^ (0.001 : ℝ)) ≤ (p : ℝ))
    {R : ℕ} (h4R : 4 * (2 * (R : ℝ) + 1) ≤ Real.exp (L ^ (0.001 : ℝ))) :
    let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
    ∀ γ ∈ D.consistentWalks R, ∀ q ∈ D.walkUp γ,
      walkExpH (D.walkZ γ) (vertexMult R) D.ρ q ≤ 1 := by
  intro D γ _ q hq
  have hq_all : q ∈ D.P_all := (Finset.mem_sdiff.mp hq).1
  have hq_pr : Nat.Prime q := D.mem_P_all_prime hq_all
  have hq_cop : Nat.Coprime q (D.N : ℤ).natAbs := by simpa [Int.natAbs_natCast] using D.mem_P_all_copN hq_all
  have hle := (walkH_eq_sum_reps (H := (D.N : ℤ)) (D.walkZ γ) (vertexMult R) D.hρ0 D.hρ1
    (fun j => vertexMult_nonneg R j) (fun j => D.hZ_prim _ (γ j).1.2) hq_pr hq_cop).2.2.2.2
  have hq_ge : Real.exp (L ^ (0.001 : ℝ)) ≤ (q : ℝ) := by
    rcases Finset.mem_biUnion.mp hq_all with ⟨i, _, hi⟩; exact hp_ge i q hi
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  exact hle.trans ((div_le_one hq1_pos).mpr (by linarith))

/-- **`hExp_sum_le` (`E_exp_sum = 26 * (2 * R + 1)`):**
since `D.walkUp γ ⊆ ⋃_i P_i^N` and `∑_{q ∈ P_i^N} (q + 1)⁻¹ ≤ V_i^N ≤ 1`, every walk satisfies
`∑_{q ∈ walkUp γ} (2 R + 1) / (q + 1) ≤ 26 * (2 * R + 1)`. -/
theorem concreteOmega27Dyad_exp_sum_le {N : ℕ} (hN : 1 ≤ N) {U V d₀ Y L : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (hV_le1 : ∀ i : Fin 26, omega27BandMass N L i ≤ 1) (R : ℕ) :
    let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
    ∀ γ ∈ D.consistentWalks R,
      ∑ q ∈ D.walkUp γ, ((2 * (R : ℝ) + 1) / ((q : ℝ) + 1)) ≤ 26 * (2 * (R : ℝ) + 1) := by
  intro D γ _
  have hsub : D.walkUp γ ⊆ D.P_all := Finset.sdiff_subset
  have hdisj_all : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 26)) : Set (Fin 26)) (omega27Band N L) :=
    fun _ _ _ _ hne => hP_disj hne
  have hband_sum : ∀ i : Fin 26, ∑ q ∈ omega27Band N L i, ((q : ℝ) + 1)⁻¹ ≤ 1 := by
    intro i
    have h1 : ∑ q ∈ omega27Band N L i, ((q : ℝ) + 1)⁻¹ ≤ omega27BandMass N L i := by
      unfold omega27BandMass
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_omega27Band_iff.mp hq).1.pos
      exact inv_anti₀ hq_pos (by linarith)
    exact h1.trans (hV_le1 i)
  calc
    ∑ q ∈ D.walkUp γ, ((2 * (R : ℝ) + 1) / ((q : ℝ) + 1))
        ≤ ∑ q ∈ D.P_all, ((2 * (R : ℝ) + 1) / ((q : ℝ) + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (2 * (R : ℝ) + 1) * ∑ q ∈ D.P_all, ((q : ℝ) + 1)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun q _ => div_eq_mul_inv _ _)
    _ = (2 * (R : ℝ) + 1) * ∑ i : Fin 26, ∑ q ∈ omega27Band N L i, ((q : ℝ) + 1)⁻¹ := by
          congr 1; exact Finset.sum_biUnion hdisj_all
    _ ≤ (2 * (R : ℝ) + 1) * ∑ _i : Fin 26, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hband_sum i)) (by positivity)
    _ = 26 * (2 * (R : ℝ) + 1) := by simp; ring

/-- Helper: Term 1 of `walkBoundaryBudget` on `concreteGoodStateData` is at most `5000 * exp(157 * L^0.497)`. -/
private lemma concreteGoodStateData_walkBoundaryBudget_term1_le {N : ℕ} {L Y : ℝ}
    (hL1 : 1 ≤ L) (hY : 0 < Y) (hY1 : 1 ≤ Y) (hY_hi : Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (S : Finset ℕ)
    (hDcard : ((concreteDset N L S).card : ℝ) ≤ Real.exp (L ^ (0.497 : ℝ)))
    (hD_abs : ∀ d ∈ concreteDset N L S, |(d : ℝ)| ≤ Real.exp (52 * L ^ (0.497 : ℝ))) :
    let gd := concreteGoodStateData N L Y hP_disj hV_pos hY S
    ((∑ d ∈ gd.Dset, ∑ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
        (4 * (Nat.ceil (1025 * |(((ℓ * d : ℤ) : ℝ))| + 2 * gd.ε₀) + 3) + 2) : ℕ) : ℝ) ≤
      5000 * Real.exp (157 * L ^ (0.497 : ℝ)) := by
  intro gd
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL002_le : L ^ (0.002 : ℝ) ≤ L ^ (0.497 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hLmax_le : (gd.Lmax : ℝ) ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
    have hY15 : Y ^ ((1 : ℝ) / 5) ≤ Y := by
      calc
        Y ^ ((1 : ℝ) / 5) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        _ = Y := Real.rpow_one Y
    exact (Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hY _))).trans
      (hY15.trans (hY_hi.trans (Real.exp_le_exp.mpr (by linarith))))
  have hε0_le1 : gd.ε₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by norm_num)
  have hpt : ∀ d ∈ gd.Dset, ∀ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
      (4 * ((Nat.ceil (1025 * |(((ℓ * d : ℤ) : ℝ))| + 2 * gd.ε₀) : ℝ) + 3) + 2) ≤
        5000 * Real.exp (104 * L ^ (0.497 : ℝ)) := by
    intro d hd ℓ hℓ
    have hℓ_abs : |(ℓ : ℝ)| ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
      rcases Finset.mem_Icc.mp hℓ with ⟨h1, h2⟩
      rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ ℓ by omega))]
      exact (by exact_mod_cast h2 : (ℓ : ℝ) ≤ (gd.Lmax : ℝ)).trans hLmax_le
    have hprod_abs : |(((ℓ * d : ℤ) : ℝ))| ≤ Real.exp (104 * L ^ (0.497 : ℝ)) := by
      rw [Int.cast_mul, abs_mul]
      calc
        |(ℓ : ℝ)| * |(d : ℝ)| ≤ Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ)) :=
          mul_le_mul hℓ_abs (hD_abs d hd) (abs_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (104 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hceil_lt := Nat.ceil_lt_add_one
      (add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (mul_nonneg (by norm_num) gd.hε₀) :
        0 ≤ 1025 * |(((ℓ * d : ℤ) : ℝ))| + 2 * gd.ε₀)
    have h1_le : (1 : ℝ) ≤ Real.exp (104 * L ^ (0.497 : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)))
    linarith
  have hcard_Icc : ((Finset.Icc (1 : ℤ) (gd.Lmax : ℤ)).card : ℝ) = (gd.Lmax : ℝ) := by
    rw [Int.card_Icc]; have : ((gd.Lmax : ℤ) + 1 - 1).toNat = gd.Lmax := by omega
    rw [this]
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  calc
    ∑ d ∈ gd.Dset, ∑ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
        (4 * ((Nat.ceil (1025 * |(((ℓ * d : ℤ) : ℝ))| + 2 * gd.ε₀) : ℝ) + 3) + 2)
        ≤ ∑ _d ∈ gd.Dset, ∑ _ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
            (5000 * Real.exp (104 * L ^ (0.497 : ℝ))) :=
          Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun ℓ hℓ => hpt d hd ℓ hℓ))
    _ = (gd.Dset.card : ℝ) * (gd.Lmax : ℝ) * (5000 * Real.exp (104 * L ^ (0.497 : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_Icc]; ring
    _ ≤ (Real.exp (L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ))) *
          (5000 * Real.exp (104 * L ^ (0.497 : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hDcard hLmax_le (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
            (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _)))
    _ = 5000 * Real.exp (157 * L ^ (0.497 : ℝ)) := by
          have h1 : Real.exp (L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ)) *
              Real.exp (104 * L ^ (0.497 : ℝ)) = Real.exp (157 * L ^ (0.497 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [← h1]; ring

/-- Helper: each subset term in Term 2 of `walkBoundaryBudget` on `concreteGoodStateData` is at most
`10000 * exp(314 * L^0.497)`. -/
private lemma concreteGoodStateData_walkBoundaryBudget_term2_I_le {N : ℕ} {L Y : ℝ}
    (hL1 : 1 ≤ L) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (S : Finset ℕ)
    (hDcard : ((concreteDset N L S).card : ℝ) ≤ Real.exp (L ^ (0.497 : ℝ)))
    (hD_abs : ∀ d ∈ concreteDset N L S, |(d : ℝ)| ≤ Real.exp (52 * L ^ (0.497 : ℝ)))
    (I : Finset (Fin 26)) :
    let gd := concreteGoodStateData N L Y hP_disj hV_pos hY S
    ((∑ t ∈ gd.Tf I, ∑ p2 ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2),
        (4 * (Nat.ceil (1025 * |(((p2.1 - p2.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) + 3) + 2) : ℕ) : ℝ) ≤
      10000 * Real.exp (314 * L ^ (0.497 : ℝ)) := by
  intro gd
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL002_le : L ^ (0.002 : ℝ) ≤ L ^ (0.497 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hTf_card : ((gd.Tf I).card : ℝ) ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
    change ((concreteTf N L I).card : ℝ) ≤ _
    have h1 : (concreteTf N L I).card ≤ ∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I},
        (omega27Band N L i.1).card :=
      Finset.card_image_le.trans (le_of_eq (Fintype.card_piFinset _))
    have h2 : ((concreteTf N L I).card : ℝ) ≤
        ∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, ((omega27Band N L i.1).card : ℝ) := by
      have hc : ((∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, (omega27Band N L i.1).card : ℕ) : ℝ) =
          ∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, ((omega27Band N L i.1).card : ℝ) := by push_cast; rfl
      rw [← hc]; exact_mod_cast h1
    have hcard_le : ((Finset.univ : Finset (Fin 26)) \ I).card ≤ 26 :=
      (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
    calc
      ((concreteTf N L I).card : ℝ)
          ≤ ∏ _i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, Real.exp (2 * L ^ (0.002 : ℝ)) :=
            h2.trans (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
              (fun i _ => (omega27Band_prime_and_card_le hL1 i.1).2))
      _ = Real.exp ((((Finset.univ : Finset (Fin 26)) \ I).card : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
      _ ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hcr : (((Finset.univ : Finset (Fin 26)) \ I).card : ℝ) ≤ 26 := by exact_mod_cast hcard_le
            have h1 := mul_le_mul hcr (by linarith : 2 * L ^ (0.002 : ℝ) ≤ 2 * L ^ (0.497 : ℝ))
              (by positivity) (by norm_num)
            linarith
  have hTf_abs : ∀ t ∈ gd.Tf I, |(t : ℝ)| ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    have hcard_le : ((Finset.univ : Finset (Fin 26)) \ I).card ≤ 26 :=
      (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
    calc
      ∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, (a i : ℝ)
          ≤ ∏ _i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, Real.exp (2 * L ^ (0.002 : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
              (fun i _ => (omega27Band_prime_and_card_le hL1 i.1).1 _ ((Fintype.mem_piFinset.mp ha) i))
      _ = Real.exp ((((Finset.univ : Finset (Fin 26)) \ I).card : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
      _ ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hcr : (((Finset.univ : Finset (Fin 26)) \ I).card : ℝ) ≤ 26 := by exact_mod_cast hcard_le
            have h1 := mul_le_mul hcr (by linarith : 2 * L ^ (0.002 : ℝ) ≤ 2 * L ^ (0.497 : ℝ))
              (by positivity) (by norm_num)
            linarith
  have hDZ_card : ((gd.DZ I).card : ℝ) ≤ Real.exp (53 * L ^ (0.497 : ℝ)) := by
    change ((concreteDZ N L S I).card : ℝ) ≤ _
    unfold concreteDZ
    split_ifs with hI
    · let I_rest := I.erase (I.max' hI)
      have hcard_le : I_rest.card ≤ 26 := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
      have h1 : (((concreteDset N L S ×ˢ
          Fintype.piFinset (fun i : {i : Fin 26 // i ∈ I_rest} => omega27Band N L i.1)).image
            (fun p => p.1 * ((∏ i : {i : Fin 26 // i ∈ I_rest}, p.2 i : ℕ) : ℤ))).card : ℝ) ≤
          ((concreteDset N L S).card : ℝ) *
            ∏ i : {i : Fin 26 // i ∈ I_rest}, ((omega27Band N L i.1).card : ℝ) := by
        have hn : ((concreteDset N L S ×ˢ
            Fintype.piFinset (fun i : {i : Fin 26 // i ∈ I_rest} => omega27Band N L i.1)).image
              (fun p => p.1 * ((∏ i : {i : Fin 26 // i ∈ I_rest}, p.2 i : ℕ) : ℤ))).card ≤
            (concreteDset N L S).card * ∏ i : {i : Fin 26 // i ∈ I_rest}, (omega27Band N L i.1).card :=
          Finset.card_image_le.trans (by rw [Finset.card_product, Fintype.card_piFinset])
        exact_mod_cast hn
      have h2 : ∏ i : {i : Fin 26 // i ∈ I_rest}, ((omega27Band N L i.1).card : ℝ) ≤
          Real.exp (52 * L ^ (0.497 : ℝ)) := by
        calc
          _ ≤ ∏ _i : {i : Fin 26 // i ∈ I_rest}, Real.exp (2 * L ^ (0.002 : ℝ)) :=
                Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
                  (fun i _ => (omega27Band_prime_and_card_le hL1 i.1).2)
          _ = Real.exp ((I_rest.card : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
          _ ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_
                have hcr : (I_rest.card : ℝ) ≤ 26 := by exact_mod_cast hcard_le
                have hmul := mul_le_mul hcr (by linarith : 2 * L ^ (0.002 : ℝ) ≤ 2 * L ^ (0.497 : ℝ))
                  (by positivity) (by norm_num)
                linarith
      calc
        _ ≤ Real.exp (L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ)) :=
              h1.trans (mul_le_mul hDcard h2 (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (le_of_lt (Real.exp_pos _)))
        _ = Real.exp (53 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    · simp; positivity
  have hDZ_abs : ∀ d ∈ gd.DZ I, |(d : ℝ)| ≤ Real.exp (104 * L ^ (0.497 : ℝ)) := by
    intro d hd
    change d ∈ concreteDZ N L S I at hd
    unfold concreteDZ at hd
    split_ifs at hd with hI
    · let I_rest := I.erase (I.max' hI)
      rcases Finset.mem_image.mp hd with ⟨⟨d0, qv⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨hd0, hqv⟩
      dsimp only
      have habs_q : |((∏ i : {i : Fin 26 // i ∈ I_rest}, qv i : ℕ) : ℝ)| =
          ((∏ i : {i : Fin 26 // i ∈ I_rest}, qv i : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [Int.cast_mul, Int.cast_natCast, abs_mul, habs_q]
      have hcard_le : I_rest.card ≤ 26 := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
      have hq_le : ((∏ i : {i : Fin 26 // i ∈ I_rest}, qv i : ℕ) : ℝ) ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
        push_cast
        calc
          _ ≤ ∏ _i : {i : Fin 26 // i ∈ I_rest}, Real.exp (2 * L ^ (0.002 : ℝ)) :=
                Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
                  (fun i _ => (omega27Band_prime_and_card_le hL1 i.1).1 _ ((Fintype.mem_piFinset.mp hqv) i))
          _ = Real.exp ((I_rest.card : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
          _ ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_
                have hcr : (I_rest.card : ℝ) ≤ 26 := by exact_mod_cast hcard_le
                have hmul := mul_le_mul hcr (by linarith : 2 * L ^ (0.002 : ℝ) ≤ 2 * L ^ (0.497 : ℝ))
                  (by positivity) (by norm_num)
                linarith
      calc
        |(d0 : ℝ)| * ((∏ i : {i : Fin 26 // i ∈ I_rest}, qv i : ℕ) : ℝ)
            ≤ Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ)) :=
              mul_le_mul (hD_abs d0 hd0) hq_le (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (104 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    · simp at hd
  have hδ_le : gd.δI I ≤ 100 := by
    change concreteDeltaI L I ≤ 100
    unfold concreteDeltaI; split_ifs with hI
    · have hle1 : Real.exp (-(L ^ omega27BandExp (I.max' hI))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg (le_of_lt hL0) (omega27BandExp (I.max' hI))])
      linarith
    · norm_num
  have hpt : ∀ t ∈ gd.Tf I, ∀ p2 ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2),
      (4 * ((Nat.ceil (1025 * |(((p2.1 - p2.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) : ℝ) + 3) + 2) ≤
        10000 * Real.exp (156 * L ^ (0.497 : ℝ)) := by
    intro t ht p2 hp2
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp2).1 with ⟨h1, h2⟩
    have hdiff : |(p2.1 : ℝ) - (p2.2 : ℝ)| ≤ 2 * Real.exp (104 * L ^ (0.497 : ℝ)) :=
      (abs_sub _ _).trans (by linarith [hDZ_abs p2.1 h1, hDZ_abs p2.2 h2])
    have hprod_abs : |(((p2.1 - p2.2) * t : ℤ) : ℝ)| ≤ 2 * Real.exp (156 * L ^ (0.497 : ℝ)) := by
      rw [Int.cast_mul, Int.cast_sub, abs_mul]
      calc
        |(p2.1 : ℝ) - (p2.2 : ℝ)| * |(t : ℝ)|
            ≤ (2 * Real.exp (104 * L ^ (0.497 : ℝ))) * Real.exp (52 * L ^ (0.497 : ℝ)) :=
              mul_le_mul hdiff (hTf_abs t ht) (abs_nonneg _) (by positivity)
        _ = 2 * Real.exp (156 * L ^ (0.497 : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hceil_lt := Nat.ceil_lt_add_one
      (add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (mul_nonneg (by norm_num) (gd.hδI I)) :
        0 ≤ 1025 * |(((p2.1 - p2.2) * t : ℤ) : ℝ)| + 2 * gd.δI I)
    have h1_le : (1 : ℝ) ≤ Real.exp (156 * L ^ (0.497 : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)))
    linarith
  have hfilt_card : (((gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2)).card : ℝ) ≤
      Real.exp (106 * L ^ (0.497 : ℝ)) := by
    have h1 : (((gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2)).card : ℝ) ≤ ((gd.DZ I).card : ℝ) ^ 2 := by
      have hn : ((gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2)).card ≤ (gd.DZ I).card * (gd.DZ I).card :=
        (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_product _ _))
      rw [sq]; exact_mod_cast hn
    calc
      _ ≤ (Real.exp (53 * L ^ (0.497 : ℝ))) ^ 2 := h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hDZ_card 2)
      _ = Real.exp (106 * L ^ (0.497 : ℝ)) := by rw [sq, ← Real.exp_add]; congr 1; ring
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  calc
    ∑ t ∈ gd.Tf I, ∑ p2 ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2),
        (4 * ((Nat.ceil (1025 * |(((p2.1 - p2.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) : ℝ) + 3) + 2)
        ≤ ∑ _t ∈ gd.Tf I, ∑ _p2 ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2),
            (10000 * Real.exp (156 * L ^ (0.497 : ℝ))) :=
          Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun p2 hp2 => hpt t ht p2 hp2))
    _ = ((gd.Tf I).card : ℝ) * (((gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2)).card : ℝ) *
          (10000 * Real.exp (156 * L ^ (0.497 : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (106 * L ^ (0.497 : ℝ))) *
          (10000 * Real.exp (156 * L ^ (0.497 : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hTf_card hfilt_card (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
            (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _)))
    _ = 10000 * Real.exp (314 * L ^ (0.497 : ℝ)) := by
          have h1 : Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (106 * L ^ (0.497 : ℝ)) *
              Real.exp (156 * L ^ (0.497 : ℝ)) = Real.exp (314 * L ^ (0.497 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [← h1]; ring

/-- Helper: full `walkBoundaryBudget` bound `≤ exp(390 * L^0.497)` on `concreteGoodStateData`. -/
private lemma concreteGoodStateData_walkBoundaryBudget_le {N : ℕ} {L Y : ℝ}
    (hL1 : 1 ≤ L) (hY : 0 < Y) (hY1 : 1 ≤ Y) (hY_hi : Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (hBig : 5000 + (2 : ℝ) ^ 26 * 10000 + 2 ≤ L ^ (0.497 : ℝ))
    (hJ26 : ((concreteJ L + 1 : ℕ) : ℝ) ^ 26 ≤ Real.exp (L ^ (0.497 : ℝ)))
    (S : Finset ℕ) (hS_card : ∀ i : Fin 26, (S ∩ omega27Band N L i).card ≤ concreteJ L + 1) :
    (walkBoundaryBudget (concreteGoodStateData N L Y hP_disj hV_pos hY S) : ℝ) ≤
      Real.exp (390 * L ^ (0.497 : ℝ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let gd := concreteGoodStateData N L Y hP_disj hV_pos hY S
  have hD_abs : ∀ d ∈ concreteDset N L S, |(d : ℝ)| ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨choice, hch, rfl⟩
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    have hband : ∀ i : Fin 26,
        (∏ q ∈ (S ∩ omega27Band N L i).erase (choice i), (q : ℝ)) ≤ Real.exp (2 * L ^ (0.497 : ℝ)) := by
      intro i
      have hcard_er : ((S ∩ omega27Band N L i).erase (choice i)).card ≤ concreteJ L := by
        have hmem_ch : choice i ∈ S ∩ omega27Band N L i := (Fintype.mem_piFinset.mp hch) i
        rw [Finset.card_erase_of_mem hmem_ch]
        have := hS_card i; omega
      have hJ_le : (concreteJ L : ℝ) ≤ L ^ (0.495 : ℝ) :=
        Nat.floor_le (Real.rpow_nonneg (le_of_lt hL0) _)
      have hpow : L ^ (0.495 : ℝ) * L ^ (0.002 : ℝ) = L ^ (0.497 : ℝ) := by
        rw [← Real.rpow_add hL0]; norm_num
      calc
        ∏ q ∈ (S ∩ omega27Band N L i).erase (choice i), (q : ℝ)
            ≤ ∏ _q ∈ (S ∩ omega27Band N L i).erase (choice i), Real.exp (2 * L ^ (0.002 : ℝ)) :=
              Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
                (fun q hq => (omega27Band_prime_and_card_le hL1 i).1 q (Finset.mem_inter.mp (Finset.mem_erase.mp hq).2).2)
        _ = Real.exp ((((S ∩ omega27Band N L i).erase (choice i)).card : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
              rw [Finset.prod_const, ← Real.exp_nat_mul]
        _ ≤ Real.exp (2 * L ^ (0.497 : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 : (((S ∩ omega27Band N L i).erase (choice i)).card : ℝ) ≤ L ^ (0.495 : ℝ) :=
                (Nat.cast_le.mpr hcard_er).trans hJ_le
              have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * L ^ (0.002 : ℝ))
              calc
                _ ≤ L ^ (0.495 : ℝ) * (2 * L ^ (0.002 : ℝ)) := h2
                _ = 2 * (L ^ (0.495 : ℝ) * L ^ (0.002 : ℝ)) := by ring
                _ = 2 * L ^ (0.497 : ℝ) := by rw [hpow]
    calc
      ∏ i : Fin 26, ∏ q ∈ (S ∩ omega27Band N L i).erase (choice i), (q : ℝ)
          ≤ ∏ _i : Fin 26, Real.exp (2 * L ^ (0.497 : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (fun i _ => hband i)
      _ = Real.exp (52 * L ^ (0.497 : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; congr 1; norm_num; ring
  have hDcard : ((concreteDset N L S).card : ℝ) ≤ Real.exp (L ^ (0.497 : ℝ)) :=
    (by exact_mod_cast concreteDset_card_le N L S hS_card : ((concreteDset N L S).card : ℝ) ≤
      ((concreteJ L + 1 : ℕ) : ℝ) ^ 26).trans hJ26
  have hterm1 := concreteGoodStateData_walkBoundaryBudget_term1_le hL1 hY hY1 hY_hi hP_disj hV_pos S hDcard hD_abs
  have hterm2 : ∀ I : Finset (Fin 26),
      ((∑ t ∈ gd.Tf I, ∑ p2 ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2),
          (4 * (Nat.ceil (1025 * |(((p2.1 - p2.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) + 3) + 2) : ℕ) : ℝ) ≤
        10000 * Real.exp (314 * L ^ (0.497 : ℝ)) :=
    fun I => concreteGoodStateData_walkBoundaryBudget_term2_I_le hL1 hY hP_disj hV_pos S hDcard hD_abs I
  have hsum2 :
      ((∑ I ∈ (Finset.univ : Finset (Finset (Fin 26))).erase ∅,
          ∑ t ∈ gd.Tf I, ∑ p2 ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2),
            (4 * (Nat.ceil (1025 * |(((p2.1 - p2.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) + 3) + 2) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 26 * (10000 * Real.exp (314 * L ^ (0.497 : ℝ))) := by
    rw [Nat.cast_sum]
    have hcard_U : (((Finset.univ : Finset (Finset (Fin 26))).erase ∅).card : ℝ) ≤ (2 : ℝ) ^ 26 := by
      have hn : ((Finset.univ : Finset (Finset (Fin 26))).erase ∅).card ≤ 2 ^ 26 :=
        (Finset.card_erase_le).trans (by simp)
      exact_mod_cast hn
    calc
      _ ≤ ∑ _I ∈ (Finset.univ : Finset (Finset (Fin 26))).erase ∅, (10000 * Real.exp (314 * L ^ (0.497 : ℝ))) :=
            Finset.sum_le_sum (fun I _ => hterm2 I)
      _ = (((Finset.univ : Finset (Finset (Fin 26))).erase ∅).card : ℝ) * (10000 * Real.exp (314 * L ^ (0.497 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ 26 * (10000 * Real.exp (314 * L ^ (0.497 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_U (by positivity)
  have h157_le : Real.exp (157 * L ^ (0.497 : ℝ)) ≤ Real.exp (314 * L ^ (0.497 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)])
  have h1_le : (1 : ℝ) ≤ Real.exp (314 * L ^ (0.497 : ℝ)) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)))
  have hpref_le : 5000 + (2 : ℝ) ^ 26 * 10000 + 2 ≤ Real.exp (L ^ (0.497 : ℝ)) :=
    hBig.trans (by linarith [Real.add_one_le_exp (L ^ (0.497 : ℝ))])
  change ((walkBoundaryBudget gd : ℕ) : ℝ) ≤ _
  unfold walkBoundaryBudget
  rw [Nat.cast_add, Nat.cast_add]
  have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2cast]
  calc
    _ ≤ (5000 + (2 : ℝ) ^ 26 * 10000 + 2) * Real.exp (314 * L ^ (0.497 : ℝ)) := by linarith
    _ ≤ Real.exp (L ^ (0.497 : ℝ)) * Real.exp (314 * L ^ (0.497 : ℝ)) :=
          mul_le_mul_of_nonneg_right hpref_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (315 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (390 * L ^ (0.497 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)])

/-- **`hB_le` (`B_bdry_max = exp(400 * L^0.497)`):**
bounds `walkBoundaryBudget` for `concreteGoodStateData` and invokes
`RootToIntegral2R.boundaryCubes_walk_region_le` on every walk of `concreteOmega27Dyad`. -/
theorem concreteOmega27Dyad_boundaryCubes_le (C_H C_X : ℝ) (hCH : 0 < C_H) (hCX : 1 ≤ C_X) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {U V d₀ Y x X L : ℝ}
        (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀) (hY : 0 < Y)
        (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
        (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i),
        L₀ ≤ L → Real.exp L ≤ x →
        1 ≤ Y → Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)) →
        d₀ ≤ Real.exp (52 * L ^ (0.497 : ℝ)) →
        (N : ℝ) ≤ C_H * U * V → U * V = d₀ * X * Y → 0 < X → X ≤ C_X * (N : ℝ) →
        let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
        let M : ℕ := Nat.ceil (x ^ ((1 : ℝ) / 8000))
        ∀ γ ∈ D.consistentWalks (concreteR L),
          ((boundaryCubes M (D.walkG γ)).card : ℝ) ≤
            Real.exp (400 * L ^ (0.497 : ℝ)) * (M : ℝ) ^ 2 := by
  -- Thresholds:
  -- (a) `32 * exp(105 * L^0.497) ≤ exp(L / 8000)` (for `|z.2| / M ≤ 1 / 32`),
  -- (b) `544 * C_X ≤ L^0.497`,
  -- (c) `(2 * L^0.495)^52 ≤ exp(L^0.497)` (since `52 * log(2 * L^0.495) ≤ L^0.497`),
  -- (d) `6 * L^0.498 ≤ exp(L^0.497)`,
  -- (e) `L^0.497 ≥ max 100 (1920 * (C_H + 20) + 10000)`.
  obtain ⟨L1, hL1_2, hL1⟩ :=
    exists_const_mul_rpow_le_rpow (8000 * 106) 0.497 1 (by positivity) (by norm_num)
  obtain ⟨L2, _, hL2⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le ((2 : ℝ) ^ 52) (52 * 0.495) 1 0.497 0 (by positivity) (by norm_num) (by norm_num)
  obtain ⟨L3, _, hL3⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le 6 0.498 1 0.497 0 (by positivity) (by norm_num) (by norm_num)
  let A_const : ℝ := max (max 100 (544 * C_X)) (2 ^ 26 * 200000 + 20000 * (C_H + 20))
  let L4 : ℝ := A_const ^ (3 : ℕ)
  let L₀ : ℝ := max (max L1 L2) (max L3 L4)
  refine ⟨L₀, le_trans hL1_2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N hN U V d₀ Y x X L hU hV hd₀ hY hP_disj hV_pos hL hx_exp hY1 hY_hi hd₀_le hN_bd hUV hX_pos hX_le
  have hL_1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_2 : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_3 : L3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_4 : L4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL2_ge : 2 ≤ L := le_trans hL1_2 hL_1
  have hL1_ge : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hL002_le : L ^ (0.002 : ℝ) ≤ L ^ (0.497 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)
  have hA_le : A_const ≤ L ^ (0.497 : ℝ) := by
    have h1 : A_const ≤ L ^ ((1 : ℝ) / 3) := by
      have hA_nn : 0 ≤ A_const := le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
      have hr := Real.rpow_le_rpow (by positivity) hL_4 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      dsimp only [L4] at hr
      rw [← Real.rpow_natCast A_const 3, ← Real.rpow_mul hA_nn] at hr
      norm_num at hr; exact hr
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num))
  have h100_le : 100 ≤ L ^ (0.497 : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hA_le
  have h544_CX : 544 * C_X ≤ L ^ (0.497 : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hA_le
  have hBig_le : 2 ^ 26 * 200000 + 20000 * (C_H + 20) ≤ L ^ (0.497 : ℝ) := (le_max_right _ _).trans hA_le
  -- Bound `Kmax ≤ exp(105 * L^0.497)`.
  have hKmax_le : ((Nat.floor (544 * U * V / (N : ℝ)) : ℕ) : ℝ) ≤ Real.exp (105 * L ^ (0.497 : ℝ)) := by
    have h544_exp : 544 * C_X ≤ Real.exp (L ^ (0.497 : ℝ)) :=
      h544_CX.trans (by linarith [Real.add_one_le_exp (L ^ (0.497 : ℝ))])
    have hXN : X / (N : ℝ) ≤ C_X := (div_le_iff₀ hN_pos).mpr hX_le
    calc
      ((Nat.floor (544 * U * V / (N : ℝ)) : ℕ) : ℝ)
          ≤ 544 * U * V / (N : ℝ) := Nat.floor_le (by positivity)
      _ = 544 * (X / (N : ℝ)) * (d₀ * Y) := by rw [mul_assoc 544 U V, hUV]; ring
      _ ≤ (544 * C_X) * (Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.002 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hXN (by norm_num))
              (mul_le_mul hd₀_le hY_hi (le_of_lt hY) (le_of_lt (Real.exp_pos _)))
              (mul_nonneg (le_of_lt hd₀) (le_of_lt hY)) (by positivity)
      _ ≤ Real.exp (L ^ (0.497 : ℝ)) * (Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ))) :=
            mul_le_mul h544_exp (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)))
              (by positivity) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (105 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
  let M : ℕ := Nat.ceil (x ^ ((1 : ℝ) / 8000))
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L) hx_exp
  have hM_ge_exp : Real.exp (L / 8000) ≤ (M : ℝ) := by
    calc
      Real.exp (L / 8000) = (Real.exp L) ^ ((1 : ℝ) / 8000) := by rw [← Real.exp_mul]; congr 1; ring
      _ ≤ x ^ ((1 : ℝ) / 8000) := Real.rpow_le_rpow (le_of_lt (Real.exp_pos L)) hx_exp (by norm_num)
      _ ≤ (M : ℝ) := Nat.le_ceil _
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hx_pos _))
  -- Bound `(2 * L^0.495)^52 ≤ exp(L^0.497)` and `6 * L^0.498 ≤ exp(L^0.497)`.
  have hJ52_le : ((concreteJ L + 1 : ℕ) : ℝ) ^ 52 ≤ Real.exp (L ^ (0.497 : ℝ)) := by
    have hJ1 : ((concreteJ L + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ) := by
      have h1L : 1 ≤ L ^ (0.495 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
      change ((Nat.floor (L ^ (0.495 : ℝ)) + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ)
      push_cast; linarith [Nat.floor_le (Real.rpow_nonneg (le_of_lt hL0) (0.495 : ℝ))]
    have h := hL2 L hL_2; rw [Real.rpow_zero] at h
    have hexp : (2 : ℝ) ^ 52 * L ^ (52 * 0.495 : ℝ) ≤ Real.exp (L ^ (0.497 : ℝ)) := by
      calc
        (2 : ℝ) ^ 52 * L ^ (52 * 0.495 : ℝ)
            = ((2 : ℝ) ^ 52 * L ^ (52 * 0.495 : ℝ) * Real.exp (-1 * L ^ (0.497 : ℝ))) * Real.exp (L ^ (0.497 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (L ^ (0.497 : ℝ)) := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L ^ (0.497 : ℝ)) := one_mul _
    calc
      ((concreteJ L + 1 : ℕ) : ℝ) ^ 52
          ≤ (2 * L ^ (0.495 : ℝ)) ^ 52 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ1 52
      _ = (2 : ℝ) ^ 52 * L ^ (52 * 0.495 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast (L ^ (0.495 : ℝ)) 52, ← Real.rpow_mul (le_of_lt hL0)]
            congr 2; norm_num
      _ ≤ Real.exp (L ^ (0.497 : ℝ)) := hexp
  have hJ26_le : ((concreteJ L + 1 : ℕ) : ℝ) ^ 26 ≤ Real.exp (L ^ (0.497 : ℝ)) := by
    have h1 : (1 : ℝ) ≤ ((concreteJ L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (concreteJ L)
    exact (pow_le_pow_right₀ h1 (by norm_num : 26 ≤ 52)).trans hJ52_le
  have h2R1_le : 2 * (concreteR L : ℝ) + 1 ≤ Real.exp (L ^ (0.497 : ℝ)) := by
    have hR_le : (concreteR L : ℝ) ≤ 2 * L ^ (0.498 : ℝ) := by
      have h1L : 1 ≤ L ^ (0.498 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
      have hlt := Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg (le_of_lt hL0) (0.498 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2))
      change (Nat.ceil (L ^ (0.498 : ℝ) / 2) : ℝ) ≤ _; linarith
    have h1L : 1 ≤ L ^ (0.498 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    have h := hL3 L hL_3; rw [Real.rpow_zero] at h
    have hexp : 6 * L ^ (0.498 : ℝ) ≤ Real.exp (L ^ (0.497 : ℝ)) := by
      calc
        6 * L ^ (0.498 : ℝ)
            = (6 * L ^ (0.498 : ℝ) * Real.exp (-1 * L ^ (0.497 : ℝ))) * Real.exp (L ^ (0.497 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (L ^ (0.497 : ℝ)) := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L ^ (0.497 : ℝ)) := one_mul _
    linarith
  -- Bound `walkBoundaryBudget (D.gd_at (D.primesOf p))` for every `p : D.PrimeList`.
  have hbudget_le : ∀ p : D.PrimeList,
      (walkBoundaryBudget (D.gd_at (D.primesOf p)) : ℝ) ≤ Real.exp (390 * L ^ (0.497 : ℝ)) := by
    intro p
    have hS_card : ∀ i : Fin 26, (D.primesOf p ∩ omega27Band N L i).card ≤ concreteJ L + 1 := by
      intro i
      have hslice : D.primesOf p ∩ omega27Band N L i ⊆
          Finset.univ.image (fun j : Fin (concreteJ L + 1) => (p.1 i j).1) := by
        intro q hq
        rcases Finset.mem_inter.mp hq with ⟨hqS, hqB⟩
        rcases Finset.mem_biUnion.mp hqS with ⟨i', _, hqi'⟩
        rcases Finset.mem_image.mp hqi' with ⟨j, _, rfl⟩
        have hii' : i' = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj hne) (p.1 i' j).2 hqB
        subst hii'
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      exact (Finset.card_le_card hslice).trans (Finset.card_image_le.trans (by simp))
    exact concreteGoodStateData_walkBoundaryBudget_le hL1_ge hY hY1 hY_hi hP_disj hV_pos
      (by linarith) hJ26_le (D.primesOf p) hS_card
  -- Now apply `boundaryCubes_walk_region_le` to any `γ ∈ D.consistentWalks (concreteR L)`!
  dsimp only
  intro γ _
  have hz2_le : ∀ j : Fin (2 * concreteR L + 1), |((D.walkZ γ j).2 : ℝ)| ≤ Real.exp (105 * L ^ (0.497 : ℝ)) := by
    intro j
    have hz_mem : (D.walkZ γ j) ∈ concreteZBox N U V := (γ j).1.2
    unfold concreteZBox at hz_mem
    rcases (Finset.mem_product.mp (Finset.mem_filter.mp hz_mem).1).2 |> Finset.mem_Icc.mp with ⟨hlo, hhi⟩
    have habs : |(D.walkZ γ j).2| ≤ (Nat.floor (544 * U * V / (N : ℝ)) : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
    have hcast : |((D.walkZ γ j).2 : ℝ)| ≤ ((Nat.floor (544 * U * V / (N : ℝ)) : ℕ) : ℝ) := by
      exact_mod_cast habs
    exact hcast.trans hKmax_le
  have hsmall : ∀ j : Fin (2 * concreteR L + 1), |((D.walkZ γ j).2 : ℝ)| / (M : ℝ) ≤ 1 / 32 := by
    intro j
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    rw [div_le_iff₀ hM_pos]
    have h32 : (32 : ℝ) ≤ Real.exp (L ^ (0.497 : ℝ)) :=
      (by linarith : (32 : ℝ) ≤ L ^ (0.497 : ℝ)).trans (by linarith [Real.add_one_le_exp (L ^ (0.497 : ℝ))])
    have h106 : 106 * L ^ (0.497 : ℝ) ≤ L / 8000 := by
      have h := hL1 L hL_1; rw [Real.rpow_one] at h; linarith
    have hexp_le : 32 * Real.exp (105 * L ^ (0.497 : ℝ)) ≤ (M : ℝ) := by
      calc
        32 * Real.exp (105 * L ^ (0.497 : ℝ))
            ≤ Real.exp (L ^ (0.497 : ℝ)) * Real.exp (105 * L ^ (0.497 : ℝ)) :=
              mul_le_mul_of_nonneg_right h32 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (106 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (L / 8000) := Real.exp_le_exp.mpr h106
        _ ≤ (M : ℝ) := hM_ge_exp
    linarith [hz2_le j]
  have hbd := boundaryCubes_walk_region_le hN_pos hU hV hM1 (D.walkZ γ)
    (fun j => D.w_comp (D.walkZ γ j)) (fun j => D.gd_at (D.primesOf (γ j).2))
    (fun j => D.hw_det _ (γ j).1.2) hsmall
  refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg (M : ℝ)))
  have hN_div_UV : (N : ℝ) / (U * V) ≤ C_H := (div_le_iff₀ (mul_pos hU hV)).mpr (by linarith)
  have hvertex : ∀ j : Fin (2 * concreteR L + 1),
      128 * (16 * |((D.walkZ γ j).2 : ℝ)| + 18) +
        1920 * (18 + 2 * |((D.walkZ γ j).2 : ℝ)| + (N : ℝ) * |((D.walkZ γ j).2 : ℝ)| / (U * V)) +
        15 * (walkBoundaryBudget (D.gd_at (D.primesOf (γ j).2)) : ℝ) ≤
      Real.exp (399 * L ^ (0.497 : ℝ)) := by
    intro j
    have hterm_N : (N : ℝ) * |((D.walkZ γ j).2 : ℝ)| / (U * V) ≤ C_H * Real.exp (105 * L ^ (0.497 : ℝ)) := by
      rw [mul_div_right_comm]
      exact mul_le_mul hN_div_UV (hz2_le j) (abs_nonneg _) (le_of_lt hCH)
    have h105_le : Real.exp (105 * L ^ (0.497 : ℝ)) ≤ Real.exp (390 * L ^ (0.497 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hterm_N' : (N : ℝ) * |((D.walkZ γ j).2 : ℝ)| / (U * V) ≤ C_H * Real.exp (390 * L ^ (0.497 : ℝ)) :=
      hterm_N.trans (mul_le_mul_of_nonneg_left h105_le (le_of_lt hCH))
    have h1_le : (1 : ℝ) ≤ Real.exp (390 * L ^ (0.497 : ℝ)) := Real.one_le_exp (by positivity)
    have hcoef_le : 128 * 34 + 1920 * (20 + C_H) + 15 ≤ Real.exp (L ^ (0.497 : ℝ)) := by
      have h1 : 128 * 34 + 1920 * (20 + C_H) + 15 ≤ L ^ (0.497 : ℝ) := by linarith
      exact h1.trans (by linarith [Real.add_one_le_exp (L ^ (0.497 : ℝ))])
    calc
      _ ≤ (128 * 34 + 1920 * (20 + C_H) + 15) * Real.exp (390 * L ^ (0.497 : ℝ)) := by
            linarith [hz2_le j, hbudget_le (γ j).2, hterm_N', h105_le, h1_le]
      _ ≤ Real.exp (L ^ (0.497 : ℝ)) * Real.exp (390 * L ^ (0.497 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (391 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (399 * L ^ (0.497 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  calc
    ∑ j : Fin (2 * concreteR L + 1), _
        ≤ ∑ _j : Fin (2 * concreteR L + 1), Real.exp (399 * L ^ (0.497 : ℝ)) :=
          Finset.sum_le_sum (fun j _ => hvertex j)
    _ = ((2 * concreteR L + 1 : ℕ) : ℝ) * Real.exp (399 * L ^ (0.497 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ Real.exp (L ^ (0.497 : ℝ)) * Real.exp (399 * L ^ (0.497 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          push_cast; exact h2R1_le
    _ = Real.exp (400 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

end ExpAndBoundaryEnvelopes

/-! ## Section 4: Tuple & Discrepancy Envelopes (`S_tot_max`, `E_tuple_sum`) at `B = ⌈L^0.996⌉₊` -/

section TupleAndDiscrepancyEnvelopes

/-- Concrete Bonferroni truncation degree `B = ⌈L^0.996⌉₊` (`paper/main.tex` Table 1, `γ_B = 0.996`). -/
def concreteB (L : ℝ) : ℕ := Nat.ceil (L ^ (0.996 : ℝ))

/-- **`hTup_le` (`S_tot_max = exp(628 * L^0.998)`, `E_tuple_sum = exp(7 * L^0.998)`):**
for `B = concreteB L = ⌈L^0.996⌉₊`, derives the exact Bonferroni tuple & fourth-power modulus
envelope required by `concreteOmega27Dyad_operator_root_sum`. -/
theorem concreteOmega27Dyad_tuple_sum_le :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {U V d₀ Y L : ℝ}
        (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀) (hY : 0 < Y)
        (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
        (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i),
        L₀ ≤ L →
        let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
        let R := concreteR L
        let B := concreteB L
        ∀ γ ∈ D.consistentWalks R,
          ∑ k ∈ Finset.range (B + 1), ∑ Q ∈ (D.walkUp γ).powersetCard k,
            ((2 * (R : ℝ) + 1) ^ k) * ((D.walkS0 γ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4 ≤
          Real.exp (7 * L ^ (0.998 : ℝ)) * (Real.exp (628 * L ^ (0.998 : ℝ))) ^ 4 := by
  -- Need: (1) `156 * L^0.498 ≤ exp(L^0.002)` and (2) `3 * L^0.996 ≤ exp(L^0.998)`.
  obtain ⟨L1, hL1_2, hL1⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le 156 0.498 1 0.002 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L2, _, hL2⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le 3 0.996 1 0.998 0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max L1 L2, le_trans hL1_2 (le_max_left _ _), ?_⟩
  intro N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos hL
  have hL_1 : L1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_2 : L2 ≤ L := le_trans (le_max_right _ _) hL
  have hL2_ge : 2 ≤ L := le_trans hL1_2 hL_1
  have hL1_ge : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
  let R := concreteR L
  let B := concreteB L
  have hJ1_le : ((concreteJ L + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ) := by
    have h1L : 1 ≤ L ^ (0.495 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    change ((Nat.floor (L ^ (0.495 : ℝ)) + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ)
    push_cast; linarith [Nat.floor_le (Real.rpow_nonneg (le_of_lt hL0) (0.495 : ℝ))]
  have h2R1_le : 2 * (R : ℝ) + 1 ≤ 6 * L ^ (0.498 : ℝ) := by
    have h1L : 1 ≤ L ^ (0.498 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    have hlt := Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg (le_of_lt hL0) (0.498 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2))
    have hR : (R : ℝ) ≤ 2 * L ^ (0.498 : ℝ) := by change (Nat.ceil (L ^ (0.498 : ℝ) / 2) : ℝ) ≤ _; linarith
    linarith
  have hB_le : (B : ℝ) ≤ 2 * L ^ (0.996 : ℝ) := by
    have h1L : 1 ≤ L ^ (0.996 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg (le_of_lt hL0) (0.996 : ℝ))
    change (Nat.ceil (L ^ (0.996 : ℝ)) : ℝ) ≤ _; linarith
  have hB1_exp : (B : ℝ) + 1 ≤ Real.exp (L ^ (0.998 : ℝ)) := by
    have h1L : 1 ≤ L ^ (0.996 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    have h := hL2 L hL_2; rw [Real.rpow_zero] at h
    have hexp : 3 * L ^ (0.996 : ℝ) ≤ Real.exp (L ^ (0.998 : ℝ)) := by
      calc
        3 * L ^ (0.996 : ℝ)
            = (3 * L ^ (0.996 : ℝ) * Real.exp (-1 * L ^ (0.998 : ℝ))) * Real.exp (L ^ (0.998 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (L ^ (0.998 : ℝ)) := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L ^ (0.998 : ℝ)) := one_mul _
    linarith
  have h156_exp : 156 * L ^ (0.498 : ℝ) ≤ Real.exp (L ^ (0.002 : ℝ)) := by
    have h := hL1 L hL_1; rw [Real.rpow_zero] at h
    calc
      156 * L ^ (0.498 : ℝ)
          = (156 * L ^ (0.498 : ℝ) * Real.exp (-1 * L ^ (0.002 : ℝ))) * Real.exp (L ^ (0.002 : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 1 * Real.exp (L ^ (0.002 : ℝ)) := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos _))
      _ = Real.exp (L ^ (0.002 : ℝ)) := one_mul _
  have hPall_prime : ∀ p ∈ D.P_all, (p : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ)) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
    exact (omega27Band_prime_and_card_le hL1_ge i).1 p hi
  have hPall_card : (D.P_all.card : ℝ) ≤ 26 * Real.exp (2 * L ^ (0.002 : ℝ)) := by
    have h1 : (D.P_all.card : ℝ) ≤ ∑ i : Fin 26, ((omega27Band N L i).card : ℝ) := by
      have hn : D.P_all.card ≤ ∑ i : Fin 26, (omega27Band N L i).card := Finset.card_biUnion_le
      exact_mod_cast hn
    calc
      (D.P_all.card : ℝ) ≤ ∑ _i : Fin 26, Real.exp (2 * L ^ (0.002 : ℝ)) :=
        h1.trans (Finset.sum_le_sum (fun i _ => (omega27Band_prime_and_card_le hL1_ge i).2))
      _ = 26 * Real.exp (2 * L ^ (0.002 : ℝ)) := by simp
  dsimp only
  intro γ _
  -- 1. Bound `D.walkS0 γ ≤ exp(624 * L^0.995)`.
  have hS0_le : (D.walkS0 γ : ℝ) ≤ Real.exp (624 * L ^ (0.995 : ℝ)) := by
    have hcard_listed : ((D.walkListedPrimes γ).card : ℝ) ≤ 312 * L ^ (0.993 : ℝ) := by
      have hn : (D.walkListedPrimes γ).card ≤ (2 * R + 1) * (26 * (concreteJ L + 1)) := by
        unfold DyadOperatorData.walkListedPrimes
        calc
          _ ≤ ∑ j : Fin (2 * R + 1), (D.primesOf (γ j).2).card := Finset.card_biUnion_le
          _ = ∑ _j : Fin (2 * R + 1), (26 * (concreteJ L + 1)) :=
                Finset.sum_congr rfl (fun j _ => D.primesOf_card (γ j).2)
          _ = (2 * R + 1) * (26 * (concreteJ L + 1)) := by simp
      have hcast : ((D.walkListedPrimes γ).card : ℝ) ≤ (2 * (R : ℝ) + 1) * (26 * ((concreteJ L + 1 : ℕ) : ℝ)) := by
        exact_mod_cast hn
      have hpow993 : L ^ (0.498 : ℝ) * L ^ (0.495 : ℝ) = L ^ (0.993 : ℝ) := by
        rw [← Real.rpow_add hL0]; norm_num
      calc
        ((D.walkListedPrimes γ).card : ℝ)
            ≤ (6 * L ^ (0.498 : ℝ)) * (26 * (2 * L ^ (0.495 : ℝ))) :=
              hcast.trans (mul_le_mul h2R1_le (mul_le_mul_of_nonneg_left hJ1_le (by norm_num))
                (by positivity) (by positivity))
        _ = 312 * (L ^ (0.498 : ℝ) * L ^ (0.495 : ℝ)) := by ring
        _ = 312 * L ^ (0.993 : ℝ) := by rw [hpow993]
    have hpow995 : L ^ (0.993 : ℝ) * L ^ (0.002 : ℝ) = L ^ (0.995 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    unfold DyadOperatorData.walkS0
    push_cast
    calc
      ∏ p ∈ D.walkListedPrimes γ, (p : ℝ)
          ≤ ∏ _p ∈ D.walkListedPrimes γ, Real.exp (2 * L ^ (0.002 : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
              (fun p hp => hPall_prime p ((D.walkS0_props γ).1 hp))
      _ = Real.exp (((D.walkListedPrimes γ).card : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp (624 * L ^ (0.995 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have := mul_le_mul_of_nonneg_right hcard_listed (by positivity : 0 ≤ 2 * L ^ (0.002 : ℝ))
            calc
              _ ≤ 312 * L ^ (0.993 : ℝ) * (2 * L ^ (0.002 : ℝ)) := this
              _ = 624 * (L ^ (0.993 : ℝ) * L ^ (0.002 : ℝ)) := by ring
              _ = 624 * L ^ (0.995 : ℝ) := by rw [hpow995]
  -- 2. For any `k ≤ B` and `Q ∈ (D.walkUp γ).powersetCard k`, `D.walkS0 γ * ∏ q ∈ Q, q ≤ exp(628 * L^0.998)`.
  have hmod_le : ∀ k ∈ Finset.range (B + 1), ∀ Q ∈ (D.walkUp γ).powersetCard k,
      ((D.walkS0 γ * ∏ q ∈ Q, q : ℕ) : ℝ) ≤ Real.exp (628 * L ^ (0.998 : ℝ)) := by
    intro k hk Q hQ
    have hkB : k ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases Finset.mem_powersetCard.mp hQ with ⟨hQ_sub, hQ_card⟩
    have hpow998 : L ^ (0.996 : ℝ) * L ^ (0.002 : ℝ) = L ^ (0.998 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    have hQ_prod : ((∏ q ∈ Q, q : ℕ) : ℝ) ≤ Real.exp (4 * L ^ (0.998 : ℝ)) := by
      push_cast
      calc
        ∏ q ∈ Q, (q : ℝ)
            ≤ ∏ _q ∈ Q, Real.exp (2 * L ^ (0.002 : ℝ)) :=
              Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
                (fun q hq => hPall_prime q (Finset.mem_sdiff.mp (hQ_sub hq)).1)
        _ = Real.exp ((k : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
              rw [Finset.prod_const, hQ_card, ← Real.exp_nat_mul]
        _ ≤ Real.exp (4 * L ^ (0.998 : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hk_le : (k : ℝ) ≤ 2 * L ^ (0.996 : ℝ) := (Nat.cast_le.mpr hkB).trans hB_le
              have := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ 2 * L ^ (0.002 : ℝ))
              calc
                _ ≤ 2 * L ^ (0.996 : ℝ) * (2 * L ^ (0.002 : ℝ)) := this
                _ = 4 * (L ^ (0.996 : ℝ) * L ^ (0.002 : ℝ)) := by ring
                _ = 4 * L ^ (0.998 : ℝ) := by rw [hpow998]
    have h995_le : L ^ (0.995 : ℝ) ≤ L ^ (0.998 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)
    rw [Nat.cast_mul]
    calc
      (D.walkS0 γ : ℝ) * ((∏ q ∈ Q, q : ℕ) : ℝ)
          ≤ Real.exp (624 * L ^ (0.995 : ℝ)) * Real.exp (4 * L ^ (0.998 : ℝ)) :=
            mul_le_mul hS0_le hQ_prod (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (624 * L ^ (0.995 : ℝ) + 4 * L ^ (0.998 : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (628 * L ^ (0.998 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  -- 3. Sum over `k ≤ B` and `Q`: bounded by `(B + 1) * exp(6 * L^0.998) ≤ exp(7 * L^0.998)` times `S_tot_max^4`!
  have hbase_le : (2 * (R : ℝ) + 1) * ((D.walkUp γ).card : ℝ) ≤ Real.exp (3 * L ^ (0.002 : ℝ)) := by
    have hUp_card : ((D.walkUp γ).card : ℝ) ≤ 26 * Real.exp (2 * L ^ (0.002 : ℝ)) :=
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hPall_card
    calc
      (2 * (R : ℝ) + 1) * ((D.walkUp γ).card : ℝ)
          ≤ (6 * L ^ (0.498 : ℝ)) * (26 * Real.exp (2 * L ^ (0.002 : ℝ))) :=
            mul_le_mul h2R1_le hUp_card (Nat.cast_nonneg _) (by positivity)
      _ = (156 * L ^ (0.498 : ℝ)) * Real.exp (2 * L ^ (0.002 : ℝ)) := by ring
      _ ≤ Real.exp (L ^ (0.002 : ℝ)) * Real.exp (2 * L ^ (0.002 : ℝ)) :=
            mul_le_mul_of_nonneg_right h156_exp (le_of_lt (Real.exp_pos _))
      _ = Real.exp (3 * L ^ (0.002 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hk_term : ∀ k ∈ Finset.range (B + 1),
      ((2 * (R : ℝ) + 1) ^ k) * (((D.walkUp γ).powersetCard k).card : ℝ) ≤
        Real.exp (6 * L ^ (0.998 : ℝ)) := by
    intro k hk
    have hkB : k ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_card : (((D.walkUp γ).powersetCard k).card : ℝ) ≤ ((D.walkUp γ).card : ℝ) ^ k := by
      rw [Finset.card_powersetCard]; exact_mod_cast nat_choose_le_pow (D.walkUp γ).card k
    have hpow998 : L ^ (0.996 : ℝ) * L ^ (0.002 : ℝ) = L ^ (0.998 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    calc
      ((2 * (R : ℝ) + 1) ^ k) * (((D.walkUp γ).powersetCard k).card : ℝ)
          ≤ ((2 * (R : ℝ) + 1) ^ k) * ((D.walkUp γ).card : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hpow_card (by positivity)
      _ = ((2 * (R : ℝ) + 1) * ((D.walkUp γ).card : ℝ)) ^ k := (mul_pow _ _ k).symm
      _ ≤ (Real.exp (3 * L ^ (0.002 : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hbase_le k
      _ = Real.exp ((k : ℝ) * (3 * L ^ (0.002 : ℝ))) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp (6 * L ^ (0.998 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hk_le : (k : ℝ) ≤ 2 * L ^ (0.996 : ℝ) := (Nat.cast_le.mpr hkB).trans hB_le
            have := mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ 3 * L ^ (0.002 : ℝ))
            calc
              _ ≤ 2 * L ^ (0.996 : ℝ) * (3 * L ^ (0.002 : ℝ)) := this
              _ = 6 * (L ^ (0.996 : ℝ) * L ^ (0.002 : ℝ)) := by ring
              _ = 6 * L ^ (0.998 : ℝ) := by rw [hpow998]
  calc
    ∑ k ∈ Finset.range (B + 1), ∑ Q ∈ (D.walkUp γ).powersetCard k,
        ((2 * (R : ℝ) + 1) ^ k) * ((D.walkS0 γ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4
        ≤ ∑ k ∈ Finset.range (B + 1), ∑ _Q ∈ (D.walkUp γ).powersetCard k,
            ((2 * (R : ℝ) + 1) ^ k) * (Real.exp (628 * L ^ (0.998 : ℝ))) ^ 4 :=
          Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun Q hQ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (hmod_le k hk Q hQ) 4) (by positivity)))
    _ = (∑ k ∈ Finset.range (B + 1),
          ((2 * (R : ℝ) + 1) ^ k) * (((D.walkUp γ).powersetCard k).card : ℝ)) *
          (Real.exp (628 * L ^ (0.998 : ℝ))) ^ 4 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (∑ _k ∈ Finset.range (B + 1), Real.exp (6 * L ^ (0.998 : ℝ))) *
          (Real.exp (628 * L ^ (0.998 : ℝ))) ^ 4 :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum hk_term) (by positivity)
    _ = ((B : ℝ) + 1) * Real.exp (6 * L ^ (0.998 : ℝ)) * (Real.exp (628 * L ^ (0.998 : ℝ))) ^ 4 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ Real.exp (L ^ (0.998 : ℝ)) * Real.exp (6 * L ^ (0.998 : ℝ)) * (Real.exp (628 * L ^ (0.998 : ℝ))) ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB1_exp (le_of_lt (Real.exp_pos _))) (by positivity)
    _ = Real.exp (7 * L ^ (0.998 : ℝ)) * (Real.exp (628 * L ^ (0.998 : ℝ))) ^ 4 := by
          rw [← Real.exp_add]; congr 2; ring

end TupleAndDiscrepancyEnvelopes

/-! ## Section 5: Discharging All Three Final Budgets & Unconditional Concrete Single-Dyad Root Sum -/

section UnconditionalConcreteRootSum

/-- **Discharging All Three Final Budgets (`hBonf`, `hbdry`, `hdisc`):**
simultaneously proves the three final error-budget inequalities in
`ConcreteOmega27Dyad.concreteOmega27Dyad_operator_root_sum` at `C_M ≥ 3`, `B = ⌈L^0.996⌉₊`,
`W_env = exp(1212 * L^0.995)`, `E_exp_sum = 26 * (2 * R + 1)`, `B_bdry_max = exp(400 * L^0.497)`,
`E_tuple_sum = exp(7 * L^0.998)`, and `S_tot_max = exp(628 * L^0.998)`. -/
theorem concreteOmega27Dyad_final_budgets (C_N C_disc : ℝ) (hCN : 1 ≤ C_N) (hCdisc : 0 < C_disc) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N : ℕ} {x L C_M : ℝ},
        1 ≤ N → L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L → 3 ≤ C_M →
        let R := concreteR L
        let B := concreteB L
        let W_env : ℝ := Real.exp (1212 * L ^ (0.995 : ℝ))
        let E_exp_sum : ℝ := 26 * (2 * (R : ℝ) + 1)
        let B_bdry_max : ℝ := Real.exp (400 * L ^ (0.497 : ℝ))
        let E_tuple_sum : ℝ := Real.exp (7 * L ^ (0.998 : ℝ))
        let S_tot_max : ℝ := Real.exp (628 * L ^ (0.998 : ℝ))
        W_env * (30 / (Real.pi ^ 2 / 6)) * (E_exp_sum ^ B / (B.factorial : ℝ)) ≤
          C_M * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) ∧
        W_env * (B_bdry_max / (Real.pi ^ 2 / 6)) * Real.exp E_exp_sum * x ^ (-(1 : ℝ) / 8000) ≤
          C_M * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) ∧
        W_env * (150 * C_disc * E_tuple_sum * S_tot_max ^ 4 * (N.divisors.card : ℝ)) * x ^ (-(47 : ℝ) / 8000) ≤
          C_M * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
  -- Divisor bound at `ε = 1 / (1000 * C_N)` gives `τ(N) ≤ C_τ * exp(L / 1000)`.
  have hε_pos : 0 < 1 / (1000 * C_N) := by positivity
  obtain ⟨C_τ, hCτ_pos, hdiv_bd⟩ := divisor_card_le_rpow hε_pos
  -- Elementary thresholds (every exponent strictly beats the leading error exponent!).
  -- Note `2 * R * 5.75 * log L ≤ 23 * L^0.498 * (1000 * L^0.001) = 23000 * L^0.499 ≤ 23000 * L^0.995`.
  -- (1) For `hBonf`: need `156 * e * L^(-0.498) ≤ exp(-2)`, i.e. `156 * e^3 ≤ L^0.498`, AND
  --     `log 10 + (1212 + 23000) * L^0.995 ≤ 2 * L^0.996` (so `12110 * L^0.995 ≤ L^0.996` + `10 ≤ L^0.996`).
  obtain ⟨L1, hL1_2, hL1⟩ :=
    exists_const_mul_rpow_le_rpow (156 * Real.exp 3) 0 0.498 (by positivity) (by norm_num)
  obtain ⟨L2, _, hL2⟩ :=
    exists_const_mul_rpow_le_rpow 25000 0.995 0.996 (by norm_num) (by norm_num)
  -- (2) For `hbdry`: need `(1212 + 400 + 156 + 23000) * L^0.995 ≤ L / 8000`, i.e. `8000 * 25000 * L^0.995 ≤ L`.
  obtain ⟨L3, _, hL3⟩ :=
    exists_const_mul_rpow_le_rpow (8000 * 25000) 0.995 1 (by norm_num) (by norm_num)
  -- (3) For `hdisc`: need `log(50 * C_disc * C_τ) + (1212 + 2519 + 23000) * L^0.998 ≤ 39 * L / 8000`.
  let K_disc : ℝ := max 1 (50 * C_disc * C_τ)
  obtain ⟨L4, _, hL4⟩ :=
    exists_const_mul_rpow_le_rpow (8000 / 39 * (K_disc + 27000)) 0.998 1 (by positivity) (by norm_num)
  let L₀ : ℝ := max (max L1 L2) (max L3 L4)
  refine ⟨L₀, le_trans hL1_2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N x L C_M hN hL hx_exp hlogN hCM3
  have hL_1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_2 : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_3 : L3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_4 : L4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL2_ge : 2 ≤ L := le_trans hL1_2 hL_1
  have hL1_ge : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L) hx_exp
  -- Common bounds: `π^2 / 6 ≥ 1`, `L ^ (-(2 * R * 5.75)) ≥ exp(-23000 * L^0.995)`.
  have hpi_ge1 : (1 : ℝ) ≤ Real.pi ^ 2 / 6 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hR_le : (concreteR L : ℝ) ≤ 2 * L ^ (0.498 : ℝ) := by
    have h1L : 1 ≤ L ^ (0.498 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    have hlt := Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg (le_of_lt hL0) (0.498 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2))
    change (Nat.ceil (L ^ (0.498 : ℝ) / 2) : ℝ) ≤ _; linarith
  have hLmom_ge : Real.exp (-(23000 * L ^ (0.995 : ℝ))) ≤ L ^ (-(2 * (concreteR L : ℝ) * (5.75 : ℝ))) := by
    conv_rhs => rw [Real.rpow_def_of_pos hL0]
    refine Real.exp_le_exp.mpr ?_
    have hlogL : Real.log L ≤ 1000 * L ^ (0.001 : ℝ) :=
      (log_le_rpow_div (by norm_num : (0 : ℝ) < 0.001) hL1_ge).trans (le_of_eq (by ring))
    have hpow499 : L ^ (0.498 : ℝ) * L ^ (0.001 : ℝ) = L ^ (0.499 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    have h499_le : L ^ (0.499 : ℝ) ≤ L ^ (0.995 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)
    have hprod : Real.log L * (2 * (concreteR L : ℝ) * 5.75) ≤ 23000 * L ^ (0.995 : ℝ) := by
      calc
        Real.log L * (2 * (concreteR L : ℝ) * 5.75)
            ≤ (1000 * L ^ (0.001 : ℝ)) * (2 * (2 * L ^ (0.498 : ℝ)) * 5.75) :=
              mul_le_mul hlogL (by linarith) (by positivity) (by positivity)
        _ = 23000 * (L ^ (0.498 : ℝ) * L ^ (0.001 : ℝ)) := by ring
        _ = 23000 * L ^ (0.499 : ℝ) := by rw [hpow499]
        _ ≤ 23000 * L ^ (0.995 : ℝ) := by linarith
    linarith
  have hB_ge : L ^ (0.996 : ℝ) ≤ (concreteB L : ℝ) := Nat.le_ceil _
  have hB_ge1 : 1 ≤ concreteB L := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hL0 _))
  have hE_le : 26 * (2 * (concreteR L : ℝ) + 1) ≤ 156 * L ^ (0.498 : ℝ) := by
    have h1L : 1 ≤ L ^ (0.498 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Budget 1: `hBonf`
    have h30_div : 30 / (Real.pi ^ 2 / 6) ≤ 30 := div_le_self (by norm_num) hpi_ge1
    have hratio : Real.exp 1 * (26 * (2 * (concreteR L : ℝ) + 1)) / (concreteB L : ℝ) ≤ Real.exp (-2) := by
      have hB_pos : (0 : ℝ) < (concreteB L : ℝ) := by exact_mod_cast hB_ge1
      rw [div_le_iff₀ hB_pos]
      have h1 := hL1 L hL_1; rw [Real.rpow_zero, mul_one] at h1
      have hpow996 : L ^ (0.498 : ℝ) * L ^ (0.498 : ℝ) = L ^ (0.996 : ℝ) := by
        rw [← Real.rpow_add hL0]; norm_num
      have hmul : (156 * Real.exp 3) * L ^ (0.498 : ℝ) ≤ L ^ (0.996 : ℝ) := by
        calc
          (156 * Real.exp 3) * L ^ (0.498 : ℝ)
              ≤ L ^ (0.498 : ℝ) * L ^ (0.498 : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hL0) _)
          _ = L ^ (0.996 : ℝ) := hpow996
      have hexp_eq : Real.exp 1 * (156 * L ^ (0.498 : ℝ)) = Real.exp (-2) * ((156 * Real.exp 3) * L ^ (0.498 : ℝ)) := by
        have : Real.exp (-2) * Real.exp 3 = Real.exp 1 := by rw [← Real.exp_add]; norm_num
        calc
          Real.exp 1 * (156 * L ^ (0.498 : ℝ)) = (Real.exp (-2) * Real.exp 3) * (156 * L ^ (0.498 : ℝ)) := by rw [this]
          _ = Real.exp (-2) * ((156 * Real.exp 3) * L ^ (0.498 : ℝ)) := by ring
      calc
        Real.exp 1 * (26 * (2 * (concreteR L : ℝ) + 1))
            ≤ Real.exp 1 * (156 * L ^ (0.498 : ℝ)) := mul_le_mul_of_nonneg_left hE_le (le_of_lt (Real.exp_pos 1))
        _ = Real.exp (-2) * ((156 * Real.exp 3) * L ^ (0.498 : ℝ)) := hexp_eq
        _ ≤ Real.exp (-2) * L ^ (0.996 : ℝ) := mul_le_mul_of_nonneg_left hmul (le_of_lt (Real.exp_pos _))
        _ ≤ Real.exp (-2) * (concreteB L : ℝ) := mul_le_mul_of_nonneg_left hB_ge (le_of_lt (Real.exp_pos _))
    have hfac_bd : (26 * (2 * (concreteR L : ℝ) + 1)) ^ concreteB L / ((concreteB L).factorial : ℝ) ≤
        Real.exp (-(2 * L ^ (0.996 : ℝ))) := by
      calc
        _ ≤ (Real.exp 1 * (26 * (2 * (concreteR L : ℝ) + 1)) / (concreteB L : ℝ)) ^ concreteB L :=
              pow_div_factorial_le_e_div (by positivity) hB_ge1
        _ ≤ (Real.exp (-2)) ^ concreteB L := pow_le_pow_left₀ (by positivity) hratio _
        _ = Real.exp (-(2 * (concreteB L : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(2 * L ^ (0.996 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    have h10_exp : (10 : ℝ) ≤ Real.exp (10 * L ^ (0.995 : ℝ)) := by
      have h1L : 1 ≤ L ^ (0.995 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
      linarith [Real.add_one_le_exp (10 * L ^ (0.995 : ℝ))]
    have h25000 := hL2 L hL_2
    calc
      Real.exp (1212 * L ^ (0.995 : ℝ)) * (30 / (Real.pi ^ 2 / 6)) *
          ((26 * (2 * (concreteR L : ℝ) + 1)) ^ concreteB L / ((concreteB L).factorial : ℝ))
          ≤ Real.exp (1212 * L ^ (0.995 : ℝ)) * 30 * Real.exp (-(2 * L ^ (0.996 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h30_div (le_of_lt (Real.exp_pos _))) hfac_bd
              (by positivity) (by positivity)
      _ = 3 * (10 * Real.exp (1212 * L ^ (0.995 : ℝ)) * Real.exp (-(2 * L ^ (0.996 : ℝ)))) := by ring
      _ ≤ 3 * (Real.exp (10 * L ^ (0.995 : ℝ)) * Real.exp (1212 * L ^ (0.995 : ℝ)) *
            Real.exp (-(2 * L ^ (0.996 : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10_exp (le_of_lt (Real.exp_pos _)))
              (le_of_lt (Real.exp_pos _))
      _ = 3 * Real.exp (1222 * L ^ (0.995 : ℝ) - 2 * L ^ (0.996 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ 3 * Real.exp (-(23000 * L ^ (0.995 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have h996_nn : 0 ≤ L ^ (0.996 : ℝ) := Real.rpow_nonneg (le_of_lt hL0) (0.996 : ℝ)
            linarith
      _ ≤ C_M * L ^ (-(2 * (concreteR L : ℝ) * (5.75 : ℝ))) :=
            mul_le_mul hCM3 hLmom_ge (le_of_lt (Real.exp_pos _)) (by linarith)
  · -- Budget 2: `hbdry`
    have hx_neg : x ^ (-(1 : ℝ) / 8000) ≤ Real.exp (-(L / 8000)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos L) hx_exp (by norm_num : -(1 : ℝ) / 8000 ≤ 0)
      rw [← Real.exp_mul] at h1
      exact h1.trans (le_of_eq (congrArg Real.exp (by ring)))
    have h497_le : L ^ (0.497 : ℝ) ≤ L ^ (0.995 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)
    have h498_le : L ^ (0.498 : ℝ) ≤ L ^ (0.995 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)
    have hL3' := hL3 L hL_3; rw [Real.rpow_one] at hL3'
    have hBdiv : Real.exp (400 * L ^ (0.497 : ℝ)) / (Real.pi ^ 2 / 6) ≤ Real.exp (400 * L ^ (0.497 : ℝ)) :=
      div_le_self (le_of_lt (Real.exp_pos _)) hpi_ge1
    calc
      Real.exp (1212 * L ^ (0.995 : ℝ)) * (Real.exp (400 * L ^ (0.497 : ℝ)) / (Real.pi ^ 2 / 6)) *
          Real.exp (26 * (2 * (concreteR L : ℝ) + 1)) * x ^ (-(1 : ℝ) / 8000)
          ≤ Real.exp (1212 * L ^ (0.995 : ℝ)) * Real.exp (400 * L ^ (0.497 : ℝ)) *
              Real.exp (156 * L ^ (0.498 : ℝ)) * Real.exp (-(L / 8000)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hBdiv (le_of_lt (Real.exp_pos _)))
              (Real.exp_le_exp.mpr hE_le) (le_of_lt (Real.exp_pos _)) (by positivity))
              hx_neg (Real.rpow_nonneg (le_of_lt hx_pos) _) (by positivity)
      _ = Real.exp (1212 * L ^ (0.995 : ℝ) + 400 * L ^ (0.497 : ℝ) + 156 * L ^ (0.498 : ℝ) - L / 8000) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-(23000 * L ^ (0.995 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 3 * Real.exp (-(23000 * L ^ (0.995 : ℝ))) := by linarith [Real.exp_pos (-(23000 * L ^ (0.995 : ℝ)))]
      _ ≤ C_M * L ^ (-(2 * (concreteR L : ℝ) * (5.75 : ℝ))) :=
            mul_le_mul hCM3 hLmom_ge (le_of_lt (Real.exp_pos _)) (by linarith)
  · -- Budget 3: `hdisc`
    have hx_neg : x ^ (-(47 : ℝ) / 8000) ≤ Real.exp (-(47 * L / 8000)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos L) hx_exp (by norm_num : -(47 : ℝ) / 8000 ≤ 0)
      rw [← Real.exp_mul] at h1
      exact h1.trans (le_of_eq (congrArg Real.exp (by ring)))
    have hτ_le : (N.divisors.card : ℝ) ≤ C_τ * Real.exp (L / 1000) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hN_exp : (N : ℝ) ^ (1 / (1000 * C_N)) ≤ Real.exp (L / 1000) := by
        rw [Real.rpow_def_of_pos hN_pos]
        refine Real.exp_le_exp.mpr ?_
        have h1 := mul_le_mul_of_nonneg_right hlogN (le_of_lt hε_pos)
        have hsimp : C_N * L * (1 / (1000 * C_N)) = L / 1000 := by field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one hCN)]
        linarith
      exact (hdiv_bd hN).trans (mul_le_mul_of_nonneg_left hN_exp (le_of_lt hCτ_pos))
    have hK_exp : 50 * C_disc * C_τ ≤ Real.exp (K_disc * L ^ (0.998 : ℝ)) := by
      have h1L : 1 ≤ L ^ (0.998 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
      have h1 : 50 * C_disc * C_τ ≤ K_disc := le_max_right _ _
      have h2 : K_disc ≤ K_disc * L ^ (0.998 : ℝ) := le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) h1L
      exact (h1.trans h2).trans (by linarith [Real.add_one_le_exp (K_disc * L ^ (0.998 : ℝ))])
    have h995_le : L ^ (0.995 : ℝ) ≤ L ^ (0.998 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)
    have hL4' := hL4 L hL_4; rw [Real.rpow_one] at hL4'
    have hS4 : (Real.exp (628 * L ^ (0.998 : ℝ))) ^ 4 = Real.exp (2512 * L ^ (0.998 : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
    calc
      Real.exp (1212 * L ^ (0.995 : ℝ)) *
          (150 * C_disc * Real.exp (7 * L ^ (0.998 : ℝ)) * (Real.exp (628 * L ^ (0.998 : ℝ))) ^ 4 * (N.divisors.card : ℝ)) *
          x ^ (-(47 : ℝ) / 8000)
          ≤ Real.exp (1212 * L ^ (0.995 : ℝ)) *
              (150 * C_disc * Real.exp (7 * L ^ (0.998 : ℝ)) * Real.exp (2512 * L ^ (0.998 : ℝ)) *
                (C_τ * Real.exp (L / 1000))) * Real.exp (-(47 * L / 8000)) := by
            rw [hS4]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ_le (by positivity))
              (le_of_lt (Real.exp_pos _))) hx_neg (Real.rpow_nonneg (le_of_lt hx_pos) _) (by positivity)
      _ = 3 * ((50 * C_disc * C_τ) * Real.exp (1212 * L ^ (0.995 : ℝ) + 2519 * L ^ (0.998 : ℝ) - 39 * L / 8000)) := by
            have hexp_comb :
                Real.exp (1212 * L ^ (0.995 : ℝ)) * Real.exp (7 * L ^ (0.998 : ℝ)) *
                  Real.exp (2512 * L ^ (0.998 : ℝ)) * Real.exp (L / 1000) * Real.exp (-(47 * L / 8000)) =
                Real.exp (1212 * L ^ (0.995 : ℝ) + 2519 * L ^ (0.998 : ℝ) - 39 * L / 8000) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [← hexp_comb]; ring
      _ ≤ 3 * (Real.exp (K_disc * L ^ (0.998 : ℝ)) *
            Real.exp (1212 * L ^ (0.995 : ℝ) + 2519 * L ^ (0.998 : ℝ) - 39 * L / 8000)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_exp (le_of_lt (Real.exp_pos _))) (by norm_num)
      _ = 3 * Real.exp (K_disc * L ^ (0.998 : ℝ) + 1212 * L ^ (0.995 : ℝ) + 2519 * L ^ (0.998 : ℝ) - 39 * L / 8000) := by
            rw [← Real.exp_add]; congr 2; ring
      _ ≤ 3 * Real.exp (-(23000 * L ^ (0.995 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            have h998_nn : 0 ≤ L ^ (0.998 : ℝ) := Real.rpow_nonneg (le_of_lt hL0) (0.998 : ℝ)
            have hL4_mul : (K_disc + 27000) * L ^ (0.998 : ℝ) ≤ 39 * L / 8000 := by linarith
            have hK_expand : K_disc * L ^ (0.998 : ℝ) + 27000 * L ^ (0.998 : ℝ) ≤ 39 * L / 8000 := by
              linarith
            linarith
      _ ≤ C_M * L ^ (-(2 * (concreteR L : ℝ) * (5.75 : ℝ))) :=
            mul_le_mul hCM3 hLmom_ge (le_of_lt (Real.exp_pos _)) (by linarith)

/-- **UNCONDITIONAL Concrete Single-Dyad Reflected Operator Root-Sum Theorem (`K = 26`, `Ω(N - p) = 27`):**
For any fixed constants `C_N ≥ 1`, `C_H > 0`, `C_X ≥ 1`, there exists an explicit threshold `L₀ ≥ 2`
such that for EVERY `N ≥ 1` and box parameters `(U, V, d₀, Y, x, X, L)` satisfying the manuscript's
concrete active-dyad and Corollary 3.2 box inequalities (`L₀ ≤ L`, `exp L ≤ x`, `log N ≤ C_N * L`,
`exp(26 L^0.001) / 4 ≤ Y ≤ exp(52 L^0.002)`, `2 ≤ U, V`, `x^(1/5)/2 ≤ U, V`, `N ≤ C_H U V`,
`U V = d₀ X Y`, `0 < X ≤ C_X N`), the actual determinant-`N` reflected operator root sum on the
concrete, $p_3$-independent dyad `D := concreteOmega27Dyad ...` satisfies:
```
  ∑_{P ∈ primRoots} Re (σ * ⟨u_{(1,0)}, (A_{1, ℓ(P)} A_{1, ℓ(P)}^*)^R u_{(1,0)}⟩)
    ≤ ((15 / (π^2 / 6) + 3) * (3 + b_norm_sq)) * d₀ * X * Y * L ^ (-(2 * R * 5.75))
```
with ZERO remaining `Omega27DyadAt`, `Omega27DyadAnalytic`, `hdet_card`, `hUnmod`, `hschur`,
`hKgeom`, Proposition 4.4 budget, walk-envelope (`W_env`, `E_exp_sum`, `B_bdry_max`, `E_tuple_sum`),
or Bonferroni/boundary/discrepancy budget hypotheses! -/
theorem concreteOmega27Dyad_operator_root_sum_unconditional
    (C_N C_H C_X : ℝ) (hCN : 1 ≤ C_N) (hCH : 0 < C_H) (hCX : 1 ≤ C_X) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {U V d₀ Y x X L : ℝ}
        (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀),
        L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
        Real.exp (26 * L ^ (0.001 : ℝ)) / 4 ≤ Y →
        Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)) →
        2 ≤ U → 2 ≤ V →
        x ^ ((1 : ℝ) / 5) / 2 ≤ U → x ^ ((1 : ℝ) / 5) / 2 ≤ V →
        (N : ℝ) ≤ C_H * U * V →
        U * V = d₀ * X * Y → 0 < X → X ≤ C_X * (N : ℝ) →
        ∃ (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
          (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y),
          let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
          let R := concreteR L
          let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
          let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
          let b_norm_sq : ℝ := ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p
          let C_M : ℝ := 3 + b_norm_sq
          let primRoots : Finset (ℕ × ℕ) :=
            cor32RootSet D.U D.V (D.N : ℤ) 1 (fun _ => (1, 0))
              (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)
          ∑ uv ∈ primRoots.attach,
            (let huc := (Finset.mem_filter.mp uv.2).2.2.2
             let hu : 1 ≤ uv.1.1 := Classical.choose huc
             let hcop : Nat.Coprime uv.1.1 uv.1.2 := Classical.choose (Classical.choose_spec huc)
             let p3 : ℝ × ℝ × ℝ := ((uv.1.1 : ℝ) / D.U, (uv.1.2 : ℝ) / D.V,
               (detH_c (D.N : ℤ) hu hcop : ℝ) / (uv.1.1 : ℝ))
             let ℓ_P : D.LineTuple := fun p : D.PrimeElt => rowLineOf p.1 uv.1.1 (detH_c (D.N : ℤ) hu hcop)
             ((D.σ : ℂ) * ⟪rootVector D.rootFiber,
                 (((D.A_op p3 ℓ_P).toEuclideanLin ∘ₗ (D.A_op p3 ℓ_P).toEuclideanLin.adjoint) ^ R)
                   (rootVector D.rootFiber)⟫_ℂ).re) ≤
            ((15 / (Real.pi ^ 2 / 6) + 3) * C_M) * D.d₀ * X * D.Y * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
  obtain ⟨C_disc, L_rs, hCdisc_pos, hLrs_2, hRS⟩ := concreteOmega27Dyad_operator_root_sum C_N C_H hCN hCH
  obtain ⟨L_mert, _, hMert⟩ := omega27Band_mertens_threshold C_N hCN
  obtain ⟨L_W, _, hW⟩ := concreteOmega27Dyad_walkWeight_sum_le C_X hCX
  obtain ⟨L_B, _, hB⟩ := concreteOmega27Dyad_boundaryCubes_le C_H C_X hCH hCX
  obtain ⟨L_T, _, hT⟩ := concreteOmega27Dyad_tuple_sum_le
  obtain ⟨L_bud, _, hBud⟩ := concreteOmega27Dyad_final_budgets C_N C_disc hCN hCdisc_pos
  obtain ⟨L_4R, _, hL4R⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le 24 0.498 1 0.001 0 (by norm_num) (by norm_num) (by norm_num)
  let L_2 : ℝ := (2 : ℝ) ^ (1000 : ℕ)
  let L₀ : ℝ := max (max (max L_rs L_mert) (max L_W L_B)) (max (max L_T L_bud) (max L_4R L_2))
  have hL₀_2 : 2 ≤ L₀ :=
    le_trans hLrs_2 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨L₀, hL₀_2, ?_⟩
  intro N hN U V d₀ Y x X L hU hV hd₀ hL hx_exp hlogN hY_lo hY_hi hU2 hV2 hUx hVx hN_bd hUV hX_pos hX_le
  have hL_rs : L_rs ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL_mert : L_mert ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL_W : L_W ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_B : L_B ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_T : L_T ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL_bud : L_bud ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL_4R : L_4R ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_2 : L_2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL2 : 2 ≤ L := le_trans hL₀_2 hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL2
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL2
  have hx1 : 1 ≤ x := (Real.one_le_exp (le_of_lt hL0)).trans hx_exp
  have hL001 : 2 ≤ L ^ (0.001 : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity) hL_2 (by norm_num : (0 : ℝ) ≤ 0.001)
    dsimp only [L_2] at hr
    rw [← Real.rpow_natCast (2 : ℝ) 1000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hr
    have h1 : ((1000 : ℕ) : ℝ) * (0.001 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one] at hr; exact hr
  have hY25 : Real.exp (25 * L ^ (0.001 : ℝ)) ≤ Y := by
    have h4_le : (4 : ℝ) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
      have h1 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 := Real.add_one_le_exp (1 : ℝ)
        have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
        rw [hsq]; nlinarith
      exact h1.trans (Real.exp_le_exp.mpr hL001)
    have hexp : Real.exp (25 * L ^ (0.001 : ℝ)) ≤ Real.exp (26 * L ^ (0.001 : ℝ)) / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      calc
        Real.exp (25 * L ^ (0.001 : ℝ)) * 4
            ≤ Real.exp (25 * L ^ (0.001 : ℝ)) * Real.exp (L ^ (0.001 : ℝ)) :=
              mul_le_mul_of_nonneg_left h4_le (le_of_lt (Real.exp_pos _))
        _ = Real.exp (26 * L ^ (0.001 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    exact hexp.trans hY_lo
  have hY1 : 1 ≤ Y :=
    (Real.one_le_exp (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hL0) (0.001 : ℝ)))).trans hY25
  obtain ⟨_, hp_ge, hV_bd, _⟩ := hMert hN hL_mert hlogN
  -- Extract the concrete dyad witnesses from `concreteOmega27Dyad_operator_root_sum`!
  let W_env : ℝ := Real.exp (1212 * L ^ (0.995 : ℝ))
  let E_exp_sum : ℝ := 26 * (2 * (concreteR L : ℝ) + 1)
  let B_bdry_max : ℝ := Real.exp (400 * L ^ (0.497 : ℝ))
  let E_tuple_sum : ℝ := Real.exp (7 * L ^ (0.998 : ℝ))
  let S_tot_max : ℝ := Real.exp (628 * L ^ (0.998 : ℝ))
  obtain ⟨hP_disj, hV_pos, hY, hRS_spec⟩ :=
    hRS (B := concreteB L) hN (S_tot_max := S_tot_max) (B_bdry_max := B_bdry_max)
      (W_env := W_env) (E_exp_sum := E_exp_sum) (E_tuple_sum := E_tuple_sum)
      hU hV hd₀ hL_rs hlogN hY_lo hY_hi
  refine ⟨hP_disj, hV_pos, hY, ?_⟩
  let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
  let R := concreteR L
  have hR_ge1 : 1 ≤ R :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos hL0 (0.498 : ℝ)) (by norm_num)))
  have h4R_p : 4 * (2 * (R : ℝ) + 1) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
    have h1 := hL4R L hL_4R; rw [Real.rpow_zero] at h1
    have hRhi : (R : ℝ) ≤ 2 * L ^ (0.498 : ℝ) := by
      have h1L : 1 ≤ L ^ (0.498 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      have hlt := Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg (le_of_lt hL0) (0.498 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2))
      change (Nat.ceil (L ^ (0.498 : ℝ) / 2) : ℝ) ≤ 2 * L ^ (0.498 : ℝ)
      linarith
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
    have h2R1 : 4 * (2 * (R : ℝ) + 1) ≤ 24 * L ^ (0.498 : ℝ) := by linarith
    have hexp : 24 * L ^ (0.498 : ℝ) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
      calc
        24 * L ^ (0.498 : ℝ)
            = (24 * L ^ (0.498 : ℝ) * Real.exp (-1 * L ^ (0.001 : ℝ))) * Real.exp (L ^ (0.001 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (L ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L ^ (0.001 : ℝ)) := one_mul _
    exact h2R1.trans hexp
  -- Show `3 ≤ C_M` unconditionally (since `ν p > 0` for all `p : D.PrimeElt`).
  let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
  let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
  let b_norm_sq : ℝ := ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p
  let C_M : ℝ := 3 + b_norm_sq
  have hν_pos : ∀ p : D.PrimeElt, 0 < ν p := by
    intro p
    have hsum_le : ∑ j : Fin (2 * R + 1), D.eta' R j ≤ 2 * (R : ℝ) + 1 := by
      calc
        ∑ j : Fin (2 * R + 1), D.eta' R j ≤ ∑ _j : Fin (2 * R + 1), (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => by
            unfold DyadOperatorData.eta'
            have hnn := Real.rpow_nonneg (le_of_lt D.hρ0) (vertexMult R j)
            exact sub_le_self 1 hnn)
        _ = 2 * (R : ℝ) + 1 := by simp
    have hp_ge_exp : Real.exp (L ^ (0.001 : ℝ)) ≤ (p.1 : ℝ) := by
      rcases Finset.mem_biUnion.mp p.2 with ⟨i, _, hpi⟩; exact hp_ge i p.1 hpi
    have hp1 : (0 : ℝ) < (p.1 : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    have hlt1 : (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1) < 1 := by
      rw [div_lt_one hp1]
      have h1 : 2 * (R : ℝ) + 1 < 4 * (2 * (R : ℝ) + 1) := by
        have hpos : (0 : ℝ) < 2 * (R : ℝ) + 1 := add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) zero_lt_one
        exact lt_mul_of_one_lt_left hpos (by norm_num)
      exact lt_of_le_of_lt hsum_le (lt_of_lt_of_le h1 (le_trans h4R_p (le_trans hp_ge_exp (le_add_of_nonneg_right zero_le_one))))
    have hbp_pos : 0 < bp' p := sub_pos.mpr hlt1
    have hVp_pos : 0 < (D.V_primeUnit p : ℝ) := D.hV_band_pos _
    exact inv_pos.mpr (mul_pos (mul_pos hVp_pos hp1) hbp_pos)
  have hCM3 : 3 ≤ C_M := by
    have hb_nn : 0 ≤ b_norm_sq :=
      Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun p _ => le_of_lt (hν_pos p)))
    exact le_add_of_nonneg_right hb_nn
  -- Split on whether `d₀ ≤ exp(52 * L^0.497)` (active dyad) or `exp(52 * L^0.497) < d₀` (empty dyad, LHS = 0)!
  by_cases hd₀_le : d₀ ≤ Real.exp (52 * L ^ (0.497 : ℝ))
  · -- Active dyad case: discharge ALL walk envelopes and ALL 3 final budgets!
    have hw_sum := hW hN hU hV hd₀ hY hP_disj hV_pos hL_W hY25 hY_hi hd₀_le hUV hX_pos hX_le (fun i => (hV_bd i).1)
    have hExp1 := concreteOmega27Dyad_walkExpH_le_one hN hU hV hd₀ hY hP_disj hV_pos hp_ge h4R_p
    have hExp_sum := concreteOmega27Dyad_exp_sum_le hN hU hV hd₀ hY hP_disj hV_pos (fun i => le_of_lt (hV_bd i).2) R
    have hB_le := hB hN hU hV hd₀ hY hP_disj hV_pos hL_B hx_exp hY1 hY_hi hd₀_le hN_bd hUV hX_pos hX_le
    have hTup_le := hT hN hU hV hd₀ hY hP_disj hV_pos hL_T
    obtain ⟨hBonf, hbdry, hdisc⟩ := hBud hN hL_bud hx_exp hlogN hCM3
    have hS_ge1 : 1 ≤ S_tot_max :=
      Real.one_le_exp (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hL0) (0.998 : ℝ)))
    exact hRS_spec hx1 hU2 hV2 hUx hVx hN_bd hUV hX_pos
      (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
      (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) zero_le_one))
      (le_of_lt (Real.exp_pos _)) hS_ge1
      hw_sum hExp1 hExp_sum hB_le hTup_le hBonf hbdry hdisc
  · -- Empty dyad case (`exp(52 * L^0.497) < d₀`): every term in the root sum is `0 ≤ RHS`!
    push Not at hd₀_le
    have hzero : ∀ uv ∈ (cor32RootSet D.U D.V (D.N : ℤ) 1 (fun _ => (1, 0))
        (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)).attach,
        (let huc := (Finset.mem_filter.mp uv.2).2.2.2
         let hu : 1 ≤ uv.1.1 := Classical.choose huc
         let hcop : Nat.Coprime uv.1.1 uv.1.2 := Classical.choose (Classical.choose_spec huc)
         let p3 : ℝ × ℝ × ℝ := ((uv.1.1 : ℝ) / D.U, (uv.1.2 : ℝ) / D.V,
           (detH_c (D.N : ℤ) hu hcop : ℝ) / (uv.1.1 : ℝ))
         let ℓ_P : D.LineTuple := fun p : D.PrimeElt => rowLineOf p.1 uv.1.1 (detH_c (D.N : ℤ) hu hcop)
         ((D.σ : ℂ) * ⟪rootVector D.rootFiber,
             (((D.A_op p3 ℓ_P).toEuclideanLin ∘ₗ (D.A_op p3 ℓ_P).toEuclideanLin.adjoint) ^ R)
               (rootVector D.rootFiber)⟫_ℂ).re) = 0 := fun uv _ =>
      concreteOmega27Dyad_root_sum_eq_zero_of_large_d0 hN hU hV hd₀ hY hL1 hd₀_le hP_disj hV_pos hR_ge1 _ _
    dsimp only
    rw [Finset.sum_eq_zero hzero]
    have hpi_pos : (0 : ℝ) < Real.pi ^ 2 / 6 := div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)
    have hpref_nn : 0 ≤ (15 / (Real.pi ^ 2 / 6) + 3) * C_M :=
      mul_nonneg (add_nonneg (div_nonneg (by norm_num) (le_of_lt hpi_pos)) (by norm_num))
        (le_trans (by norm_num) hCM3)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hpref_nn (le_of_lt hd₀)) (le_of_lt hX_pos)) (le_of_lt hY))
      (Real.rpow_nonneg (le_of_lt hL0) _)

end UnconditionalConcreteRootSum

/-! ## Section 6: Axiom Audit -/

#print axioms divisor_card_le_rpow
#print axioms sum_abs_walkWeight_le
#print axioms concreteOmega27Dyad_root_sum_eq_zero_of_large_d0
#print axioms concreteOmega27Dyad_walkWeight_sum_le
#print axioms concreteOmega27Dyad_walkExpH_le_one
#print axioms concreteOmega27Dyad_exp_sum_le
#print axioms concreteOmega27Dyad_boundaryCubes_le
#print axioms concreteOmega27Dyad_tuple_sum_le
#print axioms concreteOmega27Dyad_final_budgets
#print axioms concreteOmega27Dyad_operator_root_sum_unconditional

end
end ConcreteOmega27WalkEnvelopes
