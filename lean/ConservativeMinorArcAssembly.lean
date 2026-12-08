import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Conservative Minor-Arc Assembly (§4.5 of `paper/main.tex`)

This file formalizes the five-step conservative minor-arc proof of Theorem 1.5
(`Ω(N - p) = 27`, `K = 26`) and Theorem 1.3(RE1) under Definition 1.4(1) in
`paper/main.tex` §4.5 (lines 746–817):

1. **Step 1 (Ordered walks & damping budget):**
   - `ordered_walk_log_budget`: explicit exponential envelope `exp(C_walk * L^{b + η + a})`
     for the ordered-walk count, list normalizations `∏_i (V_i^N)^{-(n+2R)}`, geometric
     edge factors, and pulled-out damping `ρ^{-2 R K n}`.

2. **Step 2 (Exact alternating Bonferroni truncation & factorial tail):**
   - `bonferroni_alternating_bounds` & `bonferroni_prod_sub_partial_le`:
     for every finite set `S`, weights `h : ι → ℝ` in `[0, 1]`, and truncation degree `B`,
     `|∏_{p ∈ S} (1 - h p) - ∑_{k < B} (-1)^k e_k(S, h)| ≤ e_B(S, h)`.
   - `elemSymm_le_pow_div_factorial`: `e_B(S, x) ≤ (∑_{p ∈ S} x p)^B / B!` for `x ≥ 0`.
   - `bonferroni_tail_exp_le`: explicit Stirling/Taylor bound
     `(C_K * R)^B / B! ≤ exp(-(γ_B - b) * B * log L + B * log(e * C_K))`.

3. **Step 3 (Root-integral error assembly):**
   - `root_integral_error_assembly`: combines the Step 1 walk envelope, Step 2 Bonferroni
     tail, and cube-equidistribution/boundary discrepancy under `ξ = b + η + a < γ_B` and
     `γ_B + a < 1`.

4. **Step 4 (Memory truncation tail `E_mem`):**
   - `unlisted_prime_telescope_exact` & `unlisted_prime_telescope_le_one`:
     exact telescoping identity `∑_{a < c < N} y_c ∏_{a < j < c} (1 - y_j) = 1 - ∏_{a < j < N} (1 - y_j)`.
   - `listed_prime_run_count_exact`: exact starting-run identity `∑_{p ∈ S_0} κ_p = K n + 2 R K`
     (`paper/main.tex` `(eq:kappa-sum)` and §4.5 Step 4).
   - `memory_tail_conservative_le`: `2^{-M_mem + 2 K R} * exp(C_mem * L^ξ) ≤ L^{-2 D R}`
     under `γ_M > ξ = b + η + a`.

5. **Step 5 (Spectral pairing, dyadic summation, and certified parameter rows):**
   - `dyadic_powers_card_le`: exact count of integer powers of 2 in `[D_min, D_max]`.
   - `conservative_spectral_pairing_dyad_sum`: combines the block spectral pairing bound
     with dyadic summation over `≤ C_d L^{η + a}` dyads under `E_mom ≥ A + 4 C + η + a`
     to obtain `∑_{d_0} |⟨f_{d_0}, A f_{d_0}⟩| / d_0 ≤ C_tot * X Y L^{-A}`.
   - `ConservativeParams`, `conservative_omega27_parameters_valid` (exact Table 1 row
     `K = 26, A = 5.2, E_mom = 5.75, G = 5.8, A_0 = 7` with certified margins `179/3375`
     and `7/6750`), `conservative_omega25_fails_K_bound` (proving `K = 25` fails by `221/1000`),
     and `conservative_omega37_parameters_valid` (conservative Aquila-band row `K = 36`).

All proofs are self-contained and depend only on standard Lean axioms.
-/

open scoped BigOperators

namespace ConservativeMinorArcAssembly

/-!
## Step 1: Ordered-Walk Count and Damping Envelope
-/

/-- Explicit logarithm budget for Step 1 of §4.5: multiplying the ordered position/list walk
count, the `V_i^N` list normalizations, the geometric edge factors, and the pulled-out
damping factor `2^{2 R K n}` stays inside `exp(C_walk * L^{b + η + a})`. -/
theorem ordered_walk_log_budget {L b η a C_pos C_edge : ℝ} {K n R : ℕ}
    (hL : 1 ≤ L) (hb : 0 ≤ b) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hC_pos : 0 ≤ C_pos) (hC_edge : 0 ≤ C_edge)
    (hR : (R : ℝ) ≤ L ^ b) (hn : (n : ℝ) ≤ 2 * L ^ η)
    (hK : 1 ≤ K) :
    (2 * (R : ℝ) + 1) * (C_pos * L ^ (η + a) + 2 * (K : ℝ) * (n : ℝ) * L ^ a) +
      (K : ℝ) * ((n : ℝ) + 2 * (R : ℝ)) * Real.log 2 +
      2 * (R : ℝ) * C_edge +
      2 * (R : ℝ) * (K : ℝ) * (n : ℝ) * Real.log 2 ≤
      (3 * C_pos + 12 * (K : ℝ) + 6 * (K : ℝ) * Real.log 2 + 2 * C_edge +
        4 * (K : ℝ) * Real.log 2) * L ^ (b + η + a) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hLb_ge1 : 1 ≤ L ^ b := Real.one_le_rpow hL hb
  have hLη_ge1 : 1 ≤ L ^ η := Real.one_le_rpow hL hη
  have hLa_ge1 : 1 ≤ L ^ a := Real.one_le_rpow hL ha
  have hLηa_ge1 : 1 ≤ L ^ (η + a) := Real.one_le_rpow hL (by linarith)
  have hLbηa_ge1 : 1 ≤ L ^ (b + η + a) := Real.one_le_rpow hL (by linarith)
  have hLb_le : L ^ b ≤ L ^ (b + η + a) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hLη_le : L ^ η ≤ L ^ (b + η + a) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hLηa_le : L ^ (η + a) ≤ L ^ (b + η + a) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have h2R1 : 2 * (R : ℝ) + 1 ≤ 3 * L ^ b := by linarith
  have hprod_b_ηa : L ^ b * L ^ (η + a) = L ^ (b + η + a) := by
    rw [← Real.rpow_add hL_pos]
    congr 1
    ring
  have hprod_η_a : L ^ η * L ^ a = L ^ (η + a) := (Real.rpow_add hL_pos η a).symm
  have hprod_b_η : L ^ b * L ^ η ≤ L ^ (b + η + a) := by
    rw [← Real.rpow_add hL_pos]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hterm1a : (2 * (R : ℝ) + 1) * (C_pos * L ^ (η + a)) ≤ 3 * C_pos * L ^ (b + η + a) := by
    calc
      (2 * (R : ℝ) + 1) * (C_pos * L ^ (η + a))
          ≤ (3 * L ^ b) * (C_pos * L ^ (η + a)) :=
            mul_le_mul_of_nonneg_right h2R1 (by positivity)
      _ = 3 * C_pos * (L ^ b * L ^ (η + a)) := by ring
      _ = 3 * C_pos * L ^ (b + η + a) := by rw [hprod_b_ηa]
  have hterm1b : (2 * (R : ℝ) + 1) * (2 * (K : ℝ) * (n : ℝ) * L ^ a) ≤
      12 * (K : ℝ) * L ^ (b + η + a) := by
    have hnLa : (n : ℝ) * L ^ a ≤ 2 * L ^ (η + a) := by
      calc
        (n : ℝ) * L ^ a ≤ (2 * L ^ η) * L ^ a :=
          mul_le_mul_of_nonneg_right hn (by positivity)
        _ = 2 * (L ^ η * L ^ a) := by ring
        _ = 2 * L ^ (η + a) := by rw [hprod_η_a]
    calc
      (2 * (R : ℝ) + 1) * (2 * (K : ℝ) * (n : ℝ) * L ^ a)
          = (2 * (R : ℝ) + 1) * (2 * (K : ℝ) * ((n : ℝ) * L ^ a)) := by ring
      _ ≤ (3 * L ^ b) * (2 * (K : ℝ) * (2 * L ^ (η + a))) := by
            refine mul_le_mul h2R1 ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hnLa (by positivity)
      _ = 12 * (K : ℝ) * (L ^ b * L ^ (η + a)) := by ring
      _ = 12 * (K : ℝ) * L ^ (b + η + a) := by rw [hprod_b_ηa]
  have hterm2 : (K : ℝ) * ((n : ℝ) + 2 * (R : ℝ)) * Real.log 2 ≤
      6 * (K : ℝ) * Real.log 2 * L ^ (b + η + a) := by
    have hn2R : (n : ℝ) + 2 * (R : ℝ) ≤ 6 * L ^ (b + η + a) := by linarith
    calc
      (K : ℝ) * ((n : ℝ) + 2 * (R : ℝ)) * Real.log 2
          = ((K : ℝ) * Real.log 2) * ((n : ℝ) + 2 * (R : ℝ)) := by ring
      _ ≤ ((K : ℝ) * Real.log 2) * (6 * L ^ (b + η + a)) :=
            mul_le_mul_of_nonneg_left hn2R (by positivity)
      _ = 6 * (K : ℝ) * Real.log 2 * L ^ (b + η + a) := by ring
  have hterm3 : 2 * (R : ℝ) * C_edge ≤ 2 * C_edge * L ^ (b + η + a) := by
    have hRle : (R : ℝ) ≤ L ^ (b + η + a) := le_trans hR hLb_le
    calc
      2 * (R : ℝ) * C_edge = (2 * C_edge) * (R : ℝ) := by ring
      _ ≤ (2 * C_edge) * L ^ (b + η + a) :=
            mul_le_mul_of_nonneg_left hRle (by positivity)
  have hterm4 : 2 * (R : ℝ) * (K : ℝ) * (n : ℝ) * Real.log 2 ≤
      4 * (K : ℝ) * Real.log 2 * L ^ (b + η + a) := by
    have hRn : (R : ℝ) * (n : ℝ) ≤ 2 * L ^ (b + η + a) := by
      calc
        (R : ℝ) * (n : ℝ) ≤ L ^ b * (2 * L ^ η) :=
          mul_le_mul hR hn hn_nn (by positivity)
        _ = 2 * (L ^ b * L ^ η) := by ring
        _ ≤ 2 * L ^ (b + η + a) := mul_le_mul_of_nonneg_left hprod_b_η zero_le_two
    calc
      2 * (R : ℝ) * (K : ℝ) * (n : ℝ) * Real.log 2
          = (2 * (K : ℝ) * Real.log 2) * ((R : ℝ) * (n : ℝ)) := by ring
      _ ≤ (2 * (K : ℝ) * Real.log 2) * (2 * L ^ (b + η + a)) :=
            mul_le_mul_of_nonneg_left hRn (by positivity)
      _ = 4 * (K : ℝ) * Real.log 2 * L ^ (b + η + a) := by ring
  have _ := hK
  have _ := hLbηa_ge1
  have _ := hLηa_ge1
  have _ := hLη_ge1
  have _ := hLa_ge1
  have _ := hLηa_le
  linarith

/-!
## Step 2: Exact Alternating Bonferroni Truncation and Factorial Tail
-/

/-- The degree-`k` elementary symmetric sum `∑_{T ⊆ S, #T = k} ∏_{p ∈ T} h p`. -/
def elemSymm {ι : Type*} [DecidableEq ι] (S : Finset ι) (h : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ T ∈ S.powersetCard k, ∏ p ∈ T, h p

/-- Truncated inclusion–exclusion partial sum `∑_{k < B} (-1)^k e_k(S, h)`. -/
def bonferroniPartial {ι : Type*} [DecidableEq ι] (S : Finset ι) (h : ι → ℝ) (B : ℕ) : ℝ :=
  ∑ k ∈ Finset.range B, (-1 : ℝ) ^ k * elemSymm S h k

lemma elemSymm_empty_zero {ι : Type*} [DecidableEq ι] (h : ι → ℝ) :
    elemSymm (∅ : Finset ι) h 0 = 1 := by
  simp [elemSymm]

lemma elemSymm_empty_succ {ι : Type*} [DecidableEq ι] (h : ι → ℝ) (k : ℕ) :
    elemSymm (∅ : Finset ι) h (k + 1) = 0 := by
  unfold elemSymm
  have h0 : Finset.powersetCard (k + 1) (∅ : Finset ι) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  rw [h0, Finset.sum_empty]

lemma elemSymm_zero {ι : Type*} [DecidableEq ι] (S : Finset ι) (h : ι → ℝ) :
    elemSymm S h 0 = 1 := by
  simp [elemSymm]

lemma elemSymm_insert_succ {ι : Type*} [DecidableEq ι] {a : ι} {S : Finset ι}
    (ha : a ∉ S) (h : ι → ℝ) (k : ℕ) :
    elemSymm (insert a S) h (k + 1) = elemSymm S h (k + 1) + h a * elemSymm S h k := by
  unfold elemSymm
  rw [Finset.powersetCard_succ_insert ha]
  have hdisj : Disjoint (S.powersetCard (k + 1)) ((S.powersetCard k).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rw [Finset.mem_powersetCard] at hT1
    rw [Finset.mem_image] at hT2
    rcases hT2 with ⟨U, _, rfl⟩
    exact ha (hT1.1 (Finset.mem_insert_self a U))
  rw [Finset.sum_union hdisj]
  congr 1
  have hinj : Set.InjOn (insert a) (S.powersetCard k : Set (Finset ι)) := by
    intro U hU V hV hUV
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hU hV
    have haU : a ∉ U := fun hmem => ha (hU.1 hmem)
    have haV : a ∉ V := fun hmem => ha (hV.1 hmem)
    have := congrArg (fun X => X.erase a) hUV
    simpa [Finset.erase_insert haU, Finset.erase_insert haV] using this
  rw [Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun U hU => ?_)
  have haU : a ∉ U := fun hmem => ha ((Finset.mem_powersetCard.mp hU).1 hmem)
  rw [Finset.prod_insert haU]

lemma bonferroniPartial_insert_succ {ι : Type*} [DecidableEq ι] {a : ι} {S : Finset ι}
    (ha : a ∉ S) (h : ι → ℝ) (B : ℕ) :
    bonferroniPartial (insert a S) h (B + 1) =
      bonferroniPartial S h (B + 1) - h a * bonferroniPartial S h B := by
  unfold bonferroniPartial
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_mul, elemSymm_zero]
  have hsum :
      ∑ k ∈ Finset.range B, (-1 : ℝ) ^ (k + 1) * elemSymm (insert a S) h (k + 1) =
        (∑ k ∈ Finset.range B, (-1 : ℝ) ^ (k + 1) * elemSymm S h (k + 1)) -
          h a * ∑ k ∈ Finset.range B, (-1 : ℝ) ^ k * elemSymm S h k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [elemSymm_insert_succ ha h k, pow_succ]
    ring
  rw [hsum]
  ring

/-- Exact alternating Bonferroni inequalities for any finite set `S`, weights `h p ∈ [0, 1]`,
and any truncation degree `B`: the signed error `(-1)^B (∏ (1 - h p) - ∑_{k < B} (-1)^k e_k)`
always lies in `[0, e_B]`. -/
theorem bonferroni_alternating_bounds {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (h : ι → ℝ) (hh0 : ∀ p ∈ S, 0 ≤ h p) (hh1 : ∀ p ∈ S, h p ≤ 1) :
    ∀ B : ℕ,
      0 ≤ (-1 : ℝ) ^ B * ((∏ p ∈ S, (1 - h p)) - bonferroniPartial S h B) ∧
      (-1 : ℝ) ^ B * ((∏ p ∈ S, (1 - h p)) - bonferroniPartial S h B) ≤ elemSymm S h B := by
  induction S using Finset.induction_on with
  | empty =>
    intro B
    cases B with
    | zero =>
      simp [bonferroniPartial, elemSymm]
    | succ m =>
      have hpart : bonferroniPartial (∅ : Finset ι) h (m + 1) = 1 := by
        unfold bonferroniPartial
        rw [Finset.sum_range_succ']
        have hzero : ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) * elemSymm (∅ : Finset ι) h (k + 1) = 0 := by
          refine Finset.sum_eq_zero (fun k _ => ?_)
          rw [elemSymm_empty_succ, mul_zero]
        rw [hzero, zero_add, pow_zero, one_mul, elemSymm_empty_zero]
      rw [Finset.prod_empty, hpart, sub_self, mul_zero, elemSymm_empty_succ]
      exact ⟨le_rfl, le_rfl⟩
  | @insert a S ha ih =>
    have hh0S : ∀ p ∈ S, 0 ≤ h p := fun p hp => hh0 p (Finset.mem_insert_of_mem hp)
    have hh1S : ∀ p ∈ S, h p ≤ 1 := fun p hp => hh1 p (Finset.mem_insert_of_mem hp)
    have ha0 : 0 ≤ h a := hh0 a (Finset.mem_insert_self a S)
    have ha1 : h a ≤ 1 := hh1 a (Finset.mem_insert_self a S)
    have ihS := ih hh0S hh1S
    intro B
    cases B with
    | zero =>
      simp only [pow_zero, one_mul, bonferroniPartial, Finset.range_zero, Finset.sum_empty,
        sub_zero, elemSymm_zero]
      constructor
      · refine Finset.prod_nonneg (fun p hp => ?_)
        linarith [hh1 p hp]
      · refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
        · linarith [hh1 p hp]
        · linarith [hh0 p hp]
    | succ m =>
      have h1 := ihS (m + 1)
      have h2 := ihS m
      have hrec :
          (-1 : ℝ) ^ (m + 1) *
              ((∏ p ∈ insert a S, (1 - h p)) - bonferroniPartial (insert a S) h (m + 1)) =
            (-1 : ℝ) ^ (m + 1) * ((∏ p ∈ S, (1 - h p)) - bonferroniPartial S h (m + 1)) +
              h a * ((-1 : ℝ) ^ m * ((∏ p ∈ S, (1 - h p)) - bonferroniPartial S h m)) := by
        rw [Finset.prod_insert ha, bonferroniPartial_insert_succ ha h m, pow_succ]
        ring
      rw [hrec, elemSymm_insert_succ ha h m]
      constructor
      · exact add_nonneg h1.1 (mul_nonneg ha0 h2.1)
      · exact add_le_add h1.2 (mul_le_mul_of_nonneg_left h2.2 ha0)

/-- Absolute Bonferroni truncation bound (Step 2 of §4.5 and Lemma 5.2):
for either parity of `B`, `|∏_{p ∈ S} (1 - h p) - ∑_{k < B} (-1)^k e_k(S, h)| ≤ e_B(S, h)`. -/
theorem bonferroni_prod_sub_partial_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (h : ι → ℝ) (hh0 : ∀ p ∈ S, 0 ≤ h p) (hh1 : ∀ p ∈ S, h p ≤ 1) (B : ℕ) :
    |(∏ p ∈ S, (1 - h p)) - bonferroniPartial S h B| ≤ elemSymm S h B := by
  have hpair := bonferroni_alternating_bounds S h hh0 hh1 B
  have habs :
      |(-1 : ℝ) ^ B * ((∏ p ∈ S, (1 - h p)) - bonferroniPartial S h B)| =
        |(∏ p ∈ S, (1 - h p)) - bonferroniPartial S h B| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_nonneg hpair.1]
  exact hpair.2

/-- Elementary symmetric sum factorial upper bound:
for `x p ≥ 0`, `e_B(S, x) ≤ (∑_{p ∈ S} x p)^B / B!`. -/
theorem elemSymm_le_pow_div_factorial {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x : ι → ℝ) (hx : ∀ p ∈ S, 0 ≤ x p) :
    ∀ B : ℕ, elemSymm S x B ≤ (∑ p ∈ S, x p) ^ B / (B.factorial : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    intro B
    cases B with
    | zero => simp [elemSymm]
    | succ m =>
      rw [elemSymm_empty_succ]
      positivity
  | @insert a S ha ih =>
    have hxS : ∀ p ∈ S, 0 ≤ x p := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a S)
    have hsumS : 0 ≤ ∑ p ∈ S, x p := Finset.sum_nonneg hxS
    have ihS := ih hxS
    intro B
    cases B with
    | zero => simp [elemSymm]
    | succ m =>
      have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
      have hmfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      rw [le_div_iff₀ hfac_pos, elemSymm_insert_succ ha x m, Finset.sum_insert ha]
      have h1 : elemSymm S x (m + 1) * ((m + 1).factorial : ℝ) ≤ (∑ p ∈ S, x p) ^ (m + 1) :=
        (le_div_iff₀ hfac_pos).mp (ihS (m + 1))
      have h2 : elemSymm S x m * (m.factorial : ℝ) ≤ (∑ p ∈ S, x p) ^ m :=
        (le_div_iff₀ hmfac_pos).mp (ihS m)
      have hfac_rec : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      -- Elementary two-term binomial lower bound: `b^{m+1} + (m+1) a b^m ≤ (a + b)^{m+1}` for `a, b ≥ 0`.
      have hbinom : ∀ n : ℕ, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
          v ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * u * v ^ n ≤ (u + v) ^ (n + 1) := by
        intro n
        induction n with
        | zero =>
          intro u v _ _
          simp
          linarith
        | succ k ihk =>
          intro u v hu hv
          have hk := ihk u v hu hv
          have hstep :
              (u + v) * (v ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * u * v ^ k) ≤
                (u + v) * (u + v) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left hk (by linarith)
          have hpow_eq : (u + v) * (u + v) ^ (k + 1) = (u + v) ^ (k + 2) := by
            ring
          have hquad : 0 ≤ ((k + 1 : ℕ) : ℝ) * u ^ 2 * v ^ k := by positivity
          have hexp :
              (u + v) * (v ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * u * v ^ k) =
                v ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * u * v ^ (k + 1) +
                  ((k + 1 : ℕ) : ℝ) * u ^ 2 * v ^ k := by
            push_cast
            ring
          linarith [hstep, hpow_eq, hquad, hexp]
      calc
        (elemSymm S x (m + 1) + x a * elemSymm S x m) * ((m + 1).factorial : ℝ)
            = elemSymm S x (m + 1) * ((m + 1).factorial : ℝ) +
                ((m + 1 : ℕ) : ℝ) * x a * (elemSymm S x m * (m.factorial : ℝ)) := by
              rw [hfac_rec]
              ring
        _ ≤ (∑ p ∈ S, x p) ^ (m + 1) +
              ((m + 1 : ℕ) : ℝ) * x a * (∑ p ∈ S, x p) ^ m := by
              refine add_le_add h1 ?_
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (x a + ∑ p ∈ S, x p) ^ (m + 1) := hbinom m (x a) (∑ p ∈ S, x p) hxa hsumS

/-- Stirling/Taylor tail bound for Step 2–3 of §4.5:
if `L > 1`, `C_K > 0`, `R ≤ L^b`, and `B ≥ L^{γ_B}` (`B ≥ 1`), then
`(C_K * R)^B / B! ≤ exp(-(γ_B - b) * B * log L + B * log(e * C_K))`. -/
theorem bonferroni_tail_exp_le {L b γ_B C_K : ℝ} {R B : ℕ}
    (hL : 1 < L) (hCK : 0 < C_K) (hR : (R : ℝ) ≤ L ^ b)
    (hB_pos : 1 ≤ B) (hB_ge : L ^ γ_B ≤ (B : ℝ)) :
    (C_K * (R : ℝ)) ^ B / (B.factorial : ℝ) ≤
      Real.exp (-((γ_B - b) * (B : ℝ) * Real.log L) + (B : ℝ) * Real.log (Real.exp 1 * C_K)) := by
  have hL_pos : 0 < L := lt_trans zero_lt_one hL
  have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB_pos)
  have hfac_pos : (0 : ℝ) < (B.factorial : ℝ) := by positivity
  -- Elementary Taylor bound: `B^B / B! ≤ exp(B)`.
  have htaylor : (B : ℝ) ^ B / (B.factorial : ℝ) ≤ Real.exp (B : ℝ) :=
    Real.pow_div_factorial_le_exp (B : ℝ) (le_of_lt hB_rpos) B
  have hfac_ge : (B : ℝ) ^ B / Real.exp (B : ℝ) ≤ (B.factorial : ℝ) := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    have := (div_le_iff₀ hfac_pos).mp htaylor
    linarith
  have hbase_le : C_K * (R : ℝ) * Real.exp 1 / (B : ℝ) ≤
      Real.exp 1 * C_K * L ^ (b - γ_B) := by
    have hpow_div : L ^ b / L ^ γ_B = L ^ (b - γ_B) := (Real.rpow_sub hL_pos b γ_B).symm
    calc
      C_K * (R : ℝ) * Real.exp 1 / (B : ℝ)
          ≤ C_K * L ^ b * Real.exp 1 / L ^ γ_B := by
            have hnum : C_K * (R : ℝ) * Real.exp 1 ≤ C_K * L ^ b * Real.exp 1 := by
              have hpos : 0 ≤ C_K * Real.exp 1 := by positivity
              nlinarith
            exact div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hL_pos _) hB_ge
      _ = Real.exp 1 * C_K * (L ^ b / L ^ γ_B) := by ring
      _ = Real.exp 1 * C_K * L ^ (b - γ_B) := by rw [hpow_div]
  have hstep1 : (C_K * (R : ℝ)) ^ B / (B.factorial : ℝ) ≤
      (C_K * (R : ℝ) * Real.exp 1 / (B : ℝ)) ^ B := by
    have hpow_exp : (Real.exp 1) ^ B = Real.exp (B : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
    have heq : (C_K * (R : ℝ) * Real.exp 1 / (B : ℝ)) ^ B =
        (C_K * (R : ℝ)) ^ B / ((B : ℝ) ^ B / Real.exp (B : ℝ)) := by
      rw [div_pow, mul_pow, hpow_exp, div_div_eq_mul_div]
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (div_pos (pow_pos hB_rpos B) (Real.exp_pos _)) hfac_ge
  have hstep2 : (C_K * (R : ℝ) * Real.exp 1 / (B : ℝ)) ^ B ≤
      (Real.exp 1 * C_K * L ^ (b - γ_B)) ^ B :=
    pow_le_pow_left₀ (by positivity) hbase_le B
  have hstep3 : (Real.exp 1 * C_K * L ^ (b - γ_B)) ^ B =
      Real.exp (-((γ_B - b) * (B : ℝ) * Real.log L) + (B : ℝ) * Real.log (Real.exp 1 * C_K)) := by
    have hEC : Real.exp 1 * C_K = Real.exp (Real.log (Real.exp 1 * C_K)) :=
      (Real.exp_log (by positivity)).symm
    have hLpow : L ^ (b - γ_B) = Real.exp ((b - γ_B) * Real.log L) := by
      rw [Real.rpow_def_of_pos hL_pos]
      ring_nf
    conv_lhs =>
      rw [mul_pow, hEC, hLpow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  exact le_trans hstep1 (le_trans hstep2 (le_of_eq hstep3))

/-!
## Step 3: Root-Integral Error Assembly
-/

/-- Step 3 of §4.5: combining the Step 1 walk envelope `exp(C_w L^ξ)`, the Step 2 Bonferroni
tail `exp(-c_B L^{γ_B} log L + C_B L^{γ_B})`, and the equidistribution + boundary discrepancy
`C_eq * exp(-L / 8000 + C_s L^{γ_B + a})` under explicit large-`L` thresholds yields
total error `≤ exp(-c_0 L^{γ_B}) + exp(-L / 16000)`. -/
theorem root_integral_error_assembly {L ξ γ_B a C_w c_B C_B C_eq C_s c_0 : ℝ}
    (h1 : C_w * L ^ ξ + C_B * L ^ γ_B + c_0 * L ^ γ_B ≤ c_B * L ^ γ_B * Real.log L)
    (h2 : Real.log (max C_eq 1) + C_w * L ^ ξ + C_s * L ^ (γ_B + a) ≤ L / 16000) :
    Real.exp (C_w * L ^ ξ) *
        (Real.exp (-(c_B * L ^ γ_B * Real.log L) + C_B * L ^ γ_B) +
          C_eq * Real.exp (-L / 8000 + C_s * L ^ (γ_B + a))) ≤
      Real.exp (-(c_0 * L ^ γ_B)) + Real.exp (-L / 16000) := by
  rw [mul_add]
  refine add_le_add ?_ ?_
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hC_le : C_eq ≤ Real.exp (Real.log (max C_eq 1)) := by
      rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right C_eq 1))]
      exact le_max_left C_eq 1
    calc
      Real.exp (C_w * L ^ ξ) * (C_eq * Real.exp (-L / 8000 + C_s * L ^ (γ_B + a)))
          ≤ Real.exp (C_w * L ^ ξ) *
              (Real.exp (Real.log (max C_eq 1)) * Real.exp (-L / 8000 + C_s * L ^ (γ_B + a))) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
            exact mul_le_mul_of_nonneg_right hC_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (Real.log (max C_eq 1) + C_w * L ^ ξ - L / 8000 + C_s * L ^ (γ_B + a)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
      _ ≤ Real.exp (-L / 16000) := Real.exp_le_exp.mpr (by linarith)

/-!
## Step 4: Memory Truncation Tail `E_mem`
-/

/-- Exact telescoping identity for unlisted prime histories in §4.5 Step 4 (and Lemma 5.4):
`∑_{a < c < N} y c * ∏_{a < j < c} (1 - y j) = 1 - ∏_{a < j < N} (1 - y j)`. -/
theorem unlisted_prime_telescope_exact (y : ℕ → ℝ) (a : ℕ) :
    ∀ m : ℕ,
      ∑ c ∈ Finset.Ico (a + 1) (a + 1 + m),
          y c * (∏ j ∈ Finset.Ico (a + 1) c, (1 - y j)) =
        1 - ∏ j ∈ Finset.Ico (a + 1) (a + 1 + m), (1 - y j) := by
  intro m
  induction m with
  | zero =>
    simp
  | succ k ih =>
    have hsplit_sum :
        Finset.Ico (a + 1) (a + 1 + (k + 1)) =
          insert (a + 1 + k) (Finset.Ico (a + 1) (a + 1 + k)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : a + 1 + k ∉ Finset.Ico (a + 1) (a + 1 + k) := by
      simp
    rw [hsplit_sum, Finset.sum_insert hnotmem, Finset.prod_insert hnotmem, ih]
    ring

/-- Nonnegativity and unit upper bound on the unlisted-prime removal sum when `y j ∈ [0, 1]`. -/
theorem unlisted_prime_telescope_le_one (y : ℕ → ℝ) (a m : ℕ)
    (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∀ j, y j ≤ 1) :
    0 ≤ ∑ c ∈ Finset.Ico (a + 1) (a + 1 + m),
          y c * (∏ j ∈ Finset.Ico (a + 1) c, (1 - y j)) ∧
      ∑ c ∈ Finset.Ico (a + 1) (a + 1 + m),
          y c * (∏ j ∈ Finset.Ico (a + 1) c, (1 - y j)) ≤ 1 := by
  rw [unlisted_prime_telescope_exact]
  have hprod0 : 0 ≤ ∏ j ∈ Finset.Ico (a + 1) (a + 1 + m), (1 - y j) :=
    Finset.prod_nonneg (fun j _ => by linarith [hy1 j])
  have hprod1 : ∏ j ∈ Finset.Ico (a + 1) (a + 1 + m), (1 - y j) ≤ 1 :=
    Finset.prod_le_one (fun j _ => by linarith [hy1 j]) (fun j _ => by linarith [hy0 j])
  constructor <;> linarith

/-- Exact starting-run count identity (`paper/main.tex` `(eq:kappa-sum)` and §4.5 Step 4):
if `E : Fin (2 R + 1) → Finset α` is a walk of listed prime sets with `#(E 0) = m₀`
(in the paper `m₀ = K n`) and `#(E (j+1) \ E j) = K` at every edge `0 ≤ j < 2 R`,
then summing the number of starting runs `κ(p)` over all listed primes `p ∈ S_0` equals
`m₀ + 2 R K`. -/
theorem listed_prime_run_count_exact {α : Type*} [DecidableEq α]
    (R m₀ K : ℕ) (E : Fin (2 * R + 1) → Finset α)
    (hE0 : (E 0).card = m₀)
    (hstep : ∀ j : Fin (2 * R), (E j.succ \ E j.castSucc).card = K) :
    let S₀ : Finset α := Finset.univ.biUnion E
    let κ : α → ℕ := fun p =>
      (if p ∈ E 0 then 1 else 0) +
        ∑ j : Fin (2 * R), if p ∈ E j.succ \ E j.castSucc then 1 else 0
    ∑ p ∈ S₀, κ p = m₀ + 2 * R * K := by
  intro S₀ κ
  have hE0_sub : E 0 ⊆ S₀ := Finset.subset_biUnion_of_mem E (Finset.mem_univ (0 : Fin (2 * R + 1)))
  have hdiff_sub : ∀ j : Fin (2 * R), E j.succ \ E j.castSucc ⊆ S₀ := fun j =>
    Finset.Subset.trans Finset.sdiff_subset
      (Finset.subset_biUnion_of_mem E (Finset.mem_univ j.succ))
  have hsum0 : ∑ p ∈ S₀, (if p ∈ E 0 then (1 : ℕ) else 0) = m₀ := by
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : S₀.filter (fun p => p ∈ E 0) = E 0 := by
      ext p
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hp => hE0_sub hp
    rw [hfilt, hE0]
  have hsumj : ∀ j : Fin (2 * R),
      ∑ p ∈ S₀, (if p ∈ E j.succ \ E j.castSucc then (1 : ℕ) else 0) = K := by
    intro j
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : S₀.filter (fun p => p ∈ E j.succ \ E j.castSucc) = E j.succ \ E j.castSucc := by
      ext p
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hp => hdiff_sub j hp
    rw [hfilt, hstep j]
  dsimp only [κ]
  rw [Finset.sum_add_distrib, hsum0, Finset.sum_comm]
  have hsum_all : ∑ j : Fin (2 * R),
      ∑ p ∈ S₀, (if p ∈ E j.succ \ E j.castSucc then (1 : ℕ) else 0) = 2 * R * K := by
    rw [Finset.sum_congr rfl (fun j _ => hsumj j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hsum_all]

/-- Step 4 memory-tail decay bound:
`2^{-M_mem + 2 K R} * exp(C_mem * L^ξ) ≤ L^{-2 D R}` once
`2 K R * log 2 + C_mem * L^ξ + 2 D R * log L ≤ M_mem * log 2`. -/
theorem memory_tail_conservative_le {L ξ C_mem D : ℝ} {K R M_mem : ℕ}
    (hL : 0 < L)
    (hthresh : (2 * (K : ℝ) * (R : ℝ)) * Real.log 2 + C_mem * L ^ ξ +
        2 * D * (R : ℝ) * Real.log L ≤ (M_mem : ℝ) * Real.log 2) :
    (2 : ℝ) ^ (-(M_mem : ℝ) + 2 * (K : ℝ) * (R : ℝ)) * Real.exp (C_mem * L ^ ξ) ≤
      L ^ (-(2 * D * (R : ℝ))) := by
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  conv_lhs => rw [Real.rpow_def_of_pos h2_pos, ← Real.exp_add]
  conv_rhs => rw [Real.rpow_def_of_pos hL]
  exact Real.exp_le_exp.mpr (by linarith)

/-!
## Step 5: Dyadic Count, Spectral Pairing, and Certified Conservative Parameters
-/

/-- Exact count of integer powers of `2` lying in `[D_min, D_max]` (`0 < D_min ≤ D_max`):
if `S : Finset ℤ` satisfies `∀ k ∈ S, D_min ≤ 2^k ∧ 2^k ≤ D_max`, then
`#S ≤ log(D_max / D_min) / log 2 + 1`. -/
theorem dyadic_powers_card_le (S : Finset ℤ) {D_min D_max : ℝ}
    (hmin : 0 < D_min) (hminmax : D_min ≤ D_max)
    (hS : ∀ k ∈ S, D_min ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ D_max) :
    (S.card : ℝ) ≤ Real.log (D_max / D_min) / Real.log 2 + 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmax_pos : 0 < D_max := lt_of_lt_of_le hmin hminmax
  let lo : ℤ := ⌈Real.log D_min / Real.log 2⌉
  let hi : ℤ := ⌊Real.log D_max / Real.log 2⌋
  have hsub : S ⊆ Finset.Icc lo hi := by
    intro k hk
    rw [Finset.mem_Icc]
    have ⟨hk_lo, hk_hi⟩ := hS k hk
    have hlog_pow : Real.log ((2 : ℝ) ^ k) = (k : ℝ) * Real.log 2 := by
      rw [Real.log_zpow]
    have h1 : Real.log D_min ≤ (k : ℝ) * Real.log 2 := by
      rw [← hlog_pow]
      exact Real.log_le_log hmin hk_lo
    have h2 : (k : ℝ) * Real.log 2 ≤ Real.log D_max := by
      rw [← hlog_pow]
      exact Real.log_le_log (zpow_pos (by norm_num) k) hk_hi
    have h1' : Real.log D_min / Real.log 2 ≤ (k : ℝ) := (div_le_iff₀ hlog2_pos).mpr h1
    have h2' : (k : ℝ) ≤ Real.log D_max / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr h2
    exact ⟨Int.ceil_le.mpr h1', Int.le_floor.mpr h2'⟩
  have hcard_le : S.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsub
  have hcard_r : (S.card : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by exact_mod_cast hcard_le
  by_cases hle : lo ≤ hi
  · have hIcc : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ hi + 1 - lo := by omega
      have hcast : ((hi + 1 - lo).toNat : ℤ) = hi + 1 - lo := Int.toNat_of_nonneg hnn
      have hcast_r : (((hi + 1 - lo).toNat : ℕ) : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, hcast]
      rw [hcast_r]
      push_cast
      ring
    have hhi_le : (hi : ℝ) ≤ Real.log D_max / Real.log 2 := Int.floor_le _
    have hlo_ge : Real.log D_min / Real.log 2 ≤ (lo : ℝ) := Int.le_ceil _
    have hdiv_eq : Real.log D_max / Real.log 2 - Real.log D_min / Real.log 2 =
        Real.log (D_max / D_min) / Real.log 2 := by
      rw [Real.log_div (ne_of_gt hmax_pos) (ne_of_gt hmin), sub_div]
    linarith
  · push Not at hle
    have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (not_le.mpr hle)
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hcard_r
    have hdiv_ge : 1 ≤ D_max / D_min := (one_le_div hmin).mpr hminmax
    have hlog_nn : 0 ≤ Real.log (D_max / D_min) := Real.log_nonneg hdiv_ge
    have : 0 ≤ Real.log (D_max / D_min) / Real.log 2 := div_nonneg hlog_nn (le_of_lt hlog2_pos)
    linarith

/-- Step 5 of §4.5: combining the per-dyad spectral pairing bound with summation over
`#D_dyads ≤ C_d L^{η + a}` dyads under `E_mom ≥ A + 4 C + η + a` yields
`∑_{d_0 ∈ D_dyads} |⟨f_{d_0}, A f_{d_0}⟩| / d_0 ≤ C_tot * X Y L^{-A}`. -/
theorem conservative_spectral_pairing_dyad_sum {ι : Type*} (D_dyads : Finset ι)
    (d₀ : ι → ℝ) (pair_abs norm_f sup_f root_sum : ι → ℝ)
    {X Y L A C E_mom η a C_Δ C_f C_F C_d : ℝ} {R : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hC_Δ : 0 ≤ C_Δ) (hC_f : 0 ≤ C_f) (hC_F : 0 ≤ C_F) (hC_d : 0 ≤ C_d)
    (hprec : A + 4 * C + η + a ≤ E_mom)
    (hdyad_card : (D_dyads.card : ℝ) ≤ C_d * L ^ (η + a))
    (hd₀_pos : ∀ i ∈ D_dyads, 0 < d₀ i)
    (hnorm_nn : ∀ i ∈ D_dyads, 0 ≤ norm_f i)
    (hsup_nn : ∀ i ∈ D_dyads, 0 ≤ sup_f i)
    (hroot_nn : ∀ i ∈ D_dyads, 0 ≤ root_sum i)
    (hspec : ∀ i ∈ D_dyads,
      pair_abs i ≤ C_Δ * (sup_f i) ^ ((1 : ℝ) / (R : ℝ)) *
        (norm_f i) ^ (2 - (1 : ℝ) / (R : ℝ)) *
        (root_sum i) ^ ((1 : ℝ) / (2 * (R : ℝ))))
    (hnorm_le : ∀ i ∈ D_dyads, norm_f i ≤ C_f * (d₀ i * X * Y) ^ ((1 : ℝ) / 2) * L ^ (2 * C))
    (hsup_le : ∀ i ∈ D_dyads, sup_f i ≤ L ^ (2 * C))
    (hroot_le : ∀ i ∈ D_dyads, root_sum i ≤ C_F * d₀ i * X * Y * L ^ (-(2 * (R : ℝ) * E_mom))) :
    ∑ i ∈ D_dyads, pair_abs i / d₀ i ≤
      (C_d * C_Δ * C_f ^ (2 - (1 : ℝ) / (R : ℝ)) * C_F ^ ((1 : ℝ) / (2 * (R : ℝ)))) *
        X * Y * L ^ (-A) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hexp1_nn : 0 ≤ (1 : ℝ) / (R : ℝ) := by positivity
  have hexp2_nn : 0 ≤ 2 - (1 : ℝ) / (R : ℝ) := by
    have : (1 : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hR_pos).mpr hR_ge1
    linarith
  have hexp3_nn : 0 ≤ (1 : ℝ) / (2 * (R : ℝ)) := by positivity
  have hterm : ∀ i ∈ D_dyads,
      pair_abs i / d₀ i ≤
        (C_Δ * C_f ^ (2 - (1 : ℝ) / (R : ℝ)) * C_F ^ ((1 : ℝ) / (2 * (R : ℝ)))) *
          X * Y * L ^ (4 * C - E_mom) := by
    intro i hi
    have hdi : 0 < d₀ i := hd₀_pos i hi
    have hdXY_pos : 0 < d₀ i * X * Y := by positivity
    have h1 : (sup_f i) ^ ((1 : ℝ) / (R : ℝ)) ≤ (L ^ (2 * C)) ^ ((1 : ℝ) / (R : ℝ)) :=
      Real.rpow_le_rpow (hsup_nn i hi) (hsup_le i hi) hexp1_nn
    have h2 : (norm_f i) ^ (2 - (1 : ℝ) / (R : ℝ)) ≤
        (C_f * (d₀ i * X * Y) ^ ((1 : ℝ) / 2) * L ^ (2 * C)) ^ (2 - (1 : ℝ) / (R : ℝ)) :=
      Real.rpow_le_rpow (hnorm_nn i hi) (hnorm_le i hi) hexp2_nn
    have h3 : (root_sum i) ^ ((1 : ℝ) / (2 * (R : ℝ))) ≤
        (C_F * d₀ i * X * Y * L ^ (-(2 * (R : ℝ) * E_mom))) ^ ((1 : ℝ) / (2 * (R : ℝ))) :=
      Real.rpow_le_rpow (hroot_nn i hi) (hroot_le i hi) hexp3_nn
    have hrhs1 : (L ^ (2 * C)) ^ ((1 : ℝ) / (R : ℝ)) = L ^ (2 * C / (R : ℝ)) := by
      rw [← Real.rpow_mul (le_of_lt hL_pos)]
      congr 1; ring
    have hrhs2 :
        (C_f * (d₀ i * X * Y) ^ ((1 : ℝ) / 2) * L ^ (2 * C)) ^ (2 - (1 : ℝ) / (R : ℝ)) =
          C_f ^ (2 - (1 : ℝ) / (R : ℝ)) *
            (d₀ i * X * Y) ^ (1 - (1 : ℝ) / (2 * (R : ℝ))) *
            L ^ (4 * C - 2 * C / (R : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC_f (by positivity),
        ← Real.rpow_mul (le_of_lt hdXY_pos),
        ← Real.rpow_mul (le_of_lt hL_pos)]
      congr 1
      · congr 1
        congr 1
        field_simp [ne_of_gt hR_pos]
      · congr 1
        field_simp [ne_of_gt hR_pos]
        ring
    have hrhs3 :
        (C_F * d₀ i * X * Y * L ^ (-(2 * (R : ℝ) * E_mom))) ^ ((1 : ℝ) / (2 * (R : ℝ))) =
          C_F ^ ((1 : ℝ) / (2 * (R : ℝ))) *
            (d₀ i * X * Y) ^ ((1 : ℝ) / (2 * (R : ℝ))) *
            L ^ (-E_mom) := by
      have hre : C_F * d₀ i * X * Y * L ^ (-(2 * (R : ℝ) * E_mom)) =
          (C_F * (d₀ i * X * Y)) * L ^ (-(2 * (R : ℝ) * E_mom)) := by ring
      rw [hre, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC_F (le_of_lt hdXY_pos),
        ← Real.rpow_mul (le_of_lt hL_pos)]
      congr 1
      congr 1
      field_simp [ne_of_gt hR_pos]
    have hcombine_dXY :
        (d₀ i * X * Y) ^ (1 - (1 : ℝ) / (2 * (R : ℝ))) *
          (d₀ i * X * Y) ^ ((1 : ℝ) / (2 * (R : ℝ))) = d₀ i * X * Y := by
      rw [← Real.rpow_add hdXY_pos]
      have : (1 - (1 : ℝ) / (2 * (R : ℝ))) + (1 : ℝ) / (2 * (R : ℝ)) = 1 := by ring
      rw [this, Real.rpow_one]
    have hcombine_L :
        L ^ (2 * C / (R : ℝ)) * L ^ (4 * C - 2 * C / (R : ℝ)) * L ^ (-E_mom) =
          L ^ (4 * C - E_mom) := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
      congr 1
      ring
    have hpair_bound :
        pair_abs i ≤
          (C_Δ * C_f ^ (2 - (1 : ℝ) / (R : ℝ)) * C_F ^ ((1 : ℝ) / (2 * (R : ℝ)))) *
            (d₀ i * X * Y) * L ^ (4 * C - E_mom) := by
      have hstep :
          C_Δ * (sup_f i) ^ ((1 : ℝ) / (R : ℝ)) *
            (norm_f i) ^ (2 - (1 : ℝ) / (R : ℝ)) *
            (root_sum i) ^ ((1 : ℝ) / (2 * (R : ℝ))) ≤
          C_Δ * (L ^ (2 * C)) ^ ((1 : ℝ) / (R : ℝ)) *
            (C_f * (d₀ i * X * Y) ^ ((1 : ℝ) / 2) * L ^ (2 * C)) ^ (2 - (1 : ℝ) / (R : ℝ)) *
            (C_F * d₀ i * X * Y * L ^ (-(2 * (R : ℝ) * E_mom))) ^ ((1 : ℝ) / (2 * (R : ℝ))) := by
        refine mul_le_mul ?_ h3 (Real.rpow_nonneg (hroot_nn i hi) _) (by positivity)
        refine mul_le_mul ?_ h2 (Real.rpow_nonneg (hnorm_nn i hi) _) (by positivity)
        exact mul_le_mul_of_nonneg_left h1 hC_Δ
      refine le_trans (hspec i hi) (le_trans hstep ?_)
      rw [hrhs1, hrhs2, hrhs3]
      have hrearr :
          C_Δ * L ^ (2 * C / (R : ℝ)) *
              (C_f ^ (2 - (1 : ℝ) / (R : ℝ)) *
                (d₀ i * X * Y) ^ (1 - (1 : ℝ) / (2 * (R : ℝ))) *
                L ^ (4 * C - 2 * C / (R : ℝ))) *
              (C_F ^ ((1 : ℝ) / (2 * (R : ℝ))) *
                (d₀ i * X * Y) ^ ((1 : ℝ) / (2 * (R : ℝ))) *
                L ^ (-E_mom)) =
            (C_Δ * C_f ^ (2 - (1 : ℝ) / (R : ℝ)) * C_F ^ ((1 : ℝ) / (2 * (R : ℝ)))) *
              ((d₀ i * X * Y) ^ (1 - (1 : ℝ) / (2 * (R : ℝ))) *
                (d₀ i * X * Y) ^ ((1 : ℝ) / (2 * (R : ℝ)))) *
              (L ^ (2 * C / (R : ℝ)) * L ^ (4 * C - 2 * C / (R : ℝ)) * L ^ (-E_mom)) := by
        ring
      rw [hrearr, hcombine_dXY, hcombine_L]
    rw [div_le_iff₀ hdi]
    linarith
  have hconst_nn : 0 ≤ C_Δ * C_f ^ (2 - (1 : ℝ) / (R : ℝ)) * C_F ^ ((1 : ℝ) / (2 * (R : ℝ))) := by
    positivity
  have hL_exp : L ^ (η + a) * L ^ (4 * C - E_mom) ≤ L ^ (-A) := by
    rw [← Real.rpow_add hL_pos]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc
    ∑ i ∈ D_dyads, pair_abs i / d₀ i
        ≤ ∑ _i ∈ D_dyads,
            (C_Δ * C_f ^ (2 - (1 : ℝ) / (R : ℝ)) * C_F ^ ((1 : ℝ) / (2 * (R : ℝ)))) *
              X * Y * L ^ (4 * C - E_mom) := Finset.sum_le_sum hterm
    _ = (D_dyads.card : ℝ) *
          ((C_Δ * C_f ^ (2 - (1 : ℝ) / (R : ℝ)) * C_F ^ ((1 : ℝ) / (2 * (R : ℝ)))) *
            X * Y * L ^ (4 * C - E_mom)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_d * L ^ (η + a)) *
          ((C_Δ * C_f ^ (2 - (1 : ℝ) / (R : ℝ)) * C_F ^ ((1 : ℝ) / (2 * (R : ℝ)))) *
            X * Y * L ^ (4 * C - E_mom)) :=
          mul_le_mul_of_nonneg_right hdyad_card (by positivity)
    _ = (C_d * C_Δ * C_f ^ (2 - (1 : ℝ) / (R : ℝ)) * C_F ^ ((1 : ℝ) / (2 * (R : ℝ)))) *
          X * Y * (L ^ (η + a) * L ^ (4 * C - E_mom)) := by ring
    _ ≤ (C_d * C_Δ * C_f ^ (2 - (1 : ℝ) / (R : ℝ)) * C_F ^ ((1 : ℝ) / (2 * (R : ℝ)))) *
          X * Y * L ^ (-A) :=
          mul_le_mul_of_nonneg_left hL_exp (by positivity)

/-!
## Certified Verification of Definition 1.4(1) and Table 1 Conservative Parameter Rows
-/

/-- Definition 1.4(1) (`paper/main.tex` `(eq:adm-cons-geom)` and `(eq:adm-cons-prec)`):
a conservatively admissible parameter tuple for Theorem 1.3(RE1). -/
structure ConservativeParams where
  K : ℕ
  A₀ : ℕ
  A : ℝ
  C : ℝ
  a_min : ℝ
  a_max : ℝ
  γ_Z : ℝ
  η : ℝ
  b : ℝ
  γ_B : ℝ
  γ_M : ℝ
  E_mom : ℝ
  G : ℝ
  hK : 1 ≤ K
  hA : 0 < A
  hC : 0 ≤ C
  hbands : 0 < a_min ∧ a_min < a_max ∧ a_max < γ_Z ∧ γ_Z < 1
  hη_pos : 0 < η
  hgeom1 : η + a_max ≤ b
  hgeom2 : b < γ_B
  hgeom3 : b + η + a_max < γ_B
  hgeom4 : γ_B + a_max < 1
  hgeom5 : b + η + a_max < γ_M
  hprec1 : A + 4 * C + η + a_max ≤ E_mom
  hprec2 : E_mom < G
  hprec3 : G + a_max < (A₀ : ℝ)
  hprec4 : 2 * G + γ_M < η * (K : ℝ)

/-- Exact certification of the `Ω(N - p) = 27` (`K = 26`) slack parameter row in Table 1
(`A = 5.2, E_mom = 5.75, G = 5.8, A_0 = 7, η = 0.495, b = 0.498, γ_B = γ_M = 0.996`,
`a_i = 0.001 + i / 27000`), together with the exact dyadic-precision margin `179/3375`
and smallest geometric margin `7/6750`. -/
theorem conservative_omega27_parameters_valid :
    ∃ P : ConservativeParams,
      P.K = 26 ∧ P.A₀ = 7 ∧ P.A = 5.2 ∧ P.C = 0 ∧
      P.E_mom = 5.75 ∧ P.G = 5.8 ∧
      P.η = 0.495 ∧ P.b = 0.498 ∧ P.γ_B = 0.996 ∧ P.γ_M = 0.996 ∧
      P.a_min = 0.001 + 1 / 27000 ∧ P.a_max = 0.001 + 26 / 27000 ∧
      P.E_mom - (P.A + 4 * P.C + P.η + P.a_max) = 179 / 3375 ∧
      P.γ_B - (P.b + P.η + P.a_max) = 7 / 6750 ∧
      P.η * (P.K : ℝ) - (2 * P.G + P.γ_M) = 137 / 500 := by
  refine ⟨{
    K := 26
    A₀ := 7
    A := 5.2
    C := 0
    a_min := 0.001 + 1 / 27000
    a_max := 0.001 + 26 / 27000
    γ_Z := 0.24
    η := 0.495
    b := 0.498
    γ_B := 0.996
    γ_M := 0.996
    E_mom := 5.75
    G := 5.8
    hK := by norm_num
    hA := by norm_num
    hC := by norm_num
    hbands := by norm_num
    hη_pos := by norm_num
    hgeom1 := by norm_num
    hgeom2 := by norm_num
    hgeom3 := by norm_num
    hgeom4 := by norm_num
    hgeom5 := by norm_num
    hprec1 := by norm_num
    hprec2 := by norm_num
    hprec3 := by norm_num
    hprec4 := by norm_num
  }, ?_⟩
  norm_num

/-- At the Table 1 conservative `Ω = 27` row (`η = 0.495, G = 5.8, γ_M = 0.996`),
`K = 25` fails `η K > 2 G + γ_M` by exactly `221/1000`, so `K = 26` (`Ω = 27`) is least. -/
theorem conservative_omega25_fails_K_bound :
    (2 * (5.8 : ℝ) + 0.996) - 0.495 * 25 = 221 / 1000 := by
  norm_num

/-- Exact certification of the conservative Aquila-band row in Table 1 (`K = 36`, `Ω = 37`,
`a_i ∈ (0.10, 0.101)`, `η = 0.345`, `b = 0.447`, `γ_B = γ_M = 0.896`,
`A = 5.203`, `E_mom = 5.649`, `G = 5.650`, `A_0 = 7`). -/
theorem conservative_omega37_parameters_valid :
    ∃ P : ConservativeParams,
      P.K = 36 ∧ P.A₀ = 7 ∧ P.A = 5.203 ∧ P.C = 0 ∧
      P.E_mom = 5.649 ∧ P.G = 5.65 ∧
      P.η = 0.345 ∧ P.b = 0.447 ∧ P.γ_B = 0.896 ∧ P.γ_M = 0.896 ∧
      P.a_min = 0.1001 ∧ P.a_max = 0.101 := by
  refine ⟨{
    K := 36
    A₀ := 7
    A := 5.203
    C := 0
    a_min := 0.1001
    a_max := 0.101
    γ_Z := 0.24
    η := 0.345
    b := 0.447
    γ_B := 0.896
    γ_M := 0.896
    E_mom := 5.649
    G := 5.65
    hK := by norm_num
    hA := by norm_num
    hC := by norm_num
    hbands := by norm_num
    hη_pos := by norm_num
    hgeom1 := by norm_num
    hgeom2 := by norm_num
    hgeom3 := by norm_num
    hgeom4 := by norm_num
    hgeom5 := by norm_num
    hprec1 := by norm_num
    hprec2 := by norm_num
    hprec3 := by norm_num
    hprec4 := by norm_num
  }, ?_⟩
  norm_num

end ConservativeMinorArcAssembly

/-!
## Axiom audit
-/
#print axioms ConservativeMinorArcAssembly.ordered_walk_log_budget
#print axioms ConservativeMinorArcAssembly.bonferroni_alternating_bounds
#print axioms ConservativeMinorArcAssembly.bonferroni_prod_sub_partial_le
#print axioms ConservativeMinorArcAssembly.elemSymm_le_pow_div_factorial
#print axioms ConservativeMinorArcAssembly.bonferroni_tail_exp_le
#print axioms ConservativeMinorArcAssembly.root_integral_error_assembly
#print axioms ConservativeMinorArcAssembly.unlisted_prime_telescope_exact
#print axioms ConservativeMinorArcAssembly.unlisted_prime_telescope_le_one
#print axioms ConservativeMinorArcAssembly.listed_prime_run_count_exact
#print axioms ConservativeMinorArcAssembly.memory_tail_conservative_le
#print axioms ConservativeMinorArcAssembly.dyadic_powers_card_le
#print axioms ConservativeMinorArcAssembly.conservative_spectral_pairing_dyad_sum
#print axioms ConservativeMinorArcAssembly.conservative_omega27_parameters_valid
#print axioms ConservativeMinorArcAssembly.conservative_omega25_fails_K_bound
#print axioms ConservativeMinorArcAssembly.conservative_omega37_parameters_valid
