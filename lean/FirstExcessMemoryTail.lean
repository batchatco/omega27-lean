import HighRankRowBound

/-!
# First-Excess Memory Tail Bound (`hEmem`) for Proposition 4.4

This module bounds the exact first-excess memory truncation term
`∑ γ ∈ D.allClosedWalks R, D.pureGeomWalkWeight R p3 γ * firstExcessMatrixElement ... cap`
appearing in `operator_MR_ref_eq_rank_split_add_firstExcess` (and `operator_MR_ref_eq_capped_add_firstExcess`).

## Strategy (Two-Weight Exponential-Moment / Markov Recursion)

Rather than expanding the uncapped suffix into per-prime histories and invoking a separate
global walk count, we bound the recursive operators `applyGlobalG` and `applyGlobalO` directly
with a two-regime exponential memory weight:
1. **After the first excess (`globalChainFrom`, uncapped memory):**
   Let `r₀ := 1 + 1 / (2 * R)` and `w(k) := v₀ * r₀ ^ k ∈ [v₀, e * v₀]` for `0 ≤ k ≤ 2 * R`,
   where `v₀ ≥ 1` satisfies the Schur condition `|1 - η_j| |ϑ⁻¹|² + |η_j| |ϑ⁻¹| / v₀ ≤ 1`.
   Since the Schur LHS is decreasing in `v`, every `v ≥ v₀` automatically satisfies it, giving
   the uncapped `G`-step bound `B_{G,full} = exp(e * v₀ * η_max * |ϑ⁻¹| * S_tot)`.
   At each uncapped `O`-step, the polynomial return factor `(1 + |mem|)^K` is absorbed into the
   step increase `w(k+1) / w(k) = 1 + 1/(2R)` via
   `(1 + m)^K * (1 + 1/(2R))^{-m} ≤ 2 * (4 * K * R)^K`,
   yielding `B_{O,full} = K_geom_row * (1 + e * v₀)^K * max(1, S_band + V_min⁻¹)^K * 2 * (4 K R)^K`.
2. **At the first excess (`mem.card > cap`) and before (`keep cap`):**
   Fix any decay base `β > 1` (e.g. `β = 2`) and set `v_big := β * e * v₀`.
   Whenever `mem.card > cap`, every `w(k) ≤ e * v₀ = v_big / β` satisfies
   `w(k)^|mem| ≤ β^{-(cap + 1)} * v_big^|mem|`.
   Before the first excess, `mem.card ≤ cap`, so propagating `v_big^|mem|` backwards to `∅`
   (where `v_big^0 = 1`) yields the explicit tail bound:
   `|∑ γ, weight γ * firstExcessMatrixElement ... cap| ≤ 4R * β^{-(cap+1)} * B_init * B_{G,big}^{2R+1} * B_{O,mem}^{2R}`.

At the manuscript's `K = 26` (`Ω = 27`) parameters (`η = 0.495`, `b = 0.498`, `γ_M = 0.996`,
`A₀ = 7`, `E_mom = 5.75`), `β^{-(cap+1)} = exp(-(log 2) * L^{0.996})` overwhelms
`B_init * B_{G,big}^{2R+1} * B_{O,mem}^{2R} * L^{2R * 5.75} = exp(O(L^{0.498} log L))`
with a full `L^{0.498}` exponent margin (and similarly at `K = 8`, `Ω = 9`).
-/

namespace Goldbach.ReturnMomentHistory
namespace FirstExcess

open Finset
open scoped BigOperators
open Goldbach.ReturnMomentHistory
open Goldbach.ReturnMomentHistory.MemoryCap
open Goldbach.ReturnMomentHistory.HighRank
open ReflectedOperatorWalkMoment

noncomputable section

/-! ## Section 1: Elementary Real Exponential & Absorption Inequalities -/

/-- For `x ∈ [0, 1/4]`, `exp x ≤ 1 + 2 * x`. -/
lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) :
    Real.exp x ≤ 1 + 2 * x := by
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; linarith
  have hbd := Real.exp_bound (x := x) (n := 2) hx1 (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ)) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hbd
  have hle := (abs_sub_le_iff.mp hbd).1
  have hnum : (|x| ^ 2 * ((2 + 1 : ℕ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ))) = (3 / 4 : ℝ) * x ^ 2 := by
    rw [abs_of_nonneg hx0]; norm_num; ring
  rw [hnum] at hle
  nlinarith

/-- For `1 ≤ R` and `k ≤ 2 * R`, `(1 + 1 / (2 * R)) ^ k ≤ exp 1`. -/
lemma one_add_div_two_mul_pow_le_exp_one {R k : ℕ} (hR : 1 ≤ R) (hk : k ≤ 2 * R) :
    (1 + (1 : ℝ) / (2 * (R : ℝ))) ^ k ≤ Real.exp 1 := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hR
  have hstep : 1 + (1 : ℝ) / (2 * (R : ℝ)) ≤ Real.exp ((1 : ℝ) / (2 * (R : ℝ))) := by
    linarith [Real.add_one_le_exp ((1 : ℝ) / (2 * (R : ℝ)))]
  have hnn : (0 : ℝ) ≤ 1 + (1 : ℝ) / (2 * (R : ℝ)) := by positivity
  calc
    (1 + (1 : ℝ) / (2 * (R : ℝ))) ^ k
        ≤ (Real.exp ((1 : ℝ) / (2 * (R : ℝ)))) ^ k := pow_le_pow_left₀ hnn hstep k
    _ = Real.exp ((k : ℝ) * ((1 : ℝ) / (2 * (R : ℝ)))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hk' : (k : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hk
          rw [mul_one_div, div_le_one (by linarith)]
          exact hk'

/-- Polynomial-vs-exponential absorption across `2 * R` steps:
for all `K, m : ℕ` and `R ≥ 1`,
`(1 + m)^K * ((1 + 1 / (2 * R)) ^ m)⁻¹ ≤ 2 * (4 * K * R)^K`. -/
theorem one_add_pow_mul_inv_pow_le (K m : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    (1 + (m : ℝ)) ^ K * ((1 + (1 : ℝ) / (2 * (R : ℝ))) ^ m)⁻¹ ≤
      2 * (4 * (K : ℝ) * (R : ℝ)) ^ K := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hR
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hr_ge1 : (1 : ℝ) ≤ 1 + (1 : ℝ) / (2 * (R : ℝ)) := by
    have : (0 : ℝ) ≤ 1 / (2 * (R : ℝ)) := by positivity
    linarith
  by_cases hK : K = 0
  · subst hK
    simp only [pow_zero, one_mul, mul_one]
    have hpow_ge1 : (1 : ℝ) ≤ (1 + (1 : ℝ) / (2 * (R : ℝ))) ^ m := one_le_pow₀ hr_ge1
    have hinv_le1 : ((1 + (1 : ℝ) / (2 * (R : ℝ))) ^ m)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ hpow_ge1
    linarith
  · have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    let α : ℝ := 1 / (4 * (R : ℝ))
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_le4 : α ≤ 1 / 4 := by
      dsimp [α]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hexp_le : Real.exp α ≤ 1 + (1 : ℝ) / (2 * (R : ℝ)) := by
      have h1 := exp_le_one_add_two_mul (le_of_lt hα_pos) hα_le4
      have h2 : 1 + 2 * α = 1 + (1 : ℝ) / (2 * (R : ℝ)) := by dsimp [α]; field_simp; ring
      linarith
    have hexp_le2 : Real.exp α ≤ 2 := by
      have h1 : (1 : ℝ) / (2 * (R : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hinv_le : ((1 + (1 : ℝ) / (2 * (R : ℝ))) ^ m)⁻¹ ≤ Real.exp (-(α * (m : ℝ))) := by
      have h1 : (Real.exp α) ^ m ≤ (1 + (1 : ℝ) / (2 * (R : ℝ))) ^ m :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos α)) hexp_le m
      rw [← Real.exp_nat_mul] at h1
      have h2 := inv_anti₀ (Real.exp_pos _) h1
      rw [← Real.exp_neg] at h2
      simpa [mul_comm] using h2
    have hlin : 1 + (m : ℝ) ≤ ((K : ℝ) / α) * Real.exp ((α / (K : ℝ)) * (1 + (m : ℝ))) := by
      have hu := Real.add_one_le_exp ((α / (K : ℝ)) * (1 + (m : ℝ)))
      have hu' : (α / (K : ℝ)) * (1 + (m : ℝ)) ≤ Real.exp ((α / (K : ℝ)) * (1 + (m : ℝ))) := by
        linarith
      have hKα_pos : 0 < (K : ℝ) / α := by positivity
      have hmul := mul_le_mul_of_nonneg_left hu' (le_of_lt hKα_pos)
      have hcancel : ((K : ℝ) / α) * ((α / (K : ℝ)) * (1 + (m : ℝ))) = 1 + (m : ℝ) := by
        field_simp
      linarith
    have hpow : (1 + (m : ℝ)) ^ K ≤
        Real.exp α * (4 * (K : ℝ) * (R : ℝ)) ^ K * Real.exp (α * (m : ℝ)) := by
      have h1 : (1 + (m : ℝ)) ^ K ≤
          (((K : ℝ) / α) * Real.exp ((α / (K : ℝ)) * (1 + (m : ℝ)))) ^ K :=
        pow_le_pow_left₀ (by positivity) hlin K
      rw [mul_pow, ← Real.exp_nat_mul] at h1
      have harg : (K : ℝ) * ((α / (K : ℝ)) * (1 + (m : ℝ))) = α + α * (m : ℝ) := by
        field_simp
      have hKa : (K : ℝ) / α = 4 * (K : ℝ) * (R : ℝ) := by dsimp [α]; field_simp
      rw [harg, Real.exp_add, hKa] at h1
      linarith
    calc
      (1 + (m : ℝ)) ^ K * ((1 + (1 : ℝ) / (2 * (R : ℝ))) ^ m)⁻¹
          ≤ (Real.exp α * (4 * (K : ℝ) * (R : ℝ)) ^ K * Real.exp (α * (m : ℝ))) *
              Real.exp (-(α * (m : ℝ))) :=
            mul_le_mul hpow hinv_le (by positivity) (by positivity)
      _ = Real.exp α * (4 * (K : ℝ) * (R : ℝ)) ^ K *
            (Real.exp (α * (m : ℝ)) * Real.exp (-(α * (m : ℝ)))) := by ring
      _ = Real.exp α * (4 * (K : ℝ) * (R : ℝ)) ^ K := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ 2 * (4 * (K : ℝ) * (R : ℝ)) ^ K :=
            mul_le_mul_of_nonneg_right hexp_le2 (by positivity)

/-- Subset-product sum is bounded by the exponential of the linear sum. -/
lemma sum_powerset_prod_le_exp {P : Type*} [DecidableEq P]
    (s : Finset P) (g : P → ℝ) (hg : ∀ p ∈ s, 0 ≤ g p) :
    (∑ app ∈ s.powerset, ∏ p ∈ app, g p) ≤ Real.exp (∑ p ∈ s, g p) := by
  have h1 : (∑ app ∈ s.powerset, ∏ p ∈ app, g p) = ∏ p ∈ s, (1 + g p) := by
    rw [Finset.prod_one_add]
  rw [h1, Real.exp_sum]
  exact Finset.prod_le_prod (fun p hp => by linarith [hg p hp]) (fun p _ => by
    linarith [Real.add_one_le_exp (g p)])

/-! ## Section 2: Nonnegative Majorant Operators `applyGlobalGAbs` & `applyGlobalOAbs` -/

/-- Nonnegative majorant of `applyGlobalG` on real payoffs (with the ordered-append factorial
already cancelled against the `app.card!` bijections `Fin app.card ≃ ↥app`). -/
def applyGlobalGAbs {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (z_j : (p : P) → Line p) (η_j : ℝ) (V : P → ℝˣ) (ν : P → ℝ) (ϑ : ℝˣ)
    (cont : Finset (Sigma Line) → Finset P → ℝ)
    (mem : Finset (Sigma Line)) (used : Finset P) : ℝ :=
  let matchSet := mem.filter (fun x => x.2 = z_j x.1)
  let freeSet := Finset.univ \ used
  ∑ rm ∈ matchSet.powerset,
    ((|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) ^ rm.card *
      (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (matchSet \ rm).card) *
    ∑ app ∈ freeSet.powerset,
      (∏ p ∈ app, (|η_j| * |(V p : ℝ)| * |ν p| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) *
        cont ((mem \ rm) ∪ app.biUnion (fun p => {⟨p, z_j p⟩})) (used ∪ app)

/-- Nonnegative majorant of `applyGlobalO` on real payoffs. -/
def applyGlobalOAbs {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (L L' : Finset P) (z_j z_j' : (p : P) → Line p)
    (V : P → ℝˣ) (ν : P → ℝ) (ϑ : ℝˣ)
    (cont : Finset (Sigma Line) → Finset P → ℝ)
    (mem : Finset (Sigma Line)) (used : Finset P) : ℝ :=
  if ∀ p ∈ L ∩ L', z_j p = z_j' p then
    let hs := (mem.filter (fun x => x.2 = z_j x.1)).card
    ∑ dep ∈ (L \ L').powerset,
      let mem1 := mem ∪ dep.biUnion (fun p => {⟨p, z_j p⟩})
      ∑ ret ∈ (L' \ L).powerset,
        if (∀ p ∈ ret, (⟨p, z_j' p⟩ : Sigma Line) ∈ mem) ∧
           (∀ p ∈ (L' \ L) \ ret, p ∉ used) then
          let mem2 := mem1 \ ret.biUnion (fun p => {⟨p, z_j' p⟩})
          let ht := (mem2.filter (fun x => x.2 = z_j' x.1)).card
          |(ϑ : ℝ)| ^ (hs + ht) *
            (∏ p ∈ ret, |(((V p)⁻¹ : ℝˣ) : ℝ)|) *
            (∏ p ∈ (L' \ L) \ ret, |ν p|) *
            cont mem2 (used ∪ ((L' \ L) \ ret))
        else 0
  else 0

lemma applyGlobalGAbs_nonneg {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (z_j : (p : P) → Line p) (η_j : ℝ) (V : P → ℝˣ) (ν : P → ℝ) (ϑ : ℝˣ)
    {cont : Finset (Sigma Line) → Finset P → ℝ}
    (hcont : ∀ mem used, 0 ≤ cont mem used)
    (mem : Finset (Sigma Line)) (used : Finset P) :
    0 ≤ applyGlobalGAbs z_j η_j V ν ϑ cont mem used := by
  unfold applyGlobalGAbs
  refine Finset.sum_nonneg (fun rm _ => mul_nonneg (by positivity) ?_)
  refine Finset.sum_nonneg (fun app _ => mul_nonneg ?_ (hcont _ _))
  exact Finset.prod_nonneg (fun _ _ => by positivity)

lemma applyGlobalGAbs_mono {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (z_j : (p : P) → Line p) (η_j : ℝ) (V : P → ℝˣ) (ν : P → ℝ) (ϑ : ℝˣ)
    {f g : Finset (Sigma Line) → Finset P → ℝ}
    (hle : ∀ mem used, f mem used ≤ g mem used)
    (mem : Finset (Sigma Line)) (used : Finset P) :
    applyGlobalGAbs z_j η_j V ν ϑ f mem used ≤
      applyGlobalGAbs z_j η_j V ν ϑ g mem used := by
  unfold applyGlobalGAbs
  refine Finset.sum_le_sum (fun rm _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine Finset.sum_le_sum (fun app _ => mul_le_mul_of_nonneg_left (hle _ _) ?_)
  exact Finset.prod_nonneg (fun _ _ => by positivity)

lemma applyGlobalGAbs_sum {P ι : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (z_j : (p : P) → Line p) (η_j : ℝ) (V : P → ℝˣ) (ν : P → ℝ) (ϑ : ℝˣ)
    (s : Finset ι) (f : ι → Finset (Sigma Line) → Finset P → ℝ)
    (mem : Finset (Sigma Line)) (used : Finset P) :
    applyGlobalGAbs z_j η_j V ν ϑ (fun m u => ∑ i ∈ s, f i m u) mem used =
      ∑ i ∈ s, applyGlobalGAbs z_j η_j V ν ϑ (f i) mem used := by
  unfold applyGlobalGAbs
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun rm _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun app _ => ?_)
  rw [← Finset.mul_sum]

lemma applyGlobalOAbs_nonneg {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (L L' : Finset P) (z_j z_j' : (p : P) → Line p)
    (V : P → ℝˣ) (ν : P → ℝ) (ϑ : ℝˣ)
    {cont : Finset (Sigma Line) → Finset P → ℝ}
    (hcont : ∀ mem used, 0 ≤ cont mem used)
    (mem : Finset (Sigma Line)) (used : Finset P) :
    0 ≤ applyGlobalOAbs L L' z_j z_j' V ν ϑ cont mem used := by
  unfold applyGlobalOAbs
  split_ifs
  · refine Finset.sum_nonneg (fun dep _ => Finset.sum_nonneg (fun ret _ => ?_))
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _)
        (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
        (Finset.prod_nonneg (fun _ _ => abs_nonneg _))) (hcont _ _)
    · exact le_rfl
  · exact le_rfl

lemma applyGlobalOAbs_mono {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (L L' : Finset P) (z_j z_j' : (p : P) → Line p)
    (V : P → ℝˣ) (ν : P → ℝ) (ϑ : ℝˣ)
    {f g : Finset (Sigma Line) → Finset P → ℝ}
    (hle : ∀ mem used, f mem used ≤ g mem used)
    (mem : Finset (Sigma Line)) (used : Finset P) :
    applyGlobalOAbs L L' z_j z_j' V ν ϑ f mem used ≤
      applyGlobalOAbs L L' z_j z_j' V ν ϑ g mem used := by
  unfold applyGlobalOAbs
  split_ifs
  · refine Finset.sum_le_sum (fun dep _ => Finset.sum_le_sum (fun ret _ => ?_))
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hle _ _)
        (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _)
          (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
          (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
    · exact le_rfl
  · exact le_rfl

lemma applyGlobalOAbs_sum {P ι : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (L L' : Finset P) (z_j z_j' : (p : P) → Line p)
    (V : P → ℝˣ) (ν : P → ℝ) (ϑ : ℝˣ)
    (s : Finset ι) (f : ι → Finset (Sigma Line) → Finset P → ℝ)
    (mem : Finset (Sigma Line)) (used : Finset P) :
    applyGlobalOAbs L L' z_j z_j' V ν ϑ (fun m u => ∑ i ∈ s, f i m u) mem used =
      ∑ i ∈ s, applyGlobalOAbs L L' z_j z_j' V ν ϑ (f i) mem used := by
  unfold applyGlobalOAbs
  split_ifs with hline
  · symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun dep _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ret _ => ?_)
    split_ifs
    · rw [← Finset.mul_sum]
    · simp
  · simp

/-- Triangle inequality for `applyGlobalG`: exact factorial cancellation over `Fin app.card ≃ ↥app`. -/
lemma abs_applyGlobalG_le {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (z_j : (p : P) → Line p) (η_j : ℝ) (V : P → ℝˣ) (ν : P → ℝ) (ϑ : ℝˣ)
    {f : Finset (Sigma Line) → Finset P → ℝ}
    {g : Finset (Sigma Line) → Finset P → ℝ}
    (hle : ∀ mem used, |f mem used| ≤ g mem used)
    (mem : Finset (Sigma Line)) (used : Finset P) :
    |applyGlobalG z_j η_j V ν ϑ f mem used| ≤
      applyGlobalGAbs z_j η_j V ν ϑ g mem used := by
  unfold applyGlobalG applyGlobalGAbs
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun rm _ => ?_))
  rw [abs_mul]
  have hrm_abs :
      |(-η_j * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ rm.card *
          ((1 - η_j) * ((ϑ⁻¹ : ℝˣ) : ℝ) ^ 2) ^
            ((mem.filter (fun x => x.2 = z_j x.1)) \ rm).card| =
      (|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) ^ rm.card *
        (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^
          ((mem.filter (fun x => x.2 = z_j x.1)) \ rm).card := by
    simp only [abs_mul, abs_pow, abs_neg]
  rw [hrm_abs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun app _ => ?_))
  rw [abs_mul]
  have hord_eq :
      ((app.card.factorial : ℝ)⁻¹ *
        ∑ order : Fin app.card ≃ ↥app,
          ∏ i : Fin app.card,
            (-η_j * (V (order i : P) : ℝ) * ν (order i : P) * ((ϑ⁻¹ : ℝˣ) : ℝ))) =
      ∏ p ∈ app, (-η_j * (V p : ℝ) * ν p * ((ϑ⁻¹ : ℝˣ) : ℝ)) := by
    have hconst : ∀ order : Fin app.card ≃ ↥app,
        (∏ i : Fin app.card,
          (-η_j * (V (order i : P) : ℝ) * ν (order i : P) * ((ϑ⁻¹ : ℝˣ) : ℝ))) =
        ∏ p ∈ app, (-η_j * (V p : ℝ) * ν p * ((ϑ⁻¹ : ℝˣ) : ℝ)) := by
      intro order
      rw [Fintype.prod_equiv order
        (fun i => -η_j * (V (order i : P) : ℝ) * ν (order i : P) * ((ϑ⁻¹ : ℝˣ) : ℝ))
        (fun x : ↥app => -η_j * (V (x : P) : ℝ) * ν (x : P) * ((ϑ⁻¹ : ℝˣ) : ℝ))
        (fun _ => rfl)]
      exact Finset.prod_coe_sort app (fun p : P => -η_j * (V p : ℝ) * ν p * ((ϑ⁻¹ : ℝˣ) : ℝ))
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card (Fin app.card ≃ ↥app) = app.card.factorial := by
      let e : ↥app ≃ Fin app.card := Fintype.equivFinOfCardEq (by simp)
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin app.card)) e)]
      simp [Fintype.card_perm]
    rw [hcard]
    have hne : (app.card.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne]
    refine Finset.prod_congr rfl (fun p _ => by ring)
  rw [hord_eq, Finset.abs_prod]
  have hprod_eq :
      (∏ p ∈ app, |-η_j * (V p : ℝ) * ν p * ((ϑ⁻¹ : ℝˣ) : ℝ)|) =
      ∏ p ∈ app, (|η_j| * |(V p : ℝ)| * |ν p| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) := by
    refine Finset.prod_congr rfl (fun p _ => ?_)
    simp only [abs_mul, abs_neg]
  rw [hprod_eq]
  exact mul_le_mul_of_nonneg_left (hle _ _) (Finset.prod_nonneg (fun _ _ => by positivity))

/-- Triangle inequality for `applyGlobalO`. -/
lemma abs_applyGlobalO_le {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (L L' : Finset P) (z_j z_j' : (p : P) → Line p)
    (V : P → ℝˣ) (ν : P → ℝ) (ϑ : ℝˣ)
    {f : Finset (Sigma Line) → Finset P → ℝ}
    {g : Finset (Sigma Line) → Finset P → ℝ}
    (hle : ∀ mem used, |f mem used| ≤ g mem used)
    (mem : Finset (Sigma Line)) (used : Finset P) :
    |applyGlobalO L L' z_j z_j' V ν ϑ f mem used| ≤
      applyGlobalOAbs L L' z_j z_j' V ν ϑ g mem used := by
  unfold applyGlobalO applyGlobalOAbs
  split_ifs
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun dep _ => ?_))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ret _ => ?_))
    split_ifs
    · simp only [abs_mul, abs_pow, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_left (hle _ _)
        (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _)
          (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
          (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
    · simp
  · simp

/-! ## Section 3: Uncapped `G` Step Bound and Unified `O`+Edge Step Bounds -/

/-- **Uncapped `G`-step bound:** works for ANY memory set `mem` and ANY exponential weight `v ≥ v₀`,
because the Schur LHS `|1 - η_j| |ϑ⁻¹|² + |η_j| |ϑ⁻¹| / v` is monotone decreasing in `v`. -/
theorem applyGlobalGAbs_exp_bound {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (z_j : (p : P) → Line p) (η_j : ℝ) (V : P → ℝˣ) (ν : P → ℝ) (ϑ : ℝˣ)
    {v₀ v η_max S_tot C : ℝ}
    (hv₀ : 1 ≤ v₀) (hv : v₀ ≤ v) (hη_le : |η_j| ≤ η_max)
    (hStot : ∑ p : P, |(V p : ℝ)| * |ν p| ≤ S_tot)
    (hschur : |1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2 + |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀ ≤ 1)
    (hC_nn : 0 ≤ C)
    {cont : Finset (Sigma Line) → Finset P → ℝ}
    (hcont : ∀ mem' used', cont mem' used' ≤ C * v ^ mem'.card)
    (mem : Finset (Sigma Line)) (used : Finset P) :
    applyGlobalGAbs z_j η_j V ν ϑ cont mem used ≤
      C * Real.exp (v * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) * v ^ mem.card := by
  have hv_ge1 : 1 ≤ v := le_trans hv₀ hv
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv_ge1
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le zero_lt_one hv₀
  have hschur_v : |1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2 + |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v ≤ 1 := by
    have hdiv : |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v ≤ |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀ :=
      div_le_div_of_nonneg_left (by positivity) hv₀_pos hv
    linarith
  let matchSet := mem.filter (fun x => x.2 = z_j x.1)
  let freeSet := Finset.univ \ used
  -- Step 1: Apply `hcont` and bound `v ^ ((mem \ rm) ∪ app_toks).card`
  have hstep1 :
      applyGlobalGAbs z_j η_j V ν ϑ cont mem used ≤
      C * v ^ mem.card *
        (∑ rm ∈ matchSet.powerset,
          (|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v) ^ rm.card *
            (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (matchSet \ rm).card) *
        (∑ app ∈ freeSet.powerset,
          ∏ p ∈ app, (v * |η_j| * |(V p : ℝ)| * |ν p| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) := by
    unfold applyGlobalGAbs
    calc
      _ ≤ ∑ rm ∈ matchSet.powerset,
            ((|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) ^ rm.card *
              (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (matchSet \ rm).card) *
            ∑ app ∈ freeSet.powerset,
              (∏ p ∈ app, (|η_j| * |(V p : ℝ)| * |ν p| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) *
                (C * (v ^ mem.card * (v⁻¹) ^ rm.card * v ^ app.card)) := by
            refine Finset.sum_le_sum (fun rm hrm => mul_le_mul_of_nonneg_left ?_ (by positivity))
            have hrm_sub : rm ⊆ mem :=
              (Finset.mem_powerset.mp hrm).trans (Finset.filter_subset _ _)
            have hrm_le : rm.card ≤ mem.card := Finset.card_le_card hrm_sub
            refine Finset.sum_le_sum (fun app _ =>
              mul_le_mul_of_nonneg_left ((hcont _ _).trans ?_)
                (Finset.prod_nonneg (fun _ _ => by positivity)))
            refine mul_le_mul_of_nonneg_left ?_ hC_nn
            have hcard_le :
                ((mem \ rm) ∪ app.biUnion (fun p => ({⟨p, z_j p⟩} : Finset (Sigma Line)))).card ≤
                mem.card - rm.card + app.card := by
              calc
                ((mem \ rm) ∪ app.biUnion (fun p => ({⟨p, z_j p⟩} : Finset (Sigma Line)))).card
                    ≤ (mem \ rm).card + (app.biUnion (fun p => ({⟨p, z_j p⟩} : Finset (Sigma Line)))).card :=
                      Finset.card_union_le _ _
                _ ≤ (mem.card - rm.card) + app.card := by
                      rw [Finset.card_sdiff_of_subset hrm_sub]
                      refine Nat.add_le_add_left ?_ _
                      calc
                        (app.biUnion (fun p => ({⟨p, z_j p⟩} : Finset (Sigma Line)))).card
                            ≤ ∑ _p ∈ app, 1 := Finset.card_biUnion_le.trans (by simp)
                        _ = app.card := by simp
            calc
              v ^ ((mem \ rm) ∪ app.biUnion (fun p => {⟨p, z_j p⟩})).card
                  ≤ v ^ (mem.card - rm.card + app.card) := pow_le_pow_right₀ hv_ge1 hcard_le
              _ = v ^ mem.card * (v⁻¹) ^ rm.card * v ^ app.card := by
                    rw [pow_add, inv_pow]
                    congr 1
                    have h1 : v ^ mem.card = v ^ (mem.card - rm.card) * v ^ rm.card := by
                      rw [← pow_add, Nat.sub_add_cancel hrm_le]
                    rw [h1]
                    have hne : v ^ rm.card ≠ 0 := pow_ne_zero _ (ne_of_gt hv_pos)
                    field_simp [hne]
      _ = C * v ^ mem.card *
            (∑ rm ∈ matchSet.powerset,
              (|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v) ^ rm.card *
                (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (matchSet \ rm).card) *
            (∑ app ∈ freeSet.powerset,
              ∏ p ∈ app, (v * |η_j| * |(V p : ℝ)| * |ν p| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) := by
            conv_rhs => rw [Finset.mul_sum (s := matchSet.powerset), Finset.sum_mul]
            refine Finset.sum_congr rfl (fun rm _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun app _ => ?_)
            have hprod_v :
                v ^ app.card * (∏ p ∈ app, (|η_j| * |(V p : ℝ)| * |ν p| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) =
                ∏ p ∈ app, (v * |η_j| * |(V p : ℝ)| * |ν p| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) := by
              have hv_card : v ^ app.card = ∏ _p ∈ app, v := by simp
              rw [hv_card, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl (fun p _ => by ring)
            rw [← hprod_v, div_eq_mul_inv, mul_pow]
            ring
  -- Step 2: Schur binomial bound `≤ 1` on `rm` sum
  have hrm_le :
      (∑ rm ∈ matchSet.powerset,
        (|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v) ^ rm.card *
          (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (matchSet \ rm).card) ≤ 1 := by
    have h := sum_powerset_binomial_le_one matchSet (by positivity) (by positivity)
      (by linarith : |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v + |1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2 ≤ 1)
    exact h
  -- Step 3: Exponential bound on `app` sum
  have happ_le :
      (∑ app ∈ freeSet.powerset,
        ∏ p ∈ app, (v * |η_j| * |(V p : ℝ)| * |ν p| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) ≤
      Real.exp (v * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) := by
    refine (sum_powerset_prod_le_exp freeSet _ (fun _ _ => by positivity)).trans ?_
    apply Real.exp_le_exp.mpr
    calc
      ∑ p ∈ freeSet, (v * |η_j| * |(V p : ℝ)| * |ν p| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)
          ≤ ∑ p : P, (v * |η_j| * |(V p : ℝ)| * |ν p| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
      _ = (v * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) * ∑ p : P, |(V p : ℝ)| * |ν p| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun p _ => by ring)
      _ ≤ (v * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)|) * S_tot := by
            have h1 : v * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ≤ v * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| := by
              have : v * |η_j| ≤ v * η_max := mul_le_mul_of_nonneg_left hη_le (le_of_lt hv_pos)
              exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
            exact mul_le_mul h1 hStot
              (Finset.sum_nonneg (fun _ _ => by positivity))
              (by have : 0 ≤ η_max := le_trans (abs_nonneg _) hη_le; positivity)
  calc
    applyGlobalGAbs z_j η_j V ν ϑ cont mem used
        ≤ C * v ^ mem.card * 1 * Real.exp (v * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) := by
          refine hstep1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrm_le (by positivity))
            happ_le (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity)))
            (by positivity))
    _ = C * Real.exp (v * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) * v ^ mem.card := by ring

section DyadFirstExcess

variable {K J : ℕ} (D : DyadOperatorData K J)

/-- Clean band-wise `Fintype.prod_sum` bound for uncapped/capped global `O`-steps:
sum over `a ∈ validA` and `ret ⊆ entSet(a) ∩ memPrimes`. -/
private lemma stepGlobalOAbs_band_sum_bound (ν : D.PrimeElt → ℝ)
    {V_min S_band : ℝ}
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (memPrimes : Finset D.PrimeElt) (p' : D.PrimeList) :
    let aType := ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i}
    let validA : Finset aType :=
      Finset.univ.filter (fun a => ∀ i : Fin K, ∀ j : Fin (J + 1), a i ≠ p'.1 i j)
    (∑ a ∈ validA,
      let entSet : Finset D.PrimeElt :=
        (Finset.univ : Finset (Fin K)).image (fun i =>
          (⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩ : D.PrimeElt))
      ∑ ret ∈ entSet.powerset.filter (fun ret => ∀ p ∈ ret, p ∈ memPrimes),
        (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
        (∏ p ∈ entSet \ ret, |ν p|)) ≤
    (max 1 (S_band + (memPrimes.card : ℝ) * V_min⁻¹)) ^ K := by
  intro aType validA
  let BChoice (i : Fin K) : Type :=
    Sum {q : ℕ // q ∈ D.P_band i} {p : D.PrimeElt // p ∈ memPrimes ∧ D.bandOf p = i}
  let bWt (i : Fin K) : BChoice i → ℝ := fun c =>
    match c with
    | Sum.inl q => |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|
    | Sum.inr _ => V_min⁻¹
  have hbWt_nn : ∀ i c, 0 ≤ bWt i c := by
    intro i c
    cases c with
    | inl q => exact abs_nonneg _
    | inr _ => exact inv_nonneg.mpr (le_of_lt hVmin_pos)
  have hband_le : ∀ i : Fin K,
      ∑ c : BChoice i, bWt i c ≤ max 1 (S_band + (memPrimes.card : ℝ) * V_min⁻¹) := by
    intro i
    rw [Fintype.sum_sum_type]
    have hfresh :
        (∑ q : {q : ℕ // q ∈ D.P_band i},
          |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|) ≤ S_band := by
      have heq :
          (∑ q : {q : ℕ // q ∈ D.P_band i},
            |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|) =
          ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| := by
        refine Finset.sum_bij (fun q _ => ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩)
          ?_ ?_ ?_ ?_
        · intro q _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩
        · intro q₁ _ q₂ _ h; exact Subtype.ext (congrArg (fun p : D.PrimeElt => p.1) h)
        · intro p hp; exact ⟨⟨p.1, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · intro _ _; rfl
      rw [heq]; exact hSband i
    have hret :
        (∑ _x : {p : D.PrimeElt // p ∈ memPrimes ∧ D.bandOf p = i}, V_min⁻¹) ≤
        (memPrimes.card : ℝ) * V_min⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : Fintype.card {p : D.PrimeElt // p ∈ memPrimes ∧ D.bandOf p = i} ≤ memPrimes.card := by
        calc
          Fintype.card {p : D.PrimeElt // p ∈ memPrimes ∧ D.bandOf p = i}
              = (memPrimes.filter (fun p => D.bandOf p = i)).card := by
                rw [Fintype.card_subtype]; congr 1; ext p; simp
          _ ≤ memPrimes.card := Finset.card_filter_le _ _
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (inv_nonneg.mpr (le_of_lt hVmin_pos))
    exact (add_le_add hfresh hret).trans (le_max_right _ _)
  let pairSet : Finset (aType × Finset D.PrimeElt) :=
    validA.biUnion fun a =>
      let entSet : Finset D.PrimeElt :=
        (Finset.univ : Finset (Fin K)).image (fun i =>
          (⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩ : D.PrimeElt))
      (entSet.powerset.filter (fun ret => ∀ p ∈ ret, p ∈ memPrimes)).image (fun ret => (a, ret))
  let entOf (a : aType) (i : Fin K) : D.PrimeElt :=
    ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩
  let encode (u : aType × Finset D.PrimeElt) (i : Fin K) : BChoice i :=
    if hmem : entOf u.1 i ∈ u.2 ∧ entOf u.1 i ∈ memPrimes then
      Sum.inr ⟨entOf u.1 i, hmem.2, D.bandOf_eq_of_mem (u.1 i).2⟩
    else
      Sum.inl (u.1 i)
  have hencode_inj : Set.InjOn encode (pairSet : Set (aType × Finset D.PrimeElt)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hu₁) with ⟨a₁, _, hu₁'⟩
    rcases Finset.mem_image.mp hu₁' with ⟨ret₁, hret₁, hEq₁⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hu₂) with ⟨a₂, _, hu₂'⟩
    rcases Finset.mem_image.mp hu₂' with ⟨ret₂, hret₂, hEq₂⟩
    have hsub₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hret₁).1
    have hmp₁ := (Finset.mem_filter.mp hret₁).2
    have hsub₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hret₂).1
    have hmp₂ := (Finset.mem_filter.mp hret₂).2
    subst hEq₁; subst hEq₂
    have ha_eq : a₁ = a₂ := by
      funext i
      have hi := congrFun heq i
      dsimp only [encode] at hi
      split_ifs at hi with h1 h2
      · exact Subtype.ext (congrArg (fun x : {p : D.PrimeElt // p ∈ memPrimes ∧ D.bandOf p = i} => x.1.1)
          (Sum.inr.inj hi))
      · exact Sum.inl.inj hi
    subst ha_eq
    congr 1
    ext p
    constructor <;> intro hp
    · rcases Finset.mem_image.mp (hsub₁ hp) with ⟨i, _, rfl⟩
      have h1 : entOf a₁ i ∈ ret₁ ∧ entOf a₁ i ∈ memPrimes := ⟨hp, hmp₁ _ hp⟩
      have hi := congrFun heq i
      dsimp only [encode] at hi
      rw [dif_pos h1] at hi
      split_ifs at hi with h2
      exact h2.1
    · rcases Finset.mem_image.mp (hsub₂ hp) with ⟨i, _, rfl⟩
      have h2 : entOf a₁ i ∈ ret₂ ∧ entOf a₁ i ∈ memPrimes := ⟨hp, hmp₂ _ hp⟩
      have hi := congrFun heq i
      dsimp only [encode] at hi
      rw [dif_pos h2] at hi
      split_ifs at hi with h1
      exact h1.1
  have hterm_le : ∀ u ∈ pairSet,
      let entSet : Finset D.PrimeElt := Finset.univ.image (entOf u.1)
      (∏ p ∈ u.2, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
      (∏ p ∈ entSet \ u.2, |ν p|) ≤
      ∏ i : Fin K, bWt i (encode u i) := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨a, _, hu'⟩
    rcases Finset.mem_image.mp hu' with ⟨ret, hret, rfl⟩
    have hsub : ret ⊆ Finset.univ.image (entOf a) :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hret).1
    have hmp : ∀ p ∈ ret, p ∈ memPrimes := (Finset.mem_filter.mp hret).2
    have hent_inj : Function.Injective (entOf a) := by
      intro i₁ i₂ h
      by_contra hne
      exact Finset.disjoint_left.mp (D.hP_disj hne) (a i₁).2 ((congrArg Subtype.val h) ▸ (a i₂).2)
    have hpart :
        (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
        (∏ p ∈ (Finset.univ.image (entOf a)) \ ret, |ν p|) =
        ∏ i : Fin K,
          if entOf a i ∈ ret then |(((D.V_primeUnit (entOf a i))⁻¹ : ℝˣ) : ℝ)| else |ν (entOf a i)| := by
      have hunion : Finset.univ.image (entOf a) = ret ∪ ((Finset.univ.image (entOf a)) \ ret) :=
        (Finset.union_sdiff_of_subset hsub).symm
      conv_rhs =>
        rw [← Finset.prod_image (f := fun p =>
            if p ∈ ret then |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)| else |ν p|)
          (fun i₁ _ i₂ _ h => hent_inj h), hunion,
          Finset.prod_union Finset.disjoint_sdiff]
      congr 1
      · refine Finset.prod_congr rfl (fun p hp => (if_pos hp).symm)
      · refine Finset.prod_congr rfl (fun p hp => (if_neg (Finset.mem_sdiff.mp hp).2).symm)
    change (∏ p ∈ ret, _) * (∏ p ∈ (Finset.univ.image (entOf a)) \ ret, _) ≤ _
    rw [hpart]
    refine Finset.prod_le_prod (fun i _ => by split_ifs <;> exact abs_nonneg _) (fun i _ => ?_)
    dsimp only [encode, bWt]
    by_cases hp : entOf a i ∈ ret
    · have hcond : entOf a i ∈ ret ∧ entOf a i ∈ memPrimes := ⟨hp, hmp _ hp⟩
      rw [if_pos hp, dif_pos hcond]
      have hband : D.bandOf (entOf a i) = i := D.bandOf_eq_of_mem (a i).2
      simp only [DyadOperatorData.V_primeUnit, hband, Units.val_inv_eq_inv_val,
        Units.val_mk0, abs_inv, abs_of_pos (D.hV_band_pos i)]
      exact inv_anti₀ hVmin_pos (hVmin i)
    · have hcond : ¬(entOf a i ∈ ret ∧ entOf a i ∈ memPrimes) := fun h => hp h.1
      rw [if_neg hp, dif_neg hcond]
  have hsum_eq :
      (∑ a ∈ validA,
        let entSet : Finset D.PrimeElt := Finset.univ.image (entOf a)
        ∑ ret ∈ entSet.powerset.filter (fun ret => ∀ p ∈ ret, p ∈ memPrimes),
          (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
          (∏ p ∈ entSet \ ret, |ν p|)) =
      ∑ u ∈ pairSet,
        let entSet : Finset D.PrimeElt := Finset.univ.image (entOf u.1)
        (∏ p ∈ u.2, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
        (∏ p ∈ entSet \ u.2, |ν p|) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  letI : DecidableEq (∀ i : Fin K, BChoice i) := Classical.decEq _
  calc
    _ = ∑ u ∈ pairSet,
          let entSet : Finset D.PrimeElt := Finset.univ.image (entOf u.1)
          (∏ p ∈ u.2, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
          (∏ p ∈ entSet \ u.2, |ν p|) := hsum_eq
    _ ≤ ∑ u ∈ pairSet, ∏ i : Fin K, bWt i (encode u i) := Finset.sum_le_sum hterm_le
    _ = ∑ c ∈ pairSet.image encode, ∏ i : Fin K, bWt i (c i) :=
          (Finset.sum_image (f := fun c : (∀ i : Fin K, BChoice i) => ∏ i : Fin K, bWt i (c i))
            (fun u₁ h1 u₂ h2 h => hencode_inj h1 h2 h)).symm
    _ ≤ ∑ c : (∀ i : Fin K, BChoice i), ∏ i : Fin K, bWt i (c i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun c _ _ => Finset.prod_nonneg (fun i _ => hbWt_nn i (c i)))
    _ = ∏ i : Fin K, ∑ c : BChoice i, bWt i c := (Fintype.prod_sum bWt).symm
    _ ≤ ∏ _i : Fin K, max 1 (S_band + (memPrimes.card : ℝ) * V_min⁻¹) :=
          Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun c _ => hbWt_nn i c))
            (fun i _ => hband_le i)
    _ = (max 1 (S_band + (memPrimes.card : ℝ) * V_min⁻¹)) ^ K := by simp

/-- **Unified `O_k` + geometric-edge step bound** for `applyGlobalOAbs`:
holds for ANY `mem`, ANY `w ≥ 1`, and ANY continuation bounded by `C * w ^ mem2.card`. -/
theorem stepGlobalOAbs_bound {R : ℕ} (k : Fin (2 * R)) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    {w V_min S_band K_geom_row C : ℝ}
    (hw : 1 ≤ w) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hKgeom_nn : 0 ≤ K_geom_row)
    (hKgeom_fwd : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z, p') (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc))| ≤
          K_geom_row)
    (hKgeom_adj : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) (z, p')| ≤
          K_geom_row)
    (hC_nn : 0 ≤ C)
    (cont : D.State → Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))) → Finset D.PrimeElt → ℝ)
    (hcont_nn : ∀ t mem2 used2, 0 ≤ cont t mem2 used2)
    (hcont : ∀ t mem2 used2, cont t mem2 used2 ≤ C * w ^ mem2.card)
    (s : D.State)
    (mem : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))))
    (used : Finset D.PrimeElt) :
    (∑ t : D.State,
      |edgeKernel D k s t| *
        applyGlobalOAbs (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
          D.V_primeUnit ν ϑ (cont t) mem used) ≤
    C * w ^ mem.card *
      (K_geom_row * (1 + w) ^ K * (max 1 (S_band + (mem.card : ℝ) * V_min⁻¹)) ^ K) := by
  have hw_pos : 0 < w := lt_of_lt_of_le zero_lt_one hw
  let L := stateList D s
  let memPrimes : Finset D.PrimeElt := mem.image Sigma.fst
  have hmp_card : memPrimes.card ≤ mem.card := Finset.card_image_le
  -- Step 1: Bound `applyGlobalOAbs` at a fixed `t` whose prime set is `replaceLastList D p' a_vec`
  have ho_inner : ∀ (t : D.State) (p' : D.PrimeList)
      (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
      (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      D.primesOf p' = D.primesOf s.2 →
      D.primesOf t.2 = D.primesOf (replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) →
      applyGlobalOAbs L (stateList D t) (stateLine D s) (stateLine D t)
          D.V_primeUnit ν ϑ (cont t) mem used ≤
      C * w ^ mem.card * (1 + w) ^ K *
        ∑ ret ∈ (stateList D t \ L).powerset.filter (fun ret => ∀ p ∈ ret, p ∈ memPrimes),
          (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
          (∏ p ∈ (stateList D t \ L) \ ret, |ν p|) := by
    intro t p' a_vec ha hp' ht'
    let L' := stateList D t
    have hL_dep_card : (L \ L').card ≤ K := by
      have hs_eq : stateList D (s.1, p') = L := by
        dsimp only [L]; unfold stateList; dsimp only; rw [hp']
      have ht_eq : stateList D (t.1, replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) = L' := by
        dsimp only [L']; unfold stateList; dsimp only; rw [ht']
      rw [← hs_eq, ← ht_eq]
      exact stateList_sdiff_departing D p' a_vec ha s.1 t.1
    unfold applyGlobalOAbs
    split_ifs
    · have hdep_bound : ∀ dep ∈ (L \ L').powerset,
          (∑ ret ∈ (L' \ L).powerset,
            if (∀ p ∈ ret, (⟨p, stateLine D t p⟩ : Sigma (fun p : D.PrimeElt => Option (ZMod p.1))) ∈ mem) ∧
               (∀ p ∈ (L' \ L) \ ret, p ∉ used) then
              |(ϑ : ℝ)| ^ ((mem.filter (fun x => x.2 = stateLine D s x.1)).card +
                (((mem ∪ dep.biUnion (fun p => {⟨p, stateLine D s p⟩})) \
                    ret.biUnion (fun p => {⟨p, stateLine D t p⟩})).filter
                  (fun x => x.2 = stateLine D t x.1)).card) *
                (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                (∏ p ∈ (L' \ L) \ ret, |ν p|) *
                cont t ((mem ∪ dep.biUnion (fun p => {⟨p, stateLine D s p⟩})) \
                  ret.biUnion (fun p => {⟨p, stateLine D t p⟩})) (used ∪ ((L' \ L) \ ret))
            else 0) ≤
          C * w ^ mem.card * w ^ dep.card *
            ∑ ret ∈ (L' \ L).powerset.filter (fun ret => ∀ p ∈ ret, p ∈ memPrimes),
              (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
              (∏ p ∈ (L' \ L) \ ret, |ν p|) := by
        intro dep _
        rw [Finset.mul_sum]
        calc
          _ ≤ ∑ ret ∈ (L' \ L).powerset,
                if ∀ p ∈ ret, p ∈ memPrimes then
                  C * w ^ mem.card * w ^ dep.card *
                    ((∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                      (∏ p ∈ (L' \ L) \ ret, |ν p|))
                else 0 := by
                refine Finset.sum_le_sum (fun ret _ => ?_)
                by_cases hc : (∀ p ∈ ret, (⟨p, stateLine D t p⟩ : Sigma (fun p : D.PrimeElt => Option (ZMod p.1))) ∈ mem) ∧
                    (∀ p ∈ (L' \ L) \ ret, p ∉ used)
                · have hmp : ∀ p ∈ ret, p ∈ memPrimes := fun p hp =>
                    Finset.mem_image.mpr ⟨⟨p, stateLine D t p⟩, hc.1 p hp, rfl⟩
                  rw [if_pos hc, if_pos hmp]
                  have hcard2 :
                      ((mem ∪ dep.biUnion (fun p => ({⟨p, stateLine D s p⟩} :
                          Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1)))))) \
                        ret.biUnion (fun p => ({⟨p, stateLine D t p⟩} :
                          Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1)))))).card ≤
                      mem.card + dep.card := by
                    let depToks : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))) :=
                      dep.biUnion (fun p => {⟨p, stateLine D s p⟩})
                    let retToks : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))) :=
                      ret.biUnion (fun p => {⟨p, stateLine D t p⟩})
                    calc
                      ((mem ∪ depToks) \ retToks).card
                          ≤ (mem ∪ depToks).card := Finset.card_le_card Finset.sdiff_subset
                      _ ≤ mem.card + depToks.card := Finset.card_union_le mem depToks
                      _ ≤ mem.card + dep.card := by
                            refine Nat.add_le_add_left ?_ _
                            calc
                              depToks.card ≤ ∑ _p ∈ dep, 1 := Finset.card_biUnion_le.trans (by simp)
                              _ = dep.card := by simp
                  have hcont_le :
                      cont t ((mem ∪ dep.biUnion (fun p => {⟨p, stateLine D s p⟩})) \
                        ret.biUnion (fun p => {⟨p, stateLine D t p⟩})) (used ∪ ((L' \ L) \ ret)) ≤
                      C * w ^ mem.card * w ^ dep.card := by
                    refine (hcont _ _ _).trans ?_
                    rw [mul_assoc, ← pow_add]
                    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw hcard2) hC_nn
                  have hP_nn : 0 ≤ (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                      (∏ p ∈ (L' \ L) \ ret, |ν p|) :=
                    mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
                      (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
                  have hθ_le : ∀ n : ℕ, |(ϑ : ℝ)| ^ n ≤ 1 := fun n => pow_le_one₀ (abs_nonneg _) hϑ
                  have h1 : ∀ n : ℕ, |(ϑ : ℝ)| ^ n *
                      (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                      (∏ p ∈ (L' \ L) \ ret, |ν p|) *
                      cont t ((mem ∪ dep.biUnion (fun p => {⟨p, stateLine D s p⟩})) \
                        ret.biUnion (fun p => {⟨p, stateLine D t p⟩})) (used ∪ ((L' \ L) \ ret)) ≤
                      C * w ^ mem.card * w ^ dep.card *
                        ((∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                          (∏ p ∈ (L' \ L) \ ret, |ν p|)) := by
                    intro n
                    have hA : |(ϑ : ℝ)| ^ n * ((∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                        (∏ p ∈ (L' \ L) \ ret, |ν p|)) ≤
                        1 * ((∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                          (∏ p ∈ (L' \ L) \ ret, |ν p|)) :=
                      mul_le_mul_of_nonneg_right (hθ_le n) hP_nn
                    have hB : |(ϑ : ℝ)| ^ n *
                        (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                        (∏ p ∈ (L' \ L) \ ret, |ν p|) *
                        cont t ((mem ∪ dep.biUnion (fun p => {⟨p, stateLine D s p⟩})) \
                          ret.biUnion (fun p => {⟨p, stateLine D t p⟩})) (used ∪ ((L' \ L) \ ret)) ≤
                        |(ϑ : ℝ)| ^ n *
                        (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                        (∏ p ∈ (L' \ L) \ ret, |ν p|) *
                        (C * w ^ mem.card * w ^ dep.card) :=
                      mul_le_mul_of_nonneg_left hcont_le
                        (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _)
                          (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
                          (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
                    have hC' : |(ϑ : ℝ)| ^ n *
                        ((∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                          (∏ p ∈ (L' \ L) \ ret, |ν p|)) *
                        (C * w ^ mem.card * w ^ dep.card) ≤
                        1 * ((∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                          (∏ p ∈ (L' \ L) \ ret, |ν p|)) *
                        (C * w ^ mem.card * w ^ dep.card) :=
                      mul_le_mul_of_nonneg_right hA (by positivity)
                    linarith
                  exact h1 _
                · rw [if_neg hc]
                  split_ifs
                  · exact mul_nonneg (by positivity)
                      (mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
                        (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
                  · exact le_rfl
          _ = _ := by rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum hdep_bound).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hpow_dep : ∑ dep ∈ (L \ L').powerset, w ^ dep.card = (1 + w) ^ (L \ L').card := by
        have h := Finset.prod_one_add (s := L \ L') (f := fun _ => w)
        simpa [Finset.prod_const] using h.symm
      rw [hpow_dep]
      have hpow_le : (1 + w) ^ (L \ L').card ≤ (1 + w) ^ K :=
        pow_le_pow_right₀ (by linarith) hL_dep_card
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        (Finset.sum_nonneg (fun _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
          (Finset.prod_nonneg (fun _ _ => abs_nonneg _))))
    · exact mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
          (Finset.prod_nonneg (fun _ _ => abs_nonneg _))))
  -- Step 2: Expand `|edgeKernel D k s t|` via `PermK` triangle inequality and cancel `facK²`
  let facK : ℝ := ((J + 1).factorial : ℝ) ^ K
  have hfacK_pos : 0 < facK := by
    have : 0 < ((J + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact pow_pos this K
  let innerT (t : D.State) : ℝ :=
    applyGlobalOAbs L (stateList D t) (stateLine D s) (stateLine D t)
      D.V_primeUnit ν ϑ (cont t) mem used
  have hedge_tri : ∀ t : D.State,
      |edgeKernel D k s t| ≤
      (facK⁻¹ ^ 2) * ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
        (if k.1 % 2 = 0 then
          |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)|
         else
          |D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)|) := by
    intro t
    unfold edgeKernel DyadOperatorData.symPureGeomKernel
    split_ifs
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((((J + 1).factorial : ℝ) ^ K)⁻¹) ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun σ₁ _ => Finset.abs_sum_le_sum_abs _ _))
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((((J + 1).factorial : ℝ) ^ K)⁻¹) ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_comm]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun σ₁ _ => Finset.abs_sum_le_sum_abs _ _))
  -- Step 3: Bound each fixed `(σ₁, σ₂)` sum over `t`
  have hfixed_perm : ∀ (σ₁ σ₂ : DyadOperatorData.PermK K J),
      (∑ t : D.State,
        (if k.1 % 2 = 0 then
          |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)|
         else
          |D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)|) * innerT t) ≤
      C * w ^ mem.card *
        (K_geom_row * (1 + w) ^ K * (max 1 (S_band + (mem.card : ℝ) * V_min⁻¹)) ^ K) := by
    intro σ₁ σ₂
    let p' : D.PrimeList := D.permAct σ₁ s.2
    have hp'_primes : D.primesOf p' = D.primesOf s.2 := D.primesOf_permAct σ₁ s.2
    let aType := ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i}
    let validA : Finset aType :=
      Finset.univ.filter (fun a => ∀ i : Fin K, ∀ j : Fin (J + 1), a i ≠ p'.1 i j)
    -- Reparameterize `t = (z', q_orig)` with `D.permAct σ₂ q_orig = replaceLastList D p' a`
    have hreparam :
        (∑ t : D.State,
          (if k.1 % 2 = 0 then
            |D.pureGeomKernel (s.1, p') (t.1, D.permAct σ₂ t.2)|
           else
            |D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, p')|) * innerT t) ≤
        ∑ a ∈ validA.attach,
          let q' := replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc)
          (∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
            if k.1 % 2 = 0 then |D.pureGeomKernel (s.1, p') (z', q')|
            else |D.pureGeomKernel (z', q') (s.1, p')|) *
          (C * w ^ mem.card * (1 + w) ^ K *
            ∑ ret ∈ (stateList D (s.1, q') \ L).powerset.filter (fun ret => ∀ p ∈ ret, p ∈ memPrimes),
              (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
              (∏ p ∈ (stateList D (s.1, q') \ L) \ ret, |ν p|)) := by
      classical
      let T_compat : Finset D.State :=
        Finset.univ.filter (fun t : D.State => D.EdgeCompat p' (D.permAct σ₂ t.2))
      have hfilt :
          (∑ t : D.State,
            (if k.1 % 2 = 0 then |D.pureGeomKernel (s.1, p') (t.1, D.permAct σ₂ t.2)|
             else |D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, p')|) * innerT t) =
          ∑ t ∈ T_compat,
            (if k.1 % 2 = 0 then |D.pureGeomKernel (s.1, p') (t.1, D.permAct σ₂ t.2)|
             else |D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, p')|) * innerT t := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun t _ hnt => ?_)
        have hnc : ¬D.EdgeCompat p' (D.permAct σ₂ t.2) := fun hc =>
          hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        have hzero :
            (if k.1 % 2 = 0 then |D.pureGeomKernel (s.1, p') (t.1, D.permAct σ₂ t.2)|
             else |D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, p')|) = 0 := by
          split_ifs
          · unfold DyadOperatorData.pureGeomKernel; simp [hnc]
          · unfold DyadOperatorData.pureGeomKernel
            have hnc' : ¬D.EdgeCompat (D.permAct σ₂ t.2) p' := fun h => hnc (edgeCompat_symm D h)
            simp [hnc']
        rw [hzero, zero_mul]
      rw [hfilt]
      let φ : (a : {a // a ∈ validA}) × {z : ℤ × ℤ // z ∈ D.Z_box} → D.State := fun az =>
        (az.2, D.permAct (fun i => (σ₂ i).symm)
          (replaceLastList D p' az.1.1 (fun i j => (Finset.mem_filter.mp az.1.2).2 i j.castSucc)))
      have hφ_inj : ∀ x₁ x₂, φ x₁ = φ x₂ → x₁ = x₂ := by
        intro ⟨⟨a₁, ha₁⟩, z₁⟩ ⟨⟨a₂, ha₂⟩, z₂⟩ h
        have hz : z₁ = z₂ := (Prod.mk.inj h).1
        have hq := congrArg (D.permAct σ₂) (Prod.mk.inj h).2
        have hact : ∀ q : D.PrimeList, D.permAct σ₂ (D.permAct (fun i => (σ₂ i).symm) q) = q := by
          intro q; apply Subtype.ext; funext i j; simp [DyadOperatorData.permAct]
        rw [hact, hact] at hq
        have ha_eq : a₁ = a₂ := by
          funext i
          have hi := congrFun (congrFun (congrArg Subtype.val hq) i) (Fin.last J)
          simp [replaceLastList] at hi
          exact hi
        subst hz; subst ha_eq; rfl
      have hφ_surj : ∀ t ∈ T_compat, ∃ x, φ x = t := by
        intro t ht
        have hc := (Finset.mem_filter.mp ht).2
        rcases (edgeCompat_iff_exists_replaceLast D p' (D.permAct σ₂ t.2)).mp hc with ⟨a, ha, hq⟩
        have ha_mem : a ∈ validA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        refine ⟨⟨⟨a, ha_mem⟩, t.1⟩, ?_⟩
        refine Prod.ext rfl ?_
        dsimp only [φ]
        rw [← hq]
        apply Subtype.ext; funext i j; simp [DyadOperatorData.permAct]
      have hT_eq : T_compat =
          (validA.attach.sigma (fun _ => (Finset.univ : Finset {z : ℤ × ℤ // z ∈ D.Z_box}))).image φ := by
        ext t
        simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_attach, Finset.mem_univ,
          true_and]
        constructor
        · intro ht; exact hφ_surj t ht
        · rintro ⟨⟨⟨a, ha⟩, z'⟩, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hact : D.permAct σ₂ (φ ⟨⟨a, ha⟩, z'⟩).2 =
              replaceLastList D p' a (fun i j => (Finset.mem_filter.mp ha).2 i j.castSucc) := by
            apply Subtype.ext; funext i j; simp [φ, DyadOperatorData.permAct]
          rw [hact]
          exact (edgeCompat_iff_exists_replaceLast D p' _).mpr
            ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩
      rw [hT_eq, Finset.sum_image (fun x₁ _ x₂ _ h => hφ_inj x₁ x₂ h), Finset.sum_sigma]
      refine Finset.sum_le_sum (fun a _ => ?_)
      let q' := replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun z' _ => ?_)
      have hact : D.permAct σ₂ (φ ⟨a, z'⟩).2 = q' := by
        apply Subtype.ext; funext i j; simp [φ, q', DyadOperatorData.permAct]
      have hz_eq : (φ ⟨a, z'⟩).1 = z' := rfl
      rw [hact, hz_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> exact abs_nonneg _)
      have hprimes_t : D.primesOf (φ ⟨a, z'⟩).2 = D.primesOf q' := by
        rw [← D.primesOf_permAct σ₂ (φ ⟨a, z'⟩).2, hact]
      have hst_eq : stateList D (φ ⟨a, z'⟩) = stateList D (s.1, q') := by
        unfold stateList; dsimp only; rw [hprimes_t]
      have hbd := ho_inner (φ ⟨a, z'⟩) p' a.1 (Finset.mem_filter.mp a.2).2 hp'_primes hprimes_t
      conv_rhs at hbd => rw [hst_eq]
      exact hbd
    -- Pull `∑ z', |pureGeomKernel ...| ≤ K_geom_row` out and apply `stepGlobalOAbs_band_sum_bound`
    have hpull :
        (∑ a ∈ validA.attach,
          let q' := replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc)
          (∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
            if k.1 % 2 = 0 then |D.pureGeomKernel (s.1, p') (z', q')|
            else |D.pureGeomKernel (z', q') (s.1, p')|) *
          (C * w ^ mem.card * (1 + w) ^ K *
            ∑ ret ∈ (stateList D (s.1, q') \ L).powerset.filter (fun ret => ∀ p ∈ ret, p ∈ memPrimes),
              (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
              (∏ p ∈ (stateList D (s.1, q') \ L) \ ret, |ν p|))) ≤
        C * w ^ mem.card * (K_geom_row * (1 + w) ^ K) *
          ∑ a ∈ validA,
            let entSet : Finset D.PrimeElt :=
              (Finset.univ : Finset (Fin K)).image (fun i =>
                (⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩ : D.PrimeElt))
            ∑ ret ∈ entSet.powerset.filter (fun ret => ∀ p ∈ ret, p ∈ memPrimes),
              (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
              (∏ p ∈ entSet \ ret, |ν p|) := by
      rw [← Finset.sum_attach (s := validA), Finset.mul_sum]
      refine Finset.sum_le_sum (fun a _ => ?_)
      let q' := replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc)
      have hsdiff : stateList D (s.1, q') \ L =
          (Finset.univ : Finset (Fin K)).image (fun i =>
            (⟨(a.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a.1 i).2⟩⟩ : D.PrimeElt)) := by
        have hL_eq : L = stateList D (s.1, p') := by dsimp only [L]; unfold stateList; dsimp only; rw [hp'_primes]
        rw [hL_eq]
        exact stateList_sdiff_replaceLast D p' a.1 (Finset.mem_filter.mp a.2).2 s.1 s.1
      dsimp only
      rw [hsdiff]
      have hz_le :
          (∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
            if k.1 % 2 = 0 then |D.pureGeomKernel (s.1, p') (z', q')|
            else |D.pureGeomKernel (z', q') (s.1, p')|) ≤ K_geom_row := by
        split_ifs
        · exact hKgeom_fwd s.1 p' a.1 (Finset.mem_filter.mp a.2).2
        · exact hKgeom_adj s.1 p' a.1 (Finset.mem_filter.mp a.2).2
      have hsum_nn : 0 ≤ ∑ ret ∈ ((Finset.univ : Finset (Fin K)).image (fun i =>
            (⟨(a.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a.1 i).2⟩⟩ : D.PrimeElt))).powerset.filter
              (fun ret => ∀ p ∈ ret, p ∈ memPrimes),
            (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
            (∏ p ∈ ((Finset.univ : Finset (Fin K)).image (fun i =>
              (⟨(a.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a.1 i).2⟩⟩ : D.PrimeElt))) \ ret,
              |ν p|) :=
        Finset.sum_nonneg (fun _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
          (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
      have h1 := mul_le_mul_of_nonneg_right hz_le
        (mul_nonneg (mul_nonneg (mul_nonneg hC_nn (pow_nonneg (le_of_lt hw_pos) mem.card))
          (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + w) K)) hsum_nn)
      linarith
    have hband := stepGlobalOAbs_band_sum_bound D ν hVmin_pos hVmin hSband memPrimes p'
    have hmp_le : (max 1 (S_band + (memPrimes.card : ℝ) * V_min⁻¹)) ^ K ≤
        (max 1 (S_band + (mem.card : ℝ) * V_min⁻¹)) ^ K := by
      refine pow_le_pow_left₀ (by positivity) (max_le_max_left 1 ?_) K
      have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmp_card)
        (inv_nonneg.mpr (le_of_lt hVmin_pos))
      linarith
    calc
      _ ≤ C * w ^ mem.card * (K_geom_row * (1 + w) ^ K) *
            (max 1 (S_band + (memPrimes.card : ℝ) * V_min⁻¹)) ^ K :=
          hreparam.trans (hpull.trans (mul_le_mul_of_nonneg_left hband (by positivity)))
      _ ≤ C * w ^ mem.card * (K_geom_row * (1 + w) ^ K) *
            (max 1 (S_band + (mem.card : ℝ) * V_min⁻¹)) ^ K :=
          mul_le_mul_of_nonneg_left hmp_le (by positivity)
      _ = C * w ^ mem.card *
            (K_geom_row * (1 + w) ^ K * (max 1 (S_band + (mem.card : ℝ) * V_min⁻¹)) ^ K) := by ring
  -- Step 4: Average over `(σ₁, σ₂) ∈ PermK × PermK` to cancel `facK⁻¹ ^ 2`
  have hinner_nn : ∀ t, 0 ≤ innerT t := fun t =>
    applyGlobalOAbs_nonneg _ _ _ _ _ _ _ (hcont_nn t) _ _
  have hcard_perm : (Fintype.card (DyadOperatorData.PermK K J) : ℝ) = facK := by
    simp only [DyadOperatorData.PermK, facK, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  calc
    (∑ t : D.State, |edgeKernel D k s t| * innerT t)
        ≤ ∑ t : D.State,
            ((facK⁻¹ ^ 2) * ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
              (if k.1 % 2 = 0 then
                |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)|
               else
                |D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)|)) * innerT t :=
          Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (hedge_tri t) (hinner_nn t))
    _ = (facK⁻¹ ^ 2) * ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
          ∑ t : D.State,
            (if k.1 % 2 = 0 then
              |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)|
             else
              |D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)|) * innerT t := by
          simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun σ₁ _ => ?_)
          rw [Finset.sum_comm]
    _ ≤ (facK⁻¹ ^ 2) * ∑ _σ₁ : DyadOperatorData.PermK K J, ∑ _σ₂ : DyadOperatorData.PermK K J,
          (C * w ^ mem.card *
            (K_geom_row * (1 + w) ^ K * (max 1 (S_band + (mem.card : ℝ) * V_min⁻¹)) ^ K)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun σ₁ _ => Finset.sum_le_sum (fun σ₂ _ => hfixed_perm σ₁ σ₂)))
            (by positivity)
    _ = C * w ^ mem.card *
          (K_geom_row * (1 + w) ^ K * (max 1 (S_band + (mem.card : ℝ) * V_min⁻¹)) ^ K) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_perm]
          have hne : facK ≠ 0 := ne_of_gt hfacK_pos
          field_simp [hne]

/-- **Uncapped `O_k` corollary:** absorbs `(1 + |mem|)^K` into the weight bump
`w ↦ (1 + 1 / (2 * R)) * w`. -/
lemma stepGlobalOAbs_uncapped_bound {R : ℕ} (hR : 1 ≤ R) (k : Fin (2 * R))
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    {w V_min S_band K_geom_row C : ℝ}
    (hw : 1 ≤ w) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band)
    (hKgeom_nn : 0 ≤ K_geom_row)
    (hKgeom_fwd : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z, p') (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc))| ≤
          K_geom_row)
    (hKgeom_adj : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) (z, p')| ≤
          K_geom_row)
    (hC_nn : 0 ≤ C)
    (cont : D.State → Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))) → Finset D.PrimeElt → ℝ)
    (hcont_nn : ∀ t mem2 used2, 0 ≤ cont t mem2 used2)
    (hcont : ∀ t mem2 used2, cont t mem2 used2 ≤ C * w ^ mem2.card)
    (s : D.State)
    (mem : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))))
    (used : Finset D.PrimeElt) :
    let r₀ : ℝ := 1 + (1 : ℝ) / (2 * (R : ℝ))
    (∑ t : D.State,
      |edgeKernel D k s t| *
        applyGlobalOAbs (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
          D.V_primeUnit ν ϑ (cont t) mem used) ≤
    C * (r₀ * w) ^ mem.card *
      (K_geom_row * (1 + w) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K * (2 * (4 * (K : ℝ) * (R : ℝ)) ^ K)) := by
  intro r₀
  have hbase := stepGlobalOAbs_bound D k ν ϑ hw hϑ hVmin_pos hVmin hSband
    hKgeom_nn hKgeom_fwd hKgeom_adj hC_nn cont hcont_nn hcont s mem used
  have hr₀_pos : 0 < r₀ := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hR
    dsimp [r₀]; positivity
  have hmax_le :
      max 1 (S_band + (mem.card : ℝ) * V_min⁻¹) ≤
      max 1 (S_band + V_min⁻¹) * (1 + (mem.card : ℝ)) := by
    have hm_nn : (0 : ℝ) ≤ (mem.card : ℝ) := Nat.cast_nonneg _
    have hVinv_nn : 0 ≤ V_min⁻¹ := inv_nonneg.mpr (le_of_lt hVmin_pos)
    refine max_le ?_ ?_
    · have h1 : (1 : ℝ) ≤ max 1 (S_band + V_min⁻¹) := le_max_left _ _
      nlinarith
    · have h2 : S_band + V_min⁻¹ ≤ max 1 (S_band + V_min⁻¹) := le_max_right _ _
      nlinarith
  have hpow_max :
      (max 1 (S_band + (mem.card : ℝ) * V_min⁻¹)) ^ K ≤
      (max 1 (S_band + V_min⁻¹)) ^ K * (1 + (mem.card : ℝ)) ^ K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hmax_le K
  have habs := one_add_pow_mul_inv_pow_le K mem.card hR
  have hw_eq : w ^ mem.card = (r₀ * w) ^ mem.card * (r₀ ^ mem.card)⁻¹ := by
    rw [mul_pow]
    have hne : r₀ ^ mem.card ≠ 0 := pow_ne_zero _ (ne_of_gt hr₀_pos)
    field_simp [hne]
  have hw_nn : 0 ≤ w := by linarith
  refine hbase.trans ?_
  calc
    C * w ^ mem.card * (K_geom_row * (1 + w) ^ K * (max 1 (S_band + (mem.card : ℝ) * V_min⁻¹)) ^ K)
        ≤ C * w ^ mem.card *
            (K_geom_row * (1 + w) ^ K * ((max 1 (S_band + V_min⁻¹)) ^ K * (1 + (mem.card : ℝ)) ^ K)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_max (by positivity))
            (by positivity)
    _ = C * (r₀ * w) ^ mem.card * (K_geom_row * (1 + w) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K) *
          ((1 + (mem.card : ℝ)) ^ K * (r₀ ^ mem.card)⁻¹) := by
          rw [hw_eq]; ring
    _ ≤ C * (r₀ * w) ^ mem.card * (K_geom_row * (1 + w) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K) *
          (2 * (4 * (K : ℝ) * (R : ℝ)) ^ K) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
    _ = C * (r₀ * w) ^ mem.card *
          (K_geom_row * (1 + w) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K * (2 * (4 * (K : ℝ) * (R : ℝ)) ^ K)) := by
          ring

/-! ## Section 4: Markov Upper Bounds for Full & First-Excess Chains -/

/-- Backward Markov upper bound for the uncapped full chain `globalChainFrom`. -/
def markovFullBound (R : ℕ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) :
    (rem : ℕ) → rem ≤ 2 * R → D.State →
      Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))) → Finset D.PrimeElt → ℝ
  | 0, _, s, mem, used =>
      applyGlobalGAbs (stateLine D s) (D.eta' R (Fin.last (2 * R))) D.V_primeUnit ν ϑ
        (fun mem' _ => if mem' = ∅ then 1 else 0) mem used
  | r + 1, hr, s, mem, used =>
      let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
      let k₀ : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
      applyGlobalGAbs (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ
        (fun mem1 used1 =>
          ∑ t : D.State,
            |edgeKernel D k₀ s t| *
              applyGlobalOAbs (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                D.V_primeUnit ν ϑ (markovFullBound R ν ϑ r (by omega) t) mem1 used1)
        mem used

/-- Backward Markov upper bound for the first-excess chain `firstExcessChainFrom`. -/
def markovExcessBound (R : ℕ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) (cap : ℕ) :
    (rem : ℕ) → rem ≤ 2 * R → D.State →
      Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))) → Finset D.PrimeElt → ℝ
  | 0, _, _, _, _ => 0
  | r + 1, hr, s, mem, used =>
      let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
      let k₀ : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
      applyGlobalGAbs (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ
        (fun mem1 used1 =>
          (if mem1.card ≤ cap then 0 else
            ∑ t : D.State,
              |edgeKernel D k₀ s t| *
                applyGlobalOAbs (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                  D.V_primeUnit ν ϑ (markovFullBound D R ν ϑ r (by omega) t) mem1 used1) +
          (if mem1.card ≤ cap then
            ∑ t : D.State,
              |edgeKernel D k₀ s t| *
                applyGlobalOAbs (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                  D.V_primeUnit ν ϑ
                  (fun mem2 used2 =>
                    (if mem2.card ≤ cap then 0 else markovFullBound D R ν ϑ r (by omega) t mem2 used2) +
                    (if mem2.card ≤ cap then markovExcessBound R ν ϑ cap r (by omega) t mem2 used2 else 0))
                  mem1 used1
          else 0))
        mem used

lemma markovFullBound_nonneg {R : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R) (s : D.State) (mem : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))))
      (used : Finset D.PrimeElt),
      0 ≤ markovFullBound D R ν ϑ rem hr s mem used := by
  intro rem
  induction rem with
  | zero =>
    intro hr s mem used
    dsimp only [markovFullBound]
    exact applyGlobalGAbs_nonneg _ _ _ _ _ (fun m _ => by split_ifs <;> norm_num) mem used
  | succ r ih =>
    intro hr s mem used
    dsimp only [markovFullBound]
    exact applyGlobalGAbs_nonneg _ _ _ _ _ (fun mem1 used1 =>
      Finset.sum_nonneg (fun t _ => mul_nonneg (abs_nonneg _)
        (applyGlobalOAbs_nonneg _ _ _ _ _ _ _ (ih (by omega) t) mem1 used1))) mem used

lemma markovExcessBound_nonneg {R : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) (cap : ℕ) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R) (s : D.State) (mem : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))))
      (used : Finset D.PrimeElt),
      0 ≤ markovExcessBound D R ν ϑ cap rem hr s mem used := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _; exact le_rfl
  | succ r ih =>
    intro hr s mem used
    dsimp only [markovExcessBound]
    exact applyGlobalGAbs_nonneg _ _ _ _ _ (fun mem1 used1 =>
      add_nonneg
        (by split_ifs
            · exact le_rfl
            · exact Finset.sum_nonneg (fun t _ => mul_nonneg (abs_nonneg _)
                (applyGlobalOAbs_nonneg _ _ _ _ _ _ _ (markovFullBound_nonneg D ν ϑ r (by omega) t) mem1 used1)))
        (by split_ifs
            · exact Finset.sum_nonneg (fun t _ => mul_nonneg (abs_nonneg _)
                (applyGlobalOAbs_nonneg _ _ _ _ _ _ _ (fun m2 u2 =>
                  add_nonneg
                    (by split_ifs
                        · exact le_rfl
                        · exact markovFullBound_nonneg D ν ϑ r (by omega) t m2 u2)
                    (by split_ifs
                        · exact ih (by omega) t m2 u2
                        · exact le_rfl)) mem1 used1))
            · exact le_rfl)) mem used

/-- **Uncapped Full-Chain Exponential Bound:**
for `w(k) = v₀ * (1 + 1/(2R))^k ∈ [v₀, e * v₀]`,
`markovFullBound rem s mem used ≤ w(rem)^|mem| * B_{G,full}^{rem+1} * B_{O,full}^{rem}`. -/
theorem markovFullBound_le {R : ℕ} (hR : 1 ≤ R) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    {v₀ η_max V_min S_tot S_band K_geom_row : ℝ}
    (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hη_le : ∀ j : Fin (2 * R + 1), |D.eta' R j| ≤ η_max)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band)
    (hschur : ∀ j : Fin (2 * R + 1),
      |1 - D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2 + |D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀ ≤ 1)
    (hKgeom_nn : 0 ≤ K_geom_row)
    (hKgeom_fwd : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z, p') (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc))| ≤
          K_geom_row)
    (hKgeom_adj : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) (z, p')| ≤
          K_geom_row) :
    let r₀ : ℝ := 1 + (1 : ℝ) / (2 * (R : ℝ))
    let w : ℕ → ℝ := fun k => v₀ * r₀ ^ k
    let B_G_full : ℝ := Real.exp (Real.exp 1 * v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
    let B_O_full : ℝ :=
      K_geom_row * (1 + Real.exp 1 * v₀) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K *
        (2 * (4 * (K : ℝ) * (R : ℝ)) ^ K)
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R) (s : D.State)
      (mem : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1)))) (used : Finset D.PrimeElt),
      markovFullBound D R ν ϑ rem hr s mem used ≤
        B_G_full ^ (rem + 1) * B_O_full ^ rem * w rem ^ mem.card := by
  intro r₀ w B_G_full B_O_full rem
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hR
  have hr₀_ge1 : 1 ≤ r₀ := by dsimp [r₀]; linarith [show (0 : ℝ) ≤ 1 / (2 * (R : ℝ)) by positivity]
  have hη_nn : 0 ≤ η_max := le_trans (abs_nonneg _) (hη_le ⟨0, by omega⟩)
  have hStot_nn : 0 ≤ S_tot := le_trans (Finset.sum_nonneg (fun _ _ => by positivity)) hStot
  have hw_bounds : ∀ k ≤ 2 * R, v₀ ≤ w k ∧ w k ≤ Real.exp 1 * v₀ := by
    intro k hk
    dsimp [w]
    constructor
    · have h1 : (1 : ℝ) ≤ r₀ ^ k := one_le_pow₀ hr₀_ge1
      nlinarith
    · have h2 : r₀ ^ k ≤ Real.exp 1 := one_add_div_two_mul_pow_le_exp_one hR hk
      nlinarith
  have hBG_mono : ∀ v ≤ Real.exp 1 * v₀,
      Real.exp (v * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) ≤ B_G_full := by
    intro v hv
    apply Real.exp_le_exp.mpr
    have h1 : v * η_max ≤ Real.exp 1 * v₀ * η_max := mul_le_mul_of_nonneg_right hv hη_nn
    have h2 : v * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| ≤ Real.exp 1 * v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right h2 hStot_nn
  induction rem with
  | zero =>
    intro hr s mem used
    dsimp only [markovFullBound]
    have hw0 : w 0 = v₀ := by simp [w]
    have hg := applyGlobalGAbs_exp_bound (stateLine D s) (D.eta' R (Fin.last (2 * R)))
      D.V_primeUnit ν ϑ hv₀ (le_refl v₀) (hη_le _) hStot (hschur _)
      (by norm_num : (0 : ℝ) ≤ 1)
      (cont := fun mem' _ => if mem' = ∅ then 1 else 0)
      (fun m _ => by
        dsimp only
        split_ifs
        · simp [one_le_pow₀ hv₀]
        · exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) mem used
    rw [one_mul] at hg
    rw [hw0, pow_zero, pow_one, mul_one]
    have hBG0 := hBG_mono v₀ (by linarith [hw_bounds 0 (Nat.zero_le _), hw0])
    calc
      _ ≤ Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) * v₀ ^ mem.card := hg
      _ ≤ B_G_full * v₀ ^ mem.card :=
            mul_le_mul_of_nonneg_right hBG0 (pow_nonneg (by linarith) _)
  | succ r ih =>
    intro hr s mem used
    dsimp only [markovFullBound]
    have hwr := hw_bounds r (by omega)
    have hwr1 := hw_bounds (r + 1) hr
    have hwr_ge1 : 1 ≤ w r := le_trans hv₀ hwr.1
    have hBG_nn : 0 ≤ B_G_full := le_of_lt (Real.exp_pos _)
    have hev_nn : 0 ≤ Real.exp 1 * v₀ := by positivity
    have hBO_nn : 0 ≤ B_O_full := by dsimp [B_O_full]; positivity
    have hC_nn : 0 ≤ B_G_full ^ (r + 1) * B_O_full ^ r := by positivity
    -- Step 1: Bound the inner `O`-sum using `stepGlobalOAbs_uncapped_bound`
    let k₀ : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
    have ho_bd : ∀ mem1 used1,
        (∑ t : D.State,
          |edgeKernel D k₀ s t| *
            applyGlobalOAbs (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
              D.V_primeUnit ν ϑ (markovFullBound D R ν ϑ r (by omega) t) mem1 used1) ≤
        (B_G_full ^ (r + 1) * B_O_full ^ (r + 1)) * w (r + 1) ^ mem1.card := by
      intro mem1 used1
      have hu := stepGlobalOAbs_uncapped_bound D hR k₀ ν ϑ
        hwr_ge1 hϑ hVmin_pos hVmin hSband hSband_nn hKgeom_nn hKgeom_fwd hKgeom_adj
        hC_nn (fun t => markovFullBound D R ν ϑ r (by omega) t)
        (fun t => markovFullBound_nonneg D ν ϑ r (by omega) t)
        (fun t m2 u2 => ih (by omega) t m2 u2) s mem1 used1
      have hrw_eq : (1 + (1 : ℝ) / (2 * (R : ℝ))) * w r = w (r + 1) := by dsimp [w, r₀]; rw [pow_succ]; ring
      dsimp only at hu
      rw [hrw_eq] at hu
      have hBO_le :
          K_geom_row * (1 + w r) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K *
            (2 * (4 * (K : ℝ) * (R : ℝ)) ^ K) ≤ B_O_full := by
        dsimp [B_O_full]
        have hpow : (1 + w r) ^ K ≤ (1 + Real.exp 1 * v₀) ^ K :=
          pow_le_pow_left₀ (by linarith) (by linarith [hwr.2]) K
        have h1 : K_geom_row * (1 + w r) ^ K ≤ K_geom_row * (1 + Real.exp 1 * v₀) ^ K :=
          mul_le_mul_of_nonneg_left hpow hKgeom_nn
        have h2 : K_geom_row * (1 + w r) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K ≤
            K_geom_row * (1 + Real.exp 1 * v₀) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      refine hu.trans ?_
      calc
        B_G_full ^ (r + 1) * B_O_full ^ r * w (r + 1) ^ mem1.card * _
            ≤ B_G_full ^ (r + 1) * B_O_full ^ r * w (r + 1) ^ mem1.card * B_O_full :=
              mul_le_mul_of_nonneg_left hBO_le
                (mul_nonneg hC_nn (pow_nonneg (by linarith [hwr1.1]) _))
        _ = B_G_full ^ (r + 1) * B_O_full ^ (r + 1) * w (r + 1) ^ mem1.card := by
              rw [pow_succ]; ring
    -- Step 2: Apply `applyGlobalGAbs_exp_bound` at weight `w (r + 1)`
    have hg := applyGlobalGAbs_exp_bound (stateLine D s) (D.eta' R ⟨2 * R - (r + 1), by omega⟩)
      D.V_primeUnit ν ϑ hv₀ hwr1.1 (hη_le _) hStot (hschur _)
      (by positivity)
      ho_bd mem used
    have hBG1 := hBG_mono (w (r + 1)) hwr1.2
    refine hg.trans ?_
    calc
      B_G_full ^ (r + 1) * B_O_full ^ (r + 1) *
          Real.exp (w (r + 1) * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) * w (r + 1) ^ mem.card
          ≤ B_G_full ^ (r + 1) * B_O_full ^ (r + 1) * B_G_full * w (r + 1) ^ mem.card :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hBG1 (by positivity)) (pow_nonneg (by linarith [hwr1.1]) _)
      _ = B_G_full ^ (r + 1 + 1) * B_O_full ^ (r + 1) * w (r + 1) ^ mem.card := by
            rw [pow_succ]; ring

/-- **First-Excess Markov Bound:**
for any decay base `β > 1` and `v_big := β * e * v₀`, every `rem ≤ 2 * R` satisfies
`markovExcessBound cap rem s mem used ≤ (2 * rem) * β⁻¹ ^ (cap + 1) * B_{G,big}^{rem+1} * B_{O,mem}^{rem} * v_big ^ |mem|`. -/
theorem markovExcessBound_le {R cap : ℕ} (hR : 1 ≤ R) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    {β v₀ η_max V_min S_tot S_band K_geom_row : ℝ}
    (hβ : 1 < β) (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hη_le : ∀ j : Fin (2 * R + 1), |D.eta' R j| ≤ η_max)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band)
    (hschur : ∀ j : Fin (2 * R + 1),
      |1 - D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2 + |D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀ ≤ 1)
    (hKgeom_nn : 0 ≤ K_geom_row)
    (hKgeom_fwd : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z, p') (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc))| ≤
          K_geom_row)
    (hKgeom_adj : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) (z, p')| ≤
          K_geom_row) :
    let v_big : ℝ := β * Real.exp 1 * v₀
    let B_G_big : ℝ := Real.exp (v_big * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
    let B_O_full : ℝ :=
      K_geom_row * (1 + v_big) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K *
        (2 * (4 * (K : ℝ) * (R : ℝ)) ^ K)
    let B_O_keep : ℝ :=
      K_geom_row * (1 + v_big) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K
    let B_O_mem : ℝ := max B_O_full B_O_keep
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R) (s : D.State)
      (mem : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1)))) (used : Finset D.PrimeElt),
      markovExcessBound D R ν ϑ cap rem hr s mem used ≤
        (2 * (rem : ℝ)) * β⁻¹ ^ (cap + 1) * B_G_big ^ (rem + 1) * B_O_mem ^ rem * v_big ^ mem.card := by
  intro v_big B_G_big B_O_full B_O_keep B_O_mem rem
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  have he1_gt1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hv_le_big : Real.exp 1 * v₀ ≤ v_big := by
    calc Real.exp 1 * v₀ = 1 * (Real.exp 1 * v₀) := (one_mul _).symm
      _ ≤ β * (Real.exp 1 * v₀) := mul_le_mul_of_nonneg_right (le_of_lt hβ) (by positivity)
      _ = v_big := by dsimp [v_big]; ring
  have hv₀_le_big : v₀ ≤ v_big := by
    have : v₀ ≤ Real.exp 1 * v₀ := by nlinarith
    exact le_trans this hv_le_big
  have hv_big_ge1 : 1 ≤ v_big := le_trans hv₀ hv₀_le_big
  have hη_nn : 0 ≤ η_max := le_trans (abs_nonneg _) (hη_le ⟨0, by omega⟩)
  have hStot_nn : 0 ≤ S_tot := le_trans (Finset.sum_nonneg (fun _ _ => by positivity)) hStot
  let r₀ : ℝ := 1 + (1 : ℝ) / (2 * (R : ℝ))
  let w : ℕ → ℝ := fun k => v₀ * r₀ ^ k
  let B_G_full : ℝ := Real.exp (Real.exp 1 * v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
  let B_O_full0 : ℝ :=
    K_geom_row * (1 + Real.exp 1 * v₀) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K *
      (2 * (4 * (K : ℝ) * (R : ℝ)) ^ K)
  have hBG_le : B_G_full ≤ B_G_big := by
    apply Real.exp_le_exp.mpr
    have h1 : Real.exp 1 * v₀ * η_max ≤ v_big * η_max := mul_le_mul_of_nonneg_right hv_le_big hη_nn
    have h2 : Real.exp 1 * v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| ≤ v_big * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| :=
      mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right h2 hStot_nn
  have hBO_full_le : B_O_full0 ≤ B_O_mem := by
    refine le_trans ?_ (le_max_left B_O_full B_O_keep)
    dsimp [B_O_full0, B_O_full]
    have hpow : (1 + Real.exp 1 * v₀) ^ K ≤ (1 + v_big) ^ K :=
      pow_le_pow_left₀ (by positivity) (by linarith) K
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hKgeom_nn) (by positivity))
      (by positivity)
  have hBO_keep_le : B_O_keep ≤ B_O_mem := le_max_right _ _
  have hBG_nn : 0 ≤ B_G_big := le_of_lt (Real.exp_pos _)
  have hBO_nn : 0 ≤ B_O_mem := le_trans (by dsimp [B_O_keep]; positivity) hBO_keep_le
  -- Key excess-switching inequality: when `mem.card > cap`, `w(k)^|mem| ≤ β⁻¹^(cap+1) * v_big^|mem|`
  have hexcess_switch : ∀ (k : ℕ), k ≤ 2 * R →
      ∀ (m : ℕ), ¬(m ≤ cap) →
        w k ^ m ≤ β⁻¹ ^ (cap + 1) * v_big ^ m := by
    intro k hk m hm
    have hm_ge : cap + 1 ≤ m := by omega
    have hw_le : w k ≤ β⁻¹ * v_big := by
      have h1 : r₀ ^ k ≤ Real.exp 1 := one_add_div_two_mul_pow_le_exp_one hR hk
      have h2 : w k ≤ Real.exp 1 * v₀ := by dsimp [w]; nlinarith
      have h3 : β⁻¹ * v_big = Real.exp 1 * v₀ := by
        dsimp [v_big]; field_simp [ne_of_gt hβ_pos]
      linarith
    have hw_nn : 0 ≤ w k := by
      have : 0 ≤ r₀ := by
        have : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hR
        dsimp [r₀]; positivity
      dsimp [w]; positivity
    calc
      w k ^ m ≤ (β⁻¹ * v_big) ^ m := pow_le_pow_left₀ hw_nn hw_le m
      _ = β⁻¹ ^ m * v_big ^ m := mul_pow _ _ _
      _ ≤ β⁻¹ ^ (cap + 1) * v_big ^ m := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
            have hinv_le1 : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hβ)
            exact pow_le_pow_of_le_one (inv_nonneg.mpr (le_of_lt hβ_pos)) hinv_le1 hm_ge
  have hfull := markovFullBound_le D hR ν ϑ hv₀ hϑ hη_le hVmin_pos hVmin hStot hSband hSband_nn
    hschur hKgeom_nn hKgeom_fwd hKgeom_adj
  induction rem with
  | zero =>
    intro hr s mem used
    simp [markovExcessBound]
  | succ r ih =>
    intro hr s mem used
    dsimp only [markovExcessBound]
    have hwr_ge1 : 1 ≤ w r := by
      have h1 : (1 : ℝ) ≤ r₀ ^ r := one_le_pow₀ (by
        have : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hR
        dsimp [r₀]; linarith [show (0 : ℝ) ≤ 1 / (2 * (R : ℝ)) by positivity])
      dsimp [w]; nlinarith
    have hwr_le_big : w r ≤ v_big := by
      have h1 : r₀ ^ r ≤ Real.exp 1 := one_add_div_two_mul_pow_le_exp_one hR (by omega)
      have h2 : w r ≤ Real.exp 1 * v₀ := by dsimp [w]; nlinarith
      exact le_trans h2 hv_le_big
    -- Bound the inner payoff at `(mem1, used1)` by `(2*(r+1)) * β⁻¹^(cap+1) * B_{G,big}^{r+1} * B_{O,mem}^{r+1} * v_big^|mem1|`
    let k₀ : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
    have hinner_bd : ∀ mem1 used1,
        ((if mem1.card ≤ cap then 0 else
            ∑ t : D.State,
              |edgeKernel D k₀ s t| *
                applyGlobalOAbs (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                  D.V_primeUnit ν ϑ (markovFullBound D R ν ϑ r (by omega) t) mem1 used1) +
          (if mem1.card ≤ cap then
            ∑ t : D.State,
              |edgeKernel D k₀ s t| *
                applyGlobalOAbs (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                  D.V_primeUnit ν ϑ
                  (fun mem2 used2 =>
                    (if mem2.card ≤ cap then 0 else markovFullBound D R ν ϑ r (by omega) t mem2 used2) +
                    (if mem2.card ≤ cap then markovExcessBound D R ν ϑ cap r (by omega) t mem2 used2 else 0))
                  mem1 used1
          else 0)) ≤
        ((2 * ((r + 1 : ℕ) : ℝ)) * β⁻¹ ^ (cap + 1) * B_G_big ^ (r + 1) * B_O_mem ^ (r + 1)) *
          v_big ^ mem1.card := by
      intro mem1 used1
      by_cases hcap1 : mem1.card ≤ cap
      · -- Case A: `mem1.card ≤ cap` (first excess happens after `O_k` or later)
        rw [if_pos hcap1, if_pos hcap1, zero_add]
        let C_in : ℝ := (2 * (r : ℝ) + 1) * β⁻¹ ^ (cap + 1) * B_G_big ^ (r + 1) * B_O_mem ^ r
        have hCin_nn : 0 ≤ C_in := by positivity
        have hcont_nn : ∀ t mem2 used2,
            0 ≤ (if mem2.card ≤ cap then 0 else markovFullBound D R ν ϑ r (by omega) t mem2 used2) +
                (if mem2.card ≤ cap then markovExcessBound D R ν ϑ cap r (by omega) t mem2 used2 else 0) := by
          intro t mem2 used2
          by_cases h2 : mem2.card ≤ cap
          · simp [h2, markovExcessBound_nonneg]
          · simp [h2, markovFullBound_nonneg]
        have hcont_bd : ∀ t mem2 used2,
            (if mem2.card ≤ cap then 0 else markovFullBound D R ν ϑ r (by omega) t mem2 used2) +
            (if mem2.card ≤ cap then markovExcessBound D R ν ϑ cap r (by omega) t mem2 used2 else 0) ≤
            C_in * v_big ^ mem2.card := by
          intro t mem2 used2
          by_cases h2 : mem2.card ≤ cap
          · rw [if_pos h2, if_pos h2, zero_add]
            refine (ih (by omega) t mem2 used2).trans ?_
            have hcoeff : (2 * (r : ℝ)) * β⁻¹ ^ (cap + 1) * B_G_big ^ (r + 1) * B_O_mem ^ r ≤ C_in := by
              dsimp [C_in]
              have h1 : 2 * (r : ℝ) ≤ 2 * (r : ℝ) + 1 := by linarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)) (by positivity)
            exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by linarith) _)
          · rw [if_neg h2, if_neg h2, add_zero]
            have hf := hfull r (by omega) t mem2 used2
            have hsw := hexcess_switch r (by omega) mem2.card h2
            have hBGp : B_G_full ^ (r + 1) ≤ B_G_big ^ (r + 1) :=
              pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hBG_le _
            have hBOp : B_O_full0 ^ r ≤ B_O_mem ^ r :=
              pow_le_pow_left₀ (by dsimp [B_O_full0]; positivity) hBO_full_le _
            have hBprod : B_G_full ^ (r + 1) * B_O_full0 ^ r ≤ B_G_big ^ (r + 1) * B_O_mem ^ r :=
              mul_le_mul hBGp hBOp (by dsimp [B_O_full0]; positivity) (by positivity)
            calc
              markovFullBound D R ν ϑ r (by omega) t mem2 used2
                  ≤ B_G_full ^ (r + 1) * B_O_full0 ^ r * w r ^ mem2.card := hf
              _ ≤ B_G_big ^ (r + 1) * B_O_mem ^ r * (β⁻¹ ^ (cap + 1) * v_big ^ mem2.card) :=
                    mul_le_mul hBprod hsw (pow_nonneg (by linarith) _) (by positivity)
              _ = (1 * β⁻¹ ^ (cap + 1) * B_G_big ^ (r + 1) * B_O_mem ^ r) * v_big ^ mem2.card := by ring
              _ ≤ C_in * v_big ^ mem2.card := by
                    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
                    dsimp [C_in]
                    have h1 : (1 : ℝ) ≤ 2 * (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)) (by positivity)
        have ho := stepGlobalOAbs_bound D k₀ ν ϑ
          hv_big_ge1 hϑ hVmin_pos hVmin hSband hKgeom_nn hKgeom_fwd hKgeom_adj
          hCin_nn _ hcont_nn hcont_bd s mem1 used1
        have hcap_max :
            (max 1 (S_band + (mem1.card : ℝ) * V_min⁻¹)) ^ K ≤
            (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K := by
          refine pow_le_pow_left₀ (by positivity) (max_le_max_left 1 ?_) K
          have hmul : (mem1.card : ℝ) * V_min⁻¹ ≤ (cap : ℝ) * V_min⁻¹ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap1) (inv_nonneg.mpr (le_of_lt hVmin_pos))
          linarith
        have hBO_step :
            K_geom_row * (1 + v_big) ^ K * (max 1 (S_band + (mem1.card : ℝ) * V_min⁻¹)) ^ K ≤
            B_O_mem :=
          (mul_le_mul_of_nonneg_left hcap_max (by positivity)).trans hBO_keep_le
        refine ho.trans ?_
        calc
          C_in * v_big ^ mem1.card * _
              ≤ C_in * v_big ^ mem1.card * B_O_mem :=
                mul_le_mul_of_nonneg_left hBO_step (mul_nonneg hCin_nn (pow_nonneg (by linarith) _))
          _ = ((2 * (r : ℝ) + 1) * β⁻¹ ^ (cap + 1) * B_G_big ^ (r + 1) * B_O_mem ^ (r + 1)) *
                v_big ^ mem1.card := by dsimp [C_in]; rw [pow_succ]; ring
          _ ≤ ((2 * ((r + 1 : ℕ) : ℝ)) * β⁻¹ ^ (cap + 1) * B_G_big ^ (r + 1) * B_O_mem ^ (r + 1)) *
                v_big ^ mem1.card := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
                have h1 : 2 * (r : ℝ) + 1 ≤ 2 * ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)) (by positivity)
      · -- Case B: `mem1.card > cap` (first excess right after `G_j`!)
        rw [if_neg hcap1, if_neg hcap1, add_zero]
        have hu := stepGlobalOAbs_uncapped_bound D hR k₀ ν ϑ
          hwr_ge1 hϑ hVmin_pos hVmin hSband hSband_nn hKgeom_nn hKgeom_fwd hKgeom_adj
          (by have : 0 ≤ B_G_full := le_of_lt (Real.exp_pos _)
              have : 0 ≤ B_O_full0 := by dsimp [B_O_full0]; positivity
              positivity)
          (fun t => markovFullBound D R ν ϑ r (by omega) t)
          (fun t => markovFullBound_nonneg D ν ϑ r (by omega) t)
          (fun t m2 u2 => hfull r (by omega) t m2 u2) s mem1 used1
        have hrw_eq : (1 + (1 : ℝ) / (2 * (R : ℝ))) * w r = w (r + 1) := by dsimp [w, r₀]; rw [pow_succ]; ring
        dsimp only at hu
        rw [hrw_eq] at hu
        have hsw := hexcess_switch (r + 1) hr mem1.card hcap1
        have hBGp : B_G_full ^ (r + 1) ≤ B_G_big ^ (r + 1) :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hBG_le _
        have hBOp : B_O_full0 ^ r ≤ B_O_mem ^ r :=
          pow_le_pow_left₀ (by dsimp [B_O_full0]; positivity) hBO_full_le _
        have hBO1 :
            K_geom_row * (1 + w r) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K *
              (2 * (4 * (K : ℝ) * (R : ℝ)) ^ K) ≤ B_O_mem := by
          refine le_trans ?_ (le_max_left B_O_full B_O_keep)
          dsimp [B_O_full]
          have hpow : (1 + w r) ^ K ≤ (1 + v_big) ^ K :=
            pow_le_pow_left₀ (by linarith) (by linarith) K
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hKgeom_nn) (by positivity))
            (by positivity)
        have hBprod : B_G_full ^ (r + 1) * B_O_full0 ^ r ≤ B_G_big ^ (r + 1) * B_O_mem ^ r :=
          mul_le_mul hBGp hBOp (by dsimp [B_O_full0]; positivity) (by positivity)
        have hwr1_nn : 0 ≤ w (r + 1) := by
          have hr₀_nn : 0 ≤ r₀ := by
            have : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hR
            dsimp [r₀]; positivity
          dsimp [w]; positivity
        refine hu.trans ?_
        calc
          B_G_full ^ (r + 1) * B_O_full0 ^ r * w (r + 1) ^ mem1.card * _
              ≤ (B_G_big ^ (r + 1) * B_O_mem ^ r * (β⁻¹ ^ (cap + 1) * v_big ^ mem1.card)) * B_O_mem := by
                refine mul_le_mul ?_ hBO1 (by positivity) (by positivity)
                exact mul_le_mul hBprod hsw (pow_nonneg hwr1_nn _) (by positivity)
          _ = (1 * β⁻¹ ^ (cap + 1) * B_G_big ^ (r + 1) * B_O_mem ^ (r + 1)) * v_big ^ mem1.card := by
                rw [pow_succ]; ring
          _ ≤ ((2 * ((r + 1 : ℕ) : ℝ)) * β⁻¹ ^ (cap + 1) * B_G_big ^ (r + 1) * B_O_mem ^ (r + 1)) *
                v_big ^ mem1.card := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
                have h1 : (1 : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)) (by positivity)
    -- Apply `applyGlobalGAbs_exp_bound` at `v_big`!
    have hg := applyGlobalGAbs_exp_bound (stateLine D s) (D.eta' R ⟨2 * R - (r + 1), by omega⟩)
      D.V_primeUnit ν ϑ hv₀ hv₀_le_big (hη_le _) hStot (hschur _)
      (by positivity) hinner_bd mem used
    refine hg.trans (le_of_eq ?_)
    rw [pow_succ B_G_big (r + 1)]; ring

/-! ## Section 5: Walk-Sum-to-Markov Bridge for `firstExcessMatrixElement` -/

/-- Suffix congruence for `globalChainFrom` and `firstExcessChainFrom`:
if two walks `γ₁, γ₂` agree on all indices `i ≥ 2 * R - rem`, both chains coincide. -/
private lemma chains_congr_suffix {R cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (γ₁ γ₂ : Fin (2 * R + 1) → D.State) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R),
      (∀ i : Fin (2 * R + 1), 2 * R - rem ≤ i.1 → γ₁ i = γ₂ i) →
      globalChainFrom (2 * R) (D.walkLists γ₁) (fun p j => projLineOf p.1 (D.walkZ γ₁ j))
        (D.eta' R) D.V_primeUnit ν ϑ rem hr =
      globalChainFrom (2 * R) (D.walkLists γ₂) (fun p j => projLineOf p.1 (D.walkZ γ₂ j))
        (D.eta' R) D.V_primeUnit ν ϑ rem hr ∧
      firstExcessChainFrom (D.walkLists γ₁) (fun p j => projLineOf p.1 (D.walkZ γ₁ j))
        (D.eta' R) D.V_primeUnit ν ϑ cap rem hr =
      firstExcessChainFrom (D.walkLists γ₂) (fun p j => projLineOf p.1 (D.walkZ γ₂ j))
        (D.eta' R) D.V_primeUnit ν ϑ cap rem hr := by
  intro rem
  induction rem with
  | zero =>
    intro hr hagree
    have hl : γ₁ ⟨2 * R, Nat.lt_succ_self _⟩ = γ₂ ⟨2 * R, Nat.lt_succ_self _⟩ :=
      hagree _ (by simp)
    have hzl : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₁ ⟨2 * R, Nat.lt_succ_self _⟩)) =
        (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ ⟨2 * R, Nat.lt_succ_self _⟩)) := by
      funext p; simp [DyadOperatorData.walkZ, hl]
    exact ⟨by dsimp only [globalChainFrom]; rw [hzl], rfl⟩
  | succ r ih =>
    intro hr hagree
    have hagree' : ∀ i : Fin (2 * R + 1), 2 * R - r ≤ i.1 → γ₁ i = γ₂ i :=
      fun i hi => hagree i (by omega)
    have ha1 : γ₁ ⟨2 * R - (r + 1), by omega⟩ = γ₂ ⟨2 * R - (r + 1), by omega⟩ :=
      hagree _ le_rfl
    have ha2 : γ₁ ⟨2 * R - r, by omega⟩ = γ₂ ⟨2 * R - r, by omega⟩ :=
      hagree _ (by dsimp; omega)
    have hL1 : D.walkLists γ₁ ⟨2 * R - (r + 1), by omega⟩ =
        D.walkLists γ₂ ⟨2 * R - (r + 1), by omega⟩ := by simp [walkLists_eq_stateList, ha1]
    have hL2 : D.walkLists γ₁ ⟨2 * R - r, by omega⟩ =
        D.walkLists γ₂ ⟨2 * R - r, by omega⟩ := by simp [walkLists_eq_stateList, ha2]
    have hz1 : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₁ ⟨2 * R - (r + 1), by omega⟩)) =
        (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - (r + 1), by omega⟩)) := by
      funext p; simp [DyadOperatorData.walkZ, ha1]
    have hz2 : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₁ ⟨2 * R - r, by omega⟩)) =
        (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - r, by omega⟩)) := by
      funext p; simp [DyadOperatorData.walkZ, ha2]
    have hih := ih (by omega) hagree'
    constructor
    · dsimp only [globalChainFrom]; rw [hL1, hL2, hz1, hz2, hih.1]
    · dsimp only [firstExcessChainFrom]; rw [hL1, hL2, hz1, hz2, hih.1, hih.2]

/-- Simultaneous backward induction bounding the walk-weighted absolute sums of both
`globalChainFrom` and `firstExcessChainFrom` by `markovFullBound` and `markovExcessBound`. -/
private lemma walk_sum_full_and_excess_le_markov {R cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R) (s : D.State)
      (mem : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1)))) (used : Finset D.PrimeElt),
      let WalksFrom : Finset (Fin (2 * R + 1) → D.State) :=
        Finset.univ.filter (fun γ => ∀ i : Fin (2 * R + 1), i.1 ≤ 2 * R - rem → γ i = s)
      (∑ γ ∈ WalksFrom,
        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - rem ≤ k.1),
          |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
        |globalChainFrom (2 * R) (D.walkLists γ) (fun p j => projLineOf p.1 (D.walkZ γ j))
          (D.eta' R) D.V_primeUnit ν ϑ rem hr mem used|) ≤
      markovFullBound D R ν ϑ rem hr s mem used ∧
      (∑ γ ∈ WalksFrom,
        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - rem ≤ k.1),
          |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
        |firstExcessChainFrom (D.walkLists γ) (fun p j => projLineOf p.1 (D.walkZ γ j))
          (D.eta' R) D.V_primeUnit ν ϑ cap rem hr mem used|) ≤
      markovExcessBound D R ν ϑ cap rem hr s mem used := by
  intro rem
  induction rem with
  | zero =>
    intro hr s mem used WalksFrom
    have hW_eq : WalksFrom = {fun _ => s} := by
      ext γ
      simp only [WalksFrom, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
        Finset.mem_singleton]
      constructor
      · intro h; funext i; exact h i (Nat.le_of_lt_succ i.2)
      · rintro rfl i _; rfl
    have hprod_empty :
        (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 0 ≤ k.1) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
        Finset.notMem_empty, iff_false]; omega
    simp only [hW_eq, Finset.sum_singleton, hprod_empty, Finset.prod_empty, one_mul]
    constructor
    · dsimp only [globalChainFrom, markovFullBound]
      have hz : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ (fun _ : Fin (2 * R + 1) => s) ⟨2 * R, Nat.lt_succ_self _⟩)) =
          stateLine D s := rfl
      rw [hz]
      exact abs_applyGlobalG_le (stateLine D s) (D.eta' R (Fin.last (2 * R))) D.V_primeUnit ν ϑ
        (fun m _ => by split_ifs <;> simp) mem used
    · simp [firstExcessChainFrom, markovExcessBound]
  | succ r ih =>
    intro hr s mem used WalksFrom
    let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
    let j' : Fin (2 * R + 1) := ⟨2 * R - r, by omega⟩
    let k₀ : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
    let tailOf (γ : Fin (2 * R + 1) → D.State) : Fin (2 * R + 1) → D.State :=
      fun i => if i.1 ≤ 2 * R - r then γ j' else γ i
    let WalksTail (t : D.State) : Finset (Fin (2 * R + 1) → D.State) :=
      Finset.univ.filter (fun γ => ∀ i : Fin (2 * R + 1), i.1 ≤ 2 * R - r → γ i = t)
    have htail_mem : ∀ γ ∈ WalksFrom, tailOf γ ∈ WalksTail (γ j') := by
      intro γ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [tailOf, hi]⟩
    have hreconstruct : ∀ γ₁ ∈ WalksFrom, ∀ γ₂ ∈ WalksFrom,
        γ₁ j' = γ₂ j' → tailOf γ₁ = tailOf γ₂ → γ₁ = γ₂ := by
      intro γ₁ h1 γ₂ h2 hj' htl
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      funext i
      by_cases hi : i.1 ≤ 2 * R - (r + 1)
      · rw [h1' i hi, h2' i hi]
      · by_cases hi' : i.1 = 2 * R - r
        · have : i = j' := Fin.ext hi'; rw [this, hj']
        · have hgt : ¬(i.1 ≤ 2 * R - r) := by omega
          have := congrFun htl i; simp [tailOf, hgt] at this; exact this
    have htail_agree : ∀ γ (i : Fin (2 * R + 1)), 2 * R - r ≤ i.1 → γ i = tailOf γ i := by
      intro γ i hi
      dsimp only [tailOf]
      split_ifs with hle
      · have : i = j' := Fin.ext (by dsimp [j']; omega); rw [this]
      · rfl
    have hprod_split : ∀ γ ∈ WalksFrom,
        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - (r + 1) ≤ k.1),
          |edgeKernel D k (γ k.castSucc) (γ k.succ)|) =
        |edgeKernel D k₀ s (γ j')| *
          ∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
            |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)| := by
      intro γ hγ
      have hγs : γ j = s := (Finset.mem_filter.mp hγ).2 j le_rfl
      have hsplit :
          (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - (r + 1) ≤ k.1) =
          insert k₀ ((Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k₀]; omega
      have hnot : k₀ ∉ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, k₀]; omega
      rw [hsplit, Finset.prod_insert hnot]
      have hk1 : k₀.castSucc = j := Fin.ext rfl
      have hk2 : k₀.succ = j' := Fin.ext (by dsimp [k₀, j']; omega)
      rw [hk1, hk2, hγs]
      congr 1
      refine Finset.prod_congr rfl (fun k hk => ?_)
      have hk_ge : 2 * R - r ≤ k.1 := (Finset.mem_filter.mp hk).2
      rw [htail_agree γ k.castSucc hk_ge, htail_agree γ k.succ (by simp; omega)]
    -- Helper: push `∑ γ ∈ WalksFrom, prod(γ) * |... γ|` into `∑ t, |edgeKernel k₀ s t| * ∑ γ' ∈ WalksTail t, ...`
    have htail_sum_le : ∀ (t : D.State) (F : (Fin (2 * R + 1) → D.State) → ℝ),
        (∀ γ, 0 ≤ F γ) →
        (∑ γ ∈ WalksFrom.filter (fun γ => γ j' = t),
          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
            |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) * F (tailOf γ)) ≤
        ∑ γ' ∈ WalksTail t,
          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
            |edgeKernel D k (γ' k.castSucc) (γ' k.succ)|) * F γ' := by
      intro t F hF_nn
      classical
      have himg_sub : (WalksFrom.filter (fun γ => γ j' = t)).image tailOf ⊆ WalksTail t := by
        intro γ' hγ'
        rcases Finset.mem_image.mp hγ' with ⟨γ, hγ, rfl⟩
        have h1 := Finset.mem_filter.mp hγ
        rw [← h1.2]; exact htail_mem γ h1.1
      have himg_eq :
          (∑ γ ∈ WalksFrom.filter (fun γ => γ j' = t),
            (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
              |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) * F (tailOf γ)) =
          ∑ γ' ∈ (WalksFrom.filter (fun γ => γ j' = t)).image tailOf,
            (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
              |edgeKernel D k (γ' k.castSucc) (γ' k.succ)|) * F γ' := by
        symm
        refine Finset.sum_image (fun γ₁ h1 γ₂ h2 heq => ?_)
        have h1' := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
        have h2' := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
        exact hreconstruct γ₁ h1'.1 γ₂ h2'.1 (h1'.2.trans h2'.2.symm) heq
      rw [himg_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub
        (fun γ' _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (hF_nn γ'))
    -- Step 1: Bound the `globalChainFrom` walk sum
    have hfull_part :
        (∑ γ ∈ WalksFrom,
          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - (r + 1) ≤ k.1),
            |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
          |globalChainFrom (2 * R) (D.walkLists γ) (fun p j => projLineOf p.1 (D.walkZ γ j))
            (D.eta' R) D.V_primeUnit ν ϑ (r + 1) hr mem used|) ≤
        markovFullBound D R ν ϑ (r + 1) hr s mem used := by
      have hper : ∀ γ ∈ WalksFrom,
          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - (r + 1) ≤ k.1),
            |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
          |globalChainFrom (2 * R) (D.walkLists γ) (fun p j => projLineOf p.1 (D.walkZ γ j))
            (D.eta' R) D.V_primeUnit ν ϑ (r + 1) hr mem used| ≤
          applyGlobalGAbs (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ
            (fun mem1 used1 =>
              |edgeKernel D k₀ s (γ j')| *
                applyGlobalOAbs (stateList D s) (stateList D (γ j'))
                  (stateLine D s) (stateLine D (γ j')) D.V_primeUnit ν ϑ
                  (fun mem2 used2 =>
                    (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                      |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) *
                    |globalChainFrom (2 * R) (D.walkLists (tailOf γ))
                      (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                      (D.eta' R) D.V_primeUnit ν ϑ r (by omega) mem2 used2|)
                  mem1 used1) mem used := by
        intro γ hγ
        rw [hprod_split γ hγ]
        have hγs : γ j = s := (Finset.mem_filter.mp hγ).2 j le_rfl
        have hL1 : D.walkLists γ j = stateList D s := by rw [walkLists_eq_stateList, hγs]
        have hL2 : D.walkLists γ j' = stateList D (γ j') := walkLists_eq_stateList D γ j'
        have hz1 : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ j)) = stateLine D s := by
          funext p; simp [DyadOperatorData.walkZ, stateLine, hγs]
        have hz2 : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ j')) = stateLine D (γ j') := rfl
        have hcongr := (chains_congr_suffix D (cap := cap) ν ϑ γ (tailOf γ) r (by omega)
          (htail_agree γ)).1
        let P_tail : ℝ :=
          ∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
            |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|
        have hP_nn : 0 ≤ P_tail := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
        have hmul_out : ∀ (c : ℝ) (f : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))) → Finset D.PrimeElt → ℝ),
            c * applyGlobalGAbs (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ f mem used =
            applyGlobalGAbs (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ (fun m u => c * f m u) mem used := by
          intro c f; unfold applyGlobalGAbs; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun rm _ => ?_)
          rw [← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl (fun app _ => by ring)
        have hmul_outO : ∀ (c : ℝ) (f : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))) → Finset D.PrimeElt → ℝ) m1 u1,
            c * applyGlobalOAbs (stateList D s) (stateList D (γ j')) (stateLine D s) (stateLine D (γ j'))
              D.V_primeUnit ν ϑ f m1 u1 =
            applyGlobalOAbs (stateList D s) (stateList D (γ j')) (stateLine D s) (stateLine D (γ j'))
              D.V_primeUnit ν ϑ (fun m u => c * f m u) m1 u1 := by
          intro c f m1 u1; unfold applyGlobalOAbs; split_ifs
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun dep _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ret _ => ?_)
            split_ifs <;> ring
          · ring
        have hstepG :
            |globalChainFrom (2 * R) (D.walkLists γ) (fun p i => projLineOf p.1 (D.walkZ γ i))
              (D.eta' R) D.V_primeUnit ν ϑ (r + 1) hr mem used| ≤
            applyGlobalGAbs (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ
              (fun m1 u1 =>
                applyGlobalOAbs (stateList D s) (stateList D (γ j'))
                  (stateLine D s) (stateLine D (γ j')) D.V_primeUnit ν ϑ
                  (fun m2 u2 =>
                    |globalChainFrom (2 * R) (D.walkLists (tailOf γ))
                      (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                      (D.eta' R) D.V_primeUnit ν ϑ r (by omega) m2 u2|) m1 u1) mem used := by
          dsimp only [globalChainFrom]
          rw [hL1, hL2, hz1, hz2, hcongr]
          exact abs_applyGlobalG_le _ _ _ _ _ (fun m1 u1 =>
            abs_applyGlobalO_le _ _ _ _ _ _ _ (fun _ _ => le_rfl) m1 u1) mem used
        refine (mul_le_mul_of_nonneg_left hstepG (mul_nonneg (abs_nonneg _) hP_nn)).trans ?_
        rw [hmul_out]
        refine applyGlobalGAbs_mono _ _ _ _ _ (fun m1 u1 => ?_) mem used
        rw [mul_assoc, hmul_outO]
      refine (Finset.sum_le_sum hper).trans ?_
      rw [← applyGlobalGAbs_sum]
      dsimp only [markovFullBound]
      refine applyGlobalGAbs_mono _ _ _ _ _ (fun mem1 used1 => ?_) mem used
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : Fin (2 * R + 1) → D.State => γ j')
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum (fun t _ => ?_)
      have hcongr_t :
          (∑ γ ∈ WalksFrom.filter (fun γ => γ j' = t),
            |edgeKernel D k₀ s (γ j')| *
              applyGlobalOAbs (stateList D s) (stateList D (γ j'))
                (stateLine D s) (stateLine D (γ j')) D.V_primeUnit ν ϑ
                (fun mem2 used2 =>
                  (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                    |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) *
                  |globalChainFrom (2 * R) (D.walkLists (tailOf γ))
                    (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                    (D.eta' R) D.V_primeUnit ν ϑ r (by omega) mem2 used2|) mem1 used1) =
          |edgeKernel D k₀ s t| *
            applyGlobalOAbs (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
              D.V_primeUnit ν ϑ
              (fun mem2 used2 =>
                ∑ γ ∈ WalksFrom.filter (fun γ => γ j' = t),
                  (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                    |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) *
                  |globalChainFrom (2 * R) (D.walkLists (tailOf γ))
                    (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                    (D.eta' R) D.V_primeUnit ν ϑ r (by omega) mem2 used2|) mem1 used1 := by
        rw [applyGlobalOAbs_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun γ hγ => ?_)
        have htγ : γ j' = t := (Finset.mem_filter.mp hγ).2
        simp only [htγ]
      rw [hcongr_t]
      refine mul_le_mul_of_nonneg_left (applyGlobalOAbs_mono _ _ _ _ _ _ _ (fun mem2 used2 => ?_) mem1 used1)
        (abs_nonneg _)
      exact (htail_sum_le t (fun γ' =>
        |globalChainFrom (2 * R) (D.walkLists γ') (fun p i => projLineOf p.1 (D.walkZ γ' i))
          (D.eta' R) D.V_primeUnit ν ϑ r (by omega) mem2 used2|) (fun _ => abs_nonneg _)).trans
        (ih (by omega) t mem2 used2).1
    -- Step 2: Bound the `firstExcessChainFrom` walk sum identically
    have hexcess_part :
        (∑ γ ∈ WalksFrom,
          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - (r + 1) ≤ k.1),
            |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
          |firstExcessChainFrom (D.walkLists γ) (fun p j => projLineOf p.1 (D.walkZ γ j))
            (D.eta' R) D.V_primeUnit ν ϑ cap (r + 1) hr mem used|) ≤
        markovExcessBound D R ν ϑ cap (r + 1) hr s mem used := by
      have hper : ∀ γ ∈ WalksFrom,
          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - (r + 1) ≤ k.1),
            |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
          |firstExcessChainFrom (D.walkLists γ) (fun p j => projLineOf p.1 (D.walkZ γ j))
            (D.eta' R) D.V_primeUnit ν ϑ cap (r + 1) hr mem used| ≤
          applyGlobalGAbs (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ
            (fun mem1 used1 =>
              (if mem1.card ≤ cap then 0 else
                |edgeKernel D k₀ s (γ j')| *
                  applyGlobalOAbs (stateList D s) (stateList D (γ j'))
                    (stateLine D s) (stateLine D (γ j')) D.V_primeUnit ν ϑ
                    (fun mem2 used2 =>
                      (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                        |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) *
                      |globalChainFrom (2 * R) (D.walkLists (tailOf γ))
                        (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                        (D.eta' R) D.V_primeUnit ν ϑ r (by omega) mem2 used2|) mem1 used1) +
              (if mem1.card ≤ cap then
                |edgeKernel D k₀ s (γ j')| *
                  applyGlobalOAbs (stateList D s) (stateList D (γ j'))
                    (stateLine D s) (stateLine D (γ j')) D.V_primeUnit ν ϑ
                    (fun mem2 used2 =>
                      (if mem2.card ≤ cap then 0 else
                        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                          |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) *
                        |globalChainFrom (2 * R) (D.walkLists (tailOf γ))
                          (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                          (D.eta' R) D.V_primeUnit ν ϑ r (by omega) mem2 used2|) +
                      (if mem2.card ≤ cap then
                        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                          |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) *
                        |firstExcessChainFrom (D.walkLists (tailOf γ))
                          (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                          (D.eta' R) D.V_primeUnit ν ϑ cap r (by omega) mem2 used2|
                      else 0)) mem1 used1
              else 0)) mem used := by
        intro γ hγ
        rw [hprod_split γ hγ]
        have hγs : γ j = s := (Finset.mem_filter.mp hγ).2 j le_rfl
        have hL1 : D.walkLists γ j = stateList D s := by rw [walkLists_eq_stateList, hγs]
        have hL2 : D.walkLists γ j' = stateList D (γ j') := walkLists_eq_stateList D γ j'
        have hz1 : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ j)) = stateLine D s := by
          funext p; simp [DyadOperatorData.walkZ, stateLine, hγs]
        have hz2 : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ j')) = stateLine D (γ j') := rfl
        have hcongr := chains_congr_suffix D (cap := cap) ν ϑ γ (tailOf γ) r (by omega)
          (htail_agree γ)
        let P_tail : ℝ :=
          ∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
            |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|
        have hP_nn : 0 ≤ P_tail := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
        have hmul_out : ∀ (c : ℝ) (f : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))) → Finset D.PrimeElt → ℝ),
            c * applyGlobalGAbs (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ f mem used =
            applyGlobalGAbs (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ (fun m u => c * f m u) mem used := by
          intro c f; unfold applyGlobalGAbs; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun rm _ => ?_)
          rw [← mul_assoc, mul_comm c, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl (fun app _ => by ring)
        have hmul_outO : ∀ (c : ℝ) (f : Finset (Sigma (fun p : D.PrimeElt => Option (ZMod p.1))) → Finset D.PrimeElt → ℝ) m1 u1,
            c * applyGlobalOAbs (stateList D s) (stateList D (γ j')) (stateLine D s) (stateLine D (γ j'))
              D.V_primeUnit ν ϑ f m1 u1 =
            applyGlobalOAbs (stateList D s) (stateList D (γ j')) (stateLine D s) (stateLine D (γ j'))
              D.V_primeUnit ν ϑ (fun m u => c * f m u) m1 u1 := by
          intro c f m1 u1; unfold applyGlobalOAbs; split_ifs
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun dep _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ret _ => ?_)
            split_ifs <;> ring
          · ring
        have hstepG :
            |firstExcessChainFrom (D.walkLists γ) (fun p i => projLineOf p.1 (D.walkZ γ i))
              (D.eta' R) D.V_primeUnit ν ϑ cap (r + 1) hr mem used| ≤
            applyGlobalGAbs (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ
              (fun m1 u1 =>
                (if m1.card ≤ cap then 0 else
                  applyGlobalOAbs (stateList D s) (stateList D (γ j'))
                    (stateLine D s) (stateLine D (γ j')) D.V_primeUnit ν ϑ
                    (fun m2 u2 =>
                      |globalChainFrom (2 * R) (D.walkLists (tailOf γ))
                        (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                        (D.eta' R) D.V_primeUnit ν ϑ r (by omega) m2 u2|) m1 u1) +
                (if m1.card ≤ cap then
                  applyGlobalOAbs (stateList D s) (stateList D (γ j'))
                    (stateLine D s) (stateLine D (γ j')) D.V_primeUnit ν ϑ
                    (fun m2 u2 =>
                      (if m2.card ≤ cap then 0 else
                        |globalChainFrom (2 * R) (D.walkLists (tailOf γ))
                          (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                          (D.eta' R) D.V_primeUnit ν ϑ r (by omega) m2 u2|) +
                      (if m2.card ≤ cap then
                        |firstExcessChainFrom (D.walkLists (tailOf γ))
                          (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                          (D.eta' R) D.V_primeUnit ν ϑ cap r (by omega) m2 u2|
                      else 0)) m1 u1
                else 0)) mem used := by
          dsimp only [firstExcessChainFrom]
          rw [hL1, hL2, hz1, hz2, hcongr.1, hcongr.2]
          refine abs_applyGlobalG_le _ _ _ _ _ (fun m1 u1 => ?_) mem used
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · by_cases h1 : m1.card ≤ cap
            · simp [h1]
            · rw [if_neg h1, if_neg h1]
              exact abs_applyGlobalO_le _ _ _ _ _ _ _ (fun _ _ => le_rfl) m1 u1
          · by_cases h1 : m1.card ≤ cap
            · rw [if_pos h1, if_pos h1]
              refine abs_applyGlobalO_le _ _ _ _ _ _ _ (fun m2 u2 => ?_) m1 u1
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · split_ifs <;> simp
              · split_ifs <;> simp
            · simp [h1]
        refine (mul_le_mul_of_nonneg_left hstepG (mul_nonneg (abs_nonneg _) hP_nn)).trans ?_
        rw [hmul_out]
        refine applyGlobalGAbs_mono _ _ _ _ _ (fun m1 u1 => ?_) mem used
        rw [mul_add]
        refine add_le_add ?_ ?_
        · by_cases h1 : m1.card ≤ cap
          · simp [h1]
          · rw [if_neg h1, if_neg h1, mul_assoc, hmul_outO]
        · by_cases h1 : m1.card ≤ cap
          · rw [if_pos h1, if_pos h1, mul_assoc, hmul_outO]
            refine mul_le_mul_of_nonneg_left (applyGlobalOAbs_mono _ _ _ _ _ _ _ (fun m2 u2 => ?_) m1 u1)
              (abs_nonneg _)
            rw [mul_add]; refine add_le_add ?_ ?_
            · split_ifs <;> simp [P_tail]
            · split_ifs <;> simp [P_tail]
          · simp [h1]
      refine (Finset.sum_le_sum hper).trans ?_
      rw [← applyGlobalGAbs_sum]
      dsimp only [markovExcessBound]
      refine applyGlobalGAbs_mono _ _ _ _ _ (fun mem1 used1 => ?_) mem used
      rw [Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · by_cases h1 : mem1.card ≤ cap
        · simp [h1]
        · rw [if_neg h1]
          simp only [if_neg h1]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : Fin (2 * R + 1) → D.State => γ j')
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_le_sum (fun t _ => ?_)
          have hcongr_t :
              (∑ γ ∈ WalksFrom.filter (fun γ => γ j' = t),
                |edgeKernel D k₀ s (γ j')| *
                  applyGlobalOAbs (stateList D s) (stateList D (γ j'))
                    (stateLine D s) (stateLine D (γ j')) D.V_primeUnit ν ϑ
                    (fun mem2 used2 =>
                      (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                        |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) *
                      |globalChainFrom (2 * R) (D.walkLists (tailOf γ))
                        (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                        (D.eta' R) D.V_primeUnit ν ϑ r (by omega) mem2 used2|) mem1 used1) =
              |edgeKernel D k₀ s t| *
                applyGlobalOAbs (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                  D.V_primeUnit ν ϑ
                  (fun mem2 used2 =>
                    ∑ γ ∈ WalksFrom.filter (fun γ => γ j' = t),
                      (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                        |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) *
                      |globalChainFrom (2 * R) (D.walkLists (tailOf γ))
                        (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                        (D.eta' R) D.V_primeUnit ν ϑ r (by omega) mem2 used2|) mem1 used1 := by
            rw [applyGlobalOAbs_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun γ hγ => ?_)
            have htγ : γ j' = t := (Finset.mem_filter.mp hγ).2
            simp only [htγ]
          rw [hcongr_t]
          refine mul_le_mul_of_nonneg_left (applyGlobalOAbs_mono _ _ _ _ _ _ _ (fun mem2 used2 => ?_) mem1 used1)
            (abs_nonneg _)
          exact (htail_sum_le t (fun γ' =>
            |globalChainFrom (2 * R) (D.walkLists γ') (fun p i => projLineOf p.1 (D.walkZ γ' i))
              (D.eta' R) D.V_primeUnit ν ϑ r (by omega) mem2 used2|) (fun _ => abs_nonneg _)).trans
            (ih (by omega) t mem2 used2).1
      · by_cases h1 : mem1.card ≤ cap
        · rw [if_pos h1]
          simp only [if_pos h1]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : Fin (2 * R + 1) → D.State => γ j')
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_le_sum (fun t _ => ?_)
          have hcongr_t :
              (∑ γ ∈ WalksFrom.filter (fun γ => γ j' = t),
                |edgeKernel D k₀ s (γ j')| *
                  applyGlobalOAbs (stateList D s) (stateList D (γ j'))
                    (stateLine D s) (stateLine D (γ j')) D.V_primeUnit ν ϑ
                    (fun mem2 used2 =>
                      (if mem2.card ≤ cap then 0 else
                        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                          |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) *
                        |globalChainFrom (2 * R) (D.walkLists (tailOf γ))
                          (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                          (D.eta' R) D.V_primeUnit ν ϑ r (by omega) mem2 used2|) +
                      (if mem2.card ≤ cap then
                        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                          |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) *
                        |firstExcessChainFrom (D.walkLists (tailOf γ))
                          (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                          (D.eta' R) D.V_primeUnit ν ϑ cap r (by omega) mem2 used2|
                      else 0)) mem1 used1) =
              |edgeKernel D k₀ s t| *
                applyGlobalOAbs (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                  D.V_primeUnit ν ϑ
                  (fun mem2 used2 =>
                    ∑ γ ∈ WalksFrom.filter (fun γ => γ j' = t),
                      ((if mem2.card ≤ cap then 0 else
                        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                          |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) *
                        |globalChainFrom (2 * R) (D.walkLists (tailOf γ))
                          (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                          (D.eta' R) D.V_primeUnit ν ϑ r (by omega) mem2 used2|) +
                      (if mem2.card ≤ cap then
                        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                          |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) *
                        |firstExcessChainFrom (D.walkLists (tailOf γ))
                          (fun p i => projLineOf p.1 (D.walkZ (tailOf γ) i))
                          (D.eta' R) D.V_primeUnit ν ϑ cap r (by omega) mem2 used2|
                      else 0))) mem1 used1 := by
            rw [applyGlobalOAbs_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun γ hγ => ?_)
            have htγ : γ j' = t := (Finset.mem_filter.mp hγ).2
            simp only [htγ]
          rw [hcongr_t]
          refine mul_le_mul_of_nonneg_left (applyGlobalOAbs_mono _ _ _ _ _ _ _ (fun mem2 used2 => ?_) mem1 used1)
            (abs_nonneg _)
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ ?_
          · by_cases h2 : mem2.card ≤ cap
            · simp [h2]
            · simp only [if_neg h2]
              exact (htail_sum_le t (fun γ' =>
                |globalChainFrom (2 * R) (D.walkLists γ') (fun p i => projLineOf p.1 (D.walkZ γ' i))
                  (D.eta' R) D.V_primeUnit ν ϑ r (by omega) mem2 used2|) (fun _ => abs_nonneg _)).trans
                (ih (by omega) t mem2 used2).1
          · by_cases h2 : mem2.card ≤ cap
            · simp only [if_pos h2]
              exact (htail_sum_le t (fun γ' =>
                |firstExcessChainFrom (D.walkLists γ') (fun p i => projLineOf p.1 (D.walkZ γ' i))
                  (D.eta' R) D.V_primeUnit ν ϑ cap r (by omega) mem2 used2|) (fun _ => abs_nonneg _)).trans
                (ih (by omega) t mem2 used2).2
            · simp [h2]
        · simp [h1]
    exact ⟨hfull_part, hexcess_part⟩

/-- Initial-fiber prime-product sum bound `∑ s₀ ∈ D.rootFiber, ∏ p ∈ stateList D s₀, |ν p| ≤ S_band^{K(J+1)}`. -/
private lemma sum_rootFiber_init_prod_le (ν : D.PrimeElt → ℝ) {S_band : ℝ}
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band) :
    (∑ s₀ ∈ D.rootFiber, ∏ p ∈ stateList D s₀, |ν p|) ≤ S_band ^ (K * (J + 1)) := by
  have hrf : D.rootFiber =
      (Finset.univ : Finset D.PrimeList).image (fun pl => (⟨(1, 0), D.hZ_root⟩, pl)) := by
    ext s
    simp only [DyadOperatorData.rootFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro hs; exact ⟨s.2, Prod.ext (Subtype.ext hs.symm) rfl⟩
    · rintro ⟨pl, rfl⟩; rfl
  rw [hrf, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
  let embed (pl : D.PrimeList) : ∀ i : Fin K, Fin (J + 1) → {q : ℕ // q ∈ D.P_band i} := pl.1
  have hprod_eq : ∀ pl : D.PrimeList,
      ∏ p ∈ stateList D (⟨(1, 0), D.hZ_root⟩, pl), |ν p| =
      ∏ i : Fin K, ∏ j : Fin (J + 1),
        |ν ⟨(pl.1 i j).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (pl.1 i j).2⟩⟩| := by
    intro pl
    have hbi : stateList D (⟨(1, 0), D.hZ_root⟩, pl) =
        ((Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin (J + 1)))).image
          (fun ij => (⟨(pl.1 ij.1 ij.2).1,
            Finset.mem_biUnion.mpr ⟨ij.1, Finset.mem_univ _, (pl.1 ij.1 ij.2).2⟩⟩ : D.PrimeElt)) := by
      ext r
      simp only [stateList, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Prod.exists, DyadOperatorData.primesOf, Finset.mem_biUnion]
      constructor
      · rintro ⟨i, j, hj⟩; exact ⟨i, j, Subtype.ext hj⟩
      · rintro ⟨i, j, rfl⟩; exact ⟨i, j, rfl⟩
    rw [hbi, Finset.prod_image, Finset.prod_product]
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    have hval : (pl.1 i₁ j₁).1 = (pl.1 i₂ j₂).1 := congrArg Subtype.val heq
    have hii : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (D.hP_disj hne) (pl.1 i₁ j₁).2 (hval ▸ (pl.1 i₂ j₂).2)
    subst hii
    exact Prod.ext rfl (pl.2 i₁ (Subtype.ext hval))
  simp_rw [hprod_eq]
  classical
  let termPL (t : ∀ i : Fin K, Fin (J + 1) → {q : ℕ // q ∈ D.P_band i}) : ℝ :=
    ∏ i : Fin K, ∏ j : Fin (J + 1),
      |ν ⟨(t i j).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (t i j).2⟩⟩|
  calc
    (∑ pl : D.PrimeList, termPL pl.1)
        = ∑ e ∈ (Finset.univ : Finset D.PrimeList).image embed, termPL e :=
          (Finset.sum_image (f := termPL) (fun _ _ _ _ h => Subtype.ext h)).symm
    _ ≤ ∑ e : (∀ i : Fin K, Fin (J + 1) → {q : ℕ // q ∈ D.P_band i}), termPL e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
    _ = ∏ i : Fin K, ∑ f_i : (Fin (J + 1) → {q : ℕ // q ∈ D.P_band i}),
          ∏ j : Fin (J + 1),
            |ν ⟨(f_i j).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (f_i j).2⟩⟩| := by
          dsimp only [termPL]
          exact (Fintype.prod_sum (fun i (f_i : Fin (J + 1) → {q : ℕ // q ∈ D.P_band i}) =>
            ∏ j : Fin (J + 1),
              |ν ⟨(f_i j).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (f_i j).2⟩⟩|)).symm
    _ = ∏ i : Fin K,
          (∑ q : {q : ℕ // q ∈ D.P_band i},
            |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|) ^ (J + 1) := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [← Fintype.prod_sum (fun (_j : Fin (J + 1)) (q : {q : ℕ // q ∈ D.P_band i}) =>
            |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|)]
          simp [Finset.prod_const]
    _ ≤ ∏ _i : Fin K, S_band ^ (J + 1) := by
          refine Finset.prod_le_prod
            (fun _ _ => pow_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) _)
            (fun i _ => pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) ?_ _)
          have heq : (∑ q : {q : ℕ // q ∈ D.P_band i},
              |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|) =
              ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| := by
            refine Finset.sum_bij (fun q _ => ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩)
              ?_ ?_ ?_ ?_
            · intro q _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩
            · intro q₁ _ q₂ _ h; exact Subtype.ext (congrArg (fun p : D.PrimeElt => p.1) h)
            · intro p hp; exact ⟨⟨p.1, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
            · intro _ _; rfl
          rw [heq]; exact hSband i
    _ = S_band ^ (K * (J + 1)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-! ## Section 6: Main Reflected First-Excess Memory Tail Theorems -/

/-- **Main First-Excess Memory Tail Bound (Walk Sum):**
bounds the exact first-excess sum in `operator_MR_ref_eq_rank_split_add_firstExcess`
with explicit dependence on `R`, `cap`, `K`, `J`, `β`, `v₀`, `ϑ`, `K_geom_row`, `S_tot`, `S_band`, `V_min`. -/
theorem reflected_first_excess_tail_le {R cap : ℕ} (hR : 1 ≤ R)
    (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    {β v₀ η_max V_min S_tot S_band K_geom_row : ℝ}
    (hβ : 1 < β) (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hη_le : ∀ j : Fin (2 * R + 1), |D.eta' R j| ≤ η_max)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band)
    (hschur : ∀ j : Fin (2 * R + 1),
      |1 - D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2 + |D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀ ≤ 1)
    (hKgeom_nn : 0 ≤ K_geom_row)
    (hKgeom_fwd : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z, p') (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc))| ≤
          K_geom_row)
    (hKgeom_adj : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) (z, p')| ≤
          K_geom_row) :
    let v_big : ℝ := β * Real.exp 1 * v₀
    let B_init : ℝ := S_band ^ (K * (J + 1))
    let B_G_big : ℝ := Real.exp (v_big * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
    let B_O_full : ℝ :=
      K_geom_row * (1 + v_big) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K *
        (2 * (4 * (K : ℝ) * (R : ℝ)) ^ K)
    let B_O_keep : ℝ :=
      K_geom_row * (1 + v_big) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K
    let B_O_mem : ℝ := max B_O_full B_O_keep
    let atLine := fun γ (p : D.PrimeElt) j => projLineOf p.1 (D.walkZ (R := R) γ j)
    |∑ γ ∈ D.allClosedWalks R, D.pureGeomWalkWeight R p3 γ *
        firstExcessMatrixElement (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ cap| ≤
    (4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * B_init * B_G_big ^ (2 * R + 1) * B_O_mem ^ (2 * R) := by
  intro v_big B_init B_G_big B_O_full B_O_keep B_O_mem atLine
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  have htri :
      |∑ γ ∈ D.allClosedWalks R, D.pureGeomWalkWeight R p3 γ *
          firstExcessMatrixElement (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ cap| ≤
      ∑ γ ∈ D.allClosedWalks R,
        (∏ p ∈ stateList D (γ 0), |ν p|) *
          ((∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1),
              |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
            |firstExcessChainFrom (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ
              cap (2 * R) le_rfl ∅ (stateList D (γ 0))|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun γ _ => ?_))
    rw [firstExcessMatrixElement_eq_firstExcessChainFrom, walkLists_eq_stateList,
      abs_mul, abs_mul, Finset.abs_prod]
    have hprod_all :
        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1),
          |edgeKernel D k (γ k.castSucc) (γ k.succ)|) =
        ∏ k : Fin (2 * R), |edgeKernel D k (γ k.castSucc) (γ k.succ)| := by
      have hall : (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1) =
          Finset.univ := by ext k; simp
      rw [hall]
    rw [hprod_all]
    have hwt := abs_pureGeomWalkWeight_le_prod_edgeKernel D p3 γ
    calc
      |D.pureGeomWalkWeight R p3 γ| *
          ((∏ p ∈ stateList D (γ 0), |ν p|) *
            |firstExcessChainFrom (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ
              cap (2 * R) le_rfl ∅ (stateList D (γ 0))|)
          ≤ (∏ k : Fin (2 * R), |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
              ((∏ p ∈ stateList D (γ 0), |ν p|) *
                |firstExcessChainFrom (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ
                  cap (2 * R) le_rfl ∅ (stateList D (γ 0))|) :=
            mul_le_mul_of_nonneg_right hwt
              (mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (abs_nonneg _))
      _ = (∏ p ∈ stateList D (γ 0), |ν p|) *
            ((∏ k : Fin (2 * R), |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
              |firstExcessChainFrom (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ
                cap (2 * R) le_rfl ∅ (stateList D (γ 0))|) := by ring
  refine htri.trans ?_
  have hmaps : ∀ γ ∈ D.allClosedWalks R, γ 0 ∈ D.rootFiber := by
    intro γ hγ
    classical
    exact (Finset.mem_filter.mp hγ).2.1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : Fin (2 * R + 1) → D.State => γ 0) hmaps]
  have hper_s0 : ∀ s₀ ∈ D.rootFiber,
      (∑ γ ∈ (D.allClosedWalks R).filter (fun γ => γ 0 = s₀),
        (∏ p ∈ stateList D (γ 0), |ν p|) *
          ((∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1),
              |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
            |firstExcessChainFrom (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ
              cap (2 * R) le_rfl ∅ (stateList D (γ 0))|)) ≤
      (∏ p ∈ stateList D s₀, |ν p|) *
        ((4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * B_G_big ^ (2 * R + 1) * B_O_mem ^ (2 * R)) := by
    intro s₀ _
    have hcongr :
        (∑ γ ∈ (D.allClosedWalks R).filter (fun γ => γ 0 = s₀),
          (∏ p ∈ stateList D (γ 0), |ν p|) *
            ((∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1),
                |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
              |firstExcessChainFrom (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ
                cap (2 * R) le_rfl ∅ (stateList D (γ 0))|)) =
        (∏ p ∈ stateList D s₀, |ν p|) *
          ∑ γ ∈ (D.allClosedWalks R).filter (fun γ => γ 0 = s₀),
            (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1),
              |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
            |firstExcessChainFrom (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ
              cap (2 * R) le_rfl ∅ (stateList D s₀)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun γ hγ => ?_)
      have h0 : γ 0 = s₀ := (Finset.mem_filter.mp hγ).2
      simp only [h0]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    have hsub :
        (D.allClosedWalks R).filter (fun γ => γ 0 = s₀) ⊆
        Finset.univ.filter (fun γ : Fin (2 * R + 1) → D.State =>
          ∀ i : Fin (2 * R + 1), i.1 ≤ 2 * R - 2 * R → γ i = s₀) := by
      intro γ hγ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hi0]; exact (Finset.mem_filter.mp hγ).2
    have hbridge := (walk_sum_full_and_excess_le_markov D (cap := cap) ν ϑ (2 * R) le_rfl s₀
      ∅ (stateList D s₀)).2
    have hmk := markovExcessBound_le D (cap := cap) hR ν ϑ hβ hv₀ hϑ hη_le hVmin_pos hVmin
      hStot hSband hSband_nn hschur hKgeom_nn hKgeom_fwd hKgeom_adj
      (2 * R) le_rfl s₀ ∅ (stateList D s₀)
    have h4R : (2 * ((2 * R : ℕ) : ℝ)) = 4 * (R : ℝ) := by push_cast; ring
    simp only [Finset.card_empty, pow_zero, mul_one, h4R] at hmk
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
      mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (abs_nonneg _))).trans
      (hbridge.trans hmk)
  refine (Finset.sum_le_sum hper_s0).trans ?_
  rw [← Finset.sum_mul]
  have hinit := sum_rootFiber_init_prod_le D ν hSband
  have hBG_nn : 0 ≤ B_G_big := le_of_lt (Real.exp_pos _)
  have hBO_nn : 0 ≤ B_O_mem := le_trans (by dsimp [B_O_keep]; positivity) (le_max_right _ _)
  calc
    (∑ s₀ ∈ D.rootFiber, ∏ p ∈ stateList D s₀, |ν p|) *
        ((4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * B_G_big ^ (2 * R + 1) * B_O_mem ^ (2 * R))
        ≤ B_init * ((4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * B_G_big ^ (2 * R + 1) * B_O_mem ^ (2 * R)) :=
          mul_le_mul_of_nonneg_right hinit (by positivity)
    _ = (4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * B_init * B_G_big ^ (2 * R + 1) * B_O_mem ^ (2 * R) := by
          ring

/-- Same bound including the exterior product `∏ p, bp' p` from
`operator_MR_ref_eq_rank_split_add_firstExcess`, when `0 ≤ bp' p ≤ 1` for all `p`. -/
theorem reflected_first_excess_tail_with_ext_prod_le {R cap : ℕ} (hR : 1 ≤ R)
    (p3 : ℝ × ℝ × ℝ) (ν bp' : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (hbp : ∀ p : D.PrimeElt, 0 ≤ bp' p ∧ bp' p ≤ 1)
    {β v₀ η_max V_min S_tot S_band K_geom_row : ℝ}
    (hβ : 1 < β) (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hη_le : ∀ j : Fin (2 * R + 1), |D.eta' R j| ≤ η_max)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band)
    (hschur : ∀ j : Fin (2 * R + 1),
      |1 - D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2 + |D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀ ≤ 1)
    (hKgeom_nn : 0 ≤ K_geom_row)
    (hKgeom_fwd : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z, p') (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc))| ≤
          K_geom_row)
    (hKgeom_adj : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) (z, p')| ≤
          K_geom_row) :
    let v_big : ℝ := β * Real.exp 1 * v₀
    let B_init : ℝ := S_band ^ (K * (J + 1))
    let B_G_big : ℝ := Real.exp (v_big * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
    let B_O_full : ℝ :=
      K_geom_row * (1 + v_big) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K *
        (2 * (4 * (K : ℝ) * (R : ℝ)) ^ K)
    let B_O_keep : ℝ :=
      K_geom_row * (1 + v_big) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K
    let B_O_mem : ℝ := max B_O_full B_O_keep
    let atLine := fun γ (p : D.PrimeElt) j => projLineOf p.1 (D.walkZ (R := R) γ j)
    |(∏ p : D.PrimeElt, bp' p) *
      ∑ γ ∈ D.allClosedWalks R, D.pureGeomWalkWeight R p3 γ *
        firstExcessMatrixElement (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ cap| ≤
    (4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * B_init * B_G_big ^ (2 * R + 1) * B_O_mem ^ (2 * R) := by
  intro v_big B_init B_G_big B_O_full B_O_keep B_O_mem atLine
  rw [abs_mul]
  have hprod_le1 : |∏ p : D.PrimeElt, bp' p| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg (fun p _ => (hbp p).1))]
    exact Finset.prod_le_one (fun p _ => (hbp p).1) (fun p _ => (hbp p).2)
  have htail := reflected_first_excess_tail_le D (cap := cap) hR p3 ν ϑ hβ hv₀ hϑ hη_le
    hVmin_pos hVmin hStot hSband hSband_nn hschur hKgeom_nn hKgeom_fwd hKgeom_adj
  calc
    |∏ p : D.PrimeElt, bp' p| * |_|
        ≤ 1 * |_| := mul_le_mul_of_nonneg_right hprod_le1 (abs_nonneg _)
    _ = |_| := one_mul _
    _ ≤ _ := htail

end DyadFirstExcess

/-! ## Section 7: Budget Discharge (`hEmem`) & Concrete Parameter Checks (`K = 26`, `K = 8`) -/

/-- **Algebraic `hEmem` Budget Discharge:**
whenever the memory cap satisfies
`(cap + 1) * log β ≥ log (4 * R) + log_Binit + (2 * R + 1) * C_G + 2 * R * (C_star + E_mom) * log L`,
the first-excess tail bound is at most `L ^ (-(2 * R * E_mom))`. -/
theorem first_excess_budget_of_cap {R cap : ℕ} (hR : 1 ≤ R)
    {L β B_init B_G_big B_O_mem log_Binit C_G C_star E_mom : ℝ}
    (hL : 1 < L) (hβ : 1 < β)
    (hBinit_le : B_init ≤ Real.exp log_Binit)
    (hBG_nn : 0 ≤ B_G_big) (hBG_le : B_G_big ≤ Real.exp C_G)
    (hBO_nn : 0 ≤ B_O_mem) (hBO_le : B_O_mem ≤ L ^ C_star)
    (hcap_budget :
      Real.log (4 * (R : ℝ)) + log_Binit + ((2 * R + 1 : ℕ) : ℝ) * C_G +
        (2 * (R : ℝ)) * (C_star + E_mom) * Real.log L ≤
      ((cap + 1 : ℕ) : ℝ) * Real.log β) :
    (4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * B_init * B_G_big ^ (2 * R + 1) * B_O_mem ^ (2 * R) ≤
      L ^ (-(2 * (R : ℝ) * E_mom)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hR
  have hL_pos : 0 < L := lt_trans zero_lt_one hL
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ
  have h4R_pos : (0 : ℝ) < 4 * (R : ℝ) := by positivity
  have h4R_eq : 4 * (R : ℝ) = Real.exp (Real.log (4 * (R : ℝ))) := (Real.exp_log h4R_pos).symm
  have hβ_eq : β⁻¹ ^ (cap + 1) = Real.exp (-(((cap + 1 : ℕ) : ℝ) * Real.log β)) := by
    rw [inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hβ_pos]
  have hBG_pow : B_G_big ^ (2 * R + 1) ≤ Real.exp (((2 * R + 1 : ℕ) : ℝ) * C_G) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hBG_nn hBG_le _
  have hBO_pow : B_O_mem ^ (2 * R) ≤ Real.exp ((2 * (R : ℝ)) * C_star * Real.log L) := by
    have h1 : B_O_mem ^ (2 * R) ≤ (L ^ C_star) ^ (2 * R) := pow_le_pow_left₀ hBO_nn hBO_le _
    have h2 : (L ^ C_star) ^ (2 * R) = Real.exp ((2 * (R : ℝ)) * C_star * Real.log L) := by
      rw [Real.rpow_def_of_pos hL_pos, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    linarith
  have hrhs_eq : L ^ (-(2 * (R : ℝ) * E_mom)) = Real.exp (-(2 * (R : ℝ) * E_mom * Real.log L)) := by
    rw [Real.rpow_def_of_pos hL_pos]; congr 1; ring
  have hprod_le :
      (4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * B_init * B_G_big ^ (2 * R + 1) * B_O_mem ^ (2 * R) ≤
      Real.exp (Real.log (4 * (R : ℝ))) *
        Real.exp (-(((cap + 1 : ℕ) : ℝ) * Real.log β)) *
        Real.exp log_Binit *
        Real.exp (((2 * R + 1 : ℕ) : ℝ) * C_G) *
        Real.exp ((2 * (R : ℝ)) * C_star * Real.log L) := by
    rw [← h4R_eq, ← hβ_eq]
    have h1 : (4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * B_init ≤
        (4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * Real.exp log_Binit :=
      mul_le_mul_of_nonneg_left hBinit_le (by positivity)
    have h2 : (4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * B_init * B_G_big ^ (2 * R + 1) ≤
        (4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * Real.exp log_Binit *
          Real.exp (((2 * R + 1 : ℕ) : ℝ) * C_G) :=
      mul_le_mul h1 hBG_pow (by positivity) (by positivity)
    exact mul_le_mul h2 hBO_pow (by positivity) (by positivity)
  refine hprod_le.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hrhs_eq]
  apply Real.exp_le_exp.mpr
  linarith

/-- **Concrete `K = 26` (`Ω = 27`) First-Excess Parameter Verification:**
checks all exponent margins at `η = 0.495`, `b = 0.498`, `γ_M = 0.996`, `A₀ = 7`, `E_mom = 5.75`,
`C_* = 48`, `β = 2`, and checks that `concrete_schur_weights_rho_half` (`ϑ = 9/10`, `v₀ = 5`)
automatically satisfies the Schur condition for EVERY `v ≥ 5` (hence both `w(k)` and `v_big = 2 e · 5`). -/
theorem omega27_first_excess_parameters_check :
    let K : ℕ := 26
    let A₀ : ℝ := 7
    let η : ℝ := 0.495
    let b : ℝ := 0.498
    let γ_M : ℝ := 0.996
    let C_star : ℝ := 48
    (3 * A₀ + (K : ℝ) * max b γ_M < C_star) ∧
    (η < γ_M) ∧
    (b < γ_M) ∧
    (0.498 ≤ γ_M - b) ∧
    (0.501 ≤ γ_M - η) ∧
    (∀ v : ℝ, (5 : ℝ) ≤ v →
      (1 / 2 : ℝ) / ((9 / 10 : ℝ) ^ 2) + (1 - 1 / 2 : ℝ) / ((9 / 10 : ℝ) * v) ≤ 1 ∧
      Real.sqrt (1 / 2 : ℝ) / ((9 / 10 : ℝ) ^ 2) +
        (1 - Real.sqrt (1 / 2 : ℝ)) / ((9 / 10 : ℝ) * v) ≤ 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro v hv
  have h5 := concrete_schur_weights_rho_half
  have h5_pos : (0 : ℝ) < (9 / 10 : ℝ) * 5 := by norm_num
  have hmul : (9 / 10 : ℝ) * 5 ≤ (9 / 10 : ℝ) * v := by linarith
  have hsqrt_le1 : Real.sqrt (1 / 2 : ℝ) ≤ 1 := by
    calc Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by norm_num)
      _ = 1 := Real.sqrt_one
  constructor
  · have hd : (1 - 1 / 2 : ℝ) / ((9 / 10 : ℝ) * v) ≤ (1 - 1 / 2 : ℝ) / ((9 / 10 : ℝ) * 5) :=
      div_le_div_of_nonneg_left (by norm_num) h5_pos hmul
    linarith [h5.1]
  · have hd : (1 - Real.sqrt (1 / 2 : ℝ)) / ((9 / 10 : ℝ) * v) ≤
        (1 - Real.sqrt (1 / 2 : ℝ)) / ((9 / 10 : ℝ) * 5) :=
      div_le_div_of_nonneg_left (by linarith) h5_pos hmul
    linarith [h5.2]

/-- **Concrete `K = 8` (`Ω = 9`) First-Excess Parameter Verification:**
checks that the same two-weight Markov bound also discharges `hEmem` at the sharpened `Ω = 9`
parameters (`η = 0.980`, `b = 0.983`, `γ_M = 0.988`, `A₀ = 5`, `C_* = 23`), where `γ_M - b = 0.005 > 0`
and `3 * A₀ + K * γ_M = 22.904 < 23`. -/
theorem omega9_first_excess_parameters_check :
    let K : ℕ := 8
    let A₀ : ℝ := 5
    let η : ℝ := 0.980
    let b : ℝ := 0.983
    let γ_M : ℝ := 0.988
    let C_star : ℝ := 23
    (3 * A₀ + (K : ℝ) * max b γ_M < C_star) ∧
    (η < b) ∧
    (b < γ_M) ∧
    (0.005 ≤ γ_M - b) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Axiom Audit -/

#print axioms one_add_pow_mul_inv_pow_le
#print axioms applyGlobalGAbs_exp_bound
#print axioms stepGlobalOAbs_bound
#print axioms markovFullBound_le
#print axioms markovExcessBound_le
#print axioms reflected_first_excess_tail_le
#print axioms reflected_first_excess_tail_with_ext_prod_le
#print axioms first_excess_budget_of_cap
#print axioms omega27_first_excess_parameters_check
#print axioms omega9_first_excess_parameters_check

end
end FirstExcess
end Goldbach.ReturnMomentHistory

