import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Good-State Measure Bounds (4.26)–(4.31) and 2D Lattice-Box Reduction (4.126)–(4.128)

This file formalizes two core analytic/geometric inputs from Lü–Wang–Wu (v2) as used
uniformly at determinant `N` for the `Ω(N - p) = 27` (`K = 26`) minor-arc return-moment
bound in `paper/main.tex` §4.4–§4.5:

1. **Section 1: Good-State Lebesgue Measure Bounds `(4.26)–(4.31)` on `[0, 1)`**
   - Exact Lebesgue measure `volume {r ∈ [0, 1) | ‖m r‖ ≤ ε} = 2ε` for `m ≠ 0`, `0 ≤ ε ≤ 1/2`,
     and upper bound `≤ 2ε` for all `ε ≥ 0` (`volume_distZ_mul_le`, `volume_distZ_mul_eq`).
   - Union bound `(4.26)` / `(4.28)` for small multiples of `D ∈ D_set` (`volume_bad_426_le`,
     `volume_bad_428_bound`).
   - Lebesgue integral bound for the bad-pair indicator average `F_I(r)` (`lintegral_FI_le`)
     and Markov's inequality `(4.27)` / `(4.29)` (`volume_bad_427_le`).
   - Exact geometric spacing and `K = 26` onset inequality `L^{1/27000} ≥ 17` for `(4.30)`
     (`good_state_430_omega27_spacing`, `good_state_430_exponent_bound`), total exceptional
     measure `(4.31)` over all `2^K - 1` nonempty subsets (`good_state_431_total_bound`),
     and uniform punctured prime-band mass preservation (`punctured_mass_diff_le`).

2. **Section 2: Banded Block Structure & 2D Minkowski Lattice-Box Reduction `(4.126)–(4.128)`**
   - Tridiagonal/banded block index change `|b' - b| ≤ 1` across steps of bounded determinant
     (`banded_block_step_le`).
   - Existence and primitivity of the first successive minimum `λ` of the 2D lattice
     `{(ℓ/Y, h + ℓ α) : (ℓ, h) ∈ ℤ²}` via Dirichlet approximation (`lattice_first_minimum_exists`).
   - Two-sided bound `Y^{-4/5} ≤ λ ≤ 2 Y^{-1/2}` under good-state condition `(4.26)`
     (`lattice_first_minimum_bounds`).
   - Unimodular (`det B = 1`) reduced basis `B` mapping any box `max(|ℓ/Y|, |h + ℓ α|) ≤ C_box`
     bijectively into integer coordinates `|k₁| ≤ A' = 5 C_box / λ`, `|k₂| ≤ B' = 2 C_box Y λ`
     with `A' B' = 10 C_box² Y`, `A' ∈ [5/2 C_box Y^{1/2}, 5 C_box Y^{4/5}]`, and
     `B' ∈ [2 C_box Y^{1/5}, 4 C_box Y^{1/2}]` (`minkowski_2d_lattice_box`).

Every theorem is proved from first principles using only Mathlib and standard Lean axioms.
-/

open scoped BigOperators
open MeasureTheory

namespace GoodStateAndLatticeBox

/-!
## Section 1: Good-State Lebesgue Measure Estimates `(4.26)–(4.31)`
-/

/-- Distance from a real number `x` to the nearest integer, `‖x‖ = |x - round x|`. -/
noncomputable def distZ (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distZ_nonneg (x : ℝ) : 0 ≤ distZ x := abs_nonneg _

lemma distZ_le_half (x : ℝ) : distZ x ≤ 1 / 2 := abs_sub_round x

lemma distZ_le_abs_sub_int (x : ℝ) (n : ℤ) : distZ x ≤ |x - (n : ℝ)| := by
  by_cases h : (1 : ℝ) / 2 ≤ |x - (n : ℝ)|
  · exact le_trans (distZ_le_half x) h
  · push Not at h
    have hdiff : |(round x : ℝ) - (n : ℝ)| < 1 := by
      calc
        |(round x : ℝ) - (n : ℝ)| = |((round x : ℝ) - x) + (x - (n : ℝ))| := by ring_nf
        _ ≤ |(round x : ℝ) - x| + |x - (n : ℝ)| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x - (n : ℝ)| := by rw [abs_sub_comm]
        _ < 1 / 2 + 1 / 2 := add_lt_add_of_le_of_lt (distZ_le_half x) h
        _ = 1 := by norm_num
    have hcast : |((round x - n : ℤ) : ℝ)| < (1 : ℝ) := by
      simpa [Int.cast_sub] using hdiff
    have hint : |round x - n| < 1 := by exact_mod_cast hcast
    rw [abs_lt] at hint
    have heq : round x = n := by omega
    simp [distZ, heq]

lemma distZ_neg (x : ℝ) : distZ (-x) = distZ x := by
  apply le_antisymm
  · calc
      distZ (-x) ≤ |-x - ((-(round x) : ℤ) : ℝ)| := distZ_le_abs_sub_int (-x) (-(round x))
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distZ x := by rw [abs_neg]; rfl
  · calc
      distZ x ≤ |x - ((-(round (-x)) : ℤ) : ℝ)| := distZ_le_abs_sub_int x (-(round (-x)))
      _ = |-((-x) - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distZ (-x) := by rw [abs_neg]; rfl

lemma distZ_le_iff_exists_int (x ε : ℝ) : distZ x ≤ ε ↔ ∃ n : ℤ, |x - (n : ℝ)| ≤ ε := by
  constructor
  · intro h
    exact ⟨round x, h⟩
  · rintro ⟨n, hn⟩
    exact le_trans (distZ_le_abs_sub_int x n) hn

lemma distZ_mul_natAbs (m : ℤ) (r : ℝ) :
    distZ ((m : ℝ) * r) = distZ ((m.natAbs : ℝ) * r) := by
  rcases le_or_gt 0 m with hm | hm
  · have hnat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm
    have hcast : (m.natAbs : ℝ) = (m : ℝ) := by rw [← Int.cast_natCast, hnat]
    rw [hcast]
  · have hnat : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_lt hm)
    have hcast : (m.natAbs : ℝ) = -(m : ℝ) := by rw [← Int.cast_natCast, hnat, Int.cast_neg]
    rw [hcast, neg_mul, distZ_neg]

/-- The subset of `[0, 1)` where `‖k r‖ ≤ ε`. -/
def smallDistSet (k : ℕ) (ε : ℝ) : Set ℝ :=
  {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((k : ℝ) * r) ≤ ε}

/-- Finite union of intervals matching `smallDistSet k ε` for `1 ≤ k` and `0 ≤ ε ≤ 1/2`. -/
def smallDistCover (k : ℕ) (ε : ℝ) : Set ℝ :=
  Set.Icc (0 : ℝ) (ε / (k : ℝ)) ∪
    (⋃ j ∈ Finset.Ico 1 k, Set.Icc (((j : ℝ) - ε) / (k : ℝ)) (((j : ℝ) + ε) / (k : ℝ))) ∪
    Set.Ico (((k : ℝ) - ε) / (k : ℝ)) 1

lemma smallDistSet_eq_cover {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hεhalf : ε ≤ 1 / 2) :
    smallDistSet k ε = smallDistCover k ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  ext r
  constructor
  · rintro ⟨⟨hr0, hr1⟩, hdist⟩
    rw [distZ_le_iff_exists_int] at hdist
    rcases hdist with ⟨n, hn⟩
    rw [abs_le] at hn
    have hkr_nonneg : 0 ≤ (k : ℝ) * r := mul_nonneg (le_of_lt hk_pos) hr0
    have hkr_lt : (k : ℝ) * r < (k : ℝ) := by
      calc
        (k : ℝ) * r < (k : ℝ) * 1 := mul_lt_mul_of_pos_left hr1 hk_pos
        _ = (k : ℝ) := mul_one _
    have hn_ge0 : (0 : ℤ) ≤ n := by
      by_contra hlt
      push Not at hlt
      have hle : n ≤ -1 := by omega
      have hle' : (n : ℝ) ≤ -1 := by exact_mod_cast hle
      linarith
    have hn_lek : n ≤ (k : ℤ) := by
      by_contra hgt
      push Not at hgt
      have hge : (k : ℤ) + 1 ≤ n := by omega
      have hge' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
      linarith
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Int.cast_zero, sub_zero] at hn
      left; left
      refine ⟨hr0, ?_⟩
      rw [le_div_iff₀ hk_pos]
      linarith
    · by_cases hnk : n = (k : ℤ)
      · subst hnk
        simp only [Int.cast_natCast] at hn
        right
        refine ⟨?_, hr1⟩
        rw [div_le_iff₀ hk_pos]
        linarith
      · left; right
        rw [Set.mem_iUnion₂]
        refine ⟨n.toNat, ?_, ?_, ?_⟩
        · rw [Finset.mem_Ico]
          omega
        · have hn_cast : (n.toNat : ℝ) = (n : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hn_ge0
          rw [hn_cast, div_le_iff₀ hk_pos]
          linarith
        · have hn_cast : (n.toNat : ℝ) = (n : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hn_ge0
          rw [hn_cast, le_div_iff₀ hk_pos]
          linarith
  · intro hr
    rcases hr with (hr0 | hrj) | hrk
    · rcases hr0 with ⟨hr_ge, hr_le⟩
      have hkr_le : (k : ℝ) * r ≤ ε := by
        have := (le_div_iff₀ hk_pos).mp hr_le
        linarith
      have hr_lt1 : r < 1 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        calc
          r ≤ ε / (k : ℝ) := hr_le
          _ ≤ (1 / 2) / 1 := div_le_div₀ (by norm_num) hεhalf zero_lt_one hk1
          _ < 1 := by norm_num
      refine ⟨⟨hr_ge, hr_lt1⟩, ?_⟩
      rw [distZ_le_iff_exists_int]
      refine ⟨0, ?_⟩
      rw [Int.cast_zero, sub_zero, abs_of_nonneg (mul_nonneg (le_of_lt hk_pos) hr_ge)]
      exact hkr_le
    · rw [Set.mem_iUnion₂] at hrj
      rcases hrj with ⟨j, hj, hr_lo, hr_hi⟩
      rw [Finset.mem_Ico] at hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj.2)
      have hr_ge0 : 0 ≤ r := by
        have hnum : 0 ≤ (j : ℝ) - ε := by linarith
        exact le_trans (div_nonneg hnum (le_of_lt hk_pos)) hr_lo
      have hr_lt1 : r < 1 := by
        have hnum : (j : ℝ) + ε < (k : ℝ) := by linarith
        exact lt_of_le_of_lt hr_hi ((div_lt_one hk_pos).mpr hnum)
      refine ⟨⟨hr_ge0, hr_lt1⟩, ?_⟩
      rw [distZ_le_iff_exists_int]
      refine ⟨(j : ℤ), ?_⟩
      rw [Int.cast_natCast, abs_le]
      have h1 := (div_le_iff₀ hk_pos).mp hr_lo
      have h2 := (le_div_iff₀ hk_pos).mp hr_hi
      constructor <;> linarith
    · rcases hrk with ⟨hr_lo, hr_lt1⟩
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hr_ge0 : 0 ≤ r := by
        have hnum : 0 ≤ (k : ℝ) - ε := by linarith
        exact le_trans (div_nonneg hnum (le_of_lt hk_pos)) hr_lo
      refine ⟨⟨hr_ge0, hr_lt1⟩, ?_⟩
      rw [distZ_le_iff_exists_int]
      refine ⟨(k : ℤ), ?_⟩
      rw [Int.cast_natCast, abs_le]
      have h1 := (div_le_iff₀ hk_pos).mp hr_lo
      have h2 : (k : ℝ) * r < (k : ℝ) := by
        calc
          (k : ℝ) * r < (k : ℝ) * 1 := mul_lt_mul_of_pos_left hr_lt1 hk_pos
          _ = (k : ℝ) := mul_one _
      constructor <;> linarith

lemma smallDistSet_mul_measurableSet (m : ℤ) (ε : ℝ) :
    MeasurableSet {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((m : ℝ) * r) ≤ ε} := by
  have heq : {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((m : ℝ) * r) ≤ ε} =
      smallDistSet m.natAbs ε := by
    ext r
    simp [smallDistSet, distZ_mul_natAbs]
  rw [heq]
  by_cases hε0 : ε < 0
  · have hemp : smallDistSet m.natAbs ε = ∅ := by
      ext r
      simp only [smallDistSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hle⟩
      linarith [distZ_nonneg ((m.natAbs : ℝ) * r)]
    rw [hemp]
    exact MeasurableSet.empty
  · push Not at hε0
    by_cases hm0 : m = 0
    · subst hm0
      have hfull : smallDistSet 0 ε = Set.Ico (0 : ℝ) 1 := by
        ext r
        simp only [smallDistSet, Set.mem_setOf_eq, Nat.cast_zero, zero_mul, and_iff_left_iff_imp]
        intro _
        have h0 : distZ 0 = 0 := by
          apply le_antisymm
          · simpa using distZ_le_abs_sub_int 0 0
          · exact distZ_nonneg 0
        rw [h0]
        exact hε0
      rw [Int.natAbs_zero, hfull]
      exact measurableSet_Ico
    · by_cases hεhalf : ε ≤ 1 / 2
      · have hk : 1 ≤ m.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hm0)
        rw [smallDistSet_eq_cover hk hεhalf]
        unfold smallDistCover
        refine ((measurableSet_Icc.union ?_).union measurableSet_Ico)
        exact Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc)
      · push Not at hεhalf
        have hfull : smallDistSet m.natAbs ε = Set.Ico (0 : ℝ) 1 := by
          ext r
          simp only [smallDistSet, Set.mem_setOf_eq, and_iff_left_iff_imp]
          intro _
          exact le_trans (distZ_le_half _) (le_of_lt hεhalf)
        rw [hfull]
        exact measurableSet_Ico

/-- Upper bound on the Lebesgue measure of `{r ∈ [0, 1) | ‖m r‖ ≤ ε}` for `m ≠ 0`, `ε ≥ 0`. -/
theorem volume_distZ_mul_le {m : ℤ} (hm : m ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    volume {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((m : ℝ) * r) ≤ ε} ≤ ENNReal.ofReal (2 * ε) := by
  by_cases hεhalf : ε ≤ 1 / 2
  · have hk : 1 ≤ m.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hm)
    have hk_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
    have heq : {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((m : ℝ) * r) ≤ ε} =
        smallDistCover m.natAbs ε := by
      rw [← smallDistSet_eq_cover hk hεhalf]
      ext r
      simp [smallDistSet, distZ_mul_natAbs]
    rw [heq]
    unfold smallDistCover
    have h1 := measure_union_le (μ := volume)
      (Set.Icc (0 : ℝ) (ε / (m.natAbs : ℝ)) ∪
        ⋃ j ∈ Finset.Ico 1 m.natAbs,
          Set.Icc (((j : ℝ) - ε) / (m.natAbs : ℝ)) (((j : ℝ) + ε) / (m.natAbs : ℝ)))
      (Set.Ico (((m.natAbs : ℝ) - ε) / (m.natAbs : ℝ)) 1)
    have h2 := measure_union_le (μ := volume)
      (Set.Icc (0 : ℝ) (ε / (m.natAbs : ℝ)))
      (⋃ j ∈ Finset.Ico 1 m.natAbs,
        Set.Icc (((j : ℝ) - ε) / (m.natAbs : ℝ)) (((j : ℝ) + ε) / (m.natAbs : ℝ)))
    have h3 := measure_biUnion_finset_le (μ := volume) (Finset.Ico 1 m.natAbs)
      (fun j => Set.Icc (((j : ℝ) - ε) / (m.natAbs : ℝ)) (((j : ℝ) + ε) / (m.natAbs : ℝ)))
    have hmid :
        ∑ j ∈ Finset.Ico 1 m.natAbs,
          volume (Set.Icc (((j : ℝ) - ε) / (m.natAbs : ℝ)) (((j : ℝ) + ε) / (m.natAbs : ℝ))) =
          ENNReal.ofReal (((m.natAbs - 1 : ℕ) : ℝ) * (2 * ε / (m.natAbs : ℝ))) := by
      have hterm : ∀ j ∈ Finset.Ico 1 m.natAbs,
          volume (Set.Icc (((j : ℝ) - ε) / (m.natAbs : ℝ)) (((j : ℝ) + ε) / (m.natAbs : ℝ))) =
            ENNReal.ofReal (2 * ε / (m.natAbs : ℝ)) := by
        intro j _
        rw [Real.volume_Icc]
        congr 1
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hleft : volume (Set.Icc (0 : ℝ) (ε / (m.natAbs : ℝ))) =
        ENNReal.ofReal (ε / (m.natAbs : ℝ)) := by
      rw [Real.volume_Icc, sub_zero]
    have hright : volume (Set.Ico (((m.natAbs : ℝ) - ε) / (m.natAbs : ℝ)) 1) =
        ENNReal.ofReal (ε / (m.natAbs : ℝ)) := by
      rw [Real.volume_Ico]
      congr 1
      field_simp [ne_of_gt hk_pos]
      ring
    have hsum_real :
        ε / (m.natAbs : ℝ) +
          ((m.natAbs - 1 : ℕ) : ℝ) * (2 * ε / (m.natAbs : ℝ)) +
          ε / (m.natAbs : ℝ) = 2 * ε := by
      have hcast : ((m.natAbs - 1 : ℕ) : ℝ) = (m.natAbs : ℝ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      rw [hcast]
      field_simp [ne_of_gt hk_pos]
      ring
    calc
      volume (Set.Icc (0 : ℝ) (ε / (m.natAbs : ℝ)) ∪
          (⋃ j ∈ Finset.Ico 1 m.natAbs,
            Set.Icc (((j : ℝ) - ε) / (m.natAbs : ℝ)) (((j : ℝ) + ε) / (m.natAbs : ℝ))) ∪
          Set.Ico (((m.natAbs : ℝ) - ε) / (m.natAbs : ℝ)) 1)
          ≤ volume (Set.Icc (0 : ℝ) (ε / (m.natAbs : ℝ))) +
              volume (⋃ j ∈ Finset.Ico 1 m.natAbs,
                Set.Icc (((j : ℝ) - ε) / (m.natAbs : ℝ)) (((j : ℝ) + ε) / (m.natAbs : ℝ))) +
              volume (Set.Ico (((m.natAbs : ℝ) - ε) / (m.natAbs : ℝ)) 1) :=
            le_trans h1 (add_le_add_left h2 _)
      _ ≤ volume (Set.Icc (0 : ℝ) (ε / (m.natAbs : ℝ))) +
            (∑ j ∈ Finset.Ico 1 m.natAbs,
              volume (Set.Icc (((j : ℝ) - ε) / (m.natAbs : ℝ)) (((j : ℝ) + ε) / (m.natAbs : ℝ)))) +
            volume (Set.Ico (((m.natAbs : ℝ) - ε) / (m.natAbs : ℝ)) 1) :=
            add_le_add_left (add_le_add_right h3 _) _
      _ = ENNReal.ofReal (ε / (m.natAbs : ℝ)) +
            ENNReal.ofReal (((m.natAbs - 1 : ℕ) : ℝ) * (2 * ε / (m.natAbs : ℝ))) +
            ENNReal.ofReal (ε / (m.natAbs : ℝ)) := by
            rw [hleft, hmid, hright]
      _ = ENNReal.ofReal (ε / (m.natAbs : ℝ) +
            ((m.natAbs - 1 : ℕ) : ℝ) * (2 * ε / (m.natAbs : ℝ)) +
            ε / (m.natAbs : ℝ)) := by
            rw [← ENNReal.ofReal_add (div_nonneg hε (le_of_lt hk_pos))
                  (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (le_of_lt hk_pos))),
                ← ENNReal.ofReal_add
                  (add_nonneg (div_nonneg hε (le_of_lt hk_pos))
                    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (le_of_lt hk_pos))))
                  (div_nonneg hε (le_of_lt hk_pos))]
      _ = ENNReal.ofReal (2 * ε) := by rw [hsum_real]
  · push Not at hεhalf
    calc
      volume {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((m : ℝ) * r) ≤ ε}
          ≤ volume (Set.Ico (0 : ℝ) 1) := measure_mono (fun _ hr => hr.1)
      _ = ENNReal.ofReal (1 - 0) := Real.volume_Ico
      _ ≤ ENNReal.ofReal (2 * ε) := ENNReal.ofReal_le_ofReal (by linarith)

/-- Exact Lebesgue measure `volume {r ∈ [0, 1) | ‖m r‖ ≤ ε} = 2ε` for `m ≠ 0` and `0 ≤ ε ≤ 1/2`. -/
theorem volume_distZ_mul_eq {m : ℤ} (hm : m ≠ 0) {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2) :
    volume {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((m : ℝ) * r) ≤ ε} = ENNReal.ofReal (2 * ε) := by
  apply le_antisymm (volume_distZ_mul_le hm hε0)
  have hk : 1 ≤ m.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hm)
  have hk_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  let k : ℕ := m.natAbs
  have hk_ne0 : k ≠ 0 := by omega
  let f : ℕ → Set ℝ := fun j =>
    if j = 0 then Set.Ioo (0 : ℝ) (ε / (k : ℝ))
    else if j = k then Set.Ioo (((k : ℝ) - ε) / (k : ℝ)) 1
    else Set.Ioo (((j : ℝ) - ε) / (k : ℝ)) (((j : ℝ) + ε) / (k : ℝ))
  have hsub : (⋃ j ∈ Finset.range (k + 1), f j) ⊆
      {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((m : ℝ) * r) ≤ ε} := by
    intro r hr
    rw [Set.mem_iUnion₂] at hr
    rcases hr with ⟨j, hj, hrj⟩
    have heq : {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((m : ℝ) * r) ≤ ε} = smallDistCover k ε := by
      rw [← smallDistSet_eq_cover hk hεhalf]
      ext x
      simp [smallDistSet, distZ_mul_natAbs]
    rw [heq]
    unfold smallDistCover
    by_cases hj0 : j = 0
    · simp only [f, hj0, ↓reduceIte] at hrj
      left; left
      exact ⟨le_of_lt hrj.1, le_of_lt hrj.2⟩
    · by_cases hjk : j = k
      · simp only [f, hjk, hk_ne0, ↓reduceIte] at hrj
        right
        exact ⟨le_of_lt hrj.1, hrj.2⟩
      · simp only [f, hj0, hjk, ↓reduceIte] at hrj
        left; right
        rw [Set.mem_iUnion₂]
        refine ⟨j, ?_, le_of_lt hrj.1, le_of_lt hrj.2⟩
        rw [Finset.mem_Ico]
        rw [Finset.mem_range] at hj
        omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ) f := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have hf_sub : ∀ j < k + 1, f j ⊆
        Set.Ioo (((j : ℝ) - ε) / (k : ℝ)) (((j : ℝ) + ε) / (k : ℝ)) := by
      intro j hj x hx
      by_cases hj0 : j = 0
      · subst hj0
        simp only [f, ↓reduceIte] at hx
        refine ⟨?_, ?_⟩
        · have : ((0 : ℝ) - ε) / (k : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hk_pos)
          linarith [hx.1]
        · simpa using hx.2
      · by_cases hjk : j = k
        · subst hjk
          simp only [f, hj0, ↓reduceIte] at hx
          refine ⟨hx.1, ?_⟩
          have h1 : (1 : ℝ) ≤ ((k : ℝ) + ε) / (k : ℝ) := by
            rw [le_div_iff₀ hk_pos]
            linarith
          exact lt_of_lt_of_le hx.2 h1
        · simp only [f, hj0, hjk, ↓reduceIte] at hx
          exact hx
    refine Set.disjoint_left.mpr ?_
    intro x hxa hxb
    have hxa' := hf_sub a ha hxa
    have hxb' := hf_sub b hb hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      have hle : ((a : ℝ) + ε) / (k : ℝ) ≤ ((b : ℝ) - ε) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hk_pos)
      linarith [hxa'.2, hxb'.1]
    · have hba1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      have hle : ((b : ℝ) + ε) / (k : ℝ) ≤ ((a : ℝ) - ε) / (k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hk_pos)
      linarith [hxb'.2, hxa'.1]
  have hmeas : ∀ j ∈ Finset.range (k + 1), MeasurableSet (f j) := by
    intro j _
    dsimp only [f]
    split_ifs <;> exact measurableSet_Ioo
  have hvol_union : volume (⋃ j ∈ Finset.range (k + 1), f j) =
      ∑ j ∈ Finset.range (k + 1), volume (f j) :=
    measure_biUnion_finset hdisj hmeas
  have hvol_sum : ∑ j ∈ Finset.range (k + 1), volume (f j) = ENNReal.ofReal (2 * ε) := by
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range k, volume (f j) =
        (∑ x ∈ Finset.range (k - 1), volume (f (x + 1))) + volume (f 0) := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_lhs => rw [hk_eq]
      exact Finset.sum_range_succ' (fun j => volume (f j)) (k - 1)
    rw [hsplit]
    have h0 : volume (f 0) = ENNReal.ofReal (ε / (k : ℝ)) := by
      simp [f, Real.volume_Ioo]
    have hk_term : volume (f k) = ENNReal.ofReal (ε / (k : ℝ)) := by
      simp only [f, hk_ne0, ↓reduceIte, Real.volume_Ioo]
      congr 1
      field_simp [ne_of_gt hk_pos]
      ring
    have hmid : ∑ x ∈ Finset.range (k - 1), volume (f (x + 1)) =
        ENNReal.ofReal (((k - 1 : ℕ) : ℝ) * (2 * ε / (k : ℝ))) := by
      have hterm : ∀ x ∈ Finset.range (k - 1),
          volume (f (x + 1)) = ENNReal.ofReal (2 * ε / (k : ℝ)) := by
        intro x hx
        rw [Finset.mem_range] at hx
        have h1 : x + 1 ≠ 0 := by omega
        have h2 : x + 1 ≠ k := by omega
        simp only [f, h1, h2, ↓reduceIte, Real.volume_Ioo]
        congr 1
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hsum_real :
        ((k - 1 : ℕ) : ℝ) * (2 * ε / (k : ℝ)) + ε / (k : ℝ) + ε / (k : ℝ) = 2 * ε := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      rw [hcast]
      field_simp [ne_of_gt hk_pos]
      ring
    rw [hk_term, hmid, h0]
    rw [← ENNReal.ofReal_add
          (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (le_of_lt hk_pos)))
          (div_nonneg hε0 (le_of_lt hk_pos)),
        ← ENNReal.ofReal_add
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (le_of_lt hk_pos)))
            (div_nonneg hε0 (le_of_lt hk_pos)))
          (div_nonneg hε0 (le_of_lt hk_pos)),
        hsum_real]
  calc
    ENNReal.ofReal (2 * ε) = ∑ j ∈ Finset.range (k + 1), volume (f j) := hvol_sum.symm
    _ = volume (⋃ j ∈ Finset.range (k + 1), f j) := hvol_union.symm
    _ ≤ volume {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((m : ℝ) * r) ≤ ε} := measure_mono hsub

/-- LWW `(4.26)` / `(4.28)`: union bound on the bad set of `r ∈ [0, 1)` where some
`D ∈ Dset` and `1 ≤ ℓ ≤ Lmax` satisfy `‖ℓ D r‖ ≤ ε`. -/
theorem volume_bad_426_le (Dset : Finset ℤ) (hD0 : ∀ D ∈ Dset, D ≠ 0)
    (Lmax : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    volume {r ∈ Set.Ico (0 : ℝ) 1 |
      ∃ D ∈ Dset, ∃ ℓ ∈ Finset.Icc (1 : ℤ) (Lmax : ℤ),
        distZ ((ℓ * D : ℤ) * r) ≤ ε} ≤
      ENNReal.ofReal (2 * (Dset.card : ℝ) * (Lmax : ℝ) * ε) := by
  let S : Finset (ℤ × ℤ) := Dset ×ˢ Finset.Icc (1 : ℤ) (Lmax : ℤ)
  have hsub : {r ∈ Set.Ico (0 : ℝ) 1 |
      ∃ D ∈ Dset, ∃ ℓ ∈ Finset.Icc (1 : ℤ) (Lmax : ℤ),
        distZ ((ℓ * D : ℤ) * r) ≤ ε} ⊆
      ⋃ p ∈ S, {r ∈ Set.Ico (0 : ℝ) 1 | distZ (((p.2 * p.1 : ℤ) : ℝ) * r) ≤ ε} := by
    rintro r ⟨hr, D, hD, ℓ, hℓ, hdist⟩
    rw [Set.mem_iUnion₂]
    exact ⟨(D, ℓ), Finset.mem_product.mpr ⟨hD, hℓ⟩, hr, hdist⟩
  have hcard : S.card = Dset.card * Lmax := by
    rw [Finset.card_product, Int.card_Icc]
    have : ((Lmax : ℤ) + 1 - 1).toNat = Lmax := by omega
    rw [this]
  have hterm : ∀ p ∈ S,
      volume {r ∈ Set.Ico (0 : ℝ) 1 | distZ (((p.2 * p.1 : ℤ) : ℝ) * r) ≤ ε} ≤
        ENNReal.ofReal (2 * ε) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hD, hℓ⟩
    have hD_ne : p.1 ≠ 0 := hD0 p.1 hD
    have hℓ_ne : p.2 ≠ 0 := by
      rw [Finset.mem_Icc] at hℓ
      omega
    exact volume_distZ_mul_le (mul_ne_zero hℓ_ne hD_ne) hε
  calc
    volume {r ∈ Set.Ico (0 : ℝ) 1 |
        ∃ D ∈ Dset, ∃ ℓ ∈ Finset.Icc (1 : ℤ) (Lmax : ℤ),
          distZ ((ℓ * D : ℤ) * r) ≤ ε}
        ≤ volume (⋃ p ∈ S, {r ∈ Set.Ico (0 : ℝ) 1 | distZ (((p.2 * p.1 : ℤ) : ℝ) * r) ≤ ε}) :=
          measure_mono hsub
    _ ≤ ∑ p ∈ S, volume {r ∈ Set.Ico (0 : ℝ) 1 | distZ (((p.2 * p.1 : ℤ) : ℝ) * r) ≤ ε} :=
          measure_biUnion_finset_le S _
    _ ≤ ∑ _p ∈ S, ENNReal.ofReal (2 * ε) := Finset.sum_le_sum hterm
    _ = (S.card : ENNReal) * ENNReal.ofReal (2 * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((S.card : ℝ) * (2 * ε)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal (2 * (Dset.card : ℝ) * (Lmax : ℝ) * ε) := by
          rw [hcard, Nat.cast_mul]
          congr 1
          ring

/-- LWW `(4.28)` numeric specialization: when `#Dset ≤ (J + 1)^K`, `Lmax ≤ Y^{1/5}`,
and `ε = Y^{-7/10}`, the bad measure is at most `2 (J + 1)^K Y^{-1/2}`. -/
theorem volume_bad_428_bound (Dset : Finset ℤ) (hD0 : ∀ D ∈ Dset, D ≠ 0)
    (J K Lmax : ℕ) {Y : ℝ} (hY : 0 < Y)
    (hDcard : (Dset.card : ℝ) ≤ ((J + 1 : ℝ) ^ K))
    (hLmax : (Lmax : ℝ) ≤ Y ^ ((1 : ℝ) / 5)) :
    volume {r ∈ Set.Ico (0 : ℝ) 1 |
      ∃ D ∈ Dset, ∃ ℓ ∈ Finset.Icc (1 : ℤ) (Lmax : ℤ),
        distZ ((ℓ * D : ℤ) * r) ≤ Y ^ (-(7 : ℝ) / 10)} ≤
      ENNReal.ofReal (2 * ((J + 1 : ℝ) ^ K) * Y ^ (-(1 : ℝ) / 2)) := by
  have hε : 0 ≤ Y ^ (-(7 : ℝ) / 10) := le_of_lt (Real.rpow_pos_of_pos hY _)
  refine le_trans (volume_bad_426_le Dset hD0 Lmax hε) (ENNReal.ofReal_le_ofReal ?_)
  have hpow : Y ^ ((1 : ℝ) / 5) * Y ^ (-(7 : ℝ) / 10) = Y ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_add hY]
    congr 1
    norm_num
  have hprod : (Dset.card : ℝ) * (Lmax : ℝ) ≤ ((J + 1 : ℝ) ^ K) * Y ^ ((1 : ℝ) / 5) :=
    mul_le_mul hDcard hLmax (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)
  calc
    2 * (Dset.card : ℝ) * (Lmax : ℝ) * Y ^ (-(7 : ℝ) / 10)
        = 2 * ((Dset.card : ℝ) * (Lmax : ℝ)) * Y ^ (-(7 : ℝ) / 10) := by ring
    _ ≤ 2 * (((J + 1 : ℝ) ^ K) * Y ^ ((1 : ℝ) / 5)) * Y ^ (-(7 : ℝ) / 10) := by
          gcongr
    _ = 2 * ((J + 1 : ℝ) ^ K) * (Y ^ ((1 : ℝ) / 5) * Y ^ (-(7 : ℝ) / 10)) := by ring
    _ = 2 * ((J + 1 : ℝ) ^ K) * Y ^ (-(1 : ℝ) / 2) := by rw [hpow]

/-- Bad-pair event at shift `t` for a set `DZ` of distinct products: some distinct
`d₁, d₂ ∈ DZ` satisfy `‖(d₁ - d₂) t r‖ ≤ δ`. -/
def badPairSet (DZ : Finset ℤ) (t : ℤ) (δ : ℝ) : Set ℝ :=
  {r ∈ Set.Ico (0 : ℝ) 1 |
    ∃ d₁ ∈ DZ, ∃ d₂ ∈ DZ, d₁ ≠ d₂ ∧ distZ (((d₁ - d₂) * t : ℤ) * r) ≤ δ}

lemma badPairSet_eq_biUnion (DZ : Finset ℤ) (t : ℤ) (δ : ℝ) :
    badPairSet DZ t δ =
      ⋃ p ∈ (DZ ×ˢ DZ).filter (fun p => p.1 ≠ p.2),
        {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((((p.1 - p.2) * t : ℤ) : ℝ) * r) ≤ δ} := by
  ext r
  simp only [badPairSet, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨hr, d₁, hd₁, d₂, hd₂, hne, hdist⟩
    exact ⟨d₁, d₂, ⟨⟨hd₁, hd₂⟩, hne⟩, hr, hdist⟩
  · rintro ⟨d₁, d₂, ⟨⟨hd₁, hd₂⟩, hne⟩, hr, hdist⟩
    exact ⟨hr, d₁, hd₁, d₂, hd₂, hne, hdist⟩

lemma badPairSet_measurableSet (DZ : Finset ℤ) (t : ℤ) (δ : ℝ) :
    MeasurableSet (badPairSet DZ t δ) := by
  rw [badPairSet_eq_biUnion]
  exact Finset.measurableSet_biUnion _ (fun p _ => smallDistSet_mul_measurableSet ((p.1 - p.2) * t) δ)

lemma badPairSet_subset_Ico (DZ : Finset ℤ) (t : ℤ) (δ : ℝ) :
    badPairSet DZ t δ ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ hr => hr.1

lemma volume_badPairSet_le (DZ : Finset ℤ) {t : ℤ} (ht : t ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (badPairSet DZ t δ) ≤ ENNReal.ofReal (2 * δ * (DZ.card : ℝ) ^ 2) := by
  rw [badPairSet_eq_biUnion]
  let P := (DZ ×ˢ DZ).filter (fun p => p.1 ≠ p.2)
  have hcard : P.card ≤ DZ.card * DZ.card := by
    calc
      P.card ≤ (DZ ×ˢ DZ).card := Finset.card_filter_le _ _
      _ = DZ.card * DZ.card := Finset.card_product DZ DZ
  have hterm : ∀ p ∈ P,
      volume {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((((p.1 - p.2) * t : ℤ) : ℝ) * r) ≤ δ} ≤
        ENNReal.ofReal (2 * δ) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hmul : (p.1 - p.2) * t ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) ht
    exact volume_distZ_mul_le hmul hδ
  calc
    volume (⋃ p ∈ P, {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((((p.1 - p.2) * t : ℤ) : ℝ) * r) ≤ δ})
        ≤ ∑ p ∈ P, volume {r ∈ Set.Ico (0 : ℝ) 1 | distZ ((((p.1 - p.2) * t : ℤ) : ℝ) * r) ≤ δ} :=
          measure_biUnion_finset_le P _
    _ ≤ ∑ _p ∈ P, ENNReal.ofReal (2 * δ) := Finset.sum_le_sum hterm
    _ = (P.card : ENNReal) * ENNReal.ofReal (2 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((P.card : ℝ) * (2 * δ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * δ * (DZ.card : ℝ) ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hcard' : (P.card : ℝ) ≤ (DZ.card : ℝ) ^ 2 := by
            rw [sq]
            exact_mod_cast hcard
          nlinarith

/-- The weighted bad-pair average `F_I(r)` from LWW `(4.27)` valued in `ℝ≥0∞`. -/
noncomputable def FI_ennreal (DZ Tf : Finset ℤ) (w : ℤ → ℝ) (δ : ℝ) (r : ℝ) : ENNReal :=
  ∑ t ∈ Tf, (badPairSet DZ t δ).indicator (fun _ => ENNReal.ofReal (w t)) r

lemma FI_ennreal_measurable (DZ Tf : Finset ℤ) (w : ℤ → ℝ) (δ : ℝ) :
    Measurable (FI_ennreal DZ Tf w δ) := by
  unfold FI_ennreal
  refine Finset.measurable_sum Tf (fun t _ => ?_)
  exact measurable_const.indicator (badPairSet_measurableSet DZ t δ)

/-- LWW `(4.29)` integral step: `∫_{[0, 1)} F_I(r) dr ≤ 2 δ (#DZ)^2` for any probability
(or sub-probability) weight `w` supported on nonzero shifts `Tf`. -/
theorem lintegral_FI_le (DZ Tf : Finset ℤ) (w : ℤ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hTf : ∀ t ∈ Tf, t ≠ 0) (hw_nonneg : ∀ t ∈ Tf, 0 ≤ w t)
    (hw_sum : ∑ t ∈ Tf, w t ≤ 1) :
    ∫⁻ r in Set.Ico (0 : ℝ) 1, FI_ennreal DZ Tf w δ r ≤
      ENNReal.ofReal (2 * δ * (DZ.card : ℝ) ^ 2) := by
  unfold FI_ennreal
  rw [lintegral_finset_sum Tf (fun t _ => measurable_const.indicator (badPairSet_measurableSet DZ t δ))]
  have hterm : ∀ t ∈ Tf,
      ∫⁻ r in Set.Ico (0 : ℝ) 1,
          (badPairSet DZ t δ).indicator (fun _ => ENNReal.ofReal (w t)) r ≤
        ENNReal.ofReal (w t) * ENNReal.ofReal (2 * δ * (DZ.card : ℝ) ^ 2) := by
    intro t ht
    rw [lintegral_indicator (badPairSet_measurableSet DZ t δ), lintegral_const]
    have hres : (volume.restrict (Set.Ico (0 : ℝ) 1)).restrict (badPairSet DZ t δ) Set.univ =
        volume (badPairSet DZ t δ) := by
      rw [Measure.restrict_apply_univ, Measure.restrict_apply (badPairSet_measurableSet DZ t δ),
        Set.inter_eq_left.mpr (badPairSet_subset_Ico DZ t δ)]
    rw [hres]
    exact mul_le_mul_right (volume_badPairSet_le DZ (hTf t ht) hδ) _
  have hsum_ofReal : ∑ t ∈ Tf, ENNReal.ofReal (w t) = ENNReal.ofReal (∑ t ∈ Tf, w t) :=
    (ENNReal.ofReal_sum_of_nonneg hw_nonneg).symm
  calc
    ∑ t ∈ Tf, ∫⁻ r in Set.Ico (0 : ℝ) 1,
        (badPairSet DZ t δ).indicator (fun _ => ENNReal.ofReal (w t)) r
        ≤ ∑ t ∈ Tf, ENNReal.ofReal (w t) * ENNReal.ofReal (2 * δ * (DZ.card : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
    _ = (∑ t ∈ Tf, ENNReal.ofReal (w t)) * ENNReal.ofReal (2 * δ * (DZ.card : ℝ) ^ 2) := by
          rw [Finset.sum_mul]
    _ = ENNReal.ofReal (∑ t ∈ Tf, w t) * ENNReal.ofReal (2 * δ * (DZ.card : ℝ) ^ 2) := by
          rw [hsum_ofReal]
    _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal (2 * δ * (DZ.card : ℝ) ^ 2) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hw_sum) _
    _ = ENNReal.ofReal (2 * δ * (DZ.card : ℝ) ^ 2) := by simp

/-- LWW `(4.27)` / `(4.29)` Markov bound: the set of `r ∈ [0, 1)` where `F_I(r) ≥ η`
has Lebesgue measure at most `2 δ (#DZ)^2 / η`. -/
theorem volume_bad_427_le (DZ Tf : Finset ℤ) (w : ℤ → ℝ) {δ η : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 < η)
    (hTf : ∀ t ∈ Tf, t ≠ 0) (hw_nonneg : ∀ t ∈ Tf, 0 ≤ w t)
    (hw_sum : ∑ t ∈ Tf, w t ≤ 1) :
    volume {r ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal η ≤ FI_ennreal DZ Tf w δ r} ≤
      ENNReal.ofReal (2 * δ * (DZ.card : ℝ) ^ 2 / η) := by
  have hmarkov := mul_meas_ge_le_lintegral₀
    (μ := volume.restrict (Set.Ico (0 : ℝ) 1))
    (FI_ennreal_measurable DZ Tf w δ).aemeasurable (ENNReal.ofReal η)
  have hmeas_eq :
      (volume.restrict (Set.Ico (0 : ℝ) 1)) {r | ENNReal.ofReal η ≤ FI_ennreal DZ Tf w δ r} =
        volume {r ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal η ≤ FI_ennreal DZ Tf w δ r} := by
    rw [Measure.restrict_apply' measurableSet_Ico]
    congr 1
    ext r
    simp [Set.mem_inter_iff, and_comm]
  rw [hmeas_eq] at hmarkov
  have hbound : ENNReal.ofReal η *
      volume {r ∈ Set.Ico (0 : ℝ) 1 | ENNReal.ofReal η ≤ FI_ennreal DZ Tf w δ r} ≤
      ENNReal.ofReal (2 * δ * (DZ.card : ℝ) ^ 2) :=
    le_trans hmarkov (lintegral_FI_le DZ Tf w hδ hTf hw_nonneg hw_sum)
  have hη_ne0 : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.mpr hη).ne'
  have hη_top : ENNReal.ofReal η ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_div_of_pos hη]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hη_ne0) (Or.inl hη_top)).mpr (by simpa [mul_comm] using hbound)

/-- Exact geometric-ratio spacing lemma for LWW `(4.29)–(4.30)`: if a nonnegative sequence
`u` grows by at least a factor `t ≥ 17` at each step, then `4 ∑_{i < k} u_i ≤ u_k / 4`.
For `Ω(N - p) = 27` (`K = 26`, spacing `Δ = 1/27000`), this is the exact onset `L^{1/27000} ≥ 17`. -/
theorem good_state_430_geom_spacing {u : ℕ → ℝ} {t : ℝ} (k : ℕ)
    (hu0 : 0 ≤ u 0) (ht : 17 ≤ t) (hstep : ∀ i < k, t * u i ≤ u (i + 1)) :
    4 * (∑ i ∈ Finset.range k, u i) ≤ u k / 4 := by
  have hkey : ∀ n ≤ k, (t - 1) * (∑ i ∈ Finset.range n, u i) ≤ u n - u 0 := by
    intro n hn
    induction n with
    | zero => simp
    | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hn
      have hm_lt : m < k := Nat.lt_of_succ_le hn
      have ihm := ih hm_le
      have hsm := hstep m hm_lt
      rw [Finset.sum_range_succ]
      linarith
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range k, u i := by
    refine Finset.sum_nonneg (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    induction i with
    | zero => exact hu0
    | succ j ih =>
      have hj : j < k := Nat.lt_of_succ_lt hi
      have hpos : 0 ≤ u j := ih hj
      have hmul : 0 ≤ t * u j := mul_nonneg (by linarith) hpos
      exact le_trans hmul (hstep j hj)
  have hk_ineq := hkey k le_rfl
  have h16 : 16 * (∑ i ∈ Finset.range k, u i) ≤ (t - 1) * (∑ i ∈ Finset.range k, u i) :=
    mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
  linarith

/-- Exponential specialization of `good_state_430_geom_spacing` for `u i = L ^ (a i)`:
under `1 < L`, spacing `a (i + 1) - a i ≥ Δ > 0`, and `17 ≤ L ^ Δ`, the sum of prior scales
satisfies `4 ∑_{i < k} L^{a_i} ≤ L^{a_k} / 4`. -/
theorem good_state_430_omega27_spacing {L Δ : ℝ} {a : ℕ → ℝ} (k : ℕ)
    (hL : 1 < L) (hthresh : 17 ≤ L ^ Δ)
    (hsep : ∀ i < k, a i + Δ ≤ a (i + 1)) :
    4 * (∑ i ∈ Finset.range k, L ^ (a i)) ≤ L ^ (a k) / 4 := by
  have hL0 : 0 < L := lt_trans zero_lt_one hL
  refine good_state_430_geom_spacing (u := fun i => L ^ (a i)) (t := L ^ Δ) k
    (le_of_lt (Real.rpow_pos_of_pos hL0 _)) hthresh (fun i hi => ?_)
  calc
    L ^ Δ * L ^ (a i) = L ^ (a i) * L ^ Δ := mul_comm _ _
    _ = L ^ (a i + Δ) := (Real.rpow_add hL0 (a i) Δ).symm
    _ ≤ L ^ (a (i + 1)) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hL) (hsep i hi)

/-- LWW `(4.30)` exponent assembly: combining `δ = 100 exp(-L_*)`, `#DZ ≤ C_I exp(2 S_prev)`,
and threshold `η = exp(-L_* / 4)` yields Markov bound `≤ exp(-L_* / 2)` whenever
`log 200 + 2 log C_I + 4 S_prev ≤ L_* / 4`. -/
theorem good_state_430_exponent_bound {C_I L_star S_prev : ℝ}
    (hC : 0 < C_I)
    (hlog : Real.log 200 + 2 * Real.log C_I + 4 * S_prev ≤ L_star / 4) :
    2 * (100 * Real.exp (-L_star)) * (C_I * Real.exp (2 * S_prev)) ^ 2 /
        Real.exp (-L_star / 4) ≤
      Real.exp (-L_star / 2) := by
  have h200 : (200 : ℝ) = Real.exp (Real.log 200) := (Real.exp_log (by norm_num)).symm
  have hCI : C_I = Real.exp (Real.log C_I) := (Real.exp_log hC).symm
  have hlhs :
      2 * (100 * Real.exp (-L_star)) * (C_I * Real.exp (2 * S_prev)) ^ 2 /
          Real.exp (-L_star / 4) =
        Real.exp (Real.log 200 + 2 * Real.log C_I + 4 * S_prev - 3 * L_star / 4) := by
    calc
      2 * (100 * Real.exp (-L_star)) * (C_I * Real.exp (2 * S_prev)) ^ 2 /
          Real.exp (-L_star / 4)
          = 200 * (C_I * C_I) * (Real.exp (-L_star) *
              (Real.exp (2 * S_prev) * Real.exp (2 * S_prev)) / Real.exp (-L_star / 4)) := by
            ring
      _ = Real.exp (Real.log 200) * (Real.exp (Real.log C_I) * Real.exp (Real.log C_I)) *
            (Real.exp (-L_star) * (Real.exp (2 * S_prev) * Real.exp (2 * S_prev)) /
              Real.exp (-L_star / 4)) := by
            rw [← h200, ← hCI]
      _ = Real.exp (Real.log 200 + 2 * Real.log C_I + 4 * S_prev - 3 * L_star / 4) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
              ← Real.exp_sub, ← Real.exp_add]
            congr 1
            ring
  rw [hlhs]
  exact Real.exp_le_exp.mpr (by linarith)

/-- LWW `(4.31)` total exceptional measure bound over the `(4.28)` bad set `B₀` and all
`2^K - 1` nonempty index subsets `I ⊆ Fin K`. -/
theorem good_state_431_total_bound (K : ℕ) (B₀ : Set ℝ) (B : Finset (Fin K) → Set ℝ)
    {E₀ Bmax : ℝ} (hE₀ : 0 ≤ E₀) (hBmax : 0 ≤ Bmax)
    (h0 : volume B₀ ≤ ENNReal.ofReal E₀)
    (hB : ∀ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
      volume (B I) ≤ ENNReal.ofReal Bmax) :
    volume (B₀ ∪ ⋃ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅, B I) ≤
      ENNReal.ofReal (E₀ + ((2 ^ K - 1 : ℕ) : ℝ) * Bmax) := by
  let U : Finset (Finset (Fin K)) := (Finset.univ : Finset (Finset (Fin K))).erase ∅
  have hcard : U.card = 2 ^ K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  calc
    volume (B₀ ∪ ⋃ I ∈ U, B I)
        ≤ volume B₀ + volume (⋃ I ∈ U, B I) := measure_union_le _ _
    _ ≤ ENNReal.ofReal E₀ + ∑ I ∈ U, volume (B I) :=
          add_le_add h0 (measure_biUnion_finset_le U B)
    _ ≤ ENNReal.ofReal E₀ + ∑ _I ∈ U, ENNReal.ofReal Bmax :=
          add_le_add_right (Finset.sum_le_sum hB) _
    _ = ENNReal.ofReal E₀ + (U.card : ENNReal) * ENNReal.ofReal Bmax := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal E₀ + ENNReal.ofReal (((2 ^ K - 1 : ℕ) : ℝ) * Bmax) := by
          rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ENNReal.ofReal (E₀ + ((2 ^ K - 1 : ℕ) : ℝ) * Bmax) :=
          (ENNReal.ofReal_add hE₀ (mul_nonneg (Nat.cast_nonneg _) hBmax)).symm

/-- Uniformity of punctured prime bands in `N`: removing any subset `B ⊆ P` whose elements
all satisfy `p ≥ P₀ > 0` decreases the harmonic mass `∑_{p ∈ P} 1/p` by at most `#B / P₀`. -/
theorem punctured_mass_diff_le (P B : Finset ℕ) (hBP : B ⊆ P) {P₀ : ℝ} (hP₀ : 0 < P₀)
    (hB_ge : ∀ p ∈ B, P₀ ≤ (p : ℝ)) :
    0 ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ P \ B, (1 : ℝ) / (p : ℝ)) ∧
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ P \ B, (1 : ℝ) / (p : ℝ)) ≤
        (B.card : ℝ) / P₀ := by
  have hsplit : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ P \ B, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ B, (1 : ℝ) / (p : ℝ) :=
    (Finset.sum_sdiff hBP).symm
  have hdiff :
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ P \ B, (1 : ℝ) / (p : ℝ)) =
        ∑ p ∈ B, (1 : ℝ) / (p : ℝ) := by
    linarith
  rw [hdiff]
  constructor
  · exact Finset.sum_nonneg (fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p))
  · calc
      ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ B, (1 : ℝ) / P₀ := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        exact one_div_le_one_div_of_le hP₀ (hB_ge p hp)
      _ = (B.card : ℝ) * ((1 : ℝ) / P₀) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (B.card : ℝ) / P₀ := by ring

/-!
## Section 2: Banded Block Structure and 2D Minkowski Lattice-Box Reduction `(4.126)–(4.128)`
-/

/-- Banded (tridiagonal) block-index change across a single walk transition:
for `τ'(z) = z₁ r + z₂` with `|r| ≤ 1` and `|τ'(z)|, |τ'(z')| ≥ 1/16`, a determinant
bound `|z₁ z₂' - z₂ z₁'| ≤ R_ψ D Y` implies `|z₂'/τ'(z') - z₂/τ'(z)| ≤ 256 R_ψ D Y`,
so the block index `⌊(z₂ / τ'(z)) / W_blk⌋` changes by at most `1` whenever
`256 R_ψ D Y ≤ W_blk`. -/
theorem banded_block_step_le {z₁ z₂ z₁' z₂' r R_ψ D Y W_blk : ℝ}
    (hr : |r| ≤ 1)
    (hτ : (1 : ℝ) / 16 ≤ |z₁ * r + z₂|)
    (hτ' : (1 : ℝ) / 16 ≤ |z₁' * r + z₂'|)
    (hdet : |z₁ * z₂' - z₂ * z₁'| ≤ R_ψ * D * Y)
    (hW : 0 < W_blk)
    (hstep : 256 * R_ψ * D * Y ≤ W_blk) :
    |z₂' / (z₁' * r + z₂') - z₂ / (z₁ * r + z₂)| ≤ 256 * R_ψ * D * Y ∧
      |⌊(z₂' / (z₁' * r + z₂')) / W_blk⌋ - ⌊(z₂ / (z₁ * r + z₂)) / W_blk⌋| ≤ 1 := by
  have hτ_ne : z₁ * r + z₂ ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hτ
    norm_num at hτ
  have hτ'_ne : z₁' * r + z₂' ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hτ'
    norm_num at hτ'
  have hident :
      z₂' / (z₁' * r + z₂') - z₂ / (z₁ * r + z₂) =
        r * (z₁ * z₂' - z₂ * z₁') / ((z₁ * r + z₂) * (z₁' * r + z₂')) := by
    rw [div_sub_div _ _ hτ'_ne hτ_ne]
    congr 1 <;> ring
  have hdenom_ge : (1 : ℝ) / 256 ≤ |z₁ * r + z₂| * |z₁' * r + z₂'| := by
    nlinarith
  have hdenom_pos : (0 : ℝ) < |z₁ * r + z₂| * |z₁' * r + z₂'| :=
    lt_of_lt_of_le (by norm_num) hdenom_ge
  have hslope : |z₂' / (z₁' * r + z₂') - z₂ / (z₁ * r + z₂)| ≤ 256 * R_ψ * D * Y := by
    rw [hident, abs_div, abs_mul, abs_mul]
    have hnum : |r| * |z₁ * z₂' - z₂ * z₁'| ≤ R_ψ * D * Y := by
      calc
        |r| * |z₁ * z₂' - z₂ * z₁'| ≤ 1 * (R_ψ * D * Y) :=
          mul_le_mul hr hdet (abs_nonneg _) zero_le_one
        _ = R_ψ * D * Y := one_mul _
    have hR_nonneg : 0 ≤ R_ψ * D * Y := le_trans (abs_nonneg _) hdet
    calc
      |r| * |z₁ * z₂' - z₂ * z₁'| / (|z₁ * r + z₂| * |z₁' * r + z₂'|)
          ≤ (R_ψ * D * Y) / ((1 : ℝ) / 256) :=
            div_le_div₀ hR_nonneg hnum (by norm_num) hdenom_ge
      _ = 256 * R_ψ * D * Y := by ring
  refine ⟨hslope, ?_⟩
  set u : ℝ := (z₂ / (z₁ * r + z₂)) / W_blk
  set v : ℝ := (z₂' / (z₁' * r + z₂')) / W_blk
  have huv : |v - u| ≤ 1 := by
    have hdiff : v - u = (z₂' / (z₁' * r + z₂') - z₂ / (z₁ * r + z₂)) / W_blk := by
      dsimp only [u, v]
      rw [sub_div]
    rw [hdiff, abs_div, abs_of_pos hW, div_le_one hW]
    exact le_trans hslope hstep
  rw [abs_le] at huv
  have hu_lo : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
  have hu_hi : u < (⌊u⌋ : ℝ) + 1 := Int.lt_floor_add_one u
  have hv_lo : ((⌊u⌋ - 1 : ℤ) : ℝ) ≤ v := by push_cast; linarith
  have hv_hi : v < ((⌊u⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
  have hfl_lo : ⌊u⌋ - 1 ≤ ⌊v⌋ := Int.le_floor.mpr hv_lo
  have hfl_hi : ⌊v⌋ < ⌊u⌋ + 2 := Int.floor_lt.mpr hv_hi
  rw [abs_le]
  constructor <;> omega

/-- The 2D lattice map `(ℓ, h) ↦ (ℓ / Y, h + ℓ α)` from LWW `(4.126)`. -/
noncomputable def latVec (Y α : ℝ) (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ) / Y, (p.2 : ℝ) + (p.1 : ℝ) * α)

/-- The `ℓ^∞` box norm `max(|v₁|, |v₂|)` on `ℝ²`. -/
def boxNorm (v : ℝ × ℝ) : ℝ := max |v.1| |v.2|

lemma boxNorm_nonneg (v : ℝ × ℝ) : 0 ≤ boxNorm v :=
  le_trans (abs_nonneg v.1) (le_max_left _ _)

lemma latVec_det (Y α : ℝ) (p q : ℤ × ℤ) :
    (latVec Y α p).1 * (latVec Y α q).2 - (latVec Y α p).2 * (latVec Y α q).1 =
      ((p.1 * q.2 - p.2 * q.1 : ℤ) : ℝ) / Y := by
  simp only [latVec, Int.cast_sub, Int.cast_mul]
  ring

lemma boxNorm_latVec_smul (Y α : ℝ) (g : ℤ) (p : ℤ × ℤ) :
    boxNorm (latVec Y α (g * p.1, g * p.2)) = |(g : ℝ)| * boxNorm (latVec Y α p) := by
  simp only [boxNorm, latVec, Int.cast_mul]
  have h1 : |(g : ℝ) * (p.1 : ℝ) / Y| = |(g : ℝ)| * |(p.1 : ℝ) / Y| := by
    rw [mul_div_assoc, abs_mul]
  have h2 : |(g : ℝ) * (p.2 : ℝ) + (g : ℝ) * (p.1 : ℝ) * α| =
      |(g : ℝ)| * |(p.2 : ℝ) + (p.1 : ℝ) * α| := by
    have : (g : ℝ) * (p.2 : ℝ) + (g : ℝ) * (p.1 : ℝ) * α =
        (g : ℝ) * ((p.2 : ℝ) + (p.1 : ℝ) * α) := by ring
    rw [this, abs_mul]
  rw [h1, h2, mul_max_of_nonneg _ _ (abs_nonneg _)]

/-- Dirichlet's pigeonhole approximation in `ℝ`: for every `α : ℝ` and `Q ≥ 1`, there exist
`1 ≤ q ≤ Q` and `a : ℤ` with `|q α - a| < 1 / Q`. -/
private lemma dirichlet_approx_local (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ, |(q : ℝ) * α - (a : ℝ)| < 1 / (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hQ)
  let bucket : ℕ → ℕ := fun i => ⌊(Q : ℝ) * Int.fract ((i : ℝ) * α)⌋.toNat
  have hmaps : Set.MapsTo bucket ↑(Finset.range (Q + 1)) ↑(Finset.range Q) := by
    intro i _
    rw [Finset.mem_coe, Finset.mem_range]
    have hlt : (Q : ℝ) * Int.fract ((i : ℝ) * α) < (Q : ℝ) := by
      calc
        (Q : ℝ) * Int.fract ((i : ℝ) * α) < (Q : ℝ) * 1 :=
          mul_lt_mul_of_pos_left (Int.fract_lt_one _) hQ_pos
        _ = (Q : ℝ) := mul_one _
    have hfl_lt : ⌊(Q : ℝ) * Int.fract ((i : ℝ) * α)⌋ < (Q : ℤ) := Int.floor_lt.mpr hlt
    have hfl_nn : 0 ≤ ⌊(Q : ℝ) * Int.fract ((i : ℝ) * α)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hQ_pos) (Int.fract_nonneg _))
    dsimp only [bucket]
    omega
  have hcard_lt : (Finset.range Q).card < (Finset.range (Q + 1)).card := by
    simp only [Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hij, hbuck⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm hbuck.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  rw [Finset.mem_range] at hj
  refine ⟨j - i, by omega, by omega, ⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋, ?_⟩
  have hfi_nn : 0 ≤ ⌊(Q : ℝ) * Int.fract ((i : ℝ) * α)⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hQ_pos) (Int.fract_nonneg _))
  have hfj_nn : 0 ≤ ⌊(Q : ℝ) * Int.fract ((j : ℝ) * α)⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hQ_pos) (Int.fract_nonneg _))
  have hfl_eq : ⌊(Q : ℝ) * Int.fract ((i : ℝ) * α)⌋ = ⌊(Q : ℝ) * Int.fract ((j : ℝ) * α)⌋ := by
    dsimp only [bucket] at hbuck
    omega
  have hbi_lo := Int.floor_le ((Q : ℝ) * Int.fract ((i : ℝ) * α))
  have hbi_hi := Int.lt_floor_add_one ((Q : ℝ) * Int.fract ((i : ℝ) * α))
  have hbj_lo := Int.floor_le ((Q : ℝ) * Int.fract ((j : ℝ) * α))
  have hbj_hi := Int.lt_floor_add_one ((Q : ℝ) * Int.fract ((j : ℝ) * α))
  rw [← hfl_eq] at hbj_lo hbj_hi
  have hdiff_lt : |(Q : ℝ) * (Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α))| < 1 := by
    rw [mul_sub, abs_lt]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hQ_pos] at hdiff_lt
  have hfract_lt : |Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)| < 1 / (Q : ℝ) := by
    rw [lt_div_iff₀ hQ_pos]
    linarith
  have heq : ((j - i : ℕ) : ℝ) * α - ((⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋ : ℤ) : ℝ) =
      Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α) := by
    rw [Nat.cast_sub (le_of_lt hlt), Int.cast_sub]
    unfold Int.fract
    ring
  rw [heq]
  exact hfract_lt

/-- Existence, positivity, upper bound, minimality, and primitivity of the first
successive minimum `λ` of the 2D lattice `latVec Y α` for `Y ≥ 1`. -/
theorem lattice_first_minimum_exists {Y : ℝ} (hY : 1 ≤ Y) (α : ℝ) :
    ∃ p₁ : ℤ × ℤ,
      p₁ ≠ (0, 0) ∧
      0 < boxNorm (latVec Y α p₁) ∧
      boxNorm (latVec Y α p₁) ≤ 2 * Y ^ (-(1 : ℝ) / 2) ∧
      (∀ p : ℤ × ℤ, p ≠ (0, 0) → boxNorm (latVec Y α p₁) ≤ boxNorm (latVec Y α p)) ∧
      Int.gcd p₁.1 p₁.2 = 1 := by
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hsqrt_ge1 : 1 ≤ Real.sqrt Y := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hY
  have hsqrt_pos : 0 < Real.sqrt Y := lt_of_lt_of_le zero_lt_one hsqrt_ge1
  have hrpow_eq : Y ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt Y := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hY_pos),
      ← Real.sqrt_eq_rpow, one_div]
  -- Dirichlet gives a nonzero short vector p₀ with boxNorm ≤ 2 Y^{-1/2}.
  let Q : ℕ := ⌊Real.sqrt Y⌋.toNat + 1
  have hQ_ge1 : 1 ≤ Q := Nat.le_add_left 1 _
  have hQ_gt_sqrt : Real.sqrt Y < (Q : ℝ) := by
    have hfl_nn : 0 ≤ ⌊Real.sqrt Y⌋ := Int.floor_nonneg.mpr (le_of_lt hsqrt_pos)
    have hcast : (⌊Real.sqrt Y⌋.toNat : ℝ) = (⌊Real.sqrt Y⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nn]
    have hQ_cast : (Q : ℝ) = (⌊Real.sqrt Y⌋ : ℝ) + 1 := by
      dsimp only [Q]
      push_cast
      linarith [hcast]
    rw [hQ_cast]
    exact Int.lt_floor_add_one (Real.sqrt Y)
  have hQ_le_2sqrt : (Q : ℝ) ≤ 2 * Real.sqrt Y := by
    have hfl_nn : 0 ≤ ⌊Real.sqrt Y⌋ := Int.floor_nonneg.mpr (le_of_lt hsqrt_pos)
    have hcast : (⌊Real.sqrt Y⌋.toNat : ℝ) = (⌊Real.sqrt Y⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nn]
    have hQ_cast : (Q : ℝ) = (⌊Real.sqrt Y⌋ : ℝ) + 1 := by
      dsimp only [Q]
      push_cast
      linarith [hcast]
    rw [hQ_cast]
    linarith [Int.floor_le (Real.sqrt Y)]
  obtain ⟨q, hq1, hqQ, a, ha⟩ := dirichlet_approx_local α hQ_ge1
  let p₀ : ℤ × ℤ := ((q : ℤ), -a)
  have hp₀_ne : p₀ ≠ (0, 0) := by
    intro h0
    have : (q : ℤ) = 0 := congrArg Prod.fst h0
    omega
  have hp₀_norm : boxNorm (latVec Y α p₀) ≤ 2 * Y ^ (-(1 : ℝ) / 2) := by
    rw [hrpow_eq]
    simp only [boxNorm, latVec, p₀, Int.cast_natCast, Int.cast_neg]
    refine max_le ?_ ?_
    · rw [abs_div, abs_of_nonneg (Nat.cast_nonneg q), abs_of_pos hY_pos]
      have hq_le : (q : ℝ) ≤ 2 * Real.sqrt Y := le_trans (by exact_mod_cast hqQ) hQ_le_2sqrt
      have hsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (le_of_lt hY_pos)
      calc
        (q : ℝ) / Y ≤ (2 * Real.sqrt Y) / Y := div_le_div_of_nonneg_right hq_le (le_of_lt hY_pos)
        _ = 2 * (1 / Real.sqrt Y) := by
          field_simp [ne_of_gt hY_pos, ne_of_gt hsqrt_pos]
          linarith [hsq]
    · have hcomm : |-(a : ℝ) + (q : ℝ) * α| = |(q : ℝ) * α - (a : ℝ)| := by ring_nf
      rw [hcomm]
      have h1 : 1 / (Q : ℝ) < 1 / Real.sqrt Y :=
        one_div_lt_one_div_of_lt hsqrt_pos hQ_gt_sqrt
      have h2 : 1 / Real.sqrt Y ≤ 2 * (1 / Real.sqrt Y) := by
        have := div_nonneg zero_le_one (le_of_lt hsqrt_pos)
        linarith
      exact le_of_lt (lt_of_lt_of_le (lt_trans ha h1) h2)
  -- Finite search box containing every nonzero vector with boxNorm ≤ 2 Y^{-1/2}.
  let M₁ : ℤ := ⌈2 * Real.sqrt Y⌉
  let M₂ : ℤ := ⌈2 + 2 * Real.sqrt Y * |α|⌉
  let candBox : Finset (ℤ × ℤ) := (Finset.Icc (-M₁) M₁ ×ˢ Finset.Icc (-M₂) M₂).erase (0, 0)
  have hmem_cand : ∀ p : ℤ × ℤ, p ≠ (0, 0) →
      boxNorm (latVec Y α p) ≤ 2 * Y ^ (-(1 : ℝ) / 2) → p ∈ candBox := by
    intro p hp_ne hp_le
    rw [hrpow_eq] at hp_le
    have h1 : |(p.1 : ℝ) / Y| ≤ 2 * (1 / Real.sqrt Y) := le_trans (le_max_left _ _) hp_le
    have h2 : |(p.2 : ℝ) + (p.1 : ℝ) * α| ≤ 2 * (1 / Real.sqrt Y) := le_trans (le_max_right _ _) hp_le
    rw [abs_div, abs_of_pos hY_pos, div_le_iff₀ hY_pos] at h1
    have hsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (le_of_lt hY_pos)
    have hp1_abs : |(p.1 : ℝ)| ≤ 2 * Real.sqrt Y := by
      have hmul : 2 * (1 / Real.sqrt Y) * Y = 2 * Real.sqrt Y := by
        field_simp [ne_of_gt hsqrt_pos]
        linarith [hsq]
      linarith
    have hp2_abs : |(p.2 : ℝ)| ≤ 2 + 2 * Real.sqrt Y * |α| := by
      have htri : |(p.2 : ℝ)| ≤ |(p.2 : ℝ) + (p.1 : ℝ) * α| + |(p.1 : ℝ) * α| := by
        calc
          |(p.2 : ℝ)| = |((p.2 : ℝ) + (p.1 : ℝ) * α) + (-((p.1 : ℝ) * α))| := by ring_nf
          _ ≤ |(p.2 : ℝ) + (p.1 : ℝ) * α| + |-((p.1 : ℝ) * α)| := abs_add_le _ _
          _ = |(p.2 : ℝ) + (p.1 : ℝ) * α| + |(p.1 : ℝ) * α| := by rw [abs_neg]
      have h1sqrt : 2 * (1 / Real.sqrt Y) ≤ 2 := by
        have : 1 / Real.sqrt Y ≤ 1 := by
          rw [div_le_one hsqrt_pos]
          exact hsqrt_ge1
        linarith
      have hmul : |(p.1 : ℝ) * α| ≤ 2 * Real.sqrt Y * |α| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hp1_abs (abs_nonneg α)
      linarith
    have hM1 : |(p.1 : ℝ)| ≤ (M₁ : ℝ) := le_trans hp1_abs (Int.le_ceil _)
    have hM2 : |(p.2 : ℝ)| ≤ (M₂ : ℝ) := le_trans hp2_abs (Int.le_ceil _)
    rw [abs_le] at hM1 hM2
    have h1_int : -M₁ ≤ p.1 ∧ p.1 ≤ M₁ :=
      ⟨by exact_mod_cast hM1.1, by exact_mod_cast hM1.2⟩
    have h2_int : -M₂ ≤ p.2 ∧ p.2 ≤ M₂ :=
      ⟨by exact_mod_cast hM2.1, by exact_mod_cast hM2.2⟩
    exact Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr h1_int, Finset.mem_Icc.mpr h2_int⟩⟩
  have hne_cand : candBox.Nonempty := ⟨p₀, hmem_cand p₀ hp₀_ne hp₀_norm⟩
  obtain ⟨p₁, hp₁_mem, hp₁_min⟩ :=
    Finset.exists_min_image candBox (fun p => boxNorm (latVec Y α p)) hne_cand
  have hp₁_ne : p₁ ≠ (0, 0) := (Finset.mem_erase.mp hp₁_mem).1
  have hp₁_le : boxNorm (latVec Y α p₁) ≤ 2 * Y ^ (-(1 : ℝ) / 2) :=
    le_trans (hp₁_min p₀ (hmem_cand p₀ hp₀_ne hp₀_norm)) hp₀_norm
  have hp₁_pos : 0 < boxNorm (latVec Y α p₁) := by
    by_contra hle
    push Not at hle
    have h0 : boxNorm (latVec Y α p₁) = 0 := le_antisymm hle (boxNorm_nonneg _)
    have h1 : |(p₁.1 : ℝ) / Y| = 0 :=
      le_antisymm (h0 ▸ le_max_left _ _) (abs_nonneg _)
    have h2 : |(p₁.2 : ℝ) + (p₁.1 : ℝ) * α| = 0 :=
      le_antisymm (h0 ▸ le_max_right _ _) (abs_nonneg _)
    have hp1_zero : p₁.1 = 0 := by
      have : (p₁.1 : ℝ) / Y = 0 := abs_eq_zero.mp h1
      have : (p₁.1 : ℝ) = 0 := (div_eq_zero_iff.mp this).resolve_right (ne_of_gt hY_pos)
      exact_mod_cast this
    have hp2_zero : p₁.2 = 0 := by
      have : (p₁.2 : ℝ) + (p₁.1 : ℝ) * α = 0 := abs_eq_zero.mp h2
      rw [hp1_zero, Int.cast_zero, zero_mul, add_zero] at this
      exact_mod_cast this
    exact hp₁_ne (Prod.ext hp1_zero hp2_zero)
  have hp₁_global : ∀ p : ℤ × ℤ, p ≠ (0, 0) →
      boxNorm (latVec Y α p₁) ≤ boxNorm (latVec Y α p) := by
    intro p hp_ne
    by_cases hle : boxNorm (latVec Y α p) ≤ 2 * Y ^ (-(1 : ℝ) / 2)
    · exact hp₁_min p (hmem_cand p hp_ne hle)
    · push Not at hle
      exact le_trans hp₁_le (le_of_lt hle)
  have hp₁_prim : Int.gcd p₁.1 p₁.2 = 1 := by
    set g : ℕ := Int.gcd p₁.1 p₁.2
    have hg_pos : 0 < g := by
      rcases Int.gcd_pos_iff.mpr (by
        by_contra h
        push Not at h
        exact hp₁_ne (Prod.ext h.1 h.2)) with hpos
      exact hpos
    by_contra hne1
    have hg_ge2 : 2 ≤ g := by omega
    let q : ℤ × ℤ := (p₁.1 / (g : ℤ), p₁.2 / (g : ℤ))
    have hdvd1 : (g : ℤ) ∣ p₁.1 := Int.gcd_dvd_left p₁.1 p₁.2
    have hdvd2 : (g : ℤ) ∣ p₁.2 := Int.gcd_dvd_right p₁.1 p₁.2
    have hmul1 : (g : ℤ) * q.1 = p₁.1 := Int.mul_ediv_cancel' hdvd1
    have hmul2 : (g : ℤ) * q.2 = p₁.2 := Int.mul_ediv_cancel' hdvd2
    have hq_ne : q ≠ (0, 0) := by
      intro hq0
      have hq1 : q.1 = 0 := congrArg Prod.fst hq0
      have hq2 : q.2 = 0 := congrArg Prod.snd hq0
      rw [hq1, mul_zero] at hmul1
      rw [hq2, mul_zero] at hmul2
      exact hp₁_ne (Prod.ext hmul1.symm hmul2.symm)
    have hscale : boxNorm (latVec Y α p₁) = (g : ℝ) * boxNorm (latVec Y α q) := by
      have hp_eq : p₁ = ((g : ℤ) * q.1, (g : ℤ) * q.2) := Prod.ext hmul1.symm hmul2.symm
      conv_lhs => rw [hp_eq]
      rw [boxNorm_latVec_smul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg g)]
    have hmin_q := hp₁_global q hq_ne
    have hg_ge2_r : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_ge2
    have hq_pos : 0 < boxNorm (latVec Y α q) := lt_of_lt_of_le hp₁_pos hmin_q
    nlinarith
  exact ⟨p₁, hp₁_ne, hp₁_pos, hp₁_le, hp₁_global, hp₁_prim⟩

/-- LWW `(4.126)` two-sided bound on the first successive minimum `λ = boxNorm (latVec Y α p₁)`:
under good-state condition `(4.26)` (`‖ℓ α‖ ≥ Y^{-4/5}` for `1 ≤ |ℓ| < Y^{1/5}`),
`Y^{-4/5} ≤ λ ≤ 2 Y^{-1/2}`. -/
theorem lattice_first_minimum_bounds {Y : ℝ} (hY : 1 ≤ Y) {α : ℝ} {p₁ : ℤ × ℤ}
    (hp₁_ne : p₁ ≠ (0, 0))
    (hp₁_le : boxNorm (latVec Y α p₁) ≤ 2 * Y ^ (-(1 : ℝ) / 2))
    (hgood : ∀ ℓ : ℤ, 1 ≤ |ℓ| → (|ℓ| : ℝ) < Y ^ ((1 : ℝ) / 5) →
      Y ^ (-(4 : ℝ) / 5) ≤ distZ ((ℓ : ℝ) * α)) :
    Y ^ (-(4 : ℝ) / 5) ≤ boxNorm (latVec Y α p₁) ∧
      boxNorm (latVec Y α p₁) ≤ 2 * Y ^ (-(1 : ℝ) / 2) := by
  refine ⟨?_, hp₁_le⟩
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  by_cases hp1_0 : p₁.1 = 0
  · have hp2_ne : p₁.2 ≠ 0 := by
      intro h2
      exact hp₁_ne (Prod.ext hp1_0 h2)
    have hp2_ge1 : (1 : ℝ) ≤ |(p₁.2 : ℝ)| := by
      have : (1 : ℤ) ≤ |p₁.2| := by
        rcases lt_or_gt_of_ne hp2_ne with h | h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      exact_mod_cast this
    have hpow_le1 : Y ^ (-(4 : ℝ) / 5) ≤ 1 := by
      calc
        Y ^ (-(4 : ℝ) / 5) ≤ Y ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
        _ = 1 := Real.rpow_zero Y
    calc
      Y ^ (-(4 : ℝ) / 5) ≤ 1 := hpow_le1
      _ ≤ |(p₁.2 : ℝ)| := hp2_ge1
      _ = |(p₁.2 : ℝ) + (p₁.1 : ℝ) * α| := by simp [hp1_0]
      _ ≤ boxNorm (latVec Y α p₁) := le_max_right _ _
  · by_cases hbig : Y ^ ((1 : ℝ) / 5) ≤ (|p₁.1| : ℝ)
    · have hpow_eq : Y ^ ((1 : ℝ) / 5) / Y = Y ^ (-(4 : ℝ) / 5) := by
        conv_lhs => arg 2; rw [← Real.rpow_one Y]
        rw [← Real.rpow_sub hY_pos]
        congr 1
        norm_num
      calc
        Y ^ (-(4 : ℝ) / 5) = Y ^ ((1 : ℝ) / 5) / Y := hpow_eq.symm
        _ ≤ (|p₁.1| : ℝ) / Y := div_le_div_of_nonneg_right hbig (le_of_lt hY_pos)
        _ = |(p₁.1 : ℝ) / Y| := by
          rw [abs_div, abs_of_pos hY_pos]
        _ ≤ boxNorm (latVec Y α p₁) := le_max_left _ _
    · push Not at hbig
      have hge1 : (1 : ℤ) ≤ |p₁.1| := by
        rcases lt_or_gt_of_ne hp1_0 with h | h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      calc
        Y ^ (-(4 : ℝ) / 5) ≤ distZ ((p₁.1 : ℝ) * α) := hgood p₁.1 hge1 hbig
        _ ≤ |(p₁.1 : ℝ) * α - ((-p₁.2 : ℤ) : ℝ)| := distZ_le_abs_sub_int _ (-p₁.2)
        _ = |(p₁.2 : ℝ) + (p₁.1 : ℝ) * α| := by push_cast; ring_nf
        _ ≤ boxNorm (latVec Y α p₁) := le_max_right _ _

/-- LWW `(4.126)–(4.128)` complete 2D Minkowski lattice-box reduction:
for `Y ≥ 1` and `α : ℝ` satisfying good-state condition `(4.26)`, there exist a first
minimum `λ ∈ [Y^{-4/5}, 2 Y^{-1/2}]` and a unimodular integer basis `B ∈ SL₂(ℤ)` (`B.det = 1`)
such that for every box size `C_box > 0`, every integer vector `(ℓ, h)` with
`max(|ℓ/Y|, |h + ℓ α|) ≤ C_box` has unique integer `B`-coordinates `(k₁, k₂)` satisfying:
- `(ℓ, h) = (B 0 0 * k₁ + B 0 1 * k₂, B 1 0 * k₁ + B 1 1 * k₂)`,
- `|k₁| ≤ A' := 5 C_box / λ` and `|k₂| ≤ B' := 2 C_box Y λ`,
- `A' * B' = 10 C_box² Y`,
- `(5 / 2) C_box Y^{1/2} ≤ A' ≤ 5 C_box Y^{4/5}`,
- `2 C_box Y^{1/5} ≤ B' ≤ 4 C_box Y^{1/2}`. -/
theorem minkowski_2d_lattice_box {Y : ℝ} (hY : 1 ≤ Y) (α : ℝ)
    (hgood : ∀ ℓ : ℤ, 1 ≤ |ℓ| → (|ℓ| : ℝ) < Y ^ ((1 : ℝ) / 5) →
      Y ^ (-(4 : ℝ) / 5) ≤ distZ ((ℓ : ℝ) * α)) :
    ∃ (lam : ℝ) (B : Matrix (Fin 2) (Fin 2) ℤ),
      Y ^ (-(4 : ℝ) / 5) ≤ lam ∧
      lam ≤ 2 * Y ^ (-(1 : ℝ) / 2) ∧
      B.det = 1 ∧
      ∀ {C_box : ℝ}, 0 < C_box →
        let A' : ℝ := 5 * C_box / lam
        let B' : ℝ := 2 * C_box * Y * lam
        A' * B' = 10 * C_box ^ 2 * Y ∧
        (5 / 2) * C_box * Y ^ ((1 : ℝ) / 2) ≤ A' ∧
        A' ≤ 5 * C_box * Y ^ ((4 : ℝ) / 5) ∧
        2 * C_box * Y ^ ((1 : ℝ) / 5) ≤ B' ∧
        B' ≤ 4 * C_box * Y ^ ((1 : ℝ) / 2) ∧
        ∀ p : ℤ × ℤ, boxNorm (latVec Y α p) ≤ C_box →
          ∃ k₁ k₂ : ℤ,
            p.1 = B 0 0 * k₁ + B 0 1 * k₂ ∧
            p.2 = B 1 0 * k₁ + B 1 1 * k₂ ∧
            |(k₁ : ℝ)| ≤ A' ∧
            |(k₂ : ℝ)| ≤ B' := by
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  obtain ⟨p₁, hp₁_ne, hp₁_pos, hp₁_le, _, hp₁_prim⟩ := lattice_first_minimum_exists hY α
  have hlam_bounds := lattice_first_minimum_bounds hY hp₁_ne hp₁_le hgood
  set lam : ℝ := boxNorm (latVec Y α p₁)
  -- Extend primitive p₁ = (ℓ₁, h₁) to a unimodular basis via Bézout's identity.
  have hbez : (1 : ℤ) = p₁.1 * Int.gcdA p₁.1 p₁.2 + p₁.2 * Int.gcdB p₁.1 p₁.2 := by
    have h := Int.gcd_eq_gcd_ab p₁.1 p₁.2
    rw [hp₁_prim, Nat.cast_one] at h
    exact h
  let ℓ₂₀ : ℤ := -(Int.gcdB p₁.1 p₁.2)
  let h₂₀ : ℤ := Int.gcdA p₁.1 p₁.2
  have hdet0 : p₁.1 * h₂₀ - p₁.2 * ℓ₂₀ = 1 := by
    dsimp only [ℓ₂₀, h₂₀]
    linarith [hbez]
  let v₁ : ℝ × ℝ := latVec Y α p₁
  let v₂₀ : ℝ × ℝ := latVec Y α (ℓ₂₀, h₂₀)
  -- Choose the rounding shift `m` along the coordinate achieving `|v₁^{(c)}| = lam`.
  let m : ℤ := if |v₁.1| = lam then round (v₂₀.1 / v₁.1) else round (v₂₀.2 / v₁.2)
  let ℓ₂ : ℤ := ℓ₂₀ - m * p₁.1
  let h₂ : ℤ := h₂₀ - m * p₁.2
  have hdet1 : p₁.1 * h₂ - p₁.2 * ℓ₂ = 1 := by
    dsimp only [ℓ₂, h₂]
    linarith [hdet0]
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![p₁.1, ℓ₂; p₁.2, h₂]
  have hB_det : B.det = 1 := by
    simp only [B, Matrix.det_fin_two_of]
    linarith [hdet1]
  have hYlam2 : Y * lam ^ 2 ≤ 4 := by
    have hsq : lam ^ 2 ≤ (2 * Y ^ (-(1 : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hp₁_pos) hp₁_le 2
    have hpow : (Y ^ (-(1 : ℝ) / 2)) ^ 2 = Y⁻¹ := by
      rw [sq, ← Real.rpow_add hY_pos]
      have : (-(1 : ℝ) / 2) + (-(1 : ℝ) / 2) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
    calc
      Y * lam ^ 2 ≤ Y * (2 * Y ^ (-(1 : ℝ) / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (le_of_lt hY_pos)
      _ = 4 * (Y * (Y ^ (-(1 : ℝ) / 2)) ^ 2) := by ring
      _ = 4 * (Y * Y⁻¹) := by rw [hpow]
      _ = 4 := by rw [mul_inv_cancel₀ (ne_of_gt hY_pos), mul_one]
  refine ⟨lam, B, hlam_bounds.1, hlam_bounds.2, hB_det, ?_⟩
  intro C_box hC
  dsimp only
  have hlam_ne : lam ≠ 0 := ne_of_gt hp₁_pos
  have hprod : 5 * C_box / lam * (2 * C_box * Y * lam) = 10 * C_box ^ 2 * Y := by
    field_simp [hlam_ne]
    ring
  have hA_lo : (5 / 2) * C_box * Y ^ ((1 : ℝ) / 2) ≤ 5 * C_box / lam := by
    have hpow : 1 / Y ^ (-(1 : ℝ) / 2) = Y ^ ((1 : ℝ) / 2) := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hY_pos),
        one_div, inv_inv]
    calc
      (5 / 2) * C_box * Y ^ ((1 : ℝ) / 2)
          = (5 * C_box) / (2 * Y ^ (-(1 : ℝ) / 2)) := by
            rw [← hpow]
            ring
      _ ≤ (5 * C_box) / lam :=
            div_le_div_of_nonneg_left (by positivity) hp₁_pos hp₁_le
  have hA_hi : 5 * C_box / lam ≤ 5 * C_box * Y ^ ((4 : ℝ) / 5) := by
    have hpow : 1 / Y ^ (-(4 : ℝ) / 5) = Y ^ ((4 : ℝ) / 5) := by
      rw [show (-(4 : ℝ) / 5) = -((4 : ℝ) / 5) by ring, Real.rpow_neg (le_of_lt hY_pos),
        one_div, inv_inv]
    calc
      5 * C_box / lam ≤ 5 * C_box / Y ^ (-(4 : ℝ) / 5) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hY_pos _) hlam_bounds.1
      _ = 5 * C_box * Y ^ ((4 : ℝ) / 5) := by
        rw [← hpow]
        ring
  have hB_lo : 2 * C_box * Y ^ ((1 : ℝ) / 5) ≤ 2 * C_box * Y * lam := by
    have hpow : Y * Y ^ (-(4 : ℝ) / 5) = Y ^ ((1 : ℝ) / 5) := by
      conv_lhs => arg 1; rw [← Real.rpow_one Y]
      rw [← Real.rpow_add hY_pos]
      congr 1
      norm_num
    calc
      2 * C_box * Y ^ ((1 : ℝ) / 5) = 2 * C_box * (Y * Y ^ (-(4 : ℝ) / 5)) := by rw [hpow]
      _ = 2 * C_box * Y * Y ^ (-(4 : ℝ) / 5) := by ring
      _ ≤ 2 * C_box * Y * lam :=
        mul_le_mul_of_nonneg_left hlam_bounds.1 (by positivity)
  have hB_hi : 2 * C_box * Y * lam ≤ 4 * C_box * Y ^ ((1 : ℝ) / 2) := by
    have hpow : Y * Y ^ (-(1 : ℝ) / 2) = Y ^ ((1 : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one Y]
      rw [← Real.rpow_add hY_pos]
      congr 1
      norm_num
    calc
      2 * C_box * Y * lam ≤ 2 * C_box * Y * (2 * Y ^ (-(1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hp₁_le (by positivity)
      _ = 4 * C_box * (Y * Y ^ (-(1 : ℝ) / 2)) := by ring
      _ = 4 * C_box * Y ^ ((1 : ℝ) / 2) := by rw [hpow]
  refine ⟨hprod, hA_lo, hA_hi, hB_lo, hB_hi, ?_⟩
  intro p hp_box
  let k₁ : ℤ := h₂ * p.1 - ℓ₂ * p.2
  let k₂ : ℤ := -p₁.2 * p.1 + p₁.1 * p.2
  have hrec1 : p.1 = B 0 0 * k₁ + B 0 1 * k₂ := by
    simp only [B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      k₁, k₂]
    calc
      p.1 = (p₁.1 * h₂ - p₁.2 * ℓ₂) * p.1 := by rw [hdet1, one_mul]
      _ = p₁.1 * (h₂ * p.1 - ℓ₂ * p.2) + ℓ₂ * (-p₁.2 * p.1 + p₁.1 * p.2) := by ring
  have hrec2 : p.2 = B 1 0 * k₁ + B 1 1 * k₂ := by
    simp only [B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      k₁, k₂]
    calc
      p.2 = (p₁.1 * h₂ - p₁.2 * ℓ₂) * p.2 := by rw [hdet1, one_mul]
      _ = p₁.2 * (h₂ * p.1 - ℓ₂ * p.2) + h₂ * (-p₁.2 * p.1 + p₁.1 * p.2) := by ring
  -- Bound |k₂| via the determinant `k₂ / Y = det(v₁, v)`.
  let v : ℝ × ℝ := latVec Y α p
  have hk2_det : (k₂ : ℝ) / Y = v₁.1 * v.2 - v₁.2 * v.1 := by
    have h := latVec_det Y α p₁ p
    have hk2_eq : p₁.1 * p.2 - p₁.2 * p.1 = k₂ := by dsimp only [k₂]; ring
    rw [hk2_eq] at h
    exact h.symm
  have hv1_1 : |v₁.1| ≤ lam := le_max_left _ _
  have hv1_2 : |v₁.2| ≤ lam := le_max_right _ _
  have hv_1 : |v.1| ≤ C_box := le_trans (le_max_left _ _) hp_box
  have hv_2 : |v.2| ≤ C_box := le_trans (le_max_right _ _) hp_box
  have hk2_bound : |(k₂ : ℝ)| ≤ 2 * C_box * Y * lam := by
    have hdiv : |(k₂ : ℝ)| / Y ≤ 2 * C_box * lam := by
      rw [← abs_of_pos hY_pos, ← abs_div, hk2_det]
      calc
        |v₁.1 * v.2 - v₁.2 * v.1| ≤ |v₁.1 * v.2| + |v₁.2 * v.1| := abs_sub _ _
        _ = |v₁.1| * |v.2| + |v₁.2| * |v.1| := by rw [abs_mul, abs_mul]
        _ ≤ lam * C_box + lam * C_box :=
          add_le_add
            (mul_le_mul hv1_1 hv_2 (abs_nonneg _) (le_of_lt hp₁_pos))
            (mul_le_mul hv1_2 hv_1 (abs_nonneg _) (le_of_lt hp₁_pos))
        _ = 2 * C_box * lam := by ring
    have := (div_le_iff₀ hY_pos).mp hdiv
    linarith
  -- Bound |k₁| using the coordinate achieving |v₁^{(c)}| = lam where |v₂^{(c)}| ≤ lam / 2.
  let v₂ : ℝ × ℝ := latVec Y α (ℓ₂, h₂)
  have hv_lin1 : v.1 = (k₁ : ℝ) * v₁.1 + (k₂ : ℝ) * v₂.1 := by
    have h1 : (p.1 : ℝ) = (p₁.1 : ℝ) * (k₁ : ℝ) + (ℓ₂ : ℝ) * (k₂ : ℝ) := by
      have : p.1 = p₁.1 * k₁ + ℓ₂ * k₂ := by
        simpa [B] using hrec1
      exact_mod_cast this
    simp only [v, v₁, v₂, latVec]
    rw [h1]
    ring
  have hv_lin2 : v.2 = (k₁ : ℝ) * v₁.2 + (k₂ : ℝ) * v₂.2 := by
    have h1 : (p.1 : ℝ) = (p₁.1 : ℝ) * (k₁ : ℝ) + (ℓ₂ : ℝ) * (k₂ : ℝ) := by
      have : p.1 = p₁.1 * k₁ + ℓ₂ * k₂ := by
        simpa [B] using hrec1
      exact_mod_cast this
    have h2 : (p.2 : ℝ) = (p₁.2 : ℝ) * (k₁ : ℝ) + (h₂ : ℝ) * (k₂ : ℝ) := by
      have : p.2 = p₁.2 * k₁ + h₂ * k₂ := by
        simpa [B] using hrec2
      exact_mod_cast this
    simp only [v, v₁, v₂, latVec]
    rw [h1, h2]
    ring
  have hv2_shift1 : v₂.1 = v₂₀.1 - (m : ℝ) * v₁.1 := by
    simp only [v₂, v₂₀, v₁, latVec, ℓ₂, Int.cast_sub, Int.cast_mul]
    ring
  have hv2_shift2 : v₂.2 = v₂₀.2 - (m : ℝ) * v₁.2 := by
    simp only [v₂, v₂₀, v₁, latVec, ℓ₂, h₂, Int.cast_sub, Int.cast_mul]
    ring
  have hk1_bound : |(k₁ : ℝ)| ≤ 5 * C_box / lam := by
    rw [le_div_iff₀ hp₁_pos]
    by_cases hcoord : |v₁.1| = lam
    · have hv1_ne : v₁.1 ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hcoord
        linarith
      have hm_eq : m = round (v₂₀.1 / v₁.1) := if_pos hcoord
      have hv2_le : |v₂.1| ≤ lam / 2 := by
        rw [hv2_shift1, hm_eq]
        have hfac : v₂₀.1 - (round (v₂₀.1 / v₁.1) : ℝ) * v₁.1 =
            v₁.1 * (v₂₀.1 / v₁.1 - (round (v₂₀.1 / v₁.1) : ℝ)) := by
          field_simp [hv1_ne]
        rw [hfac, abs_mul, hcoord]
        calc
          lam * |v₂₀.1 / v₁.1 - (round (v₂₀.1 / v₁.1) : ℝ)| ≤ lam * (1 / 2) :=
            mul_le_mul_of_nonneg_left (abs_sub_round _) (le_of_lt hp₁_pos)
          _ = lam / 2 := by ring
      have htri : |(k₁ : ℝ)| * lam ≤ |v.1| + |(k₂ : ℝ)| * |v₂.1| := by
        rw [← hcoord, ← abs_mul]
        have heq : (k₁ : ℝ) * v₁.1 = v.1 - (k₂ : ℝ) * v₂.1 := by linarith [hv_lin1]
        rw [heq]
        calc
          |v.1 - (k₂ : ℝ) * v₂.1| ≤ |v.1| + |(k₂ : ℝ) * v₂.1| := abs_sub _ _
          _ = |v.1| + |(k₂ : ℝ)| * |v₂.1| := by rw [abs_mul]
      have hterm2 : |(k₂ : ℝ)| * |v₂.1| ≤ C_box * (Y * lam ^ 2) := by
        calc
          |(k₂ : ℝ)| * |v₂.1| ≤ (2 * C_box * Y * lam) * (lam / 2) :=
            mul_le_mul hk2_bound hv2_le (abs_nonneg _) (by positivity)
          _ = C_box * (Y * lam ^ 2) := by ring
      nlinarith
    · have hcoord2 : |v₁.2| = lam := by
        rcases max_choice |v₁.1| |v₁.2| with h1 | h2
        · exfalso; exact hcoord h1.symm
        · exact h2.symm
      have hv1_ne : v₁.2 ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hcoord2
        linarith
      have hm_eq : m = round (v₂₀.2 / v₁.2) := if_neg hcoord
      have hv2_le : |v₂.2| ≤ lam / 2 := by
        rw [hv2_shift2, hm_eq]
        have hfac : v₂₀.2 - (round (v₂₀.2 / v₁.2) : ℝ) * v₁.2 =
            v₁.2 * (v₂₀.2 / v₁.2 - (round (v₂₀.2 / v₁.2) : ℝ)) := by
          field_simp [hv1_ne]
        rw [hfac, abs_mul, hcoord2]
        calc
          lam * |v₂₀.2 / v₁.2 - (round (v₂₀.2 / v₁.2) : ℝ)| ≤ lam * (1 / 2) :=
            mul_le_mul_of_nonneg_left (abs_sub_round _) (le_of_lt hp₁_pos)
          _ = lam / 2 := by ring
      have htri : |(k₁ : ℝ)| * lam ≤ |v.2| + |(k₂ : ℝ)| * |v₂.2| := by
        rw [← hcoord2, ← abs_mul]
        have heq : (k₁ : ℝ) * v₁.2 = v.2 - (k₂ : ℝ) * v₂.2 := by linarith [hv_lin2]
        rw [heq]
        calc
          |v.2 - (k₂ : ℝ) * v₂.2| ≤ |v.2| + |(k₂ : ℝ) * v₂.2| := abs_sub _ _
          _ = |v.2| + |(k₂ : ℝ)| * |v₂.2| := by rw [abs_mul]
      have hterm2 : |(k₂ : ℝ)| * |v₂.2| ≤ C_box * (Y * lam ^ 2) := by
        calc
          |(k₂ : ℝ)| * |v₂.2| ≤ (2 * C_box * Y * lam) * (lam / 2) :=
            mul_le_mul hk2_bound hv2_le (abs_nonneg _) (by positivity)
          _ = C_box * (Y * lam ^ 2) := by ring
      nlinarith
  exact ⟨k₁, k₂, hrec1, hrec2, hk1_bound, hk2_bound⟩

end GoodStateAndLatticeBox

/-!
## Axiom audit
-/
#print axioms GoodStateAndLatticeBox.volume_distZ_mul_le
#print axioms GoodStateAndLatticeBox.volume_distZ_mul_eq
#print axioms GoodStateAndLatticeBox.volume_bad_426_le
#print axioms GoodStateAndLatticeBox.volume_bad_428_bound
#print axioms GoodStateAndLatticeBox.lintegral_FI_le
#print axioms GoodStateAndLatticeBox.volume_bad_427_le
#print axioms GoodStateAndLatticeBox.good_state_430_geom_spacing
#print axioms GoodStateAndLatticeBox.good_state_430_omega27_spacing
#print axioms GoodStateAndLatticeBox.good_state_430_exponent_bound
#print axioms GoodStateAndLatticeBox.good_state_431_total_bound
#print axioms GoodStateAndLatticeBox.punctured_mass_diff_le
#print axioms GoodStateAndLatticeBox.banded_block_step_le
#print axioms GoodStateAndLatticeBox.lattice_first_minimum_exists
#print axioms GoodStateAndLatticeBox.lattice_first_minimum_bounds
#print axioms GoodStateAndLatticeBox.minkowski_2d_lattice_box
