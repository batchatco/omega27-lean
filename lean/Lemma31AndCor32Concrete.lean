import KloostermanFourthMoment
import RootCountAndLineEquidist
import FixedURectangleDiscrepancy
import Mathlib.NumberTheory.ZetaValues

/-!
# Concrete Lemma 3.1 (Both Box Orientations) and Corollary 3.2

This file completes Astra's Step 2: deriving the **concrete** determinant-`H`
root-counting theorem (`Lemma 3.1`, eq. `(eq:root-count)` of `paper/main.tex`)
in **both** box orientations (`U ≤ V` and `V < U`), with the exact `1 / ζ(2) = 6 / π²`
main term and `O_{C_H}(U V S² τ(|H|) W^(-1/32))` error uniformly in interval
endpoints and matrix class `G₀ mod S`, and applying it to derive **concrete
Corollary 3.2** (`eq:line-equidist`) with both `hroot` and `hcard` proved
directly from the manuscript's hypotheses.

## Main Theorems

1. `tsum_moebius_coprime_sq_eq` & `sum_wS_in_prog_box`:
   Exact `1 / ζ(2)` constant identity
   `∑'_{(ℓ, S) = 1} μ(ℓ) / ℓ² = (6 / π²) * ∏_{p ∣ S} (1 - p⁻²)⁻¹`
   and the main-term progression estimate `∑_{u ∈ U I₁, u ≡ u₀ (mod S)} w_S(u)`.

2. `lemma31_case1_concrete`:
   Complete concrete Lemma 3.1 for `2 ≤ U ≤ V` with stronger error
   `C₁ · U V S² τ(|H|) U^(-1/8)`.

3. `lemma31_case2_concrete` & `lemma31_concrete`:
   Complete concrete Lemma 3.1 for `2 ≤ V < U` (via `swap_shear_matrix_identity`
   and a finite `M × M × M` cube partition with `M = max(1, ⌊W^(1/32)⌋)`) and
   unified Lemma 3.1 for all `U, V ≥ 2`, `0 < |H| ≤ C_H U V`, with exact error
   `C(C_H) · U V S² τ(|H|) W^(-1/32)`.

4. `card_kernelLineClasses_eq` & `cor32_concrete`:
   Concrete CRT proof of `|kernelLineClasses S H line| = ∏_{p ∣ S} p (p - 1)`
   (`hcard`) and concrete Corollary 3.2 (`eq:line-equidist`) with error
   `O_{C_H}(U V S⁴ τ(|H|) W^(-1/32))`, deriving both `hroot` and `hcard` directly
   from the manuscript's hypotheses.
-/

noncomputable section

open scoped BigOperators
open Real Filter Topology

namespace Lemma31AndCor32Concrete

open RootCountAndLineEquidist FixedURectangleDiscrepancy

/-!
## Section 1: Concrete Definitions and Fixed-`u` Period-Block Bijection
-/

/-- Concrete finite set of coprime positive integer pairs `(u, v)` counted in Lemma 3.1:
`u / U ∈ In1`, `v / V ∈ In2`, `c / u ∈ In3` (where `c = detH_c H`), and
`G_H(u, v) ≡ (u₀, c₀; v₀, d₀) (mod S)`. -/
def rootBoxSet (U V : ℝ) (H : ℤ) (S : ℕ) (u₀ c₀ v₀ d₀ : ℤ)
    (In1 In2 In3 : ℝ → Prop) [DecidablePred In1] [DecidablePred In2] [DecidablePred In3] :
    Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (Nat.floor (16 * U)) ×ˢ Finset.Icc 1 (Nat.floor (16 * V))).filter fun uv =>
    In1 ((uv.1 : ℝ) / U) ∧ In2 ((uv.2 : ℝ) / V) ∧
    ∃ (hu : 1 ≤ uv.1) (hcop : Nat.Coprime uv.1 uv.2),
      In3 ((detH_c H hu hcop : ℝ) / (uv.1 : ℝ)) ∧
      (uv.1 : ZMod S) = (u₀ : ZMod S) ∧
      (detH_c H hu hcop : ZMod S) = (c₀ : ZMod S) ∧
      (uv.2 : ZMod S) = (v₀ : ZMod S) ∧
      (detH_d H hu hcop : ZMod S) = (d₀ : ZMod S)

/-- `|SL₂(ℤ/Sℤ)| = S³ ∏_{p ∣ S} (1 - p⁻²)` as a real number (for squarefree `S ≥ 1`). -/
def sl2CardReal (S : ℕ) : ℝ :=
  (S : ℝ) ^ 3 * ∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)

lemma sl2CardReal_eq_prod {S : ℕ} (hS_sqf : Squarefree S) :
    sl2CardReal S = ∏ p ∈ S.primeFactors, ((p : ℝ) * ((p : ℝ) ^ 2 - 1)) := by
  have hS_ne : S ≠ 0 := hS_sqf.ne_zero
  have hS_prod : S = ∏ p ∈ S.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hS_sqf).symm
  unfold sl2CardReal
  conv_lhs => arg 1; rw [hS_prod]
  rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp [hp_ne]

lemma sl2CardReal_pos {S : ℕ} (hS_sqf : Squarefree S) : 0 < sl2CardReal S := by
  rw [sl2CardReal_eq_prod hS_sqf]
  refine Finset.prod_pos (fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  nlinarith

/-- For squarefree `S ≥ 1`, `sl2CardReal S ≥ S` (in fact `sl2CardReal S ≥ 1`). -/
lemma sl2CardReal_ge_one {S : ℕ} (hS_sqf : Squarefree S) : 1 ≤ sl2CardReal S := by
  rw [sl2CardReal_eq_prod hS_sqf]
  have h1 := Finset.prod_le_prod (s := S.primeFactors)
    (f := fun _ : ℕ => (1 : ℝ)) (g := fun p : ℕ => (p : ℝ) * ((p : ℝ) ^ 2 - 1))
    (fun _ _ => zero_le_one) (fun p hp => by
      dsimp only
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      nlinarith)
  simpa using h1

/-- `sl2CardReal` has `∏_{p ∣ S} (1 - 1/p²) > 0`. -/
lemma prod_one_sub_inv_sq_pos {S : ℕ} :
    0 < ∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2) := by
  refine Finset.prod_pos (fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have h1 : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- Counting integers in an interval `[lo, hi]` congruent to `r mod m` (`m ≥ 1`):
for any predicate `In` sandwiched between `(lo, hi)` and `[lo, hi]`, the count of `u ∈ [1, X]`
(assuming `1 ≤ lo` and `hi ≤ X`) satisfying `In u ∧ (u : ZMod m) = (r : ZMod m)` is within `2`
of `(hi - lo) / m`. -/
lemma card_prog_in_interval {X m : ℕ} [NeZero m] {lo hi : ℝ}
    (hlo_ge1 : 1 ≤ lo) (hlo_hi : lo ≤ hi) (hhi_le : hi ≤ (X : ℝ))
    (r : ℤ)
    {In : ℝ → Prop} [DecidablePred In]
    (hIn_open : ∀ t, lo < t → t < hi → In t)
    (hIn_closed : ∀ t, In t → lo ≤ t ∧ t ≤ hi) :
    |(((Finset.Icc (1 : ℕ) X).filter (fun u : ℕ => In (u : ℝ) ∧ (u : ZMod m) = (r : ZMod m))).card : ℝ) -
        (hi - lo) / (m : ℝ)| ≤ 2 := by
  have hm_pos : 0 < m := NeZero.pos m
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  -- Canonical representative `r₀ ∈ [0, m)` with `(r₀ : ZMod m) = (r : ZMod m)`.
  set r₀ : ℕ := (r : ZMod m).val
  have hr₀_lt : r₀ < m := ZMod.val_lt _
  have hr₀_mod : (r₀ : ZMod m) = (r : ZMod m) := ZMod.natCast_zmod_val _
  -- Every `u` with `(u : ZMod m) = (r : ZMod m)` has `u = m * k + r₀` for a unique `k = u / m`.
  have hmod_iff : ∀ u : ℕ, (u : ZMod m) = (r : ZMod m) ↔ u % m = r₀ := by
    intro u
    rw [← hr₀_mod, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hr₀_lt]
  -- Let `k₁ = ⌊(lo - r₀) / m⌋ + 1` (actually `⌈(lo - r₀) / m⌉`) and `k₂ = ⌊(hi - r₀) / m⌋`.
  -- Use `Int` indices `k : ℤ` so `m * k + r₀ ∈ (lo, hi)` corresponds to `(lo - r₀)/m < k < (hi - r₀)/m`!
  set A_lo : ℤ := ⌊(lo - (r₀ : ℝ)) / (m : ℝ)⌋
  set A_hi : ℤ := ⌊(hi - (r₀ : ℝ)) / (m : ℝ)⌋
  have hA_le : A_lo ≤ A_hi := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_rpos))
  have hA_lo_nn : 0 ≤ A_lo + 1 := by
    have h1 : (-1 : ℝ) < (lo - (r₀ : ℝ)) / (m : ℝ) := by
      rw [lt_div_iff₀ hm_rpos]
      have : (r₀ : ℝ) < (m : ℝ) := by exact_mod_cast hr₀_lt
      linarith
    have h2 : (-1 : ℤ) ≤ A_lo := Int.le_floor.mpr (by push_cast; linarith)
    omega
  set F : Finset ℕ := (Finset.Icc (1 : ℕ) X).filter (fun u : ℕ => In (u : ℝ) ∧ (u : ZMod m) = (r : ZMod m))
  -- Upper bound: `F.card ≤ (Finset.Icc A_lo A_hi).card = (A_hi - A_lo + 1).toNat`.
  have hF_le : F.card ≤ (A_hi - A_lo + 1).toNat := by
    have hcard_Icc : (Finset.Icc A_lo A_hi).card = (A_hi - A_lo + 1).toNat := by
      rw [Int.card_Icc]; congr 1; omega
    rw [← hcard_Icc]
    refine Finset.card_le_card_of_injOn (fun u => ((u / m : ℕ) : ℤ)) ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, hIn, hmod⟩
      have hrem : u % m = r₀ := (hmod_iff u).mp hmod
      have hu_eq : (u : ℝ) = (m : ℝ) * ((u / m : ℕ) : ℝ) + (r₀ : ℝ) := by
        have hnat : u = m * (u / m) + r₀ := by
          have := (Nat.div_add_mod u m).symm
          rwa [hrem] at this
        exact_mod_cast hnat
      have hbd := hIn_closed (u : ℝ) hIn
      rw [Finset.mem_coe, Finset.mem_Icc]
      constructor
      · -- `A_lo ≤ u / m` because `(lo - r₀) / m ≤ u / m`
        dsimp only
        have h1 : (lo - (r₀ : ℝ)) / (m : ℝ) ≤ ((u / m : ℕ) : ℝ) := by
          rw [div_le_iff₀ hm_rpos]; linarith
        have h2 : (A_lo : ℝ) ≤ (((u / m : ℕ) : ℤ) : ℝ) := by
          rw [Int.cast_natCast]
          exact le_trans (Int.floor_le _) h1
        exact Int.cast_le.mp h2
      · -- `u / m ≤ A_hi` because `u / m ≤ (hi - r₀) / m`
        dsimp only
        have h1 : ((u / m : ℕ) : ℝ) ≤ (hi - (r₀ : ℝ)) / (m : ℝ) := by
          rw [le_div_iff₀ hm_rpos]; linarith
        exact Int.le_floor.mpr (by exact_mod_cast h1)
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have hr1 : u₁ % m = r₀ := (hmod_iff u₁).mp (Finset.mem_filter.mp hu₁).2.2
      have hr2 : u₂ % m = r₀ := (hmod_iff u₂).mp (Finset.mem_filter.mp hu₂).2.2
      have hd : u₁ / m = u₂ / m := by exact_mod_cast heq
      have h1 := Nat.div_add_mod u₁ m
      have h2 := Nat.div_add_mod u₂ m
      rw [← h1, ← h2, hd, hr1, hr2]
  -- Lower bound: for every `k ∈ Finset.Icc (A_lo + 1) (A_hi - 1)`, `u = m * k.toNat + r₀ ∈ F`!
  have hF_ge : ((A_hi - A_lo - 1 : ℤ) : ℝ) ≤ (F.card : ℝ) := by
    by_cases hgap : A_lo + 1 ≤ A_hi - 1
    · have hcard_sub : (Finset.Icc (A_lo + 1) (A_hi - 1)).card ≤ F.card := by
        refine Finset.card_le_card_of_injOn (fun k : ℤ => m * k.toNat + r₀) ?_ ?_
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_Icc] at hk
          have hk_nn : 0 ≤ k := by omega
          have hk_cast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
          have hu_r : ((m * k.toNat + r₀ : ℕ) : ℝ) = (m : ℝ) * (k : ℝ) + (r₀ : ℝ) := by
            push_cast; rw [hk_cast]
          have hgt : lo < ((m * k.toNat + r₀ : ℕ) : ℝ) := by
            have h1 : (lo - (r₀ : ℝ)) / (m : ℝ) < (A_lo : ℝ) + 1 := Int.lt_floor_add_one _
            have h2 : (A_lo : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
            have h3 : (lo - (r₀ : ℝ)) / (m : ℝ) < (k : ℝ) := lt_of_lt_of_le h1 h2
            rw [div_lt_iff₀ hm_rpos] at h3
            linarith
          have hlt : ((m * k.toNat + r₀ : ℕ) : ℝ) < hi := by
            have h1 : (k : ℝ) + 1 ≤ (A_hi : ℝ) := by exact_mod_cast (show k + 1 ≤ A_hi by omega)
            have h2 : (A_hi : ℝ) ≤ (hi - (r₀ : ℝ)) / (m : ℝ) := Int.floor_le _
            have h3 : (k : ℝ) < (hi - (r₀ : ℝ)) / (m : ℝ) := by linarith
            rw [lt_div_iff₀ hm_rpos] at h3
            linarith
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨?_, ?_⟩, hIn_open _ hgt hlt, ?_⟩
          · have : (1 : ℝ) < ((m * k.toNat + r₀ : ℕ) : ℝ) := lt_of_le_of_lt hlo_ge1 hgt
            exact_mod_cast le_of_lt this
          · have : ((m * k.toNat + r₀ : ℕ) : ℝ) ≤ (X : ℝ) := le_trans (le_of_lt hlt) hhi_le
            exact_mod_cast this
          · rw [hmod_iff, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_lt]
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
          dsimp only at heq
          have h1 : k₁.toNat = k₂.toNat := by
            have : m * k₁.toNat = m * k₂.toNat := by omega
            exact Nat.eq_of_mul_eq_mul_left hm_pos this
          omega
      have hcard_eq : (Finset.Icc (A_lo + 1) (A_hi - 1)).card = (A_hi - A_lo - 1).toNat := by
        rw [Int.card_Icc]; congr 1; omega
      have hnn : 0 ≤ A_hi - A_lo - 1 := by omega
      have h1 : ((A_hi - A_lo - 1 : ℤ) : ℝ) = ((Finset.Icc (A_lo + 1) (A_hi - 1)).card : ℝ) := by
        rw [hcard_eq]
        exact_mod_cast (Int.toNat_of_nonneg hnn).symm
      rw [h1]
      exact_mod_cast hcard_sub
    · have hle0 : ((A_hi - A_lo - 1 : ℤ) : ℝ) ≤ 0 := by
        have : A_hi - A_lo - 1 ≤ 0 := by omega
        exact_mod_cast this
      exact le_trans hle0 (by positivity)
  have hF_le_r : (F.card : ℝ) ≤ ((A_hi - A_lo + 1 : ℤ) : ℝ) := by
    have hnn : 0 ≤ A_hi - A_lo + 1 := by omega
    have h1 : (((A_hi - A_lo + 1).toNat : ℕ) : ℝ) = ((A_hi - A_lo + 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [← h1]
    exact_mod_cast hF_le
  -- Compare `A_hi - A_lo` with `(hi - lo) / m`.
  have hfl_lo1 : (A_lo : ℝ) ≤ (lo - (r₀ : ℝ)) / (m : ℝ) := Int.floor_le _
  have hfl_lo2 : (lo - (r₀ : ℝ)) / (m : ℝ) < (A_lo : ℝ) + 1 := Int.lt_floor_add_one _
  have hfl_hi1 : (A_hi : ℝ) ≤ (hi - (r₀ : ℝ)) / (m : ℝ) := Int.floor_le _
  have hfl_hi2 : (hi - (r₀ : ℝ)) / (m : ℝ) < (A_hi : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff : (hi - (r₀ : ℝ)) / (m : ℝ) - (lo - (r₀ : ℝ)) / (m : ℝ) = (hi - lo) / (m : ℝ) := by ring
  push_cast at hF_ge hF_le_r
  rw [abs_le]
  constructor <;> linarith

/-- Fixed-`u` fiber of `rootBoxSet`: all `v ∈ [1, ⌊16 V⌋]` forming a valid root with `u`. -/
def fixedUFiber (V : ℝ) (H : ℤ) (S u : ℕ) (c₀ v₀ d₀ : ℤ)
    (In2 In3 : ℝ → Prop) [DecidablePred In2] [DecidablePred In3] : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (16 * V))).filter fun v =>
    In2 ((v : ℝ) / V) ∧
    ∃ (hu : 1 ≤ u) (hcop : Nat.Coprime u v),
      In3 ((detH_c H hu hcop : ℝ) / (u : ℝ)) ∧
      (detH_c H hu hcop : ZMod S) = (c₀ : ZMod S) ∧
      (v : ZMod S) = (v₀ : ZMod S) ∧
      (detH_d H hu hcop : ZMod S) = (d₀ : ZMod S)

/-- Decomposing `(rootBoxSet ...).card` as a sum over eligible `u` of `(fixedUFiber ...).card`. -/
lemma card_rootBoxSet_eq_sum_fiber (U V : ℝ) (H : ℤ) (S : ℕ) (u₀ c₀ v₀ d₀ : ℤ)
    (In1 In2 In3 : ℝ → Prop) [DecidablePred In1] [DecidablePred In2] [DecidablePred In3] :
    (rootBoxSet U V H S u₀ c₀ v₀ d₀ In1 In2 In3).card =
      ∑ u ∈ (Finset.Icc (1 : ℕ) (Nat.floor (16 * U))).filter (fun u : ℕ => In1 ((u : ℝ) / U) ∧ (u : ZMod S) = (u₀ : ZMod S)),
        (fixedUFiber V H S u c₀ v₀ d₀ In2 In3).card := by
  unfold rootBoxSet fixedUFiber
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  -- Use `Finset.sum_product` after turning the filter into an `ite`.
  have h1 :
      ∑ uv ∈ Finset.Icc (1 : ℕ) ⌊16 * U⌋₊ ×ˢ Finset.Icc (1 : ℕ) ⌊16 * V⌋₊,
        (if In1 ((uv.1 : ℝ) / U) ∧ In2 ((uv.2 : ℝ) / V) ∧
            ∃ (hu : 1 ≤ uv.1) (hcop : Nat.Coprime uv.1 uv.2),
              In3 ((detH_c H hu hcop : ℝ) / (uv.1 : ℝ)) ∧
              (uv.1 : ZMod S) = (u₀ : ZMod S) ∧
              (detH_c H hu hcop : ZMod S) = (c₀ : ZMod S) ∧
              (uv.2 : ZMod S) = (v₀ : ZMod S) ∧
              (detH_d H hu hcop : ZMod S) = (d₀ : ZMod S)
         then (1 : ℕ) else 0) =
      ∑ u ∈ Finset.Icc (1 : ℕ) ⌊16 * U⌋₊,
        if In1 ((u : ℝ) / U) ∧ (u : ZMod S) = (u₀ : ZMod S) then
          ((Finset.Icc (1 : ℕ) ⌊16 * V⌋₊).filter fun v : ℕ =>
            In2 ((v : ℝ) / V) ∧
            ∃ (hu : 1 ≤ u) (hcop : Nat.Coprime u v),
              In3 ((detH_c H hu hcop : ℝ) / (u : ℝ)) ∧
              (detH_c H hu hcop : ZMod S) = (c₀ : ZMod S) ∧
              (v : ZMod S) = (v₀ : ZMod S) ∧
              (detH_d H hu hcop : ZMod S) = (d₀ : ZMod S)).card
        else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hu_ok : In1 ((u : ℝ) / U) ∧ (u : ZMod S) = (u₀ : ZMod S)
    · rw [if_pos hu_ok, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have hiff :
          (In1 ((u : ℝ) / U) ∧ In2 ((v : ℝ) / V) ∧
            ∃ (hu : 1 ≤ u) (hcop : Nat.Coprime u v),
              In3 ((detH_c H hu hcop : ℝ) / (u : ℝ)) ∧
              (u : ZMod S) = (u₀ : ZMod S) ∧
              (detH_c H hu hcop : ZMod S) = (c₀ : ZMod S) ∧
              (v : ZMod S) = (v₀ : ZMod S) ∧
              (detH_d H hu hcop : ZMod S) = (d₀ : ZMod S)) ↔
          (In2 ((v : ℝ) / V) ∧
            ∃ (hu : 1 ≤ u) (hcop : Nat.Coprime u v),
              In3 ((detH_c H hu hcop : ℝ) / (u : ℝ)) ∧
              (detH_c H hu hcop : ZMod S) = (c₀ : ZMod S) ∧
              (v : ZMod S) = (v₀ : ZMod S) ∧
              (detH_d H hu hcop : ZMod S) = (d₀ : ZMod S)) := by
        constructor
        · rintro ⟨_, h2, hu, hcop, h3, _, hc, hv, hd⟩; exact ⟨h2, hu, hcop, h3, hc, hv, hd⟩
        · rintro ⟨h2, hu, hcop, h3, hc, hv, hd⟩; exact ⟨hu_ok.1, h2, hu, hcop, h3, hu_ok.2, hc, hv, hd⟩
      simp [hiff]
    · rw [if_neg hu_ok]
      refine Finset.sum_eq_zero (fun v _ => ?_)
      rw [if_neg]
      rintro ⟨h1, _, _, _, _, hmod, _, _, _⟩
      exact hu_ok ⟨h1, hmod⟩
  rw [h1, ← Finset.sum_filter]

/-- Fixed-`u` period-block bijection: for `u ≥ 1`, `S ≥ 1`, `q = u * S`, `u ≡ u₀ (mod S)`,
`det G₀ ≡ H (mod S)`, and a period block `k : ℕ`, the elements `v ∈ fixedUFiber` with
`v / q = k` are in exact bijection with the elements `(c_mod, v_mod) ∈ localRoots u S c₀ v₀ d₀ H`
satisfying `c_mod.val / q < 1 / S ∧ In3 (c_mod.val / u)` and `In2 ((k * q + v_mod.val) / V)`
(assuming `k * q + v_mod.val ∈ [1, ⌊16 V⌋]` whenever `In2` holds!). -/
lemma fixedUFiber_block_card_eq {V : ℝ} {H : ℤ} {S u : ℕ} [NeZero u] [NeZero S]
    {c₀ v₀ d₀ : ℤ}
    {In2 In3 : ℝ → Prop} [DecidablePred In2] [DecidablePred In3]
    (hIn2_range : ∀ v : ℕ, In2 ((v : ℝ) / V) → 1 ≤ v ∧ v ≤ Nat.floor (16 * V))
    (k : ℕ) :
    let q := u * S
    ((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).filter (fun v => v / q = k)).card =
      ((localRoots u S c₀ v₀ d₀ H).filter (fun cv =>
        ((cv.1.val : ℝ) / (q : ℝ) < (1 : ℝ) / (S : ℝ) ∧ In3 ((S : ℝ) * ((cv.1.val : ℝ) / (q : ℝ)))) ∧
        In2 (((k * q + cv.2.val : ℕ) : ℝ) / V))).card := by
  intro q
  haveI : NeZero q := ⟨mul_ne_zero (NeZero.ne u) (NeZero.ne S)⟩
  have hu_ge1 : 1 ≤ u := NeZero.pos u
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast NeZero.pos S
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_ge1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  -- Helper: `(c_val / q < 1 / S)` iff `c_val < u`, and `S * (c_val / q) = c_val / u`.
  have hc_lt_iff : ∀ x : ℕ, ((x : ℝ) / (q : ℝ) < (1 : ℝ) / (S : ℝ)) ↔ x < u := by
    intro x
    rw [div_lt_div_iff₀ hq_pos hS_pos, one_mul]
    have hq_cast : (q : ℝ) = (u : ℝ) * (S : ℝ) := by push_cast [q]; rfl
    rw [hq_cast]
    constructor
    · intro hlt
      have : (x : ℝ) < (u : ℝ) := by nlinarith
      exact_mod_cast this
    · intro hlt
      have : (x : ℝ) < (u : ℝ) := by exact_mod_cast hlt
      nlinarith
  have hSc_eq : ∀ x : ℕ, (S : ℝ) * ((x : ℝ) / (q : ℝ)) = (x : ℝ) / (u : ℝ) := by
    intro x
    have hq_cast : (q : ℝ) = (u : ℝ) * (S : ℝ) := by push_cast [q]; rfl
    rw [hq_cast]
    field_simp [ne_of_gt hu_pos, ne_of_gt hS_pos]
  -- Bijection `(cv ↦ k * q + cv.2.val)` from the filtered `localRoots` onto the `k`-th fiber block!
  symm
  refine Finset.card_bij (fun cv _ => k * q + cv.2.val) ?_ ?_ ?_
  · -- MapsTo
    intro cv hcv
    rcases Finset.mem_filter.mp hcv with ⟨hRu, ⟨hc_lt_r, hIn3_r⟩, hIn2⟩
    rcases Finset.mem_filter.mp hRu with ⟨_, hv_modS, hc_modS, hv_cop_u, hcv_mul⟩
    have hc_lt_u : cv.1.val < u := (hc_lt_iff cv.1.val).mp hc_lt_r
    rw [hSc_eq] at hIn3_r
    set v : ℕ := k * q + cv.2.val
    have hv_range := hIn2_range v hIn2
    have hv_div : v / q = k := by
      dsimp only [v]
      rw [mul_comm k q, Nat.mul_add_div (NeZero.pos q), Nat.div_eq_of_lt cv.2.val_lt, add_zero]
    have hv_mod_u : v ≡ cv.2.val [MOD u] := by
      dsimp only [v]
      have hd : u ∣ k * q := dvd_mul_of_dvd_right (dvd_mul_right u S) k
      rcases hd with ⟨m, hm⟩
      rw [hm, Nat.ModEq, Nat.mul_add_mod]
    have hcop_uv : Nat.Coprime u v := by
      have h1 : Nat.Coprime v u := by
        have ha : Nat.gcd v u = Nat.gcd u (v % u) := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
        have hb : Nat.gcd cv.2.val u = Nat.gcd u (cv.2.val % u) := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
        rw [Nat.Coprime, ha, show v % u = cv.2.val % u from hv_mod_u, ← hb]
        exact hv_cop_u
      exact h1.symm
    -- Show `cv.1.val = detH_c H hu_ge1 hcop_uv` and `detH_d ≡ d₀ (mod S)`!
    have hq_dvd_mul : ((q : ℕ) : ℤ) ∣ ((cv.1.val : ℤ) * (cv.2.val : ℤ) - ((u : ℤ) * d₀ - H)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at hcv_mul ⊢
      simp only [ZMod.natCast_zmod_val]
      exact sub_eq_zero.mpr hcv_mul
    have hq_dvd_v : ((q : ℕ) : ℤ) ∣ ((v : ℤ) - (cv.2.val : ℤ)) := by
      refine ⟨(k : ℤ), ?_⟩
      dsimp only [v]; push_cast; ring
    have hq_dvd_cv : ((q : ℕ) : ℤ) ∣ ((cv.1.val : ℤ) * (v : ℤ) - ((u : ℤ) * d₀ - H)) := by
      have hdecomp : (cv.1.val : ℤ) * (v : ℤ) - ((u : ℤ) * d₀ - H) =
          ((cv.1.val : ℤ) * (cv.2.val : ℤ) - ((u : ℤ) * d₀ - H)) +
          (cv.1.val : ℤ) * ((v : ℤ) - (cv.2.val : ℤ)) := by ring
      rw [hdecomp]
      exact dvd_add hq_dvd_mul (dvd_mul_of_dvd_right hq_dvd_v _)
    have hu_dvd_c : (u : ℤ) ∣ ((cv.1.val : ℤ) * (v : ℤ) + H) := by
      have hu_dvd_q : (u : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_right u S)
      have h1 := dvd_trans hu_dvd_q hq_dvd_cv
      have h2 : (u : ℤ) ∣ ((u : ℤ) * d₀) := dvd_mul_right _ _
      have heq : (cv.1.val : ℤ) * (v : ℤ) + H =
          ((cv.1.val : ℤ) * (v : ℤ) - ((u : ℤ) * d₀ - H)) + (u : ℤ) * d₀ := by ring
      rw [heq]
      exact dvd_add h1 h2
    obtain ⟨d_lift, hd_lift⟩ := hu_dvd_c
    have hc_eq : (cv.1.val : ℤ) = detH_c H hu_ge1 hcop_uv :=
      (RootCountAndLineEquidist.detHCompletion_unique H hu_ge1 hcop_uv
        (c' := (cv.1.val : ℤ)) (d' := d_lift) (Int.natCast_nonneg _)
        (by exact_mod_cast hc_lt_u) (by linarith)).1
    have hspec := RootCountAndLineEquidist.detHCompletion_spec H hu_ge1 hcop_uv
    have hd_modS : (detH_d H hu_ge1 hcop_uv : ZMod S) = (d₀ : ZMod S) := by
      have hdet_eq : (u : ℤ) * detH_d H hu_ge1 hcop_uv - (cv.1.val : ℤ) * (v : ℤ) = H := by
        rw [hc_eq]; exact hspec.2.2.2.1
      have hdiff_eq : (u : ℤ) * (detH_d H hu_ge1 hcop_uv - d₀) =
          (cv.1.val : ℤ) * (v : ℤ) - ((u : ℤ) * d₀ - H) := by linarith
      have huS_dvd : (u : ℤ) * (S : ℤ) ∣ (u : ℤ) * (detH_d H hu_ge1 hcop_uv - d₀) := by
        rw [hdiff_eq]
        simpa [q, Nat.cast_mul] using hq_dvd_cv
      have hS_dvd : (S : ℤ) ∣ (detH_d H hu_ge1 hcop_uv - d₀) :=
        (mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne u : (u : ℤ) ≠ 0)).mp huS_dvd
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mpr hS_dvd
      push_cast at h0
      exact sub_eq_zero.mp h0
    have hv_modS' : (v : ZMod S) = (v₀ : ZMod S) := by
      dsimp only [v]
      have hqS : ((k * q : ℕ) : ZMod S) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact dvd_mul_of_dvd_right (dvd_mul_left S u) k
      rw [Nat.cast_add, hqS, zero_add]
      exact hv_modS
    have hc_modS' : (detH_c H hu_ge1 hcop_uv : ZMod S) = (c₀ : ZMod S) := by
      rw [← hc_eq]
      simpa using hc_modS
    rw [Finset.mem_filter]
    refine ⟨?_, hv_div⟩
    unfold fixedUFiber
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨hv_range, hIn2, hu_ge1, hcop_uv, ?_, hc_modS', hv_modS', hd_modS⟩
    have hc_r : (detH_c H hu_ge1 hcop_uv : ℝ) = (cv.1.val : ℝ) := by exact_mod_cast hc_eq.symm
    rwa [hc_r]
  · -- InjOn
    intro cv₁ hcv₁ cv₂ hcv₂ heq
    dsimp only at heq
    have hv_val : cv₁.2.val = cv₂.2.val := by omega
    have hv_eq : cv₁.2 = cv₂.2 := ZMod.val_injective q hv_val
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hcv₁).1 with ⟨_, hv1, hc1, hcop1, hmul1⟩
    rcases Finset.mem_filter.mp (Finset.mem_filter.mp hcv₂).1 with ⟨_, _, hc2, _, hmul2⟩
    have h1 : (cv₁.1 - cv₂.1) * cv₁.2 = 0 := by
      rw [sub_mul, hmul1, hv_eq, hmul2, sub_self]
    have hu_dvd : (u : ℤ) ∣ (((cv₁.1.val : ℤ) - (cv₂.1.val : ℤ)) * (cv₁.2.val : ℤ)) := by
      have hq' : ((q : ℕ) : ℤ) ∣ (((cv₁.1.val : ℤ) - (cv₂.1.val : ℤ)) * (cv₁.2.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        exact h1
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right u S)) hq'
    have hu_dvd_diff : (u : ℤ) ∣ ((cv₁.1.val : ℤ) - (cv₂.1.val : ℤ)) := by
      have hcop_z : IsCoprime (u : ℤ) (cv₁.2.val : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
        exact hcop1.symm.gcd_eq_one
      exact hcop_z.dvd_of_dvd_mul_right hu_dvd
    have hc1_lt : cv₁.1.val < u := (hc_lt_iff cv₁.1.val).mp (Finset.mem_filter.mp hcv₁).2.1.1
    have hc2_lt : cv₂.1.val < u := (hc_lt_iff cv₂.1.val).mp (Finset.mem_filter.mp hcv₂).2.1.1
    rcases hu_dvd_diff with ⟨t, ht⟩
    have ht0 : t = 0 := by nlinarith
    have hc_val : cv₁.1.val = cv₂.1.val := by rw [ht0, mul_zero] at ht; omega
    exact Prod.ext (ZMod.val_injective q hc_val) hv_eq
  · -- SurjOn
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hfib, hv_div⟩
    unfold fixedUFiber at hfib
    rcases Finset.mem_filter.mp hfib with ⟨_, hIn2, hu', hcop, hIn3, hc_modS, hv_modS, hd_modS⟩
    have hspec := RootCountAndLineEquidist.detHCompletion_spec H hu' hcop
    set c_nat : ℕ := (detH_c H hu' hcop).toNat
    have hc_cast : (c_nat : ℤ) = detH_c H hu' hcop := Int.toNat_of_nonneg hspec.1
    have hc_lt_u : c_nat < u := by omega
    have hc_lt_q : c_nat < q := lt_of_lt_of_le hc_lt_u (Nat.le_mul_of_pos_right u (NeZero.pos S))
    set cv : ZMod q × ZMod q := ((c_nat : ZMod q), (v : ZMod q))
    have hcv1_val : cv.1.val = c_nat := ZMod.val_natCast_of_lt hc_lt_q
    have hcv2_val : cv.2.val = v % q := ZMod.val_natCast_of_lt (Nat.mod_lt v (NeZero.pos q)) |> fun h => by
      dsimp only [cv]; rw [ZMod.val_natCast]
    have hkv_eq : k * q + cv.2.val = v := by
      rw [hcv2_val, ← hv_div, mul_comm (v / q) q, Nat.div_add_mod]
    refine ⟨cv, ?_, hkv_eq⟩
    rw [Finset.mem_filter]
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · -- `cv ∈ localRoots u S c₀ v₀ d₀ H`
      unfold localRoots
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
      · -- `(cv.2.val : ZMod S) = (v₀ : ZMod S)`
        have hmodS : v % q ≡ v [MOD S] := by
          have : S ∣ q := dvd_mul_left S u
          exact Nat.ModEq.of_dvd this (Nat.mod_modEq v q)
        rw [hcv2_val, (ZMod.natCast_eq_natCast_iff _ _ S).mpr hmodS]
        exact hv_modS
      · -- `(cv.1.val : ZMod S) = (c₀ : ZMod S)`
        rw [hcv1_val]
        have : (c_nat : ZMod S) = (detH_c H hu' hcop : ZMod S) := by
          rw [← hc_cast]; simp
        rw [this]
        exact hc_modS
      · -- `Nat.Coprime cv.2.val u`
        have hmodu : v % q ≡ v [MOD u] := Nat.ModEq.of_dvd (dvd_mul_right u S) (Nat.mod_modEq v q)
        rw [hcv2_val]
        have ha : Nat.gcd (v % q) u = Nat.gcd u ((v % q) % u) := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
        have hb : Nat.gcd v u = Nat.gcd u (v % u) := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
        rw [Nat.Coprime, ha, show (v % q) % u = v % u from hmodu, ← hb]
        exact hcop.symm
      · -- `cv.1 * cv.2 = ((u * d₀ - H : ℤ) : ZMod q)`
        have hS_dvd : (S : ℤ) ∣ (detH_d H hu' hcop - d₀) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mp (by push_cast; exact sub_eq_zero.mpr hd_modS)
        have hq_dvd : (q : ℤ) ∣ ((c_nat : ℤ) * (v : ℤ) - ((u : ℤ) * d₀ - H)) := by
          have h1 : (c_nat : ℤ) * (v : ℤ) - ((u : ℤ) * d₀ - H) =
              (u : ℤ) * (detH_d H hu' hcop - d₀) := by
            have := hspec.2.2.2.1; rw [hc_cast]; linarith
          rw [h1]
          have hmul : (u : ℤ) * (S : ℤ) ∣ (u : ℤ) * (detH_d H hu' hcop - d₀) :=
            mul_dvd_mul_left (u : ℤ) hS_dvd
          simpa [q, Nat.cast_mul] using hmul
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_dvd
        push_cast at h0 ⊢
        exact sub_eq_zero.mp h0
    · rw [hcv1_val]; exact (hc_lt_iff c_nat).mpr hc_lt_u
    · rw [hcv1_val, hSc_eq]
      have : (c_nat : ℝ) = (detH_c H hu' hcop : ℝ) := by exact_mod_cast hc_cast
      rwa [this]
    · rwa [hkv_eq]

private lemma sum_block_lengths_eq {vlo vhi q : ℝ} (hvlo_nn : 0 ≤ vlo) (hvlo_le_hi : vlo ≤ vhi)
    (hq_pos : 0 < q) :
    ∑ k ∈ Finset.Icc (Nat.floor (vlo / q)) (Nat.floor (vhi / q)),
        (min (1 : ℝ) ((vhi - (k : ℝ) * q) / q) - max (0 : ℝ) ((vlo - (k : ℝ) * q) / q)) =
      (vhi - vlo) / q := by
  set k₁ : ℕ := Nat.floor (vlo / q)
  set k₂ : ℕ := Nat.floor (vhi / q)
  have hvhi_nn : 0 ≤ vhi := le_trans hvlo_nn hvlo_le_hi
  have hk₁_le_k₂ : k₁ ≤ k₂ := Nat.floor_mono (div_le_div_of_nonneg_right hvlo_le_hi (le_of_lt hq_pos))
  have hpt : ∀ k ∈ Finset.Icc k₁ k₂,
      min (1 : ℝ) ((vhi - (k : ℝ) * q) / q) - max (0 : ℝ) ((vlo - (k : ℝ) * q) / q) =
        min ((k : ℝ) + 1) (vhi / q) - max (k : ℝ) (vlo / q) := by
    intro k _
    have h1 : (vhi - (k : ℝ) * q) / q = vhi / q - (k : ℝ) := by field_simp [ne_of_gt hq_pos]
    have h2 : (vlo - (k : ℝ) * q) / q = vlo / q - (k : ℝ) := by field_simp [ne_of_gt hq_pos]
    rw [h1, h2]
    have hm1 : min (1 : ℝ) (vhi / q - (k : ℝ)) = min ((k : ℝ) + 1) (vhi / q) - (k : ℝ) := by
      symm; rw [← min_sub_sub_right]; congr 1; ring
    have hm2 : max (0 : ℝ) (vlo / q - (k : ℝ)) = max (k : ℝ) (vlo / q) - (k : ℝ) := by
      symm; rw [← max_sub_sub_right]; congr 1; ring
    linarith
  rw [Finset.sum_congr rfl hpt]
  rcases eq_or_lt_of_le hk₁_le_k₂ with heq | hlt
  · rw [heq, Finset.Icc_self, Finset.sum_singleton]
    have hlo1 : (k₂ : ℝ) ≤ vlo / q := by rw [← heq]; exact Nat.floor_le (div_nonneg hvlo_nn (le_of_lt hq_pos))
    have hhi2 : vhi / q < (k₂ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [min_eq_right (le_of_lt hhi2), max_eq_right hlo1]; ring
  · have hterm_mid : ∀ k ∈ Finset.Ioo k₁ k₂,
        min ((k : ℝ) + 1) (vhi / q) - max (k : ℝ) (vlo / q) = 1 := by
      intro k hk
      rw [Finset.mem_Ioo] at hk
      have h1 : (k : ℝ) + 1 ≤ vhi / q :=
        le_trans (by exact_mod_cast (show k + 1 ≤ k₂ by omega)) (Nat.floor_le (div_nonneg hvhi_nn (le_of_lt hq_pos)))
      have h2 : vlo / q ≤ (k : ℝ) :=
        le_trans (le_of_lt (Nat.lt_floor_add_one _)) (by exact_mod_cast (show k₁ + 1 ≤ k by omega))
      rw [min_eq_left h1, max_eq_left h2]; ring
    have hdecomp : Finset.Icc k₁ k₂ = insert k₁ (insert k₂ (Finset.Ioo k₁ k₂)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
    have hk1_not : k₁ ∉ insert k₂ (Finset.Ioo k₁ k₂) := by
      simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
    have hk2_not : k₂ ∉ Finset.Ioo k₁ k₂ := by simp only [Finset.mem_Ioo]; omega
    rw [hdecomp, Finset.sum_insert hk1_not, Finset.sum_insert hk2_not,
      Finset.sum_congr rfl hterm_mid, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_Ioo : ((Finset.Ioo k₁ k₂).card : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) - 1 := by
      have hc : (Finset.Ioo k₁ k₂).card = k₂ - k₁ - 1 := by rw [Nat.card_Ioo]
      rw [hc]
      have h2 : ((k₂ - k₁ - 1 : ℕ) : ℝ) + (k₁ : ℝ) + 1 = (k₂ : ℝ) := by
        exact_mod_cast (show k₂ - k₁ - 1 + k₁ + 1 = k₂ by omega)
      linarith
    rw [hcard_Ioo]
    have h1 : (k₁ : ℝ) + 1 ≤ vhi / q :=
      le_trans (by exact_mod_cast (show k₁ + 1 ≤ k₂ by omega)) (Nat.floor_le (div_nonneg hvhi_nn (le_of_lt hq_pos)))
    have h2 : (k₁ : ℝ) ≤ vlo / q := Nat.floor_le (div_nonneg hvlo_nn (le_of_lt hq_pos))
    have h3 : vhi / q ≤ (k₂ : ℝ) + 1 := le_of_lt (Nat.lt_floor_add_one _)
    have h4 : vlo / q ≤ (k₂ : ℝ) :=
      le_trans (le_of_lt (Nat.lt_floor_add_one _)) (by exact_mod_cast (show k₁ + 1 ≤ k₂ by omega))
    rw [min_eq_left h1, max_eq_right h2, min_eq_right h3, max_eq_left h4]
    ring

/-- Fixed-`u` fiber discrepancy summed over all period blocks `k`:
for `u ∈ [U, 16 U]` with `2 ≤ U ≤ V`, `u ≡ u₀ (mod S)`, `det G₀ ≡ H (mod S)`, `S` squarefree,
`(S, |H|) = 1`, `I₂ = [a₂, b₂] ⊆ [1, 16]`, `I₃ = [a₃, b₃] ⊆ [0, 1]`,
`|(fixedUFiber ...).card - (V (b₂ - a₂) (b₃ - a₃) / S²) * w_S(u)|`
  `≤ 193 * C₀ * V * U^(-1/8) * S² * gcd(u, |H|)^(1/4)`. -/
lemma fixedUFiber_discrepancy :
    ∃ C_fib : ℝ, 0 < C_fib ∧
      ∀ {U V : ℝ} {H : ℤ} {S u : ℕ} [NeZero u] [NeZero S] {u₀ c₀ v₀ d₀ : ℤ},
        2 ≤ U → U ≤ V →
        U ≤ (u : ℝ) → (u : ℝ) ≤ 16 * U →
        Squarefree S → Nat.Coprime S H.natAbs →
        (u : ZMod S) = (u₀ : ZMod S) →
        ((u₀ * d₀ - c₀ * v₀ : ℤ) : ZMod S) = (H : ZMod S) →
        ∀ {a₂ b₂ a₃ b₃ : ℝ}, 1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 → 0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
        ∀ {In2 In3 : ℝ → Prop} [DecidablePred In2] [DecidablePred In3],
          (∀ t, a₂ < t → t < b₂ → In2 t) → (∀ t, In2 t → a₂ ≤ t ∧ t ≤ b₂) →
          (∀ t, a₃ < t → t < b₃ → In3 t) → (∀ t, In3 t → a₃ ≤ t ∧ t ≤ b₃) →
          |((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).card : ℝ) -
              (V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2) *
                ∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ))| ≤
            C_fib * V * U ^ (-(1 : ℝ) / 8) * (S : ℝ) ^ 2 *
              ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨C₀, hC₀_pos, hbox⟩ := FixedURectangleDiscrepancy.fixed_u_unit_box_discrepancy_Ru
  refine ⟨300 * C₀, by positivity, ?_⟩
  intro U V H S u _ _ u₀ c₀ v₀ d₀ hU2 hUV hu_lo hu_hi hS_sqf hSH hu_mod hdet0
    a₂ b₂ a₃ b₃ ha2 hab2 hb2 ha3 hab3 hb3 In2 In3 _ _ hIn2o hIn2c hIn3o hIn3c
  set q : ℕ := u * S
  haveI : NeZero q := ⟨mul_ne_zero (NeZero.ne u) (NeZero.ne S)⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast NeZero.pos S
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast NeZero.pos u
  have hV_pos : 0 < V := by linarith
  have hIn2_range : ∀ v : ℕ, In2 ((v : ℝ) / V) → 1 ≤ v ∧ v ≤ Nat.floor (16 * V) := by
    intro v hv
    have hbd := hIn2c _ hv
    have hv_ge : V ≤ (v : ℝ) := by
      have : a₂ * V ≤ (v : ℝ) := (le_div_iff₀ hV_pos).mp hbd.1
      nlinarith
    have hv_le : (v : ℝ) ≤ 16 * V := by
      have : (v : ℝ) ≤ b₂ * V := (div_le_iff₀ hV_pos).mp hbd.2
      nlinarith
    exact ⟨by exact_mod_cast (show (1 : ℝ) ≤ (v : ℝ) by linarith), Nat.le_floor hv_le⟩
  set vlo : ℝ := V * a₂
  set vhi : ℝ := V * b₂
  have hvlo_nn : 0 ≤ vlo := mul_nonneg (le_of_lt hV_pos) (by linarith [ha2])
  have hvhi_nn : 0 ≤ vhi := mul_nonneg (le_of_lt hV_pos) (by linarith [ha2, hab2])
  have hvlo_le_hi : vlo ≤ vhi := mul_le_mul_of_nonneg_left hab2 (le_of_lt hV_pos)
  set k₁ : ℕ := Nat.floor (vlo / (q : ℝ))
  set k₂ : ℕ := Nat.floor (vhi / (q : ℝ))
  have hk₁_le_k₂ : k₁ ≤ k₂ := Nat.floor_mono (div_le_div_of_nonneg_right hvlo_le_hi (le_of_lt hq_pos))
  -- Every `v ∈ fixedUFiber` has `v / q ∈ Finset.Icc k₁ k₂`.
  have hmaps : ∀ v ∈ fixedUFiber V H S u c₀ v₀ d₀ In2 In3, v / q ∈ Finset.Icc k₁ k₂ := by
    intro v hv
    have hIn2 := (Finset.mem_filter.mp hv).2.1
    have hbd := hIn2c _ hIn2
    have hv_ge : vlo ≤ (v : ℝ) := by
      have := (le_div_iff₀ hV_pos).mp hbd.1; dsimp only [vlo]; nlinarith
    have hv_le : (v : ℝ) ≤ vhi := by
      have := (div_le_iff₀ hV_pos).mp hbd.2; dsimp only [vhi]; nlinarith
    rw [Finset.mem_Icc]
    constructor
    · -- `k₁ ≤ v / q`: `vlo / q ≤ v / q` implies `⌊vlo / q⌋ ≤ ⌊v / q⌋ = v / q`.
      have h1 : vlo / (q : ℝ) ≤ ((v / q : ℕ) : ℝ) + 1 := by
        have hlt : (v : ℝ) < ((v / q + 1 : ℕ) : ℝ) * (q : ℝ) := by
          have hnat : v < (v / q + 1) * q := by
            have := Nat.div_add_mod v q
            have := Nat.mod_lt v (NeZero.pos q)
            nlinarith
          exact_mod_cast hnat
        have : (v : ℝ) / (q : ℝ) < ((v / q : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hq_pos]; push_cast at hlt; linarith
        linarith [div_le_div_of_nonneg_right hv_ge (le_of_lt hq_pos)]
      have h2 : (k₁ : ℝ) < ((v / q : ℕ) : ℝ) + 1 := lt_of_le_of_lt (Nat.floor_le (by positivity))
        (by
          have hlt : (v : ℝ) < ((v / q + 1 : ℕ) : ℝ) * (q : ℝ) := by
            have := Nat.div_add_mod v q
            have := Nat.mod_lt v (NeZero.pos q)
            exact_mod_cast (show v < (v / q + 1) * q by nlinarith)
          have hlt' : (v : ℝ) / (q : ℝ) < ((v / q : ℕ) : ℝ) + 1 := by
            rw [div_lt_iff₀ hq_pos]; push_cast at hlt; linarith
          exact lt_of_le_of_lt (div_le_div_of_nonneg_right hv_ge (le_of_lt hq_pos)) hlt')
      have h3 : k₁ < v / q + 1 := by exact_mod_cast h2
      omega
    · -- `v / q ≤ k₂`
      have h1 : ((v / q : ℕ) : ℝ) ≤ vhi / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]
        have hnat : (v / q) * q ≤ v := Nat.div_mul_le_self v q
        have hr : ((v / q : ℕ) : ℝ) * (q : ℝ) ≤ (v : ℝ) := by exact_mod_cast hnat
        linarith
      exact Nat.le_floor h1
  -- Partition `fixedUFiber` by `v / q ∈ Icc k₁ k₂`.
  have hpart : ((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).card : ℝ) =
      ∑ k ∈ Finset.Icc k₁ k₂,
        (((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).filter (fun v => v / q = k)).card : ℝ) := by
    have hnat : (fixedUFiber V H S u c₀ v₀ d₀ In2 In3).card =
        ∑ k ∈ Finset.Icc k₁ k₂,
          ((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).filter (fun v => v / q = k)).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise hmaps)
    exact_mod_cast hnat
  -- Define block intervals `[α k, β k] ⊆ [0, 1]` and prove their lengths sum to `(vhi - vlo) / q`.
  let α : ℕ → ℝ := fun k => max 0 ((vlo - (k : ℝ) * (q : ℝ)) / (q : ℝ))
  let β : ℕ → ℝ := fun k => min 1 ((vhi - (k : ℝ) * (q : ℝ)) / (q : ℝ))
  have hαβ_valid : ∀ k ∈ Finset.Icc k₁ k₂, 0 ≤ α k ∧ α k ≤ β k ∧ β k ≤ 1 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨le_max_left _ _, ?_, min_le_left _ _⟩
    dsimp only [α, β]
    refine max_le (le_min zero_le_one ?_) (le_min ?_ ?_)
    · -- `0 ≤ (vhi - k q) / q` since `k ≤ k₂ ≤ vhi / q`
      have hk_le : (k : ℝ) ≤ vhi / (q : ℝ) := le_trans (by exact_mod_cast hk.2) (Nat.floor_le (by positivity))
      rw [le_div_iff₀ hq_pos] at hk_le
      exact div_nonneg (by linarith) (le_of_lt hq_pos)
    · -- `(vlo - k q) / q ≤ 1` since `vlo / q < k₁ + 1 ≤ k + 1`
      have hlt : vlo / (q : ℝ) < (k₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_ge : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      rw [div_le_one hq_pos]
      have : vlo < ((k : ℝ) + 1) * (q : ℝ) := by
        have : vlo / (q : ℝ) < (k : ℝ) + 1 := by linarith
        rwa [div_lt_iff₀ hq_pos] at this
      linarith
    · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hq_pos)
  have hsum_len : ∑ k ∈ Finset.Icc k₁ k₂, (β k - α k) = (vhi - vlo) / (q : ℝ) :=
    sum_block_lengths_eq hvlo_nn hvlo_le_hi hq_pos
  -- Per-block discrepancy bound using `fixedUFiber_block_card_eq` + `fixed_u_unit_box_discrepancy_Ru`!
  set A := localRoots u S c₀ v₀ d₀ H
  have hblock_err : ∀ k ∈ Finset.Icc k₁ k₂,
      |(((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).filter (fun v => v / q = k)).card : ℝ) -
          (A.card : ℝ) * ((b₃ - a₃) / (S : ℝ)) * (β k - α k)| ≤
        C₀ * (u : ℝ) ^ ((7 : ℝ) / 8) * (S : ℝ) ^ 2 * ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
    intro k hk
    rw [fixedUFiber_block_card_eq hIn2_range k]
    have hαβ := hαβ_valid k hk
    let Q₁ : ℝ → Prop := fun t => t < (1 : ℝ) / (S : ℝ) ∧ In3 ((S : ℝ) * t)
    let Q₂ : ℝ → Prop := fun t => 0 ≤ t ∧ t ≤ 1 ∧ In2 (((k : ℝ) * (q : ℝ) + t * (q : ℝ)) / V)
    have hfilt_eq :
        A.filter (fun cv =>
          ((cv.1.val : ℝ) / (q : ℝ) < (1 : ℝ) / (S : ℝ) ∧ In3 ((S : ℝ) * ((cv.1.val : ℝ) / (q : ℝ)))) ∧
          In2 (((k * q + cv.2.val : ℕ) : ℝ) / V)) =
        A.filter (fun cv => Q₁ ((cv.1.val : ℝ) / (q : ℝ)) ∧ Q₂ ((cv.2.val : ℝ) / (q : ℝ))) := by
      refine Finset.filter_congr (fun cv _ => ?_)
      have harg : (((k * q + cv.2.val : ℕ) : ℝ) / V) =
          ((k : ℝ) * (q : ℝ) + ((cv.2.val : ℝ) / (q : ℝ)) * (q : ℝ)) / V := by
        push_cast; rw [div_mul_cancel₀ _ (ne_of_gt hq_pos)]
      have ht0 : 0 ≤ (cv.2.val : ℝ) / (q : ℝ) := by positivity
      have ht1 : (cv.2.val : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast le_of_lt cv.2.val_lt)
      simp only [Q₁, Q₂, harg, ht0, ht1, true_and]
    rw [hfilt_eq]
    have hbd := hbox (u := u) (S := S) (u₀ := u₀) (c₀ := c₀) (v₀ := v₀) (d₀ := d₀) (H := H)
      hS_sqf hSH hu_mod hdet0
      (α₁ := a₃ / (S : ℝ)) (β₁ := b₃ / (S : ℝ)) (α₂ := α k) (β₂ := β k)
      (by positivity) (div_le_div_of_nonneg_right hab3 (le_of_lt hS_pos))
      (by rw [div_le_one hS_pos]; exact le_trans hb3 (by exact_mod_cast NeZero.pos S))
      hαβ.1 hαβ.2.1 hαβ.2.2 (Q₁ := Q₁) (Q₂ := Q₂)
      (fun t ht1 ht2 => by
        have ht_lt : t < 1 / (S : ℝ) := lt_of_lt_of_le ht2 (div_le_div_of_nonneg_right hb3 (le_of_lt hS_pos))
        refine ⟨ht_lt, hIn3o _ ?_ ?_⟩
        · rw [div_lt_iff₀ hS_pos] at ht1; linarith
        · rw [lt_div_iff₀ hS_pos] at ht2; linarith)
      (fun t ht => by
        have h3 := hIn3c _ ht.2
        exact ⟨(div_le_iff₀ hS_pos).mpr (by linarith), (le_div_iff₀ hS_pos).mpr (by linarith)⟩)
      (fun t ht1 ht2 => by
        have h0 : 0 ≤ t := le_of_lt (lt_of_le_of_lt hαβ.1 ht1)
        have hle1 : t ≤ 1 := le_of_lt (lt_of_lt_of_le ht2 hαβ.2.2)
        have h1 : (vlo - (k : ℝ) * (q : ℝ)) / (q : ℝ) < t := lt_of_le_of_lt (le_max_right _ _) ht1
        have h2 : t < (vhi - (k : ℝ) * (q : ℝ)) / (q : ℝ) := lt_of_lt_of_le ht2 (min_le_right _ _)
        rw [div_lt_iff₀ hq_pos] at h1
        rw [lt_div_iff₀ hq_pos] at h2
        refine ⟨h0, hle1, hIn2o _ ?_ ?_⟩
        · rw [lt_div_iff₀ hV_pos]; dsimp only [vlo] at h1; linarith
        · rw [div_lt_iff₀ hV_pos]; dsimp only [vhi] at h2; linarith)
      (fun t ⟨ht0, ht1, ht⟩ => by
        have h2 := hIn2c _ ht
        have hlo : vlo ≤ (k : ℝ) * (q : ℝ) + t * (q : ℝ) := by
          have := (le_div_iff₀ hV_pos).mp h2.1; dsimp only [vlo]; linarith
        have hhi : (k : ℝ) * (q : ℝ) + t * (q : ℝ) ≤ vhi := by
          have := (div_le_iff₀ hV_pos).mp h2.2; dsimp only [vhi]; linarith
        refine ⟨max_le ht0 ((div_le_iff₀ hq_pos).mpr (by linarith)),
          le_min ht1 ((le_div_iff₀ hq_pos).mpr (by linarith))⟩)
    rw [← sub_div] at hbd
    exact hbd
  -- Sum per-block discrepancies over `k ∈ Finset.Icc k₁ k₂`!
  have hmain_eq :
      ∑ k ∈ Finset.Icc k₁ k₂, (A.card : ℝ) * ((b₃ - a₃) / (S : ℝ)) * (β k - α k) =
        (V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2) *
          ∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [← Finset.mul_sum, hsum_len]
    have hcardA := RootCountAndLineEquidist.card_Ru_eq (u := u) (S := S)
      (u₀ := u₀) (c₀ := c₀) (v₀ := v₀) (d₀ := d₀) (H := H) hS_sqf hSH hu_mod hdet0
    change (A.card : ℝ) = _ at hcardA
    rw [hcardA]
    have hq_cast : (q : ℝ) = (u : ℝ) * (S : ℝ) := by push_cast [q]; rfl
    rw [hq_cast]
    dsimp only [vhi, vlo]
    field_simp [ne_of_gt hu_pos, ne_of_gt hS_pos]
  -- Bound the number of blocks: `(Icc k₁ k₂).card ≤ 17 * V / U`.
  have hblocks_le : ((Finset.Icc k₁ k₂).card : ℝ) ≤ 17 * (V / U) := by
    have hcard_eq : (Finset.Icc k₁ k₂).card = k₂ - k₁ + 1 := by rw [Nat.card_Icc]; omega
    have hk_diff : (k₂ : ℝ) - (k₁ : ℝ) ≤ (vhi - vlo) / (q : ℝ) + 1 := by
      have h1 : (k₂ : ℝ) ≤ vhi / (q : ℝ) := Nat.floor_le (div_nonneg hvhi_nn (le_of_lt hq_pos))
      have h2 : vlo / (q : ℝ) < (k₁ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [sub_div]; linarith
    have hcard_r : ((Finset.Icc k₁ k₂).card : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) + 1 := by
      rw [hcard_eq]
      have : ((k₂ - k₁ : ℕ) : ℝ) + (k₁ : ℝ) = (k₂ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk₁_le_k₂
      push_cast; linarith
    have hlen_le : (vhi - vlo) / (q : ℝ) ≤ 15 * (V / U) := by
      have hv_diff : vhi - vlo ≤ 15 * V := by dsimp only [vhi, vlo]; nlinarith
      have hq_ge : U ≤ (q : ℝ) := by
        have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast NeZero.pos S
        have hq_cast : (q : ℝ) = (u : ℝ) * (S : ℝ) := by push_cast [q]; rfl
        have hmul := mul_le_mul hu_lo hS1 zero_le_one (by linarith)
        rw [mul_one] at hmul
        linarith
      calc
        (vhi - vlo) / (q : ℝ) ≤ (15 * V) / U := div_le_div₀ (by positivity) hv_diff (by linarith) hq_ge
        _ = 15 * (V / U) := by ring
    have hVU_ge1 : 1 ≤ V / U := (one_le_div (by linarith [hU2])).mpr hUV
    linarith [hcard_r, hk_diff, hlen_le, hVU_ge1]
  -- Bound `(u : ℝ)^(7/8) ≤ 16 * U^(7/8)` and combine with `17 * (V / U)`.
  have hu78_le : (u : ℝ) ^ ((7 : ℝ) / 8) ≤ 16 * U ^ ((7 : ℝ) / 8) := by
    have h16_le : (16 : ℝ) ^ ((7 : ℝ) / 8) ≤ 16 := by
      calc
        (16 : ℝ) ^ ((7 : ℝ) / 8) ≤ (16 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 16 := Real.rpow_one 16
    calc
      (u : ℝ) ^ ((7 : ℝ) / 8) ≤ (16 * U) ^ ((7 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) hu_hi (by norm_num)
      _ = (16 : ℝ) ^ ((7 : ℝ) / 8) * U ^ ((7 : ℝ) / 8) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 16 * U ^ ((7 : ℝ) / 8) := mul_le_mul_of_nonneg_right h16_le (by positivity)
  have hU_exp : (V / U) * U ^ ((7 : ℝ) / 8) = V * U ^ (-(1 : ℝ) / 8) := by
    have hU_pos : 0 < U := by linarith
    rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one U, ← Real.rpow_add hU_pos]
    congr 2; norm_num
  rw [hpart, ← hmain_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.Icc k₁ k₂,
        ((((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).filter (fun v => v / q = k)).card : ℝ) -
          (A.card : ℝ) * ((b₃ - a₃) / (S : ℝ)) * (β k - α k))|
        ≤ ∑ k ∈ Finset.Icc k₁ k₂,
            |(((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).filter (fun v => v / q = k)).card : ℝ) -
              (A.card : ℝ) * ((b₃ - a₃) / (S : ℝ)) * (β k - α k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc k₁ k₂,
            (C₀ * (u : ℝ) ^ ((7 : ℝ) / 8) * (S : ℝ) ^ 2 *
              ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := Finset.sum_le_sum hblock_err
    _ = ((Finset.Icc k₁ k₂).card : ℝ) *
          (C₀ * (u : ℝ) ^ ((7 : ℝ) / 8) * (S : ℝ) ^ 2 *
            ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (17 * (V / U)) *
          (C₀ * (16 * U ^ ((7 : ℝ) / 8)) * (S : ℝ) ^ 2 *
            ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
          refine mul_le_mul hblocks_le ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu78_le (le_of_lt hC₀_pos)) (sq_nonneg _))
            (by positivity)
    _ = (272 * C₀) * ((V / U) * U ^ ((7 : ℝ) / 8)) * (S : ℝ) ^ 2 *
          ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by ring
    _ = (272 * C₀) * V * U ^ (-(1 : ℝ) / 8) * (S : ℝ) ^ 2 *
          ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by rw [hU_exp]; ring
    _ ≤ (300 * C₀) * V * U ^ (-(1 : ℝ) / 8) * (S : ℝ) ^ 2 *
          ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
          have h272 : 272 * C₀ ≤ 300 * C₀ := by linarith [hC₀_pos]
          have hrest : 0 ≤ V * U ^ (-(1 : ℝ) / 8) * (S : ℝ) ^ 2 *
              ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by positivity
          have hmul := mul_le_mul_of_nonneg_right h272 hrest
          linarith [hmul]

/-!
## Section 2: Exact `1 / ζ(2)` Constant Identity and Progression Sum of `w_S(u)`
-/

/-- Telescoping tail bound for `∑_{n > M} 1 / n²`: for `M ≥ 1` and `N ≥ M`,
`∑_{n ∈ Icc (M+1) N} 1 / n² ≤ 1 / M`. -/
lemma sum_inv_sq_tail_le {M N : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  have hstep : ∀ n ∈ Finset.Icc (M + 1) N,
      (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by rw [Finset.mem_Icc] at hn; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : (n - 1) + 1 = n := by omega
      have h1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    rw [hsub]
    have h1 : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
      field_simp [ne_of_gt hn_pos, show (n : ℝ) - 1 ≠ 0 by linarith]
      ring
    rw [h1]
    exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
  calc
    ∑ n ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc (M + 1) N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum hstep
    _ ≤ 1 / (M : ℝ) := by
          -- Elementary induction on `N`.
          induction N with
          | zero => simp
          | succ k ih =>
            by_cases hk : M + 1 ≤ k + 1
            · rcases eq_or_lt_of_le hk with heq | hlt
              · rw [← heq, Finset.Icc_self, Finset.sum_singleton]
                have h1 : M + 1 - 1 = M := by omega
                rw [h1]
                have : 0 ≤ (1 : ℝ) / ((M + 1 : ℕ) : ℝ) := by positivity
                linarith
              · have hsplit : Finset.Icc (M + 1) (k + 1) = insert (k + 1) (Finset.Icc (M + 1) k) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : (k + 1) ∉ Finset.Icc (M + 1) k := by simp
                -- Prove exact telescoping `= 1 / M - 1 / (k + 1)` via a tiny helper!
                have htel : ∀ r : ℕ, M ≤ r →
                    ∑ n ∈ Finset.Icc (M + 1) r, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                      1 / (M : ℝ) - 1 / (r : ℝ) := by
                  intro r
                  induction r with
                  | zero => intro h0; omega
                  | succ s ihs =>
                    intro hMs
                    rcases eq_or_lt_of_le hMs with rfl | hlt'
                    · simp
                    · have hMs' : M ≤ s := by omega
                      have hsp : Finset.Icc (M + 1) (s + 1) = insert (s + 1) (Finset.Icc (M + 1) s) := by
                        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                      have hnm : (s + 1) ∉ Finset.Icc (M + 1) s := by simp
                      rw [hsp, Finset.sum_insert hnm, ihs hMs']
                      have : s + 1 - 1 = s := by omega
                      rw [this]; ring
                rw [htel (k + 1) (by omega)]
                have : 0 ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
                linarith
            · have hemp : Finset.Icc (M + 1) (k + 1) = ∅ := Finset.Icc_eq_empty hk
              rw [hemp, Finset.sum_empty]
              positivity

/-- Partial sum `∑_{n ∈ Icc 1 N} 1 / n² ≤ 2` for every `N : ℕ`. -/
lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have htail := sum_inv_sq_tail_le (M := 1) (N := N) le_rfl
    norm_num at htail ⊢
    linarith

/-- Product expansion `∏_{p ∈ S.primeFactors} (1 - 1 / p²) = ∑_{d ∈ S.divisors} μ(d) / d²`
for every squarefree `S ≥ 1`. -/
lemma prod_one_sub_inv_sq_eq_moebius {S : ℕ} (hS_sqf : Squarefree S) :
    ∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2) =
      ∑ d ∈ S.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2 := by
  have hS_ne : S ≠ 0 := hS_sqf.ne_zero
  let P := S.primeFactors
  have hprod_expand :
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ) ^ 2) =
        ∑ T ∈ P.powerset, ((-1 : ℝ) ^ T.card) / ((∏ p ∈ T, p : ℕ) : ℝ) ^ 2 := by
    have h1 : ∏ p ∈ P, (-(1 : ℝ) / (p : ℝ) ^ 2 + 1) = ∑ T ∈ P.powerset, ∏ p ∈ T, (-(1 : ℝ) / (p : ℝ) ^ 2) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl (fun T _ => by simp)
    have h2 : ∀ p ∈ P, (1 : ℝ) - 1 / (p : ℝ) ^ 2 = -(1 : ℝ) / (p : ℝ) ^ 2 + 1 := fun _ _ => by ring
    rw [Finset.prod_congr rfl h2, h1]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    have hterm : ∀ p ∈ T, -(1 : ℝ) / (p : ℝ) ^ 2 = (-1 : ℝ) * (((p : ℝ) ^ 2)⁻¹) := fun _ _ => by ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_inv_distrib, Finset.prod_pow, ← Nat.cast_prod, div_eq_mul_inv]
  rw [hprod_expand]
  -- Biject `P.powerset` onto `S.divisors` via `T ↦ ∏ p ∈ T, p` (since `S` is squarefree!).
  refine Finset.sum_nbij (fun T => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
  · -- MapsTo
    intro T hT
    rw [Finset.mem_powerset] at hT
    have hT_dvd : (∏ p ∈ T, p) ∣ S := by
      have hS_eq : S = ∏ p ∈ P, p := (Nat.prod_primeFactors_of_squarefree hS_sqf).symm
      rw [hS_eq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hT
    exact Nat.mem_divisors.mpr ⟨hT_dvd, hS_ne⟩
  · -- InjOn
    intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
    have hpf : ∀ T : Finset ℕ, T ⊆ P → (∏ p ∈ T, p).primeFactors = T := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert q U hq ih =>
        intro hsub
        rw [Finset.prod_insert hq]
        have hq_p : Nat.Prime q := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self q U))
        have hU_sub : U ⊆ P := fun x hx => hsub (Finset.mem_insert_of_mem hx)
        have hprod_ne : ∏ p ∈ U, p ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors (hU_sub hp)).ne_zero)
        rw [Nat.primeFactors_mul hq_p.ne_zero hprod_ne, hq_p.primeFactors, ih hU_sub]
        ext x; simp
    have := congrArg Nat.primeFactors heq
    rwa [hpf T₁ hT₁, hpf T₂ hT₂] at this
  · -- SurjOn
    intro d hd
    rw [Finset.mem_coe] at hd
    have hd_dvd : d ∣ S := Nat.dvd_of_mem_divisors hd
    have hd_sqf : Squarefree d := hS_sqf.squarefree_of_dvd hd_dvd
    refine ⟨d.primeFactors, Finset.mem_coe.mpr (Finset.mem_powerset.mpr ?_),
      Nat.prod_primeFactors_of_squarefree hd_sqf⟩
    intro p hp
    have hp_p := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨hp_p, dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd_dvd, hS_ne⟩
  · -- Value equality: `μ(∏_{p ∈ T} p) = (-1)^|T|`.
    intro T hT
    rw [Finset.mem_powerset] at hT
    have hmoeb : ∀ U : Finset ℕ, (∀ p ∈ U, Nat.Prime p) →
        ((ArithmeticFunction.moebius (∏ p ∈ U, p) : ℤ) : ℝ) = (-1 : ℝ) ^ U.card := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; simp
      | @insert q U hq ih =>
        intro hUp
        rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq, pow_succ]
        have hq_p := hUp q (Finset.mem_insert_self q U)
        have hU_p : ∀ p ∈ U, Nat.Prime p := fun p hp => hUp p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime q (∏ p ∈ U, p) :=
          Nat.Coprime.prod_right (fun p hp => (Nat.coprime_primes hq_p (hU_p p hp)).mpr (fun heq => hq (heq ▸ hp)))
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hq_p]
        push_cast
        rw [ih hU_p]
        ring
    rw [hmoeb T (fun p hp => Nat.prime_of_mem_primeFactors (hT hp))]

private lemma abs_moebius_le_one (n : ℕ) : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

/-- Exact finite-truncation `1 / ζ(2)` Möbius sum estimate:
for every squarefree `S ≥ 1` and every `X ≥ 1`,
`|∑_{ℓ ∈ Icc 1 X, (ℓ, S) = 1} μ(ℓ) / ℓ² - (6 / π²) * (∏_{p ∣ S} (1 - 1/p²))⁻¹| ≤ 1 / X`. -/
theorem sum_moebius_coprime_inv_sq_approx {S X : ℕ} (hS_sqf : Squarefree S) (hX : 1 ≤ X) :
    |∑ ℓ ∈ (Finset.Icc 1 X).filter (fun ℓ => Nat.Coprime ℓ S),
        ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) ^ 2 -
      (6 / Real.pi ^ 2) * (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹| ≤
    1 / (X : ℝ) := by
  have hS_ne : S ≠ 0 := hS_sqf.ne_zero
  have hS_pos : 0 < S := Nat.pos_of_ne_zero hS_ne
  -- Define the two absolutely summable sequences on `ℕ`:
  -- `a ℓ = if ℓ ≥ 1 ∧ Coprime ℓ S then μ(ℓ) / ℓ² else 0`,
  -- `b m = if m ≥ 1 ∧ Coprime m S then 1 / m² else 0`.
  let a : ℕ → ℝ := fun ℓ => if 1 ≤ ℓ ∧ Nat.Coprime ℓ S then ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) ^ 2 else 0
  let b : ℕ → ℝ := fun m => if 1 ≤ m ∧ Nat.Coprime m S then (1 : ℝ) / (m : ℝ) ^ 2 else 0
  have hzeta_sum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
  have ha_abs : ∀ n : ℕ, |a n| ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    dsimp only [a]
    split_ifs with h
    · rw [abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
      exact div_le_div_of_nonneg_right (abs_moebius_le_one n) (sq_nonneg _)
    · simp
  have hb_abs : ∀ n : ℕ, |b n| ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n; dsimp only [b]; split_ifs <;> simp [abs_of_nonneg (sq_nonneg (n : ℝ))]
  have ha_summable : Summable a :=
    Summable.of_norm_bounded hzeta_sum (fun n => by simpa [Real.norm_eq_abs] using ha_abs n)
  have hb_summable : Summable b :=
    Summable.of_norm_bounded hzeta_sum (fun n => by simpa [Real.norm_eq_abs] using hb_abs n)
  -- Partial sum helper: `∑ n ∈ range (N+1), f n = ∑ n ∈ Icc 1 N, f n` when `f 0 = 0`.
  have hrange_eq : ∀ (f : ℕ → ℝ), f 0 = 0 → ∀ N : ℕ,
      ∑ n ∈ Finset.range (N + 1), f n = ∑ n ∈ Finset.Icc 1 N, f n := by
    intro f hf0 N
    have hsp : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0 : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
    rw [hsp, Finset.sum_insert h0, hf0, zero_add]
  -- Step 1: `∑' m, b m = (π² / 6) * ∏_{p ∣ S} (1 - 1/p²)`.
  have htsum_b : ∑' m : ℕ, b m = (Real.pi ^ 2 / 6) * ∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2) := by
    -- Show `|(∑_{d ∣ S} μ(d)/d²) * (∑_{n=1}^N 1/n²) - ∑_{m=1}^N b m| ≤ 4 * S / N` for `N ≥ S` and let `N → ∞`!
    have hdiff_bound : ∀ N : ℕ, S ≤ N →
        |(∑ d ∈ S.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2) *
            (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2) -
          ∑ m ∈ Finset.range (N + 1), b m| ≤ 4 * (S : ℝ) / (N : ℝ) := by
      intro N hSN
      have h0z : ((1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2) = 0 := by simp
      have h0b : b 0 = 0 := by simp [b]
      rw [hrange_eq _ h0z N, hrange_eq _ h0b N]
      -- Expand LHS over `(d, n) ∈ S.divisors × Icc 1 N` and split by `d * n ≤ N` vs `d * n > N`.
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let P_all := S.divisors ×ˢ Finset.Icc 1 N
      let P_le := P_all.filter (fun dn => dn.1 * dn.2 ≤ N)
      let P_gt := P_all.filter (fun dn => ¬ dn.1 * dn.2 ≤ N)
      rw [← Finset.sum_filter_add_sum_filter_not P_all (fun dn => dn.1 * dn.2 ≤ N)]
      -- The `P_le` sum equals `∑_{m ∈ Icc 1 N} b m` by grouping over `m = d * n` and Möbius inversion!
      have hPle_eq :
          ∑ dn ∈ P_le, (((ArithmeticFunction.moebius dn.1 : ℤ) : ℝ) / (dn.1 : ℝ) ^ 2) * ((1 : ℝ) / (dn.2 : ℝ) ^ 2) =
            ∑ m ∈ Finset.Icc 1 N, b m := by
        have hmap : ∀ dn ∈ P_le, dn.1 * dn.2 ∈ Finset.Icc 1 N := by
          intro ⟨d, n⟩ hdn
          rcases Finset.mem_filter.mp hdn with ⟨hprod, hle⟩
          rcases Finset.mem_product.mp hprod with ⟨hd, hn⟩
          rw [Finset.mem_Icc] at hn ⊢
          exact ⟨Nat.mul_pos (Nat.pos_of_mem_divisors hd) hn.1, hle⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmap]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hfib_eq :
            ∑ dn ∈ P_le.filter (fun dn => dn.1 * dn.2 = m),
                (((ArithmeticFunction.moebius dn.1 : ℤ) : ℝ) / (dn.1 : ℝ) ^ 2) * ((1 : ℝ) / (dn.2 : ℝ) ^ 2) =
              ((∑ d ∈ (Nat.gcd m S).divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
          have hpt : ∀ dn ∈ P_le.filter (fun dn => dn.1 * dn.2 = m),
              (((ArithmeticFunction.moebius dn.1 : ℤ) : ℝ) / (dn.1 : ℝ) ^ 2) * ((1 : ℝ) / (dn.2 : ℝ) ^ 2) =
              ((ArithmeticFunction.moebius dn.1 : ℤ) : ℝ) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
            intro ⟨d, n⟩ hdn
            have heq : d * n = m := (Finset.mem_filter.mp hdn).2
            have hm_cast : (m : ℝ) = (d : ℝ) * (n : ℝ) := by exact_mod_cast heq.symm
            rw [hm_cast]; ring
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, Int.cast_sum]
          congr 1
          refine Finset.sum_nbij (fun dn => dn.1) ?_ ?_ ?_ ?_
          · intro ⟨d, n⟩ hdn
            rcases Finset.mem_filter.mp hdn with ⟨hle, heq⟩
            have hdS : d ∣ S := Nat.dvd_of_mem_divisors (Finset.mem_product.mp (Finset.mem_filter.mp hle).1).1
            have hdm : d ∣ m := ⟨n, heq.symm⟩
            exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hdm hdS, Nat.ne_of_gt (Nat.gcd_pos_of_pos_right m hS_pos)⟩
          · intro ⟨d₁, n₁⟩ h1 ⟨d₂, n₂⟩ h2 heq
            dsimp only at heq
            have he1 : d₁ * n₁ = m := (Finset.mem_filter.mp h1).2
            have he2 : d₂ * n₂ = m := (Finset.mem_filter.mp h2).2
            have hd_pos : 0 < d₁ := Nat.pos_of_mem_divisors (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1
            exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hd_pos (by rw [he1, ← he2, heq]))
          · intro d hd
            rw [Finset.mem_coe] at hd
            have hd_dvd := Nat.dvd_of_mem_divisors hd
            have hdm : d ∣ m := dvd_trans hd_dvd (Nat.gcd_dvd_left m S)
            have hdS : d ∣ S := dvd_trans hd_dvd (Nat.gcd_dvd_right m S)
            have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
            refine ⟨(d, m / d), Finset.mem_coe.mpr ?_, rfl⟩
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
            have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
            have hm_le : m ≤ N := (Finset.mem_Icc.mp hm).2
            refine ⟨⟨⟨Nat.mem_divisors.mpr ⟨hdS, hS_ne⟩,
              ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdm) hd_pos, le_trans (Nat.div_le_self m d) hm_le⟩⟩,
              by dsimp only; omega⟩, hmul⟩
          · intro _ _; rfl
        rw [hfib_eq]
        -- `∑_{d ∣ gcd(m, S)} μ(d) = if gcd(m, S) = 1 then 1 else 0`.
        have hmoeb_sum : ∑ d ∈ (Nat.gcd m S).divisors, ArithmeticFunction.moebius d =
            if Nat.Coprime m S then 1 else 0 := by
          have h := ArithmeticFunction.moebius_mul_coe_zeta
          have hval := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd m S)) h
          simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
            ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at hval
          rw [Nat.sum_divisorsAntidiagonal (f := fun x y => ArithmeticFunction.moebius x *
            ((if y = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))] at hval
          have hclean :
              ∑ x ∈ (Nat.gcd m S).divisors,
                ArithmeticFunction.moebius x * ((if Nat.gcd m S / x = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
              ∑ x ∈ (Nat.gcd m S).divisors, ArithmeticFunction.moebius x := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            have hpos := Nat.gcd_pos_of_pos_right m hS_pos
            have hdiv_ne : Nat.gcd m S / x ≠ 0 :=
              Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hpos (Nat.dvd_of_mem_divisors hx)) (Nat.pos_of_mem_divisors hx))
            simp [hdiv_ne]
          rw [← hclean, hval]
        rw [hmoeb_sum]
        dsimp only [b]
        by_cases hcop : Nat.Coprime m S <;> simp [hm1, hcop]
      rw [hPle_eq, add_sub_cancel_left]
      -- Bound the tail `P_gt`: `d * n > N` with `d ≤ S` implies `n ≥ N / S + 1`!
      have hPgt_le :
          |∑ dn ∈ P_gt, (((ArithmeticFunction.moebius dn.1 : ℤ) : ℝ) / (dn.1 : ℝ) ^ 2) * ((1 : ℝ) / (dn.2 : ℝ) ^ 2)| ≤
            4 * (S : ℝ) / (N : ℝ) := by
        have hsub : P_gt ⊆ S.divisors ×ˢ Finset.Icc (N / S + 1) N := by
          intro ⟨d, n⟩ hdn
          rcases Finset.mem_filter.mp hdn with ⟨hprod, hgt⟩
          rcases Finset.mem_product.mp hprod with ⟨hd, hn⟩
          rw [Finset.mem_product, Finset.mem_Icc]
          refine ⟨hd, ?_, (Finset.mem_Icc.mp hn).2⟩
          have hd_le : d ≤ S := Nat.le_of_dvd hS_pos (Nat.dvd_of_mem_divisors hd)
          have hSn : N < S * n := lt_of_lt_of_le (Nat.not_le.mp hgt) (Nat.mul_le_mul_right n hd_le)
          have hdiv_lt : N / S < n := (Nat.div_lt_iff_lt_mul hS_pos).mpr (by linarith)
          omega
        have hNS_ge1 : 1 ≤ N / S := Nat.div_pos hSN hS_pos
        have htail := sum_inv_sq_tail_le (M := N / S) (N := N) hNS_ge1
        have hNS_ge : (N : ℝ) / (2 * (S : ℝ)) ≤ ((N / S : ℕ) : ℝ) := by
          have h1 : N < (N / S + 1) * S := by
            have := Nat.div_add_mod N S; have := Nat.mod_lt N hS_pos; nlinarith
          have h2 : N / S + 1 ≤ 2 * (N / S) := by omega
          have h3 : N ≤ 2 * (N / S) * S := le_trans (le_of_lt h1) (Nat.mul_le_mul_right S h2)
          have h3r : (N : ℝ) ≤ 2 * ((N / S : ℕ) : ℝ) * (S : ℝ) := by exact_mod_cast h3
          rw [div_le_iff₀ (by positivity)]
          linarith
        calc
          |∑ dn ∈ P_gt, (((ArithmeticFunction.moebius dn.1 : ℤ) : ℝ) / (dn.1 : ℝ) ^ 2) * ((1 : ℝ) / (dn.2 : ℝ) ^ 2)|
              ≤ ∑ dn ∈ P_gt, |(((ArithmeticFunction.moebius dn.1 : ℤ) : ℝ) / (dn.1 : ℝ) ^ 2) * ((1 : ℝ) / (dn.2 : ℝ) ^ 2)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ dn ∈ P_gt, ((1 : ℝ) / (dn.1 : ℝ) ^ 2) * ((1 : ℝ) / (dn.2 : ℝ) ^ 2) := by
                refine Finset.sum_le_sum (fun dn _ => ?_)
                rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (dn.1 : ℝ)),
                  abs_of_nonneg (show 0 ≤ (1 : ℝ) / (dn.2 : ℝ) ^ 2 by positivity)]
                exact mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (abs_moebius_le_one dn.1) (sq_nonneg _)) (by positivity)
          _ ≤ ∑ dn ∈ S.divisors ×ˢ Finset.Icc (N / S + 1) N, ((1 : ℝ) / (dn.1 : ℝ) ^ 2) * ((1 : ℝ) / (dn.2 : ℝ) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = (∑ d ∈ S.divisors, (1 : ℝ) / (d : ℝ) ^ 2) * (∑ n ∈ Finset.Icc (N / S + 1) N, (1 : ℝ) / (n : ℝ) ^ 2) := by
                rw [Finset.sum_product, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          _ ≤ 2 * (1 / ((N / S : ℕ) : ℝ)) := by
                have hd_sum : ∑ d ∈ S.divisors, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 := by
                  have hsub_d : S.divisors ⊆ Finset.Icc 1 S := fun d hd =>
                    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hS_pos (Nat.dvd_of_mem_divisors hd)⟩
                  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun _ _ _ => by positivity))
                    (sum_inv_sq_le_two S)
                exact mul_le_mul hd_sum htail (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
          _ ≤ 2 * (2 * (S : ℝ) / (N : ℝ)) := by
                have h1 : 1 / ((N / S : ℕ) : ℝ) ≤ 2 * (S : ℝ) / (N : ℝ) := by
                  have hNS_pos : (0 : ℝ) < ((N / S : ℕ) : ℝ) := by exact_mod_cast hNS_ge1
                  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
                  rw [div_le_div_iff₀ hNS_pos hN_pos, one_mul]
                  have := (div_le_iff₀ (show (0 : ℝ) < 2 * (S : ℝ) by positivity)).mp hNS_ge
                  linarith
                linarith
          _ = 4 * (S : ℝ) / (N : ℝ) := by ring
      exact hPgt_le
    -- Pass to the limit `N → ∞`: both sides converge, and `4 S / N → 0`.
    have htend_z : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2)
        atTop (𝓝 (Real.pi ^ 2 / 6)) :=
      (hasSum_zeta_two.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have htend_b : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (N + 1), b m) atTop (𝓝 (∑' m : ℕ, b m)) :=
      (hb_summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have htend_lhs : Tendsto (fun N : ℕ =>
        (∑ d ∈ S.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2) *
          (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2) -
        ∑ m ∈ Finset.range (N + 1), b m)
        atTop (𝓝 ((∑ d ∈ S.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2) *
          (Real.pi ^ 2 / 6) - ∑' m : ℕ, b m)) :=
      (htend_z.const_mul _).sub htend_b
    have htend_zero : Tendsto (fun N : ℕ => 4 * (S : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4 * (S : ℝ))
    have htend_diff0 : Tendsto (fun N : ℕ =>
        (∑ d ∈ S.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2) *
          (∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ) ^ 2) -
        ∑ m ∈ Finset.range (N + 1), b m) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ htend_zero
      filter_upwards [eventually_ge_atTop S] with N hN
      simpa [Real.norm_eq_abs] using hdiff_bound N hN
    have h0 := tendsto_nhds_unique htend_lhs htend_diff0
    rw [← prod_one_sub_inv_sq_eq_moebius hS_sqf] at h0
    linarith
  -- Step 2: `(∑' ℓ, a ℓ) * (∑' m, b m) = 1`.
  have hprod_ab : (∑' ℓ : ℕ, a ℓ) * (∑' m : ℕ, b m) = 1 := by
    -- Show `|(∑_{ℓ=1}^N a ℓ) * (∑_{m=1}^N b m) - 1| ≤ 8 / Nat.sqrt N` for `N ≥ 1` and let `N → ∞`!
    have hprod_bound : ∀ N : ℕ, 1 ≤ N →
        |(∑ ℓ ∈ Finset.range (N + 1), a ℓ) * (∑ m ∈ Finset.range (N + 1), b m) - 1| ≤
          8 / (Nat.sqrt N : ℝ) := by
      intro N hN1
      have h0a : a 0 = 0 := by simp [a]
      have h0b : b 0 = 0 := by simp [b]
      rw [hrange_eq a h0a N, hrange_eq b h0b N]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      let P_all := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
      let P_le := P_all.filter (fun p => p.1 * p.2 ≤ N)
      let P_gt := P_all.filter (fun p => ¬ p.1 * p.2 ≤ N)
      rw [← Finset.sum_filter_add_sum_filter_not P_all (fun p => p.1 * p.2 ≤ N)]
      -- The `P_le` sum equals `1` by grouping over `k = ℓ * m` and Möbius inversion!
      have hPle_eq : ∑ p ∈ P_le, a p.1 * b p.2 = 1 := by
        have hmap : ∀ p ∈ P_le, p.1 * p.2 ∈ Finset.Icc 1 N := by
          intro ⟨ℓ, m⟩ hp
          rcases Finset.mem_filter.mp hp with ⟨hprod, hle⟩
          rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
          rw [Finset.mem_Icc] at h1 h2 ⊢
          exact ⟨Nat.mul_pos h1.1 h2.1, hle⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmap]
        have hfib : ∀ k ∈ Finset.Icc 1 N,
            ∑ p ∈ P_le.filter (fun p => p.1 * p.2 = k), a p.1 * b p.2 = if k = 1 then (1 : ℝ) else 0 := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_le : k ≤ N := (Finset.mem_Icc.mp hk).2
          by_cases hcop_k : Nat.Coprime k S
          · have hpt : ∀ p ∈ P_le.filter (fun p => p.1 * p.2 = k),
                a p.1 * b p.2 = ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
              intro ⟨ℓ, m⟩ hp
              rcases Finset.mem_filter.mp hp with ⟨hle, heq⟩
              rcases Finset.mem_product.mp (Finset.mem_filter.mp hle).1 with ⟨h1, h2⟩
              have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp h1).1
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp h2).1
              have hcop1 : Nat.Coprime ℓ S := hcop_k.coprime_dvd_left ⟨m, heq.symm⟩
              have hcop2 : Nat.Coprime m S := hcop_k.coprime_dvd_left ⟨ℓ, by rw [mul_comm]; exact heq.symm⟩
              dsimp only [a, b]
              rw [if_pos ⟨hℓ1, hcop1⟩, if_pos ⟨hm1, hcop2⟩]
              have hk_cast : (k : ℝ) = (ℓ : ℝ) * (m : ℝ) := by exact_mod_cast heq.symm
              rw [hk_cast]; ring
            rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
            have hbij : ∑ p ∈ P_le.filter (fun p => p.1 * p.2 = k), ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) =
                ((∑ ℓ ∈ k.divisors, ArithmeticFunction.moebius ℓ : ℤ) : ℝ) := by
              rw [Int.cast_sum]
              refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
              · intro ⟨ℓ, m⟩ hp
                have heq : ℓ * m = k := (Finset.mem_filter.mp hp).2
                exact Nat.mem_divisors.mpr ⟨⟨m, heq.symm⟩, by omega⟩
              · intro ⟨ℓ₁, m₁⟩ h1 ⟨ℓ₂, m₂⟩ h2 heq
                dsimp only at heq
                have he1 : ℓ₁ * m₁ = k := (Finset.mem_filter.mp h1).2
                have he2 : ℓ₂ * m₂ = k := (Finset.mem_filter.mp h2).2
                have hℓ1 : 0 < ℓ₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1).1
                exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hℓ1 (by rw [he1, ← he2, heq]))
              · intro ℓ hℓ
                rw [Finset.mem_coe] at hℓ
                have hℓk : ℓ ∣ k := Nat.dvd_of_mem_divisors hℓ
                have hℓ_pos : 0 < ℓ := Nat.pos_of_mem_divisors hℓ
                have hmul : ℓ * (k / ℓ) = k := Nat.mul_div_cancel' hℓk
                refine ⟨(ℓ, k / ℓ), Finset.mem_coe.mpr ?_, rfl⟩
                rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
                refine ⟨⟨⟨⟨hℓ_pos, le_trans (Nat.le_of_dvd (by omega) hℓk) hk_le⟩,
                  ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hℓk) hℓ_pos, le_trans (Nat.div_le_self k ℓ) hk_le⟩⟩,
                  by dsimp only; omega⟩, hmul⟩
              · intro _ _; rfl
            rw [hbij]
            have hmoeb_sum : ∑ ℓ ∈ k.divisors, ArithmeticFunction.moebius ℓ = if k = 1 then 1 else 0 := by
              have h := ArithmeticFunction.moebius_mul_coe_zeta
              have hval := congrArg (fun f : ArithmeticFunction ℤ => f k) h
              simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
                ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at hval
              rw [Nat.sum_divisorsAntidiagonal (f := fun x y => ArithmeticFunction.moebius x *
                ((if y = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))] at hval
              have hclean :
                  ∑ x ∈ k.divisors,
                    ArithmeticFunction.moebius x * ((if k / x = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
                  ∑ x ∈ k.divisors, ArithmeticFunction.moebius x := by
                refine Finset.sum_congr rfl (fun x hx => ?_)
                have hdiv_ne : k / x ≠ 0 :=
                  Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hx)) (Nat.pos_of_mem_divisors hx))
                simp [hdiv_ne]
              rw [← hclean, hval]
            rw [hmoeb_sum]
            split_ifs with hk1'
            · subst hk1'; simp
            · simp
          · -- Not coprime to `S`: `k ≠ 1`, and for every `ℓ * m = k`, either `¬ Coprime ℓ S` or `¬ Coprime m S`.
            have hk_ne1 : k ≠ 1 := fun heq => hcop_k (by rw [heq]; exact Nat.coprime_one_left S)
            rw [if_neg hk_ne1]
            refine Finset.sum_eq_zero (fun ⟨ℓ, m⟩ hp => ?_)
            have heq : ℓ * m = k := (Finset.mem_filter.mp hp).2
            have hnot_both : ¬ (Nat.Coprime ℓ S ∧ Nat.Coprime m S) := by
              rintro ⟨h1, h2⟩
              exact hcop_k (heq ▸ Nat.Coprime.mul_left h1 h2)
            by_cases h1 : Nat.Coprime ℓ S
            · have h2 : ¬ Nat.Coprime m S := fun h2 => hnot_both ⟨h1, h2⟩
              dsimp only [b]; rw [if_neg (fun h => h2 h.2), mul_zero]
            · dsimp only [a]; rw [if_neg (fun h => h1 h.2), zero_mul]
        rw [Finset.sum_congr rfl hfib, Finset.sum_ite_eq']
        have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
        simp [h1_mem]
      rw [hPle_eq, add_sub_cancel_left]
      -- Bound `P_gt`: `ℓ * m > N` implies `ℓ > √N` or `m > √N`!
      set R : ℕ := Nat.sqrt N
      have hR_ge1 : 1 ≤ R := Nat.sqrt_pos.mpr hN1
      have hsub : P_gt ⊆ (Finset.Icc (R + 1) N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Icc (R + 1) N) := by
        intro ⟨ℓ, m⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hgt⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
        simp only [Finset.mem_union, Finset.mem_product, Finset.mem_Icc] at h1 h2 ⊢
        by_cases hℓ : R < ℓ
        · left; exact ⟨⟨by omega, h1.2⟩, h2⟩
        · right
          have hm : R < m := by
            by_contra hm'
            have hℓ_le : ℓ ≤ R := by omega
            have hm_le : m ≤ R := by omega
            have hmul : ℓ * m ≤ R * R := Nat.mul_le_mul hℓ_le hm_le
            have hsq : R * R ≤ N := Nat.sqrt_le N
            exact hgt (le_trans hmul hsq)
          exact ⟨h1, ⟨by omega, h2.2⟩⟩
      have htail := sum_inv_sq_tail_le (M := R) (N := N) hR_ge1
      have hfull := sum_inv_sq_le_two N
      have hunion_le :
          ∑ p ∈ (Finset.Icc (R + 1) N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Icc (R + 1) N),
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) ≤
          (∑ p ∈ Finset.Icc (R + 1) N ×ˢ Finset.Icc 1 N, ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) +
          (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc (R + 1) N, ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) := by
        have h := Finset.sum_union_inter (s₁ := Finset.Icc (R + 1) N ×ˢ Finset.Icc 1 N)
          (s₂ := Finset.Icc 1 N ×ˢ Finset.Icc (R + 1) N)
          (f := fun p : ℕ × ℕ => ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2))
        have hnn : 0 ≤ ∑ p ∈ (Finset.Icc (R + 1) N ×ˢ Finset.Icc 1 N) ∩ (Finset.Icc 1 N ×ˢ Finset.Icc (R + 1) N),
            ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        linarith
      calc
        |∑ p ∈ P_gt, a p.1 * b p.2|
            ≤ ∑ p ∈ P_gt, |a p.1 * b p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ P_gt, ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
              refine Finset.sum_le_sum (fun p _ => ?_)
              rw [abs_mul]
              exact mul_le_mul (ha_abs p.1) (hb_abs p.2) (abs_nonneg _) (by positivity)
        _ ≤ ∑ p ∈ (Finset.Icc (R + 1) N ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ Finset.Icc (R + 1) N),
              ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ (∑ p ∈ Finset.Icc (R + 1) N ×ˢ Finset.Icc 1 N, ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) +
            (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc (R + 1) N, ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) :=
              hunion_le
        _ = (∑ ℓ ∈ Finset.Icc (R + 1) N, (1 : ℝ) / (ℓ : ℝ) ^ 2) * (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) +
            (∑ ℓ ∈ Finset.Icc 1 N, (1 : ℝ) / (ℓ : ℝ) ^ 2) * (∑ m ∈ Finset.Icc (R + 1) N, (1 : ℝ) / (m : ℝ) ^ 2) := by
              simp_rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
        _ ≤ (1 / (R : ℝ)) * 2 + 2 * (1 / (R : ℝ)) := by
              have h1 := mul_le_mul htail hfull (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
              have h2 := mul_le_mul hfull htail (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
              linarith
        _ = 4 * (1 / (R : ℝ)) := by ring
        _ ≤ 8 * (1 / (R : ℝ)) := by
              have h0 : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
              linarith
        _ = 8 / (R : ℝ) := by ring
    have htend_a : Tendsto (fun N : ℕ => ∑ ℓ ∈ Finset.range (N + 1), a ℓ) atTop (𝓝 (∑' ℓ : ℕ, a ℓ)) :=
      (ha_summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have htend_b : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (N + 1), b m) atTop (𝓝 (∑' m : ℕ, b m)) :=
      (hb_summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have htend_lhs := (htend_a.mul htend_b).sub (tendsto_const_nhds (x := (1 : ℝ)))
    have htend_sqrt : Tendsto (fun N : ℕ => (Nat.sqrt N : ℝ)) atTop atTop := by
      refine tendsto_natCast_atTop_atTop.comp ?_
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨M * M, fun N hN => Nat.le_sqrt.mpr hN⟩
    have htend_zero : Tendsto (fun N : ℕ => 8 / (Nat.sqrt N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp htend_sqrt).const_mul (8 : ℝ)
    have htend_diff0 : Tendsto (fun N : ℕ =>
        (∑ ℓ ∈ Finset.range (N + 1), a ℓ) * (∑ m ∈ Finset.range (N + 1), b m) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ htend_zero
      filter_upwards [eventually_ge_atTop 1] with N hN
      simpa [Real.norm_eq_abs] using hprod_bound N hN
    have h0 := tendsto_nhds_unique htend_lhs htend_diff0
    linarith
  -- Step 3: Solve for `∑' ℓ, a ℓ = (6 / π²) * (∏_{p ∣ S} (1 - 1/p²))⁻¹` and bound the tail `> X` by `1 / X`!
  have htsum_a : ∑' ℓ : ℕ, a ℓ =
      (6 / Real.pi ^ 2) * (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹ := by
    have hpi_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt Real.pi_pos)
    have hprod_ne : (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) ≠ 0 :=
      ne_of_gt prod_one_sub_inv_sq_pos
    rw [htsum_b] at hprod_ab
    have hmul := congrArg (fun x => x * ((6 / Real.pi ^ 2) * (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹)) hprod_ab
    have hcancel : ((Real.pi ^ 2 / 6) * ∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) *
        ((6 / Real.pi ^ 2) * (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹) = 1 := by
      field_simp [hpi_ne, hprod_ne]
    linear_combination hmul - (∑' ℓ : ℕ, a ℓ) * hcancel
  -- Match the finite sum with `∑ ℓ ∈ range (X + 1), a ℓ` and bound `|∑_{ℓ ≤ X} a ℓ - ∑' ℓ, a ℓ| ≤ 1 / X`!
  have hfin_eq :
      ∑ ℓ ∈ (Finset.Icc 1 X).filter (fun ℓ => Nat.Coprime ℓ S),
          ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) ^ 2 =
        ∑ ℓ ∈ Finset.range (X + 1), a ℓ := by
    rw [hrange_eq a (by simp [a]) X, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    dsimp only [a]
    by_cases hcop : Nat.Coprime ℓ S <;> simp [hℓ1, hcop]
  rw [hfin_eq, ← htsum_a]
  -- For every `N ≥ X`, `|∑_{ℓ ≤ X} a ℓ - ∑_{ℓ ≤ N} a ℓ| ≤ 1 / X`; take `N → ∞`!
  have htail_N : ∀ N : ℕ, X ≤ N →
      |∑ ℓ ∈ Finset.range (X + 1), a ℓ - ∑ ℓ ∈ Finset.range (N + 1), a ℓ| ≤ 1 / (X : ℝ) := by
    intro N hXN
    have h0a : a 0 = 0 := by simp [a]
    rw [hrange_eq a h0a X, hrange_eq a h0a N]
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 X ∪ Finset.Icc (X + 1) N := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 X) (Finset.Icc (X + 1) N) := by
      rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, sub_add_cancel_left, abs_neg]
    calc
      |∑ ℓ ∈ Finset.Icc (X + 1) N, a ℓ| ≤ ∑ ℓ ∈ Finset.Icc (X + 1) N, |a ℓ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ ∈ Finset.Icc (X + 1) N, (1 : ℝ) / (ℓ : ℝ) ^ 2 := Finset.sum_le_sum (fun ℓ _ => ha_abs ℓ)
      _ ≤ 1 / (X : ℝ) := sum_inv_sq_tail_le hX
  have htend_abs : Tendsto (fun N : ℕ => |∑ ℓ ∈ Finset.range (X + 1), a ℓ - ∑ ℓ ∈ Finset.range (N + 1), a ℓ|)
      atTop (𝓝 |∑ ℓ ∈ Finset.range (X + 1), a ℓ - ∑' ℓ : ℕ, a ℓ|) :=
    ((tendsto_const_nhds.sub ((ha_summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))).abs)
  exact le_of_tendsto htend_abs (by filter_upwards [eventually_ge_atTop X] with N hN; exact htail_N N hN)

/-- Main-term progression sum of `w_S(u)` (`paper/main.tex` line 449):
for `U ≥ 2`, `S ≥ 1` squarefree, `u₀ : ℤ`, and `I₁ = [a₁, b₁] ⊆ [1, 16]` (with `In1` sandwiched
between open and closed),
`|∑_{u ∈ U I₁, u ≡ u₀ (mod S)} w_S(u) - (U (b₁ - a₁) / S) * (6 / π²) * (∏_{p ∣ S} (1 - 1/p²))⁻¹|`
  `≤ 12 + 2 * log (16 U)`. -/
theorem sum_wS_in_prog_box {U : ℝ} {S : ℕ} [NeZero S] {u₀ : ℤ}
    (hU2 : 2 ≤ U) (hS_sqf : Squarefree S)
    {a₁ b₁ : ℝ} (ha1 : 1 ≤ a₁) (hab1 : a₁ ≤ b₁) (hb1 : b₁ ≤ 16)
    {In1 : ℝ → Prop} [DecidablePred In1]
    (hIn1o : ∀ t, a₁ < t → t < b₁ → In1 t)
    (hIn1c : ∀ t, In1 t → a₁ ≤ t ∧ t ≤ b₁) :
    |∑ u ∈ (Finset.Icc (1 : ℕ) (Nat.floor (16 * U))).filter (fun u : ℕ => In1 ((u : ℝ) / U) ∧ (u : ZMod S) = (u₀ : ZMod S)),
        (∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) -
      (U * (b₁ - a₁) / (S : ℝ)) * (6 / Real.pi ^ 2) *
        (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹| ≤
      12 + 2 * Real.log (16 * U) := by
  set X : ℕ := Nat.floor (16 * U)
  have hX_ge1 : 1 ≤ X := Nat.le_floor (by push_cast; linarith)
  have hU_pos : 0 < U := by linarith
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast NeZero.pos S
  set U_set : Finset ℕ := (Finset.Icc (1 : ℕ) X).filter (fun u : ℕ => In1 ((u : ℝ) / U) ∧ (u : ZMod S) = (u₀ : ZMod S))
  -- Expand each `w_S(u)` via `wS_eq_moebius_sum` and interchange sums over `ℓ ∈ Icc 1 X` coprime to `S`.
  have hexpand :
      ∑ u ∈ U_set, (∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) =
        ∑ ℓ ∈ (Finset.Icc 1 X).filter (fun ℓ => Nat.Coprime ℓ S),
          (((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ)) *
            ((U_set.filter (fun u => ℓ ∣ u)).card : ℝ) := by
    have hpt : ∀ u ∈ U_set,
        (∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) =
          ∑ ℓ ∈ (Finset.Icc 1 X).filter (fun ℓ => Nat.Coprime ℓ S),
            if ℓ ∣ u then ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) else 0 := by
      intro u hu
      have hu_mem := (Finset.mem_filter.mp hu).1
      have hu_pos : 0 < u := (Finset.mem_Icc.mp hu_mem).1
      have hu_le : u ≤ X := (Finset.mem_Icc.mp hu_mem).2
      rw [RootCountAndLineEquidist.wS_eq_moebius_sum (Nat.ne_of_gt hu_pos) (NeZero.ne S)]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext ℓ
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hℓu, _⟩, hcop⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hℓu hu_pos, le_trans (Nat.le_of_dvd hu_pos hℓu) hu_le⟩, hcop⟩, hℓu⟩
      · rintro ⟨⟨_, hcop⟩, hℓu⟩
        exact ⟨⟨hℓu, Nat.ne_of_gt hu_pos⟩, hcop⟩
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hexpand]
  -- For each `ℓ ∈ Icc 1 X` with `(ℓ, S) = 1`, `U_set.filter (ℓ ∣ u)` is a single progression mod `ℓ * S`!
  have hprog_card : ∀ ℓ ∈ (Finset.Icc 1 X).filter (fun ℓ => Nat.Coprime ℓ S),
      |((U_set.filter (fun u => ℓ ∣ u)).card : ℝ) - U * (b₁ - a₁) / ((ℓ * S : ℕ) : ℝ)| ≤ 2 := by
    intro ℓ hℓ
    rcases Finset.mem_filter.mp hℓ with ⟨hℓI, hcop⟩
    have hℓ_pos : 0 < ℓ := (Finset.mem_Icc.mp hℓI).1
    haveI : NeZero ℓ := ⟨Nat.ne_of_gt hℓ_pos⟩
    haveI : NeZero (ℓ * S) := ⟨mul_ne_zero (NeZero.ne ℓ) (NeZero.ne S)⟩
    -- CRT lift `r : ℤ` with `r ≡ 0 (mod ℓ)` and `r ≡ u₀ (mod S)`.
    let eCRT := ZMod.chineseRemainder hcop
    set r : ℤ := ((eCRT.symm ((0 : ZMod ℓ), (u₀ : ZMod S))).val : ℤ)
    have hr_mod : ∀ u : ℕ, ((u : ZMod (ℓ * S)) = (r : ZMod (ℓ * S))) ↔ (ℓ ∣ u ∧ (u : ZMod S) = (u₀ : ZMod S)) := by
      intro u
      have hrm : (r : ZMod (ℓ * S)) = eCRT.symm ((0 : ZMod ℓ), (u₀ : ZMod S)) := by
        dsimp only [r]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hrm]
      constructor
      · intro h
        have h1 := congrArg eCRT h
        rw [eCRT.apply_symm_apply] at h1
        have hnat : eCRT (u : ZMod (ℓ * S)) = ((u : ZMod ℓ), (u : ZMod S)) := by rw [map_natCast]; rfl
        rw [hnat] at h1
        have hℓ0 : (u : ZMod ℓ) = 0 := congrArg Prod.fst h1
        exact ⟨(ZMod.natCast_eq_zero_iff u ℓ).mp hℓ0, congrArg Prod.snd h1⟩
      · rintro ⟨hℓu, huS⟩
        apply eCRT.injective
        rw [eCRT.apply_symm_apply]
        have hnat : eCRT (u : ZMod (ℓ * S)) = ((u : ZMod ℓ), (u : ZMod S)) := by rw [map_natCast]; rfl
        rw [hnat]
        exact Prod.ext ((ZMod.natCast_eq_zero_iff u ℓ).mpr hℓu) huS
    have hset_eq : U_set.filter (fun u => ℓ ∣ u) =
        (Finset.Icc (1 : ℕ) (X + 1)).filter (fun u : ℕ => In1 ((u : ℝ) / U) ∧ (u : ZMod (ℓ * S)) = (r : ZMod (ℓ * S))) := by
      ext u
      simp only [U_set, Finset.mem_filter, Finset.mem_Icc, hr_mod]
      constructor
      · rintro ⟨⟨⟨hu1, huX⟩, hIn1, huS⟩, hℓu⟩
        exact ⟨⟨hu1, by omega⟩, hIn1, hℓu, huS⟩
      · rintro ⟨⟨hu1, _⟩, hIn1, hℓu, huS⟩
        have hu_le : (u : ℝ) ≤ 16 * U := by
          have := (div_le_iff₀ hU_pos).mp (hIn1c _ hIn1).2
          nlinarith
        exact ⟨⟨⟨hu1, Nat.le_floor hu_le⟩, hIn1, huS⟩, hℓu⟩
    rw [hset_eq]
    have hhi_le : U * b₁ ≤ ((X + 1 : ℕ) : ℝ) := by
      have hlt : 16 * U < (X : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast
      nlinarith
    have hbd := card_prog_in_interval (X := X + 1) (m := ℓ * S)
      (lo := U * a₁) (hi := U * b₁) (by nlinarith) (by nlinarith) hhi_le r
      (In := fun t => In1 (t / U))
      (fun t ht1 ht2 => hIn1o _ ((lt_div_iff₀ hU_pos).mpr (by linarith)) ((div_lt_iff₀ hU_pos).mpr (by linarith)))
      (fun t ht => by
        have h := hIn1c _ ht
        exact ⟨by have := (le_div_iff₀ hU_pos).mp h.1; linarith,
          by have := (div_le_iff₀ hU_pos).mp h.2; linarith⟩)
    have hdiff_eq : U * b₁ - U * a₁ = U * (b₁ - a₁) := by ring
    rwa [hdiff_eq] at hbd
  -- Combine `hprog_card` with `sum_moebius_coprime_inv_sq_approx` and `harmonic_sum_le_one_add_log`!
  set D := (Finset.Icc 1 X).filter (fun ℓ => Nat.Coprime ℓ S)
  have hsplit_main :
      ∑ ℓ ∈ D, (((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ)) *
          ((U_set.filter (fun u => ℓ ∣ u)).card : ℝ) -
        (U * (b₁ - a₁) / (S : ℝ)) * (6 / Real.pi ^ 2) *
          (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹ =
      (∑ ℓ ∈ D, (((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ)) *
          (((U_set.filter (fun u => ℓ ∣ u)).card : ℝ) - U * (b₁ - a₁) / ((ℓ * S : ℕ) : ℝ))) +
      (U * (b₁ - a₁) / (S : ℝ)) *
        (∑ ℓ ∈ D, ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) ^ 2 -
          (6 / Real.pi ^ 2) * (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹) := by
    have hmain_sum :
        ∑ ℓ ∈ D, (((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ)) *
            (U * (b₁ - a₁) / ((ℓ * S : ℕ) : ℝ)) =
          (U * (b₁ - a₁) / (S : ℝ)) *
            ∑ ℓ ∈ D, ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      push_cast; ring
    have hsub_sum :
        ∑ ℓ ∈ D, (((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ)) *
            (((U_set.filter (fun u => ℓ ∣ u)).card : ℝ) - U * (b₁ - a₁) / ((ℓ * S : ℕ) : ℝ)) =
          (∑ ℓ ∈ D, (((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ)) *
            ((U_set.filter (fun u => ℓ ∣ u)).card : ℝ)) -
          (∑ ℓ ∈ D, (((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ)) *
            (U * (b₁ - a₁) / ((ℓ * S : ℕ) : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hsub_sum, hmain_sum]
    ring
  rw [hsplit_main]
  have hpart1 :
      |∑ ℓ ∈ D, (((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ)) *
          (((U_set.filter (fun u => ℓ ∣ u)).card : ℝ) - U * (b₁ - a₁) / ((ℓ * S : ℕ) : ℝ))| ≤
        2 + 2 * Real.log (16 * U) := by
    have hX_le : (X : ℝ) ≤ 16 * U := Nat.floor_le (by positivity)
    have hharm := FixedURectangleDiscrepancy.harmonic_sum_le_one_add_log hX_ge1
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (16 * U) :=
      Real.log_le_log (by exact_mod_cast hX_ge1) hX_le
    calc
      |∑ ℓ ∈ D, (((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ)) *
          (((U_set.filter (fun u => ℓ ∣ u)).card : ℝ) - U * (b₁ - a₁) / ((ℓ * S : ℕ) : ℝ))|
          ≤ ∑ ℓ ∈ D, |(((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ)) *
              (((U_set.filter (fun u => ℓ ∣ u)).card : ℝ) - U * (b₁ - a₁) / ((ℓ * S : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ ∈ D, ((1 : ℝ) / (ℓ : ℝ)) * 2 := by
            refine Finset.sum_le_sum (fun ℓ hℓ => ?_)
            rw [abs_mul, abs_div, abs_of_nonneg (show 0 ≤ (ℓ : ℝ) by positivity)]
            exact mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_le_one ℓ) (by positivity))
              (hprog_card ℓ hℓ) (abs_nonneg _) (by positivity)
      _ ≤ ∑ ℓ ∈ Finset.Icc 1 X, ((1 : ℝ) / (ℓ : ℝ)) * 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 2 * ∑ ℓ ∈ Finset.Icc 1 X, (1 : ℝ) / (ℓ : ℝ) := by rw [← Finset.sum_mul]; ring
      _ ≤ 2 * (1 + Real.log (X : ℝ)) := by linarith
      _ ≤ 2 + 2 * Real.log (16 * U) := by linarith
  have hpart2 :
      |(U * (b₁ - a₁) / (S : ℝ)) *
        (∑ ℓ ∈ D, ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) ^ 2 -
          (6 / Real.pi ^ 2) * (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹)| ≤ 10 := by
    have hmoeb := sum_moebius_coprime_inv_sq_approx hS_sqf hX_ge1
    have hX_ge : 8 * U ≤ (X : ℝ) := by
      have hlt : 16 * U < (X : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hcoef_nn : 0 ≤ U * (b₁ - a₁) / (S : ℝ) := by
      exact div_nonneg (mul_nonneg (le_of_lt hU_pos) (by linarith)) (le_of_lt hS_pos)
    rw [abs_mul, abs_of_nonneg hcoef_nn]
    calc
      (U * (b₁ - a₁) / (S : ℝ)) *
          |∑ ℓ ∈ D, ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) ^ 2 -
            (6 / Real.pi ^ 2) * (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹|
          ≤ (U * (b₁ - a₁) / (S : ℝ)) * (1 / (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hmoeb hcoef_nn
      _ ≤ (16 * U / 1) * (1 / (8 * U)) := by
            have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast NeZero.pos S
            have h1 : U * (b₁ - a₁) / (S : ℝ) ≤ 16 * U / 1 :=
              div_le_div₀ (by positivity) (by nlinarith) zero_lt_one hS1
            have h2 : 1 / (X : ℝ) ≤ 1 / (8 * U) := one_div_le_one_div_of_le (by positivity) hX_ge
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 := by field_simp [ne_of_gt hU_pos]; ring
      _ ≤ 10 := by norm_num
  calc
    |(∑ ℓ ∈ D, (((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ)) *
        (((U_set.filter (fun u => ℓ ∣ u)).card : ℝ) - U * (b₁ - a₁) / ((ℓ * S : ℕ) : ℝ))) +
      (U * (b₁ - a₁) / (S : ℝ)) *
        (∑ ℓ ∈ D, ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) ^ 2 -
          (6 / Real.pi ^ 2) * (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹)|
        ≤ |∑ ℓ ∈ D, (((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ)) *
            (((U_set.filter (fun u => ℓ ∣ u)).card : ℝ) - U * (b₁ - a₁) / ((ℓ * S : ℕ) : ℝ))| +
          |(U * (b₁ - a₁) / (S : ℝ)) *
            (∑ ℓ ∈ D, ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) ^ 2 -
              (6 / Real.pi ^ 2) * (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹)| :=
          abs_add_le _ _
    _ ≤ (2 + 2 * Real.log (16 * U)) + 10 := add_le_add hpart1 hpart2
    _ = 12 + 2 * Real.log (16 * U) := by ring

/-!
## Section 3: Concrete Lemma 3.1 — Case 1 (`2 ≤ U ≤ V`)
-/

/-- **Concrete Lemma 3.1, Case 1 (`2 ≤ U ≤ V`):**
There exists an absolute constant `C_I > 0` such that for all `2 ≤ U ≤ V`, nonzero `H : ℤ`,
squarefree `S ≥ 1` with `(S, |H|) = 1`, matrix class `G₀ = (u₀, c₀; v₀, d₀)` with
`u₀ d₀ - c₀ v₀ ≡ H (mod S)`, and intervals `I₁, I₂ ⊆ [1, 16]`, `I₃ ⊆ [0, 1]` (any open/closed
endpoint convention),
`|(rootBoxSet ...).card - U V (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) / ((π² / 6) * sl2CardReal S)|`
  `≤ C_I * U * V * S² * τ(|H|) * U^(-1/8)`. -/
theorem lemma31_case1_concrete :
    ∃ C_I : ℝ, 0 < C_I ∧
      ∀ {U V : ℝ} {H : ℤ} {S : ℕ} [NeZero S] {u₀ c₀ v₀ d₀ : ℤ},
        2 ≤ U → U ≤ V → H ≠ 0 →
        Squarefree S → Nat.Coprime S H.natAbs →
        ((u₀ * d₀ - c₀ * v₀ : ℤ) : ZMod S) = (H : ZMod S) →
        ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ},
          1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 →
          1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 →
          0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
        ∀ {In1 In2 In3 : ℝ → Prop} [DecidablePred In1] [DecidablePred In2] [DecidablePred In3],
          (∀ t, a₁ < t → t < b₁ → In1 t) → (∀ t, In1 t → a₁ ≤ t ∧ t ≤ b₁) →
          (∀ t, a₂ < t → t < b₂ → In2 t) → (∀ t, In2 t → a₂ ≤ t ∧ t ≤ b₂) →
          (∀ t, a₃ < t → t < b₃ → In3 t) → (∀ t, In3 t → a₃ ≤ t ∧ t ≤ b₃) →
          |((rootBoxSet U V H S u₀ c₀ v₀ d₀ In1 In2 In3).card : ℝ) -
              U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) / ((Real.pi ^ 2 / 6) * sl2CardReal S)| ≤
            C_I * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * U ^ (-(1 : ℝ) / 8) := by
  obtain ⟨C_fib, hC_fib_pos, hfib⟩ := fixedUFiber_discrepancy
  refine ⟨16 * C_fib + 500, by positivity, ?_⟩
  intro U V H S _ u₀ c₀ v₀ d₀ hU2 hUV hH_ne hS_sqf hSH hdet0
    a₁ b₁ a₂ b₂ a₃ b₃ ha1 hab1 hb1 ha2 hab2 hb2 ha3 hab3 hb3
    In1 In2 In3 _ _ _ hIn1o hIn1c hIn2o hIn2c hIn3o hIn3c
  have hU_pos : 0 < U := by linarith
  have hV_pos : 0 < V := by linarith
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast NeZero.pos S
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast NeZero.pos S
  have hH_pos : 1 ≤ H.natAbs := Int.natAbs_pos.mpr hH_ne
  have hτ_ge1 : (1 : ℝ) ≤ (H.natAbs.divisors.card : ℝ) := by
    have h1 : (1 : ℕ) ∈ H.natAbs.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hH_pos⟩
    exact_mod_cast Finset.one_le_card.mpr ⟨1, h1⟩
  set U_set : Finset ℕ := (Finset.Icc (1 : ℕ) (Nat.floor (16 * U))).filter (fun u : ℕ => In1 ((u : ℝ) / U) ∧ (u : ZMod S) = (u₀ : ZMod S))
  rw [card_rootBoxSet_eq_sum_fiber, Nat.cast_sum]
  -- Algebra: rewrite the target main term as `(V (b₂ - a₂) (b₃ - a₃) / S²) * main_wS`.
  have hmain_id :
      U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) / ((Real.pi ^ 2 / 6) * sl2CardReal S) =
        (V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2) *
          ((U * (b₁ - a₁) / (S : ℝ)) * (6 / Real.pi ^ 2) *
            (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹) := by
    unfold sl2CardReal
    have hpi_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt Real.pi_pos)
    have hprod_ne : (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)) ≠ 0 :=
      ne_of_gt prod_one_sub_inv_sq_pos
    field_simp [hpi_ne, hprod_ne, ne_of_gt hS_pos]
  rw [hmain_id]
  -- Split discrepancy into: (1) sum over `u ∈ U_set` of fixed-`u` fiber errors + (2) main-term `w_S` sum error!
  set M_u : ℕ → ℝ := fun u =>
    (V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2) *
      ∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ))
  have htri :
      |∑ u ∈ U_set, ((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).card : ℝ) -
          (V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2) *
            ((U * (b₁ - a₁) / (S : ℝ)) * (6 / Real.pi ^ 2) *
              (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹)| ≤
        |∑ u ∈ U_set, (((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).card : ℝ) - M_u u)| +
        |(V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2) *
          (∑ u ∈ U_set, (∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) -
            (U * (b₁ - a₁) / (S : ℝ)) * (6 / Real.pi ^ 2) *
              (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹)| := by
    have hsumM : ∑ u ∈ U_set, M_u u =
        (V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2) *
          ∑ u ∈ U_set, (∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) := by
      dsimp only [M_u]; rw [← Finset.mul_sum]
    have hdecomp :
        ∑ u ∈ U_set, ((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).card : ℝ) -
          (V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2) *
            ((U * (b₁ - a₁) / (S : ℝ)) * (6 / Real.pi ^ 2) *
              (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹) =
        (∑ u ∈ U_set, (((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).card : ℝ) - M_u u)) +
        (V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2) *
          (∑ u ∈ U_set, (∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) -
            (U * (b₁ - a₁) / (S : ℝ)) * (6 / Real.pi ^ 2) *
              (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹) := by
      rw [Finset.sum_sub_distrib, hsumM]; ring
    rw [hdecomp]
    exact abs_add_le _ _
  -- Bound Part 1 via `fixedUFiber_discrepancy` + `KloostermanFourthMoment.lemma31_sum_gcd_quarter_le`!
  have herr1 :
      |∑ u ∈ U_set, (((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).card : ℝ) - M_u u)| ≤
        (16 * C_fib) * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * U ^ (-(1 : ℝ) / 8) := by
    have hgcd_sum := KloostermanFourthMoment.lemma31_sum_gcd_quarter_le hH_pos (Nat.floor (16 * U))
    have hfl_le : ((Nat.floor (16 * U) : ℕ) : ℝ) ≤ 16 * U := Nat.floor_le (by positivity)
    calc
      |∑ u ∈ U_set, (((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).card : ℝ) - M_u u)|
          ≤ ∑ u ∈ U_set, |((fixedUFiber V H S u c₀ v₀ d₀ In2 In3).card : ℝ) - M_u u| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ U_set, (C_fib * V * U ^ (-(1 : ℝ) / 8) * (S : ℝ) ^ 2 *
            ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            rcases Finset.mem_filter.mp hu with ⟨huI, hIn1, hu_mod⟩
            have hu_pos : 0 < u := (Finset.mem_Icc.mp huI).1
            haveI : NeZero u := ⟨Nat.ne_of_gt hu_pos⟩
            have hu_bd := hIn1c _ hIn1
            have hu_lo : U ≤ (u : ℝ) := by
              have := (le_div_iff₀ hU_pos).mp hu_bd.1; nlinarith
            have hu_hi : (u : ℝ) ≤ 16 * U := by
              have := (div_le_iff₀ hU_pos).mp hu_bd.2; nlinarith
            exact hfib hU2 hUV hu_lo hu_hi hS_sqf hSH hu_mod hdet0
              ha2 hab2 hb2 ha3 hab3 hb3 hIn2o hIn2c hIn3o hIn3c
      _ ≤ ∑ u ∈ Finset.Icc 1 (Nat.floor (16 * U)), (C_fib * V * U ^ (-(1 : ℝ) / 8) * (S : ℝ) ^ 2 *
            ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (C_fib * V * U ^ (-(1 : ℝ) / 8) * (S : ℝ) ^ 2) *
            ∑ u ∈ Finset.Icc 1 (Nat.floor (16 * U)), ((Nat.gcd u H.natAbs : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Finset.mul_sum]
      _ ≤ (C_fib * V * U ^ (-(1 : ℝ) / 8) * (S : ℝ) ^ 2) *
            (((Nat.floor (16 * U) : ℕ) : ℝ) * (H.natAbs.divisors.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hgcd_sum (by positivity)
      _ ≤ (C_fib * V * U ^ (-(1 : ℝ) / 8) * (S : ℝ) ^ 2) *
            ((16 * U) * (H.natAbs.divisors.card : ℝ)) := by gcongr
      _ = (16 * C_fib) * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * U ^ (-(1 : ℝ) / 8) := by ring
  -- Bound Part 2 via `sum_wS_in_prog_box` and `12 + 2 log(16 U) ≤ 30 U^(7/8)`!
  have herr2 :
      |(V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2) *
        (∑ u ∈ U_set, (∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) -
          (U * (b₁ - a₁) / (S : ℝ)) * (6 / Real.pi ^ 2) *
            (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹)| ≤
        500 * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * U ^ (-(1 : ℝ) / 8) := by
    have hwS := sum_wS_in_prog_box (U := U) (S := S) (u₀ := u₀) hU2 hS_sqf ha1 hab1 hb1 hIn1o hIn1c
    have hcoef_nn : 0 ≤ V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2 := by
      exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hV_pos) (by linarith)) (by linarith)) (sq_nonneg _)
    have hcoef_le : V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2 ≤ 16 * V := by
      have hS2 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
      have hnum : V * (b₂ - a₂) * (b₃ - a₃) ≤ 16 * V := by
        have h1 : V * (b₂ - a₂) ≤ 16 * V := by nlinarith
        have h2 : (b₃ - a₃) ≤ 1 := by linarith
        nlinarith
      calc
        V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2 ≤ (16 * V) / 1 := div_le_div₀ (by positivity) hnum zero_lt_one hS2
        _ = 16 * V := div_one _
    have hlog_le : 12 + 2 * Real.log (16 * U) ≤ 30 * U ^ ((7 : ℝ) / 8) := by
      have h1 : Real.log ((16 * U) ^ ((7 : ℝ) / 8)) ≤ (16 * U) ^ ((7 : ℝ) / 8) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow (by positivity)] at h1
      -- Actually even simpler: `log(16 U) = log 16 + log U ≤ 4 + 2 U^(7/8)` via `log(U^(7/8)) ≤ U^(7/8)`!
      have hU78_ge1 : (1 : ℝ) ≤ U ^ ((7 : ℝ) / 8) := Real.one_le_rpow (by linarith) (by norm_num)
      have hlog16 : Real.log 16 ≤ 4 := by
        have h16e : (16 : ℝ) ≤ Real.exp 4 := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc
            (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 4
            _ = Real.exp ((4 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 4).symm
            _ = Real.exp 4 := by norm_num
        calc
          Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) h16e
          _ = 4 := Real.log_exp 4
      have hlogU : Real.log U ≤ (8 / 7 : ℝ) * U ^ ((7 : ℝ) / 8) := by
        have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hU_pos ((7 : ℝ) / 8))
        rw [Real.log_rpow hU_pos] at h2
        linarith
      rw [Real.log_mul (by norm_num) (ne_of_gt hU_pos)]
      linarith
    have hU78_eq : U ^ ((7 : ℝ) / 8) = U * U ^ (-(1 : ℝ) / 8) := by
      conv_rhs => arg 1; rw [← Real.rpow_one U]
      rw [← Real.rpow_add hU_pos]
      congr 1; norm_num
    rw [abs_mul, abs_of_nonneg hcoef_nn]
    calc
      (V * (b₂ - a₂) * (b₃ - a₃) / (S : ℝ) ^ 2) *
          |∑ u ∈ U_set, (∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) -
            (U * (b₁ - a₁) / (S : ℝ)) * (6 / Real.pi ^ 2) *
              (∏ p ∈ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2))⁻¹|
          ≤ (16 * V) * (30 * U ^ ((7 : ℝ) / 8)) :=
            mul_le_mul hcoef_le (le_trans hwS hlog_le) (abs_nonneg _) (by positivity)
      _ = 480 * (U * U ^ (-(1 : ℝ) / 8)) * V := by rw [hU78_eq]; ring
      _ ≤ 500 * U * V * 1 * 1 * U ^ (-(1 : ℝ) / 8) := by
            have : 0 ≤ U * V * U ^ (-(1 : ℝ) / 8) := by positivity
            linarith
      _ ≤ 500 * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * U ^ (-(1 : ℝ) / 8) := by
            have hS2 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
            gcongr
  linarith

/-!
## Section 4: Concrete Lemma 3.1 — Case 2 (`2 ≤ V < U`) and Unified Theorem
-/

/-- Exact swap-shear correspondence at the level of individual roots `(u, v)`:
given coprime `u, v ≥ 1` with `H ≠ 0`, `r := detH_c H / u`, `κ := ⌊detH_d H / v⌋`, and
`r_* := detH_c (-H) / v`, we have:
1. `r_* - H / (u v) = r - κ`, so `⌊r_* - H / (u v)⌋ = -κ` and `Int.fract (r_* - H / (u v)) = r`,
2. `G_H(u, v) ≡ (u₀, c₀; v₀, d₀) (mod S)` iff `G_{-H}(v, u) ≡ (v₀, d₀ - κ v₀; u₀, c₀ - κ u₀) (mod S)`. -/
lemma swap_shear_root_equiv {H : ℤ} {u v S : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : Nat.Coprime u v)
    (u₀ c₀ v₀ d₀ : ℤ) :
    let c := detH_c H hu hcop
    let d := detH_d H hu hcop
    let κ : ℤ := ⌊(d : ℝ) / (v : ℝ)⌋
    let c' := detH_c (-H) hv hcop.symm
    let d' := detH_d (-H) hv hcop.symm
    (c' : ℝ) / (v : ℝ) - (H : ℝ) / ((u : ℝ) * (v : ℝ)) = (c : ℝ) / (u : ℝ) - (κ : ℝ) ∧
    ⌊(c' : ℝ) / (v : ℝ) - (H : ℝ) / ((u : ℝ) * (v : ℝ))⌋ = -κ ∧
    Int.fract ((c' : ℝ) / (v : ℝ) - (H : ℝ) / ((u : ℝ) * (v : ℝ))) = (c : ℝ) / (u : ℝ) ∧
    (((u : ZMod S) = (u₀ : ZMod S) ∧ (c : ZMod S) = (c₀ : ZMod S) ∧
        (v : ZMod S) = (v₀ : ZMod S) ∧ (d : ZMod S) = (d₀ : ZMod S)) ↔
      ((v : ZMod S) = (v₀ : ZMod S) ∧ (c' : ZMod S) = ((d₀ - κ * v₀ : ℤ) : ZMod S) ∧
        (u : ZMod S) = (u₀ : ZMod S) ∧ (d' : ZMod S) = ((c₀ - κ * u₀ : ℤ) : ZMod S))) := by
  intro c d κ c' d'
  have hmat := RootCountAndLineEquidist.swap_shear_matrix_identity H hu hv hcop
  have hc'_eq : c' = d - κ * (v : ℤ) := by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hmat.2.1
    simp only [detHMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
    linarith
  have hd'_eq : d' = c - κ * (u : ℤ) := by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hmat.2.1
    simp only [detHMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h11
    linarith
  have hspec := RootCountAndLineEquidist.detHCompletion_spec H hu hcop
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hdet_r : (u : ℝ) * (d : ℝ) - (c : ℝ) * (v : ℝ) = (H : ℝ) := by exact_mod_cast hspec.2.2.2.1
  have hc'_r : (c' : ℝ) = (d : ℝ) - (κ : ℝ) * (v : ℝ) := by exact_mod_cast hc'_eq
  have hrel : (c' : ℝ) / (v : ℝ) - (H : ℝ) / ((u : ℝ) * (v : ℝ)) = (c : ℝ) / (u : ℝ) - (κ : ℝ) := by
    rw [hc'_r, ← hdet_r]
    field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
    ring
  have hr_ge0 : 0 ≤ (c : ℝ) / (u : ℝ) := div_nonneg (by exact_mod_cast hspec.1) (le_of_lt hu_pos)
  have hr_lt1 : (c : ℝ) / (u : ℝ) < 1 := (div_lt_one hu_pos).mpr (by exact_mod_cast hspec.2.1)
  have hfl : ⌊(c' : ℝ) / (v : ℝ) - (H : ℝ) / ((u : ℝ) * (v : ℝ))⌋ = -κ := by
    rw [hrel, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfr : Int.fract ((c' : ℝ) / (v : ℝ) - (H : ℝ) / ((u : ℝ) * (v : ℝ))) = (c : ℝ) / (u : ℝ) := by
    unfold Int.fract
    rw [hfl, hrel]
    push_cast
    ring
  refine ⟨hrel, hfl, hfr, ?_⟩
  constructor
  · rintro ⟨huS, hcS, hvS, hdS⟩
    refine ⟨hvS, ?_, huS, ?_⟩
    · rw [hc'_eq]; push_cast; rw [hdS, hvS]
    · rw [hd'_eq]; push_cast; rw [hcS, huS]
  · rintro ⟨hvS, hc'S, huS, hd'S⟩
    refine ⟨huS, ?_, hvS, ?_⟩
    · have hc_eq : c = d' + κ * (u : ℤ) := by linarith
      rw [hc_eq]; push_cast; rw [hd'S, huS]; push_cast; ring
    · have hd_eq : d = c' + κ * (v : ℤ) := by linarith
      rw [hd_eq]; push_cast; rw [hc'S, hvS]; push_cast; ring

/-- Counting `k ∈ Fin M` whose shifted torus point `k / M - θ` falls within `Δ` of `s (mod 1)`:
if `M ≥ 1` and `0 < Δ < 1/2`, then at most `6 * ⌈M * Δ⌉ + 6` indices `k ∈ range M` satisfy
`∃ n : ℤ, |k / M - θ - (n + s)| ≤ Δ`. -/
lemma card_boundary_fiber_le {M : ℕ} (hM : 1 ≤ M) {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_lt : 2 * Δ < 1)
    (θ s : ℝ)
    [DecidablePred (fun k : ℕ => ∃ n : ℤ, |(k : ℝ) / (M : ℝ) - θ - ((n : ℝ) + s)| ≤ Δ)] :
    ((Finset.range M).filter (fun k : ℕ => ∃ n : ℤ, |(k : ℝ) / (M : ℝ) - θ - ((n : ℝ) + s)| ≤ Δ)).card ≤
      3 * (2 * Nat.ceil ((M : ℝ) * Δ) + 3) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set w : ℕ := Nat.ceil ((M : ℝ) * Δ)
  set α : ℝ := Int.fract (θ + s)
  have hα0 : 0 ≤ α := Int.fract_nonneg _
  have hα1 : α < 1 := Int.fract_lt_one _
  have hcard_one : ∀ m : ℤ,
      ((Finset.range M).filter (fun k : ℕ => |(k : ℝ) / (M : ℝ) - (α + (m : ℝ))| ≤ Δ)).card ≤ 2 * w + 3 := by
    intro m
    set c : ℤ := ⌊(M : ℝ) * (α + (m : ℝ))⌋
    have hsub : (Finset.range M).filter (fun k : ℕ => |(k : ℝ) / (M : ℝ) - (α + (m : ℝ))| ≤ Δ) ⊆
        (Finset.Icc (c - (w : ℤ) - 1) (c + (w : ℤ) + 1)).image Int.toNat := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, hdist⟩
      rw [Finset.mem_image]
      refine ⟨(k : ℤ), ?_, by simp⟩
      rw [Finset.mem_Icc]
      have h1 := abs_le.mp hdist
      have h2 : |(k : ℝ) - (M : ℝ) * (α + (m : ℝ))| ≤ (M : ℝ) * Δ := by
        rw [abs_le]
        constructor
        · have := mul_le_mul_of_nonneg_left h1.1 (le_of_lt hM_pos)
          have hmul : (M : ℝ) * ((k : ℝ) / (M : ℝ) - (α + (m : ℝ))) = (k : ℝ) - (M : ℝ) * (α + (m : ℝ)) := by
            field_simp [ne_of_gt hM_pos]
          linarith
        · have := mul_le_mul_of_nonneg_left h1.2 (le_of_lt hM_pos)
          have hmul : (M : ℝ) * ((k : ℝ) / (M : ℝ) - (α + (m : ℝ))) = (k : ℝ) - (M : ℝ) * (α + (m : ℝ)) := by
            field_simp [ne_of_gt hM_pos]
          linarith
      have hw_ge : (M : ℝ) * Δ ≤ (w : ℝ) := Nat.le_ceil _
      have hc1 : (c : ℝ) ≤ (M : ℝ) * (α + (m : ℝ)) := Int.floor_le _
      have hc2 : (M : ℝ) * (α + (m : ℝ)) < (c : ℝ) + 1 := Int.lt_floor_add_one _
      have h2' := abs_le.mp h2
      constructor
      · have : ((c - (w : ℤ) - 1 : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
        exact_mod_cast this
      · have : (k : ℝ) ≤ ((c + (w : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    calc
      ((Finset.range M).filter (fun k : ℕ => |(k : ℝ) / (M : ℝ) - (α + (m : ℝ))| ≤ Δ)).card
          ≤ ((Finset.Icc (c - (w : ℤ) - 1) (c + (w : ℤ) + 1)).image Int.toNat).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc (c - (w : ℤ) - 1) (c + (w : ℤ) + 1)).card := Finset.card_image_le
      _ = 2 * w + 3 := by rw [Int.card_Icc]; omega
  let S_m1 := (Finset.range M).filter (fun k : ℕ => |(k : ℝ) / (M : ℝ) - (α + ((-1 : ℤ) : ℝ))| ≤ Δ)
  let S_0 := (Finset.range M).filter (fun k : ℕ => |(k : ℝ) / (M : ℝ) - (α + ((0 : ℤ) : ℝ))| ≤ Δ)
  let S_1 := (Finset.range M).filter (fun k : ℕ => |(k : ℝ) / (M : ℝ) - (α + ((1 : ℤ) : ℝ))| ≤ Δ)
  have hsub_u : (Finset.range M).filter (fun k : ℕ => ∃ n : ℤ, |(k : ℝ) / (M : ℝ) - θ - ((n : ℝ) + s)| ≤ Δ) ⊆
      S_m1 ∪ (S_0 ∪ S_1) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkM, n, hdist⟩
    set m : ℤ := n + ⌊θ + s⌋
    have harg : (k : ℝ) / (M : ℝ) - θ - ((n : ℝ) + s) = (k : ℝ) / (M : ℝ) - (α + (m : ℝ)) := by
      dsimp only [α, m, Int.fract]; push_cast; ring
    rw [harg] at hdist
    have hk_ge0 : 0 ≤ (k : ℝ) / (M : ℝ) := by positivity
    have hk_lt1 : (k : ℝ) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr (by exact_mod_cast Finset.mem_range.mp hkM)
    have hd := abs_le.mp hdist
    have hm_gt : (-2 : ℝ) < (m : ℝ) := by linarith
    have hm_lt : (m : ℝ) < 2 := by linarith
    have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 := by
      have h1 : (-2 : ℤ) < m := by exact_mod_cast hm_gt
      have h2 : m < (2 : ℤ) := by exact_mod_cast hm_lt
      omega
    rw [Finset.mem_union, Finset.mem_union]
    rcases hm_cases with hm_eq | hm_eq | hm_eq
    · rw [hm_eq] at hdist; exact Or.inl (Finset.mem_filter.mpr ⟨hkM, hdist⟩)
    · rw [hm_eq] at hdist; exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hkM, hdist⟩))
    · rw [hm_eq] at hdist; exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hkM, hdist⟩))
  calc
    ((Finset.range M).filter (fun k : ℕ => ∃ n : ℤ, |(k : ℝ) / (M : ℝ) - θ - ((n : ℝ) + s)| ≤ Δ)).card
        ≤ (S_m1 ∪ (S_0 ∪ S_1)).card := Finset.card_le_card hsub_u
    _ ≤ S_m1.card + (S_0 ∪ S_1).card := Finset.card_union_le _ _
    _ ≤ S_m1.card + (S_0.card + S_1.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ (2 * w + 3) + ((2 * w + 3) + (2 * w + 3)) :=
          Nat.add_le_add (hcard_one (-1)) (Nat.add_le_add (hcard_one 0) (hcard_one 1))
    _ = 3 * (2 * w + 3) := by omega

/-- Counting `k ∈ range M` whose shifted torus point `Int.fract (k / M - θ)` lies in `[a₃, b₃)`
(with `0 ≤ a₃ ≤ b₃ ≤ 1`): the count is within `2` of `M * (b₃ - a₃)`. -/
lemma card_shifted_torus_grid_approx {M : ℕ} (hM : 1 ≤ M) (θ : ℝ)
    {a₃ b₃ : ℝ} (ha3 : 0 ≤ a₃) (hab3 : a₃ ≤ b₃) (hb3 : b₃ ≤ 1) :
    |(((Finset.range M).filter (fun k : ℕ => a₃ ≤ Int.fract ((k : ℝ) / (M : ℝ) - θ) ∧
        Int.fract ((k : ℝ) / (M : ℝ) - θ) < b₃)).card : ℝ) - (M : ℝ) * (b₃ - a₃)| ≤ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rcases eq_or_lt_of_le (show b₃ - a₃ ≤ 1 by linarith) with hlen1 | hlen_lt1
  · have ha0 : a₃ = 0 := by linarith
    have hb1 : b₃ = 1 := by linarith
    have hall : (Finset.range M).filter (fun k : ℕ => a₃ ≤ Int.fract ((k : ℝ) / (M : ℝ) - θ) ∧
        Int.fract ((k : ℝ) / (M : ℝ) - θ) < b₃) = Finset.range M := by
      ext k; simp only [Finset.mem_filter, ha0, hb1]
      exact ⟨fun h => h.1, fun hk => ⟨hk, Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
    rw [hall, Finset.card_range, hlen1, mul_one, sub_self, abs_zero]
    norm_num
  · set α : ℝ := Int.fract (θ + a₃)
    set β : ℝ := α + (b₃ - a₃)
    have hα0 : 0 ≤ α := Int.fract_nonneg _
    have hα1 : α < 1 := Int.fract_lt_one _
    have hαβ : α ≤ β := by dsimp only [β]; linarith
    have hβ0 : 0 ≤ β := le_trans hα0 hαβ
    have hβ_lt : β < α + 1 := by dsimp only [β]; linarith
    set c₁ : ℕ := Nat.ceil ((M : ℝ) * α)
    set c₂ : ℕ := Nat.ceil ((M : ℝ) * β)
    have hc1_le_c2 : c₁ ≤ c₂ := Nat.ceil_mono (by nlinarith)
    have hcard_eq : ((Finset.range M).filter (fun k : ℕ => a₃ ≤ Int.fract ((k : ℝ) / (M : ℝ) - θ) ∧
        Int.fract ((k : ℝ) / (M : ℝ) - θ) < b₃)).card = c₂ - c₁ := by
      rw [← Nat.card_Ico c₁ c₂]
      symm
      refine Finset.card_bij (fun m _ => m % M) ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Ico] at hm
        have hm_ge : (M : ℝ) * α ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hm.1)
        have hm_lt : (m : ℝ) < (M : ℝ) * β := Nat.lt_ceil.mp hm.2
        have hm_div_ge : α ≤ (m : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr (by linarith)
        have hm_div_lt : (m : ℝ) / (M : ℝ) < β := (div_lt_iff₀ hM_pos).mpr (by linarith)
        have hfr_eq : Int.fract (((m % M : ℕ) : ℝ) / (M : ℝ) - θ) = Int.fract ((m : ℝ) / (M : ℝ) - θ) := by
          have hdiv : (m : ℝ) = (M : ℝ) * ((m / M : ℕ) : ℝ) + ((m % M : ℕ) : ℝ) := by
            exact_mod_cast (Nat.div_add_mod m M).symm
          have hsub : ((m % M : ℕ) : ℝ) / (M : ℝ) - θ =
              ((m : ℝ) / (M : ℝ) - θ) + ((-((m / M : ℕ) : ℤ) : ℤ) : ℝ) := by
            rw [Int.cast_neg, Int.cast_natCast]
            field_simp [ne_of_gt hM_pos]
            linarith
          rw [hsub, Int.fract_add_intCast]
        have hfr_val : Int.fract ((m : ℝ) / (M : ℝ) - θ) = (m : ℝ) / (M : ℝ) - α + a₃ := by
          have h1 : (m : ℝ) / (M : ℝ) - θ + ((⌊θ + a₃⌋ : ℤ) : ℝ) = (m : ℝ) / (M : ℝ) - α + a₃ := by
            dsimp only [α, Int.fract]; ring
          have hlo : 0 ≤ (m : ℝ) / (M : ℝ) - α + a₃ := by linarith
          have hhi : (m : ℝ) / (M : ℝ) - α + a₃ < 1 := by dsimp only [β] at hm_div_lt; linarith
          rw [← Int.fract_add_intCast ((m : ℝ) / (M : ℝ) - θ) ⌊θ + a₃⌋, h1]
          exact Int.fract_eq_self.mpr ⟨hlo, hhi⟩
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt m hM, ?_, ?_⟩
        · rw [hfr_eq, hfr_val]; linarith
        · rw [hfr_eq, hfr_val]; dsimp only [β] at hm_div_lt; linarith
      · intro m₁ hm₁ m₂ hm₂ heq
        dsimp only at heq
        rw [Finset.mem_Ico] at hm₁ hm₂
        have hlt_M : c₂ - c₁ ≤ M := by
          have h1 : (M : ℝ) * β < (M : ℝ) * α + (M : ℝ) := by nlinarith
          have h2 : (c₂ : ℝ) < (M : ℝ) * β + 1 := Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hM_pos) hβ0)
          have h3 : (M : ℝ) * α ≤ (c₁ : ℝ) := Nat.le_ceil _
          have h4 : (c₂ : ℝ) < (c₁ : ℝ) + (M : ℝ) + 1 := by linarith
          have h5 : c₂ < c₁ + M + 1 := by exact_mod_cast h4
          omega
        have h1 := Nat.div_add_mod m₁ M
        have h2 := Nat.div_add_mod m₂ M
        have hdiff : m₁ / M = m₂ / M := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : m₁ + M ≤ m₂ := by nlinarith
            omega
          · have : m₂ + M ≤ m₁ := by nlinarith
            omega
        rw [← h1, ← h2, hdiff, heq]
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkM, hfr1, hfr2⟩
        have hk_ltM : k < M := Finset.mem_range.mp hkM
        set x : ℝ := Int.fract ((k : ℝ) / (M : ℝ) - θ)
        set q : ℤ := ⌊(k : ℝ) / (M : ℝ) - θ⌋ + ⌊θ + a₃⌋
        have hq_eq : (k : ℝ) / (M : ℝ) - (α + (x - a₃)) = (q : ℝ) := by
          dsimp only [q, α, x, Int.fract]; push_cast; ring
        have hk_ge0 : 0 ≤ (k : ℝ) / (M : ℝ) := by positivity
        have hk_lt1 : (k : ℝ) / (M : ℝ) < 1 := (div_lt_one hM_pos).mpr (by exact_mod_cast hk_ltM)
        have hq_bounds : q = 0 ∨ q = -1 := by
          have h1 : (-2 : ℝ) < (q : ℝ) := by linarith
          have h2 : (q : ℝ) < 1 := by linarith
          have hi1 : (-2 : ℤ) < q := by exact_mod_cast h1
          have hi2 : q < (1 : ℤ) := by exact_mod_cast h2
          omega
        rcases hq_bounds with hq0 | hqm1
        · refine ⟨k, Finset.mem_Ico.mpr ⟨?_, ?_⟩, Nat.mod_eq_of_lt hk_ltM⟩
          · apply Nat.ceil_le.mpr
            have h1 : α ≤ (k : ℝ) / (M : ℝ) := by rw [hq0] at hq_eq; push_cast at hq_eq; linarith
            have := (le_div_iff₀ hM_pos).mp h1
            linarith
          · apply Nat.lt_ceil.mpr
            have h1 : (k : ℝ) / (M : ℝ) < β := by dsimp only [β]; rw [hq0] at hq_eq; push_cast at hq_eq; linarith
            have := (div_lt_iff₀ hM_pos).mp h1
            linarith
        · refine ⟨k + M, Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
          · apply Nat.ceil_le.mpr
            have h1 : α ≤ ((k + M : ℕ) : ℝ) / (M : ℝ) := by
              push_cast; rw [add_div, div_self (ne_of_gt hM_pos)]
              rw [hqm1] at hq_eq; push_cast at hq_eq; linarith
            have := (le_div_iff₀ hM_pos).mp h1
            linarith
          · apply Nat.lt_ceil.mpr
            have h1 : ((k + M : ℕ) : ℝ) / (M : ℝ) < β := by
              push_cast; rw [add_div, div_self (ne_of_gt hM_pos)]
              dsimp only [β]; rw [hqm1] at hq_eq; push_cast at hq_eq; linarith
            have := (div_lt_iff₀ hM_pos).mp h1
            linarith
          · dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk_ltM]
    rw [hcard_eq]
    have hdiff_r : ((c₂ - c₁ : ℕ) : ℝ) = (c₂ : ℝ) - (c₁ : ℝ) := by
      have : ((c₂ - c₁ : ℕ) : ℝ) + (c₁ : ℝ) = (c₂ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hc1_le_c2
      linarith
    rw [hdiff_r]
    have h1 : (M : ℝ) * α ≤ (c₁ : ℝ) := Nat.le_ceil _
    have h2 : (c₁ : ℝ) < (M : ℝ) * α + 1 := Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hM_pos) hα0)
    have h3 : (M : ℝ) * β ≤ (c₂ : ℝ) := Nat.le_ceil _
    have h4 : (c₂ : ℝ) < (M : ℝ) * β + 1 := Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hM_pos) hβ0)
    have hsub_eq : (M : ℝ) * β - (M : ℝ) * α = (M : ℝ) * (b₃ - a₃) := by dsimp only [β]; ring
    rw [abs_le]
    constructor <;> linarith

private def cubeIdx {M : ℕ} (hM : 1 ≤ M) (a b t : ℝ) : Fin M :=
  if _h : b ≤ a then ⟨0, hM⟩
  else ⟨min (M - 1) (Nat.floor (((t - a) / (b - a)) * (M : ℝ))), by omega⟩

private lemma cubeIdx_mem {M : ℕ} (hM : 1 ≤ M) (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b) :
    a + (((cubeIdx hM a b t).val : ℝ) / (M : ℝ)) * (b - a) ≤ t ∧
    t ≤ a + ((((cubeIdx hM a b t).val + 1 : ℕ) : ℝ) / (M : ℝ)) * (b - a) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  dsimp only [cubeIdx]
  split_ifs with hba
  · have heq : t = a := le_antisymm (le_trans htb hba) hat
    have hba0 : b - a = 0 := sub_eq_zero.mpr (le_antisymm hba (le_trans hat htb))
    rw [heq, hba0]
    simp only [mul_zero, add_zero, le_rfl, and_self]
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_not_ge hba)
    have hs0 : 0 ≤ ((t - a) / (b - a)) * (M : ℝ) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hat) (le_of_lt hpos)) (le_of_lt hM_pos)
    dsimp only
    by_cases hfl : Nat.floor (((t - a) / (b - a)) * (M : ℝ)) ≤ M - 1
    · rw [min_eq_right hfl]
      have h1 : ((Nat.floor (((t - a) / (b - a)) * (M : ℝ)) : ℕ) : ℝ) ≤ ((t - a) / (b - a)) * (M : ℝ) :=
        Nat.floor_le hs0
      have h2 : ((t - a) / (b - a)) * (M : ℝ) < ((Nat.floor (((t - a) / (b - a)) * (M : ℝ)) : ℕ) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      constructor
      · have h3 : ((Nat.floor (((t - a) / (b - a)) * (M : ℝ)) : ℕ) : ℝ) / (M : ℝ) ≤ (t - a) / (b - a) :=
          (div_le_iff₀ hM_pos).mpr h1
        have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at h4
        linarith [h4]
      · have h3 : (t - a) / (b - a) ≤ (((Nat.floor (((t - a) / (b - a)) * (M : ℝ)) + 1 : ℕ) : ℝ)) / (M : ℝ) := by
          rw [le_div_iff₀ hM_pos]; push_cast; exact le_of_lt h2
        have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at h4
        linarith [h4]
    · rw [min_eq_left (by omega)]
      have h1 : (M - 1 : ℕ) ≤ Nat.floor (((t - a) / (b - a)) * (M : ℝ)) := by omega
      have h2 : ((M - 1 : ℕ) : ℝ) ≤ ((t - a) / (b - a)) * (M : ℝ) :=
        le_trans (by exact_mod_cast h1) (Nat.floor_le hs0)
      have hM1 : (((M - 1 + 1 : ℕ) : ℝ)) / (M : ℝ) = 1 := by
        have : M - 1 + 1 = M := by omega
        rw [this, div_self (ne_of_gt hM_pos)]
      constructor
      · have h3 : ((M - 1 : ℕ) : ℝ) / (M : ℝ) ≤ (t - a) / (b - a) := (div_le_iff₀ hM_pos).mpr h2
        have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at h4
        linarith [h4]
      · rw [hM1, one_mul]; linarith [htb]

private lemma rstar_mem {M : ℕ} (hM : 1 ≤ M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let k : ℕ := min (M - 1) (Nat.floor (r * (M : ℝ)))
    (k : ℝ) / (M : ℝ) ≤ r ∧ r < ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by
  intro k
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hltM : Nat.floor (r * (M : ℝ)) < M := by
    apply (Nat.floor_lt (mul_nonneg hr0 (le_of_lt hM_pos))).mpr
    have h := mul_lt_mul_of_pos_right hr1 hM_pos
    rwa [one_mul] at h
  have hk_eq : k = Nat.floor (r * (M : ℝ)) := min_eq_right (by omega)
  rw [hk_eq]
  constructor
  · rw [div_le_iff₀ hM_pos]; exact Nat.floor_le (mul_nonneg hr0 (le_of_lt hM_pos))
  · rw [lt_div_iff₀ hM_pos]; push_cast; exact Nat.lt_floor_add_one _

private lemma cubeIdx_eq_of_mem_Ioo {M : ℕ} (hM : 1 ≤ M) {a b t : ℝ} (i : Fin M)
    (ht1 : a + ((i.val : ℝ) / (M : ℝ)) * (b - a) < t)
    (ht2 : t < a + (((i.val + 1 : ℕ) : ℝ) / (M : ℝ)) * (b - a)) :
    a < t ∧ t < b ∧ cubeIdx hM a b t = i := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hab_pos : 0 < b - a := by
    by_contra hle; push Not at hle
    have hstep : 0 ≤ (((i.val + 1 : ℕ) : ℝ) / (M : ℝ) - (i.val : ℝ) / (M : ℝ)) := by
      rw [← sub_div]; apply div_nonneg _ (le_of_lt hM_pos); push_cast; linarith
    have hdiff : (a + (((i.val + 1 : ℕ) : ℝ) / (M : ℝ)) * (b - a)) -
        (a + ((i.val : ℝ) / (M : ℝ)) * (b - a)) =
        (((i.val + 1 : ℕ) : ℝ) / (M : ℝ) - (i.val : ℝ) / (M : ℝ)) * (b - a) := by ring
    have hle0 : (((i.val + 1 : ℕ) : ℝ) / (M : ℝ) - (i.val : ℝ) / (M : ℝ)) * (b - a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hstep hle
    linarith
  have hi_lt : (i.val : ℝ) / (M : ℝ) < (t - a) / (b - a) := by
    rw [lt_div_iff₀ hab_pos]; linarith
  have hi_gt : (t - a) / (b - a) < ((i.val + 1 : ℕ) : ℝ) / (M : ℝ) := by
    rw [div_lt_iff₀ hab_pos]; linarith
  have hta : a < t := by
    have : 0 ≤ ((i.val : ℝ) / (M : ℝ)) * (b - a) := by positivity
    linarith
  have htb : t < b := by
    have h1 : ((i.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM_pos]; exact_mod_cast (show i.val + 1 ≤ M by omega)
    have h2 : (((i.val + 1 : ℕ) : ℝ) / (M : ℝ)) * (b - a) ≤ 1 * (b - a) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hab_pos)
    linarith
  refine ⟨hta, htb, ?_⟩
  dsimp only [cubeIdx]
  rw [dif_neg (by linarith)]
  apply Fin.ext; dsimp only
  have hs_ge : (i.val : ℝ) < ((t - a) / (b - a)) * (M : ℝ) := by rwa [div_lt_iff₀ hM_pos] at hi_lt
  have hs_lt : ((t - a) / (b - a)) * (M : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by rwa [lt_div_iff₀ hM_pos] at hi_gt
  have hfl_eq : Nat.floor (((t - a) / (b - a)) * (M : ℝ)) = i.val := by
    rw [Nat.floor_eq_iff (le_of_lt (lt_of_le_of_lt (Nat.cast_nonneg _) hs_ge))]
    exact ⟨le_of_lt hs_ge, by push_cast at hs_lt; exact hs_lt⟩
  rw [hfl_eq, min_eq_right (by omega)]

set_option maxHeartbeats 2400000 in
/-- **Concrete Lemma 3.1, Case 2 (`2 ≤ V < U`, `0 < |H| ≤ C_H U V`):**
For every `C_H > 0`, there exists `C_II > 0` (depending only on `C_H`) such that for all
`2 ≤ V < U`, `0 < |H| ≤ C_H U V`, squarefree `S ≥ 1` with `(S, |H|) = 1`, `G₀` with
`det G₀ ≡ H (mod S)`, and intervals `I₁, I₂ ⊆ [1, 16]`, `I₃ ⊆ [0, 1]`,
`|(rootBoxSet ...).card - U V (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) / ((π² / 6) * sl2CardReal S)|`
  `≤ C_II * U * V * S² * τ(|H|) * V^(-1/32)`. -/
theorem lemma31_case2_concrete (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ C_II : ℝ, 0 < C_II ∧
      ∀ {U V : ℝ} {H : ℤ} {S : ℕ} [NeZero S] {u₀ c₀ v₀ d₀ : ℤ},
        2 ≤ V → V < U → H ≠ 0 → (H.natAbs : ℝ) ≤ C_H * U * V →
        Squarefree S → Nat.Coprime S H.natAbs →
        ((u₀ * d₀ - c₀ * v₀ : ℤ) : ZMod S) = (H : ZMod S) →
        ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ},
          1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 →
          1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 →
          0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
        ∀ {In1 In2 In3 : ℝ → Prop} [DecidablePred In1] [DecidablePred In2] [DecidablePred In3],
          (∀ t, a₁ < t → t < b₁ → In1 t) → (∀ t, In1 t → a₁ ≤ t ∧ t ≤ b₁) →
          (∀ t, a₂ < t → t < b₂ → In2 t) → (∀ t, In2 t → a₂ ≤ t ∧ t ≤ b₂) →
          (∀ t, a₃ < t → t < b₃ → In3 t) → (∀ t, In3 t → a₃ ≤ t ∧ t ≤ b₃) →
          |((rootBoxSet U V H S u₀ c₀ v₀ d₀ In1 In2 In3).card : ℝ) -
              U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) / ((Real.pi ^ 2 / 6) * sl2CardReal S)| ≤
            C_II * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32) := by
  obtain ⟨C_I, hC_I_pos, hcase1⟩ := lemma31_case1_concrete
  -- Choose threshold `M₀ := 2 * (⌈512 * C_H⌉ + 2)` so for `M ≥ M₀`, `2 * Δ_osc < 1`.
  let K_lim : ℕ := Nat.ceil C_H + 1
  let K_card : ℕ := 2 * K_lim + 1
  let B_fib : ℕ := 9 * (2 * Nat.ceil (512 * C_H + 1) + 3)
  let M₀ : ℕ := 2 * (Nat.ceil (512 * C_H + 1) + 2)
  -- Explicit constant covering both small `V` (`⌊V^(1/32)⌋ < M₀`) and large `V` (`⌊V^(1/32)⌋ ≥ M₀`)!
  let C_small : ℝ := 512 * ((M₀ : ℝ) + 1)
  let C_large : ℝ := 2 * (256 * ((B_fib : ℝ) + 2) + 256 * (K_card : ℝ) * (B_fib : ℝ)) +
    (1 + (K_card : ℝ) * (B_fib : ℝ)) * C_I
  refine ⟨C_small + C_large + 1, by positivity, ?_⟩
  intro U V H S _ u₀ c₀ v₀ d₀ hV2 hVU hH_ne hH_bd hS_sqf hSH hdet0
    a₁ b₁ a₂ b₂ a₃ b₃ ha1 hab1 hb1 ha2 hab2 hb2 ha3 hab3 hb3
    In1 In2 In3 _ _ _ hIn1o hIn1c hIn2o hIn2c hIn3o hIn3c
  classical
  have hV_pos : 0 < V := by linarith
  have hU_pos : 0 < U := by linarith
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast NeZero.pos S
  have hS2_ge1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
  have hH_pos : 1 ≤ H.natAbs := Int.natAbs_pos.mpr hH_ne
  have hτ_ge1 : (1 : ℝ) ≤ (H.natAbs.divisors.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hH_pos⟩⟩
  have hsl2_ge1 : 1 ≤ sl2CardReal S := sl2CardReal_ge_one hS_sqf
  have hzeta_ge1 : 1 ≤ Real.pi ^ 2 / 6 := by
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 :=
      hasSum_zeta_two.summable.le_tsum 1 (fun k _ => by positivity)
    rw [hasSum_zeta_two.tsum_eq] at h1
    simpa using h1
  -- Main-term upper bound `≤ 256 U V`.
  set Main := U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) / ((Real.pi ^ 2 / 6) * sl2CardReal S)
  have hMain_nn : 0 ≤ Main := by
    dsimp only [Main]
    exact div_nonneg (by
      have h1 : 0 ≤ b₁ - a₁ := by linarith
      have h2 : 0 ≤ b₂ - a₂ := by linarith
      have h3 : 0 ≤ b₃ - a₃ := by linarith
      positivity) (mul_nonneg (by positivity) (le_of_lt (sl2CardReal_pos hS_sqf)))
  have hMain_le : Main ≤ 256 * U * V := by
    dsimp only [Main]
    have hnum : U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) ≤ 256 * U * V := by
      have h1 : b₁ - a₁ ≤ 16 := by linarith
      have h2 : b₂ - a₂ ≤ 16 := by linarith
      have h3 : b₃ - a₃ ≤ 1 := by linarith
      have h12 : (b₁ - a₁) * (b₂ - a₂) ≤ 256 := by nlinarith
      have h123 : (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) ≤ 256 := by nlinarith
      nlinarith
    have hden : 1 ≤ (Real.pi ^ 2 / 6) * sl2CardReal S := by nlinarith
    calc
      U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) / ((Real.pi ^ 2 / 6) * sl2CardReal S)
          ≤ (256 * U * V) / 1 := div_le_div₀ (by positivity) hnum zero_lt_one hden
      _ = 256 * U * V := div_one _
  set M : ℕ := Nat.floor (V ^ ((1 : ℝ) / 32))
  -- Split into small `V` (`M < M₀`, trivial bound!) vs large `V` (`M ≥ M₀`, cube partition!).
  by_cases hM_small : M < M₀
  · -- Small `V`: `V^(1/32) < M₀ + 1`, so `1 ≤ (M₀ + 1) * V^(-1/32)`, and `|count - Main| ≤ 256 U V`!
    have hcard_le : ((rootBoxSet U V H S u₀ c₀ v₀ d₀ In1 In2 In3).card : ℝ) ≤ 256 * U * V := by
      have hsub : (rootBoxSet U V H S u₀ c₀ v₀ d₀ In1 In2 In3).card ≤
          (Finset.Icc 1 (Nat.floor (16 * U)) ×ˢ Finset.Icc 1 (Nat.floor (16 * V))).card :=
        Finset.card_filter_le _ _
      have hprod : (Finset.Icc 1 (Nat.floor (16 * U)) ×ˢ Finset.Icc 1 (Nat.floor (16 * V))).card =
          Nat.floor (16 * U) * Nat.floor (16 * V) := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; simp
      have hfl1 : ((Nat.floor (16 * U) : ℕ) : ℝ) ≤ 16 * U := Nat.floor_le (by positivity)
      have hfl2 : ((Nat.floor (16 * V) : ℕ) : ℝ) ≤ 16 * V := Nat.floor_le (by positivity)
      calc
        ((rootBoxSet U V H S u₀ c₀ v₀ d₀ In1 In2 In3).card : ℝ)
            ≤ ((Nat.floor (16 * U) * Nat.floor (16 * V) : ℕ) : ℝ) := by exact_mod_cast (hprod ▸ hsub)
        _ = ((Nat.floor (16 * U) : ℕ) : ℝ) * ((Nat.floor (16 * V) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (16 * U) * (16 * V) := mul_le_mul hfl1 hfl2 (by positivity) (by positivity)
        _ = 256 * U * V := by ring
    have hV32_lt : V ^ ((1 : ℝ) / 32) ≤ (M₀ : ℝ) + 1 := by
      have h1 : V ^ ((1 : ℝ) / 32) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (M : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_of_lt hM_small
      linarith
    have h1_le : 1 ≤ ((M₀ : ℝ) + 1) * V ^ (-(1 : ℝ) / 32) := by
      have hinv : V ^ ((1 : ℝ) / 32) * V ^ (-(1 : ℝ) / 32) = 1 := by
        rw [← Real.rpow_add hV_pos]; norm_num
      have : V ^ ((1 : ℝ) / 32) * V ^ (-(1 : ℝ) / 32) ≤ ((M₀ : ℝ) + 1) * V ^ (-(1 : ℝ) / 32) :=
        mul_le_mul_of_nonneg_right hV32_lt (by positivity)
      linarith
    have htriv : |((rootBoxSet U V H S u₀ c₀ v₀ d₀ In1 In2 In3).card : ℝ) - Main| ≤ 256 * U * V := by
      rw [abs_le]
      constructor <;> linarith [hcard_le, hMain_nn, hMain_le]
    calc
      |((rootBoxSet U V H S u₀ c₀ v₀ d₀ In1 In2 In3).card : ℝ) - Main|
          ≤ 256 * U * V := htriv
      _ ≤ (256 * U * V) * (((M₀ : ℝ) + 1) * V ^ (-(1 : ℝ) / 32)) := by
            nlinarith [mul_pos hU_pos hV_pos]
      _ ≤ (C_small + C_large + 1) * U * V * 1 * 1 * V ^ (-(1 : ℝ) / 32) := by
            dsimp only [C_small]
            have hnn : 0 ≤ U * V * V ^ (-(1 : ℝ) / 32) := by positivity
            have hCL : 0 ≤ C_large := by positivity
            have hM0_nn : 0 ≤ (M₀ : ℝ) := by positivity
            nlinarith
      _ ≤ (C_small + C_large + 1) * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32) := by
            gcongr
  · -- Large `V`: `M ≥ M₀ ≥ 4`, so `2 * Δ_osc < 1`, and `V^(1/32) / 2 ≤ M ≤ V^(1/32)`!
    have hM_ge : M₀ ≤ M := Nat.not_lt.mp hM_small
    have hM_ge1 : 1 ≤ M := by dsimp only [M₀] at hM_ge; omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
    have hM_le_V32 : (M : ℝ) ≤ V ^ ((1 : ℝ) / 32) := Nat.floor_le (by positivity)
    have hV32_le_2M : V ^ ((1 : ℝ) / 32) ≤ 2 * (M : ℝ) := by
      have h1 : V ^ ((1 : ℝ) / 32) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
      linarith
    have hinvM_le : 1 / (M : ℝ) ≤ 2 * V ^ (-(1 : ℝ) / 32) := by
      have h1 : 1 / (M : ℝ) ≤ 2 / V ^ ((1 : ℝ) / 32) := by
        rw [div_le_div_iff₀ hM_pos (by positivity)]
        linarith
      have h2 : 2 / V ^ ((1 : ℝ) / 32) = 2 * V ^ (-(1 : ℝ) / 32) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hV_pos)]
        congr 2; norm_num
      linarith
    -- Cube partition `Fin M × Fin M × Fin M` of `I₁ × I₂ × [0, 1)`.
    -- For degenerate intervals `a₁ = b₁` or `a₂ = b₂`: handle width `0` uniformly by defining
    -- subinterval endpoints `x_lo i = a₁ + (i / M) * (b₁ - a₁)`, `x_hi i = a₁ + ((i + 1) / M) * (b₁ - a₁)`,
    -- and similarly `y_lo j`, `y_hi j`, `z_lo k = k / M`, `z_hi k = (k + 1) / M`.
    let xlo : Fin M → ℝ := fun i => a₁ + ((i.val : ℝ) / (M : ℝ)) * (b₁ - a₁)
    let xhi : Fin M → ℝ := fun i => a₁ + (((i.val + 1 : ℕ) : ℝ) / (M : ℝ)) * (b₁ - a₁)
    let ylo : Fin M → ℝ := fun j => a₂ + ((j.val : ℝ) / (M : ℝ)) * (b₂ - a₂)
    let yhi : Fin M → ℝ := fun j => a₂ + (((j.val + 1 : ℕ) : ℝ) / (M : ℝ)) * (b₂ - a₂)
    let zlo : Fin M → ℝ := fun k => (k.val : ℝ) / (M : ℝ)
    let zhi : Fin M → ℝ := fun k => ((k.val + 1 : ℕ) : ℝ) / (M : ℝ)
    -- Assign each root `(u, v) ∈ rootBoxSet` to a UNIQUE cube `(i, j, k) ∈ Fin M × Fin M × Fin M`!
    let idxOf : ℝ → ℝ → ℝ → Fin M := cubeIdx hM_ge1
    let cubeOf : ℕ × ℕ → Fin M × Fin M × Fin M := fun uv =>
      if h : 1 ≤ uv.1 ∧ 1 ≤ uv.2 ∧ Nat.Coprime uv.1 uv.2 then
        let c' := detH_c (-H) h.2.1 h.2.2.symm
        let rstar := (c' : ℝ) / (uv.2 : ℝ)
        (idxOf a₁ b₁ ((uv.1 : ℝ) / U), idxOf a₂ b₂ ((uv.2 : ℝ) / V),
          ⟨min (M - 1) (Nat.floor (rstar * (M : ℝ))), by omega⟩)
      else (⟨0, hM_ge1⟩, ⟨0, hM_ge1⟩, ⟨0, hM_ge1⟩)
    -- Helper: if `a ≤ t ≤ b`, then `t` lies in `[lo (idxOf a b t), hi (idxOf a b t)]`!
    have hidx_mem : ∀ (a b t : ℝ), a ≤ t → t ≤ b →
        a + (((idxOf a b t).val : ℝ) / (M : ℝ)) * (b - a) ≤ t ∧
        t ≤ a + ((((idxOf a b t).val + 1 : ℕ) : ℝ) / (M : ℝ)) * (b - a) :=
      fun a b t hat htb => cubeIdx_mem hM_ge1 a b t hat htb
    -- Helper: for `0 ≤ r < 1`, `k := min (M - 1) ⌊r * M⌋` gives `k / M ≤ r < (k + 1) / M`!
    have hrstar_mem : ∀ r : ℝ, 0 ≤ r → r < 1 →
        let k : ℕ := min (M - 1) (Nat.floor (r * (M : ℝ)))
        (k : ℝ) / (M : ℝ) ≤ r ∧ r < ((k + 1 : ℕ) : ℝ) / (M : ℝ) :=
      fun _ hr0 hr1 => rstar_mem hM_ge1 hr0 hr1
    -- Partition predicates `P1 i`, `P2 j`, `P3 k` for the exact disjoint partition by `cubeOf`!
    let P1 : Fin M → ℝ → Prop := fun i t => In1 t ∧ idxOf a₁ b₁ t = i
    let P2 : Fin M → ℝ → Prop := fun j t => In2 t ∧ idxOf a₂ b₂ t = j
    let P3 : Fin M → ℝ → Prop := fun k t => zlo k ≤ t ∧ t < zhi k
    -- Verify open/closed sandwich for `P1 i`, `P2 j`, `P3 k`!
    have hP1_open : ∀ i : Fin M, ∀ t, xlo i < t → t < xhi i → P1 i t := by
      intro i t ht1 ht2
      obtain ⟨hta1, htb1, hidx⟩ := cubeIdx_eq_of_mem_Ioo hM_ge1 i ht1 ht2
      exact ⟨hIn1o t hta1 htb1, hidx⟩
    have hP1_closed : ∀ i : Fin M, ∀ t, P1 i t → xlo i ≤ t ∧ t ≤ xhi i := by
      intro i t ⟨hIn1, hidx⟩
      have hbd := hIn1c t hIn1
      have hm := hidx_mem a₁ b₁ t hbd.1 hbd.2
      rw [hidx] at hm
      exact hm
    have hP2_open : ∀ j : Fin M, ∀ t, ylo j < t → t < yhi j → P2 j t := by
      intro j t ht1 ht2
      obtain ⟨hta2, htb2, hidx⟩ := cubeIdx_eq_of_mem_Ioo hM_ge1 j ht1 ht2
      exact ⟨hIn2o t hta2 htb2, hidx⟩
    have hP2_closed : ∀ j : Fin M, ∀ t, P2 j t → ylo j ≤ t ∧ t ≤ yhi j := by
      intro j t ⟨hIn2, hidx⟩
      have hbd := hIn2c t hIn2
      have hm := hidx_mem a₂ b₂ t hbd.1 hbd.2
      rw [hidx] at hm
      exact hm
    -- Oscillation bound on `f(x, y) := H / (U V x y)` across any cube `(i, j, k)`:
    let fH : ℝ → ℝ → ℝ := fun x y => (H : ℝ) / (U * V * x * y)
    let Δ_osc : ℝ := (512 * C_H + 1) / (M : ℝ)
    have hΔ_pos : 0 < Δ_osc := by positivity
    have hΔ_lt : 2 * Δ_osc < 1 := by
      dsimp only [Δ_osc]
      have h1 : (512 * C_H + 1) ≤ (Nat.ceil (512 * C_H + 1) : ℝ) := Nat.le_ceil _
      have h2 : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
      have hM0_r : (M₀ : ℝ) = 2 * ((Nat.ceil (512 * C_H + 1) : ℝ) + 2) := by
        dsimp only [M₀]; push_cast; ring
      rw [mul_div_assoc', div_lt_one hM_pos]
      linarith
    have hosc : ∀ (i j k : Fin M) (x y z : ℝ),
        xlo i ≤ x → x ≤ xhi i → ylo j ≤ y → y ≤ yhi j → zlo k ≤ z → z ≤ zhi k →
        |(z - fH x y) - (zlo k - fH (xlo i) (ylo j))| ≤ Δ_osc := by
      intro i j k x y z hx1 hx2 hy1 hy2 hz1 hz2
      have hxlo_ge1 : 1 ≤ xlo i := by
        dsimp only [xlo]
        have : 0 ≤ ((i.val : ℝ) / (M : ℝ)) * (b₁ - a₁) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hab1)
        linarith
      have hxhi_le16 : xhi i ≤ 16 := by
        dsimp only [xhi]
        have h1 : ((i.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
          rw [div_le_one hM_pos]; exact_mod_cast (show i.val + 1 ≤ M by omega)
        have : (((i.val + 1 : ℕ) : ℝ) / (M : ℝ)) * (b₁ - a₁) ≤ 1 * (b₁ - a₁) :=
          mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab1)
        linarith
      have hylo_ge1 : 1 ≤ ylo j := by
        dsimp only [ylo]
        have : 0 ≤ ((j.val : ℝ) / (M : ℝ)) * (b₂ - a₂) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hab2)
        linarith
      have hyhi_le16 : yhi j ≤ 16 := by
        dsimp only [yhi]
        have h1 : ((j.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
          rw [div_le_one hM_pos]; exact_mod_cast (show j.val + 1 ≤ M by omega)
        have : (((j.val + 1 : ℕ) : ℝ) / (M : ℝ)) * (b₂ - a₂) ≤ 1 * (b₂ - a₂) :=
          mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab2)
        linarith
      have hx_diff : x - xlo i ≤ 16 / (M : ℝ) := by
        have hlen : xhi i - xlo i = (b₁ - a₁) / (M : ℝ) := by dsimp only [xhi, xlo]; push_cast; ring
        have hba : b₁ - a₁ ≤ 16 := by linarith
        have : (b₁ - a₁) / (M : ℝ) ≤ 16 / (M : ℝ) := div_le_div_of_nonneg_right hba (le_of_lt hM_pos)
        linarith
      have hy_diff : y - ylo j ≤ 16 / (M : ℝ) := by
        have hlen : yhi j - ylo j = (b₂ - a₂) / (M : ℝ) := by dsimp only [yhi, ylo]; push_cast; ring
        have hba : b₂ - a₂ ≤ 16 := by linarith
        have : (b₂ - a₂) / (M : ℝ) ≤ 16 / (M : ℝ) := div_le_div_of_nonneg_right hba (le_of_lt hM_pos)
        linarith
      have hz_diff : |z - zlo k| ≤ 1 / (M : ℝ) := by
        have hlen : zhi k - zlo k = 1 / (M : ℝ) := by dsimp only [zhi, zlo]; push_cast; ring
        rw [abs_le]; constructor <;> linarith
      have hf_diff : |fH x y - fH (xlo i) (ylo j)| ≤ 512 * C_H / (M : ℝ) := by
        have hprod_ge1 : 1 ≤ x * y * xlo i * ylo j := by
          have hx1' : 1 ≤ x := by linarith
          have hy1' : 1 ≤ y := by linarith
          nlinarith [mul_le_mul hx1' hy1' zero_le_one (by linarith),
            mul_le_mul hxlo_ge1 hylo_ge1 zero_le_one (by linarith)]
        have hident : fH x y - fH (xlo i) (ylo j) =
            ((H : ℝ) / (U * V)) * ((xlo i * ylo j - x * y) / (x * y * xlo i * ylo j)) := by
          dsimp only [fH]
          have hne1 : U * V ≠ 0 := mul_ne_zero (ne_of_gt hU_pos) (ne_of_gt hV_pos)
          have hne2 : x ≠ 0 := by linarith
          have hne3 : y ≠ 0 := by linarith
          have hne4 : xlo i ≠ 0 := by linarith
          have hne5 : ylo j ≠ 0 := by linarith
          field_simp [hne1, hne2, hne3, hne4, hne5]
        have hH_ratio : |(H : ℝ) / (U * V)| ≤ C_H := by
          rw [abs_div, abs_of_pos (mul_pos hU_pos hV_pos), div_le_iff₀ (mul_pos hU_pos hV_pos)]
          have habs : |(H : ℝ)| = (H.natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
          rw [habs]; linarith
        have hxy_diff : |xlo i * ylo j - x * y| ≤ 512 / (M : ℝ) := by
          have hid : x * y - xlo i * ylo j = (x - xlo i) * y + xlo i * (y - ylo j) := by ring
          have hnn : 0 ≤ x * y - xlo i * ylo j := by
            rw [hid]
            exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
          have hle : x * y - xlo i * ylo j ≤ 512 / (M : ℝ) := by
            rw [hid]
            have h1 : (x - xlo i) * y ≤ (16 / (M : ℝ)) * 16 :=
              mul_le_mul hx_diff (by linarith) (by linarith) (by positivity)
            have h2 : xlo i * (y - ylo j) ≤ 16 * (16 / (M : ℝ)) :=
              mul_le_mul (by linarith) hy_diff (by linarith) (by positivity)
            have h512 : (16 / (M : ℝ)) * 16 + 16 * (16 / (M : ℝ)) = 512 / (M : ℝ) := by ring
            linarith
          rw [abs_sub_comm, abs_of_nonneg hnn]
          exact hle
        rw [hident, abs_mul, abs_div (xlo i * ylo j - x * y),
          abs_of_pos (by linarith : 0 < x * y * xlo i * ylo j)]
        have hdiv : |xlo i * ylo j - x * y| / (x * y * xlo i * ylo j) ≤ 512 / (M : ℝ) := by
          calc
            |xlo i * ylo j - x * y| / (x * y * xlo i * ylo j)
                ≤ (512 / (M : ℝ)) / 1 := div_le_div₀ (by positivity) hxy_diff zero_lt_one hprod_ge1
            _ = 512 / (M : ℝ) := div_one _
        calc
          |(H : ℝ) / (U * V)| * (|xlo i * ylo j - x * y| / (x * y * xlo i * ylo j))
              ≤ C_H * (512 / (M : ℝ)) := mul_le_mul hH_ratio hdiv (by positivity) (le_of_lt hCH)
          _ = 512 * C_H / (M : ℝ) := by ring
      have htri : |(z - fH x y) - (zlo k - fH (xlo i) (ylo j))| ≤
          |z - zlo k| + |fH x y - fH (xlo i) (ylo j)| := by
        have hid : (z - fH x y) - (zlo k - fH (xlo i) (ylo j)) =
            (z - zlo k) + -(fH x y - fH (xlo i) (ylo j)) := by ring
        rw [hid]
        calc
          |(z - zlo k) + -(fH x y - fH (xlo i) (ylo j))|
              ≤ |z - zlo k| + |-(fH x y - fH (xlo i) (ylo j))| := abs_add_le _ _
          _ = |z - zlo k| + |fH x y - fH (xlo i) (ylo j)| := by rw [abs_neg]
      dsimp only [Δ_osc]
      rw [add_div]
      linarith
    -- Classify cubes `(i, j, k)`: boundary vs good-interior (included or excluded).
    let isBoundary : Fin M × Fin M × Fin M → Prop := fun ⟨i, j, k⟩ =>
      (∃ n : ℤ, |zlo k - fH (xlo i) (ylo j) - (n : ℝ)| ≤ Δ_osc) ∨
      (∃ n : ℤ, |zlo k - fH (xlo i) (ylo j) - ((n : ℝ) + a₃)| ≤ Δ_osc) ∨
      (∃ n : ℤ, |zlo k - fH (xlo i) (ylo j) - ((n : ℝ) + b₃)| ≤ Δ_osc)
    let isIncluded : Fin M × Fin M × Fin M → Prop := fun c =>
      ¬ isBoundary c ∧
      a₃ ≤ Int.fract (zlo c.2.2 - fH (xlo c.1) (ylo c.2.1)) ∧
      Int.fract (zlo c.2.2 - fH (xlo c.1) (ylo c.2.1)) < b₃
    let isExcluded : Fin M × Fin M × Fin M → Prop := fun c =>
      ¬ isBoundary c ∧ ¬ (a₃ ≤ Int.fract (zlo c.2.2 - fH (xlo c.1) (ylo c.2.1)) ∧
        Int.fract (zlo c.2.2 - fH (xlo c.1) (ylo c.2.1)) < b₃)
    -- Every non-boundary cube `(i, j, k)` has CONSTANT `⌊z - fH x y⌋` and CONSTANT `In3 (fract (z - fH x y))`!
    have hconst_on_good : ∀ (i j k : Fin M), ¬ isBoundary (i, j, k) →
        ∀ (x y z : ℝ), xlo i ≤ x → x ≤ xhi i → ylo j ≤ y → y ≤ yhi j → zlo k ≤ z → z ≤ zhi k →
          ⌊z - fH x y⌋ = ⌊zlo k - fH (xlo i) (ylo j)⌋ ∧
          (isIncluded (i, j, k) → a₃ < Int.fract (z - fH x y) ∧ Int.fract (z - fH x y) < b₃) ∧
          (isExcluded (i, j, k) → ¬ (a₃ ≤ Int.fract (z - fH x y) ∧ Int.fract (z - fH x y) ≤ b₃)) := by
      intro i j k hnb x y z hx1 hx2 hy1 hy2 hz1 hz2
      set t₀ : ℝ := zlo k - fH (xlo i) (ylo j)
      set t : ℝ := z - fH x y
      have hdist : |t - t₀| ≤ Δ_osc := hosc i j k x y z hx1 hx2 hy1 hy2 hz1 hz2
      have hnb0 : ∀ n : ℤ, Δ_osc < |t₀ - (n : ℝ)| := by
        intro n; by_contra hle; exact hnb (Or.inl ⟨n, by linarith⟩)
      have hnba : ∀ n : ℤ, Δ_osc < |t₀ - ((n : ℝ) + a₃)| := by
        intro n; by_contra hle; exact hnb (Or.inr (Or.inl ⟨n, by linarith⟩))
      have hnbb : ∀ n : ℤ, Δ_osc < |t₀ - ((n : ℝ) + b₃)| := by
        intro n; by_contra hle; exact hnb (Or.inr (Or.inr ⟨n, by linarith⟩))
      set n₀ : ℤ := ⌊t₀⌋
      have hn0_le : (n₀ : ℝ) ≤ t₀ := Int.floor_le t₀
      have hn0_lt : t₀ < (n₀ : ℝ) + 1 := Int.lt_floor_add_one t₀
      have hfl_eq : ⌊t⌋ = n₀ := by
        rw [Int.floor_eq_iff]
        have hlo := hnb0 n₀
        have hhi := hnb0 (n₀ + 1)
        rw [abs_of_nonneg (by linarith)] at hlo
        rw [abs_of_neg (by push_cast; linarith)] at hhi
        have hd := abs_le.mp hdist
        push_cast at hhi
        constructor <;> linarith
      have hfr_diff : Int.fract t - Int.fract t₀ = t - t₀ := by
        unfold Int.fract; rw [hfl_eq]; ring
      refine ⟨hfl_eq, ?_, ?_⟩
      · intro hinc
        rcases hinc with ⟨_, hfr_a, hfr_b⟩
        have hda := hnba n₀
        have hdb := hnbb n₀
        have hta : t₀ - ((n₀ : ℝ) + a₃) = Int.fract t₀ - a₃ := by unfold Int.fract; ring
        have htb : t₀ - ((n₀ : ℝ) + b₃) = Int.fract t₀ - b₃ := by unfold Int.fract; ring
        rw [hta, abs_of_nonneg (by linarith)] at hda
        rw [htb, abs_of_neg (by linarith)] at hdb
        have hd := abs_le.mp hdist
        constructor <;> linarith
      · intro hexc
        rcases hexc with ⟨_, hnot_in⟩
        have hda := hnba n₀
        have hdb := hnbb n₀
        have hta : t₀ - ((n₀ : ℝ) + a₃) = Int.fract t₀ - a₃ := by unfold Int.fract; ring
        have htb : t₀ - ((n₀ : ℝ) + b₃) = Int.fract t₀ - b₃ := by unfold Int.fract; ring
        rw [hta] at hda; rw [htb] at hdb
        have hd := abs_le.mp hdist
        by_cases hlt_a : Int.fract t₀ < a₃
        · rw [abs_of_neg (by linarith)] at hda
          rintro ⟨h1, _⟩; linarith
        · have hge_b : b₃ ≤ Int.fract t₀ := by
            by_contra hlt_b
            exact hnot_in ⟨not_lt.mp hlt_a, not_le.mp hlt_b⟩
          rw [abs_of_nonneg (by linarith)] at hdb
          rintro ⟨_, h2⟩; linarith
    -- Partition `R := rootBoxSet U V H S u₀ c₀ v₀ d₀ In1 In2 In3` by `cubeOf` over `Fin M × Fin M × Fin M`!
    set R := rootBoxSet U V H S u₀ c₀ v₀ d₀ In1 In2 In3
    let Cubes := (Finset.univ : Finset (Fin M × Fin M × Fin M))
    have hR_part : (R.card : ℝ) = ∑ c ∈ Cubes, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ) := by
      have hnat : R.card = ∑ c ∈ Cubes, (R.filter (fun uv => cubeOf uv = c)).card := by
        simpa [Cubes] using Finset.card_eq_sum_card_fiberwise (f := cubeOf) (s := R) (t := Cubes)
          (fun _ _ => Finset.mem_univ _)
      exact_mod_cast hnat
    -- For any cube `c = (i, j, k)` and any `κ : ℤ`, define the Case 1 swapped box `SwappedBox c κ`!
    let SwappedBox : Fin M × Fin M × Fin M → ℤ → Finset (ℕ × ℕ) := fun ⟨i, j, k⟩ κ =>
      rootBoxSet V U (-H) S v₀ (d₀ - κ * v₀) u₀ (c₀ - κ * u₀) (P2 j) (P1 i) (P3 k)
    -- Step 4a: On an excluded-interior cube, the fiber is EMPTY (`card = 0`)!
    have hexcl_zero : ∀ c ∈ Cubes, isExcluded c → (R.filter (fun uv => cubeOf uv = c)).card = 0 := by
      intro ⟨i, j, k⟩ _ hexc
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨u, v⟩ huv hcube
      unfold R rootBoxSet at huv
      rcases Finset.mem_filter.mp huv with ⟨hprod, hIn1, hIn2, hu, hcop, hIn3, _, _, _, _⟩
      have hv : 1 ≤ v := (Finset.mem_Icc.mp (Finset.mem_product.mp hprod).2).1
      have hsw := swap_shear_root_equiv (H := H) (S := S) hu hv hcop u₀ c₀ v₀ d₀
      dsimp only at hsw
      set c' := detH_c (-H) hv hcop.symm
      set rstar := (c' : ℝ) / (v : ℝ)
      have hspec' := RootCountAndLineEquidist.detHCompletion_spec (-H) hv hcop.symm
      have hr0 : 0 ≤ rstar := div_nonneg (by exact_mod_cast hspec'.1) (Nat.cast_nonneg v)
      have hr1 : rstar < 1 := (div_lt_one (by exact_mod_cast hv)).mpr (by exact_mod_cast hspec'.2.1)
      have hcube_eq : cubeOf (u, v) = (idxOf a₁ b₁ ((u : ℝ) / U), idxOf a₂ b₂ ((v : ℝ) / V),
          ⟨min (M - 1) (Nat.floor (rstar * (M : ℝ))), by omega⟩) := by
        dsimp only [cubeOf]; rw [dif_pos ⟨hu, hv, hcop⟩]
      rw [hcube_eq] at hcube
      have hi_eq : idxOf a₁ b₁ ((u : ℝ) / U) = i := congrArg Prod.fst hcube
      have hj_eq : idxOf a₂ b₂ ((v : ℝ) / V) = j := congrArg (fun p => p.2.1) hcube
      have hk_eq : (⟨min (M - 1) (Nat.floor (rstar * (M : ℝ))), by omega⟩ : Fin M) = k :=
        congrArg (fun p => p.2.2) hcube
      have hx_bd := hP1_closed i ((u : ℝ) / U) ⟨hIn1, hi_eq⟩
      have hy_bd := hP2_closed j ((v : ℝ) / V) ⟨hIn2, hj_eq⟩
      have hz_bd' := hrstar_mem rstar hr0 hr1
      have hk_val : min (M - 1) (Nat.floor (rstar * (M : ℝ))) = k.val := congrArg Fin.val hk_eq
      rw [hk_val] at hz_bd'
      have hfH_eq : fH ((u : ℝ) / U) ((v : ℝ) / V) = (H : ℝ) / ((u : ℝ) * (v : ℝ)) := by
        dsimp only [fH]
        field_simp [ne_of_gt hU_pos, ne_of_gt hV_pos]
      have hgood := hconst_on_good i j k hexc.1 ((u : ℝ) / U) ((v : ℝ) / V) rstar
        hx_bd.1 hx_bd.2 hy_bd.1 hy_bd.2 hz_bd'.1 (le_of_lt hz_bd'.2)
      rw [hfH_eq, hsw.2.2.1] at hgood
      exact hgood.2.2 hexc (hIn3c _ hIn3)
    -- Step 4b: On an included-interior cube `c = (i, j, k)`, exact bijection with `SwappedBox c κ_c`!
    have hinc_eq : ∀ c ∈ Cubes, isIncluded c →
        (R.filter (fun uv => cubeOf uv = c)).card =
          (SwappedBox c (-⌊zlo c.2.2 - fH (xlo c.1) (ylo c.2.1)⌋)).card := by
      intro ⟨i, j, k⟩ _ hinc
      set κ_c : ℤ := -⌊zlo k - fH (xlo i) (ylo j)⌋
      refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
      · -- MapsTo: `(u, v) ↦ (v, u)`
        intro ⟨u, v⟩ huv
        rcases Finset.mem_filter.mp huv with ⟨hR, hcube⟩
        unfold R rootBoxSet at hR
        rcases Finset.mem_filter.mp hR with ⟨hprod, hIn1, hIn2, hu, hcop, _, huS, hcS, hvS, hdS⟩
        rcases Finset.mem_product.mp hprod with ⟨huI, hvI⟩
        have hv : 1 ≤ v := (Finset.mem_Icc.mp hvI).1
        have hsw := swap_shear_root_equiv (H := H) (S := S) hu hv hcop u₀ c₀ v₀ d₀
        dsimp only at hsw
        set c' := detH_c (-H) hv hcop.symm
        set rstar := (c' : ℝ) / (v : ℝ)
        have hspec' := RootCountAndLineEquidist.detHCompletion_spec (-H) hv hcop.symm
        have hr0 : 0 ≤ rstar := div_nonneg (by exact_mod_cast hspec'.1) (Nat.cast_nonneg v)
        have hr1 : rstar < 1 := (div_lt_one (by exact_mod_cast hv)).mpr (by exact_mod_cast hspec'.2.1)
        have hcube_eq : cubeOf (u, v) = (idxOf a₁ b₁ ((u : ℝ) / U), idxOf a₂ b₂ ((v : ℝ) / V),
            ⟨min (M - 1) (Nat.floor (rstar * (M : ℝ))), by omega⟩) := by
          dsimp only [cubeOf]; rw [dif_pos ⟨hu, hv, hcop⟩]
        rw [hcube_eq] at hcube
        have hi_eq : idxOf a₁ b₁ ((u : ℝ) / U) = i := congrArg Prod.fst hcube
        have hj_eq : idxOf a₂ b₂ ((v : ℝ) / V) = j := congrArg (fun p => p.2.1) hcube
        have hk_val : min (M - 1) (Nat.floor (rstar * (M : ℝ))) = k.val :=
          congrArg (fun p => p.2.2.val) hcube
        have hx_bd := hP1_closed i ((u : ℝ) / U) ⟨hIn1, hi_eq⟩
        have hy_bd := hP2_closed j ((v : ℝ) / V) ⟨hIn2, hj_eq⟩
        have hz_bd := hrstar_mem rstar hr0 hr1
        rw [hk_val] at hz_bd
        have hfH_eq : fH ((u : ℝ) / U) ((v : ℝ) / V) = (H : ℝ) / ((u : ℝ) * (v : ℝ)) := by
          dsimp only [fH]; field_simp [ne_of_gt hU_pos, ne_of_gt hV_pos]
        have hgood := hconst_on_good i j k hinc.1 ((u : ℝ) / U) ((v : ℝ) / V) rstar
          hx_bd.1 hx_bd.2 hy_bd.1 hy_bd.2 hz_bd.1 (le_of_lt hz_bd.2)
        rw [hfH_eq] at hgood
        have hκ_eq : ⌊(detH_d H hu hcop : ℝ) / (v : ℝ)⌋ = κ_c := by
          have h1 := hsw.2.1
          have h2 := hgood.1
          dsimp only [κ_c]
          omega
        have hmodS := hsw.2.2.2.mp ⟨huS, hcS, hvS, hdS⟩
        rw [hκ_eq] at hmodS
        dsimp only [SwappedBox]
        unfold rootBoxSet
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hvI, huI⟩, ⟨hIn2, hj_eq⟩, ⟨hIn1, hi_eq⟩, hv, hcop.symm, hz_bd, hmodS⟩
      · -- InjOn
        intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
        exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
      · -- SurjOn
        intro ⟨v, u⟩ hvu
        dsimp only [SwappedBox] at hvu
        unfold rootBoxSet at hvu
        rcases Finset.mem_filter.mp hvu with ⟨hprod, ⟨hIn2, hj_eq⟩, ⟨hIn1, hi_eq⟩, hv, hcop', hz_bd, hvS, hc'S, huS, hd'S⟩
        rcases Finset.mem_product.mp hprod with ⟨hvI, huI⟩
        have hu : 1 ≤ u := (Finset.mem_Icc.mp huI).1
        have hcop : Nat.Coprime u v := hcop'.symm
        have hsw := swap_shear_root_equiv (H := H) (S := S) hu hv hcop u₀ c₀ v₀ d₀
        dsimp only at hsw
        set c' := detH_c (-H) hv hcop.symm
        set rstar := (c' : ℝ) / (v : ℝ)
        have hx_bd := hP1_closed i ((u : ℝ) / U) ⟨hIn1, hi_eq⟩
        have hy_bd := hP2_closed j ((v : ℝ) / V) ⟨hIn2, hj_eq⟩
        have hfH_eq : fH ((u : ℝ) / U) ((v : ℝ) / V) = (H : ℝ) / ((u : ℝ) * (v : ℝ)) := by
          dsimp only [fH]; field_simp [ne_of_gt hU_pos, ne_of_gt hV_pos]
        have hgood := hconst_on_good i j k hinc.1 ((u : ℝ) / U) ((v : ℝ) / V) rstar
          hx_bd.1 hx_bd.2 hy_bd.1 hy_bd.2 hz_bd.1 (le_of_lt hz_bd.2)
        rw [hfH_eq] at hgood
        have hκ_eq : ⌊(detH_d H hu hcop : ℝ) / (v : ℝ)⌋ = κ_c := by
          have h1 := hsw.2.1; have h2 := hgood.1; dsimp only [κ_c]; omega
        have hIn3_ok : In3 ((detH_c H hu hcop : ℝ) / (u : ℝ)) := by
          have hfr_ok := hgood.2.1 hinc
          rw [hsw.2.2.1] at hfr_ok
          exact hIn3o _ hfr_ok.1 hfr_ok.2
        have hmodS := hsw.2.2.2.mpr (by rw [hκ_eq]; exact ⟨hvS, hc'S, huS, hd'S⟩)
        refine ⟨(u, v), ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · unfold R rootBoxSet
          rw [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨huI, hvI⟩, hIn1, hIn2, hu, hcop, hIn3_ok, hmodS⟩
        · dsimp only [cubeOf]
          rw [dif_pos ⟨hu, hv, hcop⟩]
          refine Prod.ext hi_eq (Prod.ext hj_eq ?_)
          apply Fin.ext
          dsimp only
          have h1 : (k.val : ℝ) ≤ rstar * (M : ℝ) := (div_le_iff₀ hM_pos).mp hz_bd.1
          have h2 : rstar * (M : ℝ) < ((k.val + 1 : ℕ) : ℝ) := (lt_div_iff₀ hM_pos).mp hz_bd.2
          have hfl_eq : Nat.floor (rstar * (M : ℝ)) = k.val := by
            rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k.val) h1)]
            exact ⟨h1, by push_cast at h2; exact h2⟩
          rw [hfl_eq, min_eq_right (by omega)]
    -- Step 4c: On a boundary cube `c = (i, j, k)`, every root lands in `SwappedBox c κ` for some `κ ∈ K_set`!
    let K_set : Finset ℤ := Finset.Icc (-(K_lim : ℤ)) (K_lim : ℤ)
    have hK_card : K_set.card = K_card := by
      dsimp only [K_set, K_card]; rw [Int.card_Icc]; omega
    have hbdry_le : ∀ c ∈ Cubes,
        (R.filter (fun uv => cubeOf uv = c)).card ≤ ∑ κ ∈ K_set, (SwappedBox c κ).card := by
      intro ⟨i, j, k⟩ _
      have hsub : (R.filter (fun uv => cubeOf uv = (i, j, k))).image (fun uv => (uv.2, uv.1)) ⊆
          K_set.biUnion (fun κ => SwappedBox (i, j, k) κ) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨⟨u, v⟩, huv, rfl⟩
        rcases Finset.mem_filter.mp huv with ⟨hR, hcube⟩
        unfold R rootBoxSet at hR
        rcases Finset.mem_filter.mp hR with ⟨hprod, hIn1, hIn2, hu, hcop, _, huS, hcS, hvS, hdS⟩
        rcases Finset.mem_product.mp hprod with ⟨huI, hvI⟩
        have hv : 1 ≤ v := (Finset.mem_Icc.mp hvI).1
        have hsw := swap_shear_root_equiv (H := H) (S := S) hu hv hcop u₀ c₀ v₀ d₀
        dsimp only at hsw
        set κ : ℤ := ⌊(detH_d H hu hcop : ℝ) / (v : ℝ)⌋
        have hκ_mem : κ ∈ K_set := by
          have hbd1 := hIn1c _ hIn1
          have hbd2 := hIn2c _ hIn2
          have hu_geU : U ≤ (u : ℝ) := by have := (le_div_iff₀ hU_pos).mp hbd1.1; nlinarith
          have hv_geV : V ≤ (v : ℝ) := by have := (le_div_iff₀ hV_pos).mp hbd2.1; nlinarith
          have hH_abs : |(H : ℝ)| ≤ C_H * U * V := by
            have habs : |(H : ℝ)| = (H.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            rw [habs]; exact hH_bd
          have hκ_bd := RootCountAndLineEquidist.swap_shear_kappa_bound (H := H) (u := u) (v := v)
            (U := U) (V := V) (C_H := C_H) hu hv hcop hV_pos (le_of_lt hCH) hu_geU hv_geV hH_abs
          dsimp only [K_set, K_lim]
          rw [Finset.mem_Icc]
          have hceil_le : ⌈C_H⌉ ≤ (Nat.ceil C_H : ℤ) :=
            Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil C_H)
          omega
        rw [Finset.mem_biUnion]
        refine ⟨κ, hκ_mem, ?_⟩
        set c' := detH_c (-H) hv hcop.symm
        set rstar := (c' : ℝ) / (v : ℝ)
        have hspec' := RootCountAndLineEquidist.detHCompletion_spec (-H) hv hcop.symm
        have hr0 : 0 ≤ rstar := div_nonneg (by exact_mod_cast hspec'.1) (Nat.cast_nonneg v)
        have hr1 : rstar < 1 := (div_lt_one (by exact_mod_cast hv)).mpr (by exact_mod_cast hspec'.2.1)
        have hcube_eq : cubeOf (u, v) = (idxOf a₁ b₁ ((u : ℝ) / U), idxOf a₂ b₂ ((v : ℝ) / V),
            ⟨min (M - 1) (Nat.floor (rstar * (M : ℝ))), by omega⟩) := by
          dsimp only [cubeOf]; rw [dif_pos ⟨hu, hv, hcop⟩]
        rw [hcube_eq] at hcube
        have hi_eq : idxOf a₁ b₁ ((u : ℝ) / U) = i := congrArg Prod.fst hcube
        have hj_eq : idxOf a₂ b₂ ((v : ℝ) / V) = j := congrArg (fun p => p.2.1) hcube
        have hk_val : min (M - 1) (Nat.floor (rstar * (M : ℝ))) = k.val :=
          congrArg (fun p => p.2.2.val) hcube
        have hz_bd := hrstar_mem rstar hr0 hr1
        rw [hk_val] at hz_bd
        dsimp only [SwappedBox]
        unfold rootBoxSet
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hvI, huI⟩, ⟨hIn2, hj_eq⟩, ⟨hIn1, hi_eq⟩, hv, hcop.symm, hz_bd, hsw.2.2.2.mp ⟨huS, hcS, hvS, hdS⟩⟩
      have hcard_im : ((R.filter (fun uv => cubeOf uv = (i, j, k))).image (fun uv => (uv.2, uv.1))).card =
          (R.filter (fun uv => cubeOf uv = (i, j, k))).card :=
        Finset.card_image_of_injective _ (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      rw [← hcard_im]
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    -- Step 4d: Case 1 bound on EVERY `SwappedBox c κ` (with `V ≤ U` and `-H`)!
    set VolCube : ℝ := U * V * ((b₁ - a₁) / (M : ℝ)) * ((b₂ - a₂) / (M : ℝ)) * (1 / (M : ℝ)) /
      ((Real.pi ^ 2 / 6) * sl2CardReal S)
    set E_cube : ℝ := C_I * V * U * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 8)
    have hE_cube_nn : 0 ≤ E_cube := by dsimp only [E_cube]; positivity
    have hVolCube_le : VolCube ≤ 256 * U * V / (M : ℝ) ^ 3 := by
      dsimp only [VolCube]
      have hden : 1 ≤ (Real.pi ^ 2 / 6) * sl2CardReal S := by nlinarith
      have hnum : U * V * ((b₁ - a₁) / (M : ℝ)) * ((b₂ - a₂) / (M : ℝ)) * (1 / (M : ℝ)) ≤
          256 * U * V / (M : ℝ) ^ 3 := by
        have h1 : b₁ - a₁ ≤ 16 := by linarith
        have h2 : b₂ - a₂ ≤ 16 := by linarith
        have h12 : (b₁ - a₁) * (b₂ - a₂) ≤ 256 := by nlinarith
        have heq : U * V * ((b₁ - a₁) / (M : ℝ)) * ((b₂ - a₂) / (M : ℝ)) * (1 / (M : ℝ)) =
            (U * V * ((b₁ - a₁) * (b₂ - a₂))) / (M : ℝ) ^ 3 := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      calc
        U * V * ((b₁ - a₁) / (M : ℝ)) * ((b₂ - a₂) / (M : ℝ)) * (1 / (M : ℝ)) /
            ((Real.pi ^ 2 / 6) * sl2CardReal S)
            ≤ (256 * U * V / (M : ℝ) ^ 3) / 1 := div_le_div₀ (by positivity) hnum zero_lt_one hden
        _ = 256 * U * V / (M : ℝ) ^ 3 := div_one _
    have hswap_bd : ∀ (c : Fin M × Fin M × Fin M) (κ : ℤ),
        |((SwappedBox c κ).card : ℝ) - VolCube| ≤ E_cube := by
      intro ⟨i, j, k⟩ κ
      have hdet' : ((v₀ * (c₀ - κ * u₀) - (d₀ - κ * v₀) * u₀ : ℤ) : ZMod S) = ((-H : ℤ) : ZMod S) := by
        have hlin : v₀ * (c₀ - κ * u₀) - (d₀ - κ * v₀) * u₀ = -(u₀ * d₀ - c₀ * v₀) := by ring
        rw [hlin, Int.cast_neg, Int.cast_neg, hdet0]
      have hSH' : Nat.Coprime S (-H).natAbs := by simpa [Int.natAbs_neg] using hSH
      have hxlo_ge1 : 1 ≤ xlo i := by
        dsimp only [xlo]
        have : 0 ≤ ((i.val : ℝ) / (M : ℝ)) * (b₁ - a₁) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hab1)
        linarith
      have hx_le : xlo i ≤ xhi i := by
        dsimp only [xlo, xhi]
        have h1 : (i.val : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : (i.val : ℝ) / (M : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right h1 (le_of_lt hM_pos)
        have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hab1)
        linarith
      have hxhi_le16 : xhi i ≤ 16 := by
        dsimp only [xhi]
        have h1 : ((i.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
          rw [div_le_one hM_pos]; exact_mod_cast (show i.val + 1 ≤ M by omega)
        have h2 : (((i.val + 1 : ℕ) : ℝ) / (M : ℝ)) * (b₁ - a₁) ≤ 1 * (b₁ - a₁) :=
          mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab1)
        linarith
      have hylo_ge1 : 1 ≤ ylo j := by
        dsimp only [ylo]
        have : 0 ≤ ((j.val : ℝ) / (M : ℝ)) * (b₂ - a₂) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hab2)
        linarith
      have hy_le : ylo j ≤ yhi j := by
        dsimp only [ylo, yhi]
        have h1 : (j.val : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : (j.val : ℝ) / (M : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right h1 (le_of_lt hM_pos)
        have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hab2)
        linarith
      have hyhi_le16 : yhi j ≤ 16 := by
        dsimp only [yhi]
        have h1 : ((j.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
          rw [div_le_one hM_pos]; exact_mod_cast (show j.val + 1 ≤ M by omega)
        have h2 : (((j.val + 1 : ℕ) : ℝ) / (M : ℝ)) * (b₂ - a₂) ≤ 1 * (b₂ - a₂) :=
          mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hab2)
        linarith
      have hzlo_ge0 : 0 ≤ zlo k := by dsimp only [zlo]; positivity
      have hz_le : zlo k ≤ zhi k := by
        dsimp only [zlo, zhi]; exact div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hM_pos)
      have hzhi_le1 : zhi k ≤ 1 := by
        dsimp only [zhi]; rw [div_le_one hM_pos]; exact_mod_cast (show k.val + 1 ≤ M by omega)
      have hc1 := hcase1 (U := V) (V := U) (H := -H) (S := S)
        (u₀ := v₀) (c₀ := d₀ - κ * v₀) (v₀ := u₀) (d₀ := c₀ - κ * u₀)
        hV2 (le_of_lt hVU) (neg_ne_zero.mpr hH_ne) hS_sqf hSH' hdet'
        hylo_ge1 hy_le hyhi_le16 hxlo_ge1 hx_le hxhi_le16 hzlo_ge0 hz_le hzhi_le1
        (In1 := P2 j) (In2 := P1 i) (In3 := P3 k)
        (hP2_open j) (hP2_closed j) (hP1_open i) (hP1_closed i)
        (fun t ht1 ht2 => ⟨le_of_lt ht1, ht2⟩) (fun t ⟨ht1, ht2⟩ => ⟨ht1, le_of_lt ht2⟩)
      have hvol_eq : V * U * (yhi j - ylo j) * (xhi i - xlo i) * (zhi k - zlo k) /
          ((Real.pi ^ 2 / 6) * sl2CardReal S) = VolCube := by
        dsimp only [VolCube, xlo, xhi, ylo, yhi, zlo, zhi]
        push_cast; ring
      simpa [SwappedBox, hvol_eq, E_cube, Int.natAbs_neg] using hc1
    -- Step 4e: Count boundary cubes `≤ B_fib * M²` and included-interior cubes `= M³ (b₃ - a₃) ± (B_fib + 2) M²`!
    set CubesB := Cubes.filter isBoundary
    set CubesI := Cubes.filter isIncluded
    set CubesE := Cubes.filter isExcluded
    have hB_fiber : ∀ (i j : Fin M),
        ((Finset.univ : Finset (Fin M)).filter (fun k => isBoundary (i, j, k))).card ≤ B_fib := by
      intro i j
      -- Map `Fin M` to `Finset.range M` via `Fin.val` and apply `card_boundary_fiber_le` to `0, a₃, b₃`!
      let θ : ℝ := fH (xlo i) (ylo j)
      have hle_s : ∀ s : ℝ,
          ((Finset.univ : Finset (Fin M)).filter (fun k => ∃ n : ℤ, |zlo k - θ - ((n : ℝ) + s)| ≤ Δ_osc)).card ≤
            3 * (2 * Nat.ceil (512 * C_H + 1) + 3) := by
        intro s
        have hbij : ((Finset.univ : Finset (Fin M)).filter (fun k => ∃ n : ℤ, |zlo k - θ - ((n : ℝ) + s)| ≤ Δ_osc)).card =
            ((Finset.range M).filter (fun k : ℕ => ∃ n : ℤ, |(k : ℝ) / (M : ℝ) - θ - ((n : ℝ) + s)| ≤ Δ_osc)).card := by
          refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
          · intro k hk
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, (Finset.mem_filter.mp hk).2⟩
          · intro k₁ _ k₂ _ heq; exact Fin.ext heq
          · intro k hk
            rcases Finset.mem_filter.mp hk with ⟨hkM, hex⟩
            exact ⟨⟨k, Finset.mem_range.mp hkM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩, rfl⟩
        rw [hbij]
        have hMΔ : (M : ℝ) * Δ_osc = 512 * C_H + 1 := by dsimp only [Δ_osc]; field_simp [ne_of_gt hM_pos]
        simpa [hMΔ] using card_boundary_fiber_le hM_ge1 hΔ_pos hΔ_lt θ s
      have hsub : (Finset.univ : Finset (Fin M)).filter (fun k => isBoundary (i, j, k)) ⊆
          ((Finset.univ : Finset (Fin M)).filter (fun k => ∃ n : ℤ, |zlo k - θ - ((n : ℝ) + 0)| ≤ Δ_osc)) ∪
          (((Finset.univ : Finset (Fin M)).filter (fun k => ∃ n : ℤ, |zlo k - θ - ((n : ℝ) + a₃)| ≤ Δ_osc)) ∪
           ((Finset.univ : Finset (Fin M)).filter (fun k => ∃ n : ℤ, |zlo k - θ - ((n : ℝ) + b₃)| ≤ Δ_osc))) := by
        intro k hk
        rw [Finset.mem_union, Finset.mem_union]
        rcases (Finset.mem_filter.mp hk).2 with h0 | ha | hb
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h0⟩
        · right; left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        · right; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      calc
        ((Finset.univ : Finset (Fin M)).filter (fun k => isBoundary (i, j, k))).card
            ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ 3 * (2 * Nat.ceil (512 * C_H + 1) + 3) +
              (3 * (2 * Nat.ceil (512 * C_H + 1) + 3) + 3 * (2 * Nat.ceil (512 * C_H + 1) + 3)) :=
              Nat.add_le_add (hle_s 0) (Nat.add_le_add (hle_s a₃) (hle_s b₃))
        _ = B_fib := by dsimp only [B_fib]; omega
    have hB_total : (CubesB.card : ℝ) ≤ (B_fib : ℝ) * (M : ℝ) ^ 2 := by
      have hsum_B : CubesB.card = ∑ ij : Fin M × Fin M,
          ((Finset.univ : Finset (Fin M)).filter (fun k => isBoundary (ij.1, ij.2, k))).card := by
        dsimp only [CubesB, Cubes]
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        have h1 : ∑ c : Fin M × Fin M × Fin M, (if isBoundary c then (1 : ℕ) else 0) =
            ∑ ij : Fin M × Fin M, ∑ k : Fin M, (if isBoundary (ij.1, ij.2, k) then (1 : ℕ) else 0) := by
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Fintype.sum_prod_type]
        rw [h1]
        refine Finset.sum_congr rfl (fun ij _ => ?_)
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hsum_B, Nat.cast_sum]
      calc
        ∑ ij : Fin M × Fin M, (((Finset.univ : Finset (Fin M)).filter (fun k => isBoundary (ij.1, ij.2, k))).card : ℝ)
            ≤ ∑ _ij : Fin M × Fin M, (B_fib : ℝ) := Finset.sum_le_sum (fun ij _ => by exact_mod_cast hB_fiber ij.1 ij.2)
        _ = ((Finset.univ : Finset (Fin M × Fin M)).card : ℝ) * (B_fib : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (B_fib : ℝ) * (M : ℝ) ^ 2 := by
              rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    have hI_total : |(CubesI.card : ℝ) - (M : ℝ) ^ 3 * (b₃ - a₃)| ≤ ((B_fib : ℝ) + 2) * (M : ℝ) ^ 2 := by
      have hI_fib : ∀ (i j : Fin M),
          |(((Finset.univ : Finset (Fin M)).filter (fun k => isIncluded (i, j, k))).card : ℝ) -
              (M : ℝ) * (b₃ - a₃)| ≤ (B_fib : ℝ) + 2 := by
        intro i j
        let θ : ℝ := fH (xlo i) (ylo j)
        let AllIn := (Finset.univ : Finset (Fin M)).filter
          (fun k => a₃ ≤ Int.fract (zlo k - θ) ∧ Int.fract (zlo k - θ) < b₃)
        let IncIn := (Finset.univ : Finset (Fin M)).filter (fun k => isIncluded (i, j, k))
        let BndIn := (Finset.univ : Finset (Fin M)).filter (fun k => isBoundary (i, j, k))
        have hInc_le_All : IncIn.card ≤ AllIn.card :=
          Finset.card_le_card (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.2⟩)
        have hAll_le : AllIn.card ≤ IncIn.card + BndIn.card := by
          have hsub : AllIn ⊆ IncIn ∪ BndIn := by
            intro k hk
            rw [Finset.mem_union]
            by_cases hb : isBoundary (i, j, k)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, (Finset.mem_filter.mp hk).2⟩)
          exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hAll_approx : |(AllIn.card : ℝ) - (M : ℝ) * (b₃ - a₃)| ≤ 2 := by
          have hbij : AllIn.card = ((Finset.range M).filter
              (fun k : ℕ => a₃ ≤ Int.fract ((k : ℝ) / (M : ℝ) - θ) ∧
                Int.fract ((k : ℝ) / (M : ℝ) - θ) < b₃)).card := by
            refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, (Finset.mem_filter.mp hk).2⟩
            · intro k₁ _ k₂ _ heq; exact Fin.ext heq
            · intro k hk
              rcases Finset.mem_filter.mp hk with ⟨hkM, hcond⟩
              exact ⟨⟨k, Finset.mem_range.mp hkM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩, rfl⟩
          rw [hbij]
          exact card_shifted_torus_grid_approx hM_ge1 θ ha3 hab3 hb3
        have hBnd_le : (BndIn.card : ℝ) ≤ (B_fib : ℝ) := by exact_mod_cast hB_fiber i j
        have h1 : (IncIn.card : ℝ) ≤ (AllIn.card : ℝ) := by exact_mod_cast hInc_le_All
        have h2 : (AllIn.card : ℝ) ≤ (IncIn.card : ℝ) + (BndIn.card : ℝ) := by exact_mod_cast hAll_le
        have h3 := abs_le.mp hAll_approx
        rw [abs_le]
        constructor <;> linarith
      have hsum_I : (CubesI.card : ℝ) = ∑ ij : Fin M × Fin M,
          (((Finset.univ : Finset (Fin M)).filter (fun k => isIncluded (ij.1, ij.2, k))).card : ℝ) := by
        have hnat : CubesI.card = ∑ ij : Fin M × Fin M,
            ((Finset.univ : Finset (Fin M)).filter (fun k => isIncluded (ij.1, ij.2, k))).card := by
          dsimp only [CubesI, Cubes]
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          have h1 : ∑ c : Fin M × Fin M × Fin M, (if isIncluded c then (1 : ℕ) else 0) =
              ∑ ij : Fin M × Fin M, ∑ k : Fin M, (if isIncluded (ij.1, ij.2, k) then (1 : ℕ) else 0) := by
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun i _ => ?_); rw [Fintype.sum_prod_type]
          rw [h1]
          refine Finset.sum_congr rfl (fun ij _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter])
        exact_mod_cast hnat
      have hM3_eq : (M : ℝ) ^ 3 * (b₃ - a₃) = ∑ _ij : Fin M × Fin M, (M : ℝ) * (b₃ - a₃) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [hsum_I, hM3_eq, ← Finset.sum_sub_distrib]
      calc
        |∑ ij : Fin M × Fin M, ((((Finset.univ : Finset (Fin M)).filter
            (fun k => isIncluded (ij.1, ij.2, k))).card : ℝ) - (M : ℝ) * (b₃ - a₃))|
            ≤ ∑ ij : Fin M × Fin M, |(((Finset.univ : Finset (Fin M)).filter
                (fun k => isIncluded (ij.1, ij.2, k))).card : ℝ) - (M : ℝ) * (b₃ - a₃)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ij : Fin M × Fin M, ((B_fib : ℝ) + 2) := Finset.sum_le_sum (fun ij _ => hI_fib ij.1 ij.2)
        _ = ((B_fib : ℝ) + 2) * (M : ℝ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    -- Step 4f: Final assembly summing over `Cubes = CubesI ∪ CubesE ∪ CubesB`!
    have hCubes_split :
        ∑ c ∈ Cubes, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ) =
          (∑ c ∈ CubesI, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ)) +
          (∑ c ∈ CubesB, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ)) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not Cubes isBoundary
        (fun c => ((R.filter (fun uv => cubeOf uv = c)).card : ℝ))).symm
      rw [h1, add_comm]
      congr 1
      have h2 := (Finset.sum_filter_add_sum_filter_not (Cubes.filter (fun c => ¬ isBoundary c))
        (fun c => a₃ ≤ Int.fract (zlo c.2.2 - fH (xlo c.1) (ylo c.2.1)) ∧
          Int.fract (zlo c.2.2 - fH (xlo c.1) (ylo c.2.1)) < b₃)
        (fun c => ((R.filter (fun uv => cubeOf uv = c)).card : ℝ))).symm
      rw [h2]
      have hI_eq : (Cubes.filter (fun c => ¬ isBoundary c)).filter
          (fun c => a₃ ≤ Int.fract (zlo c.2.2 - fH (xlo c.1) (ylo c.2.1)) ∧
            Int.fract (zlo c.2.2 - fH (xlo c.1) (ylo c.2.1)) < b₃) = CubesI := by
        ext c; simp only [CubesI, isIncluded, Finset.mem_filter]; tauto
      have hE_eq : (Cubes.filter (fun c => ¬ isBoundary c)).filter
          (fun c => ¬ (a₃ ≤ Int.fract (zlo c.2.2 - fH (xlo c.1) (ylo c.2.1)) ∧
            Int.fract (zlo c.2.2 - fH (xlo c.1) (ylo c.2.1)) < b₃)) = CubesE := by
        ext c; simp only [CubesE, isExcluded, Finset.mem_filter]; tauto
      rw [hI_eq, hE_eq]
      have hE_sum0 : ∑ c ∈ CubesE, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ) = 0 := by
        refine Finset.sum_eq_zero (fun c hc => ?_)
        have := hexcl_zero c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2
        simp [this]
      rw [hE_sum0, add_zero]
    -- Bound `(1) |∑_{c ∈ CubesI} card - CubesI.card * VolCube| ≤ M³ * E_cube`
    have hI_err :
        |(∑ c ∈ CubesI, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ)) - (CubesI.card : ℝ) * VolCube| ≤
          (M : ℝ) ^ 3 * E_cube := by
      have hconst : (CubesI.card : ℝ) * VolCube = ∑ _c ∈ CubesI, VolCube := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst, ← Finset.sum_sub_distrib]
      have hCubesI_le : (CubesI.card : ℝ) ≤ (M : ℝ) ^ 3 := by
        have h1 : CubesI.card ≤ Cubes.card := Finset.card_filter_le _ _
        have h2 : Cubes.card = M ^ 3 := by
          dsimp only [Cubes]; rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; ring
        exact_mod_cast (h2 ▸ h1)
      calc
        |∑ c ∈ CubesI, (((R.filter (fun uv => cubeOf uv = c)).card : ℝ) - VolCube)|
            ≤ ∑ c ∈ CubesI, |((R.filter (fun uv => cubeOf uv = c)).card : ℝ) - VolCube| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c ∈ CubesI, E_cube := by
              refine Finset.sum_le_sum (fun c hc => ?_)
              rw [hinc_eq c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2]
              exact hswap_bd c _
        _ = (CubesI.card : ℝ) * E_cube := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) ^ 3 * E_cube := mul_le_mul_of_nonneg_right hCubesI_le hE_cube_nn
    -- Bound `(2) |CubesI.card * VolCube - Main| ≤ 256 * (B_fib + 2) * U * V / M`
    have hI_vol_err : |(CubesI.card : ℝ) * VolCube - Main| ≤ 256 * ((B_fib : ℝ) + 2) * U * V / (M : ℝ) := by
      have hMain_eq : Main = ((M : ℝ) ^ 3 * (b₃ - a₃)) * VolCube := by
        dsimp only [Main, VolCube]
        field_simp [ne_of_gt hM_pos]
      have hVolCube_nn : 0 ≤ VolCube := by
        dsimp only [VolCube]
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hU_pos) (le_of_lt hV_pos))
          (div_nonneg (by linarith) (le_of_lt hM_pos))) (div_nonneg (by linarith) (le_of_lt hM_pos)))
          (by positivity)) (mul_nonneg (by positivity) (le_of_lt (sl2CardReal_pos hS_sqf)))
      rw [hMain_eq, ← sub_mul, abs_mul, abs_of_nonneg hVolCube_nn]
      calc
        |(CubesI.card : ℝ) - (M : ℝ) ^ 3 * (b₃ - a₃)| * VolCube
            ≤ (((B_fib : ℝ) + 2) * (M : ℝ) ^ 2) * (256 * U * V / (M : ℝ) ^ 3) :=
              mul_le_mul hI_total hVolCube_le hVolCube_nn (by positivity)
        _ = 256 * ((B_fib : ℝ) + 2) * U * V / (M : ℝ) := by field_simp [ne_of_gt hM_pos]
    -- Bound `(3) 0 ≤ ∑_{c ∈ CubesB} card ≤ K_card * B_fib * (256 * U * V / M + M² * E_cube)`
    have hB_sum_le :
        ∑ c ∈ CubesB, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ) ≤
          256 * (K_card : ℝ) * (B_fib : ℝ) * U * V / (M : ℝ) +
          (K_card : ℝ) * (B_fib : ℝ) * (M : ℝ) ^ 3 * E_cube := by
      have hper : ∀ c ∈ CubesB,
          ((R.filter (fun uv => cubeOf uv = c)).card : ℝ) ≤ (K_card : ℝ) * (VolCube + E_cube) := by
        intro c hc
        have h1 : ((R.filter (fun uv => cubeOf uv = c)).card : ℝ) ≤
            ∑ κ ∈ K_set, ((SwappedBox c κ).card : ℝ) := by
          exact_mod_cast hbdry_le c (Finset.mem_filter.mp hc).1
        calc
          ((R.filter (fun uv => cubeOf uv = c)).card : ℝ)
              ≤ ∑ κ ∈ K_set, ((SwappedBox c κ).card : ℝ) := h1
          _ ≤ ∑ _κ ∈ K_set, (VolCube + E_cube) := by
                refine Finset.sum_le_sum (fun κ _ => ?_)
                linarith [(abs_le.mp (hswap_bd c κ)).2]
          _ = (K_card : ℝ) * (VolCube + E_cube) := by rw [Finset.sum_const, hK_card, nsmul_eq_mul]
      have hVolE_nn : 0 ≤ VolCube + E_cube := by
        have hVolCube_nn : 0 ≤ VolCube := by
          dsimp only [VolCube]
          exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hU_pos) (le_of_lt hV_pos))
            (div_nonneg (by linarith) (le_of_lt hM_pos))) (div_nonneg (by linarith) (le_of_lt hM_pos)))
            (by positivity)) (mul_nonneg (by positivity) (le_of_lt (sl2CardReal_pos hS_sqf)))
        linarith
      have hM2_le_M3 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := by
        have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge1
        nlinarith
      calc
        ∑ c ∈ CubesB, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ)
            ≤ ∑ _c ∈ CubesB, ((K_card : ℝ) * (VolCube + E_cube)) := Finset.sum_le_sum hper
        _ = (CubesB.card : ℝ) * ((K_card : ℝ) * (VolCube + E_cube)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((B_fib : ℝ) * (M : ℝ) ^ 2) * ((K_card : ℝ) * (256 * U * V / (M : ℝ) ^ 3 + E_cube)) := by
              exact mul_le_mul hB_total (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
                (by positivity) (by positivity)
        _ = 256 * (K_card : ℝ) * (B_fib : ℝ) * U * V / (M : ℝ) +
            (K_card : ℝ) * (B_fib : ℝ) * (M : ℝ) ^ 2 * E_cube := by field_simp [ne_of_gt hM_pos]
        _ ≤ 256 * (K_card : ℝ) * (B_fib : ℝ) * U * V / (M : ℝ) +
            (K_card : ℝ) * (B_fib : ℝ) * (M : ℝ) ^ 3 * E_cube := by
              have hKB_nn : 0 ≤ (K_card : ℝ) * (B_fib : ℝ) := by positivity
              have hm1 := mul_le_mul_of_nonneg_left hM2_le_M3 hKB_nn
              have hm2 := mul_le_mul_of_nonneg_right hm1 hE_cube_nn
              linarith [hm2]
    -- Combine `(1)`, `(2)`, `(3)` using `M³ * V^(-1/8) ≤ V^(3/32 - 1/8) = V^(-1/32)` and `1/M ≤ 2 V^(-1/32)`!
    have hM3_E : (M : ℝ) ^ 3 * E_cube ≤
        C_I * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32) := by
      have hM3_le : (M : ℝ) ^ 3 ≤ V ^ ((3 : ℝ) / 32) := by
        calc
          (M : ℝ) ^ (3 : ℕ) ≤ (V ^ ((1 : ℝ) / 32)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) hM_le_V32 3
          _ = V ^ (((1 : ℝ) / 32) * (3 : ℕ)) := by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (le_of_lt hV_pos)]
          _ = V ^ ((3 : ℝ) / 32) := by norm_num
      have hV_exp : V ^ ((3 : ℝ) / 32) * V ^ (-(1 : ℝ) / 8) = V ^ (-(1 : ℝ) / 32) := by
        rw [← Real.rpow_add hV_pos]; congr 1; norm_num
      dsimp only [E_cube]
      calc
        (M : ℝ) ^ 3 * (C_I * V * U * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 8))
            ≤ V ^ ((3 : ℝ) / 32) * (C_I * V * U * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 8)) :=
              mul_le_mul_of_nonneg_right hM3_le (by positivity)
        _ = C_I * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * (V ^ ((3 : ℝ) / 32) * V ^ (-(1 : ℝ) / 8)) := by
              ring
        _ = C_I * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32) := by rw [hV_exp]
    have hB_nn : 0 ≤ ∑ c ∈ CubesB, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have htotal_tri :
        |(R.card : ℝ) - Main| ≤
          |(∑ c ∈ CubesI, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ)) - (CubesI.card : ℝ) * VolCube| +
          |(CubesI.card : ℝ) * VolCube - Main| +
          ∑ c ∈ CubesB, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ) := by
      rw [hR_part, hCubes_split]
      have h1 := abs_add_le
        (((∑ c ∈ CubesI, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ)) - (CubesI.card : ℝ) * VolCube) +
          ((CubesI.card : ℝ) * VolCube - Main))
        (∑ c ∈ CubesB, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ))
      have h2 := abs_add_le
        ((∑ c ∈ CubesI, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ)) - (CubesI.card : ℝ) * VolCube)
        ((CubesI.card : ℝ) * VolCube - Main)
      rw [abs_of_nonneg hB_nn] at h1
      have hid :
          ((∑ c ∈ CubesI, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ)) +
            ∑ c ∈ CubesB, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ)) - Main =
          (((∑ c ∈ CubesI, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ)) - (CubesI.card : ℝ) * VolCube) +
            ((CubesI.card : ℝ) * VolCube - Main)) +
          ∑ c ∈ CubesB, ((R.filter (fun uv => cubeOf uv = c)).card : ℝ) := by ring
      rw [hid]; linarith
    have hUV_M : U * V / (M : ℝ) ≤ 2 * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32) := by
      have h1 : U * V / (M : ℝ) = U * V * (1 / (M : ℝ)) := by ring
      rw [h1]
      have hSτ_ge1 : (1 : ℝ) ≤ (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) := by
        have := mul_le_mul hS2_ge1 hτ_ge1 zero_le_one (by positivity)
        rwa [mul_one] at this
      calc
        U * V * (1 / (M : ℝ)) ≤ U * V * (2 * V ^ (-(1 : ℝ) / 32)) :=
          mul_le_mul_of_nonneg_left hinvM_le (by positivity)
        _ = (2 * U * V * V ^ (-(1 : ℝ) / 32)) * 1 := by ring
        _ ≤ (2 * U * V * V ^ (-(1 : ℝ) / 32)) * ((S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hSτ_ge1 (by positivity)
        _ = 2 * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32) := by ring
    have hcomb1 :
        (256 * ((B_fib : ℝ) + 2) * U * V / (M : ℝ) + 256 * (K_card : ℝ) * (B_fib : ℝ) * U * V / (M : ℝ)) ≤
        (2 * (256 * ((B_fib : ℝ) + 2) + 256 * (K_card : ℝ) * (B_fib : ℝ))) *
          U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32) := by
      have hfac : 256 * ((B_fib : ℝ) + 2) * U * V / (M : ℝ) + 256 * (K_card : ℝ) * (B_fib : ℝ) * U * V / (M : ℝ) =
          (256 * ((B_fib : ℝ) + 2) + 256 * (K_card : ℝ) * (B_fib : ℝ)) * (U * V / (M : ℝ)) := by ring
      rw [hfac]
      have hmul := mul_le_mul_of_nonneg_left hUV_M
        (show 0 ≤ 256 * ((B_fib : ℝ) + 2) + 256 * (K_card : ℝ) * (B_fib : ℝ) by positivity)
      linarith [hmul]
    have hcomb2 :
        ((M : ℝ) ^ 3 * E_cube + (K_card : ℝ) * (B_fib : ℝ) * (M : ℝ) ^ 3 * E_cube) ≤
        ((1 + (K_card : ℝ) * (B_fib : ℝ)) * C_I) *
          U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32) := by
      have hfac : (M : ℝ) ^ 3 * E_cube + (K_card : ℝ) * (B_fib : ℝ) * (M : ℝ) ^ 3 * E_cube =
          (1 + (K_card : ℝ) * (B_fib : ℝ)) * ((M : ℝ) ^ 3 * E_cube) := by ring
      rw [hfac]
      have hmul := mul_le_mul_of_nonneg_left hM3_E (show 0 ≤ 1 + (K_card : ℝ) * (B_fib : ℝ) by positivity)
      linarith [hmul]
    have hCsm_nn : 0 ≤ C_small := by dsimp only [C_small]; positivity
    have hscale_nn : 0 ≤ U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hU_pos) (le_of_lt hV_pos))
        (sq_nonneg _)) (Nat.cast_nonneg _)) (Real.rpow_nonneg (le_of_lt hV_pos) _)
    have hCL_le : C_large * (U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32)) ≤
        (C_small + C_large + 1) * (U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32)) :=
      mul_le_mul_of_nonneg_right (by linarith [hCsm_nn]) hscale_nn
    have hCL_eq : C_large * (U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32)) =
        (2 * (256 * ((B_fib : ℝ) + 2) + 256 * (K_card : ℝ) * (B_fib : ℝ))) *
          U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32) +
        ((1 + (K_card : ℝ) * (B_fib : ℝ)) * C_I) *
          U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32) := by
      dsimp only [C_large]; ring
    have hrhs_eq : (C_small + C_large + 1) * (U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32)) =
        (C_small + C_large + 1) * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * V ^ (-(1 : ℝ) / 32) := by
      ring
    linarith [htotal_tri, hI_err, hI_vol_err, hB_sum_le, hcomb1, hcomb2, hCL_le, hCL_eq, hrhs_eq]

/-- **Unified Concrete Lemma 3.1 (`paper/main.tex`, eq. `(eq:root-count)`):**
For every `C_H > 0`, there exists `C > 0` depending only on `C_H` such that for ALL `U, V ≥ 2`
(both `U ≤ V` and `V < U`), `W := min U V`, `0 < |H| ≤ C_H U V`, squarefree `S ≥ 1` with
`(S, |H|) = 1`, matrix class `G₀` with `det G₀ ≡ H (mod S)`, and intervals `I₁, I₂ ⊆ [1, 16]`,
`I₃ ⊆ [0, 1]`,
`|(rootBoxSet ...).card - U V (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) / ((π² / 6) * sl2CardReal S)|`
  `≤ C * U * V * S² * τ(|H|) * (min U V)^(-1/32)`. -/
theorem lemma31_concrete (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {U V : ℝ} {H : ℤ} {S : ℕ} [NeZero S] {u₀ c₀ v₀ d₀ : ℤ},
        2 ≤ U → 2 ≤ V → H ≠ 0 → (H.natAbs : ℝ) ≤ C_H * U * V →
        Squarefree S → Nat.Coprime S H.natAbs →
        ((u₀ * d₀ - c₀ * v₀ : ℤ) : ZMod S) = (H : ZMod S) →
        ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ},
          1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 →
          1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 →
          0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
        ∀ {In1 In2 In3 : ℝ → Prop} [DecidablePred In1] [DecidablePred In2] [DecidablePred In3],
          (∀ t, a₁ < t → t < b₁ → In1 t) → (∀ t, In1 t → a₁ ≤ t ∧ t ≤ b₁) →
          (∀ t, a₂ < t → t < b₂ → In2 t) → (∀ t, In2 t → a₂ ≤ t ∧ t ≤ b₂) →
          (∀ t, a₃ < t → t < b₃ → In3 t) → (∀ t, In3 t → a₃ ≤ t ∧ t ≤ b₃) →
          |((rootBoxSet U V H S u₀ c₀ v₀ d₀ In1 In2 In3).card : ℝ) -
              U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) / ((Real.pi ^ 2 / 6) * sl2CardReal S)| ≤
            C * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) := by
  obtain ⟨C_I, hC_I_pos, hcase1⟩ := lemma31_case1_concrete
  obtain ⟨C_II, hC_II_pos, hcase2⟩ := lemma31_case2_concrete C_H hCH
  refine ⟨max C_I C_II, lt_of_lt_of_le hC_I_pos (le_max_left _ _), ?_⟩
  intro U V H S _ u₀ c₀ v₀ d₀ hU2 hV2 hH_ne hH_bd hS_sqf hSH hdet0
    a₁ b₁ a₂ b₂ a₃ b₃ ha1 hab1 hb1 ha2 hab2 hb2 ha3 hab3 hb3
    In1 In2 In3 _ _ _ hIn1o hIn1c hIn2o hIn2c hIn3o hIn3c
  rcases le_or_gt U V with hUV | hVU
  · rw [min_eq_left hUV]
    have h1 := hcase1 hU2 hUV hH_ne hS_sqf hSH hdet0 ha1 hab1 hb1 ha2 hab2 hb2 ha3 hab3 hb3
      hIn1o hIn1c hIn2o hIn2c hIn3o hIn3c
    have hU_ge1 : (1 : ℝ) ≤ U := by linarith
    have hexp : U ^ (-(1 : ℝ) / 8) ≤ U ^ (-(1 : ℝ) / 32) :=
      Real.rpow_le_rpow_of_exponent_le hU_ge1 (by norm_num)
    calc
      |((rootBoxSet U V H S u₀ c₀ v₀ d₀ In1 In2 In3).card : ℝ) -
          U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) / ((Real.pi ^ 2 / 6) * sl2CardReal S)|
          ≤ C_I * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * U ^ (-(1 : ℝ) / 8) := h1
      _ ≤ max C_I C_II * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * U ^ (-(1 : ℝ) / 32) := by
            have hC_le : C_I ≤ max C_I C_II := le_max_left _ _
            gcongr
  · rw [min_eq_right (le_of_lt hVU)]
    have h2 := hcase2 hV2 hVU hH_ne hH_bd hS_sqf hSH hdet0 ha1 hab1 hb1 ha2 hab2 hb2 ha3 hab3 hb3
      hIn1o hIn1c hIn2o hIn2c hIn3o hIn3c
    have hC_le : C_II ≤ max C_I C_II := le_max_right _ _
    exact le_trans h2 (by gcongr)

/-!
## Section 5: Concrete Corollary 3.2 (Deriving `hcard` and `hroot` Directly)
-/

/-- Concrete finite set of determinant-`H` matrix classes `(u₀, c₀, v₀, d₀) ∈ (ZMod S)⁴` whose
first row `(u₀, c₀)` lies in the prescribed kernel line `u₀ a_p + c₀ b_p ≡ 0 (mod p)` for every
prime `p ∣ S`. -/
def kernelLineClasses (S : ℕ) [NeZero S] (H : ℤ) (line : ℕ → ℤ × ℤ) :
    Finset (ZMod S × ZMod S × ZMod S × ZMod S) :=
  Finset.univ.filter fun G =>
    G.1 * G.2.2.2 - G.2.1 * G.2.2.1 = (H : ZMod S) ∧
    ∀ p ∈ S.primeFactors,
      ((G.1.val : ℕ) : ZMod p) * ((line p).1 : ZMod p) +
        ((G.2.1.val : ℕ) : ZMod p) * ((line p).2 : ZMod p) = 0

/-- Concrete CRT derivation of `hcard` for Corollary 3.2:
for squarefree `S ≥ 1` with `(S, |H|) = 1` and a nonzero line vector `(a_p, b_p) ≢ (0, 0) (mod p)`
at every prime `p ∣ S`,
`(kernelLineClasses S H line).card = ∏ p ∈ S.primeFactors, p * (p - 1)`. -/
theorem card_kernelLineClasses_eq {S : ℕ} [NeZero S] {H : ℤ} {line : ℕ → ℤ × ℤ}
    (hS_sqf : Squarefree S) (hSH : Nat.Coprime S H.natAbs)
    (hline_nz : ∀ p ∈ S.primeFactors, ((line p).1 : ZMod p) ≠ 0 ∨ ((line p).2 : ZMod p) ≠ 0) :
    (kernelLineClasses S H line).card = ∏ p ∈ S.primeFactors, (p * (p - 1)) := by
  -- Strong induction on `S` (reverting `NeZero S` so the IH quantifies over `[NeZero m]`)!
  rename_i hNeZ
  revert hNeZ hS_sqf hSH hline_nz
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro hNeZ hS_sqf hSH hline_nz
    haveI : NeZero S := hNeZ
    by_cases hS1 : S = 1
    · subst hS1
      have hcard1 : (kernelLineClasses 1 H line).card = 1 := by
        have hmem : ((0 : ZMod 1), (0 : ZMod 1), (0 : ZMod 1), (0 : ZMod 1)) ∈ kernelLineClasses 1 H line := by
          unfold kernelLineClasses
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Subsingleton.elim _ _, ?_⟩
          intro p hp; simp at hp
        have hle : (kernelLineClasses 1 H line).card ≤ 1 := by
          have : (kernelLineClasses 1 H line).card ≤ (Finset.univ : Finset (ZMod 1 × ZMod 1 × ZMod 1 × ZMod 1)).card :=
            Finset.card_filter_le _ _
          simpa using this
        have hge : 1 ≤ (kernelLineClasses 1 H line).card := Finset.one_le_card.mpr ⟨_, hmem⟩
        omega
      simp [hcard1]
    · -- `S > 1`: split off prime `p := S.minFac` so `S = p * S'` with `(p, S') = 1` and `S' < S`!
      set p : ℕ := S.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hS1
      haveI : Fact (Nat.Prime p) := ⟨hp⟩
      haveI : NeZero p := ⟨hp.ne_zero⟩
      have hp_dvd_S : p ∣ S := Nat.minFac_dvd S
      set S' : ℕ := S / p
      have hS_eq : p * S' = S := Nat.mul_div_cancel' hp_dvd_S
      have hS'_pos : 0 < S' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos S) hp_dvd_S) hp.pos
      haveI hNeZ_S' : NeZero S' := ⟨Nat.ne_of_gt hS'_pos⟩
      have hS'_lt : S' < S := Nat.div_lt_self (NeZero.pos S) hp.one_lt
      have hS'_sqf : Squarefree S' := hS_sqf.squarefree_of_dvd (by rw [← hS_eq]; exact dvd_mul_left S' p)
      have hcop_pS' : Nat.Coprime p S' := (Nat.squarefree_mul_iff.mp (hS_eq ▸ hS_sqf)).1
      have hS'H : Nat.Coprime S' H.natAbs := hSH.coprime_dvd_left (by rw [← hS_eq]; exact dvd_mul_left S' p)
      have hpH : Nat.Coprime p H.natAbs := hSH.coprime_dvd_left hp_dvd_S
      have hp_not_mem : p ∉ S'.primeFactors := by
        intro hmem
        have hpS' : p ∣ S' := Nat.dvd_of_mem_primeFactors hmem
        have h1 := Nat.dvd_gcd (dvd_refl p) hpS'
        rw [hcop_pS'.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      have hpf_eq : S.primeFactors = insert p S'.primeFactors := by
        rw [← hS_eq, Nat.primeFactors_mul hp.ne_zero (NeZero.ne S'), hp.primeFactors]
        ext q; simp
      -- Base step at prime `p`: `(kernelLineClasses p H line).card = p * (p - 1)` via `card_det_H_with_kernel_line_prime`!
      have hprime_card : (kernelLineClasses p H line).card = p * (p - 1) := by
        have hH_nz : (H : ZMod p) ≠ 0 := by
          intro h0
          have hp_dvd_H : p ∣ H.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd H p).mp h0)
          have h1 := Nat.dvd_gcd (dvd_refl p) hp_dvd_H
          rw [hpH.gcd_eq_one] at h1
          exact hp.not_dvd_one h1
        have hlp_nz := hline_nz p (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_S, NeZero.ne S⟩)
        let w : ZMod p × ZMod p := (((line p).1 : ZMod p), ((line p).2 : ZMod p))
        have hw_nz : w ≠ (0, 0) := by
          intro h0
          rcases hlp_nz with h1 | h2
          · exact h1 (congrArg Prod.fst h0)
          · exact h2 (congrArg Prod.snd h0)
        have hcard_p := RootCountAndLineEquidist.card_det_H_with_kernel_line_prime p
          (H := (H : ZMod p)) hH_nz (w := w) hw_nz
        rw [← hcard_p]
        refine Finset.card_bij (fun G _ => !![G.1, G.2.1; G.2.2.1, G.2.2.2]) ?_ ?_ ?_
        · intro G hG
          rcases Finset.mem_filter.mp hG with ⟨_, hdet, hlines⟩
          have hlin := hlines p (by rw [hp.primeFactors]; exact Finset.mem_singleton_self p)
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hlin
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · rw [Matrix.det_fin_two]
            simpa using hdet
          · simpa [w] using hlin
        · intro G₁ _ G₂ _ heq
          have h00 : G₁.1 = G₂.1 := by simpa using congrFun (congrFun heq 0) 0
          have h01 : G₁.2.1 = G₂.2.1 := by simpa using congrFun (congrFun heq 0) 1
          have h10 : G₁.2.2.1 = G₂.2.2.1 := by simpa using congrFun (congrFun heq 1) 0
          have h11 : G₁.2.2.2 = G₂.2.2.2 := by simpa using congrFun (congrFun heq 1) 1
          exact Prod.ext h00 (Prod.ext h01 (Prod.ext h10 h11))
        · intro M hM
          rcases Finset.mem_filter.mp hM with ⟨_, hdet, hlin⟩
          refine ⟨(M 0 0, M 0 1, M 1 0, M 1 1), ?_, ?_⟩
          · unfold kernelLineClasses
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · rw [Matrix.det_fin_two] at hdet; exact hdet
            · intro q hq
              rw [hp.primeFactors, Finset.mem_singleton] at hq
              subst hq
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
              exact hlin
          · ext i j; fin_cases i <;> fin_cases j <;> rfl
      -- Inductive step: CRT bijection `kernelLineClasses S H line ≃ kernelLineClasses p H line × kernelLineClasses S' H line`!
      let eCRT : ZMod S ≃+* ZMod p × ZMod S' :=
        (ZMod.ringEquivCongr hS_eq.symm).trans (ZMod.chineseRemainder hcop_pS')
      have heCRT_nat : ∀ k : ℕ, eCRT (k : ZMod S) = ((k : ZMod p), (k : ZMod S')) := by
        intro k; rw [map_natCast]; rfl
      have heCRT_int : ∀ k : ℤ, eCRT (k : ZMod S) = ((k : ZMod p), (k : ZMod S')) := by
        intro k; rw [map_intCast]; rfl
      -- Reduction modulo any prime `q ∣ S'` agrees through `eCRT`:
      have hproj_p : ∀ x : ZMod S, ((x.val : ℕ) : ZMod p) = (eCRT x).1 := by
        intro x
        have h1 := congrArg Prod.fst (heCRT_nat x.val)
        dsimp only at h1
        rw [ZMod.natCast_zmod_val] at h1
        exact h1.symm
      have hproj_S' : ∀ x : ZMod S, ∀ q ∈ S'.primeFactors,
          ((x.val : ℕ) : ZMod q) = (((eCRT x).2.val : ℕ) : ZMod q) := by
        intro x q hq
        have hq_dvd : q ∣ S' := Nat.dvd_of_mem_primeFactors hq
        have hmodS' : (x.val : ZMod S') = ((eCRT x).2.val : ZMod S') := by
          have h1 := congrArg Prod.snd (heCRT_nat x.val)
          dsimp only at h1
          rw [ZMod.natCast_zmod_val] at h1
          rw [← h1, ZMod.natCast_zmod_val]
        have hmod_nat : x.val ≡ (eCRT x).2.val [MOD S'] := (ZMod.natCast_eq_natCast_iff _ _ S').mp hmodS'
        exact (ZMod.natCast_eq_natCast_iff _ _ q).mpr (Nat.ModEq.of_dvd hq_dvd hmod_nat)
      have hbij : (kernelLineClasses S H line).card =
          (kernelLineClasses p H line ×ˢ kernelLineClasses S' H line).card := by
        refine Finset.card_bij
          (fun G _ => (((eCRT G.1).1, (eCRT G.2.1).1, (eCRT G.2.2.1).1, (eCRT G.2.2.2).1),
            ((eCRT G.1).2, (eCRT G.2.1).2, (eCRT G.2.2.1).2, (eCRT G.2.2.2).2))) ?_ ?_ ?_
        · -- MapsTo
          intro G hG
          rcases Finset.mem_filter.mp hG with ⟨_, hdet, hlines⟩
          have hdet_map := congrArg eCRT hdet
          rw [map_sub, map_mul, map_mul, heCRT_int] at hdet_map
          rw [Finset.mem_product]
          constructor
          · unfold kernelLineClasses
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, congrArg Prod.fst hdet_map, ?_⟩
            intro q hq
            rw [hp.primeFactors, Finset.mem_singleton] at hq
            subst hq
            have hlin_p := hlines p (by rw [hpf_eq]; exact Finset.mem_insert_self _ _)
            simpa [ZMod.natCast_zmod_val, hproj_p] using hlin_p
          · unfold kernelLineClasses
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, congrArg Prod.snd hdet_map, ?_⟩
            intro q hq
            have hlin_q := hlines q (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hq)
            rwa [hproj_S' G.1 q hq, hproj_S' G.2.1 q hq] at hlin_q
        · -- InjOn
          intro G₁ _ G₂ _ heq
          have hp_eq := (Prod.mk.inj heq).1
          have hS'_eq := (Prod.mk.inj heq).2
          have h1 : G₁.1 = G₂.1 := eCRT.injective (Prod.ext (congrArg (fun x => x.1) hp_eq) (congrArg (fun x => x.1) hS'_eq))
          have h2 : G₁.2.1 = G₂.2.1 := eCRT.injective (Prod.ext (congrArg (fun x => x.2.1) hp_eq) (congrArg (fun x => x.2.1) hS'_eq))
          have h3 : G₁.2.2.1 = G₂.2.2.1 := eCRT.injective (Prod.ext (congrArg (fun x => x.2.2.1) hp_eq) (congrArg (fun x => x.2.2.1) hS'_eq))
          have h4 : G₁.2.2.2 = G₂.2.2.2 := eCRT.injective (Prod.ext (congrArg (fun x => x.2.2.2) hp_eq) (congrArg (fun x => x.2.2.2) hS'_eq))
          exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
        · -- SurjOn
          intro ⟨Gp, GS'⟩ hmem
          rcases Finset.mem_product.mp hmem with ⟨hGp, hGS'⟩
          rcases Finset.mem_filter.mp hGp with ⟨_, hdet_p, hlin_p⟩
          rcases Finset.mem_filter.mp hGS' with ⟨_, hdet_S', hlin_S'⟩
          let G : ZMod S × ZMod S × ZMod S × ZMod S :=
            (eCRT.symm (Gp.1, GS'.1), eCRT.symm (Gp.2.1, GS'.2.1),
             eCRT.symm (Gp.2.2.1, GS'.2.2.1), eCRT.symm (Gp.2.2.2, GS'.2.2.2))
          refine ⟨G, ?_, ?_⟩
          · unfold kernelLineClasses
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_, ?_⟩
            · apply eCRT.injective
              rw [map_sub, map_mul, map_mul, heCRT_int]
              simp only [G, eCRT.apply_symm_apply]
              exact Prod.ext hdet_p hdet_S'
            · intro q hq
              rw [hpf_eq, Finset.mem_insert] at hq
              rcases hq with rfl | hqS'
              · have hp_cond := hlin_p p (by rw [hp.primeFactors]; exact Finset.mem_singleton_self p)
                rw [hproj_p G.1, hproj_p G.2.1]
                simpa [G, eCRT.apply_symm_apply, ZMod.natCast_zmod_val] using hp_cond
              · have hq_cond := hlin_S' q hqS'
                rw [hproj_S' G.1 q hqS', hproj_S' G.2.1 q hqS']
                simpa [G, eCRT.apply_symm_apply] using hq_cond
          · simp [G, eCRT.apply_symm_apply]
      rw [hbij, Finset.card_product, hprime_card,
        ih S' hS'_lt hS'_sqf hS'H (fun q hq => hline_nz q (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hq)),
        hpf_eq, Finset.prod_insert hp_not_mem]

/-- Concrete finite set of coprime positive pairs `(u, v)` counted in Corollary 3.2 (`eq:line-equidist`):
`u / U ∈ In1`, `v / V ∈ In2`, `c / u ∈ In3`, and for every prime `p ∣ S`, the first row
`(u, c) mod p` lies in the prescribed kernel line `u * a_p + c * b_p ≡ 0 (mod p)`. -/
def cor32RootSet (U V : ℝ) (H : ℤ) (S : ℕ) (line : ℕ → ℤ × ℤ)
    (In1 In2 In3 : ℝ → Prop) [DecidablePred In1] [DecidablePred In2] [DecidablePred In3] :
    Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (Nat.floor (16 * U)) ×ˢ Finset.Icc 1 (Nat.floor (16 * V))).filter fun uv =>
    In1 ((uv.1 : ℝ) / U) ∧ In2 ((uv.2 : ℝ) / V) ∧
    ∃ (hu : 1 ≤ uv.1) (hcop : Nat.Coprime uv.1 uv.2),
      In3 ((detH_c H hu hcop : ℝ) / (uv.1 : ℝ)) ∧
      ∀ p ∈ S.primeFactors,
        (uv.1 : ZMod p) * ((line p).1 : ZMod p) +
          (detH_c H hu hcop : ZMod p) * ((line p).2 : ZMod p) = 0

/-- **Concrete Corollary 3.2 (`paper/main.tex`, eq. `(eq:line-equidist)`):**
Derives BOTH `hcard` (via `card_kernelLineClasses_eq`) AND `hroot` (via `lemma31_concrete`)
directly from the manuscript's hypotheses and feeds them into `cor32_line_equidist_assembly`!
For every `C_H > 0`, there exists `C > 0` depending only on `C_H` such that for all `U, V ≥ 2`,
`0 < |H| ≤ C_H U V`, squarefree `S ≥ 1` with `(S, |H|) = 1`, prescribed kernel lines `line`
nonzero at every prime `p ∣ S`, and intervals `I₁, I₂ ⊆ [1, 16]`, `I₃ ⊆ [0, 1]`,
`|(cor32RootSet ...).card - U V (b₁ - a₁) (b₂ - a₂) (b₃ - a₃) / ((π² / 6) * ∏_{p ∣ S} (p + 1))|`
  `≤ C * U * V * S⁴ * τ(|H|) * (min U V)^(-1/32)`. -/
theorem cor32_concrete (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {U V : ℝ} {H : ℤ} {S : ℕ} [NeZero S] {line : ℕ → ℤ × ℤ},
        2 ≤ U → 2 ≤ V → H ≠ 0 → (H.natAbs : ℝ) ≤ C_H * U * V →
        Squarefree S → Nat.Coprime S H.natAbs →
        (∀ p ∈ S.primeFactors, ((line p).1 : ZMod p) ≠ 0 ∨ ((line p).2 : ZMod p) ≠ 0) →
        ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ},
          1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 →
          1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 →
          0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
        ∀ {In1 In2 In3 : ℝ → Prop} [DecidablePred In1] [DecidablePred In2] [DecidablePred In3],
          (∀ t, a₁ < t → t < b₁ → In1 t) → (∀ t, In1 t → a₁ ≤ t ∧ t ≤ b₁) →
          (∀ t, a₂ < t → t < b₂ → In2 t) → (∀ t, In2 t → a₂ ≤ t ∧ t ≤ b₂) →
          (∀ t, a₃ < t → t < b₃ → In3 t) → (∀ t, In3 t → a₃ ≤ t ∧ t ≤ b₃) →
          |((cor32RootSet U V H S line In1 In2 In3).card : ℝ) -
              U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) /
                ((Real.pi ^ 2 / 6) * ∏ p ∈ S.primeFactors, ((p : ℝ) + 1))| ≤
            C * U * V * (S : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) := by
  obtain ⟨C, hC_pos, hlem31⟩ := lemma31_concrete C_H hCH
  refine ⟨C, hC_pos, ?_⟩
  intro U V H S _ line hU2 hV2 hH_ne hH_bd hS_sqf hSH hline_nz
    a₁ b₁ a₂ b₂ a₃ b₃ ha1 hab1 hb1 ha2 hab2 hb2 ha3 hab3 hb3
    In1 In2 In3 _ _ _ hIn1o hIn1c hIn2o hIn2c hIn3o hIn3c
  -- Step 1: Partition `cor32RootSet` disjointly by the matrix class `G_H(u, v) mod S ∈ kernelLineClasses S H line`!
  let classOf : ℕ × ℕ → ZMod S × ZMod S × ZMod S × ZMod S := fun uv =>
    if h : 1 ≤ uv.1 ∧ Nat.Coprime uv.1 uv.2 then
      ((uv.1 : ZMod S), (detH_c H h.1 h.2 : ZMod S), (uv.2 : ZMod S), (detH_d H h.1 h.2 : ZMod S))
    else (0, 0, 0, 0)
  have hmaps : ∀ uv ∈ cor32RootSet U V H S line In1 In2 In3, classOf uv ∈ kernelLineClasses S H line := by
    intro ⟨u, v⟩ huv
    unfold cor32RootSet at huv
    rcases Finset.mem_filter.mp huv with ⟨_, _, _, hu, hcop, _, hlines⟩
    have hspec := RootCountAndLineEquidist.detHCompletion_spec H hu hcop
    dsimp only [classOf]
    rw [dif_pos ⟨hu, hcop⟩]
    unfold kernelLineClasses
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hdet_z := hspec.2.2.2.1
      have hdet_m := congrArg (fun x : ℤ => (x : ZMod S)) hdet_z
      simpa using hdet_m
    · intro p hp
      have hp_dvd : p ∣ S := Nat.dvd_of_mem_primeFactors hp
      have hu_p : (((u : ZMod S).val : ℕ) : ZMod p) = (u : ZMod p) := by
        have hmodS : (u : ZMod S).val ≡ u [MOD S] :=
          (ZMod.natCast_eq_natCast_iff _ _ S).mp (ZMod.natCast_zmod_val _)
        exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr (Nat.ModEq.of_dvd hp_dvd hmodS)
      have hc_p : ((((detH_c H hu hcop : ZMod S).val : ℕ) : ZMod p)) = (detH_c H hu hcop : ZMod p) := by
        have hS_dvd : (S : ℤ) ∣ (((detH_c H hu hcop : ZMod S).val : ℤ) - detH_c H hu hcop) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, sub_self]
        have hp_dvd_z : (p : ℤ) ∣ (((detH_c H hu hcop : ZMod S).val : ℤ) - detH_c H hu hcop) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) hS_dvd
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_z
        push_cast at h0
        exact sub_eq_zero.mp h0
      rw [hu_p, hc_p]
      exact hlines p hp
  have hfiber_eq : ∀ G ∈ kernelLineClasses S H line,
      (cor32RootSet U V H S line In1 In2 In3).filter (fun uv => classOf uv = G) =
        rootBoxSet U V H S (G.1.val : ℤ) (G.2.1.val : ℤ) (G.2.2.1.val : ℤ) (G.2.2.2.val : ℤ) In1 In2 In3 := by
    intro G hG
    have hGlines := (Finset.mem_filter.mp hG).2.2
    ext ⟨u, v⟩
    simp only [cor32RootSet, rootBoxSet, Finset.mem_filter, Int.cast_natCast, ZMod.natCast_zmod_val]
    constructor
    · rintro ⟨⟨hprod, h1, h2, hu, hcop, h3, _⟩, hcl⟩
      dsimp only [classOf] at hcl
      rw [dif_pos ⟨hu, hcop⟩] at hcl
      refine ⟨hprod, h1, h2, hu, hcop, h3,
        congrArg Prod.fst hcl, congrArg (fun x => x.2.1) hcl,
        congrArg (fun x => x.2.2.1) hcl, congrArg (fun x => x.2.2.2) hcl⟩
    · rintro ⟨hprod, h1, h2, hu, hcop, h3, huS, hcS, hvS, hdS⟩
      have hcl : classOf (u, v) = G := by
        dsimp only [classOf]; rw [dif_pos ⟨hu, hcop⟩]
        exact Prod.ext huS (Prod.ext hcS (Prod.ext hvS hdS))
      refine ⟨⟨hprod, h1, h2, hu, hcop, h3, ?_⟩, hcl⟩
      intro p hp
      have hp_dvd : p ∣ S := Nat.dvd_of_mem_primeFactors hp
      have hu_p : (u : ZMod p) = ((G.1.val : ℕ) : ZMod p) := by
        have hmodS : u ≡ G.1.val [MOD S] :=
          (ZMod.natCast_eq_natCast_iff _ _ S).mp (by rw [huS, ZMod.natCast_zmod_val])
        exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr (Nat.ModEq.of_dvd hp_dvd hmodS)
      have hc_p : (detH_c H hu hcop : ZMod p) = ((G.2.1.val : ℕ) : ZMod p) := by
        have hS_dvd : (S : ℤ) ∣ (detH_c H hu hcop - (G.2.1.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [hcS, ZMod.natCast_zmod_val, sub_self]
        have hp_dvd_z : (p : ℤ) ∣ (detH_c H hu hcop - (G.2.1.val : ℤ)) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) hS_dvd
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_z
        push_cast at h0
        exact sub_eq_zero.mp h0
      rw [hu_p, hc_p]
      exact hGlines p hp
  have hpart : ((cor32RootSet U V H S line In1 In2 In3).card : ℝ) =
      ∑ G ∈ kernelLineClasses S H line,
        ((rootBoxSet U V H S (G.1.val : ℤ) (G.2.1.val : ℤ) (G.2.2.1.val : ℤ) (G.2.2.2.val : ℤ) In1 In2 In3).card : ℝ) := by
    have hnat : (cor32RootSet U V H S line In1 In2 In3).card =
        ∑ G ∈ kernelLineClasses S H line,
          ((cor32RootSet U V H S line In1 In2 In3).filter (fun uv => classOf uv = G)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    rw [hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun G hG => by rw [hfiber_eq G hG])
  -- Step 2: Feed derived `hcard` and `hroot` into `RootCountAndLineEquidist.cor32_line_equidist_assembly`!
  set M_vol : ℝ := U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) / (Real.pi ^ 2 / 6)
  have hSL2_eq : ∏ p ∈ S.primeFactors, ((p * (p ^ 2 - 1) : ℕ) : ℝ) = sl2CardReal S := by
    rw [sl2CardReal_eq_prod hS_sqf]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp1 : 1 ≤ p ^ 2 := by
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      nlinarith
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
  have hSL2_pos : 0 < ∏ p ∈ S.primeFactors, ((p * (p ^ 2 - 1) : ℕ) : ℝ) := by
    rw [hSL2_eq]; exact sl2CardReal_pos hS_sqf
  have hroot : ∀ G ∈ kernelLineClasses S H line,
      |((rootBoxSet U V H S (G.1.val : ℤ) (G.2.1.val : ℤ) (G.2.2.1.val : ℤ) (G.2.2.2.val : ℤ) In1 In2 In3).card : ℝ) -
          M_vol / (∏ p ∈ S.primeFactors, ((p * (p ^ 2 - 1) : ℕ) : ℝ))| ≤
        C * U * V * (S : ℝ) ^ 2 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) := by
    intro G hG
    have hdetG : (((G.1.val : ℤ) * (G.2.2.2.val : ℤ) - (G.2.1.val : ℤ) * (G.2.2.1.val : ℤ) : ℤ) : ZMod S) = (H : ZMod S) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      exact (Finset.mem_filter.mp hG).2.1
    have h1 := hlem31 (U := U) (V := V) (H := H) (S := S)
      (u₀ := (G.1.val : ℤ)) (c₀ := (G.2.1.val : ℤ)) (v₀ := (G.2.2.1.val : ℤ)) (d₀ := (G.2.2.2.val : ℤ))
      hU2 hV2 hH_ne hH_bd hS_sqf hSH hdetG ha1 hab1 hb1 ha2 hab2 hb2 ha3 hab3 hb3
      hIn1o hIn1c hIn2o hIn2c hIn3o hIn3c
    have hM_eq : M_vol / (∏ p ∈ S.primeFactors, ((p * (p ^ 2 - 1) : ℕ) : ℝ)) =
        U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) / ((Real.pi ^ 2 / 6) * sl2CardReal S) := by
      rw [hSL2_eq]
      dsimp only [M_vol]
      rw [div_div]
    rwa [hM_eq]
  have hcard : (kernelLineClasses S H line).card = ∏ p ∈ S.primeFactors, (p * (p - 1)) :=
    card_kernelLineClasses_eq hS_sqf hSH hline_nz
  have hasm := RootCountAndLineEquidist.cor32_line_equidist_assembly (kernelLineClasses S H line)
    (fun G => ((rootBoxSet U V H S (G.1.val : ℤ) (G.2.1.val : ℤ) (G.2.2.1.val : ℤ) (G.2.2.2.val : ℤ) In1 In2 In3).card : ℝ))
    hS_sqf (vol := M_vol) (U := U) (V := V) (τH := (H.natAbs.divisors.card : ℝ))
    (W := min U V) (C_err := C)
    (by nlinarith) (by positivity) (lt_min (by linarith) (by linarith)) (le_of_lt hC_pos)
    hcard hSL2_pos hroot
  rw [hpart]
  have hmain_eq : M_vol * ∏ p ∈ S.primeFactors, (1 / ((p : ℝ) + 1)) =
      U * V * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) /
        ((Real.pi ^ 2 / 6) * ∏ p ∈ S.primeFactors, ((p : ℝ) + 1)) := by
    dsimp only [M_vol]
    rw [Finset.prod_div_distrib, Finset.prod_const_one, div_mul_div_comm, mul_one]
  rwa [hmain_eq] at hasm

end Lemma31AndCor32Concrete

/-!
## Axiom audit
-/
#print axioms Lemma31AndCor32Concrete.sl2CardReal_eq_prod
#print axioms Lemma31AndCor32Concrete.card_prog_in_interval
#print axioms Lemma31AndCor32Concrete.fixedUFiber_block_card_eq
#print axioms Lemma31AndCor32Concrete.fixedUFiber_discrepancy
#print axioms Lemma31AndCor32Concrete.sum_moebius_coprime_inv_sq_approx
#print axioms Lemma31AndCor32Concrete.sum_wS_in_prog_box
#print axioms Lemma31AndCor32Concrete.lemma31_case1_concrete
#print axioms Lemma31AndCor32Concrete.swap_shear_root_equiv
#print axioms Lemma31AndCor32Concrete.card_boundary_fiber_le
#print axioms Lemma31AndCor32Concrete.card_shifted_torus_grid_approx
#print axioms Lemma31AndCor32Concrete.lemma31_case2_concrete
#print axioms Lemma31AndCor32Concrete.lemma31_concrete
#print axioms Lemma31AndCor32Concrete.card_kernelLineClasses_eq
#print axioms Lemma31AndCor32Concrete.cor32_concrete




