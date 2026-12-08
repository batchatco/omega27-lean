import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Reflected Return-Moment History Identity (4.137) and Memory-Return Phase Charging

This module proves finite identities for the reflected walk in Proposition 4.4 of
`paper/main.tex`. They use the auxiliary memory rules of Lü–Wang–Wu v2,
(4.122), (4.137), and (4.146).

1. **Exact history identities for (4.137) at arbitrary walk length:**
   - `lineSum_empty_eq_history`: For an unlisted prime (`A_p = ∅`), averaging over
     `ℓ ∈ P¹(F_p)` telescopes `∏_j (1 - η'_j 1_{ℓ = [z_j]_p})` into `(p + 1) b'_p` plus
     the exact sum over append/remove pairs `0 ≤ a < c ≤ 2R` with retention product
     `∏_{a < j < c} (1 - η'_j 1_{[z_j]_p = [z_a]_p})`.
   - `lineSum_nonempty_of_not_const` and `lineSum_nonempty_eq_history`: For a listed prime
     (`A_p ≠ ∅`), the line sum vanishes unless `[z_j]_p` is constant across all `j ∈ A_p`
     (including across absences where the prime leaves the list and later re-enters), and
     otherwise factors into the exact prefix expansion (`j < min A_p`), the internal
     memory-retention product across all gap steps (`min A_p < j < max A_p, j ∉ A_p`),
     and the suffix expansion (`j > max A_p`).
   - `theta_retention_cancel`: Cancellation of the auxiliary Schur parameter `ϑ` in (4.122)
     across append, internal retention, and removal/re-entry steps.

2. **Reflected-to-memory operator weight equivalence (LWW p. 48 and p. 54):**
   - `theta_append_cancel`, `theta_remove_cancel`, `theta_retention_cancel`: Vertex-by-vertex
     cancellation of the Schur gauge `ϑ` in (4.122) across `G_j` appends, removals, and waits.
   - `reflected_unlisted_eq_auxHistory` and `reflected_listed_eq_auxHistory`: Equate the
     reflected walk's per-prime line average `((V_i)⁻¹)^(κ + 1) * lineSum z η A_p` directly
     to `(p + 1) b'_p` times the sum of LWW p. 48 auxiliary `G_j`/`O_j` transition weights,
     proving that `κ + 1` list runs decompose into ONE `ν_i(p)` selection (at the initial entry
     or an earlier `G_h`) and `κ` phase-free `(V_i)⁻¹` memory-to-list transfers.

3. **Operational walk-memory trace, (4.146) Fourier factorization, and edge 2 → edge 7 bridge:**
   - `tokensSound_init`, `tokensSound_mem_step`, `tokensSound_edge_step`: Prove by step-wise
     induction that every token in a list or in memory carries its original selection index
     `origin ∈ active` and satisfies `tok.prime = val tok.origin`.
   - `fourier_equality_phase_factorization` and `card_modified_walk_edges_le_twice_rank`:
     Formalize the (4.146) character factorization across selection indices and the `2κ` bound
     on modified edge operators `WalkSite.edge j`.
   - `edge_two_to_seven_reflected_weight_and_phase` and
     `edge_two_to_seven_phase_charged_only_at_two`: Prove directly from the LWW p. 48 operator
     weights and trace invariants that when a prime is freshly selected at edge 2, stored in
     memory across vertices 4..7, and returned to a list at edge 7 (`A_p = {3, 8}`, `κ = 1`),
     its Fourier phase multiplier is charged exclusively at edge 2 (`ν(p) * φ(p)`) while edge 7
     receives only the unmodified memory-transfer weight `(V_i)⁻¹ * 1` (multiplier `1`).

4. **Joint line average and append order.** `fixedTrace_lineAverage_eq_histories` computes
   each run count from the supplied vertex lists and uses the paper's formulas for
   the prime weights. `orderedAppend_average` cancels the factorial for distinct appends.
   `weighted_sum_appendPhaseAverage` and `norm_appendPhaseAverage_le_one` handle phases
   on ordered tuples with repeated coordinates, given a symmetric continuation.

5. **Operator matrix-element bridge.** `globalDistinctMatrixElement` defines the actual
   multi-prime distinct-selection matrix element `⟨b, G_0 O_0 G_1 ⋯ O_{m-1} G_m b⟩_distinct`
   from Lü–Wang–Wu's Subsection 4.6 transition rules on `(mem, used)` with empty endpoint
   memories, subset removals, ordered-tuple appends with `(l!)⁻¹` weights, departing deposits,
   pre-existing memory returns (forbidding same-step deposit-and-return), and `ϑ^{hs + ht}`
   factors. `globalDistinctMatrixElement_eq_prod_traceAuxWeight`,
   `fixedTrace_lineAverage_eq_distinctMatrixElement`, and
   `reflectedReturnMoment_eq_distinctMatrixElement` prove that it equals the product of
   compatible history weights and hence recovers the reflected return moment after multiplying
   by `∏_p b'_p`.
-/

namespace Goldbach.ReturnMomentHistory

open scoped BigOperators

/-! ## Section 1: Minimum/Maximum Telescoping on Finite Linear Orders -/

/-- Expanding `∏_{j ∈ s} (1 - y j)` by the least index `a ∈ s` where `y a` is chosen. -/
theorem prod_one_sub_min {α R : Type*} [LinearOrder α] [CommRing R]
    (s : Finset α) (y : α → R) :
    ∏ j ∈ s, (1 - y j) = 1 - ∑ a ∈ s, y a * ∏ j ∈ s with a < j, (1 - y j) := by
  suffices h : ∀ n : ℕ, ∀ t : Finset α, t.card = n →
      ∏ j ∈ t, (1 - y j) = 1 - ∑ a ∈ t, y a * ∏ j ∈ t with a < j, (1 - y j) from
    h s.card s rfl
  intro n
  induction n with
  | zero =>
      intro t ht
      rw [Finset.card_eq_zero.mp ht]
      simp
  | succ n ih =>
      intro t ht
      have hne : t.Nonempty := Finset.card_pos.mp (by omega)
      let m := t.min' hne
      have hm : m ∈ t := Finset.min'_mem t hne
      let t' := t.erase m
      have ht' : t'.card = n := by
        rw [Finset.card_erase_of_mem hm, ht]
        omega
      have hfilter_m : Finset.filter (fun j => m < j) t = t' := by
        ext j
        simp only [t', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hjt, hmj⟩
          exact ⟨ne_of_gt hmj, hjt⟩
        · rintro ⟨hjm, hjt⟩
          exact ⟨hjt, lt_of_le_of_ne (Finset.min'_le t j hjt) hjm.symm⟩
      have hfilter_gt : ∀ a ∈ t',
          Finset.filter (fun j => a < j) t = Finset.filter (fun j => a < j) t' := by
        intro a ha
        have ham : m < a := lt_of_le_of_ne
          (Finset.min'_le t a (Finset.mem_of_mem_erase ha))
          (Finset.ne_of_mem_erase ha).symm
        ext j
        simp only [t', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hjt, haj⟩
          exact ⟨⟨ne_of_gt (lt_trans ham haj), hjt⟩, haj⟩
        · rintro ⟨⟨_, hjt⟩, haj⟩
          exact ⟨hjt, haj⟩
      have hprod : ∏ j ∈ t, (1 - y j) = (1 - y m) * ∏ j ∈ t', (1 - y j) :=
        (Finset.mul_prod_erase t (fun j => 1 - y j) hm).symm
      have hsum : ∑ a ∈ t, y a * ∏ j ∈ t with a < j, (1 - y j) =
          y m * ∏ j ∈ t', (1 - y j) +
            ∑ a ∈ t', y a * ∏ j ∈ t' with a < j, (1 - y j) := by
        rw [← Finset.add_sum_erase t _ hm, hfilter_m]
        congr 1
        apply Finset.sum_congr rfl
        intro a ha
        rw [hfilter_gt a ha]
      rw [hprod, hsum]
      generalize hP : (∏ j ∈ t', (1 - y j)) = P
      have hih := ih t' ht'
      rw [hP] at hih
      calc
        (1 - y m) * P = P - y m * P := by ring
        _ = (1 - ∑ a ∈ t', y a * ∏ j ∈ t' with a < j, (1 - y j)) - y m * P := by rw [hih]
        _ = 1 - (y m * P + ∑ a ∈ t', y a * ∏ j ∈ t' with a < j, (1 - y j)) := by ring

/-- Expanding `∏_{j ∈ s} (1 - y j)` by the greatest index `c ∈ s` where `y c` is chosen. -/
theorem prod_one_sub_max {α R : Type*} [LinearOrder α] [CommRing R]
    (s : Finset α) (y : α → R) :
    ∏ j ∈ s, (1 - y j) = 1 - ∑ c ∈ s, y c * ∏ j ∈ s with j < c, (1 - y j) := by
  suffices h : ∀ n : ℕ, ∀ t : Finset α, t.card = n →
      ∏ j ∈ t, (1 - y j) = 1 - ∑ c ∈ t, y c * ∏ j ∈ t with j < c, (1 - y j) from
    h s.card s rfl
  intro n
  induction n with
  | zero =>
      intro t ht
      rw [Finset.card_eq_zero.mp ht]
      simp
  | succ n ih =>
      intro t ht
      have hne : t.Nonempty := Finset.card_pos.mp (by omega)
      let m := t.max' hne
      have hm : m ∈ t := Finset.max'_mem t hne
      let t' := t.erase m
      have ht' : t'.card = n := by
        rw [Finset.card_erase_of_mem hm, ht]
        omega
      have hfilter_m : Finset.filter (fun j => j < m) t = t' := by
        ext j
        simp only [t', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hjt, hjm⟩
          exact ⟨ne_of_lt hjm, hjt⟩
        · rintro ⟨hjm, hjt⟩
          exact ⟨hjt, lt_of_le_of_ne (Finset.le_max' t j hjt) hjm⟩
      have hfilter_lt : ∀ c ∈ t',
          Finset.filter (fun j => j < c) t = Finset.filter (fun j => j < c) t' := by
        intro c hc
        have hcm : c < m := lt_of_le_of_ne
          (Finset.le_max' t c (Finset.mem_of_mem_erase hc))
          (Finset.ne_of_mem_erase hc)
        ext j
        simp only [t', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hjt, hjc⟩
          exact ⟨⟨ne_of_lt (lt_trans hjc hcm), hjt⟩, hjc⟩
        · rintro ⟨⟨_, hjt⟩, hjc⟩
          exact ⟨hjt, hjc⟩
      have hprod : ∏ j ∈ t, (1 - y j) = (1 - y m) * ∏ j ∈ t', (1 - y j) :=
        (Finset.mul_prod_erase t (fun j => 1 - y j) hm).symm
      have hsum : ∑ c ∈ t, y c * ∏ j ∈ t with j < c, (1 - y j) =
          y m * ∏ j ∈ t', (1 - y j) +
            ∑ c ∈ t', y c * ∏ j ∈ t' with j < c, (1 - y j) := by
        rw [← Finset.add_sum_erase t _ hm, hfilter_m]
        congr 1
        apply Finset.sum_congr rfl
        intro c hc
        rw [hfilter_lt c hc]
      rw [hprod, hsum]
      generalize hP : (∏ j ∈ t', (1 - y j)) = P
      have hih := ih t' ht'
      rw [hP] at hih
      calc
        (1 - y m) * P = P - y m * P := by ring
        _ = (1 - ∑ c ∈ t', y c * ∏ j ∈ t' with j < c, (1 - y j)) - y m * P := by rw [hih]
        _ = 1 - (y m * P + ∑ c ∈ t', y c * ∏ j ∈ t' with j < c, (1 - y j)) := by ring

/-- Grouping `∏_{j ∈ s} (1 - y j)` by least and greatest selected indices `a < c`. -/
theorem prod_one_sub_first_last {α R : Type*} [LinearOrder α] [CommRing R]
    (s : Finset α) (y : α → R) :
    ∏ j ∈ s, (1 - y j) =
      1 - ∑ a ∈ s, y a +
        ∑ a ∈ s, ∑ c ∈ s with a < c,
          y a * y c * ∏ j ∈ s with a < j ∧ j < c, (1 - y j) := by
  rw [prod_one_sub_min s y]
  have hinner : ∀ a ∈ s,
      y a * (∏ j ∈ s with a < j, (1 - y j)) =
        y a - ∑ c ∈ s with a < c,
          y a * y c * ∏ j ∈ s with a < j ∧ j < c, (1 - y j) := by
    intro a _
    rw [prod_one_sub_max (Finset.filter (fun j => a < j) s) y]
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.filter_filter, mul_assoc]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
  ring

/-! ## Section 2: Exact History Identities for Lü–Wang–Wu (4.137) and (4.122) -/

/-- Ring-valued equality indicator on projective lines `P¹(F_p)`. -/
def lineInd {Line R : Type*} [DecidableEq Line] [Zero R] [One R] (a b : Line) : R :=
  if a = b then 1 else 0

/-- The integrand of the line average for one prime. -/
def lineWeightAt {Line R : Type*} [DecidableEq Line] [CommRing R] {n : ℕ}
    (z : Fin n → Line) (η : Fin n → R) (A : Finset (Fin n)) (ℓ : Line) : R :=
  (∏ j ∈ A, lineInd ℓ (z j)) * ∏ j ∈ Finset.univ \ A, (1 - η j * lineInd ℓ (z j))

/-- Unnormalized per-prime line sum from (4.137): multiplying by `(p + 1)⁻¹` gives (4.137). -/
def lineSum {Line R : Type*} [Fintype Line] [DecidableEq Line] [CommRing R]
    {n : ℕ} (z : Fin n → Line) (η : Fin n → R) (A : Finset (Fin n)) : R :=
  ∑ ℓ : Line, lineWeightAt z η A ℓ

/-- Exact history identity for an unlisted prime (`A_p = ∅`, Lü–Wang–Wu v2 bottom of p. 53). -/
theorem lineSum_empty_eq_history {Line R : Type*} [Fintype Line] [DecidableEq Line] [CommRing R]
    {n : ℕ} (z : Fin n → Line) (η : Fin n → R) :
    lineSum z η ∅ =
      ((Fintype.card Line : R) - ∑ a : Fin n, η a) +
        ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
          η a * η c * lineInd (z a) (z c) *
            ∏ j ∈ Finset.univ.filter (fun j => a < j ∧ j < c),
              (1 - η j * lineInd (z j) (z a)) := by
  unfold lineSum lineWeightAt
  simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
  have hexpand : ∀ ℓ : Line,
      (∏ j ∈ Finset.univ, (1 - η j * lineInd ℓ (z j))) =
        (1 - ∑ a : Fin n, η a * lineInd ℓ (z a)) +
          ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
            (η a * lineInd ℓ (z a)) * (η c * lineInd ℓ (z c)) *
              ∏ j ∈ Finset.univ.filter (fun j => a < j ∧ j < c),
                (1 - η j * lineInd ℓ (z j)) := by
    intro ℓ
    exact prod_one_sub_first_last (Finset.univ : Finset (Fin n))
      (fun j => η j * lineInd ℓ (z j))
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hconst1 : (∑ _ℓ : Line, (1 : R)) = (Fintype.card Line : R) := by simp
  have hsingle : (∑ ℓ : Line, ∑ a : Fin n, η a * lineInd ℓ (z a)) = ∑ a : Fin n, η a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_eq_single (z a)]
    · simp [lineInd]
    · intro ℓ hℓ
      simp [lineInd, hℓ]
  have hpair :
      (∑ ℓ : Line, ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
        (η a * lineInd ℓ (z a)) * (η c * lineInd ℓ (z c)) *
          ∏ j ∈ Finset.univ.filter (fun j => a < j ∧ j < c),
            (1 - η j * lineInd ℓ (z j))) =
        ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
          η a * η c * lineInd (z a) (z c) *
            ∏ j ∈ Finset.univ.filter (fun j => a < j ∧ j < c),
              (1 - η j * lineInd (z j) (z a)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Fintype.sum_eq_single (z a)]
    · have hprod_eq :
          (∏ j ∈ Finset.univ.filter (fun j => a < j ∧ j < c),
            (1 - η j * lineInd (z a) (z j))) =
          (∏ j ∈ Finset.univ.filter (fun j => a < j ∧ j < c),
            (1 - η j * lineInd (z j) (z a))) := by
        apply Finset.prod_congr rfl
        intro j _
        simp only [lineInd, eq_comm]
      rw [hprod_eq]
      simp only [lineInd, ↓reduceIte]
      ring
    · intro ℓ hℓ
      simp [lineInd, hℓ]
  rw [hconst1, hsingle, hpair]

/-- For `A_p ≠ ∅`, if the vertex lines `z j` are not all equal on `A_p`, `(4.137)` vanishes. -/
theorem lineSum_nonempty_of_not_const {Line R : Type*} [Fintype Line] [DecidableEq Line]
    [CommRing R] {n : ℕ} (z : Fin n → Line) (η : Fin n → R)
    (A : Finset (Fin n)) (hA : A.Nonempty)
    (hnot : ¬ ∀ j ∈ A, z j = z (A.min' hA)) :
    lineSum z η A = 0 := by
  unfold lineSum lineWeightAt
  apply Finset.sum_eq_zero
  intro ℓ _
  by_cases hℓ : ℓ = z (A.min' hA)
  · push Not at hnot
    obtain ⟨j, hjA, hjne⟩ := hnot
    have hzero : (∏ i ∈ A, (lineInd ℓ (z i) : R)) = 0 := by
      apply Finset.prod_eq_zero hjA
      rw [hℓ]
      exact if_neg hjne.symm
    rw [hzero, zero_mul]
  · have hzero : (∏ i ∈ A, (lineInd ℓ (z i) : R)) = 0 := by
      apply Finset.prod_eq_zero (Finset.min'_mem A hA)
      exact if_neg hℓ
    rw [hzero, zero_mul]

/-- Exact history identity for a listed prime (`A_p ≠ ∅`, Lü–Wang–Wu v2 p. 54):
factors into prefix choice (`j < min A_p`), mandatory memory retention across every
internal gap (`min A_p < j < max A_p, j ∉ A_p`), and suffix choice (`j > max A_p`). -/
theorem lineSum_nonempty_eq_history {Line R : Type*} [Fintype Line] [DecidableEq Line]
    [CommRing R] {n : ℕ} (z : Fin n → Line) (η : Fin n → R)
    (A : Finset (Fin n)) (hA : A.Nonempty)
    (hconst : ∀ j ∈ A, z j = z (A.min' hA)) :
    let aMin := A.min' hA
    let cMax := A.max' hA
    let y := fun j : Fin n => η j * lineInd (z j) (z aMin)
    lineSum z η A =
      (1 - ∑ h ∈ Finset.univ.filter (fun j => j < aMin),
          y h * ∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < aMin), (1 - y j)) *
      (∏ j ∈ (Finset.univ \ A).filter (fun j => aMin < j ∧ j < cMax), (1 - y j)) *
      (1 - ∑ h ∈ Finset.univ.filter (fun j => cMax < j),
          y h * ∏ j ∈ Finset.univ.filter (fun j => cMax < j ∧ j < h), (1 - y j)) := by
  intro aMin cMax y
  unfold lineSum lineWeightAt
  rw [Fintype.sum_eq_single (z aMin)]
  · have hA1 : (∏ j ∈ A, (lineInd (z aMin) (z j) : R)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      dsimp only [aMin]
      rw [lineInd, if_pos (hconst j hj).symm]
    rw [hA1, one_mul]
    have hy_swap :
        (∏ j ∈ Finset.univ \ A, (1 - η j * lineInd (z aMin) (z j))) =
        (∏ j ∈ Finset.univ \ A, (1 - y j)) := by
      apply Finset.prod_congr rfl
      intro j _
      simp only [y, lineInd, eq_comm]
    rw [hy_swap]
    let pre := Finset.univ.filter (fun j : Fin n => j < aMin)
    let gaps := (Finset.univ \ A).filter (fun j : Fin n => aMin < j ∧ j < cMax)
    let suf := Finset.univ.filter (fun j : Fin n => cMax < j)
    have hdisj12 : Disjoint pre gaps := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [pre, gaps, Finset.mem_filter] at hj1 hj2
      exact lt_asymm hj1.2 hj2.2.1
    have hdisj13 : Disjoint pre suf := by
      rw [Finset.disjoint_left]
      intro j hj1 hj3
      simp only [pre, suf, Finset.mem_filter] at hj1 hj3
      have hle : aMin ≤ cMax := Finset.min'_le A cMax (Finset.max'_mem A hA)
      exact not_lt_of_ge (le_trans (le_of_lt hj1.2) hle) hj3.2
    have hdisj23 : Disjoint gaps suf := by
      rw [Finset.disjoint_left]
      intro j hj2 hj3
      simp only [gaps, suf, Finset.mem_filter] at hj2 hj3
      exact lt_asymm hj2.2.2 hj3.2
    have hunion : Finset.univ \ A = (pre ∪ gaps) ∪ suf := by
      ext j
      simp only [pre, gaps, suf, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_filter, true_and]
      constructor
      · intro hjnot
        rcases lt_trichotomy j aMin with hlt | rfl | hgt
        · exact Or.inl (Or.inl hlt)
        · exact (hjnot (Finset.min'_mem A hA)).elim
        · rcases lt_trichotomy j cMax with hlt2 | rfl | hgt2
          · exact Or.inl (Or.inr ⟨hjnot, hgt, hlt2⟩)
          · exact (hjnot (Finset.max'_mem A hA)).elim
          · exact Or.inr hgt2
      · rintro ((hlt | ⟨hjnot, _⟩) | hgt)
        · intro hjA
          exact not_lt_of_ge (Finset.min'_le A j hjA) hlt
        · exact hjnot
        · intro hjA
          exact not_lt_of_ge (Finset.le_max' A j hjA) hgt
    have hsplit : ∏ j ∈ Finset.univ \ A, (1 - y j) =
        (∏ j ∈ pre, (1 - y j)) * (∏ j ∈ gaps, (1 - y j)) * (∏ j ∈ suf, (1 - y j)) := by
      rw [hunion, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.prod_union hdisj12]
    rw [hsplit]
    congr 1
    · congr 1
      rw [prod_one_sub_min pre y]
      congr 1
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.filter_filter]
      congr 2
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
    · rw [prod_one_sub_max suf y]
      congr 1
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.filter_filter]
  · intro ℓ hℓ
    have hzero : (∏ j ∈ A, (lineInd ℓ (z j) : R)) = 0 := by
      apply Finset.prod_eq_zero (Finset.min'_mem A hA)
      exact if_neg hℓ
    rw [hzero, zero_mul]

/-- Append `ϑ`-cancellation in (4.122): a pair `(p, [z_j]_p)` appended by `G_j` carries
`-η_j * V_i * ν_p / ϑ` at `G_j` and outgoing `ϑ` in `O_j`, giving `-η_j * V_i * ν_p`. -/
theorem theta_append_cancel {R : Type*} [CommRing R] (ϑ : Rˣ) (η_j Vi ν_p : R) :
    (-η_j * Vi * ν_p * ((ϑ⁻¹ : Rˣ) : R)) * (ϑ : R) = -η_j * Vi * ν_p := by
  have hunit : ((ϑ⁻¹ : Rˣ) : R) * (ϑ : R) = 1 := Units.inv_mul ϑ
  calc
    (-η_j * Vi * ν_p * ((ϑ⁻¹ : Rˣ) : R)) * (ϑ : R)
        = (-η_j * Vi * ν_p) * (((ϑ⁻¹ : Rˣ) : R) * (ϑ : R)) := by ring
    _ = -η_j * Vi * ν_p := by rw [hunit, mul_one]

/-- Removal `ϑ`-cancellation in (4.122): a stored pair `(p, ℓ)` with `z_j = ℓ` removed by `G_j`
carries incoming `ϑ` from `O_{j-1}` and `-η_j / ϑ` at `G_j`, giving `-η_j`. -/
theorem theta_remove_cancel {R : Type*} [CommRing R] (ϑ : Rˣ) (η_j : R) :
    (ϑ : R) * (-η_j * ((ϑ⁻¹ : Rˣ) : R)) = -η_j := by
  have hunit : (ϑ : R) * ((ϑ⁻¹ : Rˣ) : R) = 1 := Units.mul_inv ϑ
  calc
    (ϑ : R) * (-η_j * ((ϑ⁻¹ : Rˣ) : R))
        = -η_j * ((ϑ : R) * ((ϑ⁻¹ : Rˣ) : R)) := by ring
    _ = -η_j := by rw [hunit, mul_one]

/-- Wait-step `ϑ`-cancellation in (4.122): at any internal vertex `j`, a stored pair `(p, ℓ)`
receives `ϑ` at the incoming edge, `q_j / ϑ²` at `G_j`, and `ϑ` at the outgoing edge when
`z j = ℓ` (and `1` when `z j ≠ ℓ`), reproducing `1 - η j * lineInd (z j) ℓ` identically. -/
theorem theta_retention_cancel {Line R : Type*} [DecidableEq Line] [CommRing R]
    (ϑ : Rˣ) (η_j : R) (z_j ℓ : Line) :
    (if z_j = ℓ then (ϑ : R) else 1) *
      (if z_j = ℓ then (1 - η_j) * ((ϑ⁻¹ : Rˣ) : R) ^ 2 else 1) *
      (if z_j = ℓ then (ϑ : R) else 1) =
    1 - η_j * lineInd z_j ℓ := by
  by_cases h : z_j = ℓ
  · subst h
    simp only [lineInd, ↓reduceIte, mul_one]
    have hunit : (ϑ : R) * ((ϑ⁻¹ : Rˣ) : R) = 1 := Units.mul_inv ϑ
    calc
      (ϑ : R) * ((1 - η_j) * ((ϑ⁻¹ : Rˣ) : R) ^ 2) * (ϑ : R)
          = (1 - η_j) * ((ϑ : R) * ((ϑ⁻¹ : Rˣ) : R)) * ((ϑ : R) * ((ϑ⁻¹ : Rˣ) : R)) := by ring
      _ = 1 - η_j := by rw [hunit, mul_one, mul_one]
  · simp [lineInd, h]

/-- No selection, or one ordered append and removal, for a never-listed prime. -/
def unlistedAuxWeight {Line R : Type*} [DecidableEq Line] [CommRing R]
    {n : ℕ} (z : Fin n → Line) (η : Fin n → R) (Vi νp : R) (ϑ : Rˣ) : R :=
  1 + ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
    ((-η a * Vi * νp * ((ϑ⁻¹ : Rˣ) : R)) * (ϑ : R)) *
      (∏ j ∈ Finset.univ.filter (fun j => a < j ∧ j < c),
        (1 - η j * lineInd (z j) (z a))) *
      ((ϑ : R) * (-η c * ((ϑ⁻¹ : Rˣ) : R)) * lineInd (z a) (z c))

/-- The auxiliary prefix, internal memory gaps, and suffix for one listed prime.
The first and last appearances specify the common projective line. -/
def listedAuxWeight {Line R : Type*} [DecidableEq Line] [CommRing R]
    {n : ℕ} (z : Fin n → Line) (η : Fin n → R) (A : Finset (Fin n))
    (aMin cMax : Fin n) (νp : R) (Vi ϑ : Rˣ) (returns : ℕ) : R :=
  let ℓ := z aMin
  (νp + ∑ h ∈ Finset.univ.filter (fun j => j < aMin),
    ((-η h * (Vi : R) * νp * ((ϑ⁻¹ : Rˣ) : R)) * (ϑ : R)) * lineInd (z h) ℓ *
      (∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < aMin),
        (1 - η j * lineInd (z j) ℓ)) *
      ((Vi⁻¹ : Rˣ) : R)) *
  ((((Vi⁻¹ : Rˣ) : R) ^ returns) *
    ∏ j ∈ (Finset.univ \ A).filter (fun j => aMin < j ∧ j < cMax),
      (1 - η j * lineInd (z j) ℓ)) *
  (1 + ∑ h ∈ Finset.univ.filter (fun j => cMax < j),
    (∏ j ∈ Finset.univ.filter (fun j => cMax < j ∧ j < h),
      (1 - η j * lineInd (z j) ℓ)) *
    ((ϑ : R) * (-η h * ((ϑ⁻¹ : Rˣ) : R)) * lineInd (z h) ℓ))

/-- Reflected-to-memory operator equivalence for an unlisted prime (`A_p = ∅`, LWW p. 54):
under `(p + 1) b'_p = (p + 1) - ∑_j η_j` (4.119) and `((p + 1) b'_p) (V_i ν_p) = 1` (4.120),
multiplying `(p + 1) b'_p` by the exact LWW p. 48 auxiliary `G_a`/`G_c` append-retain-remove
sum reproduces `lineSum z η ∅`. -/
theorem reflected_unlisted_eq_auxHistory {Line R : Type*} [Fintype Line] [DecidableEq Line]
    [CommRing R] {n : ℕ} (z : Fin n → Line) (η : Fin n → R)
    (bp' Vi νp : R) (ϑ : Rˣ)
    (hbp : (Fintype.card Line : R) * bp' = (Fintype.card Line : R) - ∑ a : Fin n, η a)
    (hnorm : ((Fintype.card Line : R) * bp') * (Vi * νp) = 1) :
    ((Fintype.card Line : R) * bp') * unlistedAuxWeight z η Vi νp ϑ =
    lineSum z η ∅ := by
  unfold unlistedAuxWeight
  simp_rw [theta_append_cancel, theta_remove_cancel]
  have hsum_eq :
      (∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
        (-η a * Vi * νp) *
          (∏ j ∈ Finset.univ.filter (fun j => a < j ∧ j < c),
            (1 - η j * lineInd (z j) (z a))) *
          (-η c * lineInd (z a) (z c))) =
      (Vi * νp) *
        ∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
          η a * η c * lineInd (z a) (z c) *
            ∏ j ∈ Finset.univ.filter (fun j => a < j ∧ j < c),
              (1 - η j * lineInd (z j) (z a)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hsum_eq, lineSum_empty_eq_history]
  generalize hS :
    (∑ a : Fin n, ∑ c ∈ Finset.univ.filter (fun c => a < c),
      η a * η c * lineInd (z a) (z c) *
        ∏ j ∈ Finset.univ.filter (fun j => a < j ∧ j < c),
          (1 - η j * lineInd (z j) (z a))) = S
  calc
    (Fintype.card Line : R) * bp' * (1 + Vi * νp * S)
        = (Fintype.card Line : R) * bp' +
            (((Fintype.card Line : R) * bp') * (Vi * νp)) * S := by ring
    _ = ((Fintype.card Line : R) - ∑ a : Fin n, η a) + S := by rw [hnorm, one_mul, hbp]

/-- Reflected-to-memory operator equivalence for a listed prime (`A_p ≠ ∅` with `κ + 1` maximal
consecutive runs, i.e., `κ` memory re-entries, LWW p. 54 lines 320–356):
The reflected walk's per-prime factor `((V_i)⁻¹)^(κ + 1) * lineSum z η A` equals `(p + 1) b'_p`
times the exact LWW p. 48 auxiliary memory history sum:
- ONE `ν_p` selection factor (either fresh list entry at `min A` or an earlier `G_h` append
  transferred to the list via `(V_i)⁻¹`),
- `κ` memory-to-list re-entry factors `((V_i)⁻¹)^κ` across the internal gaps (carrying NO `ν_p`
  factor and NO new selection variable), and
- the suffix discard/removal sum after `max A`. -/
theorem reflected_listed_eq_auxHistory {Line R : Type*} [Fintype Line] [DecidableEq Line]
    [CommRing R] {n : ℕ} (z : Fin n → Line) (η : Fin n → R)
    (A : Finset (Fin n)) (hA : A.Nonempty)
    (hconst : ∀ j ∈ A, z j = z (A.min' hA))
    (bp' νp : R) (Vi ϑ : Rˣ) (κ : ℕ)
    (hnorm : ((Fintype.card Line : R) * bp') * ((Vi : R) * νp) = 1) :
    let aMin := A.min' hA
    let cMax := A.max' hA
    ((Fintype.card Line : R) * bp') * listedAuxWeight z η A aMin cMax νp Vi ϑ κ =
    (((Vi⁻¹ : Rˣ) : R) ^ (κ + 1)) * lineSum z η A := by
  intro aMin cMax
  unfold listedAuxWeight
  set ℓ := z aMin
  simp_rw [theta_append_cancel, theta_remove_cancel]
  have hVi : (Vi : R) * ((Vi⁻¹ : Rˣ) : R) = 1 := Units.mul_inv Vi
  have hnu : ((Fintype.card Line : R) * bp') * νp = ((Vi⁻¹ : Rˣ) : R) := by
    calc
      ((Fintype.card Line : R) * bp') * νp
          = ((Fintype.card Line : R) * bp') * νp * ((Vi : R) * ((Vi⁻¹ : Rˣ) : R)) := by
              rw [hVi, mul_one]
      _ = (((Fintype.card Line : R) * bp') * ((Vi : R) * νp)) * ((Vi⁻¹ : Rˣ) : R) := by ring
      _ = ((Vi⁻¹ : Rˣ) : R) := by rw [hnorm, one_mul]
  let y := fun j : Fin n => η j * lineInd (z j) ℓ
  have hpre :
      (νp + ∑ h ∈ Finset.univ.filter (fun j => j < aMin),
          (-η h * (Vi : R) * νp) * lineInd (z h) ℓ *
            (∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < aMin), (1 - y j)) *
            ((Vi⁻¹ : Rˣ) : R)) =
      (1 - ∑ h ∈ Finset.univ.filter (fun j => j < aMin),
          y h * ∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < aMin), (1 - y j)) * νp := by
    have hterm : ∀ h ∈ Finset.univ.filter (fun j => j < aMin),
        (-η h * (Vi : R) * νp) * lineInd (z h) ℓ *
            (∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < aMin), (1 - y j)) *
            ((Vi⁻¹ : Rˣ) : R) =
        -(y h * ∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < aMin), (1 - y j)) * νp := by
      intro h _
      calc
        (-η h * (Vi : R) * νp) * lineInd (z h) ℓ *
            (∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < aMin), (1 - y j)) *
            ((Vi⁻¹ : Rˣ) : R)
            = -(η h * lineInd (z h) ℓ *
                (∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < aMin), (1 - y j))) *
                νp * ((Vi : R) * ((Vi⁻¹ : Rˣ) : R)) := by ring
        _ = -(y h * ∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < aMin), (1 - y j)) * νp := by
              rw [hVi, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_neg_distrib]
    ring
  have hsuf :
      (1 + ∑ h ∈ Finset.univ.filter (fun j => cMax < j),
          (∏ j ∈ Finset.univ.filter (fun j => cMax < j ∧ j < h), (1 - y j)) *
          (-η h * lineInd (z h) ℓ)) =
      (1 - ∑ h ∈ Finset.univ.filter (fun j => cMax < j),
          y h * ∏ j ∈ Finset.univ.filter (fun j => cMax < j ∧ j < h), (1 - y j)) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    simp only [y]
    ring
  change ((Fintype.card Line : R) * bp') *
      ((νp + ∑ h ∈ Finset.univ.filter (fun j => j < aMin),
          (-η h * (Vi : R) * νp) * lineInd (z h) ℓ *
            (∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < aMin), (1 - y j)) *
            ((Vi⁻¹ : Rˣ) : R)) *
       ((((Vi⁻¹ : Rˣ) : R) ^ κ) *
          ∏ j ∈ (Finset.univ \ A).filter (fun j => aMin < j ∧ j < cMax), (1 - y j)) *
       (1 + ∑ h ∈ Finset.univ.filter (fun j => cMax < j),
          (∏ j ∈ Finset.univ.filter (fun j => cMax < j ∧ j < h), (1 - y j)) *
          (-η h * lineInd (z h) ℓ))) =
    (((Vi⁻¹ : Rˣ) : R) ^ (κ + 1)) * lineSum z η A
  rw [hpre, hsuf]
  have hline := lineSum_nonempty_eq_history z η A hA hconst
  dsimp only at hline
  rw [hline]
  generalize
    (1 - ∑ h ∈ Finset.univ.filter (fun j => j < aMin),
        y h * ∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < aMin), (1 - y j)) = P_pre,
    (∏ j ∈ (Finset.univ \ A).filter (fun j => aMin < j ∧ j < cMax), (1 - y j)) = P_gap,
    (1 - ∑ h ∈ Finset.univ.filter (fun j => cMax < j),
        y h * ∏ j ∈ Finset.univ.filter (fun j => cMax < j ∧ j < h), (1 - y j)) = P_suf
  calc
    (Fintype.card Line : R) * bp' * (P_pre * νp * (((Vi⁻¹ : Rˣ) : R) ^ κ * P_gap) * P_suf)
        = (((Fintype.card Line : R) * bp') * νp) * (((Vi⁻¹ : Rˣ) : R) ^ κ) *
            (P_pre * P_gap * P_suf) := by ring
    _ = ((Vi⁻¹ : Rˣ) : R) * (((Vi⁻¹ : Rˣ) : R) ^ κ) * (P_pre * P_gap * P_suf) := by rw [hnu]
    _ = (((Vi⁻¹ : Rˣ) : R) ^ (κ + 1)) * (P_pre * P_gap * P_suf) := by rw [pow_succ']

/-! ## Section 3: Walk-Memory Execution Trace and Origin-Only Fourier Phase Charging -/

/-- Operator sites in the auxiliary product `G_0 O_0 G_1 ⋯ O_{m-1} G_m` (`m = 2R`). -/
inductive WalkSite (m : ℕ) where
  | init : WalkSite m
  | mem : Fin (m + 1) → WalkSite m
  | edge : Fin m → WalkSite m
  deriving DecidableEq

/-- A prime token carried in a list or in memory, tagged with the index `origin` where
that prime was originally selected. -/
structure TaggedPrime (Index Prime : Type*) where
  origin : Index
  prime : Prime
  deriving DecidableEq

/-- Incoming choice for a band at edge `O_j`: either a fresh prime selection at `O_j`
(`i ∉ I`, creating selection index `idx`), or a prime transferred out of memory (`i ∈ I`,
introducing no new selection index). -/
inductive EdgeInput (Index Prime : Type*) where
  | fresh (idx : Index) (prime : Prime) : EdgeInput Index Prime
  | fromMemory (tok : TaggedPrime Index Prime) : EdgeInput Index Prime
  deriving DecidableEq

/-- Extract the resulting list token from an `EdgeInput`. -/
def EdgeInput.toToken {Index Prime : Type*} : EdgeInput Index Prime → TaggedPrime Index Prime
  | .fresh idx p => ⟨idx, p⟩
  | .fromMemory tok => tok

/-- Active selection index contributed by a single `EdgeInput` (`∅` on memory returns). -/
def EdgeInput.activeSet {Index Prime : Type*} [DecidableEq Index] :
    EdgeInput Index Prime → Finset Index
  | .fresh idx _ => {idx}
  | .fromMemory _ => ∅

/-- Soundness invariant for a collection of tagged tokens (list + memory) at any step
of a walk: every token's `origin` belongs to `active` and its `prime` equals `val origin`. -/
def TokensSound {Index Prime : Type*} (active : Finset Index) (val : Index → Prime)
    (tokens : List (TaggedPrime Index Prime)) : Prop :=
  ∀ tok ∈ tokens, tok.origin ∈ active ∧ tok.prime = val tok.origin

/-- Initial list selection at `WalkSite.init` establishes `TokensSound`. -/
theorem tokensSound_init {Index Prime : Type*} [DecidableEq Index]
    (val : Index → Prime) (initIndices : List Index) :
    TokensSound initIndices.toFinset val
      (initIndices.map fun idx => ⟨idx, val idx⟩) := by
  intro tok htok
  rcases List.mem_map.mp htok with ⟨idx, hidx, rfl⟩
  exact ⟨List.mem_toFinset.mpr hidx, rfl⟩

/-- Memory operator `G_j` (removing a sublist `kept ⊆ memBefore` and appending fresh
selections `appIndices`) preserves `TokensSound`. -/
theorem tokensSound_mem_step {Index Prime : Type*} [DecidableEq Index]
    {active : Finset Index} {val : Index → Prime}
    {listTokens memBefore kept : List (TaggedPrime Index Prime)}
    (hlist : TokensSound active val listTokens)
    (hmem : TokensSound active val memBefore)
    (hkept : ∀ tok ∈ kept, tok ∈ memBefore)
    (appIndices : List Index) :
    let active' := active ∪ appIndices.toFinset
    let memAfter := kept ++ appIndices.map (fun idx => ⟨idx, val idx⟩)
    TokensSound active' val listTokens ∧ TokensSound active' val memAfter := by
  intro active' memAfter
  constructor
  · intro tok htok
    obtain ⟨horig, hval⟩ := hlist tok htok
    exact ⟨Finset.mem_union_left _ horig, hval⟩
  · intro tok htok
    rcases List.mem_append.mp htok with hk | happ
    · obtain ⟨horig, hval⟩ := hmem tok (hkept tok hk)
      exact ⟨Finset.mem_union_left _ horig, hval⟩
    · rcases List.mem_map.mp happ with ⟨idx, hidx, rfl⟩
      exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hidx), rfl⟩

/-- Edge operator `O_j` (retaining shared list tokens, depositing `deposited ⊆ listBefore`
into memory, and forming unshared list entries via `EdgeInput.fresh` or
`EdgeInput.fromMemory`) preserves `TokensSound`, and every returning memory token
automatically carries its original `val tok.origin`. -/
theorem tokensSound_edge_step {Index Prime : Type*} [DecidableEq Index]
    {active : Finset Index} {val : Index → Prime}
    {listBefore shared deposited memBefore memRem : List (TaggedPrime Index Prime)}
    (hlist : TokensSound active val listBefore)
    (hmem : TokensSound active val memBefore)
    (hshared : ∀ tok ∈ shared, tok ∈ listBefore)
    (hdep : ∀ tok ∈ deposited, tok ∈ listBefore)
    (hrem : ∀ tok ∈ memRem, tok ∈ memBefore)
    (inputs : List (EdgeInput Index Prime))
    (hinputs : ∀ inp ∈ inputs, match inp with
      | .fresh idx p => p = val idx
      | .fromMemory tok => tok ∈ memBefore) :
    let freshSet := inputs.foldr (fun inp acc => inp.activeSet ∪ acc) ∅
    let active' := active ∪ freshSet
    let listAfter := shared ++ inputs.map EdgeInput.toToken
    let memAfter := memRem ++ deposited
    TokensSound active' val listAfter ∧ TokensSound active' val memAfter := by
  intro freshSet active' listAfter memAfter
  have hmem_sub : ∀ (l : List (EdgeInput Index Prime)) (inp : EdgeInput Index Prime),
      inp ∈ l → inp.activeSet ⊆ l.foldr (fun x acc => x.activeSet ∪ acc) ∅ := by
    intro l inp hinp
    induction l with
    | nil => cases hinp
    | cons hd tl ih =>
        rcases List.mem_cons.mp hinp with rfl | htl
        · exact Finset.subset_union_left
        · exact Finset.Subset.trans (ih htl) Finset.subset_union_right
  constructor
  · intro tok htok
    rcases List.mem_append.mp htok with hsh | hin
    · obtain ⟨horig, hval⟩ := hlist tok (hshared tok hsh)
      exact ⟨Finset.mem_union_left _ horig, hval⟩
    · rcases List.mem_map.mp hin with ⟨inp, hinp, rfl⟩
      cases inp with
      | fresh idx p =>
          have hp : p = val idx := hinputs (.fresh idx p) hinp
          have hidx : idx ∈ freshSet :=
            hmem_sub inputs (.fresh idx p) hinp (Finset.mem_singleton_self idx)
          exact ⟨Finset.mem_union_right _ hidx, hp⟩
      | fromMemory mtok =>
          have hmtok : mtok ∈ memBefore := hinputs (.fromMemory mtok) hinp
          obtain ⟨horig, hval⟩ := hmem mtok hmtok
          exact ⟨Finset.mem_union_left _ horig, hval⟩
  · intro tok htok
    rcases List.mem_append.mp htok with hr | hd
    · obtain ⟨horig, hval⟩ := hmem tok (hrem tok hr)
      exact ⟨Finset.mem_union_left _ horig, hval⟩
    · obtain ⟨horig, hval⟩ := hlist tok (hdep tok hd)
      exact ⟨Finset.mem_union_left _ horig, hval⟩

/-- Local Fourier multiplier for a single `EdgeInput` at edge `j` under equality constraints
`constrained`: only `EdgeInput.fresh` can carry a phase or activity zero; `EdgeInput.fromMemory`
always has multiplier `1`! -/
def edgeInputPhase {Index Prime W : Type*} [DecidableEq Index] [CommMonoidWithZero W]
    (constrained : Finset Index) (phase : Index → Prime → W) :
    EdgeInput Index Prime → W
  | .fresh idx p => if idx ∈ constrained then phase idx p else 1
  | .fromMemory _ => 1

@[simp]
theorem edgeInputPhase_fromMemory {Index Prime W : Type*} [DecidableEq Index]
    [CommMonoidWithZero W] (constrained : Finset Index) (phase : Index → Prime → W)
    (tok : TaggedPrime Index Prime) :
    edgeInputPhase constrained phase (.fromMemory tok) = 1 := rfl

/-- Local multiplier on site `s : WalkSite m` matching Lü–Wang–Wu (4.146). -/
def walkSiteMultiplier {m : ℕ} {Index W : Type*} [DecidableEq Index] [CommMonoidWithZero W]
    (constrained active : Finset Index) (siteOf : Index → WalkSite m)
    (phase : Index → W) (s : WalkSite m) : W :=
  ∏ i ∈ constrained with siteOf i = s, if i ∈ active then phase i else 0

/-- Factoring the constrained Fourier phase product across all `2m + 2` sites of a length-`m`
reflected walk (`init`, `G_0 .. G_m`, and `O_0 .. O_{m-1}`), regardless of how primes travel
through memory or how the vertex-only position mask `O_ref` acts on positions. -/
theorem prod_walkSiteMultiplier_all_sites {m : ℕ} {Index Vertex W : Type*}
    [DecidableEq Index] [CommMonoidWithZero W]
    (constrained active : Finset Index) (siteOf : Index → WalkSite m)
    (phase : Index → W) (O_ref : Vertex → W) (z : Fin (m + 1) → Vertex) (geomWeight : W) :
    (∏ s ∈ constrained.image siteOf, walkSiteMultiplier constrained active siteOf phase s) *
        ((∏ j : Fin (m + 1), O_ref (z j)) * geomWeight) =
      (if constrained ⊆ active then ∏ i ∈ constrained, phase i else 0) *
        ((∏ j : Fin (m + 1), O_ref (z j)) * geomWeight) := by
  congr 1
  unfold walkSiteMultiplier
  rw [Finset.prod_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem siteOf hi)]
  by_cases h : constrained ⊆ active
  · rw [if_pos h]
    exact Finset.prod_congr rfl fun i hi => if_pos (h hi)
  · rw [if_neg h]
    obtain ⟨i, hi, hna⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hi (if_neg hna)

/-- Fourier equality-class phase factorization from LWW (4.146), p. 57:
for additive characters `ψ h (x + y) = ψ h x * ψ h y` (`1 ≤ h ≤ s`), the collision-class
exponential `∏_h ψ h (p_h - p₀)` factors into `(∏_h ψ h (-p₀))` at the root selection `a₀`
times `∏_h ψ h (p_h)` at the remaining selection indices `a_1, ..., a_s`. -/
theorem fourier_equality_phase_factorization {G W : Type*} [AddCommGroup G] [CommMonoid W]
    {s : ℕ} (ψ : Fin s → G → W)
    (hadd : ∀ h : Fin s, ∀ x y : G, ψ h (x + y) = ψ h x * ψ h y)
    (p₀ : G) (p : Fin s → G) :
    (∏ h : Fin s, ψ h (p h - p₀)) =
      (∏ h : Fin s, ψ h (-p₀)) * (∏ h : Fin s, ψ h (p h)) := by
  have hstep : ∀ h : Fin s, ψ h (p h - p₀) = ψ h (-p₀) * ψ h (p h) := by
    intro h
    rw [sub_eq_add_neg, hadd h (p h) (-p₀), mul_comm]
  simp_rw [hstep]
  exact Finset.prod_mul_distrib

/-- Bound on modified edge operators `WalkSite.edge j` under equality classes of total rank `κ`
(matching `ReturnMomentSelections.card_touched_edges_le_twice_rank` on `WalkSite m`). -/
theorem card_modified_walk_edges_le_twice_rank {m : ℕ} {Index : Type*} [DecidableEq Index]
    (classes : Finset (Finset Index)) (hsize : ∀ c ∈ classes, 2 ≤ c.card)
    (siteOf : Index → WalkSite m) :
    (((classes.biUnion id).image siteOf) ∩ (Finset.univ.image WalkSite.edge)).card ≤
      2 * ∑ c ∈ classes, (c.card - 1) := by
  calc
    _ ≤ ((classes.biUnion id).image siteOf).card :=
      Finset.card_le_card Finset.inter_subset_left
    _ ≤ (classes.biUnion id).card := Finset.card_image_le
    _ ≤ ∑ c ∈ classes, c.card := Finset.card_biUnion_le
    _ ≤ ∑ c ∈ classes, 2 * (c.card - 1) := by
      apply Finset.sum_le_sum
      intro c hc
      have := hsize c hc
      omega
    _ = _ := (Finset.mul_sum ..).symm

/-- Direct operator-weight proof for the `edge 2 → memory → edge 7` trajectory (`m ≥ 8`,
`A_p = {3, 8}`, `κ = 1` memory re-entry):
1. Summing all LWW p. 48 memory histories for `A_p = {3, 8}` (multiplied by `(p + 1) b'_p`)
   equals the reflected operator's two-run line average `((V_i)⁻¹)^2 * lineSum z η {3, 8}`.
2. On the history branch where the prime is freshly selected at `edge 2` (`z_2 → z_3`),
   stored in memory across `z_4 .. z_7`, and returned from memory to the list at `edge 7`
   (`z_7 → z_8`), summing over `p ∈ band` against any Fourier phase `φ p` from (4.146)
   places `ν p * φ p` at `edge 2` while `edge 7` receives the pure `(V_i)⁻¹ * 1` transfer
   weight with multiplier `1`. -/
theorem edge_two_to_seven_reflected_weight_and_phase {m : ℕ} (hm : 8 ≤ m)
    {Prime Line R : Type*} [Fintype Line] [DecidableEq Line] [CommRing R]
    (band : Finset Prime) (z : Prime → Fin (m + 1) → Line) (η : Fin (m + 1) → R)
    (bp' ν : Prime → R) (Vi ϑ : Rˣ) (φ : Prime → R)
    (hnorm : ∀ p ∈ band, ((Fintype.card Line : R) * bp' p) * ((Vi : R) * ν p) = 1) :
    let v₃ : Fin (m + 1) := ⟨3, by omega⟩
    let v₈ : Fin (m + 1) := ⟨8, by omega⟩
    let A : Finset (Fin (m + 1)) := {v₃, v₈}
    have hA : A.Nonempty := ⟨v₃, by simp [A]⟩
    (∀ p ∈ band, z p v₈ = z p v₃ →
      ((Fintype.card Line : R) * bp' p) *
        ((ν p + ∑ h ∈ Finset.univ.filter (fun j => j < A.min' hA),
            ((-η h * (Vi : R) * ν p * ((ϑ⁻¹ : Rˣ) : R)) * (ϑ : R)) *
              lineInd (z p h) (z p (A.min' hA)) *
              (∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < A.min' hA),
                (1 - η j * lineInd (z p j) (z p (A.min' hA)))) *
              ((Vi⁻¹ : Rˣ) : R)) *
         ((((Vi⁻¹ : Rˣ) : R) ^ 1) *
            ∏ j ∈ (Finset.univ \ A).filter (fun j => A.min' hA < j ∧ j < A.max' hA),
              (1 - η j * lineInd (z p j) (z p (A.min' hA)))) *
         (1 + ∑ h ∈ Finset.univ.filter (fun j => A.max' hA < j),
            (∏ j ∈ Finset.univ.filter (fun j => A.max' hA < j ∧ j < h),
              (1 - η j * lineInd (z p j) (z p (A.min' hA)))) *
            ((ϑ : R) * (-η h * ((ϑ⁻¹ : Rˣ) : R)) * lineInd (z p h) (z p (A.min' hA))))) =
      (((Vi⁻¹ : Rˣ) : R) ^ 2) * lineSum (z p) η A) ∧
    (∑ p ∈ band,
        φ p * (ν p *
          (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => v₃ < j ∧ j < v₈),
            (1 - η j * lineInd (z p j) (z p v₃))) *
          ((Vi⁻¹ : Rˣ) : R)) =
      ∑ p ∈ band,
        (ν p * φ p) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => v₃ < j ∧ j < v₈),
            (1 - η j * lineInd (z p j) (z p v₃))) *
          (((Vi⁻¹ : Rˣ) : R) * 1)) := by
  intro v₃ v₈ A hA
  constructor
  · intro p hp hz₈₃
    have hmin : A.min' hA = v₃ := by
      apply le_antisymm
      · exact Finset.min'_le A v₃ (by simp [A])
      · apply Finset.le_min'
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj8
        · exact le_rfl
        · rw [Finset.mem_singleton.mp hj8]
          exact Fin.mk_le_mk.mpr (by omega)
    have hconst : ∀ j ∈ A, z p j = z p (A.min' hA) := by
      intro j hj
      rw [hmin]
      rcases Finset.mem_insert.mp hj with rfl | hj8
      · rfl
      · rw [Finset.mem_singleton.mp hj8]
        exact hz₈₃
    exact reflected_listed_eq_auxHistory (z p) η A hA hconst (bp' p) (ν p) Vi ϑ 1 (hnorm p hp)
  · apply Finset.sum_congr rfl
    intro p _
    ring

/-- End-to-end Fourier orthogonality and unmodified-`O_7` recovery theorem:
Suppose an earlier selection chooses `r ∈ band` with weight `w₀ r`, while at `edge 2`
a prime `p ∈ band` is freshly selected with weight `ν p * K₂ p`, stored in memory across
`v₃ < j < v₈` with retention weight `ret p`, and returned from memory to the list at
`edge 7` with the **θ-independent** (unmodified!) operator kernel
`O₇_mem p := (V_i)⁻¹ * lineInd (z p v₃) (z p v₈) * K₇ p`.
If additive characters `ψ θ` satisfy Fourier orthogonality on `band`, then charging
`ψ θ (-val r)` at `r`'s site and `ψ θ (val p)` **solely at `edge 2`** while leaving
`edge 7`'s kernel `O₇_mem` completely unmodified (`θ`-free) recovers the exact
collision-constrained sum where both `K₂` and `K₇` are evaluated at the common prime `r`. -/
theorem unmodified_edge7_recovers_constrained_return_sum {m : ℕ} (hm : 8 ≤ m)
    {Prime Mode G Line R : Type*} [DecidableEq Prime] [AddCommGroup G]
    [DecidableEq Line] [CommRing R]
    (band : Finset Prime) (modes : Finset Mode) (μ : Mode → R)
    (val : Prime → G) (ψ : Mode → G → R)
    (hadd : ∀ θ ∈ modes, ∀ x y : G, ψ θ (x + y) = ψ θ x * ψ θ y)
    (horth : ∀ r ∈ band, ∀ p ∈ band,
      ∑ θ ∈ modes, μ θ * ψ θ (val p - val r) = if p = r then 1 else 0)
    (z : Prime → Fin (m + 1) → Line) (η : Fin (m + 1) → R) (Vi : Rˣ)
    (w₀ ν K₂ K₇ : Prime → R) :
    let v₃ : Fin (m + 1) := ⟨3, by omega⟩
    let v₈ : Fin (m + 1) := ⟨8, by omega⟩
    let ret := fun p : Prime =>
      ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => v₃ < j ∧ j < v₈),
        (1 - η j * lineInd (z p j) (z p v₃))
    let O₇_mem := fun p : Prime =>
      ((Vi⁻¹ : Rˣ) : R) * lineInd (z p v₃) (z p v₈) * K₇ p
    (∑ θ ∈ modes, μ θ *
      ∑ r ∈ band, ∑ p ∈ band,
        (w₀ r * ψ θ (-val r)) *
          (ν p * K₂ p * ψ θ (val p)) *
          ret p *
          O₇_mem p) =
    ∑ r ∈ band, w₀ r * (ν r * K₂ r) * ret r * O₇_mem r := by
  intro v₃ v₈ ret O₇_mem
  have hswap :
      (∑ θ ∈ modes, μ θ *
        ∑ r ∈ band, ∑ p ∈ band,
          (w₀ r * ψ θ (-val r)) * (ν p * K₂ p * ψ θ (val p)) * ret p * O₇_mem p) =
      ∑ r ∈ band, ∑ p ∈ band,
        (∑ θ ∈ modes, μ θ * ψ θ (val p - val r)) *
          (w₀ r * (ν p * K₂ p) * ret p * O₇_mem p) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro θ hθ
    have hψ : ψ θ (val p - val r) = ψ θ (-val r) * ψ θ (val p) := by
      rw [sub_eq_add_neg, hadd θ hθ (val p) (-val r), mul_comm]
    rw [hψ]
    ring
  rw [hswap]
  apply Finset.sum_congr rfl
  intro r hr
  have hinner :
      (∑ p ∈ band,
        (∑ θ ∈ modes, μ θ * ψ θ (val p - val r)) *
          (w₀ r * (ν p * K₂ p) * ret p * O₇_mem p)) =
      ∑ p ∈ band,
        (if p = r then (1 : R) else 0) *
          (w₀ r * (ν p * K₂ p) * ret p * O₇_mem p) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [horth r hr p hp]
  rw [hinner, Finset.sum_eq_single r]
  · simp
  · intro p _ hpr
    rw [if_neg hpr, zero_mul]
  · intro hrnot
    exact (hrnot hr).elim

/-- Concrete theorem for the scenario highlighted in the audit:
Suppose `m ≥ 8` (`2R ≥ 8`), a prime `p = val idx₂` is freshly selected at `edge 2`
(`siteOf idx₂ = WalkSite.edge ⟨2, _⟩`, `idx₂ ∈ active`), goes into memory, and returns
from memory at `edge 7` via `EdgeInput.fromMemory tok` (so `tok.origin = idx₂`,
`tok.prime = val idx₂`, and no constrained selection has `siteOf i = WalkSite.edge ⟨7, _⟩`).
Then:
1. The token returning at `edge 7` provably carries the exact prime `val idx₂` chosen at `edge 2`;
2. `edge 2` carries the Fourier phase factor for `idx₂` (along with any other constrained indices at `edge 2`);
3. `edge 7` has `walkSiteMultiplier = 1` AND `edgeInputPhase = 1`—its signed reflected kernel
   is completely untouched! -/
theorem edge_two_to_seven_phase_charged_only_at_two {m : ℕ} (hm : 8 ≤ m)
    {Index Prime W : Type*} [DecidableEq Index] [CommMonoidWithZero W]
    (siteOf : Index → WalkSite m) (val : Index → Prime)
    (constrained active : Finset Index) (phase : Index → Prime → W)
    (idx₂ : Index)
    (hsite₂ : siteOf idx₂ = WalkSite.edge ⟨2, by omega⟩)
    (hact₂ : idx₂ ∈ active)
    (hcon₂ : idx₂ ∈ constrained)
    (memAtSeven : List (TaggedPrime Index Prime))
    (hmemSound : TokensSound active val memAtSeven)
    (tok : TaggedPrime Index Prime)
    (htokMem : tok ∈ memAtSeven)
    (htokOrigin : tok.origin = idx₂)
    (huntouched₇ : ∀ i ∈ constrained, siteOf i ≠ WalkSite.edge ⟨7, by omega⟩) :
    let e₂ : Fin m := ⟨2, by omega⟩
    let e₇ : Fin m := ⟨7, by omega⟩
    (EdgeInput.fromMemory tok).toToken.prime = val idx₂ ∧
      walkSiteMultiplier constrained active siteOf (fun i => phase i (val i)) (.edge e₂) =
        phase idx₂ (val idx₂) *
          (∏ i ∈ (constrained.erase idx₂) with siteOf i = .edge e₂,
            if i ∈ active then phase i (val i) else 0) ∧
      walkSiteMultiplier constrained active siteOf (fun i => phase i (val i)) (.edge e₇) = 1 ∧
      edgeInputPhase constrained phase (.fromMemory tok) = 1 := by
  intro e₂ e₇
  refine ⟨?_, ?_, ?_, rfl⟩
  · obtain ⟨_, hval⟩ := hmemSound tok htokMem
    simpa [EdgeInput.toToken, htokOrigin] using hval
  · unfold walkSiteMultiplier
    have hmem_filter : idx₂ ∈ Finset.filter (fun i => siteOf i = .edge e₂) constrained :=
      Finset.mem_filter.mpr ⟨hcon₂, hsite₂⟩
    rw [← Finset.mul_prod_erase _ _ hmem_filter, if_pos hact₂]
    congr 1
    have herase :
        (Finset.filter (fun i => siteOf i = .edge e₂) constrained).erase idx₂ =
        Finset.filter (fun i => siteOf i = .edge e₂) (constrained.erase idx₂) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_filter]
      tauto
    rw [herase]
  · unfold walkSiteMultiplier
    apply Finset.prod_eq_one
    intro i hi
    obtain ⟨hic, his⟩ := Finset.mem_filter.mp hi
    exact (huntouched₇ i hic his).elim

section FixedTrace

/-- Vertices at which a fixed prime belongs to the list. -/
def listedTimes {P : Type*} [DecidableEq P] {n : ℕ} (lists : Fin n → Finset P)
    (p : P) : Finset (Fin n) :=
  Finset.univ.filter fun j => p ∈ lists j

/-- First vertices of consecutive runs in a subset of the walk. -/
def runStarts {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n) :=
  A.filter fun j => ∀ i : Fin n, i ∈ A → i.val + 1 ≠ j.val

/-- Primes entering the list at a given vertex, including the initial entries. -/
def enteringPrimes {P : Type*} [DecidableEq P] {n : ℕ} (lists : Fin n → Finset P)
    (j : Fin n) : Finset P :=
  (lists j).filter fun p => ∀ i : Fin n, p ∈ lists i → i.val + 1 ≠ j.val

theorem mem_enteringPrimes {P : Type*} [DecidableEq P] {n : ℕ}
    (lists : Fin n → Finset P) (p : P) (j : Fin n) :
    p ∈ enteringPrimes lists j ↔ j ∈ runStarts (listedTimes lists p) := by
  simp [enteringPrimes, runStarts, listedTimes]

theorem runStarts_nonempty {n : ℕ} (A : Finset (Fin n)) (hA : A.Nonempty) :
    (runStarts A).Nonempty := by
  refine ⟨A.min' hA, Finset.mem_filter.mpr ⟨A.min'_mem hA, ?_⟩⟩
  intro i hi heq
  have hle : (A.min' hA).val ≤ i.val := Finset.min'_le A i hi
  omega

/-- Counting all list-entry weights by vertex gives one factor per run of each prime. -/
theorem prod_enteringPrimes_eq_runs {P W : Type*} [Fintype P] [DecidableEq P] [CommMonoid W]
    {n : ℕ} (lists : Fin n → Finset P) (w : P → W) :
    (∏ j : Fin n, ∏ p ∈ enteringPrimes lists j, w p) =
      ∏ p : P, (w p) ^ (runStarts (listedTimes lists p)).card := by
  classical
  calc
    _ = ∏ j : Fin n, ∏ p : P, if j ∈ runStarts (listedTimes lists p) then w p else 1 := by
      apply Finset.prod_congr rfl
      intro j _
      simp_rw [← mem_enteringPrimes]
      exact (Finset.prod_ite_mem_eq (enteringPrimes lists j) w).symm
    _ = ∏ p : P, ∏ j : Fin n, if j ∈ runStarts (listedTimes lists p) then w p else 1 :=
      Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      rw [Finset.prod_ite_mem_eq _ (fun _ => w p), Finset.prod_const]

/-- The scalar auxiliary history sum for one prime on a fixed list trace. An incompatible
line at a later appearance makes its contribution zero. -/
def traceAuxWeight {Line W : Type*} [DecidableEq Line] [CommRing W] {n : ℕ}
    (z : Fin n → Line) (η : Fin n → W) (A : Finset (Fin n)) (ν : W) (V ϑ : Wˣ) : W :=
  if hA : A.Nonempty then
    if ∀ j ∈ A, z j = z (A.min' hA) then
      listedAuxWeight z η A (A.min' hA) (A.max' hA) ν V ϑ ((runStarts A).card - 1)
    else 0
  else unlistedAuxWeight z η (V : W) ν ϑ

theorem trace_weight_normalization {Line W : Type*} [Fintype Line] [DecidableEq Line]
    [CommRing W] {n : ℕ} (z : Fin n → Line) (η : Fin n → W) (A : Finset (Fin n))
    (bp' ν : W) (V ϑ : Wˣ)
    (hbp : (Fintype.card Line : W) * bp' = (Fintype.card Line : W) - ∑ j, η j)
    (hnorm : ((Fintype.card Line : W) * bp') * ((V : W) * ν) = 1) :
    ((Fintype.card Line : W) * bp') * traceAuxWeight z η A ν V ϑ =
      ((V⁻¹ : Wˣ) : W) ^ (runStarts A).card * lineSum z η A := by
  classical
  by_cases hA : A.Nonempty
  · rw [traceAuxWeight, dif_pos hA]
    by_cases hc : ∀ j ∈ A, z j = z (A.min' hA)
    · rw [if_pos hc]
      have hpos := Finset.card_pos.mpr (runStarts_nonempty A hA)
      have hr : (runStarts A).card - 1 + 1 = (runStarts A).card := by omega
      simpa only [hr] using
        reflected_listed_eq_auxHistory z η A hA hc bp' ν V ϑ ((runStarts A).card - 1) hnorm
    · rw [if_neg hc, lineSum_nonempty_of_not_const z η A hA hc, mul_zero, mul_zero]
  · obtain rfl : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simpa [traceAuxWeight, runStarts] using reflected_unlisted_eq_auxHistory z η bp' (V : W) ν ϑ hbp hnorm

/-- The two normalizations in (4.119)–(4.120), with line count C and total vertex
damping S. Only the two denominators have to be nonzero. -/
theorem lww_weights_normalize {W : Type*} [Field W] (C S : W) (V : Wˣ)
    (hC : C ≠ 0) (hgap : C ≠ S) :
    let bp' := 1 - S / C
    let ν := ((V : W) * C * bp')⁻¹
    C * bp' = C - S ∧ (C * bp') * ((V : W) * ν) = 1 := by
  intro bp' ν
  have hbp : C * bp' = C - S := by
    change C * (1 - S / C) = C - S
    rw [mul_sub, mul_one, mul_comm C (S / C), div_mul_cancel₀ _ hC]
  have hd : (V : W) * C * bp' ≠ 0 := by
    rw [mul_assoc, hbp]
    exact mul_ne_zero V.ne_zero (sub_ne_zero.mpr hgap)
  refine ⟨hbp, ?_⟩
  calc
    _ = ((V : W) * C * bp') * ν := by ring
    _ = 1 := mul_inv_cancel₀ hd

/-- Simultaneous line average on a fixed vertex and list trace. Each prime has its own
finite line space, normalization, and band weight. The list at each vertex determines
all entry factors, including simultaneous entries and returns after absence. -/
theorem fixedTrace_lineAverage_eq_histories {P W : Type*} [Fintype P] [DecidableEq P] [Field W]
    {Line : P → Type*} [∀ p, Fintype (Line p)] [∀ p, DecidableEq (Line p)]
    {n : ℕ} (lists : Fin n → Finset P) (z : (p : P) → Fin n → Line p) (η : Fin n → W)
    (V : P → Wˣ) (ϑ : Wˣ) (hC : ∀ p, (Fintype.card (Line p) : W) ≠ 0)
    (hgap : ∀ p, (Fintype.card (Line p) : W) ≠ ∑ j, η j) :
    let C := fun p => (Fintype.card (Line p) : W)
    let bp' := fun p => 1 - (∑ j, η j) / C p
    let ν := fun p => ((V p : W) * C p * bp' p)⁻¹
    (∏ j : Fin n, ∏ p ∈ enteringPrimes lists j, (((V p)⁻¹ : Wˣ) : W)) *
      (∑ ℓ : (p : P) → Line p, ∏ p : P, (C p)⁻¹ *
        lineWeightAt (z p) η (listedTimes lists p) (ℓ p)) =
    (∏ p, bp' p) * ∏ p, traceAuxWeight (z p) η (listedTimes lists p) (ν p) (V p) ϑ := by
  classical
  intro C bp' ν
  rw [prod_enteringPrimes_eq_runs, ← Fintype.prod_sum (fun p ℓ =>
    (C p)⁻¹ * lineWeightAt (z p) η (listedTimes lists p) ℓ)]
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [← Finset.mul_sum]
  let A := listedTimes lists p
  change (((V p)⁻¹ : Wˣ) : W) ^ (runStarts A).card * ((C p)⁻¹ * lineSum (z p) η A) =
    bp' p * traceAuxWeight (z p) η A (ν p) (V p) ϑ
  have hc := lww_weights_normalize (C p) (∑ j, η j) (V p) (hC p) (hgap p)
  have h := trace_weight_normalization (z p) η A (bp' p) (ν p) (V p) ϑ hc.1 hc.2
  calc
    _ = (C p)⁻¹ * ((((V p)⁻¹ : Wˣ) : W) ^ (runStarts A).card * lineSum (z p) η A) := by ring
    _ = (C p)⁻¹ * ((C p * bp' p) * traceAuxWeight (z p) η A (ν p) (V p) ϑ) :=
      congrArg ((C p)⁻¹ * ·) h.symm
    _ = _ := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hC p), one_mul]

/-- At a vertex, summing over the orders of a set of distinct appends cancels the
inverse factorial in its auxiliary transition weight. This includes an empty append. -/
theorem orderedAppend_average {P W : Type*} [DecidableEq P] [Field W] [CharZero W]
    (s : Finset P) (w : P → W) :
    (s.card.factorial : W)⁻¹ *
      (∑ order : Fin s.card ≃ ↥s, ∏ i : Fin s.card, w (order i : P)) = ∏ p ∈ s, w p := by
  classical
  have hprod (order : Fin s.card ≃ ↥s) :
      (∏ i : Fin s.card, w (order i : P)) = ∏ p ∈ s, w p := by
    calc
      _ = ∏ p : ↥s, w (p : P) := Equiv.prod_comp order (fun p : ↥s => w (p : P))
      _ = _ := Finset.prod_coe_sort s w
  have hc : Fintype.card (Fin s.card ≃ ↥s) = s.card.factorial := by
    simpa using Fintype.card_equiv s.equivFin.symm
  simp_rw [hprod]
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

end FixedTrace

section AppendSymmetry

/-- Average the multiplier attached to the ordered coordinates of an appended tuple. -/
def appendPhaseAverage {P W : Type*} [Field W] {l : ℕ}
    (Φ : (Fin l → P) → W) (x : Fin l → P) : W :=
  (l.factorial : W)⁻¹ * ∑ σ : Equiv.Perm (Fin l), Φ (x ∘ σ)

/-- Replacing the multiplier by its permutation average preserves a symmetric continuation
summed with product measure. Tuples range over all functions, allowing coincident coordinates. -/
theorem weighted_sum_appendPhaseAverage {P W : Type*} [Fintype P] [Field W] [CharZero W]
    {l : ℕ} (w : P → W) (K Φ : (Fin l → P) → W)
    (hsym : ∀ x (σ : Equiv.Perm (Fin l)), K (x ∘ σ) = K x) :
    (∑ x, ((∏ i, w (x i)) * K x) * appendPhaseAverage Φ x) =
      ∑ x, ((∏ i, w (x i)) * K x) * Φ x := by
  classical
  let H := fun x : Fin l → P => (∏ i, w (x i)) * K x
  have hs (x : Fin l → P) (σ : Equiv.Perm (Fin l)) : H (x ∘ σ) = H x := by
    change (∏ i, w (x (σ i))) * K (x ∘ σ) = _
    rw [Equiv.prod_comp σ (fun i => w (x i)), hsym]
  have hp (σ : Equiv.Perm (Fin l)) :
      (∑ x, H x * Φ (x ∘ σ)) = ∑ x, H x * Φ x := by
    calc
      _ = ∑ x, H (x ∘ σ) * Φ (x ∘ σ) :=
        Finset.sum_congr rfl fun x _ => congrArg (· * Φ (x ∘ σ)) (hs x σ).symm
      _ = _ := Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl P)) (fun x => H x * Φ x)
  change (∑ x, H x * ((l.factorial : W)⁻¹ * ∑ σ : Equiv.Perm (Fin l), Φ (x ∘ σ))) = _
  calc
    _ = (l.factorial : W)⁻¹ * ∑ x, ∑ σ : Equiv.Perm (Fin l), H x * Φ (x ∘ σ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [hp]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
        one_mul]

/-- Averaging a complex phase of modulus at most one preserves that bound, including
multipliers set to zero by an activity indicator. -/
theorem norm_appendPhaseAverage_le_one {P : Type*} {l : ℕ} (Φ : (Fin l → P) → ℂ)
    (hΦ : ∀ x, ‖Φ x‖ ≤ 1) (x : Fin l → P) : ‖appendPhaseAverage Φ x‖ ≤ 1 := by
  have hsum : ‖∑ σ : Equiv.Perm (Fin l), Φ (x ∘ σ)‖ ≤ (l.factorial : ℝ) := calc
    _ ≤ ∑ σ : Equiv.Perm (Fin l), ‖Φ (x ∘ σ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin l), (1 : ℝ) := Finset.sum_le_sum fun σ _ => hΦ (x ∘ σ)
    _ = _ := by simp [Fintype.card_perm]
  rw [appendPhaseAverage, mul_comm, ← div_eq_mul_inv, Complex.norm_div, Complex.norm_natCast]
  exact div_le_one_of_le₀ hsum (Nat.cast_nonneg _)

end AppendSymmetry

/-! ## Section 5: Auxiliary Operator Matrix Element Equals Compatible Histories -/

section OperatorMatrixElement

/-- Per-prime local state during a distinct-selection walk: not yet selected (`unused`),
currently stored in memory on line `ℓ` (`inMem ℓ`), or already selected and not currently
in memory (`spent`, including primes currently in the vertex list or already discarded). -/
inductive LocalState (L_p : Type*) where
  | unused : LocalState L_p
  | inMem  : L_p → LocalState L_p
  | spent  : LocalState L_p
  deriving DecidableEq

/-- Terminal projection onto empty memory (`1` if not `inMem`, `0` if `inMem`). -/
def finalProj {L_p W : Type*} [Zero W] [One W] : LocalState L_p → W
  | .unused => 1
  | .inMem _ => 0
  | .spent => 1

/-- One-prime continuation transformer for `G_j` (LWW p. 48). -/
def localG {L_p W : Type*} [DecidableEq L_p] [CommRing W]
    (z_j : L_p) (η_j : W) (V : Wˣ) (ν : W) (ϑ : Wˣ)
    (f : LocalState L_p → W) : LocalState L_p → W
  | .unused => f .unused + (-η_j * (V : W) * ν * ((ϑ⁻¹ : Wˣ) : W)) * f (.inMem z_j)
  | .inMem ℓ =>
      if ℓ = z_j then
        ((1 - η_j) * ((ϑ⁻¹ : Wˣ) : W) ^ 2) * f (.inMem ℓ) +
          (-η_j * ((ϑ⁻¹ : Wˣ) : W)) * f .spent
      else f (.inMem ℓ)
  | .spent => f .spent

/-- One-prime continuation transformer for `O_e` (`j → j'`, LWW p. 48). -/
def localO {L_p W : Type*} [DecidableEq L_p] [CommRing W]
    (inL inL' : Bool) (z_j z_j' : L_p) (V : Wˣ) (ν : W) (ϑ : Wˣ)
    (f : LocalState L_p → W) : LocalState L_p → W :=
  match inL, inL' with
  | true, true => fun
      | .spent => lineInd z_j z_j' * f .spent
      | _ => 0
  | true, false => fun
      | .spent => f .spent + (if z_j = z_j' then (ϑ : W) else 1) * f (.inMem z_j)
      | _ => 0
  | false, true => fun
      | .unused => ν * f .spent
      | .inMem ℓ =>
          (if ℓ = z_j then (ϑ : W) else 1) *
            (if ℓ = z_j' then (((V⁻¹ : Wˣ) : W) * f .spent) else 0)
      | .spent => 0
  | false, false => fun
      | .unused => f .unused
      | .inMem ℓ =>
          (if ℓ = z_j then (ϑ : W) else 1) *
            (if ℓ = z_j' then (ϑ : W) else 1) * f (.inMem ℓ)
      | .spent => f .spent

/-- Right-to-left one-prime operator suffix `G_{m-rem} O_{m-rem} ⋯ G_m finalProj`. -/
def primeChainFrom {L_p W : Type*} [DecidableEq L_p] [CommRing W]
    (m : ℕ) (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W) (ϑ : Wˣ) :
    (rem : ℕ) → rem ≤ m → LocalState L_p → W
  | 0, _ =>
      let j : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      localG (z j) (η j) V ν ϑ finalProj
  | r + 1, hr =>
      let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
      let j' : Fin (m + 1) := ⟨m - r, by omega⟩
      localG (z j) (η j) V ν ϑ
        (localO (decide (j ∈ A)) (decide (j' ∈ A)) (z j) (z j') V ν ϑ
          (primeChainFrom m z η A V ν ϑ r (by omega)))

/-- Full one-prime walk sum from empty initial memory across `G_0 O_0 ⋯ G_m` to empty memory. -/
def primeWalkSum {L_p W : Type*} [DecidableEq L_p] [CommRing W]
    (m : ℕ) (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W) (ϑ : Wˣ) : W :=
  let f₀ := primeChainFrom m z η A V ν ϑ m (Nat.le_refl m)
  let z₀ : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  if z₀ ∈ A then ν * f₀ .spent else f₀ .unused

/-- Dressed `ϑ`-free state vector for a single prime. -/
structure PrimeVec (L_p W : Type*) where
  unused : W
  inMem  : L_p → W
  spent  : W

/-- Pairing a `ϑ`-free vector `u` before `G_j` with an undressed continuation `f`. -/
def pairBeforeG {L_p W : Type*} [Fintype L_p] [DecidableEq L_p] [CommRing W]
    (z_j : L_p) (ϑ : Wˣ) (u : PrimeVec L_p W) (f : LocalState L_p → W) : W :=
  u.unused * f .unused +
    (∑ ℓ : L_p, u.inMem ℓ * (if ℓ = z_j then (ϑ : W) else 1) * f (.inMem ℓ)) +
    u.spent * f .spent

/-- Pairing a `ϑ`-free vector `u` after `G_j` with an undressed continuation `g`. -/
def pairAfterG {L_p W : Type*} [Fintype L_p] [DecidableEq L_p] [CommRing W]
    (z_j : L_p) (ϑ : Wˣ) (u : PrimeVec L_p W) (g : LocalState L_p → W) : W :=
  u.unused * g .unused +
    (∑ ℓ : L_p, u.inMem ℓ * (if ℓ = z_j then ((ϑ⁻¹ : Wˣ) : W) else 1) * g (.inMem ℓ)) +
    u.spent * g .spent

/-- `ϑ`-free forward vector step for `G_j`. -/
def stepVecG {L_p W : Type*} [Fintype L_p] [DecidableEq L_p] [CommRing W]
    (z_j : L_p) (η_j : W) (V : Wˣ) (ν : W) (u : PrimeVec L_p W) : PrimeVec L_p W where
  unused := u.unused
  inMem := fun ℓ =>
    u.unused * (-η_j * (V : W) * ν * lineInd z_j ℓ) + u.inMem ℓ * (1 - η_j * lineInd z_j ℓ)
  spent := u.spent + ∑ ℓ : L_p, u.inMem ℓ * (-η_j * lineInd z_j ℓ)

/-- `ϑ`-free forward vector step for `O_e`. -/
def stepVecO {L_p W : Type*} [DecidableEq L_p] [CommRing W]
    (inL inL' : Bool) (z_j z_j' : L_p) (V : Wˣ) (ν : W) (u : PrimeVec L_p W) : PrimeVec L_p W :=
  match inL, inL' with
  | true, true => ⟨0, fun _ => 0, u.spent * lineInd z_j z_j'⟩
  | true, false => ⟨0, fun ℓ => if ℓ = z_j then u.spent else 0, u.spent⟩
  | false, true => ⟨0, fun _ => 0, u.unused * ν + u.inMem z_j' * ((V⁻¹ : Wˣ) : W)⟩
  | false, false => u

theorem pairBeforeG_localG {L_p W : Type*} [Fintype L_p] [DecidableEq L_p] [CommRing W]
    (z_j : L_p) (η_j : W) (V : Wˣ) (ν : W) (ϑ : Wˣ)
    (u : PrimeVec L_p W) (g : LocalState L_p → W) :
    pairBeforeG z_j ϑ u (localG z_j η_j V ν ϑ g) =
      pairAfterG z_j ϑ (stepVecG z_j η_j V ν u) g := by
  unfold pairBeforeG pairAfterG localG stepVecG
  dsimp only
  have hunit : (ϑ : W) * ((ϑ⁻¹ : Wˣ) : W) = 1 := Units.mul_inv ϑ
  have happ :
      u.unused * ((-η_j * (V : W) * ν * ((ϑ⁻¹ : Wˣ) : W)) * g (.inMem z_j)) =
        ∑ ℓ : L_p,
          u.unused * (-η_j * (V : W) * ν * lineInd z_j ℓ) *
            (if ℓ = z_j then ((ϑ⁻¹ : Wˣ) : W) else 1) * g (.inMem ℓ) := by
    symm
    rw [Fintype.sum_eq_single z_j]
    · simp only [lineInd, ↓reduceIte]
      ring
    · intro ℓ hℓ
      simp [lineInd, Ne.symm hℓ]
  have hmem :
      (∑ ℓ : L_p,
        u.inMem ℓ * (if ℓ = z_j then (ϑ : W) else 1) *
          (if ℓ = z_j then
            ((1 - η_j) * ((ϑ⁻¹ : Wˣ) : W) ^ 2) * g (.inMem ℓ) +
              (-η_j * ((ϑ⁻¹ : Wˣ) : W)) * g .spent
          else g (.inMem ℓ))) =
      (∑ ℓ : L_p,
        u.inMem ℓ * (1 - η_j * lineInd z_j ℓ) *
          (if ℓ = z_j then ((ϑ⁻¹ : Wˣ) : W) else 1) * g (.inMem ℓ)) +
      (∑ ℓ : L_p, u.inMem ℓ * (-η_j * lineInd z_j ℓ)) * g .spent := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ℓ _
    by_cases hℓ : ℓ = z_j
    · subst hℓ
      simp only [lineInd, ↓reduceIte, mul_one]
      calc
        u.inMem ℓ * (ϑ : W) *
            ((1 - η_j) * ((ϑ⁻¹ : Wˣ) : W) ^ 2 * g (.inMem ℓ) +
              -η_j * ((ϑ⁻¹ : Wˣ) : W) * g .spent)
            = ((ϑ : W) * ((ϑ⁻¹ : Wˣ) : W)) *
                (u.inMem ℓ * (1 - η_j) * ((ϑ⁻¹ : Wˣ) : W) * g (.inMem ℓ) +
                  u.inMem ℓ * (-η_j) * g .spent) := by ring
        _ = u.inMem ℓ * (1 - η_j) * ((ϑ⁻¹ : Wˣ) : W) * g (.inMem ℓ) +
              u.inMem ℓ * (-η_j) * g .spent := by rw [hunit, one_mul]
    · simp [lineInd, hℓ, Ne.symm hℓ]
  have hsplit :
      (∑ ℓ : L_p,
        (u.unused * (-η_j * (V : W) * ν * lineInd z_j ℓ) +
          u.inMem ℓ * (1 - η_j * lineInd z_j ℓ)) *
          (if ℓ = z_j then ((ϑ⁻¹ : Wˣ) : W) else 1) * g (.inMem ℓ)) =
      (∑ ℓ : L_p,
        u.unused * (-η_j * (V : W) * ν * lineInd z_j ℓ) *
          (if ℓ = z_j then ((ϑ⁻¹ : Wˣ) : W) else 1) * g (.inMem ℓ)) +
      (∑ ℓ : L_p,
        u.inMem ℓ * (1 - η_j * lineInd z_j ℓ) *
          (if ℓ = z_j then ((ϑ⁻¹ : Wˣ) : W) else 1) * g (.inMem ℓ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ℓ _
    ring
  rw [hsplit, ← happ, mul_add, hmem]
  ring

theorem pairAfterG_localO {L_p W : Type*} [Fintype L_p] [DecidableEq L_p] [CommRing W]
    (inL inL' : Bool) (z_j z_j' : L_p) (V : Wˣ) (ν : W) (ϑ : Wˣ)
    (u : PrimeVec L_p W) (hinL : inL = true → u.unused = 0 ∧ ∀ ℓ, u.inMem ℓ = 0)
    (f : LocalState L_p → W) :
    pairAfterG z_j ϑ u (localO inL inL' z_j z_j' V ν ϑ f) =
      pairBeforeG z_j' ϑ (stepVecO inL inL' z_j z_j' V ν u) f := by
  have hinv : ((ϑ⁻¹ : Wˣ) : W) * (ϑ : W) = 1 := Units.inv_mul ϑ
  cases inL <;> cases inL'
  · -- false, false
    unfold pairAfterG pairBeforeG localO stepVecO
    dsimp only
    congr 2
    apply Finset.sum_congr rfl
    intro ℓ _
    by_cases h1 : ℓ = z_j
    · subst h1
      simp only [↓reduceIte]
      calc
        u.inMem ℓ * ((ϑ⁻¹ : Wˣ) : W) *
            ((ϑ : W) * (if ℓ = z_j' then (ϑ : W) else 1) * f (.inMem ℓ))
            = (((ϑ⁻¹ : Wˣ) : W) * (ϑ : W)) *
                (u.inMem ℓ * (if ℓ = z_j' then (ϑ : W) else 1) * f (.inMem ℓ)) := by ring
        _ = u.inMem ℓ * (if ℓ = z_j' then (ϑ : W) else 1) * f (.inMem ℓ) := by
              rw [hinv, one_mul]
    · simp only [h1, ↓reduceIte, mul_one, one_mul]
      ring
  · -- false, true
    unfold pairAfterG pairBeforeG localO stepVecO
    dsimp only
    simp only [zero_mul, zero_add, Finset.sum_const_zero]
    have hret :
        (∑ ℓ : L_p,
          u.inMem ℓ * (if ℓ = z_j then ((ϑ⁻¹ : Wˣ) : W) else 1) *
            ((if ℓ = z_j then (ϑ : W) else 1) *
              if ℓ = z_j' then ((V⁻¹ : Wˣ) : W) * f .spent else 0)) =
        u.inMem z_j' * ((V⁻¹ : Wˣ) : W) * f .spent := by
      rw [Fintype.sum_eq_single z_j']
      · simp only [↓reduceIte]
        by_cases h1 : z_j' = z_j
        · rw [if_pos h1, if_pos h1]
          calc
            u.inMem z_j' * ((ϑ⁻¹ : Wˣ) : W) * ((ϑ : W) * (((V⁻¹ : Wˣ) : W) * f .spent))
                = (((ϑ⁻¹ : Wˣ) : W) * (ϑ : W)) *
                    (u.inMem z_j' * ((V⁻¹ : Wˣ) : W) * f .spent) := by ring
            _ = u.inMem z_j' * ((V⁻¹ : Wˣ) : W) * f .spent := by rw [hinv, one_mul]
        · rw [if_neg h1, if_neg h1]
          ring
      · intro ℓ hℓ
        simp [hℓ]
    rw [hret]
    ring
  · -- true, false
    obtain ⟨hu, hm⟩ := hinL rfl
    unfold pairAfterG pairBeforeG localO stepVecO
    dsimp only
    simp only [hu, hm, zero_mul, zero_add, Finset.sum_const_zero]
    have hdep :
        (∑ ℓ : L_p,
          (if ℓ = z_j then u.spent else 0) *
            (if ℓ = z_j' then (ϑ : W) else 1) * f (.inMem ℓ)) =
        u.spent * ((if z_j = z_j' then (ϑ : W) else 1) * f (.inMem z_j)) := by
      rw [Fintype.sum_eq_single z_j]
      · simp only [↓reduceIte]
        ring
      · intro ℓ hℓ
        simp [hℓ]
    rw [hdep]
    ring
  · -- true, true
    obtain ⟨hu, hm⟩ := hinL rfl
    unfold pairAfterG pairBeforeG localO stepVecO
    dsimp only
    simp only [hu, hm, zero_mul, zero_add, Finset.sum_const_zero]
    ring

/-- Forward `ϑ`-free vector trajectory after `G_k` (`0 ≤ k ≤ m`). -/
def vecAfterG {L_p W : Type*} [Fintype L_p] [DecidableEq L_p] [CommRing W]
    (m : ℕ) (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W) :
    (k : ℕ) → k ≤ m → PrimeVec L_p W
  | 0, _ =>
      let j₀ : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
      let u₀ : PrimeVec L_p W :=
        if j₀ ∈ A then ⟨0, fun _ => 0, ν⟩ else ⟨1, fun _ => 0, 0⟩
      stepVecG (z j₀) (η j₀) V ν u₀
  | k + 1, hk =>
      let j : Fin (m + 1) := ⟨k, by omega⟩
      let j' : Fin (m + 1) := ⟨k + 1, by omega⟩
      stepVecG (z j') (η j') V ν
        (stepVecO (decide (j ∈ A)) (decide (j' ∈ A)) (z j) (z j') V ν
          (vecAfterG m z η A V ν k (by omega)))

theorem vecAfterG_listed_zero {L_p W : Type*} [Fintype L_p] [DecidableEq L_p] [CommRing W]
    (m : ℕ) (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W)
    (k : ℕ) (hk : k ≤ m) (hmem : (⟨k, by omega⟩ : Fin (m + 1)) ∈ A) :
    (vecAfterG m z η A V ν k hk).unused = 0 ∧
      ∀ ℓ, (vecAfterG m z η A V ν k hk).inMem ℓ = 0 := by
  cases k with
  | zero =>
      simp only [vecAfterG, hmem, ↓reduceIte, stepVecG, zero_mul, zero_add, implies_true, and_self]
  | succ k =>
      simp only [vecAfterG, decide_eq_true_eq.mpr hmem]
      cases decide ((⟨k, by omega⟩ : Fin (m + 1)) ∈ A) <;>
        simp [stepVecO, stepVecG]

/-- Continuation right after `G_{m-rem}` in `primeChainFrom`. -/
def tailAfterG {L_p W : Type*} [DecidableEq L_p] [CommRing W]
    (m : ℕ) (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W) (ϑ : Wˣ) :
    (rem : ℕ) → rem ≤ m → LocalState L_p → W
  | 0, _ => finalProj
  | r + 1, _ =>
      let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
      let j' : Fin (m + 1) := ⟨m - r, by omega⟩
      localO (decide (j ∈ A)) (decide (j' ∈ A)) (z j) (z j') V ν ϑ
        (primeChainFrom m z η A V ν ϑ r (by omega))

theorem primeChainFrom_eq_localG_tail {L_p W : Type*} [DecidableEq L_p] [CommRing W]
    (m : ℕ) (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W) (ϑ : Wˣ)
    (rem : ℕ) (hrem : rem ≤ m) :
    primeChainFrom m z η A V ν ϑ rem hrem =
      localG (z ⟨m - rem, by omega⟩) (η ⟨m - rem, by omega⟩) V ν ϑ
        (tailAfterG m z η A V ν ϑ rem hrem) := by
  cases rem <;> rfl

theorem primeWalkSum_eq_vecAfterG {L_p W : Type*} [Fintype L_p] [DecidableEq L_p] [CommRing W]
    (m : ℕ) (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W) (ϑ : Wˣ) :
    primeWalkSum m z η A V ν ϑ =
      (vecAfterG m z η A V ν m (Nat.le_refl m)).unused +
        (vecAfterG m z η A V ν m (Nat.le_refl m)).spent := by
  suffices h : ∀ (rem : ℕ) (hrem : rem ≤ m),
      pairAfterG (z ⟨m - rem, by omega⟩) ϑ
        (vecAfterG m z η A V ν (m - rem) (by omega))
        (tailAfterG m z η A V ν ϑ rem hrem) =
      (vecAfterG m z η A V ν m (Nat.le_refl m)).unused +
        (vecAfterG m z η A V ν m (Nat.le_refl m)).spent by
    have hm := h m (Nat.le_refl m)
    have hinit :
        primeWalkSum m z η A V ν ϑ =
          pairAfterG (z ⟨m - m, by omega⟩) ϑ
            (vecAfterG m z η A V ν (m - m) (by omega))
            (tailAfterG m z η A V ν ϑ m (Nat.le_refl m)) := by
      unfold primeWalkSum
      dsimp only
      rw [primeChainFrom_eq_localG_tail m z η A V ν ϑ m (Nat.le_refl m)]
      simp only [Nat.sub_self, vecAfterG]
      rw [← pairBeforeG_localG]
      by_cases h0 : (0 : Fin (m + 1)) ∈ A <;>
        simp [h0, pairBeforeG]
    exact hinit.trans hm
  intro rem
  induction rem with
  | zero =>
      intro _
      have hsub : m - 0 = m := Nat.sub_zero m
      simp only [hsub, tailAfterG, pairAfterG, finalProj, mul_one, mul_zero,
        Finset.sum_const_zero, add_zero]
  | succ r ih =>
      intro hr
      let k := m - (r + 1)
      have hk1 : m - r = k + 1 := by omega
      have hinL : decide ((⟨k, by omega⟩ : Fin (m + 1)) ∈ A) = true →
          (vecAfterG m z η A V ν k (by omega)).unused = 0 ∧
            ∀ ℓ, (vecAfterG m z η A V ν k (by omega)).inMem ℓ = 0 := by
        intro hd
        exact vecAfterG_listed_zero m z η A V ν k (by omega) (of_decide_eq_true hd)
      unfold tailAfterG
      dsimp only
      rw [pairAfterG_localO _ _ _ _ V ν ϑ _ hinL]
      rw [primeChainFrom_eq_localG_tail m z η A V ν ϑ r (by omega)]
      rw [pairBeforeG_localG]
      have hvec :
          stepVecG (z ⟨m - r, by omega⟩) (η ⟨m - r, by omega⟩) V ν
            (stepVecO (decide ((⟨k, by omega⟩ : Fin (m + 1)) ∈ A))
              (decide ((⟨m - r, by omega⟩ : Fin (m + 1)) ∈ A))
              (z ⟨k, by omega⟩) (z ⟨m - r, by omega⟩) V ν
              (vecAfterG m z η A V ν k (by omega))) =
          vecAfterG m z η A V ν (m - r) (by omega) := by
        simp only [hk1, vecAfterG]
      rw [hvec]
      exact ih (by omega)

@[ext]
theorem PrimeVec.ext {L_p W : Type*} {u v : PrimeVec L_p W}
    (hu : u.unused = v.unused) (hm : ∀ ℓ, u.inMem ℓ = v.inMem ℓ) (hs : u.spent = v.spent) :
    u = v := by
  cases u; cases v; simp only [mk.injEq]; exact ⟨hu, funext hm, hs⟩

/-- Prefix entry weight before `aMin` (ϑ-cancelled form). -/
def preAux {L_p W : Type*} [DecidableEq L_p] [CommRing W]
    {m : ℕ} (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (V : Wˣ) (ν : W) (aMin : Fin (m + 1)) : W :=
  let ℓ₀ := z aMin
  ν + ∑ h ∈ Finset.univ.filter (· < aMin),
    (-η h * (V : W) * ν) * lineInd (z h) ℓ₀ *
      (∏ j ∈ Finset.univ.filter (fun j => h < j ∧ j < aMin),
        (1 - η j * lineInd (z j) ℓ₀)) *
      ((V⁻¹ : Wˣ) : W)

/-- Prefix-plus-internal-gaps weight up to `cMax` at step `k` (ϑ-cancelled form). -/
def coreAux {L_p W : Type*} [DecidableEq L_p] [CommRing W]
    {m : ℕ} (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W)
    (aMin cMax k : Fin (m + 1)) : W :=
  let r_k := ((runStarts A).filter (· ≤ k)).card - 1
  preAux z η V ν aMin *
    ((((V⁻¹ : Wˣ) : W) ^ r_k) *
      ∏ j ∈ (Finset.univ \ A).filter (fun j => aMin < j ∧ j < cMax),
        (1 - η j * lineInd (z j) (z aMin)))

/-- Expected closed-form `ϑ`-free vector right after `G_k`. -/
def expectedAfterG {L_p W : Type*} [DecidableEq L_p] [CommRing W]
    {m : ℕ} (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W) (k : Fin (m + 1)) : PrimeVec L_p W :=
  let Ak := A.filter (· ≤ k)
  if hAk : Ak.Nonempty then
    let aMin := Ak.min' hAk
    let cMax := Ak.max' hAk
    let ℓ₀ := z aMin
    if ∀ i ∈ Ak, z i = ℓ₀ then
      let core := coreAux z η A V ν aMin cMax k
      if k ∈ A then
        ⟨0, fun _ => 0, core⟩
      else
        { unused := 0
          inMem := fun ℓ =>
            if ℓ = ℓ₀ then
              core * ∏ j ∈ Finset.univ.filter (fun j => cMax < j ∧ j ≤ k),
                (1 - η j * lineInd (z j) ℓ₀)
            else 0
          spent :=
            core * (1 + ∑ h ∈ Finset.univ.filter (fun h => cMax < h ∧ h ≤ k),
              (∏ j ∈ Finset.univ.filter (fun j => cMax < j ∧ j < h),
                (1 - η j * lineInd (z j) ℓ₀)) *
              (-η h * lineInd (z h) ℓ₀)) }
    else
      ⟨0, fun _ => 0, 0⟩
  else
    { unused := 1
      inMem := fun ℓ =>
        ∑ a ∈ Finset.univ.filter (· ≤ k),
          (-η a * (V : W) * ν) * lineInd (z a) ℓ *
            ∏ j ∈ Finset.univ.filter (fun j => a < j ∧ j ≤ k),
              (1 - η j * lineInd (z j) ℓ)
      spent :=
        ∑ a ∈ Finset.univ.filter (· ≤ k),
          ∑ c ∈ Finset.univ.filter (fun c => a < c ∧ c ≤ k),
            ((-η a * (V : W) * ν) *
              ∏ j ∈ Finset.univ.filter (fun j => a < j ∧ j < c),
                (1 - η j * lineInd (z j) (z a))) *
              (-η c * lineInd (z a) (z c)) }

private theorem vecAfterG_zero {L_p W : Type*} [Fintype L_p] [DecidableEq L_p] [CommRing W]
    (m : ℕ) (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W) :
    vecAfterG m z η A V ν 0 (Nat.zero_le m) =
      expectedAfterG z η A V ν ⟨0, Nat.zero_lt_succ m⟩ := by
  let j₀ : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  have hle0 : Finset.univ.filter (· ≤ j₀) = {j₀} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.le_def, Fin.ext_iff, j₀]
    omega
  by_cases h0 : j₀ ∈ A
  · have hA0 : A.filter (· ≤ j₀) = {j₀} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, j₀]
      constructor
      · rintro ⟨_, hx⟩; omega
      · intro hx
        have hxj : x = j₀ := Fin.ext hx
        subst hxj
        exact ⟨h0, le_rfl⟩
    have hne : (A.filter (· ≤ j₀)).Nonempty := ⟨j₀, by simp [hA0]⟩
    have hmin : (A.filter (· ≤ j₀)).min' hne = j₀ := by simp [hA0]
    have hmax : (A.filter (· ≤ j₀)).max' hne = j₀ := by simp [hA0]
    have hconst : ∀ i ∈ A.filter (· ≤ j₀), z i = z j₀ := by
      intro i hi
      rw [hA0, Finset.mem_singleton] at hi
      rw [hi]
    have hlt0 : Finset.univ.filter (· < j₀) = ∅ := by
      ext x
      simp [Fin.lt_def, j₀]
    have hgap0 : (Finset.univ \ A).filter (fun j => j₀ < j ∧ j < j₀) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h1 h2
      exact lt_asymm h1 h2
    have hruns0 : (runStarts A).filter (· ≤ j₀) = {j₀} := by
      ext x
      simp only [Finset.mem_filter, runStarts, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff, j₀]
      constructor
      · rintro ⟨_, hx⟩; omega
      · intro hx
        have hxj : x = j₀ := Fin.ext hx
        subst hxj
        refine ⟨⟨h0, ?_⟩, le_rfl⟩
        intro i _; simp [j₀]
    change stepVecG (z j₀) (η j₀) V ν
        (if j₀ ∈ A then ⟨0, fun _ => 0, ν⟩ else ⟨1, fun _ => 0, 0⟩) =
      expectedAfterG z η A V ν j₀
    rw [if_pos h0]
    unfold expectedAfterG
    dsimp only
    simp only [dif_pos hne, hmin, hmax]
    simp only [if_pos hconst, if_pos h0]
    unfold coreAux preAux stepVecG
    dsimp only
    simp [hlt0, hgap0, hruns0]
  · have hA0 : ¬ (A.filter (· ≤ j₀)).Nonempty := by
      rintro ⟨x, hx⟩
      obtain ⟨hxA, hle⟩ := Finset.mem_filter.mp hx
      have hxj : x = j₀ := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp hle))
      exact h0 (hxj ▸ hxA)
    have hgt0 : Finset.univ.filter (fun j => j₀ < j ∧ j ≤ j₀) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      exact not_lt_of_ge h2 h1
    change stepVecG (z j₀) (η j₀) V ν
        (if j₀ ∈ A then ⟨0, fun _ => 0, ν⟩ else ⟨1, fun _ => 0, 0⟩) =
      expectedAfterG z η A V ν j₀
    rw [if_neg h0]
    unfold expectedAfterG stepVecG
    dsimp only
    simp only [dif_neg hA0]
    ext ℓ
    · rfl
    · simp only [hle0, Finset.sum_singleton, hgt0, Finset.prod_empty, mul_one, one_mul,
        zero_mul, add_zero]
    · simp [hle0, hgt0]

private theorem step_unlisted_to_unlisted {L_p W : Type*} [Fintype L_p] [DecidableEq L_p]
    [CommRing W] {m : ℕ} (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W)
    (j j' : Fin (m + 1)) (hjj' : j'.val = j.val + 1)
    (hAj : ¬ (A.filter (· ≤ j)).Nonempty) (hj' : j' ∉ A) :
    stepVecG (z j') (η j') V ν
      (stepVecO (decide (j ∈ A)) (decide (j' ∈ A)) (z j) (z j') V ν
        (expectedAfterG z η A V ν j)) =
      expectedAfterG z η A V ν j' := by
  have hj : j ∉ A := fun h => hAj ⟨j, Finset.mem_filter.mpr ⟨h, le_rfl⟩⟩
  have hAj' : ¬ (A.filter (· ≤ j')).Nonempty := by
    rintro ⟨x, hx⟩
    obtain ⟨hxA, hle⟩ := Finset.mem_filter.mp hx
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hlej : x ≤ j := by
        simp only [Fin.le_def, Fin.lt_def] at hlt ⊢; omega
      exact hAj ⟨x, Finset.mem_filter.mpr ⟨hxA, hlej⟩⟩
    · exact hj' hxA
  have hlej' : Finset.univ.filter (· ≤ j') = insert j' (Finset.univ.filter (· ≤ j)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, Fin.ext_iff]
    omega
  have hj'not : j' ∉ Finset.univ.filter (· ≤ j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  simp only [decide_eq_false hj, decide_eq_false hj', stepVecO]
  unfold expectedAfterG
  dsimp only
  simp only [dif_neg hAj, dif_neg hAj', stepVecG]
  ext ℓ
  · rfl
  · dsimp only
    rw [hlej', Finset.sum_insert hj'not]
    have hempty : Finset.univ.filter (fun x => j' < x ∧ x ≤ j') = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; rintro ⟨h1, h2⟩; exact not_lt_of_ge h2 h1
    rw [hempty, Finset.prod_empty, mul_one, Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro a ha
      have haj : a ≤ j := (Finset.mem_filter.mp ha).2
      have hins : Finset.univ.filter (fun x => a < x ∧ x ≤ j') =
          insert j' (Finset.univ.filter (fun x => a < x ∧ x ≤ j)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.lt_def, Fin.ext_iff] at haj ⊢
        omega
      have hj'na : j' ∉ Finset.univ.filter (fun x => a < x ∧ x ≤ j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      rw [hins, Finset.prod_insert hj'na]
      ring
  · dsimp only
    have hswap :
        (∑ ℓ : L_p,
          (∑ a ∈ Finset.univ.filter (· ≤ j),
            (-η a * (V : W) * ν) * lineInd (z a) ℓ *
              ∏ x ∈ Finset.univ.filter (fun x => a < x ∧ x ≤ j),
                (1 - η x * lineInd (z x) ℓ)) *
            (-η j' * lineInd (z j') ℓ)) =
        ∑ a ∈ Finset.univ.filter (· ≤ j),
          ((-η a * (V : W) * ν) *
            ∏ x ∈ Finset.univ.filter (fun x => a < x ∧ x < j'),
              (1 - η x * lineInd (z x) (z a))) *
            (-η j' * lineInd (z a) (z j')) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Fintype.sum_eq_single (z a)]
      · have hflt : Finset.univ.filter (fun x => a < x ∧ x ≤ j) =
            Finset.univ.filter (fun x => a < x ∧ x < j') := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]
          omega
        rw [hflt]
        simp only [lineInd, ↓reduceIte, eq_comm]
        ring
      · intro ℓ hℓ
        simp [lineInd, Ne.symm hℓ]
    rw [hswap, hlej', Finset.sum_insert hj'not]
    have hempty_c : Finset.univ.filter (fun c => j' < c ∧ c ≤ j') = ∅ := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; rintro ⟨h1, h2⟩; exact not_lt_of_ge h2 h1
    rw [hempty_c, Finset.sum_empty, zero_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have haj : a ≤ j := (Finset.mem_filter.mp ha).2
    have hins_c : Finset.univ.filter (fun c => a < c ∧ c ≤ j') =
        insert j' (Finset.univ.filter (fun c => a < c ∧ c ≤ j)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.lt_def, Fin.ext_iff] at haj ⊢
      omega
    have hj'nc : j' ∉ Finset.univ.filter (fun c => a < c ∧ c ≤ j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      omega
    rw [hins_c, Finset.sum_insert hj'nc, add_comm]

private theorem step_unlisted_to_listed {L_p W : Type*} [Fintype L_p] [DecidableEq L_p]
    [CommRing W] {m : ℕ} (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W)
    (j j' : Fin (m + 1)) (hjj' : j'.val = j.val + 1)
    (hAj : ¬ (A.filter (· ≤ j)).Nonempty) (hj' : j' ∈ A) :
    stepVecG (z j') (η j') V ν
      (stepVecO (decide (j ∈ A)) (decide (j' ∈ A)) (z j) (z j') V ν
        (expectedAfterG z η A V ν j)) =
      expectedAfterG z η A V ν j' := by
  have hj : j ∉ A := fun h => hAj ⟨j, Finset.mem_filter.mpr ⟨h, le_rfl⟩⟩
  have hAj' : A.filter (· ≤ j') = {j'} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxA, hle⟩
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exfalso
        have hlej : x ≤ j := by
          simp only [Fin.le_def, Fin.lt_def] at hlt ⊢; omega
        exact hAj ⟨x, Finset.mem_filter.mpr ⟨hxA, hlej⟩⟩
      · rfl
    · rintro rfl
      exact ⟨hj', le_rfl⟩
  have hne' : (A.filter (· ≤ j')).Nonempty := ⟨j', by simp [hAj']⟩
  have hmin' : (A.filter (· ≤ j')).min' hne' = j' := by simp [hAj']
  have hmax' : (A.filter (· ≤ j')).max' hne' = j' := by simp [hAj']
  have hconst' : ∀ i ∈ A.filter (· ≤ j'), z i = z j' := by
    intro i hi
    rw [hAj', Finset.mem_singleton] at hi
    rw [hi]
  have hruns' : (runStarts A).filter (· ≤ j') = {j'} := by
    ext x
    simp only [Finset.mem_filter, runStarts, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxA, _⟩, hle⟩
      have hx_mem : x ∈ A.filter (· ≤ j') := Finset.mem_filter.mpr ⟨hxA, hle⟩
      simpa [hAj'] using hx_mem
    · rintro rfl
      refine ⟨⟨hj', ?_⟩, le_rfl⟩
      intro i hi heq
      have hiej : i = j := Fin.ext (by omega)
      exact hj (hiej ▸ hi)
  have hgap' : (Finset.univ \ A).filter (fun x => j' < x ∧ x < j') = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ h1 h2
    exact lt_asymm h1 h2
  simp only [decide_eq_false hj, decide_eq_true hj', stepVecO]
  unfold expectedAfterG
  dsimp only
  simp only [dif_neg hAj, dif_pos hne', hmin', hmax']
  simp only [if_pos hconst', if_pos hj']
  unfold coreAux preAux stepVecG
  dsimp only
  simp only [hruns', Finset.card_singleton, Nat.sub_self, pow_zero, hgap', Finset.prod_empty,
    mul_one, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
  ext ℓ
  · rfl
  · rfl
  · dsimp only
    rw [Finset.sum_mul]
    have hflt1 : Finset.univ.filter (· ≤ j) = Finset.univ.filter (· < j') := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]
      omega
    rw [hflt1]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    have hflt2 : Finset.univ.filter (fun x => h < x ∧ x ≤ j) =
        Finset.univ.filter (fun x => h < x ∧ x < j') := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]
      omega
    rw [hflt2]

private theorem step_listed_not_next {L_p W : Type*} [Fintype L_p] [DecidableEq L_p]
    [CommRing W] {m : ℕ} (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W)
    (j j' : Fin (m + 1)) (hjj' : j'.val = j.val + 1)
    (hAj : (A.filter (· ≤ j)).Nonempty) (hj' : j' ∉ A) :
    stepVecG (z j') (η j') V ν
      (stepVecO (decide (j ∈ A)) (decide (j' ∈ A)) (z j) (z j') V ν
        (expectedAfterG z η A V ν j)) =
      expectedAfterG z η A V ν j' := by
  have hAeq : A.filter (· ≤ j') = A.filter (· ≤ j) := by
    ext x
    simp only [Finset.mem_filter, Fin.le_def]
    constructor
    · rintro ⟨hxA, hle⟩
      refine ⟨hxA, ?_⟩
      by_contra hgt
      have hxj' : x = j' := Fin.ext (by omega)
      exact hj' (hxj' ▸ hxA)
    · rintro ⟨hxA, hle⟩
      exact ⟨hxA, by omega⟩
  have hAj' : (A.filter (· ≤ j')).Nonempty := hAeq ▸ hAj
  have hruns_eq : (runStarts A).filter (· ≤ j') = (runStarts A).filter (· ≤ j) := by
    ext x
    simp only [Finset.mem_filter, runStarts, Fin.le_def]
    constructor
    · rintro ⟨⟨hxA, hnr⟩, hle⟩
      refine ⟨⟨hxA, hnr⟩, ?_⟩
      by_contra hgt
      have hxj' : x = j' := Fin.ext (by omega)
      exact hj' (hxj' ▸ hxA)
    · rintro ⟨h, hle⟩
      exact ⟨h, by omega⟩
  let aMin := (A.filter (· ≤ j)).min' hAj
  let cMax := (A.filter (· ≤ j)).max' hAj
  have haMin_j : (A.filter (· ≤ j)).min' hAj = aMin := rfl
  have hcMax_j_def : (A.filter (· ≤ j)).max' hAj = cMax := rfl
  have hmin_eq : (A.filter (· ≤ j')).min' hAj' = aMin := by simp [aMin, hAeq]
  have hmax_eq : (A.filter (· ≤ j')).max' hAj' = cMax := by simp [cMax, hAeq]
  have hcore_eq : coreAux z η A V ν aMin cMax j' = coreAux z η A V ν aMin cMax j := by
    unfold coreAux
    rw [hruns_eq]
  by_cases hconst : ∀ i ∈ A.filter (· ≤ j), z i = z aMin
  · have hconst' : ∀ i ∈ A.filter (· ≤ j'), z i = z aMin := by
      simpa only [hAeq] using hconst
    by_cases hj : j ∈ A
    · -- departing: j ∈ A, j' ∉ A
      have hcMax_j : cMax = j := by
        apply le_antisymm
        · exact (Finset.mem_filter.mp (Finset.max'_mem (A.filter (· ≤ j)) hAj)).2
        · exact Finset.le_max' (A.filter (· ≤ j)) j (Finset.mem_filter.mpr ⟨hj, le_rfl⟩)
      have hzj : z j = z aMin := hconst j (Finset.mem_filter.mpr ⟨hj, le_rfl⟩)
      simp only [decide_eq_true hj, decide_eq_false hj']
      unfold expectedAfterG
      dsimp only
      simp only [dif_pos hAj, dif_pos hAj', haMin_j, hcMax_j_def, hmin_eq, hmax_eq]
      simp only [if_pos hconst, if_pos hconst', if_pos hj, if_neg hj', hcore_eq]
      unfold stepVecO stepVecG
      have hflt_p : Finset.univ.filter (fun x => cMax < x ∧ x ≤ j') = {j'} := by
        rw [hcMax_j]
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.lt_def, Fin.ext_iff]
        omega
      have hflt_0 : Finset.univ.filter (fun x => cMax < x ∧ x < j') = ∅ := by
        rw [hcMax_j]
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.lt_def]
        omega
      ext ℓ
      · rfl
      · dsimp only
        simp only [zero_mul, zero_add, hzj, hflt_p, Finset.prod_singleton]
        split_ifs with hℓ
        · subst hℓ; rfl
        · ring
      · dsimp only
        simp only [hflt_p, Finset.sum_singleton, hflt_0, Finset.prod_empty, one_mul, hzj]
        rw [Fintype.sum_eq_single (z aMin)]
        · simp only [↓reduceIte]
          ring
        · intro ℓ hℓ
          simp [hℓ]
    · -- gap continuation: j ∉ A, j' ∉ A
      have hcMax_lt : cMax < j := by
        have hmem := Finset.max'_mem (A.filter (· ≤ j)) hAj
        obtain ⟨hcA, hcle⟩ := Finset.mem_filter.mp hmem
        exact lt_of_le_of_ne hcle (fun heq => hj (heq ▸ hcA))
      simp only [decide_eq_false hj, decide_eq_false hj', stepVecO]
      unfold expectedAfterG
      dsimp only
      simp only [dif_pos hAj, dif_pos hAj', haMin_j, hcMax_j_def, hmin_eq, hmax_eq]
      simp only [if_pos hconst, if_pos hconst', if_neg hj, if_neg hj', hcore_eq]
      unfold stepVecG
      have hins_p : Finset.univ.filter (fun x => cMax < x ∧ x ≤ j') =
          insert j' (Finset.univ.filter (fun x => cMax < x ∧ x ≤ j)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.lt_def, Fin.ext_iff] at hcMax_lt ⊢
        omega
      have hj'np : j' ∉ Finset.univ.filter (fun x => cMax < x ∧ x ≤ j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      ext ℓ
      · rfl
      · dsimp only
        simp only [zero_mul, zero_add]
        split_ifs with hℓ
        · subst hℓ
          rw [hins_p, Finset.prod_insert hj'np]
          ring
        · ring
      · dsimp only
        rw [hins_p, Finset.sum_insert hj'np]
        have hflt_j : Finset.univ.filter (fun x => cMax < x ∧ x < j') =
            Finset.univ.filter (fun x => cMax < x ∧ x ≤ j) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]
          omega
        rw [hflt_j, Fintype.sum_eq_single (z aMin)]
        · simp only [↓reduceIte]
          ring
        · intro ℓ hℓ
          simp [hℓ]
  · have hconst' : ¬ ∀ i ∈ A.filter (· ≤ j'), z i = z aMin := by
      simpa only [hAeq] using hconst
    simp only [decide_eq_false hj']
    unfold expectedAfterG
    dsimp only
    simp only [dif_pos hAj, dif_pos hAj', haMin_j, hmin_eq]
    simp only [if_neg hconst, if_neg hconst']
    unfold stepVecO stepVecG
    cases decide (j ∈ A)
    · ext ℓ
      · rfl
      · dsimp only; ring
      · dsimp only; simp
    · ext ℓ
      · rfl
      · dsimp only; simp
      · dsimp only; simp

private theorem step_listed_shared {L_p W : Type*} [Fintype L_p] [DecidableEq L_p]
    [CommRing W] {m : ℕ} (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W)
    (j j' : Fin (m + 1)) (hjj' : j'.val = j.val + 1)
    (hAj : (A.filter (· ≤ j)).Nonempty) (hj : j ∈ A) (hj' : j' ∈ A) :
    stepVecG (z j') (η j') V ν
      (stepVecO (decide (j ∈ A)) (decide (j' ∈ A)) (z j) (z j') V ν
        (expectedAfterG z η A V ν j)) =
      expectedAfterG z η A V ν j' := by
  have hAins : A.filter (· ≤ j') = insert j' (A.filter (· ≤ j)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
    constructor
    · rintro ⟨hxA, hle⟩
      by_cases heq : x.val = j'.val
      · exact Or.inl heq
      · exact Or.inr ⟨hxA, by omega⟩
    · rintro (heq | ⟨hxA, hle⟩)
      · have hxj' : x = j' := Fin.ext heq
        subst hxj'
        exact ⟨hj', le_rfl⟩
      · exact ⟨hxA, by omega⟩
  have hAj' : (A.filter (· ≤ j')).Nonempty := ⟨j', Finset.mem_filter.mpr ⟨hj', le_rfl⟩⟩
  let aMin := (A.filter (· ≤ j)).min' hAj
  let cMax := (A.filter (· ≤ j)).max' hAj
  have haMin_j : (A.filter (· ≤ j)).min' hAj = aMin := rfl
  have hcMax_j_def : (A.filter (· ≤ j)).max' hAj = cMax := rfl
  have hmin_eq : (A.filter (· ≤ j')).min' hAj' = aMin := by
    apply le_antisymm
    · exact Finset.min'_le _ aMin (by rw [hAins]; exact Finset.mem_insert_of_mem (Finset.min'_mem _ hAj))
    · apply Finset.le_min'
      intro x hx
      rw [hAins] at hx
      rcases Finset.mem_insert.mp hx with rfl | hxj
      · have hle : aMin ≤ j := (Finset.mem_filter.mp (Finset.min'_mem _ hAj)).2
        exact le_trans hle (Fin.le_def.mpr (by omega))
      · exact Finset.min'_le _ x hxj
  have hcMax_j : cMax = j := by
    apply le_antisymm
    · exact (Finset.mem_filter.mp (Finset.max'_mem (A.filter (· ≤ j)) hAj)).2
    · exact Finset.le_max' (A.filter (· ≤ j)) j (Finset.mem_filter.mpr ⟨hj, le_rfl⟩)
  have hcMax_j' : (A.filter (· ≤ j')).max' hAj' = j' := by
    apply le_antisymm
    · exact (Finset.mem_filter.mp (Finset.max'_mem (A.filter (· ≤ j')) hAj')).2
    · exact Finset.le_max' (A.filter (· ≤ j')) j' (Finset.mem_filter.mpr ⟨hj', le_rfl⟩)
  have hruns_eq : (runStarts A).filter (· ≤ j') = (runStarts A).filter (· ≤ j) := by
    ext x
    simp only [Finset.mem_filter, runStarts, Fin.le_def]
    constructor
    · rintro ⟨⟨hxA, hnr⟩, hle⟩
      refine ⟨⟨hxA, hnr⟩, ?_⟩
      by_contra hgt
      have hxj' : x = j' := Fin.ext (by omega)
      exact hnr j hj (by rw [hxj', hjj'])
    · rintro ⟨h, hle⟩
      exact ⟨h, by omega⟩
  have hgap_eq :
      (Finset.univ \ A).filter (fun x => aMin < x ∧ x < j') =
        (Finset.univ \ A).filter (fun x => aMin < x ∧ x < j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Fin.lt_def]
    constructor
    · rintro ⟨hxnot, h1, h2⟩
      refine ⟨hxnot, h1, ?_⟩
      by_contra hge
      have hxj : x = j := Fin.ext (by omega)
      exact hxnot (hxj ▸ hj)
    · rintro ⟨hxnot, h1, h2⟩
      exact ⟨hxnot, h1, by omega⟩
  have hcore_eq : coreAux z η A V ν aMin j' j' = coreAux z η A V ν aMin cMax j := by
    unfold coreAux
    rw [hruns_eq, hcMax_j, hgap_eq]
  simp only [decide_eq_true hj, decide_eq_true hj']
  unfold expectedAfterG
  dsimp only
  simp only [dif_pos hAj, dif_pos hAj', haMin_j, hcMax_j_def, hmin_eq, hcMax_j', if_pos hj, if_pos hj']
  by_cases hconst : ∀ i ∈ A.filter (· ≤ j), z i = z aMin
  · have hzj : z j = z aMin := hconst j (Finset.mem_filter.mpr ⟨hj, le_rfl⟩)
    by_cases hzj' : z j' = z aMin
    · have hconst' : ∀ i ∈ A.filter (· ≤ j'), z i = z aMin := by
        intro i hi
        rw [hAins] at hi
        rcases Finset.mem_insert.mp hi with rfl | hij
        · exact hzj'
        · exact hconst i hij
      simp only [if_pos hconst, if_pos hconst', hcore_eq]
      unfold stepVecO stepVecG
      ext ℓ
      · rfl
      · dsimp only; ring
      · dsimp only; simp [lineInd, hzj, hzj']
    · have hconst' : ¬ ∀ i ∈ A.filter (· ≤ j'), z i = z aMin := by
        intro hc
        exact hzj' (hc j' (Finset.mem_filter.mpr ⟨hj', le_rfl⟩))
      simp only [if_pos hconst, if_neg hconst']
      unfold stepVecO stepVecG
      have hne_jj' : z j ≠ z j' := fun heq => hzj' (heq.symm.trans hzj)
      ext ℓ
      · rfl
      · dsimp only; ring
      · dsimp only; simp [lineInd, hne_jj']
  · have hconst' : ¬ ∀ i ∈ A.filter (· ≤ j'), z i = z aMin := by
      intro hc
      exact hconst fun i hi => hc i (by rw [hAins]; exact Finset.mem_insert_of_mem hi)
    simp only [if_neg hconst, if_neg hconst']
    unfold stepVecO stepVecG
    ext ℓ
    · rfl
    · dsimp only; ring
    · dsimp only; simp

private theorem step_listed_reentry {L_p W : Type*} [Fintype L_p] [DecidableEq L_p]
    [CommRing W] {m : ℕ} (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W)
    (j j' : Fin (m + 1)) (hjj' : j'.val = j.val + 1)
    (hAj : (A.filter (· ≤ j)).Nonempty) (hj : j ∉ A) (hj' : j' ∈ A) :
    stepVecG (z j') (η j') V ν
      (stepVecO (decide (j ∈ A)) (decide (j' ∈ A)) (z j) (z j') V ν
        (expectedAfterG z η A V ν j)) =
      expectedAfterG z η A V ν j' := by
  have hAins : A.filter (· ≤ j') = insert j' (A.filter (· ≤ j)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
    constructor
    · rintro ⟨hxA, hle⟩
      by_cases heq : x.val = j'.val
      · exact Or.inl heq
      · exact Or.inr ⟨hxA, by omega⟩
    · rintro (heq | ⟨hxA, hle⟩)
      · have hxj' : x = j' := Fin.ext heq
        subst hxj'
        exact ⟨hj', le_rfl⟩
      · exact ⟨hxA, by omega⟩
  have hAj' : (A.filter (· ≤ j')).Nonempty := ⟨j', Finset.mem_filter.mpr ⟨hj', le_rfl⟩⟩
  let aMin := (A.filter (· ≤ j)).min' hAj
  let cMax := (A.filter (· ≤ j)).max' hAj
  have haMin_j : (A.filter (· ≤ j)).min' hAj = aMin := rfl
  have hcMax_j_def : (A.filter (· ≤ j)).max' hAj = cMax := rfl
  have hmin_eq : (A.filter (· ≤ j')).min' hAj' = aMin := by
    apply le_antisymm
    · exact Finset.min'_le _ aMin (by rw [hAins]; exact Finset.mem_insert_of_mem (Finset.min'_mem _ hAj))
    · apply Finset.le_min'
      intro x hx
      rw [hAins] at hx
      rcases Finset.mem_insert.mp hx with rfl | hxj
      · have hle : aMin ≤ j := (Finset.mem_filter.mp (Finset.min'_mem _ hAj)).2
        exact le_trans hle (Fin.le_def.mpr (by omega))
      · exact Finset.min'_le _ x hxj
  have hcMax_j' : (A.filter (· ≤ j')).max' hAj' = j' := by
    apply le_antisymm
    · exact (Finset.mem_filter.mp (Finset.max'_mem (A.filter (· ≤ j')) hAj')).2
    · exact Finset.le_max' (A.filter (· ≤ j')) j' (Finset.mem_filter.mpr ⟨hj', le_rfl⟩)
  have haMin_runs : aMin ∈ (runStarts A).filter (· ≤ j) := by
    have hmem := Finset.min'_mem _ hAj
    obtain ⟨haA, hale⟩ := Finset.mem_filter.mp hmem
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haA, ?_⟩, hale⟩
    intro i hi heq
    have hale_val : aMin.val ≤ j.val := Fin.le_def.mp hale
    have hilej : i ≤ j := Fin.le_def.mpr (by omega)
    have hmin_le : aMin.val ≤ i.val :=
      Fin.le_def.mp (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨hi, hilej⟩))
    omega
  have hj'_runs : j' ∈ runStarts A := by
    refine Finset.mem_filter.mpr ⟨hj', ?_⟩
    intro i hi heq
    have hij : i = j := Fin.ext (by omega)
    exact hj (hij ▸ hi)
  have hruns_ins :
      (runStarts A).filter (· ≤ j') = insert j' ((runStarts A).filter (· ≤ j)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
    constructor
    · rintro ⟨hxr, hle⟩
      by_cases heq : x.val = j'.val
      · exact Or.inl heq
      · exact Or.inr ⟨hxr, by omega⟩
    · rintro (heq | ⟨hxr, hle⟩)
      · have hxj' : x = j' := Fin.ext heq
        subst hxj'
        exact ⟨hj'_runs, le_rfl⟩
      · exact ⟨hxr, by omega⟩
  have hj'_nruns : j' ∉ (runStarts A).filter (· ≤ j) := by
    simp only [Finset.mem_filter, Fin.le_def]
    omega
  have hr_succ :
      ((runStarts A).filter (· ≤ j')).card - 1 =
        (((runStarts A).filter (· ≤ j)).card - 1) + 1 := by
    have hpos : 1 ≤ ((runStarts A).filter (· ≤ j)).card :=
      Finset.card_pos.mpr ⟨aMin, haMin_runs⟩
    rw [hruns_ins, Finset.card_insert_of_notMem hj'_nruns]
    omega
  have haMin_le_cMax : aMin ≤ cMax :=
    Finset.min'_le _ cMax (Finset.max'_mem _ hAj)
  have hcMax_A : cMax ∈ A := (Finset.mem_filter.mp (Finset.max'_mem _ hAj)).1
  have hcMax_le_j : cMax ≤ j := (Finset.mem_filter.mp (Finset.max'_mem _ hAj)).2
  have hgap_split :
      (Finset.univ \ A).filter (fun x => aMin < x ∧ x < j') =
        (Finset.univ \ A).filter (fun x => aMin < x ∧ x < cMax) ∪
          Finset.univ.filter (fun x => cMax < x ∧ x ≤ j) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxnotA, hax, hxj'⟩
      have hle_j : x ≤ j := by
        simp only [Fin.le_def, Fin.lt_def] at hxj' ⊢; omega
      rcases lt_trichotomy x cMax with hlt | rfl | hgt
      · exact Or.inl ⟨hxnotA, hax, hlt⟩
      · exact (hxnotA hcMax_A).elim
      · exact Or.inr ⟨hgt, hle_j⟩
    · rintro (⟨hxnotA, hax, hxc⟩ | ⟨hcx, hxj⟩)
      · refine ⟨hxnotA, hax, lt_of_lt_of_le hxc ?_⟩
        exact le_trans hcMax_le_j (Fin.le_def.mpr (by omega))
      · refine ⟨?_, lt_of_le_of_lt haMin_le_cMax hcx, ?_⟩
        · intro hxA
          exact not_lt_of_ge (Finset.le_max' (A.filter (· ≤ j)) x (Finset.mem_filter.mpr ⟨hxA, hxj⟩)) hcx
        · simp only [Fin.le_def, Fin.lt_def] at hxj ⊢; omega
  have hgap_disj :
      Disjoint ((Finset.univ \ A).filter (fun x => aMin < x ∧ x < cMax))
        (Finset.univ.filter (fun x => cMax < x ∧ x ≤ j)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact lt_asymm hx1.2.2 hx2.2.1
  simp only [decide_eq_false hj, decide_eq_true hj']
  unfold expectedAfterG
  dsimp only
  simp only [dif_pos hAj, dif_pos hAj', haMin_j, hcMax_j_def, hmin_eq, hcMax_j', if_neg hj, if_pos hj']
  by_cases hconst : ∀ i ∈ A.filter (· ≤ j), z i = z aMin
  · by_cases hzj' : z j' = z aMin
    · have hconst' : ∀ i ∈ A.filter (· ≤ j'), z i = z aMin := by
        intro i hi
        rw [hAins] at hi
        rcases Finset.mem_insert.mp hi with rfl | hij
        · exact hzj'
        · exact hconst i hij
      simp only [if_pos hconst, if_pos hconst']
      unfold stepVecO stepVecG coreAux
      ext ℓ
      · rfl
      · dsimp only; ring
      · dsimp only
        simp only [hzj', ↓reduceIte, zero_mul, zero_add, Finset.sum_const_zero, add_zero]
        rw [hr_succ, pow_succ, hgap_split, Finset.prod_union hgap_disj]
        ring
    · have hconst' : ¬ ∀ i ∈ A.filter (· ≤ j'), z i = z aMin := by
        intro hc
        exact hzj' (hc j' (Finset.mem_filter.mpr ⟨hj', le_rfl⟩))
      simp only [if_pos hconst, if_neg hconst']
      unfold stepVecO stepVecG
      ext ℓ
      · rfl
      · dsimp only; ring
      · dsimp only; simp [hzj']
  · have hconst' : ¬ ∀ i ∈ A.filter (· ≤ j'), z i = z aMin := by
      intro hc
      exact hconst fun i hi => hc i (by rw [hAins]; exact Finset.mem_insert_of_mem hi)
    simp only [if_neg hconst, if_neg hconst']
    unfold stepVecO stepVecG
    ext ℓ
    · rfl
    · dsimp only; ring
    · dsimp only; simp

theorem vecAfterG_eq_expectedAfterG {L_p W : Type*} [Fintype L_p] [DecidableEq L_p]
    [CommRing W] (m : ℕ) (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W) (k : ℕ) (hk : k ≤ m) :
    vecAfterG m z η A V ν k hk = expectedAfterG z η A V ν ⟨k, by omega⟩ := by
  induction k with
  | zero => exact vecAfterG_zero m z η A V ν
  | succ k ih =>
      simp only [vecAfterG, ih (by omega)]
      let j : Fin (m + 1) := ⟨k, by omega⟩
      let j' : Fin (m + 1) := ⟨k + 1, by omega⟩
      have hjj' : j'.val = j.val + 1 := rfl
      by_cases hAj : (A.filter (· ≤ j)).Nonempty
      · by_cases hj' : j' ∈ A
        · by_cases hj : j ∈ A
          · exact step_listed_shared z η A V ν j j' hjj' hAj hj hj'
          · exact step_listed_reentry z η A V ν j j' hjj' hAj hj hj'
        · exact step_listed_not_next z η A V ν j j' hjj' hAj hj'
      · by_cases hj' : j' ∈ A
        · exact step_unlisted_to_listed z η A V ν j j' hjj' hAj hj'
        · exact step_unlisted_to_unlisted z η A V ν j j' hjj' hAj hj'

/-- One-prime operator chain sum equals `traceAuxWeight` identically for all walk lengths `m`. -/
theorem primeWalkSum_eq_traceAuxWeight {L_p W : Type*} [Fintype L_p] [DecidableEq L_p]
    [CommRing W] (m : ℕ) (z : Fin (m + 1) → L_p) (η : Fin (m + 1) → W)
    (A : Finset (Fin (m + 1))) (V : Wˣ) (ν : W) (ϑ : Wˣ) :
    primeWalkSum m z η A V ν ϑ = traceAuxWeight z η A ν V ϑ := by
  rw [primeWalkSum_eq_vecAfterG, vecAfterG_eq_expectedAfterG]
  let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hfilter_all : ∀ (S : Finset (Fin (m + 1))), S.filter (· ≤ last) = S := by
    intro S
    ext x
    simp only [Finset.mem_filter, and_iff_left_iff_imp, Fin.le_def, last]
    intro _
    omega
  change (expectedAfterG z η A V ν last).unused + (expectedAfterG z η A V ν last).spent =
    traceAuxWeight z η A ν V ϑ
  unfold expectedAfterG traceAuxWeight
  dsimp only
  simp only [hfilter_all]
  by_cases hA : A.Nonempty
  · simp only [dif_pos hA]
    by_cases hconst : ∀ i ∈ A, z i = z (A.min' hA)
    · simp only [if_pos hconst]
      unfold listedAuxWeight coreAux preAux
      dsimp only
      simp_rw [theta_append_cancel, theta_remove_cancel, hfilter_all]
      by_cases hlast : last ∈ A
      · simp only [if_pos hlast, zero_add]
        have hcMax_last : A.max' hA = last := by
          apply le_antisymm
          · exact Fin.le_def.mpr (by simp [last]; omega)
          · exact Finset.le_max' A last hlast
        have hsuf_empty : Finset.univ.filter (fun h => A.max' hA < h) = ∅ := by
          rw [hcMax_last]
          ext h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Fin.lt_def, last]
          omega
        rw [hsuf_empty, Finset.sum_empty, add_zero, mul_one]
      · simp only [if_neg hlast, zero_add]
        have hsuf_eq :
            Finset.univ.filter (fun h => A.max' hA < h ∧ h ≤ last) =
              Finset.univ.filter (fun h => A.max' hA < h) := by
          ext h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp,
            Fin.le_def, last]
          intro _
          omega
        rw [hsuf_eq]
    · simp only [if_neg hconst, add_zero]
  · simp only [dif_neg hA]
    unfold unlistedAuxWeight
    simp_rw [theta_append_cancel, theta_remove_cancel]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    have hc_eq :
        Finset.univ.filter (fun c => a < c ∧ c ≤ last) =
          Finset.univ.filter (fun c => a < c) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp,
        Fin.le_def, last]
      intro _
      omega
    rw [hc_eq]

/-! ### Global Multi-Prime Operator Matrix Element `⟨b, G_0 O_0 ⋯ O_{m-1} G_m b⟩_distinct` -/

/-- Global memory Finset corresponding to a per-prime local-state tuple `st`. -/
def memOf {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (st : (p : P) → LocalState (Line p)) : Finset (Sigma Line) :=
  Finset.univ.biUnion fun p =>
    match st p with
    | .inMem ℓ => {⟨p, ℓ⟩}
    | _ => ∅

/-- Global used-primes Finset corresponding to a per-prime local-state tuple `st`. -/
def usedOf {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (st : (p : P) → LocalState (Line p)) : Finset P :=
  Finset.univ.filter fun p => st p ≠ .unused

theorem mem_memOf {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (st : (p : P) → LocalState (Line p)) (x : Sigma Line) :
    x ∈ memOf st ↔ st x.1 = .inMem x.2 := by
  rcases x with ⟨p, ℓ⟩
  simp only [memOf, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq⟩
    cases hst : st q with
    | unused => simp [hst] at hq
    | spent => simp [hst] at hq
    | inMem ℓ' =>
        simp only [hst, Finset.mem_singleton] at hq
        rcases Sigma.mk.inj_iff.mp hq.symm with ⟨rfl, hℓ⟩
        cases hℓ
        exact hst
  · intro hp
    exact ⟨p, by simp [hp]⟩

theorem mem_usedOf {P : Type*} [Fintype P] [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (st : (p : P) → LocalState (Line p)) (p : P) :
    p ∈ usedOf st ↔ st p ≠ .unused := by
  simp [usedOf]

/-- Exact global `G_j` transition operator (Lü–Wang–Wu p. 48) with distinct fresh ordered appends:
sums over all subsets `rm` of matching memory entries and all sets `app` of unused primes together
with all `(app.card)!` tuple orderings weighted by `(app.card ! )⁻¹`. -/
def applyGlobalG {P W : Type*} [Fintype P] [DecidableEq P] [Field W]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (z_j : (p : P) → Line p) (η_j : W) (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (cont : Finset (Sigma Line) → Finset P → W)
    (mem : Finset (Sigma Line)) (used : Finset P) : W :=
  let matchSet := mem.filter (fun x => x.2 = z_j x.1)
  let freeSet := Finset.univ \ used
  ∑ rm ∈ matchSet.powerset,
    ((-η_j * ((ϑ⁻¹ : Wˣ) : W)) ^ rm.card *
      (((1 - η_j) * ((ϑ⁻¹ : Wˣ) : W) ^ 2) ^ (matchSet \ rm).card)) *
    ∑ app ∈ freeSet.powerset,
      (((app.card.factorial : W)⁻¹ *
        ∑ order : Fin app.card ≃ ↥app,
          ∏ i : Fin app.card,
            (-η_j * (V (order i : P) : W) * ν (order i : P) * ((ϑ⁻¹ : Wˣ) : W))) *
        cont ((mem \ rm) ∪ app.biUnion (fun p => {⟨p, z_j p⟩})) (used ∪ app))

/-- Exact global `O_e` transition operator (Lü–Wang–Wu p. 48) from list `L` at `j` to `L'` at `j'`:
checks shared-prime line agreement, sums over all departing deposit subsets `dep ⊆ L \ L'` and all
entering return subsets `ret ⊆ L' \ L` drawn strictly from **pre-existing** memory `mem` (so a pair
deposited during `O_e` cannot supply a return during the same `O_e`), requires fresh entries
`(L' \ L) \ ret` to be unused, and weights by `ϑ^{hs + ht} * (∏_{ret} V_p⁻¹) * (∏_{fresh} ν_p)`. -/
def applyGlobalO {P W : Type*} [Fintype P] [DecidableEq P] [CommRing W]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (L L' : Finset P) (z_j z_j' : (p : P) → Line p)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (cont : Finset (Sigma Line) → Finset P → W)
    (mem : Finset (Sigma Line)) (used : Finset P) : W :=
  if ∀ p ∈ L ∩ L', z_j p = z_j' p then
    let hs := (mem.filter (fun x => x.2 = z_j x.1)).card
    ∑ dep ∈ (L \ L').powerset,
      let mem1 := mem ∪ dep.biUnion (fun p => {⟨p, z_j p⟩})
      ∑ ret ∈ (L' \ L).powerset,
        if (∀ p ∈ ret, (⟨p, z_j' p⟩ : Sigma Line) ∈ mem) ∧
           (∀ p ∈ (L' \ L) \ ret, p ∉ used) then
          let mem2 := mem1 \ ret.biUnion (fun p => {⟨p, z_j' p⟩})
          let ht := (mem2.filter (fun x => x.2 = z_j' x.1)).card
          ((ϑ : W) ^ (hs + ht)) *
            (∏ p ∈ ret, (((V p)⁻¹ : Wˣ) : W)) *
            (∏ p ∈ (L' \ L) \ ret, ν p) *
            cont mem2 (used ∪ ((L' \ L) \ ret))
        else 0
  else 0

/-- Right-to-left global operator chain `G_{m-rem} O_{m-rem} ⋯ G_m` terminating in empty memory. -/
def globalChainFrom {P W : Type*} [Fintype P] [DecidableEq P] [Field W]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (m : ℕ) (lists : Fin (m + 1) → Finset P)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ) :
    (rem : ℕ) → rem ≤ m → Finset (Sigma Line) → Finset P → W
  | 0, _ =>
      let j : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      applyGlobalG (fun p => z p j) (η j) V ν ϑ (fun mem _ => if mem = ∅ then 1 else 0)
  | r + 1, hr =>
      let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
      let j' : Fin (m + 1) := ⟨m - r, by omega⟩
      applyGlobalG (fun p => z p j) (η j) V ν ϑ
        (applyGlobalO (lists j) (lists j') (fun p => z p j) (fun p => z p j') V ν ϑ
          (globalChainFrom m lists z η V ν ϑ r (by omega)))

/-- The distinct-selection matrix element `⟨b, G_0 O_0 G_1 ⋯ O_{m-1} G_m b⟩_distinct` on a fixed
vertex-and-list trace `(lists, z)`, starting from empty initial memory `∅` and initial list
`lists 0` weighted by `∏_{p ∈ lists 0} ν_p`, and projecting onto empty final memory `∅`. -/
def globalDistinctMatrixElement {P W : Type*} [Fintype P] [DecidableEq P] [Field W]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    {m : ℕ} (lists : Fin (m + 1) → Finset P)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ) : W :=
  let j₀ : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  (∏ p ∈ lists j₀, ν p) *
    globalChainFrom m lists z η V ν ϑ m (Nat.le_refl m) ∅ (lists j₀)

private theorem sum_powerset_image_of_inj {α β W : Type*} [DecidableEq α] [DecidableEq β]
    [AddCommMonoid W] (s : Finset α) (e : α → β)
    (hinj : Function.Injective e) (F : Finset β → W) :
    ∑ v ∈ (s.image e).powerset, F v = ∑ u ∈ s.powerset, F (u.image e) := by
  symm
  refine Finset.sum_bij (fun u _ => u.image e) ?_ ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hu))
  · intro u₁ _ u₂ _ heq
    dsimp only at heq
    ext a
    constructor <;> intro ha
    · have hmem : e a ∈ u₂.image e := by
        rw [← heq]
        exact Finset.mem_image_of_mem e ha
      rcases Finset.mem_image.mp hmem with ⟨b, hb, hba⟩
      exact hinj hba ▸ hb
    · have hmem : e a ∈ u₁.image e := by
        rw [heq]
        exact Finset.mem_image_of_mem e ha
      rcases Finset.mem_image.mp hmem with ⟨b, hb, hba⟩
      exact hinj hba ▸ hb
  · intro v hv
    refine ⟨s.filter (fun a => e a ∈ v), Finset.mem_powerset.mpr (Finset.filter_subset _ s), ?_⟩
    ext b
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, heb⟩, rfl⟩; exact heb
    · intro hbv
      rcases Finset.mem_image.mp (Finset.mem_powerset.mp hv hbv) with ⟨a, has, rfl⟩
      exact ⟨a, ⟨has, hbv⟩, rfl⟩
  · intros; rfl

theorem applyGlobalG_prod {P W : Type*} [Fintype P] [DecidableEq P] [Field W] [CharZero W]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (L : Finset P) (z_j : (p : P) → Line p) (η_j : W) (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (cont : Finset (Sigma Line) → Finset P → W)
    (f : (p : P) → LocalState (Line p) → W)
    (hcont : ∀ st : (p : P) → LocalState (Line p),
      (∀ p ∈ L, st p = .spent) → cont (memOf st) (usedOf st) = ∏ p : P, f p (st p))
    (st : (p : P) → LocalState (Line p)) (hst : ∀ p ∈ L, st p = .spent) :
    applyGlobalG z_j η_j V ν ϑ cont (memOf st) (usedOf st) =
      ∏ p : P, localG (z_j p) η_j (V p) (ν p) ϑ (f p) (st p) := by
  unfold applyGlobalG
  let emb : P → Sigma Line := fun p => ⟨p, z_j p⟩
  have hemb : Function.Injective emb := fun p q h => (Sigma.mk.inj_iff.mp h).1
  let M : Finset P := Finset.univ.filter fun p => st p = .inMem (z_j p)
  let F : Finset P := Finset.univ.filter fun p => st p = .unused
  let R : Finset P := Finset.univ.filter fun p => st p ≠ .inMem (z_j p) ∧ st p ≠ .unused
  have hmatch_eq : (memOf st).filter (fun x => x.2 = z_j x.1) = M.image emb := by
    ext ⟨p, ℓ⟩
    simp only [Finset.mem_filter, mem_memOf, M, Finset.mem_image, Finset.mem_univ, true_and, emb]
    constructor
    · rintro ⟨hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨q, hq, hmk⟩
      rcases Sigma.mk.inj_iff.mp hmk with ⟨rfl, hℓ⟩
      cases hℓ
      exact ⟨hq, rfl⟩
  have hfree_eq : Finset.univ \ usedOf st = F := by
    ext p
    simp [usedOf, F]
  rw [hmatch_eq, hfree_eq, sum_powerset_image_of_inj M emb hemb]
  have hdisj_MF : Disjoint M F := by
    rw [Finset.disjoint_left]
    intro p hpM hpF
    simp only [M, F, Finset.mem_filter] at hpM hpF
    have hbad := hpM.2.symm.trans hpF.2
    cases hbad
  have hdisj_MR : Disjoint M R := by
    rw [Finset.disjoint_left]
    intro p hpM hpR
    simp only [M, R, Finset.mem_filter] at hpM hpR
    exact hpR.2.1 hpM.2
  have hdisj_FR : Disjoint F R := by
    rw [Finset.disjoint_left]
    intro p hpF hpR
    simp only [F, R, Finset.mem_filter] at hpF hpR
    exact hpR.2.2 hpF.2
  have huniv_split : (Finset.univ : Finset P) = (M ∪ F) ∪ R := by
    ext p
    simp only [M, F, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hinner : ∀ u ∈ M.powerset, ∀ app ∈ F.powerset,
      let st' : (p : P) → LocalState (Line p) := fun p =>
        if p ∈ u then .spent
        else if p ∈ app then .inMem (z_j p)
        else st p
      (∀ p ∈ L, st' p = .spent) ∧
      ((memOf st \ u.image emb) ∪ app.biUnion (fun p => {⟨p, z_j p⟩})) = memOf st' ∧
      (usedOf st ∪ app) = usedOf st' := by
    intro u hu app happ
    have huM := Finset.mem_powerset.mp hu
    have happF := Finset.mem_powerset.mp happ
    refine ⟨?_, ?_, ?_⟩
    · intro p hpL
      have hpS := hst p hpL
      have hpu : p ∉ u := fun h => by
        have hm := (Finset.mem_filter.mp (huM h)).2
        rw [hpS] at hm; cases hm
      have hpapp : p ∉ app := fun h => by
        have hm := (Finset.mem_filter.mp (happF h)).2
        rw [hpS] at hm; cases hm
      simp [hpu, hpapp, hpS]
    · ext ⟨p, ℓ⟩
      simp only [Finset.mem_union, Finset.mem_sdiff, mem_memOf, Finset.mem_image,
        Finset.mem_biUnion, Finset.mem_singleton, emb]
      by_cases hpu : p ∈ u
      · have hpM : st p = .inMem (z_j p) := (Finset.mem_filter.mp (huM hpu)).2
        have hpapp : p ∉ app := fun ha =>
          Finset.disjoint_left.mp hdisj_MF (huM hpu) (happF ha)
        simp only [hpu, ↓reduceIte, reduceCtorEq, iff_false, not_or, not_and, not_exists]
        refine ⟨?_, ?_⟩
        · intro hst_p hall
          rw [hpM] at hst_p
          cases LocalState.inMem.inj hst_p
          exact hall p hpu rfl
        · intro q hq hmk
          rcases Sigma.mk.inj_iff.mp hmk.symm with ⟨rfl, _⟩
          exact hpapp hq
      · by_cases hpapp : p ∈ app
        · have hpF : st p = .unused := (Finset.mem_filter.mp (happF hpapp)).2
          simp only [hpu, hpapp, ↓reduceIte, LocalState.inMem.injEq, hpF, reduceCtorEq,
            false_and, false_or]
          constructor
          · rintro ⟨q, hq, hmk⟩
            rcases Sigma.mk.inj_iff.mp hmk.symm with ⟨rfl, hℓ⟩
            cases hℓ; rfl
          · rintro rfl
            exact ⟨p, hpapp, rfl⟩
        · simp only [hpu, hpapp, ↓reduceIte]
          constructor
          · rintro (⟨hst_p, _⟩ | ⟨q, hq, hmk⟩)
            · exact hst_p
            · rcases Sigma.mk.inj_iff.mp hmk.symm with ⟨rfl, _⟩
              exact (hpapp hq).elim
          · intro hst_p
            refine Or.inl ⟨hst_p, ?_⟩
            rintro ⟨q, hq, hmk⟩
            rcases Sigma.mk.inj_iff.mp hmk with ⟨rfl, _⟩
            exact hpu hq
    · ext p
      simp only [Finset.mem_union, mem_usedOf, ne_eq]
      by_cases hpu : p ∈ u
      · have hpM : st p = .inMem (z_j p) := (Finset.mem_filter.mp (huM hpu)).2
        simp [hpu, hpM]
      · by_cases hpapp : p ∈ app
        · simp [hpu, hpapp]
        · simp [hpu, hpapp]
  have hsum_eq :
      (∑ u ∈ M.powerset,
        ((-η_j * ((ϑ⁻¹ : Wˣ) : W)) ^ (u.image emb).card *
          (((1 - η_j) * ((ϑ⁻¹ : Wˣ) : W) ^ 2) ^ (M.image emb \ u.image emb).card)) *
        ∑ app ∈ F.powerset,
          (((app.card.factorial : W)⁻¹ *
            ∑ order : Fin app.card ≃ ↥app,
              ∏ i : Fin app.card,
                (-η_j * (V (order i : P) : W) * ν (order i : P) * ((ϑ⁻¹ : Wˣ) : W))) *
            cont ((memOf st \ u.image emb) ∪ app.biUnion (fun p => {⟨p, z_j p⟩}))
              (usedOf st ∪ app))) =
      (∑ u ∈ M.powerset,
        (∏ p ∈ u, (-η_j * ((ϑ⁻¹ : Wˣ) : W)) * f p .spent) *
        (∏ p ∈ M \ u, ((1 - η_j) * ((ϑ⁻¹ : Wˣ) : W) ^ 2) * f p (.inMem (z_j p)))) *
      (∑ app ∈ F.powerset,
        (∏ p ∈ app, (-η_j * (V p : W) * ν p * ((ϑ⁻¹ : Wˣ) : W)) * f p (.inMem (z_j p))) *
        (∏ p ∈ F \ app, f p .unused)) *
      (∏ p ∈ R, f p (st p)) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    have huM := Finset.mem_powerset.mp hu
    have hcard_u : (u.image emb).card = u.card := Finset.card_image_of_injective u hemb
    have hsdiff_img : M.image emb \ u.image emb = (M \ u).image emb := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, haM, rfl⟩, hnu⟩
        exact ⟨a, ⟨haM, fun hau => hnu ⟨a, hau, rfl⟩⟩, rfl⟩
      · rintro ⟨a, ⟨haM, hnau⟩, rfl⟩
        refine ⟨⟨a, haM, rfl⟩, ?_⟩
        rintro ⟨b, hbu, hbe⟩
        exact hnau (hemb hbe ▸ hbu)
    have hcard_mu : (M.image emb \ u.image emb).card = (M \ u).card := by
      rw [hsdiff_img, Finset.card_image_of_injective _ hemb]
    rw [hcard_u, hcard_mu, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro app happ
    have happF := Finset.mem_powerset.mp happ
    rw [orderedAppend_average app (fun p => -η_j * (V p : W) * ν p * ((ϑ⁻¹ : Wˣ) : W))]
    obtain ⟨hst', hmem_eq, hused_eq⟩ := hinner u hu app happ
    rw [hmem_eq, hused_eq, hcont _ hst']
    let st' : (p : P) → LocalState (Line p) := fun p =>
      if p ∈ u then .spent
      else if p ∈ app then .inMem (z_j p)
      else st p
    have hprod_split :
        (∏ p : P, f p (st' p)) =
          ((∏ p ∈ u, f p .spent) * (∏ p ∈ M \ u, f p (.inMem (z_j p)))) *
          ((∏ p ∈ app, f p (.inMem (z_j p))) * (∏ p ∈ F \ app, f p .unused)) *
          (∏ p ∈ R, f p (st p)) := by
      rw [huniv_split, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_MR, hdisj_FR⟩),
        Finset.prod_union hdisj_MF]
      congr 1
      · congr 1
        · rw [← Finset.prod_sdiff huM, mul_comm]
          congr 1
          · apply Finset.prod_congr rfl
            intro p hp
            simp [st', hp]
          · apply Finset.prod_congr rfl
            intro p hp
            obtain ⟨hpM, hpu⟩ := Finset.mem_sdiff.mp hp
            have hpapp : p ∉ app := fun ha =>
              Finset.disjoint_left.mp hdisj_MF hpM (happF ha)
            have hpst : st p = .inMem (z_j p) := (Finset.mem_filter.mp hpM).2
            simp [st', hpu, hpapp, hpst]
        · rw [← Finset.prod_sdiff happF, mul_comm]
          congr 1
          · apply Finset.prod_congr rfl
            intro p hp
            have hpu : p ∉ u := fun h =>
              Finset.disjoint_left.mp hdisj_MF (huM h) (happF hp)
            simp [st', hpu, hp]
          · apply Finset.prod_congr rfl
            intro p hp
            obtain ⟨hpF, hpapp⟩ := Finset.mem_sdiff.mp hp
            have hpu : p ∉ u := fun h =>
              Finset.disjoint_left.mp hdisj_MF (huM h) hpF
            have hpst : st p = .unused := (Finset.mem_filter.mp hpF).2
            simp [st', hpu, hpapp, hpst]
      · apply Finset.prod_congr rfl
        intro p hpR
        have hpu : p ∉ u := fun h => Finset.disjoint_left.mp hdisj_MR (huM h) hpR
        have hpapp : p ∉ app := fun h => Finset.disjoint_left.mp hdisj_FR (happF h) hpR
        simp [st', hpu, hpapp]
    change ((-η_j * ((ϑ⁻¹ : Wˣ) : W)) ^ u.card *
        ((1 - η_j) * ((ϑ⁻¹ : Wˣ) : W) ^ 2) ^ (M \ u).card) *
        ((∏ p ∈ app, (-η_j * (V p : W) * ν p * ((ϑ⁻¹ : Wˣ) : W))) * ∏ p : P, f p (st' p)) = _
    rw [hprod_split]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
    ring
  rw [hsum_eq, ← Finset.prod_add, ← Finset.prod_add]
  rw [huniv_split, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_MR, hdisj_FR⟩),
    Finset.prod_union hdisj_MF]
  congr 1
  · congr 1
    · apply Finset.prod_congr rfl
      intro p hpM
      have hpst : st p = .inMem (z_j p) := (Finset.mem_filter.mp hpM).2
      simp only [hpst, localG, ↓reduceIte]
      ring
    · apply Finset.prod_congr rfl
      intro p hpF
      have hpst : st p = .unused := (Finset.mem_filter.mp hpF).2
      simp only [hpst, localG]
      ring
  · apply Finset.prod_congr rfl
    intro p hpR
    obtain ⟨hneM, hneF⟩ := (Finset.mem_filter.mp hpR).2
    cases hst_p : st p with
    | unused => exact (hneF hst_p).elim
    | spent => simp [localG]
    | inMem ℓ =>
        have hℓ : ℓ ≠ z_j p := fun heq => hneM (heq ▸ hst_p)
        simp [localG, hℓ]

theorem applyGlobalO_prod {P W : Type*} [Fintype P] [DecidableEq P] [CommRing W]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (L L' : Finset P) (z_j z_j' : (p : P) → Line p)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (cont : Finset (Sigma Line) → Finset P → W)
    (f : (p : P) → LocalState (Line p) → W)
    (hcont : ∀ st' : (p : P) → LocalState (Line p),
      (∀ p ∈ L', st' p = .spent) → cont (memOf st') (usedOf st') = ∏ p : P, f p (st' p))
    (st : (p : P) → LocalState (Line p)) (hst : ∀ p ∈ L, st p = .spent) :
    applyGlobalO L L' z_j z_j' V ν ϑ cont (memOf st) (usedOf st) =
      ∏ p : P,
        localO (decide (p ∈ L)) (decide (p ∈ L')) (z_j p) (z_j' p) (V p) (ν p) ϑ (f p) (st p) := by
  let S_both := L ∩ L'
  let S_dep := L \ L'
  let S_ent := L' \ L
  let S_out := Finset.univ \ (L ∪ L')
  have hd12 : Disjoint S_both S_dep := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd13 : Disjoint S_both S_ent := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hd23 : Disjoint S_dep S_ent := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hd14 : Disjoint S_both S_out := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h1).1)
  have hd24 : Disjoint S_dep S_out := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1)
  have hd34 : Disjoint S_ent S_out := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h1).1)
  have huniv4 : (Finset.univ : Finset P) = ((S_both ∪ S_dep) ∪ S_ent) ∪ S_out := by
    ext p
    simp only [S_both, S_dep, S_ent, S_out, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hprod4 : ∀ g : P → W,
      (∏ p : P, g p) =
        ((∏ p ∈ S_both, g p) * (∏ p ∈ S_dep, g p)) * (∏ p ∈ S_ent, g p) * (∏ p ∈ S_out, g p) := by
    intro g
    rw [huniv4,
      Finset.prod_union (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩),
      Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.prod_union hd12]
  have hcard_match : ∀ (s : (p : P) → LocalState (Line p)) (zv : (p : P) → Line p),
      ((memOf s).filter (fun x => x.2 = zv x.1)).card =
        (Finset.univ.filter (fun p => s p = .inMem (zv p))).card := by
    intro s zv
    let emb : P → Sigma Line := fun p => ⟨p, zv p⟩
    have hemb : Function.Injective emb := fun p q h => (Sigma.mk.inj_iff.mp h).1
    have heq : (memOf s).filter (fun x => x.2 = zv x.1) =
        (Finset.univ.filter (fun p => s p = .inMem (zv p))).image emb := by
      ext ⟨p, ℓ⟩
      simp only [Finset.mem_filter, mem_memOf, Finset.mem_image, Finset.mem_univ, true_and, emb]
      constructor
      · rintro ⟨hp, rfl⟩; exact ⟨p, hp, rfl⟩
      · rintro ⟨q, hq, hmk⟩
        rcases Sigma.mk.inj_iff.mp hmk with ⟨rfl, hℓ⟩
        cases hℓ; exact ⟨hq, rfl⟩
    rw [heq, Finset.card_image_of_injective _ hemb]
  unfold applyGlobalO
  by_cases hsh : ∀ p ∈ L ∩ L', z_j p = z_j' p
  · rw [if_pos hsh]
    let ret₀ := S_ent.filter fun p => st p ≠ .unused
    by_cases hent_ok : ∀ p ∈ S_ent, st p ≠ .unused → st p = .inMem (z_j' p)
    · have hret_cond :
          (∀ p ∈ ret₀, (⟨p, z_j' p⟩ : Sigma Line) ∈ memOf st) ∧
            (∀ p ∈ S_ent \ ret₀, p ∉ usedOf st) := by
        constructor
        · intro p hp
          rw [mem_memOf]
          obtain ⟨hpE, hpnu⟩ := Finset.mem_filter.mp hp
          exact hent_ok p hpE hpnu
        · intro p hp
          obtain ⟨_, hpr⟩ := Finset.mem_sdiff.mp hp
          rw [mem_usedOf]
          by_contra hnu
          exact hpr (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hnu⟩)
      have hret_unique : ∀ ret ∈ S_ent.powerset,
          ret ≠ ret₀ →
            ¬ ((∀ p ∈ ret, (⟨p, z_j' p⟩ : Sigma Line) ∈ memOf st) ∧
               (∀ p ∈ S_ent \ ret, p ∉ usedOf st)) := by
        intro ret hret hne ⟨h1, h2⟩
        apply hne
        ext p
        simp only [ret₀, Finset.mem_filter]
        constructor
        · intro hp
          refine ⟨Finset.mem_powerset.mp hret hp, ?_⟩
          have hm := (mem_memOf st ⟨p, z_j' p⟩).mp (h1 p hp)
          rw [hm]; rintro ⟨⟩
        · rintro ⟨hpE, hpnu⟩
          by_contra hpr
          exact h2 p (Finset.mem_sdiff.mpr ⟨hpE, hpr⟩) ((mem_usedOf st p).mpr hpnu)
      have hsum_dep :
          (∑ dep ∈ S_dep.powerset,
            ∑ ret ∈ S_ent.powerset,
              if (∀ p ∈ ret, (⟨p, z_j' p⟩ : Sigma Line) ∈ memOf st) ∧
                 (∀ p ∈ S_ent \ ret, p ∉ usedOf st) then
                let mem1 := memOf st ∪ dep.biUnion (fun p => {⟨p, z_j p⟩})
                let mem2 := mem1 \ ret.biUnion (fun p => {⟨p, z_j' p⟩})
                let ht := (mem2.filter (fun x => x.2 = z_j' x.1)).card
                ((ϑ : W) ^ (((memOf st).filter (fun x => x.2 = z_j x.1)).card + ht)) *
                  (∏ p ∈ ret, (((V p)⁻¹ : Wˣ) : W)) *
                  (∏ p ∈ S_ent \ ret, ν p) *
                  cont mem2 (usedOf st ∪ (S_ent \ ret))
              else 0) =
          (∏ p ∈ S_both, lineInd (z_j p) (z_j' p) * f p .spent) *
          (∑ dep ∈ S_dep.powerset,
            (∏ p ∈ dep, (if z_j p = z_j' p then (ϑ : W) else 1) * f p (.inMem (z_j p))) *
            (∏ p ∈ S_dep \ dep, f p .spent)) *
          (∏ p ∈ S_ent,
            localO false true (z_j p) (z_j' p) (V p) (ν p) ϑ (f p) (st p)) *
          (∏ p ∈ S_out,
            localO false false (z_j p) (z_j' p) (V p) (ν p) ϑ (f p) (st p)) := by
        have hboth_eq :
            (∏ p ∈ S_both, lineInd (z_j p) (z_j' p) * f p .spent) =
              ∏ p ∈ S_both, f p .spent := by
          apply Finset.prod_congr rfl
          intro p hp
          simp [lineInd, hsh p hp]
        rw [hboth_eq]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro dep hdep
        have hdepS := Finset.mem_powerset.mp hdep
        rw [Finset.sum_eq_single ret₀]
        · rw [if_pos hret_cond]
          let st' : (p : P) → LocalState (Line p) := fun p =>
            if p ∈ dep then .inMem (z_j p)
            else if p ∈ L' then .spent
            else st p
          have hst'L' : ∀ p ∈ L', st' p = .spent := by
            intro p hpL'
            have hpdep : p ∉ dep := fun hd => (Finset.mem_sdiff.mp (hdepS hd)).2 hpL'
            simp [st', hpdep, hpL']
          have hmem2_eq :
              ((memOf st ∪ dep.biUnion (fun p => {⟨p, z_j p⟩})) \
                ret₀.biUnion (fun p => {⟨p, z_j' p⟩})) = memOf st' := by
            ext ⟨p, ℓ⟩
            simp only [Finset.mem_sdiff, Finset.mem_union, mem_memOf, Finset.mem_biUnion,
              Finset.mem_singleton]
            by_cases hpdep : p ∈ dep
            · have hpL : p ∈ L := (Finset.mem_sdiff.mp (hdepS hpdep)).1
              have hpnotL' : p ∉ L' := (Finset.mem_sdiff.mp (hdepS hpdep)).2
              have hpret : p ∉ ret₀ := fun hr =>
                hpnotL' (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1
              simp only [st', hpdep, ↓reduceIte, LocalState.inMem.injEq, hst p hpL, reduceCtorEq,
                false_or]
              constructor
              · rintro ⟨⟨q, hq, hmk⟩, _⟩
                rcases Sigma.mk.inj_iff.mp hmk.symm with ⟨rfl, hℓ⟩
                cases hℓ; rfl
              · rintro rfl
                refine ⟨⟨p, hpdep, rfl⟩, ?_⟩
                rintro ⟨q, hq, hmk⟩
                rcases Sigma.mk.inj_iff.mp hmk with ⟨rfl, _⟩
                exact hpret hq
            · by_cases hpL' : p ∈ L'
              · simp only [st', hpdep, hpL', ↓reduceIte, reduceCtorEq, iff_false, not_and,
                  Classical.not_not]
                rintro (hst_p | ⟨q, hq, hmk⟩)
                · have hpnotL : p ∉ L := fun hpL => by
                    rw [hst p hpL] at hst_p; cases hst_p
                  have hpE : p ∈ S_ent := Finset.mem_sdiff.mpr ⟨hpL', hpnotL⟩
                  have hpnu : st p ≠ .unused := by rw [hst_p]; rintro ⟨⟩
                  have heqℓ := hent_ok p hpE hpnu
                  rw [hst_p] at heqℓ
                  cases LocalState.inMem.inj heqℓ
                  exact ⟨p, Finset.mem_filter.mpr ⟨hpE, hpnu⟩, rfl⟩
                · rcases Sigma.mk.inj_iff.mp hmk.symm with ⟨rfl, _⟩
                  exact (hpdep hq).elim
              · have hpret : p ∉ ret₀ := fun hr =>
                  hpL' (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1
                simp only [st', hpdep, hpL', ↓reduceIte]
                constructor
                · rintro ⟨(hst_p | ⟨q, hq, hmk⟩), _⟩
                  · exact hst_p
                  · rcases Sigma.mk.inj_iff.mp hmk.symm with ⟨rfl, _⟩
                    exact (hpdep hq).elim
                · intro hst_p
                  refine ⟨Or.inl hst_p, ?_⟩
                  rintro ⟨q, hq, hmk⟩
                  rcases Sigma.mk.inj_iff.mp hmk with ⟨rfl, _⟩
                  exact hpret hq
          have hused2_eq : usedOf st ∪ (S_ent \ ret₀) = usedOf st' := by
            ext p
            simp only [Finset.mem_union, Finset.mem_sdiff, mem_usedOf, ret₀, Finset.mem_filter,
              ne_eq]
            by_cases hpdep : p ∈ dep
            · have hpL : p ∈ L := (Finset.mem_sdiff.mp (hdepS hpdep)).1
              simp [st', hpdep, hst p hpL]
            · by_cases hpL' : p ∈ L'
              · by_cases hpst : st p = .unused
                · have hpnotL : p ∉ L := fun hpL => by
                    rw [hst p hpL] at hpst; cases hpst
                  simp [st', hpdep, hpL', hpst, S_ent, hpnotL]
                · simp [st', hpdep, hpL', hpst]
              · simp [st', hpdep, hpL', S_ent]
          dsimp only
          rw [hmem2_eq, hused2_eq, hcont st' hst'L', hcard_match st z_j, hcard_match st' z_j',
            pow_add]
          have hpow_hs :
              (ϑ : W) ^ (Finset.univ.filter (fun p => st p = .inMem (z_j p))).card =
                ∏ p : P, if st p = .inMem (z_j p) then (ϑ : W) else 1 := by
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          have hpow_ht :
              (ϑ : W) ^ (Finset.univ.filter (fun p => st' p = .inMem (z_j' p))).card =
                ∏ p : P, if st' p = .inMem (z_j' p) then (ϑ : W) else 1 := by
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          rw [hpow_hs, hpow_ht]
          have hcomb3 :
              ((∏ p : P, if st p = .inMem (z_j p) then (ϑ : W) else 1) *
                (∏ p : P, if st' p = .inMem (z_j' p) then (ϑ : W) else 1)) *
                (∏ p ∈ ret₀, (((V p)⁻¹ : Wˣ) : W)) *
                (∏ p ∈ S_ent \ ret₀, ν p) *
                (∏ p : P, f p (st' p)) =
              (∏ p : P,
                (if st p = .inMem (z_j p) then (ϑ : W) else 1) *
                  (if st' p = .inMem (z_j' p) then (ϑ : W) else 1) * f p (st' p)) *
                ((∏ p ∈ ret₀, (((V p)⁻¹ : Wˣ) : W)) * (∏ p ∈ S_ent \ ret₀, ν p)) := by
            simp only [Finset.prod_mul_distrib]
            ring
          rw [hcomb3, hprod4]
          have h_both :
              (∏ p ∈ S_both,
                (if st p = .inMem (z_j p) then (ϑ : W) else 1) *
                  (if st' p = .inMem (z_j' p) then (ϑ : W) else 1) * f p (st' p)) =
              ∏ p ∈ S_both, f p .spent := by
            apply Finset.prod_congr rfl
            intro p hp
            obtain ⟨hpL, hpL'⟩ := Finset.mem_inter.mp hp
            have hpdep : p ∉ dep := fun hd => (Finset.mem_sdiff.mp (hdepS hd)).2 hpL'
            simp [hst p hpL, st', hpdep, hpL']
          have h_dep :
              (∏ p ∈ S_dep,
                (if st p = .inMem (z_j p) then (ϑ : W) else 1) *
                  (if st' p = .inMem (z_j' p) then (ϑ : W) else 1) * f p (st' p)) =
              (∏ p ∈ dep, (if z_j p = z_j' p then (ϑ : W) else 1) * f p (.inMem (z_j p))) *
                (∏ p ∈ S_dep \ dep, f p .spent) := by
            rw [← Finset.prod_sdiff hdepS, mul_comm]
            congr 1
            · apply Finset.prod_congr rfl
              intro p hp
              have hpL : p ∈ L := (Finset.mem_sdiff.mp (hdepS hp)).1
              simp [hst p hpL, st', hp, LocalState.inMem.injEq]
            · apply Finset.prod_congr rfl
              intro p hp
              obtain ⟨hpD, hpnd⟩ := Finset.mem_sdiff.mp hp
              obtain ⟨hpL, hpnL'⟩ := Finset.mem_sdiff.mp hpD
              simp [hst p hpL, st', hpnd, hpnL']
          have h_ent :
              (∏ p ∈ S_ent,
                (if st p = .inMem (z_j p) then (ϑ : W) else 1) *
                  (if st' p = .inMem (z_j' p) then (ϑ : W) else 1) * f p (st' p)) *
                ((∏ p ∈ ret₀, (((V p)⁻¹ : Wˣ) : W)) * (∏ p ∈ S_ent \ ret₀, ν p)) =
              ∏ p ∈ S_ent,
                localO false true (z_j p) (z_j' p) (V p) (ν p) ϑ (f p) (st p) := by
            have hr0_sub : ret₀ ⊆ S_ent := Finset.filter_subset _ S_ent
            rw [← Finset.prod_sdiff hr0_sub]
            have hmul_ent :
                ((∏ p ∈ S_ent \ ret₀,
                  (if st p = .inMem (z_j p) then (ϑ : W) else 1) *
                    (if st' p = .inMem (z_j' p) then (ϑ : W) else 1) * f p (st' p)) *
                 (∏ p ∈ ret₀,
                  (if st p = .inMem (z_j p) then (ϑ : W) else 1) *
                    (if st' p = .inMem (z_j' p) then (ϑ : W) else 1) * f p (st' p))) *
                ((∏ p ∈ ret₀, (((V p)⁻¹ : Wˣ) : W)) * (∏ p ∈ S_ent \ ret₀, ν p)) =
                (∏ p ∈ S_ent \ ret₀,
                  ((if st p = .inMem (z_j p) then (ϑ : W) else 1) *
                    (if st' p = .inMem (z_j' p) then (ϑ : W) else 1) * f p (st' p)) * ν p) *
                (∏ p ∈ ret₀,
                  ((if st p = .inMem (z_j p) then (ϑ : W) else 1) *
                    (if st' p = .inMem (z_j' p) then (ϑ : W) else 1) * f p (st' p)) *
                    (((V p)⁻¹ : Wˣ) : W)) := by
              simp only [Finset.prod_mul_distrib]
              ring
            rw [hmul_ent]
            rw [← Finset.prod_sdiff hr0_sub (f := fun p =>
              localO false true (z_j p) (z_j' p) (V p) (ν p) ϑ (f p) (st p))]
            congr 1
            · apply Finset.prod_congr rfl
              intro p hp
              obtain ⟨hpE, hpr0⟩ := Finset.mem_sdiff.mp hp
              have hpL' : p ∈ L' := (Finset.mem_sdiff.mp hpE).1
              have hpdep : p ∉ dep := fun hd => (Finset.mem_sdiff.mp (hdepS hd)).2 hpL'
              have hpst : st p = .unused := by
                by_contra hnu
                exact hpr0 (Finset.mem_filter.mpr ⟨hpE, hnu⟩)
              simp only [hpst, st', hpdep, hpL', ↓reduceIte, reduceCtorEq, mul_one, one_mul,
                localO]
              ring
            · apply Finset.prod_congr rfl
              intro p hp
              obtain ⟨hpE, hpnu⟩ := Finset.mem_filter.mp hp
              have hpL' : p ∈ L' := (Finset.mem_sdiff.mp hpE).1
              have hpdep : p ∉ dep := fun hd => (Finset.mem_sdiff.mp (hdepS hd)).2 hpL'
              have hpst : st p = .inMem (z_j' p) := hent_ok p hpE hpnu
              simp only [hpst, st', hpdep, hpL', ↓reduceIte, LocalState.inMem.injEq, reduceCtorEq,
                mul_one, localO]
              ring
          have h_out :
              (∏ p ∈ S_out,
                (if st p = .inMem (z_j p) then (ϑ : W) else 1) *
                  (if st' p = .inMem (z_j' p) then (ϑ : W) else 1) * f p (st' p)) =
              ∏ p ∈ S_out,
                localO false false (z_j p) (z_j' p) (V p) (ν p) ϑ (f p) (st p) := by
            apply Finset.prod_congr rfl
            intro p hp
            have hpnU := (Finset.mem_sdiff.mp hp).2
            have hpL' : p ∉ L' := fun h => hpnU (Finset.mem_union_right _ h)
            have hpdep : p ∉ dep := fun hd =>
              hpnU (Finset.mem_union_left _ (Finset.mem_sdiff.mp (hdepS hd)).1)
            simp only [st', hpdep, hpL', ↓reduceIte]
            cases hst_p : st p <;> simp [localO, LocalState.inMem.injEq]
          rw [h_both, h_dep, h_out]
          calc
            (∏ p ∈ S_both, f p .spent) *
                ((∏ p ∈ dep, (if z_j p = z_j' p then (ϑ : W) else 1) * f p (.inMem (z_j p))) *
                  ∏ p ∈ S_dep \ dep, f p .spent) *
                (∏ p ∈ S_ent,
                  (if st p = .inMem (z_j p) then (ϑ : W) else 1) *
                    (if st' p = .inMem (z_j' p) then (ϑ : W) else 1) * f p (st' p)) *
                (∏ p ∈ S_out,
                  localO false false (z_j p) (z_j' p) (V p) (ν p) ϑ (f p) (st p)) *
                ((∏ p ∈ ret₀, (((V p)⁻¹ : Wˣ) : W)) * ∏ p ∈ S_ent \ ret₀, ν p)
                = (∏ p ∈ S_both, f p .spent) *
                    ((∏ p ∈ dep, (if z_j p = z_j' p then (ϑ : W) else 1) * f p (.inMem (z_j p))) *
                      ∏ p ∈ S_dep \ dep, f p .spent) *
                    ((∏ p ∈ S_ent,
                      (if st p = .inMem (z_j p) then (ϑ : W) else 1) *
                        (if st' p = .inMem (z_j' p) then (ϑ : W) else 1) * f p (st' p)) *
                      ((∏ p ∈ ret₀, (((V p)⁻¹ : Wˣ) : W)) * ∏ p ∈ S_ent \ ret₀, ν p)) *
                    (∏ p ∈ S_out,
                      localO false false (z_j p) (z_j' p) (V p) (ν p) ϑ (f p) (st p)) := by ring
            _ = _ := by rw [h_ent]
        · intro ret hret hne
          rw [if_neg (hret_unique ret hret hne)]
        · intro hnotmem
          exact (hnotmem (Finset.mem_powerset.mpr (Finset.filter_subset _ S_ent))).elim
      rw [hsum_dep, ← Finset.prod_add, hprod4]
      congr 1
      · congr 1
        · congr 1
          · apply Finset.prod_congr rfl
            intro p hp
            obtain ⟨hpL, hpL'⟩ := Finset.mem_inter.mp hp
            simp [decide_eq_true hpL, decide_eq_true hpL', hst p hpL, localO]
          · apply Finset.prod_congr rfl
            intro p hp
            obtain ⟨hpL, hpnL'⟩ := Finset.mem_sdiff.mp hp
            simp only [decide_eq_true hpL, decide_eq_false hpnL', hst p hpL, localO]
            ring
        · apply Finset.prod_congr rfl
          intro p hp
          obtain ⟨hpL', hpnL⟩ := Finset.mem_sdiff.mp hp
          simp [decide_eq_false hpnL, decide_eq_true hpL']
      · apply Finset.prod_congr rfl
        intro p hp
        have hpnU := (Finset.mem_sdiff.mp hp).2
        have hpnL : p ∉ L := fun h => hpnU (Finset.mem_union_left _ h)
        have hpnL' : p ∉ L' := fun h => hpnU (Finset.mem_union_right _ h)
        simp [decide_eq_false hpnL, decide_eq_false hpnL']
    · push Not at hent_ok
      obtain ⟨p₀, hp₀E, hp₀nu, hp₀bad⟩ := hent_ok
      have hlhs :
          (∑ dep ∈ S_dep.powerset,
            ∑ ret ∈ S_ent.powerset,
              if (∀ p ∈ ret, (⟨p, z_j' p⟩ : Sigma Line) ∈ memOf st) ∧
                 (∀ p ∈ S_ent \ ret, p ∉ usedOf st) then
                let mem1 := memOf st ∪ dep.biUnion (fun p => {⟨p, z_j p⟩})
                let mem2 := mem1 \ ret.biUnion (fun p => {⟨p, z_j' p⟩})
                let ht := (mem2.filter (fun x => x.2 = z_j' x.1)).card
                ((ϑ : W) ^ (((memOf st).filter (fun x => x.2 = z_j x.1)).card + ht)) *
                  (∏ p ∈ ret, (((V p)⁻¹ : Wˣ) : W)) *
                  (∏ p ∈ S_ent \ ret, ν p) *
                  cont mem2 (usedOf st ∪ (S_ent \ ret))
              else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro dep _
        apply Finset.sum_eq_zero
        intro ret _
        rw [if_neg]
        rintro ⟨h1, h2⟩
        by_cases hp₀r : p₀ ∈ ret
        · exact hp₀bad ((mem_memOf st ⟨p₀, z_j' p₀⟩).mp (h1 p₀ hp₀r))
        · exact h2 p₀ (Finset.mem_sdiff.mpr ⟨hp₀E, hp₀r⟩) ((mem_usedOf st p₀).mpr hp₀nu)
      have hrhs :
          (∏ p : P,
            localO (decide (p ∈ L)) (decide (p ∈ L')) (z_j p) (z_j' p) (V p) (ν p) ϑ
              (f p) (st p)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ p₀)
        obtain ⟨hp₀L', hpn₀L⟩ := Finset.mem_sdiff.mp hp₀E
        simp only [decide_eq_false hpn₀L, decide_eq_true hp₀L']
        cases hst0 : st p₀ with
        | unused => exact (hp₀nu hst0).elim
        | spent => simp [localO]
        | inMem ℓ =>
            have hℓ : ℓ ≠ z_j' p₀ := fun heq => hp₀bad (heq ▸ hst0)
            simp [localO, hℓ]
      exact hlhs.trans hrhs.symm
  · rw [if_neg hsh]
    push Not at hsh
    obtain ⟨p₀, hp₀, hne₀⟩ := hsh
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ p₀)
    obtain ⟨hp₀L, hp₀L'⟩ := Finset.mem_inter.mp hp₀
    simp [decide_eq_true hp₀L, decide_eq_true hp₀L', hst p₀ hp₀L, localO, lineInd, hne₀]

theorem globalChainFrom_eq_prod {P W : Type*} [Fintype P] [DecidableEq P] [Field W] [CharZero W]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    (m : ℕ) (lists : Fin (m + 1) → Finset P)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (rem : ℕ) (hrem : rem ≤ m)
    (st : (p : P) → LocalState (Line p))
    (hst : ∀ p ∈ lists ⟨m - rem, by omega⟩, st p = .spent) :
    globalChainFrom m lists z η V ν ϑ rem hrem (memOf st) (usedOf st) =
      ∏ p : P,
        primeChainFrom m (z p) η (listedTimes lists p) (V p) (ν p) ϑ rem hrem (st p) := by
  induction rem generalizing st with
  | zero =>
      unfold globalChainFrom primeChainFrom
      dsimp only
      have hsub : (⟨m - 0, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (by simp)
      rw [hsub] at hst
      refine applyGlobalG_prod (lists ⟨m, Nat.lt_succ_self m⟩) _ _ V ν ϑ _ _ ?_ st hst
      intro st' _
      by_cases hempty : memOf st' = ∅
      · rw [if_pos hempty]
        symm
        apply Finset.prod_eq_one
        intro p _
        cases hsp : st' p with
        | unused => rfl
        | spent => rfl
        | inMem ℓ =>
            have hx : (⟨p, ℓ⟩ : Sigma Line) ∈ memOf st' := (mem_memOf st' ⟨p, ℓ⟩).mpr hsp
            rw [hempty] at hx
            cases hx
      · rw [if_neg hempty]
        obtain ⟨⟨p₀, ℓ₀⟩, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hsp₀ := (mem_memOf st' ⟨p₀, ℓ₀⟩).mp hx
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ p₀)
        simp [hsp₀, finalProj]
  | succ r ih =>
      unfold globalChainFrom primeChainFrom
      dsimp only
      let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
      let j' : Fin (m + 1) := ⟨m - r, by omega⟩
      refine (applyGlobalG_prod (lists j) (fun p => z p j) (η j) V ν ϑ _
        (fun p => localO (decide (j ∈ listedTimes lists p)) (decide (j' ∈ listedTimes lists p))
          (z p j) (z p j') (V p) (ν p) ϑ
          (primeChainFrom m (z p) η (listedTimes lists p) (V p) (ν p) ϑ r (by omega)))
        ?_ st hst)
      intro st₁ hst₁
      have hO := applyGlobalO_prod (lists j) (lists j') (fun p => z p j) (fun p => z p j') V ν ϑ
        (globalChainFrom m lists z η V ν ϑ r (by omega))
        (fun p => primeChainFrom m (z p) η (listedTimes lists p) (V p) (ν p) ϑ r (by omega))
        (fun st₂ hst₂ => ih (by omega) st₂ hst₂)
        st₁ hst₁
      rw [hO]
      apply Finset.prod_congr rfl
      intro p _
      have hj_iff : (p ∈ lists j) ↔ (j ∈ listedTimes lists p) := by simp [listedTimes]
      have hj'_iff : (p ∈ lists j') ↔ (j' ∈ listedTimes lists p) := by simp [listedTimes]
      simp only [decide_eq_decide.mpr hj_iff, decide_eq_decide.mpr hj'_iff]

/-- The global distinct-selection matrix element `⟨b, G_0 O_0 ⋯ O_{m-1} G_m b⟩_distinct`
factors into the product of the one-prime walk sums. -/
theorem globalDistinctMatrixElement_eq_prod_primeWalkSum
    {P W : Type*} [Fintype P] [DecidableEq P] [Field W] [CharZero W]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    {m : ℕ} (lists : Fin (m + 1) → Finset P)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ) :
    globalDistinctMatrixElement lists z η V ν ϑ =
      ∏ p : P, primeWalkSum m (z p) η (listedTimes lists p) (V p) (ν p) ϑ := by
  unfold globalDistinctMatrixElement
  dsimp only
  let j₀ : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  let st₀ : (p : P) → LocalState (Line p) := fun p =>
    if p ∈ lists j₀ then .spent else .unused
  have hmem₀ : memOf st₀ = ∅ := by
    ext ⟨p, ℓ⟩
    simp only [mem_memOf, Finset.notMem_empty, iff_false, st₀]
    split_ifs <;> simp
  have hused₀ : usedOf st₀ = lists j₀ := by
    ext p
    simp only [mem_usedOf, st₀, ne_eq]
    by_cases hp : p ∈ lists j₀ <;> simp [hp]
  have hst₀ : ∀ p ∈ lists ⟨m - m, by omega⟩, st₀ p = .spent := by
    intro p hp
    have hidx : (⟨m - m, by omega⟩ : Fin (m + 1)) = j₀ := Fin.ext (by simp [j₀])
    rw [hidx] at hp
    simp [st₀, hp]
  have hchain :
      globalChainFrom m lists z η V ν ϑ m (Nat.le_refl m) ∅ (lists j₀) =
        ∏ p : P,
          primeChainFrom m (z p) η (listedTimes lists p) (V p) (ν p) ϑ m (Nat.le_refl m) (st₀ p) := by
    rw [← hmem₀, ← hused₀]
    exact globalChainFrom_eq_prod m lists z η V ν ϑ m (Nat.le_refl m) st₀ hst₀
  rw [hchain]
  have hnu_ite :
      (∏ p ∈ lists j₀, ν p) = ∏ p : P, if p ∈ lists j₀ then ν p else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    ext p
    simp
  rw [hnu_ite, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  unfold primeWalkSum
  have hj₀_zero : j₀ = (0 : Fin (m + 1)) := Fin.ext (by simp [j₀])
  have hj₀_iff : (p ∈ lists j₀) ↔ ((0 : Fin (m + 1)) ∈ listedTimes lists p) := by
    simp [listedTimes, hj₀_zero]
  by_cases hp : p ∈ lists j₀
  · have hp' : (0 : Fin (m + 1)) ∈ listedTimes lists p := hj₀_iff.mp hp
    simp [st₀, hp, hp']
  · have hp' : (0 : Fin (m + 1)) ∉ listedTimes lists p := fun h => hp (hj₀_iff.mpr h)
    simp [st₀, hp, hp']

/-- **Compatible histories equal the operator matrix element:**
on any fixed vertex-and-list trace `(lists, z)` of arbitrary length `m`, the distinct-selection
matrix element `⟨b, G_0 O_0 G_1 ⋯ O_{m-1} G_m b⟩_distinct` with empty endpoint memories equals
the product `∏_p traceAuxWeight` of per-prime compatible memory histories (and is independent
of the Schur parameter `ϑ` after multiplication by `∏_p b'_p`). -/
theorem globalDistinctMatrixElement_eq_prod_traceAuxWeight
    {P W : Type*} [Fintype P] [DecidableEq P] [Field W] [CharZero W]
    {Line : P → Type*} [∀ p, Fintype (Line p)] [∀ p, DecidableEq (Line p)]
    {m : ℕ} (lists : Fin (m + 1) → Finset P)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ) :
    globalDistinctMatrixElement lists z η V ν ϑ =
      ∏ p : P, traceAuxWeight (z p) η (listedTimes lists p) (ν p) (V p) ϑ := by
  rw [globalDistinctMatrixElement_eq_prod_primeWalkSum]
  apply Finset.prod_congr rfl
  intro p _
  exact primeWalkSum_eq_traceAuxWeight m (z p) η (listedTimes lists p) (V p) (ν p) ϑ

/-- **Fixed-trace reflected walk equals `(∏_p b'_p)` times the `G_0 O_0 ⋯ G_m` matrix element.** -/
theorem fixedTrace_lineAverage_eq_distinctMatrixElement
    {P W : Type*} [Fintype P] [DecidableEq P] [Field W] [CharZero W]
    {Line : P → Type*} [∀ p, Fintype (Line p)] [∀ p, DecidableEq (Line p)]
    {m : ℕ} (lists : Fin (m + 1) → Finset P)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ϑ : Wˣ)
    (hC : ∀ p, (Fintype.card (Line p) : W) ≠ 0)
    (hgap : ∀ p, (Fintype.card (Line p) : W) ≠ ∑ j, η j) :
    let C := fun p => (Fintype.card (Line p) : W)
    let bp' := fun p => 1 - (∑ j, η j) / C p
    let ν := fun p => ((V p : W) * C p * bp' p)⁻¹
    (∏ j : Fin (m + 1), ∏ p ∈ enteringPrimes lists j, (((V p)⁻¹ : Wˣ) : W)) *
      (∑ ℓ : (p : P) → Line p, ∏ p : P, (C p)⁻¹ *
        lineWeightAt (z p) η (listedTimes lists p) (ℓ p)) =
    (∏ p, bp' p) * globalDistinctMatrixElement lists z η V ν ϑ := by
  intro C bp' ν
  rw [fixedTrace_lineAverage_eq_histories lists z η V ϑ hC hgap,
    globalDistinctMatrixElement_eq_prod_traceAuxWeight]

/-- **Full reflected return-moment identity (`M_R^ref = (∏_p b'_p) ⟨b, G_0 O_0 ⋯ G_{2R} b⟩_distinct`):**
summing over any finite set of walk traces `walks` weighted by their geometric/cutoff factors
`geomWeight w` (including `O_ref`, `1_{d_0 ≤ D < 2 d_0}`, signed arc kernels, and endpoint loop
conditions) equates the line-averaged reflected return moment directly to `(∏_p b'_p)` times the
summed distinct-selection matrix element of `G_0 O_0 ⋯ O_{m-1} G_m`. -/
theorem reflectedReturnMoment_eq_distinctMatrixElement
    {Trace P W : Type*} [Fintype P] [DecidableEq P] [Field W] [CharZero W]
    {Line : P → Type*} [∀ p, Fintype (Line p)] [∀ p, DecidableEq (Line p)]
    {m : ℕ} (walks : Finset Trace)
    (listsOf : Trace → Fin (m + 1) → Finset P)
    (zOf : Trace → (p : P) → Fin (m + 1) → Line p)
    (geomWeight : Trace → W) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ϑ : Wˣ)
    (hC : ∀ p, (Fintype.card (Line p) : W) ≠ 0)
    (hgap : ∀ p, (Fintype.card (Line p) : W) ≠ ∑ j, η j) :
    let C := fun p => (Fintype.card (Line p) : W)
    let bp' := fun p => 1 - (∑ j, η j) / C p
    let ν := fun p => ((V p : W) * C p * bp' p)⁻¹
    (∑ w ∈ walks,
      geomWeight w *
        ((∏ j : Fin (m + 1), ∏ p ∈ enteringPrimes (listsOf w) j, (((V p)⁻¹ : Wˣ) : W)) *
          (∑ ℓ : (p : P) → Line p, ∏ p : P, (C p)⁻¹ *
            lineWeightAt (zOf w p) η (listedTimes (listsOf w) p) (ℓ p)))) =
    (∏ p, bp' p) *
      ∑ w ∈ walks,
        geomWeight w * globalDistinctMatrixElement (listsOf w) (zOf w) η V ν ϑ := by
  intro C bp' ν
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hw := fixedTrace_lineAverage_eq_distinctMatrixElement
    (listsOf w) (zOf w) η V ϑ hC hgap
  dsimp only at hw
  rw [hw]
  ring

end OperatorMatrixElement

#print axioms prod_one_sub_first_last
#print axioms lineSum_empty_eq_history
#print axioms lineSum_nonempty_of_not_const
#print axioms lineSum_nonempty_eq_history
#print axioms theta_retention_cancel
#print axioms reflected_unlisted_eq_auxHistory
#print axioms reflected_listed_eq_auxHistory
#print axioms tokensSound_edge_step
#print axioms fourier_equality_phase_factorization
#print axioms card_modified_walk_edges_le_twice_rank
#print axioms edge_two_to_seven_reflected_weight_and_phase
#print axioms unmodified_edge7_recovers_constrained_return_sum
#print axioms edge_two_to_seven_phase_charged_only_at_two
#print axioms prod_enteringPrimes_eq_runs
#print axioms fixedTrace_lineAverage_eq_histories
#print axioms orderedAppend_average
#print axioms weighted_sum_appendPhaseAverage
#print axioms norm_appendPhaseAverage_le_one
#print axioms primeWalkSum_eq_traceAuxWeight
#print axioms globalDistinctMatrixElement_eq_prod_traceAuxWeight
#print axioms fixedTrace_lineAverage_eq_distinctMatrixElement
#print axioms reflectedReturnMoment_eq_distinctMatrixElement

end Goldbach.ReturnMomentHistory
