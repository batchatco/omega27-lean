import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! Ordered form of the active-selection partition identity in Lü–Wang–Wu
(4.140)–(4.141), used in Proposition 4.4. Number the potential fresh selections
in the order in which their values are chosen. Each constrained slot names one
earlier slot. This gives an increasing forest with unit signed coefficient.
The active set and all selection values may depend on the individual history. -/

namespace Goldbach.ReturnMoment.ActiveSelection

open Finset
open scoped BigOperators
open scoped Classical

variable {n : ℕ} {P W : Type*}

/-- A parent names an earlier selection with an already determined value. -/
abbrev Parents (n : ℕ) := (j : Fin n) → Option (Fin j.val)

def earlierSlot (j : Fin n) (i : Fin j.val) : Fin n := ⟨i.val, i.isLt.trans j.isLt⟩

def children (f : Parents n) : Finset (Fin n) := univ.filter fun j => (f j).isSome

def rank (f : Parents n) : ℕ := (children f).card

/-- The default at a root is immaterial because only children contribute edges. -/
def parentSlot (f : Parents n) (j : Fin n) : Fin n :=
  ((f j).map (earlierSlot j)).getD j

def edges (f : Parents n) : Finset (Fin n × Fin n) :=
  (children f).image fun j => (j, parentSlot f j)

theorem mem_edges {f : Parents n} {j k : Fin n} :
    (j, k) ∈ edges f ↔ j ∈ children f ∧ parentSlot f j = k := by
  simp [edges]

theorem card_edges (f : Parents n) : (edges f).card = rank f := by
  exact card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

private theorem edges_injective : Function.Injective (@edges n) := by
  intro f g h
  have transfer (j k : Fin n) :
      (j ∈ children f ∧ parentSlot f j = k) ↔ (j ∈ children g ∧ parentSlot g j = k) := by
    rw [← mem_edges, h, mem_edges]
  funext j
  cases hf : f j with
  | none =>
    cases hg : g j with
    | none => rfl
    | some i =>
      have := ((transfer j (parentSlot g j)).mpr ⟨by simp [children, hg], rfl⟩).1
      simp [children, hf] at this
  | some i =>
    obtain ⟨hj, he⟩ := (transfer j (parentSlot f j)).mp ⟨by simp [children, hf], rfl⟩
    cases hg : g j with
    | none => simp [children, hg] at hj
    | some k =>
      have hv := congrArg Fin.val he
      simp [parentSlot, hf, hg, earlierSlot] at hv
      exact congrArg some (Fin.ext hv.symm)

/-- Total absolute combinatorial coefficient at rank κ in the ordered expansion. -/
theorem card_rank_le (n κ : ℕ) :
    (univ.filter (fun f : Parents n => rank f = κ)).card ≤ n ^ (2 * κ) := by
  let choices := univ.filter (fun f : Parents n => rank f = κ)
  calc
    choices.card = (choices.image edges).card := (card_image_of_injective _ edges_injective).symm
    _ ≤ ((univ : Finset (Fin n × Fin n)).powersetCard κ).card := by
      apply card_le_card
      intro e he
      obtain ⟨f, hf, rfl⟩ := mem_image.mp he
      exact mem_powersetCard.mpr ⟨subset_univ _, (card_edges f).trans (mem_filter.mp hf).2⟩
    _ = (n * n).choose κ := by simp [card_powersetCard]
    _ ≤ (n * n) ^ κ := Nat.choose_le_pow _ _
    _ = n ^ (2 * κ) := by rw [← sq, pow_mul]

/-- Each equality can affect at most two selection sites, also when several
slots belong to one operator or one slot is the parent of several children. -/
theorem card_touched_sites_le {Site : Type*} [DecidableEq Site]
    (f : Parents n) (site : Fin n → Site) :
    (((children f) ∪ (children f).image (parentSlot f)).image site).card ≤ 2 * rank f := by
  calc
    _ ≤ ((children f) ∪ (children f).image (parentSlot f)).card := card_image_le
    _ ≤ (children f).card + ((children f).image (parentSlot f)).card := card_union_le _ _
    _ ≤ (children f).card + (children f).card := Nat.add_le_add_left card_image_le _
    _ = 2 * rank f := by simp [rank, two_mul]

def sameActive (A : Finset (Fin n)) (v : Fin n → P) (i j : Fin n) : Prop :=
  i ∈ A ∧ j ∈ A ∧ v i = v j

def compatible (f : Parents n) (A : Finset (Fin n)) (v : Fin n → P) : Prop :=
  ∀ j ∈ children f, sameActive A v (parentSlot f j) j

private theorem injOn_iff_no_prior (A : Finset (Fin n)) (v : Fin n → P) :
    Set.InjOn v (A : Set (Fin n)) ↔ ∀ j, ¬∃ i, i < j ∧ sameActive A v i j := by
  constructor
  · intro h j ⟨i, hij, hi, hj, hv⟩
    exact hij.ne (h hi hj hv)
  · intro h i hi j hj hv
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (h j ⟨i, hlt, hi, hj, hv⟩).elim
    · exact heq
    · exact (h i ⟨j, hgt, hj, hi, hv.symm⟩).elim

variable [CommRing W]

private noncomputable def factor (A : Finset (Fin n)) (v : Fin n → P) (j : Fin n) :
    Option (Fin j.val) → W
  | none => 1
  | some i => if sameActive A v (earlierSlot j i) j then -1 else 0

private theorem prod_local_sums (A : Finset (Fin n)) (v : Fin n → P) :
    (∏ j, ∑ o, (factor A v j o : W)) = if Set.InjOn v (A : Set (Fin n)) then 1 else 0 := by
  classical
  by_cases hinj : Set.InjOn v (A : Set (Fin n))
  · rw [if_pos hinj]
    apply prod_eq_one
    intro j _
    have h (i : Fin j.val) : ¬sameActive A v (earlierSlot j i) j :=
      fun hc => (injOn_iff_no_prior A v).mp hinj j ⟨_, i.isLt, hc⟩
    simp [Fintype.sum_option, factor, h]
  · rw [if_neg hinj]
    let bad := univ.filter fun j : Fin n => ∃ i, i < j ∧ sameActive A v i j
    have hne : bad.Nonempty := by
      by_contra he
      apply hinj
      apply (injOn_iff_no_prior A v).mpr
      exact fun j hj => he ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    let j := bad.min' hne
    obtain ⟨i, hij, hi⟩ := (mem_filter.mp (bad.min'_mem hne)).2
    let first : Fin j.val := ⟨i.val, hij⟩
    have hfirst : sameActive A v (earlierSlot j first) j := hi
    have unique (k : Fin j.val) (hk : sameActive A v (earlierSlot j k) j) : k = first := by
      let a := earlierSlot j k
      have haj : a < j := k.isLt
      have ha : sameActive A v a j := hk
      rcases lt_trichotomy a i with hlt | heq | hgt
      · have hb : i ∈ bad := mem_filter.mpr ⟨mem_univ _, a, hlt, ha.1, hi.1,
            ha.2.2.trans hi.2.2.symm⟩
        exact (hij.not_ge (bad.min'_le i hb)).elim
      · exact Fin.ext (congrArg (fun z : Fin n => z.val) heq)
      · have hb : a ∈ bad := mem_filter.mpr ⟨mem_univ _, i, hgt, hi.1, ha.1,
            hi.2.2.trans ha.2.2.symm⟩
        exact (haj.not_ge (bad.min'_le a hb)).elim
    apply prod_eq_zero (mem_univ j)
    rw [Fintype.sum_option, Fintype.sum_eq_single first]
    · simp [factor, hfirst]
    · intro k hk
      exact if_neg fun h => hk (unique k h)

private theorem prod_factors (f : Parents n) (A : Finset (Fin n)) (v : Fin n → P) :
    (∏ j, (factor A v j (f j) : W)) =
      if compatible f A v then (-1) ^ rank f else 0 := by
  classical
  by_cases hc : compatible f A v
  · rw [if_pos hc]
    calc
      _ = ∏ j ∈ children f, factor A v j (f j) := by
        symm
        apply prod_subset (subset_univ _)
        intro j _ hj
        cases h : f j with
        | none => rfl
        | some i => exact (hj (by simp [children, h])).elim
      _ = ∏ _j ∈ children f, (-1 : W) := by
        apply prod_congr rfl
        intro j hj
        cases h : f j with
        | none => simp [children, h] at hj
        | some i =>
          have he : sameActive A v (earlierSlot j i) j := by
            simpa [parentSlot, h] using hc j hj
          simp [factor, he]
      _ = _ := by simp [rank]
  · rw [if_neg hc]
    obtain ⟨j, hj, hbad⟩ : ∃ j ∈ children f, ¬sameActive A v (parentSlot f j) j := by
      simpa [compatible] using hc
    apply prod_eq_zero (mem_univ j)
    cases h : f j with
    | none => simp [children, h] at hj
    | some i =>
      simp [parentSlot, h] at hbad
      simp [factor, hbad]

/-- Exact signed expansion on the active slots alone. Every rank-κ term
prescribes one earlier value at each of κ distinct child slots. -/
theorem distinct_indicator_eq_sum (A : Finset (Fin n)) (v : Fin n → P) :
    (if Set.InjOn v (A : Set (Fin n)) then (1 : W) else 0) =
      ∑ f : Parents n, if compatible f A v then (-1 : W) ^ rank f else 0 := by
  rw [← prod_local_sums, Fintype.prod_sum]
  exact sum_congr rfl fun f _ => prod_factors f A v

/-- The same expansion before taking absolute values of a signed sum over
histories. Each history supplies its own active slots and prime labels. -/
theorem weighted_distinct_sum {Hist : Type*} (histories : Finset Hist)
    (active : Hist → Finset (Fin n)) (value : Hist → Fin n → P) (weight : Hist → W) :
    (∑ h ∈ histories, if Set.InjOn (value h) (active h : Set (Fin n)) then weight h else 0) =
      ∑ f : Parents n, (-1 : W) ^ rank f *
        ∑ h ∈ histories with compatible f (active h) (value h), weight h := by
  classical
  calc
    _ = ∑ h ∈ histories,
          (if Set.InjOn (value h) (active h : Set (Fin n)) then (1 : W) else 0) * weight h := by
      apply sum_congr rfl
      intro h _
      split_ifs <;> simp
    _ = ∑ h ∈ histories, ∑ f : Parents n,
          (if compatible f (active h) (value h) then (-1 : W) ^ rank f else 0) * weight h := by
      simp_rw [distinct_indicator_eq_sum, sum_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      rw [mul_sum, sum_filter]
      apply sum_congr rfl
      intro h _
      split_ifs <;> simp

#print axioms distinct_indicator_eq_sum
#print axioms weighted_distinct_sum
#print axioms card_rank_le
#print axioms card_touched_sites_le

end Goldbach.ReturnMoment.ActiveSelection
