import CappedReturnMomentHistory

/-!
# Slot-Tagged Capped History Enumeration (`hCapped`) for Proposition 4.4

Starting from `applyGlobalG` and `applyGlobalO` in `ReturnMomentHistoryIdentity.lean` and the
memory-capped operator chain `cappedMatrixElement` in `CappedReturnMomentHistory.lean`, this file
constructs an explicit finite enumeration of slot-tagged capped histories with:

1. **Chronological slot layout (`Fin n`):**
   - `N₀` initial slots for `lists 0`,
   - `cap` ordered-append slots at each `G_j` (`j = 0, …, m`),
   - `N_step` fresh entering-list slots at each `O_j` (`j = 0, …, m - 1`),
   totalling `n = N₀ + (m + 1) * cap + m * N_step`.
   For surviving reflected walks in `D.allClosedWalks R`, `N₀ = K * (J + 1)`, `N_step = K`,
   `m = 2 * R`, giving `n = K * (J + 1) + (2 * R + 1) * cap + 2 * R * K`.

2. **Pre-injectivity multiplicity retention:**
   Memory stores slot-tagged tokens `(slot, ⟨p, ℓ⟩) ∈ Fin n × Sigma Line`. Before imposing
   `Set.InjOn value active`, two distinct fresh slots choosing the same prime `p` produce distinct
   tagged tokens in memory and retain their full multiplicities (`tmem.card`, matching counts `hs`,
   `ht`, removal subsets, and `(l!)⁻¹` ordered-append factorials).

3. **Original-slot preservation on memory returns:**
   Every prime currently in `lists j` carries its origin slot `listSlot p : Option (Fin n)`.
   When deposited at `O_j`, it enters memory tagged with that original slot. When returning from
   pre-existing memory at `O_j`, it keeps that original slot in `lists (j + 1)` and activates no
   new fresh slot.

4. **Exact recovery of `cappedMatrixElement` and `hCapped`:**
   Imposing `Set.InjOn value active` recovers `cappedMatrixElement` identically (including the
   `(app.card.factorial)⁻¹` ordered-append factorials and the `mem.card ≤ cap` check after every
   `G_j` and every `O_j`), discharging `hCapped` at `CappedReturnMomentHistory.lean:155` for
   `D.allClosedWalks R` with weights `D.pureGeomWalkWeight R p3` and wiring directly into
   `weighted_walk_sum_by_rank` and `operator_MR_ref_eq_capped_add_firstExcess`.

5. **Concrete exercises:**
   - `exercise_repeated_fresh_choice`: explicit repeated fresh append `(0, 0)` at `G_0` retaining
     multiplicity `2` in tagged memory with `(2!)⁻¹` factorial before injectivity, killed by
     `Set.InjOn`.
   - `exercise_genuine_memory_return`: explicit prime `0` entering at initial slot `s₀`, deposited
     at `O_0`, retained at `G_1`, returning at `O_1` keeping its original slot `s₀` (zero new fresh
     slots at `O_1`) and surviving `Set.InjOn` with exact weight.
-/

namespace Goldbach.ReturnMomentHistory.SlotExpansion

open Finset
open scoped BigOperators
open scoped Classical
open Goldbach.ReturnMomentHistory
open Goldbach.ReturnMomentHistory.MemoryCap
open Goldbach.ReturnMoment.ActiveSelection

noncomputable section

/-! ## Section 1: Chronological Slot Layout & Canonical Set Ranking -/

/-- Total slot count `N₀ + (m + 1) * cap + m * N_step` for a trace of `m + 1` vertices (`m` steps)
with initial list size `≤ N₀`, per-step fresh list size `≤ N_step`, and memory cap `cap`. -/
def slotCount (N₀ N_step m cap : ℕ) : ℕ :=
  N₀ + (m + 1) * cap + m * N_step

/-- First slot index reserved for `G_j` (`0 ≤ j ≤ m`). -/
def gSlotBase (N₀ N_step cap j : ℕ) : ℕ :=
  N₀ + j * (cap + N_step)

/-- First slot index reserved for `O_j` (`0 ≤ j < m`). -/
def oSlotBase (N₀ N_step cap j : ℕ) : ℕ :=
  N₀ + j * (cap + N_step) + cap

lemma gSlotBase_zero (N₀ N_step cap : ℕ) : gSlotBase N₀ N_step cap 0 = N₀ := by
  simp [gSlotBase]

lemma gSlotBase_add_cap (N₀ N_step cap j : ℕ) :
    gSlotBase N₀ N_step cap j + cap = oSlotBase N₀ N_step cap j := by
  simp [gSlotBase, oSlotBase]

lemma oSlotBase_add_step (N₀ N_step cap j : ℕ) :
    oSlotBase N₀ N_step cap j + N_step = gSlotBase N₀ N_step cap (j + 1) := by
  simp only [oSlotBase, gSlotBase]
  ring

lemma gSlotBase_add_cap_le_slotCount {N₀ N_step m cap j : ℕ} (hj : j ≤ m) :
    gSlotBase N₀ N_step cap j + cap ≤ slotCount N₀ N_step m cap := by
  simp only [gSlotBase, slotCount]
  have hmul : j * (cap + N_step) ≤ m * (cap + N_step) := Nat.mul_le_mul_right _ hj
  have hexp : m * (cap + N_step) + cap = (m + 1) * cap + m * N_step := by ring
  omega

lemma oSlotBase_add_step_le_slotCount {N₀ N_step m cap j : ℕ} (hj : j < m) :
    oSlotBase N₀ N_step cap j + N_step ≤ slotCount N₀ N_step m cap := by
  rw [oSlotBase_add_step]
  have h1 : gSlotBase N₀ N_step cap (j + 1) + cap ≤ slotCount N₀ N_step m cap :=
    gSlotBase_add_cap_le_slotCount (by omega)
  omega

/-- Initial-list slot `r : Fin N₀`. -/
def initSlot (N₀ N_step m cap : ℕ) (r : Fin N₀) : Fin (slotCount N₀ N_step m cap) :=
  ⟨r.1, by simp only [slotCount]; omega⟩

/-- Ordered-append slot `r : Fin cap` at operator `G_j`. -/
def gAppendSlot (N₀ N_step m cap : ℕ) (j : Fin (m + 1)) (r : Fin cap) :
    Fin (slotCount N₀ N_step m cap) :=
  ⟨gSlotBase N₀ N_step cap j.1 + r.1, by
    have h := gSlotBase_add_cap_le_slotCount (N₀ := N₀) (N_step := N_step) (m := m) (cap := cap)
      (Nat.le_of_lt_succ j.2)
    omega⟩

/-- Fresh entering-list slot `r : Fin N_step` at operator `O_j`. -/
def oFreshSlot (N₀ N_step m cap : ℕ) (j : Fin m) (r : Fin N_step) :
    Fin (slotCount N₀ N_step m cap) :=
  ⟨oSlotBase N₀ N_step cap j.1 + r.1, by
    have h := oSlotBase_add_step_le_slotCount (N₀ := N₀) (N_step := N_step) (m := m) (cap := cap)
      j.2
    omega⟩

lemma initSlot_injective (N₀ N_step m cap : ℕ) :
    Function.Injective (initSlot N₀ N_step m cap) := by
  intro r₁ r₂ h
  have hv : r₁.1 = r₂.1 := congrArg (fun x : Fin (slotCount N₀ N_step m cap) => x.val) h
  exact Fin.ext hv

lemma gAppendSlot_injective (N₀ N_step m cap : ℕ) (j : Fin (m + 1)) :
    Function.Injective (gAppendSlot N₀ N_step m cap j) := by
  intro r₁ r₂ h
  have hv : gSlotBase N₀ N_step cap j.1 + r₁.1 = gSlotBase N₀ N_step cap j.1 + r₂.1 :=
    congrArg Fin.val h
  exact Fin.ext (by omega)

lemma oFreshSlot_injective (N₀ N_step m cap : ℕ) (j : Fin m) :
    Function.Injective (oFreshSlot N₀ N_step m cap j) := by
  intro r₁ r₂ h
  have hv : oSlotBase N₀ N_step cap j.1 + r₁.1 = oSlotBase N₀ N_step cap j.1 + r₂.1 :=
    congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Canonical `0`-based rank of `p` inside `S : Finset P` using `Fintype.equivFin P`. -/
def rankIn {P : Type*} [Fintype P] (S : Finset P) (p : P) : ℕ :=
  let e := Fintype.equivFin P
  (S.filter (fun q => (e q).1 < (e p).1)).card

lemma rankIn_lt {P : Type*} [Fintype P] {S : Finset P} {p : P} (hp : p ∈ S) :
    rankIn S p < S.card := by
  unfold rankIn
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ S, ?_⟩
  intro heq
  have hmem : p ∈ S.filter (fun q => (Fintype.equivFin P q).1 < (Fintype.equivFin P p).1) := by
    rw [heq]; exact hp
  exact lt_irrefl _ (Finset.mem_filter.mp hmem).2

lemma rankIn_injOn {P : Type*} [Fintype P] (S : Finset P) :
    Set.InjOn (rankIn S) (S : Set P) := by
  intro p₁ hp₁ p₂ hp₂ heq
  by_contra hne
  let e := Fintype.equivFin P
  have hene : (e p₁).1 ≠ (e p₂).1 := fun h => hne (e.injective (Fin.ext h))
  rcases lt_or_gt_of_ne hene with hlt | hgt
  · have hlt_card : rankIn S p₁ < rankIn S p₂ := by
      unfold rankIn
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun q hq => ?_, fun hsub => ?_⟩
      · rcases Finset.mem_filter.mp hq with ⟨hqS, hqlt⟩
        exact Finset.mem_filter.mpr ⟨hqS, lt_trans hqlt hlt⟩
      · have hp₁_mem : p₁ ∈ S.filter (fun q => (e q).1 < (e p₂).1) :=
          Finset.mem_filter.mpr ⟨hp₁, hlt⟩
        rw [← hsub] at hp₁_mem
        exact lt_irrefl _ (Finset.mem_filter.mp hp₁_mem).2
    exact (ne_of_lt hlt_card) heq
  · have hlt_card : rankIn S p₂ < rankIn S p₁ := by
      unfold rankIn
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun q hq => ?_, fun hsub => ?_⟩
      · rcases Finset.mem_filter.mp hq with ⟨hqS, hqlt⟩
        exact Finset.mem_filter.mpr ⟨hqS, lt_trans hqlt hgt⟩
      · have hp₂_mem : p₂ ∈ S.filter (fun q => (e q).1 < (e p₁).1) :=
          Finset.mem_filter.mpr ⟨hp₂, hgt⟩
        rw [← hsub] at hp₂_mem
        exact lt_irrefl _ (Finset.mem_filter.mp hp₂_mem).2
    exact (ne_of_gt hlt_card) heq

/-! ## Section 2: Slot-Tagged States, Unrestricted Capped Histories, and Exact Step Bijections -/

/-- A slot-tagged memory entry: `(slot, ⟨prime, line⟩)`.
Because the slot index is part of the key, two distinct fresh slots choosing the same prime
produce distinct elements of `Finset (TaggedTok n Line)` and retain their multiplicities. -/
abbrev TaggedTok (n : ℕ) {P : Type*} (Line : P → Type*) := Fin n × Sigma Line

/-- State carried along a slot-tagged capped history:
- `active`: slots activated so far,
- `val`: prime assigned to each slot (defaulting to a fixed `p₀ : P` on inactive slots),
- `tmem`: current slot-tagged memory,
- `listSlot`: current origin slot of each prime currently in `lists j`. -/
structure TaggedState (n : ℕ) (P : Type*) (Line : P → Type*) where
  active : Finset (Fin n)
  val : Fin n → P
  tmem : Finset (TaggedTok n Line)
  listSlot : P → Option (Fin n)

/-- Structural invariants preserved at every step (BEFORE imposing `Set.InjOn st.val st.active`). -/
structure ValidState {n : ℕ} {P : Type*} {Line : P → Type*}
    (base : ℕ) (L : Finset P) (st : TaggedState n P Line) : Prop where
  hbound : ∀ s ∈ st.active, s.1 < base
  hmem_active : ∀ x ∈ st.tmem, x.1 ∈ st.active ∧ st.val x.1 = x.2.1
  hmem_uniq : Set.InjOn Prod.fst (st.tmem : Set (TaggedTok n Line))
  hlist_active : ∀ p ∈ L, ∃ s, st.listSlot p = some s ∧ s ∈ st.active ∧ st.val s = p
  hdisj : ∀ x ∈ st.tmem, ∀ p ∈ L, ∀ s, st.listSlot p = some s → x.1 ≠ s

/-- Choice made at a single `G_j` operator:
- `trm`: subset of matching tagged memory entries to remove,
- `len`: ordered-append length `l ≤ cap`,
- `appVec`: unrestricted ordered `l`-tuple of primes (repeats allowed before injectivity). -/
structure GChoice (n : ℕ) (P : Type*) (Line : P → Type*) (cap : ℕ) where
  trm : Finset (TaggedTok n Line)
  len : Fin (cap + 1)
  appVec : Fin len.1 → P

/-- Choice made at a single `O_j` operator:
- `dep`: subset of departing primes `L \ L'` deposited into memory (with their original slot),
- `tret`: subset of pre-existing tagged memory entries returning to `L' \ L` (keeping their original slot). -/
structure OChoice (n : ℕ) (P : Type*) (Line : P → Type*) where
  dep : Finset P
  tret : Finset (TaggedTok n Line)

/-- Full concrete step-by-step history of length `rem` (`G_{m-rem}, O_{m-rem}, …, G_m`). -/
inductive ChainHist (n : ℕ) (P : Type*) (Line : P → Type*) (cap : ℕ) : ℕ → Type _
  | last (g : GChoice n P Line cap) : ChainHist n P Line cap 0
  | step {r : ℕ} (g : GChoice n P Line cap) (o : OChoice n P Line)
      (rest : ChainHist n P Line cap r) : ChainHist n P Line cap (r + 1)

section TraceMechanics

variable {P W : Type*} [Fintype P] [DecidableEq P] [Field W]
variable {Line : P → Type*} [∀ p, DecidableEq (Line p)]
variable {N₀ N_step m cap : ℕ}

local notation "nSlots" => slotCount N₀ N_step m cap

/-! ### Helper lemmas when `Set.InjOn st.val st.active` holds -/

omit [Fintype P] [DecidableEq P] [(p : P) → DecidableEq (Line p)] in
lemma ValidState.snd_injOn {base : ℕ} {L : Finset P}
    {st : TaggedState nSlots P Line} (hv : ValidState base L st)
    (hinj : Set.InjOn st.val (st.active : Set (Fin nSlots))) :
    Set.InjOn Prod.snd (st.tmem : Set (TaggedTok nSlots Line)) := by
  intro x hx y hy hxy
  have hx' := hv.hmem_active x hx
  have hy' := hv.hmem_active y hy
  have hp : x.2.1 = y.2.1 := congrArg Sigma.fst hxy
  have hs : x.1 = y.1 := hinj hx'.1 hy'.1 (hx'.2.trans (hp.trans hy'.2.symm))
  exact Prod.ext hs hxy

omit [Fintype P] [DecidableEq P] [(p : P) → DecidableEq (Line p)] in
lemma ValidState.prime_injOn {base : ℕ} {L : Finset P}
    {st : TaggedState nSlots P Line} (hv : ValidState base L st)
    (hinj : Set.InjOn st.val (st.active : Set (Fin nSlots))) :
    Set.InjOn (fun x : TaggedTok nSlots Line => x.2.1) (st.tmem : Set (TaggedTok nSlots Line)) := by
  intro x hx y hy hp
  have hx' := hv.hmem_active x hx
  have hy' := hv.hmem_active y hy
  have hs : x.1 = y.1 := hinj hx'.1 hy'.1 (hx'.2.trans (hp.trans hy'.2.symm))
  exact hv.hmem_uniq hx hy hs

omit [Fintype P] in
lemma ValidState.card_image_snd {base : ℕ} {L : Finset P}
    {st : TaggedState nSlots P Line} (hv : ValidState base L st)
    (hinj : Set.InjOn st.val (st.active : Set (Fin nSlots))) :
    (st.tmem.image Prod.snd).card = st.tmem.card :=
  Finset.card_image_of_injOn (hv.snd_injOn hinj)

omit [Fintype P] in
lemma ValidState.filter_match_image_snd {base : ℕ} {L : Finset P}
    {st : TaggedState nSlots P Line} (_hv : ValidState base L st)
    (_hinj : Set.InjOn st.val (st.active : Set (Fin nSlots)))
    (z_j : (p : P) → Line p) :
    (st.tmem.filter (fun x => x.2.2 = z_j x.2.1)).image Prod.snd =
      (st.tmem.image Prod.snd).filter (fun y => y.2 = z_j y.1) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxm, hxz⟩, rfl⟩
    exact ⟨⟨x, hxm, rfl⟩, hxz⟩
  · rintro ⟨⟨x, hxm, rfl⟩, hxz⟩
    exact ⟨x, ⟨hxm, hxz⟩, rfl⟩

omit [Fintype P] in
lemma ValidState.card_filter_match {base : ℕ} {L : Finset P}
    {st : TaggedState nSlots P Line} (hv : ValidState base L st)
    (hinj : Set.InjOn st.val (st.active : Set (Fin nSlots)))
    (z_j : (p : P) → Line p) :
    (st.tmem.filter (fun x => x.2.2 = z_j x.2.1)).card =
      ((st.tmem.image Prod.snd).filter (fun y => y.2 = z_j y.1)).card := by
  rw [← hv.filter_match_image_snd hinj z_j]
  exact (Finset.card_image_of_injOn ((hv.snd_injOn hinj).mono (by
    intro x hx; exact (Finset.mem_filter.mp hx).1))).symm

lemma image_sdiff_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s t : Finset α} {f : α → β} (ht : t ⊆ s) (hinj : Set.InjOn f (s : Set α)) :
    (s \ t).image f = s.image f \ t.image f := by
  ext b
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨a, ⟨has, hat⟩, rfl⟩
    refine ⟨⟨a, has, rfl⟩, ?_⟩
    rintro ⟨a', ha', heq⟩
    exact hat ((hinj (ht ha') has heq) ▸ ha')
  · rintro ⟨⟨a, has, rfl⟩, hnot⟩
    refine ⟨a, ⟨has, fun hat => hnot ⟨a, hat, rfl⟩⟩, rfl⟩

/-! ### Initial State `initState` -/

/-- Slot assigned to `p ∈ L₀` in the initial block `0, …, N₀ - 1`. -/
def initSlotOf (N₀ N_step m cap : ℕ) (L₀ : Finset P) (hL₀ : L₀.card ≤ N₀) (p : P) :
    Option (Fin (slotCount N₀ N_step m cap)) :=
  if hp : p ∈ L₀ then
    some (initSlot N₀ N_step m cap ⟨rankIn L₀ p, lt_of_lt_of_le (rankIn_lt hp) hL₀⟩)
  else none

/-- Initial tagged state before `G_0`: activates one initial slot per `p ∈ L₀`, with empty memory. -/
def initState (N₀ N_step m cap : ℕ) (p₀ : P) (L₀ : Finset P) (hL₀ : L₀.card ≤ N₀) :
    TaggedState (slotCount N₀ N_step m cap) P Line where
  active := L₀.attach.image (fun p =>
    initSlot N₀ N_step m cap ⟨rankIn L₀ p.1, lt_of_lt_of_le (rankIn_lt p.2) hL₀⟩)
  val := fun s =>
    if hex : ∃ p ∈ L₀, initSlotOf N₀ N_step m cap L₀ hL₀ p = some s then
      Classical.choose hex
    else p₀
  tmem := ∅
  listSlot := initSlotOf N₀ N_step m cap L₀ hL₀

lemma initSlotOf_inj {L₀ : Finset P} {hL₀ : L₀.card ≤ N₀}
    {p₁ p₂ : P} {s : Fin nSlots}
    (h1 : initSlotOf N₀ N_step m cap L₀ hL₀ p₁ = some s)
    (h2 : initSlotOf N₀ N_step m cap L₀ hL₀ p₂ = some s) :
    p₁ = p₂ := by
  unfold initSlotOf at h1 h2
  by_cases hp1 : p₁ ∈ L₀
  · rw [dif_pos hp1] at h1
    by_cases hp2 : p₂ ∈ L₀
    · rw [dif_pos hp2] at h2
      have hs1 : initSlot N₀ N_step m cap ⟨rankIn L₀ p₁, lt_of_lt_of_le (rankIn_lt hp1) hL₀⟩ = s :=
        Option.some.inj h1
      have hs2 : initSlot N₀ N_step m cap ⟨rankIn L₀ p₂, lt_of_lt_of_le (rankIn_lt hp2) hL₀⟩ = s :=
        Option.some.inj h2
      have hr : rankIn L₀ p₁ = rankIn L₀ p₂ :=
        congrArg Fin.val (initSlot_injective N₀ N_step m cap (hs1.trans hs2.symm))
      exact rankIn_injOn L₀ hp1 hp2 hr
    · rw [dif_neg hp2] at h2; contradiction
  · rw [dif_neg hp1] at h1; contradiction

omit [(p : P) → DecidableEq (Line p)] in
lemma initState_val_eq {p₀ : P} {L₀ : Finset P} {hL₀ : L₀.card ≤ N₀}
    {p : P} {s : Fin nSlots} (hp : p ∈ L₀)
    (hs : initSlotOf N₀ N_step m cap L₀ hL₀ p = some s) :
    (initState (Line := Line) N₀ N_step m cap p₀ L₀ hL₀).val s = p := by
  have hex : ∃ q ∈ L₀, initSlotOf N₀ N_step m cap L₀ hL₀ q = some s := ⟨p, hp, hs⟩
  change (if h : ∃ q ∈ L₀, initSlotOf N₀ N_step m cap L₀ hL₀ q = some s then
    Classical.choose h else p₀) = p
  rw [dif_pos hex]
  exact initSlotOf_inj (Classical.choose_spec hex).2 hs

omit [(p : P) → DecidableEq (Line p)] in
lemma initState_valid (p₀ : P) (L₀ : Finset P) (hL₀ : L₀.card ≤ N₀) :
    ValidState (gSlotBase N₀ N_step cap 0) L₀
      (initState (Line := Line) N₀ N_step m cap p₀ L₀ hL₀) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
    rw [gSlotBase_zero]
    exact lt_of_lt_of_le (rankIn_lt p.2) hL₀
  · intro x hx; exact absurd hx (Finset.notMem_empty x)
  · intro x hx; exact absurd hx (Finset.notMem_empty x)
  · intro p hp
    let s := initSlot N₀ N_step m cap ⟨rankIn L₀ p, lt_of_lt_of_le (rankIn_lt hp) hL₀⟩
    have hs : initSlotOf N₀ N_step m cap L₀ hL₀ p = some s := by simp [initSlotOf, hp, s]
    refine ⟨s, hs, ?_, initState_val_eq hp hs⟩
    exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩
  · intro x hx; exact absurd hx (Finset.notMem_empty x)

omit [(p : P) → DecidableEq (Line p)] in
lemma initState_injOn (p₀ : P) (L₀ : Finset P) (hL₀ : L₀.card ≤ N₀) :
    Set.InjOn (initState (Line := Line) N₀ N_step m cap p₀ L₀ hL₀).val
      ((initState (Line := Line) N₀ N_step m cap p₀ L₀ hL₀).active : Set (Fin nSlots)) := by
  intro s₁ hs₁ s₂ hs₂ hval
  rcases Finset.mem_image.mp hs₁ with ⟨p₁, _, rfl⟩
  rcases Finset.mem_image.mp hs₂ with ⟨p₂, _, rfl⟩
  have h1 : initSlotOf N₀ N_step m cap L₀ hL₀ p₁.1 =
      some (initSlot N₀ N_step m cap ⟨rankIn L₀ p₁.1, lt_of_lt_of_le (rankIn_lt p₁.2) hL₀⟩) := by
    simp [initSlotOf, p₁.2]
  have h2 : initSlotOf N₀ N_step m cap L₀ hL₀ p₂.1 =
      some (initSlot N₀ N_step m cap ⟨rankIn L₀ p₂.1, lt_of_lt_of_le (rankIn_lt p₂.2) hL₀⟩) := by
    simp [initSlotOf, p₂.2]
  rw [initState_val_eq p₁.2 h1, initState_val_eq p₂.2 h2] at hval
  have hp12 : p₁ = p₂ := Subtype.ext hval
  subst hp12
  rfl

omit [(p : P) → DecidableEq (Line p)] in
lemma initState_image_val (p₀ : P) (L₀ : Finset P) (hL₀ : L₀.card ≤ N₀) :
    (initState (Line := Line) N₀ N_step m cap p₀ L₀ hL₀).active.image
      (initState (Line := Line) N₀ N_step m cap p₀ L₀ hL₀).val = L₀ := by
  ext p
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hs with ⟨q, _, rfl⟩
    have hq : initSlotOf N₀ N_step m cap L₀ hL₀ q.1 =
        some (initSlot N₀ N_step m cap ⟨rankIn L₀ q.1, lt_of_lt_of_le (rankIn_lt q.2) hL₀⟩) := by
      simp [initSlotOf, q.2]
    rw [initState_val_eq q.2 hq]
    exact q.2
  · intro hp
    let s := initSlot N₀ N_step m cap ⟨rankIn L₀ p, lt_of_lt_of_le (rankIn_lt hp) hL₀⟩
    have hs : initSlotOf N₀ N_step m cap L₀ hL₀ p = some s := by simp [initSlotOf, hp, s]
    exact ⟨s, Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩, initState_val_eq hp hs⟩

/-! ### Tagged `G_j` Transition -/

/-- Slots newly activated by an ordered append of length `len` at `G_j`. -/
def gNewSlots (N₀ N_step m cap : ℕ) (j : Fin (m + 1)) (len : Fin (cap + 1)) :
    Finset (Fin (slotCount N₀ N_step m cap)) :=
  (Finset.univ : Finset (Fin len.1)).image
    (fun i => gAppendSlot N₀ N_step m cap j ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ len.2)⟩)

/-- Tagged memory entries appended by `(len, appVec)` at `G_j` (each coordinate gets its own slot). -/
def gAppToks (N₀ N_step m cap : ℕ) (j : Fin (m + 1)) (z_j : (p : P) → Line p)
    (len : Fin (cap + 1)) (appVec : Fin len.1 → P) :
    Finset (TaggedTok (slotCount N₀ N_step m cap) Line) :=
  (Finset.univ : Finset (Fin len.1)).image
    (fun i => (gAppendSlot N₀ N_step m cap j ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ len.2)⟩,
      (⟨appVec i, z_j (appVec i)⟩ : Sigma Line)))

/-- Apply a single tagged `G_j` choice `g` to `st`. -/
def stepTaggedG (N₀ N_step m cap : ℕ) (j : Fin (m + 1)) (z_j : (p : P) → Line p)
    (st : TaggedState (slotCount N₀ N_step m cap) P Line)
    (g : GChoice (slotCount N₀ N_step m cap) P Line cap) :
    TaggedState (slotCount N₀ N_step m cap) P Line where
  active := st.active ∪ gNewSlots N₀ N_step m cap j g.len
  val := fun s =>
    if hex : ∃ i : Fin g.len.1,
        gAppendSlot N₀ N_step m cap j ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ g.len.2)⟩ = s then
      g.appVec (Classical.choose hex)
    else st.val s
  tmem := (st.tmem \ g.trm) ∪ gAppToks N₀ N_step m cap j z_j g.len g.appVec
  listSlot := st.listSlot

/-- Weight of a single tagged `G_j` choice `g` (retaining exact multiplicities and `(len!)⁻¹`). -/
def gWeight (z_j : (p : P) → Line p) (η_j : W) (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (tmem : Finset (TaggedTok nSlots Line)) (g : GChoice nSlots P Line cap) : W :=
  let tmatch := tmem.filter (fun x => x.2.2 = z_j x.2.1)
  ((-η_j * ((ϑ⁻¹ : Wˣ) : W)) ^ g.trm.card *
    (((1 - η_j) * ((ϑ⁻¹ : Wˣ) : W) ^ 2) ^ (tmatch \ g.trm).card)) *
  ((g.len.1.factorial : W)⁻¹ *
    ∏ i : Fin g.len.1,
      (-η_j * (V (g.appVec i) : W) * ν (g.appVec i) * ((ϑ⁻¹ : Wˣ) : W)))

/-- All valid tagged `G_j` choices (unrestricted ordered append tuples of length `≤ cap`,
retaining only those whose post-`G_j` tagged memory obeys `tmem1.card ≤ cap`). -/
def validGChoices (N₀ N_step m cap : ℕ) (j : Fin (m + 1)) (z_j : (p : P) → Line p)
    (st : TaggedState (slotCount N₀ N_step m cap) P Line) :
    Finset (GChoice (slotCount N₀ N_step m cap) P Line cap) :=
  let tmatch := st.tmem.filter (fun x => x.2.2 = z_j x.2.1)
  (tmatch.powerset.biUnion fun trm =>
    (Finset.univ : Finset (Fin (cap + 1))).biUnion fun len =>
      (Finset.univ : Finset (Fin len.1 → P)).image fun appVec =>
        GChoice.mk trm len appVec).filter
    (fun g => (stepTaggedG N₀ N_step m cap j z_j st g).tmem.card ≤ cap)

lemma mem_validGChoices {j : Fin (m + 1)} {z_j : (p : P) → Line p}
    {st : TaggedState nSlots P Line} {g : GChoice nSlots P Line cap}
    (htrm : g.trm ⊆ st.tmem.filter (fun x => x.2.2 = z_j x.2.1))
    (hcap : (stepTaggedG N₀ N_step m cap j z_j st g).tmem.card ≤ cap) :
    g ∈ validGChoices N₀ N_step m cap j z_j st := by
  unfold validGChoices
  refine Finset.mem_filter.mpr ⟨?_, hcap⟩
  refine Finset.mem_biUnion.mpr ⟨g.trm, Finset.mem_powerset.mpr htrm, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨g.len, Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr ⟨g.appVec, Finset.mem_univ _, rfl⟩

omit [Fintype P] in
lemma stepTaggedG_val_new (j : Fin (m + 1)) (z_j : (p : P) → Line p)
    (st : TaggedState nSlots P Line) (g : GChoice nSlots P Line cap) (i : Fin g.len.1) :
    (stepTaggedG N₀ N_step m cap j z_j st g).val
      (gAppendSlot N₀ N_step m cap j ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ g.len.2)⟩) =
      g.appVec i := by
  let s := gAppendSlot N₀ N_step m cap j ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ g.len.2)⟩
  have hex : ∃ i' : Fin g.len.1,
      gAppendSlot N₀ N_step m cap j ⟨i'.1, lt_of_lt_of_le i'.2 (Nat.le_of_lt_succ g.len.2)⟩ = s :=
    ⟨i, rfl⟩
  change (if h : ∃ i' : Fin g.len.1,
      gAppendSlot N₀ N_step m cap j ⟨i'.1, lt_of_lt_of_le i'.2 (Nat.le_of_lt_succ g.len.2)⟩ = s then
    g.appVec (Classical.choose h) else st.val s) = g.appVec i
  rw [dif_pos hex]
  have hcho := Classical.choose_spec hex
  have hval : (Classical.choose hex).1 = i.1 :=
    congrArg (fun x : Fin cap => x.val) (gAppendSlot_injective N₀ N_step m cap j hcho)
  have hi : Classical.choose hex = i := Fin.ext hval
  rw [hi]

omit [Fintype P] in
lemma stepTaggedG_val_old (j : Fin (m + 1)) (z_j : (p : P) → Line p)
    (st : TaggedState nSlots P Line) (g : GChoice nSlots P Line cap)
    {s : Fin nSlots} (hs : s.1 < gSlotBase N₀ N_step cap j.1) :
    (stepTaggedG N₀ N_step m cap j z_j st g).val s = st.val s := by
  change (if h : ∃ i' : Fin g.len.1,
      gAppendSlot N₀ N_step m cap j ⟨i'.1, lt_of_lt_of_le i'.2 (Nat.le_of_lt_succ g.len.2)⟩ = s then
    g.appVec (Classical.choose h) else st.val s) = st.val s
  rw [dif_neg]
  rintro ⟨i', hi'⟩
  have hv : gSlotBase N₀ N_step cap j.1 + i'.1 = s.1 := congrArg Fin.val hi'
  omega

omit [Fintype P] in
lemma stepTaggedG_valid {L : Finset P} {j : Fin (m + 1)} (z_j : (p : P) → Line p)
    {st : TaggedState nSlots P Line} (hv : ValidState (gSlotBase N₀ N_step cap j.1) L st)
    (g : GChoice nSlots P Line cap) :
    ValidState (oSlotBase N₀ N_step cap j.1) L (stepTaggedG N₀ N_step m cap j z_j st g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with h1 | h2
    · have := hv.hbound s h1
      rw [← gSlotBase_add_cap]; omega
    · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
      rw [← gSlotBase_add_cap]
      change gSlotBase N₀ N_step cap j.1 + i.1 < gSlotBase N₀ N_step cap j.1 + cap
      have hi : i.1 < cap := lt_of_lt_of_le i.2 (Nat.le_of_lt_succ g.len.2)
      omega
  · intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · have hxm : x ∈ st.tmem := (Finset.mem_sdiff.mp h1).1
      have ha := hv.hmem_active x hxm
      exact ⟨Finset.mem_union_left _ ha.1,
        (stepTaggedG_val_old j z_j st g (hv.hbound x.1 ha.1)).trans ha.2⟩
    · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
      refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), ?_⟩
      exact stepTaggedG_val_new j z_j st g i
  · intro x hx y hy hfst
    rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact hv.hmem_uniq (Finset.mem_sdiff.mp hx1).1 (Finset.mem_sdiff.mp hy1).1 hfst
    · exfalso
      have hxb := hv.hbound x.1 (hv.hmem_active x (Finset.mem_sdiff.mp hx1).1).1
      rcases Finset.mem_image.mp hy2 with ⟨i, _, rfl⟩
      have hv' : x.1.1 = gSlotBase N₀ N_step cap j.1 + i.1 := congrArg Fin.val hfst
      omega
    · exfalso
      have hyb := hv.hbound y.1 (hv.hmem_active y (Finset.mem_sdiff.mp hy1).1).1
      rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
      have hv' : gSlotBase N₀ N_step cap j.1 + i.1 = y.1.1 := congrArg Fin.val hfst
      omega
    · rcases Finset.mem_image.mp hx2 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨i₂, _, rfl⟩
      have hv' : i₁.1 = i₂.1 :=
        congrArg (fun x : Fin cap => x.val) (gAppendSlot_injective N₀ N_step m cap j hfst)
      have hi : i₁ = i₂ := Fin.ext hv'
      subst hi; rfl
  · intro p hp
    rcases hv.hlist_active p hp with ⟨s, hls, hsa, hsv⟩
    exact ⟨s, hls, Finset.mem_union_left _ hsa,
      (stepTaggedG_val_old j z_j st g (hv.hbound s hsa)).trans hsv⟩
  · intro x hx p hp s hls
    rcases hv.hlist_active p hp with ⟨s', hls', hs'a, _⟩
    have hss' : s = s' := Option.some.inj (hls.symm.trans hls')
    subst hss'
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact hv.hdisj x (Finset.mem_sdiff.mp h1).1 p hp s hls
    · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
      have hsb := hv.hbound s hs'a
      intro heq
      have hv' : gSlotBase N₀ N_step cap j.1 + i.1 = s.1 := congrArg Fin.val heq
      omega

omit [Fintype P] in
lemma stepTaggedG_injOn_iff {L : Finset P} {j : Fin (m + 1)} (z_j : (p : P) → Line p)
    {st : TaggedState nSlots P Line} (hv : ValidState (gSlotBase N₀ N_step cap j.1) L st)
    (g : GChoice nSlots P Line cap) :
    Set.InjOn (stepTaggedG N₀ N_step m cap j z_j st g).val
        ((stepTaggedG N₀ N_step m cap j z_j st g).active : Set (Fin nSlots)) ↔
      Set.InjOn st.val (st.active : Set (Fin nSlots)) ∧
      Function.Injective g.appVec ∧
      ∀ i : Fin g.len.1, g.appVec i ∉ st.active.image st.val := by
  let st1 := stepTaggedG N₀ N_step m cap j z_j st g
  constructor
  · intro hinj1
    refine ⟨?_, ?_, ?_⟩
    · intro s₁ hs₁ s₂ hs₂ hval
      apply hinj1 (Finset.mem_union_left _ hs₁) (Finset.mem_union_left _ hs₂)
      rw [stepTaggedG_val_old j z_j st g (hv.hbound s₁ hs₁),
          stepTaggedG_val_old j z_j st g (hv.hbound s₂ hs₂)]
      exact hval
    · intro i₁ i₂ hval
      let s₁ := gAppendSlot N₀ N_step m cap j ⟨i₁.1, lt_of_lt_of_le i₁.2 (Nat.le_of_lt_succ g.len.2)⟩
      let s₂ := gAppendSlot N₀ N_step m cap j ⟨i₂.1, lt_of_lt_of_le i₂.2 (Nat.le_of_lt_succ g.len.2)⟩
      have hs₁ : s₁ ∈ st1.active := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, rfl⟩)
      have hs₂ : s₂ ∈ st1.active := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩)
      have hss : s₁ = s₂ := hinj1 hs₁ hs₂ (by rw [stepTaggedG_val_new, stepTaggedG_val_new]; exact hval)
      have hv' : i₁.1 = i₂.1 :=
        congrArg (fun x : Fin cap => x.val) (gAppendSlot_injective N₀ N_step m cap j hss)
      exact Fin.ext hv'
    · intro i hmem
      rcases Finset.mem_image.mp hmem with ⟨s, hs, hval⟩
      let s' := gAppendSlot N₀ N_step m cap j ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ g.len.2)⟩
      have hs' : s' ∈ st1.active := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hss : s = s' := hinj1 (Finset.mem_union_left _ hs) hs' (by
        rw [stepTaggedG_val_old j z_j st g (hv.hbound s hs), stepTaggedG_val_new]; exact hval)
      have hsb := hv.hbound s hs
      have hv' : s.1 = gSlotBase N₀ N_step cap j.1 + i.1 := congrArg Fin.val hss
      omega
  · rintro ⟨hinj, happ, hdisj⟩ s₁ hs₁ s₂ hs₂ hval
    rcases Finset.mem_union.mp hs₁ with h1a | h1b <;> rcases Finset.mem_union.mp hs₂ with h2a | h2b
    · rw [stepTaggedG_val_old j z_j st g (hv.hbound s₁ h1a),
          stepTaggedG_val_old j z_j st g (hv.hbound s₂ h2a)] at hval
      exact hinj h1a h2a hval
    · exfalso
      rcases Finset.mem_image.mp h2b with ⟨i, _, rfl⟩
      rw [stepTaggedG_val_old j z_j st g (hv.hbound s₁ h1a), stepTaggedG_val_new] at hval
      exact hdisj i (Finset.mem_image.mpr ⟨s₁, h1a, hval⟩)
    · exfalso
      rcases Finset.mem_image.mp h1b with ⟨i, _, rfl⟩
      rw [stepTaggedG_val_new, stepTaggedG_val_old j z_j st g (hv.hbound s₂ h2a)] at hval
      exact hdisj i (Finset.mem_image.mpr ⟨s₂, h2a, hval.symm⟩)
    · rcases Finset.mem_image.mp h1b with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp h2b with ⟨i₂, _, rfl⟩
      rw [stepTaggedG_val_new, stepTaggedG_val_new] at hval
      have hi : i₁ = i₂ := happ hval
      subst hi; rfl

omit [Fintype P] in
lemma stepTaggedG_image_val {L : Finset P} {j : Fin (m + 1)} (z_j : (p : P) → Line p)
    {st : TaggedState nSlots P Line} (hv : ValidState (gSlotBase N₀ N_step cap j.1) L st)
    (g : GChoice nSlots P Line cap) :
    (stepTaggedG N₀ N_step m cap j z_j st g).active.image
        (stepTaggedG N₀ N_step m cap j z_j st g).val =
      st.active.image st.val ∪ Finset.univ.image g.appVec := by
  let st1 := stepTaggedG N₀ N_step m cap j z_j st g
  ext p
  simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases Finset.mem_union.mp hs with h1 | h2
    · left; exact ⟨s, h1, (stepTaggedG_val_old j z_j st g (hv.hbound s h1)).symm⟩
    · right
      rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
      exact ⟨i, (stepTaggedG_val_new j z_j st g i).symm⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨s, Finset.mem_union_left _ hs, stepTaggedG_val_old j z_j st g (hv.hbound s hs)⟩
    · refine ⟨gAppendSlot N₀ N_step m cap j ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ g.len.2)⟩,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
        stepTaggedG_val_new j z_j st g i⟩

omit [Fintype P] in
lemma stepTaggedG_image_tmem {L : Finset P} {j : Fin (m + 1)} (z_j : (p : P) → Line p)
    {st : TaggedState nSlots P Line} (hv : ValidState (gSlotBase N₀ N_step cap j.1) L st)
    (hinj : Set.InjOn st.val (st.active : Set (Fin nSlots)))
    (g : GChoice nSlots P Line cap) (htrm : g.trm ⊆ st.tmem) :
    (stepTaggedG N₀ N_step m cap j z_j st g).tmem.image Prod.snd =
      (st.tmem.image Prod.snd \ g.trm.image Prod.snd) ∪
        (Finset.univ.image g.appVec).biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)}) := by
  change ((st.tmem \ g.trm) ∪ gAppToks N₀ N_step m cap j z_j g.len g.appVec).image Prod.snd = _
  rw [Finset.image_union, image_sdiff_of_injOn htrm (hv.snd_injOn hinj)]
  congr 1
  ext y
  simp only [gAppToks, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨g.appVec i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨p, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

/-- Exact step-level match between `applyGlobalG` (capped at `cap`) and the sum over tagged
`G_j` choices, including the `(app.card.factorial)⁻¹` ordered-append factorials. -/
theorem stepTaggedG_sum_eq_applyGlobalG {L : Finset P} (j : Fin (m + 1))
    (z_j : (p : P) → Line p) (η_j : W) (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (st : TaggedState nSlots P Line) (hv : ValidState (gSlotBase N₀ N_step cap j.1) L st)
    (hinj : Set.InjOn st.val (st.active : Set (Fin nSlots)))
    (cont : Payoff Line W) (F : TaggedState nSlots P Line → W)
    (hF : ∀ st1, ValidState (oSlotBase N₀ N_step cap j.1) L st1 → st1.tmem.card ≤ cap →
      F st1 = if Set.InjOn st1.val (st1.active : Set (Fin nSlots)) then
        cont (st1.tmem.image Prod.snd) (st1.active.image st1.val) else 0) :
    applyGlobalG z_j η_j V ν ϑ
        (fun mem used => if mem.card ≤ cap then cont mem used else 0)
        (st.tmem.image Prod.snd) (st.active.image st.val) =
      ∑ g ∈ validGChoices N₀ N_step m cap j z_j st,
        gWeight z_j η_j V ν ϑ st.tmem g * F (stepTaggedG N₀ N_step m cap j z_j st g) := by
  let mem := st.tmem.image Prod.snd
  let used := st.active.image st.val
  let tmatch := st.tmem.filter (fun x => x.2.2 = z_j x.2.1)
  let matchSet := mem.filter (fun x => x.2 = z_j x.1)
  let freeSet := (Finset.univ : Finset P) \ used
  -- Expand the RHS `validGChoices` sum into nested sums over `(trm, len, appVec)`
  have hrhs_expand :
      (∑ g ∈ validGChoices N₀ N_step m cap j z_j st,
          gWeight z_j η_j V ν ϑ st.tmem g * F (stepTaggedG N₀ N_step m cap j z_j st g)) =
      ∑ trm ∈ tmatch.powerset,
        ((-η_j * ((ϑ⁻¹ : Wˣ) : W)) ^ trm.card *
          (((1 - η_j) * ((ϑ⁻¹ : Wˣ) : W) ^ 2) ^ (tmatch \ trm).card)) *
        ∑ len : Fin (cap + 1),
          ∑ appVec : Fin len.1 → P,
            let g : GChoice nSlots P Line cap := ⟨trm, len, appVec⟩
            let st1 := stepTaggedG N₀ N_step m cap j z_j st g
            if st1.tmem.card ≤ cap then
              ((len.1.factorial : W)⁻¹ *
                ∏ i : Fin len.1,
                  (-η_j * (V (appVec i) : W) * ν (appVec i) * ((ϑ⁻¹ : Wˣ) : W))) *
                F st1
            else 0 := by
    unfold validGChoices
    rw [Finset.sum_filter]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun trm _ => ?_)
      rw [Finset.sum_biUnion]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun len _ => ?_)
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl (fun appVec _ => ?_)
          dsimp only [gWeight]
          split_ifs <;> ring
        · intro a₁ _ a₂ _ heq
          cases heq; rfl
      · intro l₁ _ l₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro g hg1 hg2
        rcases Finset.mem_image.mp hg1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hg2 with ⟨_, _, heq⟩
        exact hne (by cases heq; rfl)
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      rcases Finset.mem_biUnion.mp hg1 with ⟨_, _, hg1'⟩
      rcases Finset.mem_biUnion.mp hg2 with ⟨_, _, hg2'⟩
      rcases Finset.mem_image.mp hg1' with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hg2' with ⟨_, _, heq⟩
      exact hne (by cases heq; rfl)
  rw [hrhs_expand]
  unfold applyGlobalG
  -- Match the outer `rm ∈ matchSet.powerset` sum with `trm ∈ tmatch.powerset` via `Prod.snd`
  have hmatch_eq : tmatch.image Prod.snd = matchSet := hv.filter_match_image_snd hinj z_j
  have hsnd_inj_match : Set.InjOn Prod.snd (tmatch : Set (TaggedTok nSlots Line)) :=
    (hv.snd_injOn hinj).mono (fun x hx => (Finset.mem_filter.mp hx).1)
  symm
  refine Finset.sum_bij (fun trm _ => trm.image Prod.snd) ?_ ?_ ?_ ?_
  · intro trm htrm
    dsimp only
    rw [Finset.mem_powerset] at htrm ⊢
    change trm.image Prod.snd ⊆ matchSet
    rw [← hmatch_eq]
    exact Finset.image_subset_image htrm
  · intro trm₁ h1 trm₂ h2 heq
    dsimp only at heq
    rw [Finset.mem_powerset] at h1 h2
    ext x
    constructor <;> intro hx
    · have hmem : x.2 ∈ trm₂.image Prod.snd := heq ▸ Finset.mem_image_of_mem Prod.snd hx
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      have hxy : y = x := hsnd_inj_match (h2 hy) (h1 hx) hyx
      exact hxy ▸ hy
    · have hmem : x.2 ∈ trm₁.image Prod.snd := heq.symm ▸ Finset.mem_image_of_mem Prod.snd hx
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      have hxy : y = x := hsnd_inj_match (h1 hy) (h2 hx) hyx
      exact hxy ▸ hy
  · intro rm hrm
    rw [Finset.mem_powerset] at hrm
    refine ⟨tmatch.filter (fun x => x.2 ∈ rm),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxy⟩, rfl⟩; exact hxy
    · intro hy
      have hym : y ∈ tmatch.image Prod.snd := hmatch_eq ▸ hrm hy
      rcases Finset.mem_image.mp hym with ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  · intro trm htrm
    have htrm_sub_match : trm ⊆ tmatch := Finset.mem_powerset.mp htrm
    have htrm_sub_tmem : trm ⊆ st.tmem := htrm_sub_match.trans (Finset.filter_subset _ _)
    have hcard_trm : trm.card = (trm.image Prod.snd).card :=
      (Finset.card_image_of_injOn (hsnd_inj_match.mono htrm_sub_match)).symm
    have hcard_sdiff : (tmatch \ trm).card = (matchSet \ trm.image Prod.snd).card := by
      rw [← hmatch_eq, ← image_sdiff_of_injOn htrm_sub_match hsnd_inj_match]
      exact (Finset.card_image_of_injOn (hsnd_inj_match.mono Finset.sdiff_subset)).symm
    rw [hcard_trm, hcard_sdiff]
    congr 1
    -- Now match the inner `(len, appVec)` sum with `app ∈ freeSet.powerset` and `order : Fin app.card ≃ ↥app`
    let rm := trm.image Prod.snd
    let w_app (p : P) : W := -η_j * (V p : W) * ν p * ((ϑ⁻¹ : Wˣ) : W)
    -- Rewrite LHS (tagged inner sum) using `hF` and `stepTaggedG_injOn_iff`
    have hlhs_inner :
        (∑ len : Fin (cap + 1),
          ∑ appVec : Fin len.1 → P,
            let g : GChoice nSlots P Line cap := ⟨trm, len, appVec⟩
            let st1 := stepTaggedG N₀ N_step m cap j z_j st g
            if st1.tmem.card ≤ cap then
              ((len.1.factorial : W)⁻¹ * ∏ i : Fin len.1, w_app (appVec i)) * F st1
            else 0) =
        ∑ len : Fin (cap + 1),
          ∑ appVec ∈ (Finset.univ : Finset (Fin len.1 → P)).filter
              (fun f => Function.Injective f ∧ ∀ i, f i ∈ freeSet),
            ((len.1.factorial : W)⁻¹ * ∏ i : Fin len.1, w_app (appVec i)) *
              (if (((mem \ rm) ∪ (Finset.univ.image appVec).biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})).card ≤ cap) then
                cont ((mem \ rm) ∪ (Finset.univ.image appVec).biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)}))
                  (used ∪ Finset.univ.image appVec)
               else 0) := by
      refine Finset.sum_congr rfl (fun len _ => ?_)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun appVec _ => ?_)
      let g : GChoice nSlots P Line cap := ⟨trm, len, appVec⟩
      let st1 := stepTaggedG N₀ N_step m cap j z_j st g
      have hv1 : ValidState (oSlotBase N₀ N_step cap j.1) L st1 := stepTaggedG_valid z_j hv g
      have hinj1_iff : Set.InjOn st1.val (st1.active : Set (Fin nSlots)) ↔
          Function.Injective appVec ∧ ∀ i : Fin len.1, appVec i ∈ freeSet := by
        rw [stepTaggedG_injOn_iff z_j hv g]
        simp only [hinj, true_and, freeSet, Finset.mem_sdiff, Finset.mem_univ, used, g]
      by_cases hgood : Function.Injective appVec ∧ ∀ i : Fin len.1, appVec i ∈ freeSet
      · have hinj1 : Set.InjOn st1.val (st1.active : Set (Fin nSlots)) := hinj1_iff.mpr hgood
        have hmem1 : st1.tmem.image Prod.snd =
            (mem \ rm) ∪ (Finset.univ.image appVec).biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)}) :=
          stepTaggedG_image_tmem z_j hv hinj g htrm_sub_tmem
        have hcard1 : st1.tmem.card =
            ((mem \ rm) ∪ (Finset.univ.image appVec).biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})).card := by
          rw [← hmem1, hv1.card_image_snd hinj1]
        have hused1 : st1.active.image st1.val = used ∪ Finset.univ.image appVec :=
          stepTaggedG_image_val z_j hv g
        rw [if_pos hgood]
        by_cases hcap1 : st1.tmem.card ≤ cap
        · rw [if_pos hcap1, hF st1 hv1 hcap1, if_pos hinj1, hmem1, hused1, ← hcard1, if_pos hcap1]
        · rw [if_neg hcap1, ← hcard1, if_neg hcap1, mul_zero]
      · have hninj1 : ¬ Set.InjOn st1.val (st1.active : Set (Fin nSlots)) := mt hinj1_iff.mp hgood
        rw [if_neg hgood]
        by_cases hcap1 : st1.tmem.card ≤ cap
        · rw [if_pos hcap1, hF st1 hv1 hcap1, if_neg hninj1, mul_zero]
        · rw [if_neg hcap1]
    rw [hlhs_inner]
    -- On the RHS (`app ∈ freeSet.powerset`), drop `app.card > cap` (since `app.card ≤ mem1.card`)
    have hrhs_drop :
        (∑ app ∈ freeSet.powerset,
          ((app.card.factorial : W)⁻¹ *
            ∑ order : Fin app.card ≃ ↥app, ∏ i : Fin app.card, w_app (order i : P)) *
          (if ((mem \ rm) ∪ app.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})).card ≤ cap then
            cont ((mem \ rm) ∪ app.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})) (used ∪ app)
           else 0)) =
        ∑ app ∈ freeSet.powerset.filter (fun app => app.card ≤ cap),
          ∑ order : Fin app.card ≃ ↥app,
            ((app.card.factorial : W)⁻¹ * ∏ i : Fin app.card, w_app (order i : P)) *
            (if ((mem \ rm) ∪ app.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})).card ≤ cap then
              cont ((mem \ rm) ∪ app.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})) (used ∪ app)
             else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun app _ => ?_)
      by_cases hle : app.card ≤ cap
      · rw [if_pos hle, Finset.mul_sum, Finset.sum_mul]
      · rw [if_neg hle]
        have hgt : ¬ ((mem \ rm) ∪ app.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})).card ≤ cap := by
          intro hcap
          have hsub : app.image (fun p => (⟨p, z_j p⟩ : Sigma Line)) ⊆
              (mem \ rm) ∪ app.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)}) := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_singleton_self _⟩)
          have hcard_img : (app.image (fun p => (⟨p, z_j p⟩ : Sigma Line))).card = app.card :=
            Finset.card_image_of_injective app (fun _ _ h => congrArg Sigma.fst h)
          have hle' : app.card ≤ ((mem \ rm) ∪ app.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})).card := by
            rw [← hcard_img]; exact Finset.card_le_card hsub
          exact hle (hle'.trans hcap)
        rw [if_neg hgt, mul_zero]
    rw [hrhs_drop]
    -- Bijection between `Σ len : Fin (cap + 1), {appVec : Fin len.1 → P | Inj ∧ lands in freeSet}`
    -- and `Σ app ∈ freeSet.powerset.filter (·.card ≤ cap), (Fin app.card ≃ ↥app)`!
    let lhsIdx : Finset (Σ len : Fin (cap + 1), Fin len.1 → P) :=
      (Finset.univ : Finset (Fin (cap + 1))).sigma fun len =>
        (Finset.univ : Finset (Fin len.1 → P)).filter (fun f => Function.Injective f ∧ ∀ i, f i ∈ freeSet)
    let rhsIdx : Finset (Σ app : Finset P, Fin app.card ≃ ↥app) :=
      (freeSet.powerset.filter (fun app => app.card ≤ cap)).sigma fun app => Finset.univ
    have hlhs_sig :
        (∑ len : Fin (cap + 1),
          ∑ appVec ∈ (Finset.univ : Finset (Fin len.1 → P)).filter
              (fun f => Function.Injective f ∧ ∀ i, f i ∈ freeSet),
            ((len.1.factorial : W)⁻¹ * ∏ i : Fin len.1, w_app (appVec i)) *
              (if (((mem \ rm) ∪ (Finset.univ.image appVec).biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})).card ≤ cap) then
                cont ((mem \ rm) ∪ (Finset.univ.image appVec).biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)}))
                  (used ∪ Finset.univ.image appVec)
               else 0)) =
        ∑ x ∈ lhsIdx,
          ((x.1.1.factorial : W)⁻¹ * ∏ i : Fin x.1.1, w_app (x.2 i)) *
            (if (((mem \ rm) ∪ (Finset.univ.image x.2).biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})).card ≤ cap) then
              cont ((mem \ rm) ∪ (Finset.univ.image x.2).biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)}))
                (used ∪ Finset.univ.image x.2)
             else 0) :=
      Finset.sum_sigma' (Finset.univ : Finset (Fin (cap + 1)))
        (fun len => (Finset.univ : Finset (Fin len.1 → P)).filter (fun f => Function.Injective f ∧ ∀ i, f i ∈ freeSet))
        (fun len appVec =>
          ((len.1.factorial : W)⁻¹ * ∏ i : Fin len.1, w_app (appVec i)) *
            (if (((mem \ rm) ∪ (Finset.univ.image appVec).biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})).card ≤ cap) then
              cont ((mem \ rm) ∪ (Finset.univ.image appVec).biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)}))
                (used ∪ Finset.univ.image appVec)
             else 0))
    have hrhs_sig :
        (∑ app ∈ freeSet.powerset.filter (fun app => app.card ≤ cap),
          ∑ order : Fin app.card ≃ ↥app,
            ((app.card.factorial : W)⁻¹ * ∏ i : Fin app.card, w_app (order i : P)) *
            (if ((mem \ rm) ∪ app.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})).card ≤ cap then
              cont ((mem \ rm) ∪ app.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})) (used ∪ app)
             else 0)) =
        ∑ y ∈ rhsIdx,
          ((y.1.card.factorial : W)⁻¹ * ∏ i : Fin y.1.card, w_app (y.2 i : P)) *
          (if ((mem \ rm) ∪ y.1.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})).card ≤ cap then
            cont ((mem \ rm) ∪ y.1.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})) (used ∪ y.1)
           else 0) :=
      Finset.sum_sigma' (freeSet.powerset.filter (fun app => app.card ≤ cap))
        (fun app => (Finset.univ : Finset (Fin app.card ≃ ↥app)))
        (fun app order =>
          ((app.card.factorial : W)⁻¹ * ∏ i : Fin app.card, w_app (order i : P)) *
          (if ((mem \ rm) ∪ app.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})).card ≤ cap then
            cont ((mem \ rm) ∪ app.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})) (used ∪ app)
           else 0))
    rw [hlhs_sig, hrhs_sig]
    refine Finset.sum_bij
      (fun (x : Σ len : Fin (cap + 1), Fin len.1 → P) hx =>
        let app : Finset P := Finset.univ.image x.2
        have hgood : Function.Injective x.2 ∧ ∀ i, x.2 i ∈ freeSet :=
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        have hcard : app.card = x.1.1 := by
          simpa [app] using Finset.card_image_of_injective Finset.univ hgood.1
        ⟨app, Equiv.ofBijective
          (fun i : Fin app.card =>
            ⟨x.2 (Fin.cast hcard i), Finset.mem_image.mpr ⟨Fin.cast hcard i, Finset.mem_univ _, rfl⟩⟩)
          ⟨fun i₁ i₂ h => by
            have hval : x.2 (Fin.cast hcard i₁) = x.2 (Fin.cast hcard i₂) := congrArg Subtype.val h
            have hv' : i₁.1 = i₂.1 := congrArg (fun k : Fin x.1.1 => k.val) (hgood.1 hval)
            exact Fin.ext hv',
           fun ⟨p, hp⟩ => by
            rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
            exact ⟨Fin.cast hcard.symm i, Subtype.ext (by simp)⟩⟩⟩)
      ?_ ?_ ?_ ?_
    · intro x hx
      have hgood := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
      have hcard : (Finset.univ.image x.2).card = x.1.1 := by
        simpa using Finset.card_image_of_injective Finset.univ hgood.1
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
        Finset.mem_univ _⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact hgood.2 i
      · rw [hcard]; exact Nat.le_of_lt_succ x.1.2
    · intro x₁ hx₁ x₂ hx₂ heq
      have hgood₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).2
      have hgood₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).2
      have hcard₁ : (Finset.univ.image x₁.2).card = x₁.1.1 := by
        simpa using Finset.card_image_of_injective Finset.univ hgood₁.1
      have hcard₂ : (Finset.univ.image x₂.2).card = x₂.1.1 := by
        simpa using Finset.card_image_of_injective Finset.univ hgood₂.1
      have happ_eq : Finset.univ.image x₁.2 = Finset.univ.image x₂.2 := congrArg Sigma.fst heq
      have hlen_eq : x₁.1 = x₂.1 := Fin.ext (by rw [← hcard₁, ← hcard₂, happ_eq])
      cases x₁ with
      | mk l₁ f₁ =>
        cases x₂ with
        | mk l₂ f₂ =>
          dsimp only at hlen_eq happ_eq heq hcard₁ hcard₂
          subst hlen_eq
          congr 1
          funext i
          have heq_e : ∀ k : Fin (Finset.univ.image f₁).card,
              f₁ (Fin.cast hcard₁ k) = f₂ (Fin.cast hcard₂ (Fin.cast (congrArg Finset.card happ_eq) k)) := by
            intro k
            -- Extract value equality from sigma equality `heq`
            have hval : ∀ (a₁ a₂ : Finset P) (h : a₁ = a₂)
                (e₁ : Fin a₁.card ≃ ↥a₁) (e₂ : Fin a₂.card ≃ ↥a₂),
                (⟨a₁, e₁⟩ : Σ a : Finset P, Fin a.card ≃ ↥a) = ⟨a₂, e₂⟩ →
                ∀ k : Fin a₁.card, (e₁ k : P) = (e₂ (Fin.cast (congrArg Finset.card h) k) : P) := by
              rintro a₁ _ rfl e₁ e₂ h' k'
              have he : e₁ = e₂ := eq_of_heq (Sigma.mk.inj_iff.mp h').2
              rw [he]; rfl
            exact hval _ _ happ_eq _ _ heq k
          have hk := heq_e (Fin.cast hcard₁.symm i)
          simpa using hk
    · intro y hy
      rcases Finset.mem_filter.mp (Finset.mem_sigma.mp hy).1 with ⟨hy_sub, hy_le⟩
      rw [Finset.mem_powerset] at hy_sub
      let len : Fin (cap + 1) := ⟨y.1.card, Nat.lt_succ_of_le hy_le⟩
      let f : Fin len.1 → P := fun i => (y.2 i : P)
      have hf_inj : Function.Injective f := fun i₁ i₂ h => y.2.injective (Subtype.ext h)
      have hf_free : ∀ i, f i ∈ freeSet := fun i => hy_sub (y.2 i).2
      have hf_img : Finset.univ.image f = y.1 := by
        ext p
        simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
        constructor
        · rintro ⟨i, rfl⟩; exact (y.2 i).2
        · intro hp; exact ⟨y.2.symm ⟨p, hp⟩, by simp⟩
      refine ⟨⟨len, f⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_inj, hf_free⟩⟩, ?_⟩
      cases y with
      | mk app ord =>
        dsimp only [len, f] at hf_img ⊢
        refine Sigma.ext hf_img ?_
        have htr : ∀ (a₁ a₂ : Finset P) (h : a₁ = a₂)
            (e₁ : Fin a₁.card ≃ ↥a₁) (e₂ : Fin a₂.card ≃ ↥a₂),
            (∀ k : Fin a₁.card, (e₁ k : P) = (e₂ (Fin.cast (congrArg Finset.card h) k) : P)) →
            HEq e₁ e₂ := by
          rintro a₁ _ rfl e₁ e₂ hall
          apply heq_of_eq
          ext k
          exact hall k
        exact htr _ _ hf_img _ _ (fun k => by simp)
    · intro x hx
      have hgood := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
      have hcard : (Finset.univ.image x.2).card = x.1.1 := by
        simpa using Finset.card_image_of_injective Finset.univ hgood.1
      dsimp only
      congr 1
      refine congrArg₂ (· * ·) (by rw [hcard]) ?_
      let eFin : Fin (Finset.univ.image x.2).card ≃ Fin x.1.1 := finCongr hcard
      symm
      exact Fintype.prod_equiv eFin _ _ (fun i => rfl)

/-! ### Tagged `O_j` Transition (Original-Slot Preservation on Returns) -/

/-- Fresh slot assigned to `p ∈ L' \ L` in the `O_j` block. -/
def oFreshSlotOf (N₀ N_step m cap : ℕ) (j : Fin m)
    (L L' : Finset P) (hdiff : (L' \ L).card ≤ N_step) (p : P) :
    Option (Fin (slotCount N₀ N_step m cap)) :=
  if hp : p ∈ L' \ L then
    some (oFreshSlot N₀ N_step m cap j ⟨rankIn (L' \ L) p, lt_of_lt_of_le (rankIn_lt hp) hdiff⟩)
  else none

lemma oFreshSlotOf_inj {j : Fin m} {L L' : Finset P} {hdiff : (L' \ L).card ≤ N_step}
    {p₁ p₂ : P} {s : Fin nSlots}
    (h1 : oFreshSlotOf N₀ N_step m cap j L L' hdiff p₁ = some s)
    (h2 : oFreshSlotOf N₀ N_step m cap j L L' hdiff p₂ = some s) :
    p₁ = p₂ := by
  unfold oFreshSlotOf at h1 h2
  by_cases hp1 : p₁ ∈ L' \ L
  · rw [dif_pos hp1] at h1
    by_cases hp2 : p₂ ∈ L' \ L
    · rw [dif_pos hp2] at h2
      have hs1 := Option.some.inj h1
      have hs2 := Option.some.inj h2
      have hr : rankIn (L' \ L) p₁ = rankIn (L' \ L) p₂ :=
        congrArg Fin.val (oFreshSlot_injective N₀ N_step m cap j (hs1.trans hs2.symm))
      exact rankIn_injOn (L' \ L) hp1 hp2 hr
    · rw [dif_neg hp2] at h2; contradiction
  · rw [dif_neg hp1] at h1; contradiction

/-- Tagged memory tokens deposited by `dep ⊆ L \ L'` (each tagged with its original `listSlot`). -/
def depToks (z_j : (p : P) → Line p) (listSlot : P → Option (Fin nSlots)) (dep : Finset P) :
    Finset (TaggedTok nSlots Line) :=
  dep.biUnion (fun p =>
    match listSlot p with
    | some s => {(s, (⟨p, z_j p⟩ : Sigma Line))}
    | none => ∅)

/-- Apply a single tagged `O_j` choice `o` to `st`:
- deposits `o.dep` into memory using each prime's original slot `st.listSlot p`,
- removes returning tokens `o.tret` from memory and installs their **original** slot `x.1` in `listSlot`,
- activates fresh `oFreshSlot` slots ONLY for `fresh := (L' \ L) \ retPrimes`. -/
def stepTaggedO (N₀ N_step m cap : ℕ) (j : Fin m)
    (L L' : Finset P) (hdiff : (L' \ L).card ≤ N_step)
    (z_j : (p : P) → Line p)
    (st : TaggedState (slotCount N₀ N_step m cap) P Line)
    (o : OChoice (slotCount N₀ N_step m cap) P Line) :
    TaggedState (slotCount N₀ N_step m cap) P Line :=
  let retPrimes := o.tret.image (fun x => x.2.1)
  let fresh := (L' \ L) \ retPrimes
  let freshSlots := fresh.biUnion (fun p => (oFreshSlotOf N₀ N_step m cap j L L' hdiff p).toFinset)
  { active := st.active ∪ freshSlots
    val := fun s =>
      if hex : ∃ p ∈ fresh, oFreshSlotOf N₀ N_step m cap j L L' hdiff p = some s then
        Classical.choose hex
      else st.val s
    tmem := (st.tmem ∪ depToks z_j st.listSlot o.dep) \ o.tret
    listSlot := fun p =>
      if p ∈ L ∩ L' then st.listSlot p
      else if hex : ∃ x ∈ o.tret, x.2.1 = p then some (Classical.choose hex).1
      else if p ∈ fresh then oFreshSlotOf N₀ N_step m cap j L L' hdiff p
      else none }

/-- Weight of a single tagged `O_j` choice `o`. -/
def oWeight (L L' : Finset P) (z_j z_j' : (p : P) → Line p)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (st : TaggedState nSlots P Line) (o : OChoice nSlots P Line) : W :=
  let hs := (st.tmem.filter (fun x => x.2.2 = z_j x.2.1)).card
  let tmem2 := (st.tmem ∪ depToks z_j st.listSlot o.dep) \ o.tret
  let ht := (tmem2.filter (fun x => x.2.2 = z_j' x.2.1)).card
  let retPrimes := o.tret.image (fun x => x.2.1)
  let fresh := (L' \ L) \ retPrimes
  ((ϑ : W) ^ (hs + ht)) *
    (∏ p ∈ retPrimes, (((V p)⁻¹ : Wˣ) : W)) *
    (∏ p ∈ fresh, ν p)

/-- Valid pre-existing tagged-memory return subsets `tret ⊆ st.tmem`:
each returning token's prime lies in `L' \ L` with matching line `z_j'`, and distinct tokens in
`tret` correspond to distinct primes (at most one returning token per prime). -/
def validReturns (L L' : Finset P) (z_j' : (p : P) → Line p)
    (tmem : Finset (TaggedTok nSlots Line)) : Finset (Finset (TaggedTok nSlots Line)) :=
  tmem.powerset.filter (fun tret =>
    (∀ x ∈ tret, x.2.1 ∈ L' \ L ∧ x.2.2 = z_j' x.2.1) ∧
    Set.InjOn (fun x : TaggedTok nSlots Line => x.2.1) (tret : Set (TaggedTok nSlots Line)))

/-- All valid tagged `O_j` choices obeying the post-`O_j` memory cap `tmem2.card ≤ cap`. -/
def validOChoices (N₀ N_step m cap : ℕ) (j : Fin m)
    (L L' : Finset P) (hdiff : (L' \ L).card ≤ N_step)
    (z_j z_j' : (p : P) → Line p)
    (st : TaggedState (slotCount N₀ N_step m cap) P Line) :
    Finset (OChoice (slotCount N₀ N_step m cap) P Line) :=
  ((L \ L').powerset.biUnion fun dep =>
    (validReturns L L' z_j' st.tmem).image fun tret =>
      OChoice.mk dep tret).filter
    (fun o => (stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o).tmem.card ≤ cap)

omit [Fintype P] in
lemma mem_validReturns {L L' : Finset P} {z_j' : (p : P) → Line p}
    {tmem tret : Finset (TaggedTok nSlots Line)}
    (hsub : tret ⊆ tmem)
    (hpr : ∀ x ∈ tret, x.2.1 ∈ L' \ L ∧ x.2.2 = z_j' x.2.1)
    (hinj : Set.InjOn (fun x : TaggedTok nSlots Line => x.2.1) (tret : Set (TaggedTok nSlots Line))) :
    tret ∈ validReturns L L' z_j' tmem := by
  unfold validReturns
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hpr, hinj⟩

lemma mem_validOChoices {j : Fin m} {L L' : Finset P} {hdiff : (L' \ L).card ≤ N_step}
    {z_j z_j' : (p : P) → Line p} {st : TaggedState nSlots P Line} {o : OChoice nSlots P Line}
    (hdep : o.dep ⊆ L \ L')
    (htret : o.tret ∈ validReturns L L' z_j' st.tmem)
    (hcap : (stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o).tmem.card ≤ cap) :
    o ∈ validOChoices N₀ N_step m cap j L L' hdiff z_j z_j' st := by
  unfold validOChoices
  refine Finset.mem_filter.mpr ⟨?_, hcap⟩
  refine Finset.mem_biUnion.mpr ⟨o.dep, Finset.mem_powerset.mpr hdep, ?_⟩
  exact Finset.mem_image.mpr ⟨o.tret, htret, rfl⟩

lemma stepTaggedO_val_fresh {j : Fin m} {L L' : Finset P} {hdiff : (L' \ L).card ≤ N_step}
    (z_j : (p : P) → Line p) (st : TaggedState nSlots P Line) (o : OChoice nSlots P Line)
    {p : P} {s : Fin nSlots}
    (hp : p ∈ (L' \ L) \ o.tret.image (fun x => x.2.1))
    (hs : oFreshSlotOf N₀ N_step m cap j L L' hdiff p = some s) :
    (stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o).val s = p := by
  unfold stepTaggedO
  dsimp only
  have hex : ∃ q ∈ (L' \ L) \ o.tret.image (fun x => x.2.1),
      oFreshSlotOf N₀ N_step m cap j L L' hdiff q = some s := ⟨p, hp, hs⟩
  rw [dif_pos hex]
  exact oFreshSlotOf_inj (Classical.choose_spec hex).2 hs

lemma stepTaggedO_val_old {j : Fin m} {L L' : Finset P} {hdiff : (L' \ L).card ≤ N_step}
    (z_j : (p : P) → Line p) (st : TaggedState nSlots P Line) (o : OChoice nSlots P Line)
    {s : Fin nSlots} (hs : s.1 < oSlotBase N₀ N_step cap j.1) :
    (stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o).val s = st.val s := by
  unfold stepTaggedO
  dsimp only
  rw [dif_neg]
  rintro ⟨q, _, hq⟩
  unfold oFreshSlotOf at hq
  by_cases hq' : q ∈ L' \ L
  · rw [dif_pos hq'] at hq
    have hv : oSlotBase N₀ N_step cap j.1 + rankIn (L' \ L) q = s.1 :=
      congrArg Fin.val (Option.some.inj hq)
    omega
  · rw [dif_neg hq'] at hq; contradiction

lemma stepTaggedO_valid {j : Fin m} {L L' : Finset P} {hdiff : (L' \ L).card ≤ N_step}
    (z_j z_j' : (p : P) → Line p)
    {st : TaggedState nSlots P Line} (hv : ValidState (oSlotBase N₀ N_step cap j.1) L st)
    (o : OChoice nSlots P Line) (hdep : o.dep ⊆ L \ L')
    (htret : o.tret ∈ validReturns L L' z_j' st.tmem) :
    ValidState (gSlotBase N₀ N_step cap (j.1 + 1)) L'
      (stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o) := by
  have htret_sub : o.tret ⊆ st.tmem :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp htret).1
  have htret_props := (Finset.mem_filter.mp htret).2
  let retPrimes := o.tret.image (fun x => x.2.1)
  let fresh := (L' \ L) \ retPrimes
  have hmem_mid_uniq : ∀ x ∈ st.tmem ∪ depToks z_j st.listSlot o.dep,
      ∀ y ∈ st.tmem ∪ depToks z_j st.listSlot o.dep, x.1 = y.1 → x = y := by
    intro x hx y hy hfst
    rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact hv.hmem_uniq hx1 hy1 hfst
    · exfalso
      rcases Finset.mem_biUnion.mp hy2 with ⟨p, hp, hyp⟩
      have hpL : p ∈ L := (Finset.mem_sdiff.mp (hdep hp)).1
      rcases hv.hlist_active p hpL with ⟨s, hls, _, _⟩
      rw [hls] at hyp
      have hy_eq : y = (s, ⟨p, z_j p⟩) := Finset.mem_singleton.mp hyp
      exact hv.hdisj x hx1 p hpL s hls (hfst.trans (congrArg Prod.fst hy_eq))
    · exfalso
      rcases Finset.mem_biUnion.mp hx2 with ⟨p, hp, hxp⟩
      have hpL : p ∈ L := (Finset.mem_sdiff.mp (hdep hp)).1
      rcases hv.hlist_active p hpL with ⟨s, hls, _, _⟩
      rw [hls] at hxp
      have hx_eq : x = (s, ⟨p, z_j p⟩) := Finset.mem_singleton.mp hxp
      exact hv.hdisj y hy1 p hpL s hls (hfst.symm.trans (congrArg Prod.fst hx_eq))
    · rcases Finset.mem_biUnion.mp hx2 with ⟨p₁, hp₁, hxp₁⟩
      rcases Finset.mem_biUnion.mp hy2 with ⟨p₂, hp₂, hyp₂⟩
      rcases hv.hlist_active p₁ (Finset.mem_sdiff.mp (hdep hp₁)).1 with ⟨s₁, hls₁, _, hsv₁⟩
      rcases hv.hlist_active p₂ (Finset.mem_sdiff.mp (hdep hp₂)).1 with ⟨s₂, hls₂, _, hsv₂⟩
      rw [hls₁] at hxp₁; rw [hls₂] at hyp₂
      have hx_eq : x = (s₁, ⟨p₁, z_j p₁⟩) := Finset.mem_singleton.mp hxp₁
      have hy_eq : y = (s₂, ⟨p₂, z_j p₂⟩) := Finset.mem_singleton.mp hyp₂
      have hs12 : s₁ = s₂ := by rw [hx_eq, hy_eq] at hfst; exact hfst
      have hp12 : p₁ = p₂ := by rw [← hsv₁, hs12, hsv₂]
      subst hp12; subst hs12; rw [hx_eq, hy_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_union.mp hs with h1 | h2
    · have := hv.hbound s h1
      rw [← oSlotBase_add_step]; omega
    · rcases Finset.mem_biUnion.mp h2 with ⟨p, _, hps⟩
      rw [Option.mem_toFinset] at hps
      unfold oFreshSlotOf at hps
      split_ifs at hps with hp' <;> [skip; contradiction]
      have hsr := Option.some.inj hps
      rw [← oSlotBase_add_step]
      have hv' : oSlotBase N₀ N_step cap j.1 + rankIn (L' \ L) p = s.1 := congrArg Fin.val hsr
      have hr : rankIn (L' \ L) p < N_step := lt_of_lt_of_le (rankIn_lt hp') hdiff
      omega
  · intro x hx
    have hx_mid := (Finset.mem_sdiff.mp hx).1
    rcases Finset.mem_union.mp hx_mid with h1 | h2
    · have ha := hv.hmem_active x h1
      exact ⟨Finset.mem_union_left _ ha.1,
        (stepTaggedO_val_old z_j st o (hv.hbound x.1 ha.1)).trans ha.2⟩
    · rcases Finset.mem_biUnion.mp h2 with ⟨p, hp, hxp⟩
      rcases hv.hlist_active p (Finset.mem_sdiff.mp (hdep hp)).1 with ⟨s, hls, hsa, hsv⟩
      rw [hls] at hxp
      have hx_eq : x = (s, ⟨p, z_j p⟩) := Finset.mem_singleton.mp hxp
      rw [hx_eq]
      exact ⟨Finset.mem_union_left _ hsa,
        (stepTaggedO_val_old z_j st o (hv.hbound s hsa)).trans hsv⟩
  · intro x hx y hy hfst
    exact hmem_mid_uniq x (Finset.sdiff_subset (Finset.mem_coe.mp hx))
      y (Finset.sdiff_subset (Finset.mem_coe.mp hy)) hfst
  · intro p hp
    by_cases hpL : p ∈ L
    · have hp_inter : p ∈ L ∩ L' := Finset.mem_inter.mpr ⟨hpL, hp⟩
      rcases hv.hlist_active p hpL with ⟨s, hls, hsa, hsv⟩
      refine ⟨s, ?_, Finset.mem_union_left _ hsa,
        (stepTaggedO_val_old z_j st o (hv.hbound s hsa)).trans hsv⟩
      change (if p ∈ L ∩ L' then st.listSlot p else _) = some s
      rw [if_pos hp_inter, hls]
    · have hp_inter : p ∉ L ∩ L' := fun h => hpL (Finset.mem_inter.mp h).1
      have hp_diff : p ∈ L' \ L := Finset.mem_sdiff.mpr ⟨hp, hpL⟩
      by_cases hex : ∃ x ∈ o.tret, x.2.1 = p
      · let x := Classical.choose hex
        have hx : x ∈ o.tret ∧ x.2.1 = p := Classical.choose_spec hex
        have ha := hv.hmem_active x (htret_sub hx.1)
        refine ⟨x.1, ?_, Finset.mem_union_left _ ha.1,
          (stepTaggedO_val_old z_j st o (hv.hbound x.1 ha.1)).trans (ha.2.trans hx.2)⟩
        change (if p ∈ L ∩ L' then st.listSlot p else
          if h : ∃ y ∈ o.tret, y.2.1 = p then some (Classical.choose h).1 else _) = some x.1
        rw [if_neg hp_inter, dif_pos hex]
      · have hp_fresh : p ∈ fresh := by
          refine Finset.mem_sdiff.mpr ⟨hp_diff, ?_⟩
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨x, hx, hxp⟩
          exact hex ⟨x, hx, hxp⟩
        let s := oFreshSlot N₀ N_step m cap j
          ⟨rankIn (L' \ L) p, lt_of_lt_of_le (rankIn_lt hp_diff) hdiff⟩
        have hs : oFreshSlotOf N₀ N_step m cap j L L' hdiff p = some s := by
          simp [oFreshSlotOf, hp_diff, s]
        refine ⟨s, ?_, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp_fresh, by
          rw [Option.mem_toFinset]; exact hs⟩), stepTaggedO_val_fresh z_j st o hp_fresh hs⟩
        change (if p ∈ L ∩ L' then st.listSlot p else
          if h : ∃ y ∈ o.tret, y.2.1 = p then some (Classical.choose h).1 else
          if p ∈ fresh then oFreshSlotOf N₀ N_step m cap j L L' hdiff p else none) = some s
        rw [if_neg hp_inter, dif_neg hex, if_pos hp_fresh, hs]
  · intro x hx p hp s hls
    have hx_mid := (Finset.mem_sdiff.mp hx).1
    have hx_not_ret := (Finset.mem_sdiff.mp hx).2
    by_cases hpL : p ∈ L
    · have hp_inter : p ∈ L ∩ L' := Finset.mem_inter.mpr ⟨hpL, hp⟩
      have hls_old : st.listSlot p = some s := by
        change (if p ∈ L ∩ L' then st.listSlot p else _) = some s at hls
        rwa [if_pos hp_inter] at hls
      rcases Finset.mem_union.mp hx_mid with h1 | h2
      · exact hv.hdisj x h1 p hpL s hls_old
      · rcases Finset.mem_biUnion.mp h2 with ⟨q, hq, hxq⟩
        have hqL : q ∈ L := (Finset.mem_sdiff.mp (hdep hq)).1
        have hq_not_L' : q ∉ L' := (Finset.mem_sdiff.mp (hdep hq)).2
        rcases hv.hlist_active q hqL with ⟨sq, hlsq, _, hsvq⟩
        rcases hv.hlist_active p hpL with ⟨sp, hlsp, _, hsvp⟩
        have hssp : s = sp := Option.some.inj (hls_old.symm.trans hlsp)
        rw [hlsq] at hxq
        have hx_eq : x = (sq, ⟨q, z_j q⟩) := Finset.mem_singleton.mp hxq
        intro heq
        have hsqsp : sq = sp := by rw [hx_eq] at heq; exact heq.trans hssp
        have hqp : q = p := by rw [← hsvq, hsqsp, hsvp]
        exact hq_not_L' (hqp ▸ hp)
    · have hp_inter : p ∉ L ∩ L' := fun h => hpL (Finset.mem_inter.mp h).1
      by_cases hex : ∃ y ∈ o.tret, y.2.1 = p
      · have hs_eq : s = (Classical.choose hex).1 := by
          change (if p ∈ L ∩ L' then st.listSlot p else
            if h : ∃ y ∈ o.tret, y.2.1 = p then some (Classical.choose h).1 else _) = some s at hls
          rw [if_neg hp_inter, dif_pos hex] at hls
          exact (Option.some.inj hls).symm
        let y := Classical.choose hex
        have hy : y ∈ o.tret ∧ y.2.1 = p := Classical.choose_spec hex
        rw [hs_eq]
        rcases Finset.mem_union.mp hx_mid with h1 | h2
        · intro hfst
          exact hx_not_ret ((hv.hmem_uniq h1 (htret_sub hy.1) hfst) ▸ hy.1)
        · rcases Finset.mem_biUnion.mp h2 with ⟨q, hq, hxq⟩
          have hqL : q ∈ L := (Finset.mem_sdiff.mp (hdep hq)).1
          rcases hv.hlist_active q hqL with ⟨sq, hlsq, _, _⟩
          rw [hlsq] at hxq
          have hx_eq : x = (sq, ⟨q, z_j q⟩) := Finset.mem_singleton.mp hxq
          intro hfst
          have hsq : y.1 = sq := by rw [hx_eq] at hfst; exact hfst.symm
          exact hv.hdisj y (htret_sub hy.1) q hqL sq hlsq hsq
      · have hp_diff : p ∈ L' \ L := Finset.mem_sdiff.mpr ⟨hp, hpL⟩
        have hp_fresh : p ∈ fresh := by
          refine Finset.mem_sdiff.mpr ⟨hp_diff, ?_⟩
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨y, hy, hyp⟩
          exact hex ⟨y, hy, hyp⟩
        have hs_fresh : oFreshSlotOf N₀ N_step m cap j L L' hdiff p = some s := by
          change (if p ∈ L ∩ L' then st.listSlot p else
            if h : ∃ y ∈ o.tret, y.2.1 = p then some (Classical.choose h).1 else
            if p ∈ fresh then oFreshSlotOf N₀ N_step m cap j L L' hdiff p else none) = some s at hls
          rwa [if_neg hp_inter, dif_neg hex, if_pos hp_fresh] at hls
        unfold oFreshSlotOf at hs_fresh
        rw [dif_pos hp_diff] at hs_fresh
        have hs_ge : oSlotBase N₀ N_step cap j.1 ≤ s.1 := by
          have hv' : oSlotBase N₀ N_step cap j.1 + rankIn (L' \ L) p = s.1 :=
            congrArg Fin.val (Option.some.inj hs_fresh)
          omega
        have hx_lt : x.1.1 < oSlotBase N₀ N_step cap j.1 := by
          rcases Finset.mem_union.mp hx_mid with h1 | h2
          · exact hv.hbound x.1 (hv.hmem_active x h1).1
          · rcases Finset.mem_biUnion.mp h2 with ⟨q, hq, hxq⟩
            rcases hv.hlist_active q (Finset.mem_sdiff.mp (hdep hq)).1 with ⟨sq, hlsq, hsqa, _⟩
            rw [hlsq] at hxq
            have hx_eq : x = (sq, ⟨q, z_j q⟩) := Finset.mem_singleton.mp hxq
            rw [hx_eq]
            exact hv.hbound sq hsqa
        intro heq
        have := congrArg Fin.val heq
        omega

lemma stepTaggedO_injOn_iff {j : Fin m} {L L' : Finset P} {hdiff : (L' \ L).card ≤ N_step}
    (z_j : (p : P) → Line p)
    {st : TaggedState nSlots P Line} (hv : ValidState (oSlotBase N₀ N_step cap j.1) L st)
    (o : OChoice nSlots P Line) :
    Set.InjOn (stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o).val
        ((stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o).active : Set (Fin nSlots)) ↔
      Set.InjOn st.val (st.active : Set (Fin nSlots)) ∧
      ∀ p ∈ (L' \ L) \ o.tret.image (fun x => x.2.1), p ∉ st.active.image st.val := by
  let st2 := stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o
  let fresh := (L' \ L) \ o.tret.image (fun x => x.2.1)
  constructor
  · intro hinj2
    refine ⟨?_, ?_⟩
    · intro s₁ hs₁ s₂ hs₂ hval
      apply hinj2 (Finset.mem_union_left _ hs₁) (Finset.mem_union_left _ hs₂)
      rw [stepTaggedO_val_old z_j st o (hv.hbound s₁ hs₁),
          stepTaggedO_val_old z_j st o (hv.hbound s₂ hs₂)]
      exact hval
    · intro p hp hmem
      rcases Finset.mem_image.mp hmem with ⟨s, hs, hval⟩
      have hp_diff : p ∈ L' \ L := (Finset.mem_sdiff.mp hp).1
      let s' := oFreshSlot N₀ N_step m cap j ⟨rankIn (L' \ L) p, lt_of_lt_of_le (rankIn_lt hp_diff) hdiff⟩
      have hs'_of : oFreshSlotOf N₀ N_step m cap j L L' hdiff p = some s' := by
        simp [oFreshSlotOf, hp_diff, s']
      have hs' : s' ∈ st2.active :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, by rw [Option.mem_toFinset]; exact hs'_of⟩)
      have hss : s = s' := hinj2 (Finset.mem_union_left _ hs) hs' (by
        rw [stepTaggedO_val_old z_j st o (hv.hbound s hs),
            stepTaggedO_val_fresh z_j st o hp hs'_of]
        exact hval)
      have hsb := hv.hbound s hs
      have hv' : s.1 = oSlotBase N₀ N_step cap j.1 + rankIn (L' \ L) p := congrArg Fin.val hss
      omega
  · rintro ⟨hinj, hfresh⟩ s₁ hs₁ s₂ hs₂ hval
    rcases Finset.mem_union.mp hs₁ with h1a | h1b <;> rcases Finset.mem_union.mp hs₂ with h2a | h2b
    · rw [stepTaggedO_val_old z_j st o (hv.hbound s₁ h1a),
          stepTaggedO_val_old z_j st o (hv.hbound s₂ h2a)] at hval
      exact hinj h1a h2a hval
    · exfalso
      rcases Finset.mem_biUnion.mp h2b with ⟨p, hp, hps⟩
      rw [Option.mem_toFinset] at hps
      rw [stepTaggedO_val_old z_j st o (hv.hbound s₁ h1a),
          stepTaggedO_val_fresh z_j st o hp hps] at hval
      exact hfresh p hp (Finset.mem_image.mpr ⟨s₁, h1a, hval⟩)
    · exfalso
      rcases Finset.mem_biUnion.mp h1b with ⟨p, hp, hps⟩
      rw [Option.mem_toFinset] at hps
      rw [stepTaggedO_val_fresh z_j st o hp hps,
          stepTaggedO_val_old z_j st o (hv.hbound s₂ h2a)] at hval
      exact hfresh p hp (Finset.mem_image.mpr ⟨s₂, h2a, hval.symm⟩)
    · rcases Finset.mem_biUnion.mp h1b with ⟨p₁, hp₁, hps₁⟩
      rcases Finset.mem_biUnion.mp h2b with ⟨p₂, hp₂, hps₂⟩
      rw [Option.mem_toFinset] at hps₁ hps₂
      rw [stepTaggedO_val_fresh z_j st o hp₁ hps₁,
          stepTaggedO_val_fresh z_j st o hp₂ hps₂] at hval
      subst hval
      exact Option.some.inj (hps₁.symm.trans hps₂)

lemma stepTaggedO_image_val {j : Fin m} {L L' : Finset P} {hdiff : (L' \ L).card ≤ N_step}
    (z_j : (p : P) → Line p)
    {st : TaggedState nSlots P Line} (hv : ValidState (oSlotBase N₀ N_step cap j.1) L st)
    (o : OChoice nSlots P Line) :
    (stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o).active.image
        (stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o).val =
      st.active.image st.val ∪ ((L' \ L) \ o.tret.image (fun x => x.2.1)) := by
  ext p
  simp only [Finset.mem_image, Finset.mem_union]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases Finset.mem_union.mp hs with h1 | h2
    · left; exact ⟨s, h1, (stepTaggedO_val_old z_j st o (hv.hbound s h1)).symm⟩
    · right
      rcases Finset.mem_biUnion.mp h2 with ⟨q, hq, hqs⟩
      rw [Option.mem_toFinset] at hqs
      rw [stepTaggedO_val_fresh z_j st o hq hqs]
      exact hq
  · rintro (⟨s, hs, rfl⟩ | hp)
    · exact ⟨s, Finset.mem_union_left _ hs, stepTaggedO_val_old z_j st o (hv.hbound s hs)⟩
    · have hp_diff : p ∈ L' \ L := (Finset.mem_sdiff.mp hp).1
      let s := oFreshSlot N₀ N_step m cap j ⟨rankIn (L' \ L) p, lt_of_lt_of_le (rankIn_lt hp_diff) hdiff⟩
      have hs : oFreshSlotOf N₀ N_step m cap j L L' hdiff p = some s := by
        simp [oFreshSlotOf, hp_diff, s]
      exact ⟨s, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, by rw [Option.mem_toFinset]; exact hs⟩),
        stepTaggedO_val_fresh z_j st o hp hs⟩

lemma stepTaggedO_image_tmem {j : Fin m} {L L' : Finset P} {hdiff : (L' \ L).card ≤ N_step}
    (z_j z_j' : (p : P) → Line p)
    {st : TaggedState nSlots P Line} (hv : ValidState (oSlotBase N₀ N_step cap j.1) L st)
    (hinj : Set.InjOn st.val (st.active : Set (Fin nSlots)))
    (o : OChoice nSlots P Line) (hdep : o.dep ⊆ L \ L')
    (htret : o.tret ∈ validReturns L L' z_j' st.tmem) :
    (stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o).tmem.image Prod.snd =
      ((st.tmem.image Prod.snd) ∪ o.dep.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})) \
        (o.tret.image (fun x => x.2.1)).biUnion (fun p => {(⟨p, z_j' p⟩ : Sigma Line)}) := by
  have htret_sub : o.tret ⊆ st.tmem :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp htret).1
  have htret_props := (Finset.mem_filter.mp htret).2.1
  let tmid := st.tmem ∪ depToks z_j st.listSlot o.dep
  have hsnd_mid : Set.InjOn Prod.snd (tmid : Set (TaggedTok nSlots Line)) := by
    intro x hx y hy hxy
    have hact : ∀ w ∈ tmid, w.1 ∈ st.active ∧ st.val w.1 = w.2.1 := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact hv.hmem_active w h1
      · rcases Finset.mem_biUnion.mp h2 with ⟨p, hp, hwp⟩
        rcases hv.hlist_active p (Finset.mem_sdiff.mp (hdep hp)).1 with ⟨s, hls, hsa, hsv⟩
        rw [hls] at hwp
        have hw_eq : w = (s, ⟨p, z_j p⟩) := Finset.mem_singleton.mp hwp
        rw [hw_eq]; exact ⟨hsa, hsv⟩
    have hx' := hact x hx
    have hy' := hact y hy
    have hs : x.1 = y.1 := hinj hx'.1 hy'.1 (hx'.2.trans ((congrArg Sigma.fst hxy).trans hy'.2.symm))
    exact Prod.ext hs hxy
  change (tmid \ o.tret).image Prod.snd = _
  rw [image_sdiff_of_injOn (htret_sub.trans Finset.subset_union_left) hsnd_mid]
  rw [Finset.image_union]
  congr 1
  · congr 1
    ext y
    simp only [depToks, Finset.mem_image, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨x, ⟨p, hp, hxp⟩, rfl⟩
      rcases hv.hlist_active p (Finset.mem_sdiff.mp (hdep hp)).1 with ⟨s, hls, _, _⟩
      rw [hls] at hxp
      have hx_eq : x = (s, ⟨p, z_j p⟩) := Finset.mem_singleton.mp hxp
      exact ⟨p, hp, by rw [hx_eq]⟩
    · rintro ⟨p, hp, rfl⟩
      rcases hv.hlist_active p (Finset.mem_sdiff.mp (hdep hp)).1 with ⟨s, hls, _, _⟩
      exact ⟨(s, ⟨p, z_j p⟩), ⟨p, hp, by rw [hls]; exact Finset.mem_singleton_self _⟩, rfl⟩
  · ext y
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2.1, ⟨x, hx, rfl⟩, Sigma.ext rfl (heq_of_eq (htret_props x hx).2)⟩
    · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, Sigma.ext rfl (heq_of_eq (htret_props x hx).2)⟩

/-- Exact step-level match between `applyGlobalO` (capped at `cap`) and the sum over tagged
`O_j` choices, preserving original slots on memory returns. -/
theorem stepTaggedO_sum_eq_applyGlobalO (j : Fin m)
    (L L' : Finset P) (hdiff : (L' \ L).card ≤ N_step)
    (z_j z_j' : (p : P) → Line p) (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (st : TaggedState nSlots P Line) (hv : ValidState (oSlotBase N₀ N_step cap j.1) L st)
    (hinj : Set.InjOn st.val (st.active : Set (Fin nSlots)))
    (cont : Payoff Line W) (F : TaggedState nSlots P Line → W)
    (hF : ∀ st2, ValidState (gSlotBase N₀ N_step cap (j.1 + 1)) L' st2 → st2.tmem.card ≤ cap →
      F st2 = if Set.InjOn st2.val (st2.active : Set (Fin nSlots)) then
        cont (st2.tmem.image Prod.snd) (st2.active.image st2.val) else 0) :
    applyGlobalO L L' z_j z_j' V ν ϑ
        (fun mem used => if mem.card ≤ cap then cont mem used else 0)
        (st.tmem.image Prod.snd) (st.active.image st.val) =
      if ∀ p ∈ L ∩ L', z_j p = z_j' p then
        ∑ o ∈ validOChoices N₀ N_step m cap j L L' hdiff z_j z_j' st,
          oWeight L L' z_j z_j' V ν ϑ st o * F (stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o)
      else 0 := by
  unfold applyGlobalO
  by_cases hline : ∀ p ∈ L ∩ L', z_j p = z_j' p
  · rw [if_pos hline, if_pos hline]
    let mem := st.tmem.image Prod.snd
    let used := st.active.image st.val
    -- Expand `validOChoices` sum into `dep ∈ (L \ L').powerset` and `tret ∈ validReturns`
    have hrhs_expand :
        (∑ o ∈ validOChoices N₀ N_step m cap j L L' hdiff z_j z_j' st,
            oWeight L L' z_j z_j' V ν ϑ st o * F (stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o)) =
        ∑ dep ∈ (L \ L').powerset,
          ∑ tret ∈ validReturns L L' z_j' st.tmem,
            let o : OChoice nSlots P Line := ⟨dep, tret⟩
            let st2 := stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o
            if st2.tmem.card ≤ cap then
              oWeight L L' z_j z_j' V ν ϑ st o * F st2
            else 0 := by
      unfold validOChoices
      rw [Finset.sum_filter, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun dep _ => ?_)
        rw [Finset.sum_image]
        intro t₁ _ t₂ _ heq; cases heq; rfl
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro o ho1 ho2
        rcases Finset.mem_image.mp ho1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp ho2 with ⟨_, _, heq⟩
        exact hne (by cases heq; rfl)
    rw [hrhs_expand]
    refine Finset.sum_congr rfl (fun dep hdep => ?_)
    have hdep_sub : dep ⊆ L \ L' := Finset.mem_powerset.mp hdep
    -- Restrict LHS `ret ∈ (L' \ L).powerset` to `∀ p ∈ ret, ⟨p, z_j' p⟩ ∈ mem`
    let goodRet := (L' \ L).powerset.filter (fun ret => ∀ p ∈ ret, (⟨p, z_j' p⟩ : Sigma Line) ∈ mem)
    have hlhs_filt :
        (∑ ret ∈ (L' \ L).powerset,
          if (∀ p ∈ ret, (⟨p, z_j' p⟩ : Sigma Line) ∈ mem) ∧ (∀ p ∈ (L' \ L) \ ret, p ∉ used) then
            let mem1 := mem ∪ dep.biUnion (fun p => {⟨p, z_j p⟩})
            let mem2 := mem1 \ ret.biUnion (fun p => {⟨p, z_j' p⟩})
            let hs := (mem.filter (fun x => x.2 = z_j x.1)).card
            let ht := (mem2.filter (fun x => x.2 = z_j' x.1)).card
            ((ϑ : W) ^ (hs + ht)) * (∏ p ∈ ret, (((V p)⁻¹ : Wˣ) : W)) *
              (∏ p ∈ (L' \ L) \ ret, ν p) *
              (if mem2.card ≤ cap then cont mem2 (used ∪ ((L' \ L) \ ret)) else 0)
          else 0) =
        ∑ ret ∈ goodRet,
          if ∀ p ∈ (L' \ L) \ ret, p ∉ used then
            let mem1 := mem ∪ dep.biUnion (fun p => {⟨p, z_j p⟩})
            let mem2 := mem1 \ ret.biUnion (fun p => {⟨p, z_j' p⟩})
            let hs := (mem.filter (fun x => x.2 = z_j x.1)).card
            let ht := (mem2.filter (fun x => x.2 = z_j' x.1)).card
            ((ϑ : W) ^ (hs + ht)) * (∏ p ∈ ret, (((V p)⁻¹ : Wˣ) : W)) *
              (∏ p ∈ (L' \ L) \ ret, ν p) *
              (if mem2.card ≤ cap then cont mem2 (used ∪ ((L' \ L) \ ret)) else 0)
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun ret _ => ?_)
      by_cases h1 : ∀ p ∈ ret, (⟨p, z_j' p⟩ : Sigma Line) ∈ mem
      · by_cases h2 : ∀ p ∈ (L' \ L) \ ret, p ∉ used
        · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
        · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2]
      · rw [if_neg (fun h => h1 h.1), if_neg h1]
    rw [hlhs_filt]
    -- Bijection between `tret ∈ validReturns` and `ret ∈ goodRet` via `tret ↦ tret.image (fun x => x.2.1)`
    symm
    refine Finset.sum_bij (fun tret _ => tret.image (fun x => x.2.1)) ?_ ?_ ?_ ?_
    · intro tret htret
      dsimp only
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp htret).1
      have hpr := (Finset.mem_filter.mp htret).2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        exact (hpr x hx).1
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        refine Finset.mem_image.mpr ⟨x, hsub hx, ?_⟩
        exact Sigma.ext rfl (heq_of_eq (hpr x hx).2)
    · intro tret₁ h1 tret₂ h2 heq
      dsimp only at heq
      have hsub₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
      have hsub₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
      have hpinj := hv.prime_injOn hinj
      ext x
      constructor <;> intro hx
      · have hmem : x.2.1 ∈ tret₂.image (fun y => y.2.1) := heq ▸ Finset.mem_image_of_mem _ hx
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
        exact (hpinj (hsub₂ hy) (hsub₁ hx) hyx) ▸ hy
      · have hmem : x.2.1 ∈ tret₁.image (fun y => y.2.1) := heq.symm ▸ Finset.mem_image_of_mem _ hx
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
        exact (hpinj (hsub₁ hy) (hsub₂ hx) hyx) ▸ hy
    · intro ret hret
      rcases Finset.mem_filter.mp hret with ⟨hsub, hmem_ret⟩
      rw [Finset.mem_powerset] at hsub
      let tret := st.tmem.filter (fun x => x.2.1 ∈ ret ∧ x.2.2 = z_j' x.2.1)
      refine ⟨tret, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        ⟨fun x hx => ⟨hsub (Finset.mem_filter.mp hx).2.1, (Finset.mem_filter.mp hx).2.2⟩,
         (hv.prime_injOn hinj).mono (Finset.filter_subset _ _)⟩⟩, ?_⟩
      ext p
      simp only [tret, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hpr, _⟩, rfl⟩; exact hpr
      · intro hp
        rcases Finset.mem_image.mp (hmem_ret p hp) with ⟨x, hx, hxe⟩
        have hp_eq : x.2.1 = p := congrArg Sigma.fst hxe
        have hz_eq : x.2.2 = z_j' x.2.1 := by
          cases x with
          | mk s tok =>
            cases tok with
            | mk p' l' =>
              dsimp only at hxe hp_eq ⊢
              subst hp_eq
              exact eq_of_heq (Sigma.mk.inj_iff.mp hxe).2
        exact ⟨x, ⟨hx, hp_eq ▸ hp, hz_eq⟩, hp_eq⟩
    · intro tret htret
      dsimp only
      let o : OChoice nSlots P Line := ⟨dep, tret⟩
      let st2 := stepTaggedO N₀ N_step m cap j L L' hdiff z_j st o
      let ret := tret.image (fun x => x.2.1)
      have hv2 : ValidState (gSlotBase N₀ N_step cap (j.1 + 1)) L' st2 :=
        stepTaggedO_valid z_j z_j' hv o hdep_sub htret
      have hinj2_iff : Set.InjOn st2.val (st2.active : Set (Fin nSlots)) ↔
          ∀ p ∈ (L' \ L) \ ret, p ∉ used := by
        rw [stepTaggedO_injOn_iff z_j hv o]
        simp only [hinj, true_and, ret, used, o]
      by_cases hfresh : ∀ p ∈ (L' \ L) \ ret, p ∉ used
      · have hinj2 : Set.InjOn st2.val (st2.active : Set (Fin nSlots)) := hinj2_iff.mpr hfresh
        have hmem2 : st2.tmem.image Prod.snd =
            (mem ∪ dep.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})) \
              ret.biUnion (fun p => {(⟨p, z_j' p⟩ : Sigma Line)}) :=
          stepTaggedO_image_tmem z_j z_j' hv hinj o hdep_sub htret
        have hcard2 : st2.tmem.card =
            ((mem ∪ dep.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})) \
              ret.biUnion (fun p => {(⟨p, z_j' p⟩ : Sigma Line)})).card := by
          rw [← hmem2, hv2.card_image_snd hinj2]
        have hused2 : st2.active.image st2.val = used ∪ ((L' \ L) \ ret) :=
          stepTaggedO_image_val z_j hv o
        have hs_eq : (st.tmem.filter (fun x => x.2.2 = z_j x.2.1)).card =
            (mem.filter (fun x => x.2 = z_j x.1)).card :=
          hv.card_filter_match hinj z_j
        have ht_eq : (st2.tmem.filter (fun x => x.2.2 = z_j' x.2.1)).card =
            (((mem ∪ dep.biUnion (fun p => {(⟨p, z_j p⟩ : Sigma Line)})) \
              ret.biUnion (fun p => {(⟨p, z_j' p⟩ : Sigma Line)})).filter
                (fun x => x.2 = z_j' x.1)).card := by
          rw [← hmem2]
          exact hv2.card_filter_match hinj2 z_j'
        rw [if_pos hfresh]
        by_cases hcap2 : st2.tmem.card ≤ cap
        · rw [if_pos hcap2, hF st2 hv2 hcap2, if_pos hinj2, hmem2, hused2]
          rw [← hcard2, if_pos hcap2]
          unfold oWeight
          change (((ϑ : W) ^ ((st.tmem.filter (fun x => x.2.2 = z_j x.2.1)).card +
              (st2.tmem.filter (fun x => x.2.2 = z_j' x.2.1)).card)) *
            (∏ p ∈ ret, (((V p)⁻¹ : Wˣ) : W)) * (∏ p ∈ (L' \ L) \ ret, ν p)) * _ = _
          rw [hs_eq, ht_eq]
        · rw [if_neg hcap2]
          rw [← hcard2, if_neg hcap2, mul_zero]
      · have hninj2 : ¬ Set.InjOn st2.val (st2.active : Set (Fin nSlots)) := mt hinj2_iff.mp hfresh
        rw [if_neg hfresh]
        by_cases hcap2 : st2.tmem.card ≤ cap
        · rw [if_pos hcap2, hF st2 hv2 hcap2, if_neg hninj2, mul_zero]
        · rw [if_neg hcap2]
  · rw [if_neg hline, if_neg hline]

/-! ### Full Chain Enumeration & Evaluation -/

/-- Enumerate all capped slot-tagged histories for the suffix `rem ≤ m` starting from `st`. -/
def chainHistories (N₀ N_step m cap : ℕ)
    (lists : Fin (m + 1) → Finset P)
    (hstep : ∀ k : Fin m, (lists k.succ \ lists k.castSucc).card ≤ N_step)
    (z : (p : P) → Fin (m + 1) → Line p) :
    (rem : ℕ) → rem ≤ m → TaggedState (slotCount N₀ N_step m cap) P Line →
      Finset (ChainHist (slotCount N₀ N_step m cap) P Line cap rem)
  | 0, _, st =>
      let j := Fin.last m
      ((validGChoices N₀ N_step m cap j (fun p => z p j) st).filter
        (fun g => (stepTaggedG N₀ N_step m cap j (fun p => z p j) st g).tmem = ∅)).image
        ChainHist.last
  | r + 1, hr, st =>
      let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
      let j' : Fin (m + 1) := ⟨m - r, by omega⟩
      let k : Fin m := ⟨m - (r + 1), by omega⟩
      have hk1 : k.castSucc = j := Fin.ext rfl
      have hk2 : k.succ = j' := Fin.ext (by dsimp [k, j']; omega)
      have hdiff : (lists j' \ lists j).card ≤ N_step := by rw [← hk1, ← hk2]; exact hstep k
      (validGChoices N₀ N_step m cap j (fun p => z p j) st).biUnion fun g =>
        let st1 := stepTaggedG N₀ N_step m cap j (fun p => z p j) st g
        if ∀ p ∈ lists j ∩ lists j', z p j = z p j' then
          (validOChoices N₀ N_step m cap k (lists j) (lists j') hdiff
              (fun p => z p j) (fun p => z p j') st1).biUnion fun o =>
            let st2 := stepTaggedO N₀ N_step m cap k (lists j) (lists j') hdiff
              (fun p => z p j) st1 o
            (chainHistories N₀ N_step m cap lists hstep z r (by omega) st2).image
              (ChainHist.step g o)
        else ∅

lemma mem_chainHistories_zero {lists : Fin (m + 1) → Finset P}
    {hstep : ∀ k : Fin m, (lists k.succ \ lists k.castSucc).card ≤ N_step}
    {z : (p : P) → Fin (m + 1) → Line p} {hr : 0 ≤ m}
    {st : TaggedState nSlots P Line} {g : GChoice nSlots P Line cap}
    (hg : g ∈ validGChoices N₀ N_step m cap (Fin.last m) (fun p => z p (Fin.last m)) st)
    (hemp : (stepTaggedG N₀ N_step m cap (Fin.last m) (fun p => z p (Fin.last m)) st g).tmem = ∅) :
    ChainHist.last g ∈ chainHistories N₀ N_step m cap lists hstep z 0 hr st := by
  dsimp only [chainHistories]
  exact Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hemp⟩, rfl⟩

lemma mem_chainHistories_succ {lists : Fin (m + 1) → Finset P}
    {hstep : ∀ k : Fin m, (lists k.succ \ lists k.castSucc).card ≤ N_step}
    {z : (p : P) → Fin (m + 1) → Line p} {r : ℕ} {hr : r + 1 ≤ m}
    {st : TaggedState nSlots P Line}
    {g : GChoice nSlots P Line cap} {o : OChoice nSlots P Line}
    {rest : ChainHist nSlots P Line cap r}
    (hg : g ∈ validGChoices N₀ N_step m cap ⟨m - (r + 1), by omega⟩
      (fun p => z p ⟨m - (r + 1), by omega⟩) st)
    (hline : ∀ p ∈ lists ⟨m - (r + 1), by omega⟩ ∩ lists ⟨m - r, by omega⟩,
      z p ⟨m - (r + 1), by omega⟩ = z p ⟨m - r, by omega⟩)
    (ho : o ∈ validOChoices N₀ N_step m cap ⟨m - (r + 1), by omega⟩
      (lists ⟨m - (r + 1), by omega⟩) (lists ⟨m - r, by omega⟩)
      (by
        let k : Fin m := ⟨m - (r + 1), by omega⟩
        have hk1 : k.castSucc = ⟨m - (r + 1), by omega⟩ := Fin.ext rfl
        have hk2 : k.succ = ⟨m - r, by omega⟩ := Fin.ext (by simp [k]; omega)
        rw [← hk1, ← hk2]; exact hstep k)
      (fun p => z p ⟨m - (r + 1), by omega⟩) (fun p => z p ⟨m - r, by omega⟩)
      (stepTaggedG N₀ N_step m cap ⟨m - (r + 1), by omega⟩ (fun p => z p ⟨m - (r + 1), by omega⟩) st g))
    (hrest : rest ∈ chainHistories N₀ N_step m cap lists hstep z r (by omega)
      (stepTaggedO N₀ N_step m cap ⟨m - (r + 1), by omega⟩
        (lists ⟨m - (r + 1), by omega⟩) (lists ⟨m - r, by omega⟩)
        (by
          let k : Fin m := ⟨m - (r + 1), by omega⟩
          have hk1 : k.castSucc = ⟨m - (r + 1), by omega⟩ := Fin.ext rfl
          have hk2 : k.succ = ⟨m - r, by omega⟩ := Fin.ext (by simp [k]; omega)
          rw [← hk1, ← hk2]; exact hstep k)
        (fun p => z p ⟨m - (r + 1), by omega⟩)
        (stepTaggedG N₀ N_step m cap ⟨m - (r + 1), by omega⟩ (fun p => z p ⟨m - (r + 1), by omega⟩) st g) o)) :
    ChainHist.step g o rest ∈ chainHistories N₀ N_step m cap lists hstep z (r + 1) hr st := by
  dsimp only [chainHistories]
  refine Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩
  rw [if_pos hline]
  refine Finset.mem_biUnion.mpr ⟨o, ho, ?_⟩
  exact Finset.mem_image.mpr ⟨rest, hrest, rfl⟩

/-- Evaluate a history `h` from incoming state `st`, returning `(finalState, chainWeight)`. -/
def evalChain (N₀ N_step m cap : ℕ)
    (lists : Fin (m + 1) → Finset P)
    (hstep : ∀ k : Fin m, (lists k.succ \ lists k.castSucc).card ≤ N_step)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ) :
    {rem : ℕ} → rem ≤ m → TaggedState (slotCount N₀ N_step m cap) P Line →
      ChainHist (slotCount N₀ N_step m cap) P Line cap rem →
      TaggedState (slotCount N₀ N_step m cap) P Line × W
  | 0, _, st, ChainHist.last g =>
      let j := Fin.last m
      (stepTaggedG N₀ N_step m cap j (fun p => z p j) st g,
       gWeight (fun p => z p j) (η j) V ν ϑ st.tmem g)
  | r + 1, hr, st, ChainHist.step g o rest =>
      let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
      let j' : Fin (m + 1) := ⟨m - r, by omega⟩
      let k : Fin m := ⟨m - (r + 1), by omega⟩
      have hk1 : k.castSucc = j := Fin.ext rfl
      have hk2 : k.succ = j' := Fin.ext (by dsimp [k, j']; omega)
      have hdiff : (lists j' \ lists j).card ≤ N_step := by rw [← hk1, ← hk2]; exact hstep k
      let st1 := stepTaggedG N₀ N_step m cap j (fun p => z p j) st g
      let st2 := stepTaggedO N₀ N_step m cap k (lists j) (lists j') hdiff (fun p => z p j) st1 o
      let res := evalChain N₀ N_step m cap lists hstep z η V ν ϑ (by omega) st2 rest
      (res.1,
       gWeight (fun p => z p j) (η j) V ν ϑ st.tmem g *
         (oWeight (lists j) (lists j') (fun p => z p j) (fun p => z p j') V ν ϑ st1 o * res.2))

/-- Along any history `h`, previously active slots stay active with unchanged prime values. -/
lemma evalChain_monotone (lists : Fin (m + 1) → Finset P)
    (hstep : ∀ k : Fin m, (lists k.succ \ lists k.castSucc).card ≤ N_step)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ) :
    ∀ (rem : ℕ) (hr : rem ≤ m) (st : TaggedState nSlots P Line)
      (h : ChainHist nSlots P Line cap rem),
      (∀ s ∈ st.active, s.1 < gSlotBase N₀ N_step cap (m - rem)) →
      st.active ⊆ (evalChain N₀ N_step m cap lists hstep z η V ν ϑ hr st h).1.active ∧
      ∀ s ∈ st.active, (evalChain N₀ N_step m cap lists hstep z η V ν ϑ hr st h).1.val s = st.val s := by
  intro rem
  induction rem with
  | zero =>
    intro hr st h hbd
    cases h with
    | last g =>
      dsimp only [evalChain]
      have hm0 : m - 0 = m := Nat.sub_zero m
      rw [hm0] at hbd
      refine ⟨Finset.subset_union_left, fun s hs => ?_⟩
      exact stepTaggedG_val_old (Fin.last m) (fun p => z p (Fin.last m)) st g (hbd s hs)
  | succ r ih =>
    intro hr st h hbd
    cases h with
    | step g o rest =>
      let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
      let j' : Fin (m + 1) := ⟨m - r, by omega⟩
      let k : Fin m := ⟨m - (r + 1), by omega⟩
      have hk1 : k.castSucc = j := Fin.ext rfl
      have hk2 : k.succ = j' := Fin.ext (by dsimp [k, j']; omega)
      have hdiff : (lists j' \ lists j).card ≤ N_step := by rw [← hk1, ← hk2]; exact hstep k
      let st1 := stepTaggedG N₀ N_step m cap j (fun p => z p j) st g
      let st2 := stepTaggedO N₀ N_step m cap k (lists j) (lists j') hdiff (fun p => z p j) st1 o
      have hbd1 : ∀ s ∈ st1.active, s.1 < oSlotBase N₀ N_step cap k.1 := by
        intro s hs
        rcases Finset.mem_union.mp hs with h1 | h2
        · have := hbd s h1
          have hkb : k.1 = m - (r + 1) := rfl
          change s.1 < gSlotBase N₀ N_step cap k.1 + cap
          rw [hkb]
          omega
        · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
          change gSlotBase N₀ N_step cap k.1 + i.1 < gSlotBase N₀ N_step cap k.1 + cap
          have hi : i.1 < cap := lt_of_lt_of_le i.2 (Nat.le_of_lt_succ g.len.2)
          omega
      have hbd2 : ∀ s ∈ st2.active, s.1 < gSlotBase N₀ N_step cap (m - r) := by
        intro s hs
        have hmr : m - r = k.1 + 1 := by dsimp [k]; omega
        rw [hmr, ← oSlotBase_add_step]
        rcases Finset.mem_union.mp hs with h1 | h2
        · have := hbd1 s h1; omega
        · rcases Finset.mem_biUnion.mp h2 with ⟨p, _, hps⟩
          rw [Option.mem_toFinset] at hps
          unfold oFreshSlotOf at hps
          split_ifs at hps with hp' <;> [skip; contradiction]
          have hv' : oSlotBase N₀ N_step cap k.1 + rankIn (lists j' \ lists j) p = s.1 :=
            congrArg Fin.val (Option.some.inj hps)
          have hr' : rankIn (lists j' \ lists j) p < N_step :=
            lt_of_lt_of_le (rankIn_lt hp') hdiff
          omega
      have hih := ih (by omega) st2 rest hbd2
      have hsub1 : st.active ⊆ st1.active := Finset.subset_union_left
      have hsub2 : st1.active ⊆ st2.active := Finset.subset_union_left
      refine ⟨hsub1.trans (hsub2.trans hih.1), fun s hs => ?_⟩
      have h1 := hih.2 s (hsub2 (hsub1 hs))
      have h2 := stepTaggedO_val_old (j := k) (L := lists j) (L' := lists j') (hdiff := hdiff)
        (fun p => z p j) st1 o (hbd1 s (hsub1 hs))
      have h3 := stepTaggedG_val_old (j := j) (fun p => z p j) st g (hbd s hs)
      exact h1.trans (h2.trans h3)

/-- Main inductive identity: for every suffix `rem ≤ m` and every valid tagged state `st`,
the capped operator chain `cappedChainFrom` (multiplied by the injectivity indicator on `st`)
equals the exact injective sum over `chainHistories`. -/
theorem cappedChainFrom_eq_slot_sum (lists : Fin (m + 1) → Finset P)
    (hstep : ∀ k : Fin m, (lists k.succ \ lists k.castSucc).card ≤ N_step)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ) :
    ∀ (rem : ℕ) (hr : rem ≤ m) (st : TaggedState nSlots P Line),
      ValidState (gSlotBase N₀ N_step cap (m - rem)) (lists ⟨m - rem, by omega⟩) st →
      (if Set.InjOn st.val (st.active : Set (Fin nSlots)) then
        cappedChainFrom lists z η V ν ϑ cap rem hr
          (st.tmem.image Prod.snd) (st.active.image st.val)
       else 0) =
      ∑ h ∈ chainHistories N₀ N_step m cap lists hstep z rem hr st,
        let res := evalChain N₀ N_step m cap lists hstep z η V ν ϑ hr st h
        if Set.InjOn res.1.val (res.1.active : Set (Fin nSlots)) then res.2 else 0 := by
  intro rem
  induction rem with
  | zero =>
    intro hr st hv
    by_cases hinj : Set.InjOn st.val (st.active : Set (Fin nSlots))
    · rw [if_pos hinj]
      dsimp only [cappedChainFrom, chainHistories]
      have hm0 : m - 0 = m := Nat.sub_zero m
      have hj_eq : (⟨m - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
      have hv' : ValidState (gSlotBase N₀ N_step cap (Fin.last m).1) (lists (Fin.last m)) st := by
        simpa [hm0, hj_eq] using hv
      rw [Finset.sum_image (fun g₁ _ g₂ _ heq => by cases heq; rfl)]
      rw [Finset.sum_filter]
      let F : TaggedState nSlots P Line → W := fun st1 =>
        if st1.tmem = ∅ then
          if Set.InjOn st1.val (st1.active : Set (Fin nSlots)) then 1 else 0
        else 0
      have hF : ∀ st1, ValidState (oSlotBase N₀ N_step cap (Fin.last m).1) (lists (Fin.last m)) st1 →
          st1.tmem.card ≤ cap →
          F st1 = if Set.InjOn st1.val (st1.active : Set (Fin nSlots)) then
            (if st1.tmem.image Prod.snd = ∅ then 1 else 0) else 0 := by
        intro st1 _ _
        dsimp only [F]
        by_cases h1 : st1.tmem = ∅ <;> by_cases h2 : Set.InjOn st1.val (st1.active : Set (Fin nSlots)) <;>
          simp [h1, h2, Finset.image_eq_empty]
      rw [stepTaggedG_sum_eq_applyGlobalG (Fin.last m) (fun p => z p (Fin.last m)) (η (Fin.last m))
        V ν ϑ st hv' hinj (fun mem _ => if mem = ∅ then 1 else 0) F hF]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      dsimp only [evalChain, F]
      split_ifs <;> simp
    · rw [if_neg hinj]
      symm
      refine Finset.sum_eq_zero (fun h _ => ?_)
      have hmon := evalChain_monotone lists hstep z η V ν ϑ 0 hr st h hv.hbound
      have hninj : ¬ Set.InjOn (evalChain N₀ N_step m cap lists hstep z η V ν ϑ hr st h).1.val
          ((evalChain N₀ N_step m cap lists hstep z η V ν ϑ hr st h).1.active : Set (Fin nSlots)) := by
        intro hinj'
        apply hinj
        intro s₁ hs₁ s₂ hs₂ hval
        exact hinj' (hmon.1 hs₁) (hmon.1 hs₂) ((hmon.2 s₁ hs₁).trans (hval.trans (hmon.2 s₂ hs₂).symm))
      rw [if_neg hninj]
  | succ r ih =>
    intro hr st hv
    by_cases hinj : Set.InjOn st.val (st.active : Set (Fin nSlots))
    · rw [if_pos hinj]
      let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
      let j' : Fin (m + 1) := ⟨m - r, by omega⟩
      let k : Fin m := ⟨m - (r + 1), by omega⟩
      have hk1 : k.castSucc = j := Fin.ext rfl
      have hk2 : k.succ = j' := Fin.ext (by dsimp [k, j']; omega)
      have hdiff : (lists j' \ lists j).card ≤ N_step := by rw [← hk1, ← hk2]; exact hstep k
      have hmr_eq : gSlotBase N₀ N_step cap (k.1 + 1) = gSlotBase N₀ N_step cap (m - r) := by
        congr 1; dsimp [k]; omega
      -- Define intermediate continuations `F_G` and `F_O` matching the recursive `chainHistories` sum
      let F_O : TaggedState nSlots P Line → W := fun st2 =>
        ∑ rest ∈ chainHistories N₀ N_step m cap lists hstep z r (by omega) st2,
          let res := evalChain N₀ N_step m cap lists hstep z η V ν ϑ (by omega) st2 rest
          if Set.InjOn res.1.val (res.1.active : Set (Fin nSlots)) then res.2 else 0
      let F_G : TaggedState nSlots P Line → W := fun st1 =>
        if ∀ p ∈ lists j ∩ lists j', z p j = z p j' then
          ∑ o ∈ validOChoices N₀ N_step m cap k (lists j) (lists j') hdiff
              (fun p => z p j) (fun p => z p j') st1,
            oWeight (lists j) (lists j') (fun p => z p j) (fun p => z p j') V ν ϑ st1 o *
              F_O (stepTaggedO N₀ N_step m cap k (lists j) (lists j') hdiff (fun p => z p j) st1 o)
        else 0
      have hFO : ∀ st2, ValidState (gSlotBase N₀ N_step cap (k.1 + 1)) (lists j') st2 →
          st2.tmem.card ≤ cap →
          F_O st2 = if Set.InjOn st2.val (st2.active : Set (Fin nSlots)) then
            cappedChainFrom lists z η V ν ϑ cap r (by omega)
              (st2.tmem.image Prod.snd) (st2.active.image st2.val)
            else 0 := by
        intro st2 hv2 _
        have hv2' : ValidState (gSlotBase N₀ N_step cap (m - r)) (lists ⟨m - r, by omega⟩) st2 := by
          rwa [← hmr_eq]
        exact (ih (by omega) st2 hv2').symm
      have hFG : ∀ st1, ValidState (oSlotBase N₀ N_step cap j.1) (lists j) st1 →
          st1.tmem.card ≤ cap →
          F_G st1 = if Set.InjOn st1.val (st1.active : Set (Fin nSlots)) then
            applyGlobalO (lists j) (lists j') (fun p => z p j) (fun p => z p j') V ν ϑ
              (fun mem' used' => if mem'.card ≤ cap then
                cappedChainFrom lists z η V ν ϑ cap r (by omega) mem' used' else 0)
              (st1.tmem.image Prod.snd) (st1.active.image st1.val)
            else 0 := by
        intro st1 hv1 _
        by_cases hinj1 : Set.InjOn st1.val (st1.active : Set (Fin nSlots))
        · rw [if_pos hinj1]
          exact (stepTaggedO_sum_eq_applyGlobalO k (lists j) (lists j') hdiff
            (fun p => z p j) (fun p => z p j') V ν ϑ st1 hv1 hinj1
            (cappedChainFrom lists z η V ν ϑ cap r (by omega)) F_O hFO).symm
        · rw [if_neg hinj1]
          dsimp only [F_G]
          split_ifs with hline
          · refine Finset.sum_eq_zero (fun o ho => ?_)
            have ho_mem := (Finset.mem_filter.mp ho).1
            rcases Finset.mem_biUnion.mp ho_mem with ⟨dep, hdep, ho_img⟩
            rcases Finset.mem_image.mp ho_img with ⟨tret, htret, rfl⟩
            let st2 := stepTaggedO N₀ N_step m cap k (lists j) (lists j') hdiff (fun p => z p j) st1 ⟨dep, tret⟩
            have hv2 := stepTaggedO_valid (j := k) (hdiff := hdiff) (fun p => z p j) (fun p => z p j')
              hv1 ⟨dep, tret⟩ (Finset.mem_powerset.mp hdep) htret
            have hninj2 : ¬ Set.InjOn st2.val (st2.active : Set (Fin nSlots)) := by
              rw [stepTaggedO_injOn_iff (fun p => z p j) hv1]; exact fun h => hinj1 h.1
            have hF0 : F_O st2 = 0 := by
              rw [hFO st2 hv2 (Finset.mem_filter.mp ho).2, if_neg hninj2]
            rw [hF0, mul_zero]
          · rfl
      -- Apply `stepTaggedG_sum_eq_applyGlobalG` and expand the nested `biUnion` of `chainHistories`
      dsimp only [cappedChainFrom]
      rw [stepTaggedG_sum_eq_applyGlobalG j (fun p => z p j) (η j) V ν ϑ st hv hinj
        (fun mem used =>
          applyGlobalO (lists j) (lists j') (fun p => z p j) (fun p => z p j') V ν ϑ
            (fun mem' used' => if mem'.card ≤ cap then
              cappedChainFrom lists z η V ν ϑ cap r (by omega) mem' used' else 0) mem used)
        F_G hFG]
      dsimp only [chainHistories]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun g _ => ?_)
        dsimp only [F_G]
        split_ifs with hline
        · rw [Finset.sum_biUnion, Finset.mul_sum]
          · refine Finset.sum_congr rfl (fun o _ => ?_)
            rw [Finset.sum_image (fun r₁ _ r₂ _ heq => by cases heq; rfl)]
            dsimp only [F_O, evalChain, j, j', k]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun rest _ => ?_)
            let st1 := stepTaggedG N₀ N_step m cap ⟨m - (r + 1), by omega⟩
              (fun p => z p ⟨m - (r + 1), by omega⟩) st g
            let st2 := stepTaggedO N₀ N_step m cap ⟨m - (r + 1), by omega⟩
              (lists ⟨m - (r + 1), by omega⟩) (lists ⟨m - r, by omega⟩) hdiff
              (fun p => z p ⟨m - (r + 1), by omega⟩) st1 o
            let res := evalChain N₀ N_step m cap lists hstep z η V ν ϑ (by omega) st2 rest
            have heval_step :
                evalChain N₀ N_step m cap lists hstep z η V ν ϑ hr st (ChainHist.step g o rest) =
                (res.1, gWeight (fun p => z p ⟨m - (r + 1), by omega⟩) (η ⟨m - (r + 1), by omega⟩)
                  V ν ϑ st.tmem g *
                  (oWeight (lists ⟨m - (r + 1), by omega⟩) (lists ⟨m - r, by omega⟩)
                    (fun p => z p ⟨m - (r + 1), by omega⟩) (fun p => z p ⟨m - r, by omega⟩)
                    V ν ϑ st1 o * res.2)) := rfl
            rw [heval_step]
            dsimp only
            by_cases hinj_r : Set.InjOn res.1.val (res.1.active : Set (Fin nSlots))
            · rw [if_pos hinj_r, if_pos hinj_r]
            · rw [if_neg hinj_r, if_neg hinj_r, mul_zero, mul_zero]
          · intro o₁ _ o₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro h hh1 hh2
            rcases Finset.mem_image.mp hh1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hh2 with ⟨_, _, heq⟩
            exact hne (by cases heq; rfl)
        · simp
      · intro g₁ _ g₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro h hh1 hh2
        by_cases hline : ∀ p ∈ lists ⟨m - (r + 1), by omega⟩ ∩ lists ⟨m - r, by omega⟩,
            z p ⟨m - (r + 1), by omega⟩ = z p ⟨m - r, by omega⟩
        · rw [if_pos hline] at hh1 hh2
          rcases Finset.mem_biUnion.mp hh1 with ⟨_, _, hh1'⟩
          rcases Finset.mem_biUnion.mp hh2 with ⟨_, _, hh2'⟩
          rcases Finset.mem_image.mp hh1' with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hh2' with ⟨_, _, heq⟩
          exact hne (by cases heq; rfl)
        · rw [if_neg hline] at hh1
          exact absurd hh1 (Finset.notMem_empty _)
    · rw [if_neg hinj]
      symm
      refine Finset.sum_eq_zero (fun h _ => ?_)
      have hmon := evalChain_monotone lists hstep z η V ν ϑ (r + 1) hr st h hv.hbound
      have hninj : ¬ Set.InjOn (evalChain N₀ N_step m cap lists hstep z η V ν ϑ hr st h).1.val
          ((evalChain N₀ N_step m cap lists hstep z η V ν ϑ hr st h).1.active : Set (Fin nSlots)) := by
        intro hinj'
        apply hinj
        intro s₁ hs₁ s₂ hs₂ hval
        exact hinj' (hmon.1 hs₁) (hmon.1 hs₂) ((hmon.2 s₁ hs₁).trans (hval.trans (hmon.2 s₂ hs₂).symm))
      rw [if_neg hninj]

/-! ### Top-Level Per-Trace Slot Expansion -/

/-- Complete enumerated set of capped slot-tagged histories for a fixed trace `(lists, z)`. -/
def traceHistories (N₀ N_step m cap : ℕ) (p₀ : P)
    (lists : Fin (m + 1) → Finset P)
    (hL₀ : (lists 0).card ≤ N₀)
    (hstep : ∀ k : Fin m, (lists k.succ \ lists k.castSucc).card ≤ N_step)
    (z : (p : P) → Fin (m + 1) → Line p) :
    Finset (ChainHist (slotCount N₀ N_step m cap) P Line cap m) :=
  chainHistories N₀ N_step m cap lists hstep z m le_rfl
    (initState N₀ N_step m cap p₀ (lists 0) hL₀)

/-- Active slot set of a trace history `h`. -/
def traceActive (N₀ N_step m cap : ℕ) (p₀ : P)
    (lists : Fin (m + 1) → Finset P)
    (hL₀ : (lists 0).card ≤ N₀)
    (hstep : ∀ k : Fin m, (lists k.succ \ lists k.castSucc).card ≤ N_step)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (h : ChainHist (slotCount N₀ N_step m cap) P Line cap m) :
    Finset (Fin (slotCount N₀ N_step m cap)) :=
  (evalChain N₀ N_step m cap lists hstep z η V ν ϑ le_rfl
    (initState N₀ N_step m cap p₀ (lists 0) hL₀) h).1.active

/-- Prime assignment on `Fin n` of a trace history `h`. -/
def traceVal (N₀ N_step m cap : ℕ) (p₀ : P)
    (lists : Fin (m + 1) → Finset P)
    (hL₀ : (lists 0).card ≤ N₀)
    (hstep : ∀ k : Fin m, (lists k.succ \ lists k.castSucc).card ≤ N_step)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (h : ChainHist (slotCount N₀ N_step m cap) P Line cap m) :
    Fin (slotCount N₀ N_step m cap) → P :=
  (evalChain N₀ N_step m cap lists hstep z η V ν ϑ le_rfl
    (initState N₀ N_step m cap p₀ (lists 0) hL₀) h).1.val

/-- Final list-slot map of a trace history `h` (recording the origin slot of each prime in `lists m`). -/
def traceListSlot (N₀ N_step m cap : ℕ) (p₀ : P)
    (lists : Fin (m + 1) → Finset P)
    (hL₀ : (lists 0).card ≤ N₀)
    (hstep : ∀ k : Fin m, (lists k.succ \ lists k.castSucc).card ≤ N_step)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (h : ChainHist (slotCount N₀ N_step m cap) P Line cap m) :
    P → Option (Fin (slotCount N₀ N_step m cap)) :=
  (evalChain N₀ N_step m cap lists hstep z η V ν ϑ le_rfl
    (initState N₀ N_step m cap p₀ (lists 0) hL₀) h).1.listSlot

/-- Signed pre-injectivity coefficient of a trace history `h`, including `∏_{p ∈ lists 0} ν p`
and all ordered-append factorials `(l!)⁻¹`. -/
def traceCoeff (N₀ N_step m cap : ℕ) (p₀ : P)
    (lists : Fin (m + 1) → Finset P)
    (hL₀ : (lists 0).card ≤ N₀)
    (hstep : ∀ k : Fin m, (lists k.succ \ lists k.castSucc).card ≤ N_step)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)
    (h : ChainHist (slotCount N₀ N_step m cap) P Line cap m) : W :=
  (∏ p ∈ lists 0, ν p) *
    (evalChain N₀ N_step m cap lists hstep z η V ν ϑ le_rfl
      (initState N₀ N_step m cap p₀ (lists 0) hL₀) h).2

/-- **Per-Trace Slot Expansion Theorem:**
Imposing `Set.InjOn` on the slot-tagged capped history sum recovers `cappedMatrixElement` identically,
including all ordered-append factorials `(app.card.factorial)⁻¹`. -/
theorem cappedMatrixElement_eq_slot_sum (p₀ : P)
    (lists : Fin (m + 1) → Finset P)
    (hL₀ : (lists 0).card ≤ N₀)
    (hstep : ∀ k : Fin m, (lists k.succ \ lists k.castSucc).card ≤ N_step)
    (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ) :
    cappedMatrixElement lists z η V ν ϑ cap =
      ∑ h ∈ traceHistories N₀ N_step m cap p₀ lists hL₀ hstep z,
        if Set.InjOn (traceVal N₀ N_step m cap p₀ lists hL₀ hstep z η V ν ϑ h)
            (traceActive N₀ N_step m cap p₀ lists hL₀ hstep z η V ν ϑ h : Set (Fin nSlots)) then
          traceCoeff N₀ N_step m cap p₀ lists hL₀ hstep z η V ν ϑ h
        else 0 := by
  rw [cappedMatrixElement_eq_cappedChainFrom]
  let st₀ := initState (Line := Line) N₀ N_step m cap p₀ (lists 0) hL₀
  have hv₀ : ValidState (gSlotBase N₀ N_step cap (m - m)) (lists ⟨m - m, by omega⟩) st₀ := by
    simpa only [Nat.sub_self] using initState_valid (Line := Line) (N₀ := N₀) (N_step := N_step)
      (m := m) (cap := cap) p₀ (lists 0) hL₀
  have hchain := cappedChainFrom_eq_slot_sum lists hstep z η V ν ϑ m le_rfl st₀ hv₀
  have hinj₀ : Set.InjOn st₀.val (st₀.active : Set (Fin nSlots)) := initState_injOn p₀ (lists 0) hL₀
  have hmem₀ : st₀.tmem.image Prod.snd = ∅ := by simp [st₀, initState]
  have hused₀ : st₀.active.image st₀.val = lists 0 := initState_image_val p₀ (lists 0) hL₀
  rw [if_pos hinj₀, hmem₀, hused₀] at hchain
  rw [hchain, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  dsimp only [traceActive, traceVal, traceCoeff, st₀]
  split_ifs <;> simp

end TraceMechanics

/-! ## Section 3: Exact `hCapped` Discharge for `D.allClosedWalks R` with `D.pureGeomWalkWeight R p3` -/

section ReflectedWalks

open ReflectedOperatorWalkMoment

variable {K J : ℕ} (D : DyadOperatorData K J)

/-- Every closed walk `γ` starts with at most `K * (J + 1)` primes in `D.walkLists γ 0`. -/
lemma card_walkLists_zero_le {R : ℕ} (γ : Fin (2 * R + 1) → D.State) :
    (D.walkLists γ 0).card ≤ K * (J + 1) := by
  have hbi : D.walkLists γ 0 =
      ((Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin (J + 1)))).image
        (fun ij => (⟨((γ 0).2.1 ij.1 ij.2).1,
          Finset.mem_biUnion.mpr ⟨ij.1, Finset.mem_univ _, ((γ 0).2.1 ij.1 ij.2).2⟩⟩ : D.PrimeElt)) := by
    ext r
    simp only [DyadOperatorData.walkLists, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_product, Prod.exists, DyadOperatorData.primesOf, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, j, hj⟩; exact ⟨i, j, Subtype.ext hj⟩
    · rintro ⟨i, j, rfl⟩; exact ⟨i, j, rfl⟩
  rw [hbi]
  calc
    (((Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin (J + 1)))).image _).card
        ≤ ((Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin (J + 1)))).card :=
      Finset.card_image_le
    _ = K * (J + 1) := by simp

/-- On any edge with `EdgeCompat p q`, both symmetric-difference entering sets have cardinality `≤ K`. -/
lemma card_sdiff_of_edgeCompat {p q : D.PrimeList} (h : D.EdgeCompat p q) :
    ((Finset.univ : Finset D.PrimeElt).filter (fun r => r.1 ∈ D.primesOf q ∧ r.1 ∉ D.primesOf p)).card ≤ K ∧
    ((Finset.univ : Finset D.PrimeElt).filter (fun r => r.1 ∈ D.primesOf p ∧ r.1 ∉ D.primesOf q)).card ≤ K := by
  have hdiff_q : (Finset.univ : Finset D.PrimeElt).filter
      (fun r => r.1 ∈ D.primesOf q ∧ r.1 ∉ D.primesOf p) ⊆
      (Finset.univ : Finset (Fin K)).image (fun i => (⟨(q.1 i (Fin.last J)).1,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (q.1 i (Fin.last J)).2⟩⟩ : D.PrimeElt)) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hq, hnp⟩
    rcases Finset.mem_biUnion.mp hq with ⟨i, _, hqi⟩
    rcases Finset.mem_image.mp hqi with ⟨j, _, hj⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Subtype.ext ?_⟩
    by_cases hlast : j = Fin.last J
    · rw [← hlast, hj]
    · exfalso
      have hlt : j.1 < J := by
        have := j.2; have : j.1 ≠ J := fun heq => hlast (Fin.ext heq); omega
      let j' : Fin J := ⟨j.1, hlt⟩
      have heq_p := (h i).1 j'
      have hcast : j'.castSucc = j := Fin.ext rfl
      rw [hcast] at heq_p
      apply hnp
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩
      rw [heq_p, hj]
  have hdiff_p : (Finset.univ : Finset D.PrimeElt).filter
      (fun r => r.1 ∈ D.primesOf p ∧ r.1 ∉ D.primesOf q) ⊆
      (Finset.univ : Finset (Fin K)).image (fun i => (⟨(p.1 i (Fin.last J)).1,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (p.1 i (Fin.last J)).2⟩⟩ : D.PrimeElt)) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨_, hp, hnq⟩
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
    rcases Finset.mem_image.mp hpi with ⟨j, _, hj⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Subtype.ext ?_⟩
    by_cases hlast : j = Fin.last J
    · rw [← hlast, hj]
    · exfalso
      have hlt : j.1 < J := by
        have := j.2; have : j.1 ≠ J := fun heq => hlast (Fin.ext heq); omega
      let j' : Fin J := ⟨j.1, hlt⟩
      have heq_q := (h i).1 j'
      have hcast : j'.castSucc = j := Fin.ext rfl
      rw [hcast] at heq_q
      apply hnq
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩
      rw [← heq_q, hj]
  refine ⟨(Finset.card_le_card hdiff_q).trans (Finset.card_image_le.trans (by simp)),
          (Finset.card_le_card hdiff_p).trans (Finset.card_image_le.trans (by simp))⟩

/-- On every surviving walk (`D.pureGeomWalkWeight R p3 γ ≠ 0`), each step introduces at most `K`
entering primes (`(D.walkLists γ k.succ \ D.walkLists γ k.castSucc).card ≤ K`). -/
lemma card_walkLists_step_sdiff_le {R : ℕ} {p3 : ℝ × ℝ × ℝ}
    {γ : Fin (2 * R + 1) → D.State} (hnz : D.pureGeomWalkWeight R p3 γ ≠ 0)
    (k : Fin (2 * R)) :
    (D.walkLists γ k.succ \ D.walkLists γ k.castSucc).card ≤ K := by
  have hprod_nz : (∏ m : Fin R,
      (D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
       D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩))) ≠ 0 := by
    intro h0; apply hnz; unfold DyadOperatorData.pureGeomWalkWeight; rw [h0, zero_mul]
  have hstep_nz := fun m : Fin R => Finset.prod_ne_zero_iff.mp hprod_nz m (Finset.mem_univ m)
  have hex_compat : ∀ s t : D.State, D.symPureGeomKernel s t ≠ 0 →
      ∃ σ₁ σ₂ : Fin K → Equiv.Perm (Fin (J + 1)), D.EdgeCompat (D.permAct σ₁ s.2) (D.permAct σ₂ t.2) := by
    intro s t hst
    by_contra hall
    push Not at hall
    apply hst
    unfold DyadOperatorData.symPureGeomKernel
    have h0 : ∀ σ₁ σ₂ : Fin K → Equiv.Perm (Fin (J + 1)),
        D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2) = 0 := by
      intro σ₁ σ₂; unfold DyadOperatorData.pureGeomKernel; rw [if_neg (fun h => hall σ₁ σ₂ h.1)]
    simp [h0]
  have hsdiff_eq : D.walkLists γ k.succ \ D.walkLists γ k.castSucc =
      (Finset.univ : Finset D.PrimeElt).filter
        (fun r => r.1 ∈ D.primesOf (γ k.succ).2 ∧ r.1 ∉ D.primesOf (γ k.castSucc).2) := by
    ext r; simp [DyadOperatorData.walkLists]
  rw [hsdiff_eq]
  let m : Fin R := ⟨k.1 / 2, by omega⟩
  by_cases heven : k.1 % 2 = 0
  · have h1 : k.castSucc = ⟨2 * m.1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
    have h2 : k.succ = ⟨2 * m.1 + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
    rw [h1, h2]
    obtain ⟨σ₁, σ₂, hcompat⟩ := hex_compat _ _ (left_ne_zero_of_mul (hstep_nz m))
    simpa [D.primesOf_permAct] using (card_sdiff_of_edgeCompat D hcompat).1
  · have h1 : k.castSucc = ⟨2 * m.1 + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
    have h2 : k.succ = ⟨2 * m.1 + 2, by omega⟩ := Fin.ext (by dsimp [m]; omega)
    rw [h1, h2]
    obtain ⟨σ₁, σ₂, hcompat⟩ := hex_compat _ _ (right_ne_zero_of_mul (hstep_nz m))
    simpa [D.primesOf_permAct] using (card_sdiff_of_edgeCompat D hcompat).2

/-- Exact reflected-walk slot count `K * (J + 1) + (2 * R + 1) * cap + 2 * R * K`. -/
def reflectedSlotCount (K J R cap : ℕ) : ℕ :=
  slotCount (K * (J + 1)) K (2 * R) cap

/-- Concrete history type for reflected walks: a pair `(walk, slot-tagged capped history)`. -/
abbrev ReflectedWalkHist (D : DyadOperatorData K J) (R cap : ℕ) :=
  (Fin (2 * R + 1) → D.State) ×
    ChainHist (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)) cap (2 * R)

/-- Enumerated finite set of slot-tagged capped histories over all surviving closed walks in
`D.allClosedWalks R` (when `D.PrimeElt` is nonempty). -/
def reflectedHistories (R : ℕ) (p3 : ℝ × ℝ × ℝ) (cap : ℕ) (p₀ : D.PrimeElt) :
    Finset (ReflectedWalkHist D R cap) :=
  ((D.allClosedWalks R).filter (fun γ => D.pureGeomWalkWeight R p3 γ ≠ 0)).attach.biUnion
    (fun γ =>
      (traceHistories (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1)
          (card_walkLists_zero_le D γ.1)
          (card_walkLists_step_sdiff_le D (Finset.mem_filter.mp γ.2).2)
          (fun p j => projLineOf p.1 (D.walkZ γ.1 j))).image
        (fun h => (γ.1, h)))

/-- Active slots of a reflected-walk history `(γ, h)`. -/
def reflectedActive (R : ℕ) (p3 : ℝ × ℝ × ℝ) (cap : ℕ) (p₀ : D.PrimeElt)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (wh : ReflectedWalkHist D R cap) : Finset (Fin (reflectedSlotCount K J R cap)) :=
  if hnz : D.pureGeomWalkWeight R p3 wh.1 ≠ 0 then
    traceActive (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists wh.1)
      (card_walkLists_zero_le D wh.1)
      (card_walkLists_step_sdiff_le D hnz)
      (fun p j => projLineOf p.1 (D.walkZ wh.1 j)) (D.eta' R) D.V_primeUnit ν ϑ wh.2
  else ∅

/-- Prime assignment on `Fin (reflectedSlotCount K J R cap)` of a reflected-walk history `(γ, h)`. -/
def reflectedValue (R : ℕ) (p3 : ℝ × ℝ × ℝ) (cap : ℕ) (p₀ : D.PrimeElt)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (wh : ReflectedWalkHist D R cap) : Fin (reflectedSlotCount K J R cap) → D.PrimeElt :=
  if hnz : D.pureGeomWalkWeight R p3 wh.1 ≠ 0 then
    traceVal (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists wh.1)
      (card_walkLists_zero_le D wh.1)
      (card_walkLists_step_sdiff_le D hnz)
      (fun p j => projLineOf p.1 (D.walkZ wh.1 j)) (D.eta' R) D.V_primeUnit ν ϑ wh.2
  else fun _ => p₀

/-- Signed pre-injectivity coefficient of a reflected-walk history `(γ, h)`,
including `D.pureGeomWalkWeight R p3 γ`, `∏_{p ∈ lists 0} ν p`, and all ordered-append factorials. -/
def reflectedCoeff (R : ℕ) (p3 : ℝ × ℝ × ℝ) (cap : ℕ) (p₀ : D.PrimeElt)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (wh : ReflectedWalkHist D R cap) : ℝ :=
  if hnz : D.pureGeomWalkWeight R p3 wh.1 ≠ 0 then
    D.pureGeomWalkWeight R p3 wh.1 *
      traceCoeff (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists wh.1)
        (card_walkLists_zero_le D wh.1)
        (card_walkLists_step_sdiff_le D hnz)
        (fun p j => projLineOf p.1 (D.walkZ wh.1 j)) (D.eta' R) D.V_primeUnit ν ϑ wh.2
  else 0

/-- **Primary `hCapped` Theorem (`CappedReturnMomentHistory.lean:155`) for `D.allClosedWalks R`:**
Discharges `hCapped` with the exact reflected slot count
`n = K * (J + 1) + (2 * R + 1) * cap + 2 * R * K`. -/
theorem hCapped_reflected_walks {R : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ)
    (ϑ : ℝˣ) (cap : ℕ) (p₀ : D.PrimeElt) :
    (∑ γ ∈ D.allClosedWalks R,
        D.pureGeomWalkWeight R p3 γ *
          cappedMatrixElement (D.walkLists γ) (fun p j => projLineOf p.1 (D.walkZ γ j))
            (D.eta' R) D.V_primeUnit ν ϑ cap) =
      ∑ wh ∈ reflectedHistories D R p3 cap p₀,
        if Set.InjOn (reflectedValue D R p3 cap p₀ ν ϑ wh)
            (reflectedActive D R p3 cap p₀ ν ϑ wh : Set (Fin (reflectedSlotCount K J R cap))) then
          reflectedCoeff D R p3 cap p₀ ν ϑ wh
        else 0 := by
  let surv := (D.allClosedWalks R).filter (fun γ => D.pureGeomWalkWeight R p3 γ ≠ 0)
  have hdrop :
      (∑ γ ∈ D.allClosedWalks R,
          D.pureGeomWalkWeight R p3 γ *
            cappedMatrixElement (D.walkLists γ) (fun p j => projLineOf p.1 (D.walkZ γ j))
              (D.eta' R) D.V_primeUnit ν ϑ cap) =
      ∑ γ ∈ surv,
          D.pureGeomWalkWeight R p3 γ *
            cappedMatrixElement (D.walkLists γ) (fun p j => projLineOf p.1 (D.walkZ γ j))
              (D.eta' R) D.V_primeUnit ν ϑ cap := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    by_cases hnz : D.pureGeomWalkWeight R p3 γ ≠ 0
    · rw [if_pos hnz]
    · push Not at hnz; rw [if_neg (by simp [hnz]), hnz, zero_mul]
  rw [hdrop]
  unfold reflectedHistories
  rw [Finset.sum_biUnion]
  · rw [← Finset.sum_attach surv]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    have hnz : D.pureGeomWalkWeight R p3 γ.1 ≠ 0 := (Finset.mem_filter.mp γ.2).2
    rw [Finset.sum_image (fun h₁ _ h₂ _ heq => (Prod.mk.inj heq).2)]
    rw [cappedMatrixElement_eq_slot_sum p₀ (D.walkLists γ.1)
      (card_walkLists_zero_le D γ.1)
      (card_walkLists_step_sdiff_le D hnz)
      (fun p j => projLineOf p.1 (D.walkZ γ.1 j)) (D.eta' R) D.V_primeUnit ν ϑ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    unfold reflectedActive reflectedValue reflectedCoeff
    simp only [dif_pos hnz]
    dsimp only [reflectedSlotCount]
    by_cases hinj : Set.InjOn
        (traceVal (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1)
          (card_walkLists_zero_le D γ.1) (card_walkLists_step_sdiff_le D hnz)
          (fun p j => projLineOf p.1 (D.walkZ γ.1 j)) (D.eta' R) D.V_primeUnit ν ϑ h)
        ((traceActive (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1)
          (card_walkLists_zero_le D γ.1) (card_walkLists_step_sdiff_le D hnz)
          (fun p j => projLineOf p.1 (D.walkZ γ.1 j)) (D.eta' R) D.V_primeUnit ν ϑ h :
            Finset (Fin (slotCount (K * (J + 1)) K (2 * R) cap))) :
            Set (Fin (slotCount (K * (J + 1)) K (2 * R) cap)))
    · rw [if_pos hinj]; exact (if_pos hinj).symm
    · rw [if_neg hinj, mul_zero]; exact (if_neg hinj).symm
  · intro γ₁ _ γ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro wh hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨_, _, heq⟩
    exact hne (Subtype.ext (Prod.mk.inj heq).1.symm)

/-- **End-to-End Rank-Split Operator Moment Identity (discharging `hCapped`):**
Combines `operator_MR_ref_eq_distinctMatrixElement`, `weighted_walk_sum_by_rank`, and
`hCapped_reflected_walks` to split the actual reflected operator moment `D.M_ref_walk R p3`
directly into low-rank (`rank f < κ₀`), high-rank (`κ₀ ≤ rank f`), and first-excess sums with
zero remaining `hCapped` hypothesis! -/
theorem operator_MR_ref_eq_rank_split_add_firstExcess {R : ℕ} (hR : 1 ≤ R)
    (p3 : ℝ × ℝ × ℝ) (ϑ : ℝˣ) (cap κ₀ : ℕ) (p₀ : D.PrimeElt)
    (hgap : ∀ p : D.PrimeElt, ((p.1 : ℝ) + 1) ≠ ∑ j : Fin (2 * R + 1), D.eta' R j) :
    let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
    let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
    let atLine := fun γ p j => projLineOf (p : D.PrimeElt).1 (D.walkZ (R := R) γ j)
    let term : Parents (reflectedSlotCount K J R cap) → ℝ := fun f =>
      (-1 : ℝ) ^ rank f *
        ∑ wh ∈ reflectedHistories D R p3 cap p₀ with
            compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
              (reflectedValue D R p3 cap p₀ ν ϑ wh),
          reflectedCoeff D R p3 cap p₀ ν ϑ wh
    D.M_ref_walk R p3 = (∏ p, bp' p) *
      ((∑ f : Parents (reflectedSlotCount K J R cap) with rank f < κ₀, term f) +
       (∑ f : Parents (reflectedSlotCount K J R cap) with κ₀ ≤ rank f, term f) +
       ∑ γ ∈ D.allClosedWalks R, D.pureGeomWalkWeight R p3 γ *
        firstExcessMatrixElement (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ cap) := by
  intro bp' ν atLine term
  rw [D.operator_MR_ref_eq_distinctMatrixElement hR p3 ϑ hgap]
  congr 1
  exact weighted_walk_sum_by_rank (D.eta' R) D.V_primeUnit ν ϑ
    (D.allClosedWalks R) (D.pureGeomWalkWeight R p3) D.walkLists atLine cap κ₀
    (reflectedHistories D R p3 cap p₀)
    (reflectedActive D R p3 cap p₀ ν ϑ)
    (reflectedValue D R p3 cap p₀ ν ϑ)
    (reflectedCoeff D R p3 cap p₀ ν ϑ)
    (hCapped_reflected_walks D p3 ν ϑ cap p₀)

end ReflectedWalks

/-! ## Section 4: Concrete Exercises (Repeated Fresh Choice & Genuine Memory Return) -/

section ConcreteExercises

/-- **Exercise 1 (Repeated Fresh Choice & Pre-Injectivity Multiplicity Retention):**
On a 2-step trace `m = 1` (`G_0, O_0, G_1`) with `P = Fin 2`, `Line _ = Unit`, `cap = 2`,
empty lists `lists _ = ∅` (`N₀ = 0, N_step = 0`, `n = 4` slots):
The explicit capped history `h_rep` appends the repeated 2-tuple `(0, 0)` at `G_0` into two
distinct slots `s₀ = gAppendSlot 0 0` and `s₁ = gAppendSlot 0 1`, keeps BOTH tokens in tagged
memory across `O_0` (multiplicity `2`, contributing `ϑ^(2 + 2)`), and removes BOTH at `G_1`.
We prove:
1. `h_rep` lies in the enumerated capped histories `traceHistories`,
2. both slots `s₀ ≠ s₁` are active and assigned the same prime `0`, so `Set.InjOn` fails on `h_rep`,
3. before injectivity, `traceCoeff` retains the exact multiplicity-`2` weight with the `(2!)⁻¹`
   ordered-append factorial (strictly nonzero whenever `η 0, η 1, ν 0 ≠ 0`),
4. imposing `Set.InjOn` over all enumerated histories recovers `cappedMatrixElement` identically. -/
theorem exercise_repeated_fresh_choice (η : Fin 2 → ℝ) (V : Fin 2 → ℝˣ) (ν : Fin 2 → ℝ) (ϑ : ℝˣ) :
    let lists : Fin 2 → Finset (Fin 2) := fun _ => ∅
    let hL₀ : (lists 0).card ≤ 0 := by simp [lists]
    let hstep : ∀ k : Fin 1, (lists k.succ \ lists k.castSucc).card ≤ 0 := fun _ => by simp [lists]
    let z : (p : Fin 2) → Fin 2 → Unit := fun _ _ => ()
    let s₀ : Fin (slotCount 0 0 1 2) := gAppendSlot 0 0 1 2 0 ⟨0, by omega⟩
    let s₁ : Fin (slotCount 0 0 1 2) := gAppendSlot 0 0 1 2 0 ⟨1, by omega⟩
    let tok₀ : TaggedTok (slotCount 0 0 1 2) (fun _ : Fin 2 => Unit) := (s₀, ⟨0, ()⟩)
    let tok₁ : TaggedTok (slotCount 0 0 1 2) (fun _ : Fin 2 => Unit) := (s₁, ⟨0, ()⟩)
    let g₀ : GChoice (slotCount 0 0 1 2) (Fin 2) (fun _ => Unit) 2 := ⟨∅, ⟨2, by omega⟩, fun _ => 0⟩
    let o₀ : OChoice (slotCount 0 0 1 2) (Fin 2) (fun _ => Unit) := ⟨∅, ∅⟩
    let g₁ : GChoice (slotCount 0 0 1 2) (Fin 2) (fun _ => Unit) 2 := ⟨{tok₀, tok₁}, ⟨0, by omega⟩, Fin.elim0⟩
    let h_rep : ChainHist (slotCount 0 0 1 2) (Fin 2) (fun _ => Unit) 2 1 :=
      ChainHist.step g₀ o₀ (ChainHist.last g₁)
    s₀ ≠ s₁ ∧
    h_rep ∈ traceHistories (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z ∧
    traceActive (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h_rep = {s₀, s₁} ∧
    traceVal (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h_rep s₀ = 0 ∧
    traceVal (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h_rep s₁ = 0 ∧
    ¬ Set.InjOn (traceVal (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h_rep)
        (traceActive (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h_rep :
          Set (Fin (slotCount 0 0 1 2))) ∧
    traceCoeff (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h_rep =
      ((2 : ℕ).factorial : ℝ)⁻¹ *
        (-η 0 * (V 0 : ℝ) * ν 0 * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ 2 *
        ((ϑ : ℝ) ^ 4) *
        ((-η 1 * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ 2) ∧
    cappedMatrixElement lists z η V ν ϑ 2 =
      ∑ h ∈ traceHistories (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z,
        if Set.InjOn (traceVal (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h)
            (traceActive (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h :
              Set (Fin (slotCount 0 0 1 2))) then
          traceCoeff (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h
        else 0 := by
  intro lists hL₀ hstep z s₀ s₁ tok₀ tok₁ g₀ o₀ g₁ h_rep
  have hs_ne : s₀ ≠ s₁ := by
    intro heq
    have hv : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega
  have htok_ne : tok₀ ≠ tok₁ := fun h => hs_ne (congrArg Prod.fst h)
  -- Track the exact intermediate states `st₀ → st₁ → st₂ → st₃`
  let st₀ := initState (Line := fun _ : Fin 2 => Unit) 0 0 1 2 0 (lists 0) hL₀
  let st₁ := stepTaggedG 0 0 1 2 (0 : Fin 2) (fun p => z p 0) st₀ g₀
  let st₂ := stepTaggedO 0 0 1 2 (0 : Fin 1) (lists 0) (lists 1) (hstep 0) (fun p => z p 0) st₁ o₀
  let st₃ := stepTaggedG 0 0 1 2 (Fin.last 1) (fun p => z p (Fin.last 1)) st₂ g₁
  have hst₀_act : st₀.active = ∅ := by simp [st₀, initState, lists]
  have hst₀_mem : st₀.tmem = ∅ := rfl
  have hst₁_act : st₁.active = {s₀, s₁} := by
    ext s
    simp only [st₁, stepTaggedG, hst₀_act, Finset.empty_union, gNewSlots, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨(⟨0, by decide⟩ : Fin g₀.len.1), rfl⟩
      · exact ⟨(⟨1, by decide⟩ : Fin g₀.len.1), rfl⟩
  have hst₁_mem : st₁.tmem = {tok₀, tok₁} := by
    ext x
    simp only [st₁, stepTaggedG, hst₀_mem, Finset.empty_sdiff, Finset.empty_union, gAppToks,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨(⟨0, by decide⟩ : Fin g₀.len.1), rfl⟩
      · exact ⟨(⟨1, by decide⟩ : Fin g₀.len.1), rfl⟩
  have hst₁_card : st₁.tmem.card = 2 := by rw [hst₁_mem, Finset.card_pair htok_ne]
  have hst₂_act : st₂.active = {s₀, s₁} := by
    simp [st₂, stepTaggedO, hst₁_act, lists]
  have hst₂_mem : st₂.tmem = {tok₀, tok₁} := by
    simp [st₂, stepTaggedO, depToks, o₀, hst₁_mem]
  have hst₂_card : st₂.tmem.card = 2 := by rw [hst₂_mem, Finset.card_pair htok_ne]
  have hst₃_act : st₃.active = {s₀, s₁} := by
    ext s
    simp only [st₃, stepTaggedG, hst₂_act, gNewSlots, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨i, _⟩); exact h; exact Fin.elim0 i
    · intro h; exact Or.inl h
  have hst₃_mem : st₃.tmem = ∅ := by
    ext x
    simp only [st₃, stepTaggedG, hst₂_mem, g₁, gAppToks, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_or]
    exact ⟨fun h => h.2 h.1, fun ⟨i, _⟩ => Fin.elim0 i⟩
  have hval₁_s₀ : st₁.val s₀ = 0 :=
    stepTaggedG_val_new (0 : Fin 2) (fun p => z p 0) st₀ g₀ (⟨0, by decide⟩ : Fin g₀.len.1)
  have hval₁_s₁ : st₁.val s₁ = 0 :=
    stepTaggedG_val_new (0 : Fin 2) (fun p => z p 0) st₀ g₀ (⟨1, by decide⟩ : Fin g₀.len.1)
  have hs₀_lt_o0 : s₀.1 < oSlotBase 0 0 2 (0 : Fin 1).1 := by
    simp [s₀, gAppendSlot, gSlotBase, oSlotBase]
  have hs₁_lt_o0 : s₁.1 < oSlotBase 0 0 2 (0 : Fin 1).1 := by
    simp [s₁, gAppendSlot, gSlotBase, oSlotBase]
  have hs₀_lt_g1 : s₀.1 < gSlotBase 0 0 2 (Fin.last 1).1 := by
    simp [s₀, gAppendSlot, gSlotBase]
  have hs₁_lt_g1 : s₁.1 < gSlotBase 0 0 2 (Fin.last 1).1 := by
    simp [s₁, gAppendSlot, gSlotBase]
  have hval₂_s₀ : st₂.val s₀ = 0 := by
    rw [stepTaggedO_val_old (j := (0 : Fin 1)) (hdiff := hstep 0) (fun p => z p 0) st₁ o₀ hs₀_lt_o0]
    exact hval₁_s₀
  have hval₂_s₁ : st₂.val s₁ = 0 := by
    rw [stepTaggedO_val_old (j := (0 : Fin 1)) (hdiff := hstep 0) (fun p => z p 0) st₁ o₀ hs₁_lt_o0]
    exact hval₁_s₁
  have hval₃_s₀ : st₃.val s₀ = 0 := by
    rw [stepTaggedG_val_old (Fin.last 1) (fun p => z p (Fin.last 1)) st₂ g₁ hs₀_lt_g1]
    exact hval₂_s₀
  have hval₃_s₁ : st₃.val s₁ = 0 := by
    rw [stepTaggedG_val_old (Fin.last 1) (fun p => z p (Fin.last 1)) st₂ g₁ hs₁_lt_g1]
    exact hval₂_s₁
  have hmem_rep : h_rep ∈ traceHistories (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z := by
    refine mem_chainHistories_succ (r := 0) (hr := le_rfl) ?_ ?_ ?_ ?_
    · exact mem_validGChoices (Finset.empty_subset _) (by change st₁.tmem.card ≤ 2; omega)
    · intro p hp; simp [lists] at hp
    · refine mem_validOChoices (Finset.empty_subset _) ?_ (by change st₂.tmem.card ≤ 2; omega)
      exact mem_validReturns (Finset.empty_subset _)
        (fun _ h => absurd h (Finset.notMem_empty _))
        (fun _ h => absurd h (Finset.notMem_empty _))
    · refine mem_chainHistories_zero ?_ hst₃_mem
      refine mem_validGChoices ?_ (by change st₃.tmem.card ≤ 2; rw [hst₃_mem]; simp)
      intro x hx
      exact Finset.mem_filter.mpr ⟨hst₂_mem.symm ▸ hx, rfl⟩
  have hact_eq : traceActive (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h_rep = {s₀, s₁} :=
    hst₃_act
  have hval_s₀ : traceVal (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h_rep s₀ = 0 :=
    hval₃_s₀
  have hval_s₁ : traceVal (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h_rep s₁ = 0 :=
    hval₃_s₁
  have hnot_inj :
      ¬ Set.InjOn (traceVal (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h_rep)
          (traceActive (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h_rep :
            Set (Fin (slotCount 0 0 1 2))) := by
    intro hinj
    rw [hact_eq] at hinj
    exact hs_ne (hinj (by simp) (by simp) (hval_s₀.trans hval_s₁.symm))
  have hcoeff_eq :
      traceCoeff (Line := fun _ => Unit) 0 0 1 2 0 lists hL₀ hstep z η V ν ϑ h_rep =
        ((2 : ℕ).factorial : ℝ)⁻¹ *
          (-η 0 * (V 0 : ℝ) * ν 0 * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ 2 *
          ((ϑ : ℝ) ^ 4) *
          ((-η 1 * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ 2) := by
    change (∏ p ∈ (∅ : Finset (Fin 2)), ν p) *
      (gWeight (fun p => z p 0) (η 0) V ν ϑ st₀.tmem g₀ *
        (oWeight (lists 0) (lists 1) (fun p => z p 0) (fun p => z p 1) V ν ϑ st₁ o₀ *
          gWeight (fun p => z p (Fin.last 1)) (η (Fin.last 1)) V ν ϑ st₂.tmem g₁)) = _
    have hg0 : gWeight (fun p => z p 0) (η 0) V ν ϑ st₀.tmem g₀ =
        ((2 : ℕ).factorial : ℝ)⁻¹ * (-η 0 * (V 0 : ℝ) * ν 0 * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ 2 := by
      unfold gWeight
      simp only [hst₀_mem, Finset.filter_empty, g₀, Finset.card_empty, Finset.empty_sdiff, pow_zero,
        mul_one, one_mul, Fin.prod_univ_two]
      ring
    have ho0 : oWeight (lists 0) (lists 1) (fun p => z p 0) (fun p => z p 1) V ν ϑ st₁ o₀ =
        (ϑ : ℝ) ^ 4 := by
      unfold oWeight
      dsimp only
      have hfilt1 : st₁.tmem.filter (fun x => x.2.2 = z x.2.1 0) = st₁.tmem := by
        ext x; simp [z]
      have hmem2_eq : (st₁.tmem ∪ depToks (fun p => z p 0) st₁.listSlot o₀.dep) \ o₀.tret = st₁.tmem := by
        simp [depToks, o₀]
      have hfilt2 : st₁.tmem.filter (fun x => x.2.2 = z x.2.1 1) = st₁.tmem := by
        ext x; simp [z]
      rw [hfilt1, hmem2_eq, hfilt2, hst₁_card]
      simp [o₀, lists]
    have hg1 : gWeight (fun p => z p (Fin.last 1)) (η (Fin.last 1)) V ν ϑ st₂.tmem g₁ =
        (-η 1 * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ 2 := by
      unfold gWeight
      have hfilt : st₂.tmem.filter (fun x => x.2.2 = z x.2.1 (Fin.last 1)) = {tok₀, tok₁} := by
        rw [hst₂_mem]; ext x; simp [z]
      rw [hfilt]
      simp [g₁, Finset.card_pair htok_ne]
    rw [Finset.prod_empty, one_mul, hg0, ho0, hg1]
    ring
  refine ⟨hs_ne, hmem_rep, hact_eq, hval_s₀, hval_s₁, hnot_inj, hcoeff_eq,
    cappedMatrixElement_eq_slot_sum 0 lists hL₀ hstep z η V ν ϑ⟩

/-- **Exercise 2 (Genuine Memory Return Preserving Original Slot):**
On a 3-step trace `m = 2` (`G_0, O_0, G_1, O_1, G_2`) with `P = Fin 2`, `Line _ = Unit`, `cap = 1`,
`N₀ = 1, N_step = 1` (`n = 6` slots), and lists `L_0 = {0}, L_1 = ∅, L_2 = {0}`:
The explicit capped history `h_ret` activates initial slot `s₀ = initSlot 0` for prime `0`,
deposits `(s₀, ⟨0, ()⟩)` into memory at `O_0`, retains it at `G_1`, and returns it to `L_2` at `O_1`
**keeping its original slot `s₀`** (activating NO `O_1` fresh slot!).
We prove:
1. `h_ret` lies in the enumerated capped histories `traceHistories`,
2. `traceActive h_ret = {s₀}` (strictly one active slot — zero fresh slots activated at `O_1`),
3. `traceListSlot h_ret 0 = some s₀` (prime `0` in `L_2` literally keeps its original slot `s₀`),
4. `Set.InjOn` holds on `h_ret` (it survives injectivity!),
5. `traceCoeff h_ret = ν 0 * (1 - η 1) * (((V 0)⁻¹ : ℝˣ) : ℝ)` (exact returning weight with `V_0⁻¹`
   and `(1 - η_1)` retention factor, with the Schur gauge `ϑ` cancelling identically!),
6. imposing `Set.InjOn` over all enumerated histories recovers `cappedMatrixElement` identically. -/
theorem exercise_genuine_memory_return (η : Fin 3 → ℝ) (V : Fin 2 → ℝˣ) (ν : Fin 2 → ℝ) (ϑ : ℝˣ) :
    let lists : Fin 3 → Finset (Fin 2) := ![{0}, ∅, {0}]
    let hL₀ : (lists 0).card ≤ 1 := by simp [lists]
    let hstep : ∀ k : Fin 2, (lists k.succ \ lists k.castSucc).card ≤ 1 := fun k => by
      fin_cases k <;> simp [lists]
    let z : (p : Fin 2) → Fin 3 → Unit := fun _ _ => ()
    let s₀ : Fin (slotCount 1 1 2 1) := initSlot 1 1 2 1 ⟨0, by omega⟩
    let tok₀ : TaggedTok (slotCount 1 1 2 1) (fun _ : Fin 2 => Unit) := (s₀, ⟨0, ()⟩)
    let gEmpty : GChoice (slotCount 1 1 2 1) (Fin 2) (fun _ => Unit) 1 := ⟨∅, ⟨0, by omega⟩, Fin.elim0⟩
    let oDep : OChoice (slotCount 1 1 2 1) (Fin 2) (fun _ => Unit) := ⟨{0}, ∅⟩
    let oRet : OChoice (slotCount 1 1 2 1) (Fin 2) (fun _ => Unit) := ⟨∅, {tok₀}⟩
    let h_ret : ChainHist (slotCount 1 1 2 1) (Fin 2) (fun _ => Unit) 1 2 :=
      ChainHist.step gEmpty oDep (ChainHist.step gEmpty oRet (ChainHist.last gEmpty))
    h_ret ∈ traceHistories (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z ∧
    traceActive (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h_ret = {s₀} ∧
    traceListSlot (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h_ret 0 = some s₀ ∧
    Set.InjOn (traceVal (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h_ret)
      (traceActive (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h_ret :
        Set (Fin (slotCount 1 1 2 1))) ∧
    traceCoeff (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h_ret =
      ν 0 * (1 - η 1) * (((V 0)⁻¹ : ℝˣ) : ℝ) ∧
    cappedMatrixElement lists z η V ν ϑ 1 =
      ∑ h ∈ traceHistories (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z,
        if Set.InjOn (traceVal (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h)
            (traceActive (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h :
              Set (Fin (slotCount 1 1 2 1))) then
          traceCoeff (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h
        else 0 := by
  intro lists hL₀ hstep z s₀ tok₀ gEmpty oDep oRet h_ret
  have hrank0 : rankIn ({0} : Finset (Fin 2)) 0 = 0 := by
    have hlt := rankIn_lt (Finset.mem_singleton_self (0 : Fin 2))
    simp only [Finset.card_singleton] at hlt
    omega
  -- Track the exact intermediate states `st₀ → st₁ → st₂ → st₃ → st₄ → st₅`
  let st₀ := initState (Line := fun _ : Fin 2 => Unit) 1 1 2 1 0 (lists 0) hL₀
  let st₁ := stepTaggedG 1 1 2 1 (0 : Fin 3) (fun p => z p 0) st₀ gEmpty
  let st₂ := stepTaggedO 1 1 2 1 (0 : Fin 2) (lists 0) (lists 1) (hstep 0) (fun p => z p 0) st₁ oDep
  let st₃ := stepTaggedG 1 1 2 1 (1 : Fin 3) (fun p => z p 1) st₂ gEmpty
  let st₄ := stepTaggedO 1 1 2 1 (1 : Fin 2) (lists 1) (lists 2) (hstep 1) (fun p => z p 1) st₃ oRet
  let st₅ := stepTaggedG 1 1 2 1 (Fin.last 2) (fun p => z p (Fin.last 2)) st₄ gEmpty
  have hL0_eq : lists 0 = {0} := rfl
  have hL1_eq : lists 1 = ∅ := rfl
  have hL2_eq : lists 2 = {0} := rfl
  have hst₀_act : st₀.active = {s₀} := by
    ext s
    simp only [st₀, initState, hL0_eq, Finset.mem_image, Finset.mem_attach, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      have hp0 : p = 0 := Finset.mem_singleton.mp hp
      subst hp0
      exact Fin.ext (by simp [initSlot, s₀, hrank0])
    · rintro rfl
      refine ⟨⟨0, Finset.mem_singleton_self 0⟩, Fin.ext (by simp [initSlot, s₀, hrank0])⟩
  have hst₀_ls : st₀.listSlot 0 = some s₀ := by
    change initSlotOf 1 1 2 1 (lists 0) hL₀ 0 = some s₀
    simp only [initSlotOf, hL0_eq, Finset.mem_singleton_self, ↓reduceDIte]
    exact congrArg some (Fin.ext (by simp [initSlot, s₀, hrank0]))
  have hst₁_act : st₁.active = {s₀} := by
    ext s
    simp only [st₁, stepTaggedG, hst₀_act, gNewSlots, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim id (fun ⟨i, _⟩ => Fin.elim0 i), Or.inl⟩
  have hst₁_mem : st₁.tmem = ∅ := by
    ext x
    simp only [st₁, stepTaggedG, st₀, initState, Finset.empty_sdiff, Finset.empty_union,
      gAppToks, Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun ⟨i, _⟩ => Fin.elim0 i
  have hst₁_ls : st₁.listSlot 0 = some s₀ := hst₀_ls
  have hst₂_act : st₂.active = {s₀} := by
    simp [st₂, stepTaggedO, hst₁_act, hL1_eq]
  have hst₂_mem : st₂.tmem = {tok₀} := by
    ext x
    simp only [st₂, stepTaggedO, hst₁_mem, Finset.empty_union, depToks, oDep, Finset.sdiff_empty,
      Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl, hp⟩
      rw [hst₁_ls] at hp
      exact Finset.mem_singleton.mp hp
    · rintro rfl
      exact ⟨0, rfl, by rw [hst₁_ls]; exact Finset.mem_singleton_self _⟩
  have hst₃_act : st₃.active = {s₀} := by
    ext s
    simp only [st₃, stepTaggedG, hst₂_act, gNewSlots, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim id (fun ⟨i, _⟩ => Fin.elim0 i), Or.inl⟩
  have hst₃_mem : st₃.tmem = {tok₀} := by
    ext x
    simp only [st₃, stepTaggedG, hst₂_mem, gEmpty, Finset.sdiff_empty, gAppToks, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim id (fun ⟨i, _⟩ => Fin.elim0 i), Or.inl⟩
  have hret_img : oRet.tret.image (fun x => x.2.1) = {0} := by simp [oRet, tok₀]
  have hfresh_empty : (lists 2 \ lists 1) \ oRet.tret.image (fun x => x.2.1) = ∅ := by
    rw [hL1_eq, hL2_eq, hret_img]; simp
  have hst₄_act : st₄.active = {s₀} := by
    simp [st₄, stepTaggedO, hst₃_act, hfresh_empty]
  have hst₄_mem : st₄.tmem = ∅ := by
    simp [st₄, stepTaggedO, hst₃_mem, depToks, oRet]
  have hst₄_ls : st₄.listSlot 0 = some s₀ := by
    dsimp only [st₄, stepTaggedO]
    have hnot_inter : (0 : Fin 2) ∉ lists 1 ∩ lists 2 := by simp [hL1_eq]
    have hex : ∃ x ∈ oRet.tret, x.2.1 = 0 := ⟨tok₀, Finset.mem_singleton_self _, rfl⟩
    rw [if_neg hnot_inter, dif_pos hex]
    have hcho : Classical.choose hex = tok₀ := Finset.mem_singleton.mp (Classical.choose_spec hex).1
    rw [hcho]
  have hst₅_act : st₅.active = {s₀} := by
    ext s
    simp only [st₅, stepTaggedG, hst₄_act, gNewSlots, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim id (fun ⟨i, _⟩ => Fin.elim0 i), Or.inl⟩
  have hst₅_mem : st₅.tmem = ∅ := by
    ext x
    simp only [st₅, stepTaggedG, hst₄_mem, Finset.empty_sdiff, Finset.empty_union, gAppToks,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun ⟨i, _⟩ => Fin.elim0 i
  have hst₅_ls : st₅.listSlot 0 = some s₀ := hst₄_ls
  have hmem_ret : h_ret ∈ traceHistories (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z := by
    refine mem_chainHistories_succ (r := 1) (hr := le_rfl) ?_ ?_ ?_ ?_
    · exact mem_validGChoices (Finset.empty_subset _) (by change st₁.tmem.card ≤ 1; rw [hst₁_mem]; simp)
    · intro p hp; simp [hL1_eq] at hp
    · refine mem_validOChoices (by simp [oDep, hL0_eq, hL1_eq]) ?_ (by change st₂.tmem.card ≤ 1; rw [hst₂_mem]; simp)
      exact mem_validReturns (Finset.empty_subset _)
        (fun _ h => absurd h (Finset.notMem_empty _))
        (fun _ h => absurd h (Finset.notMem_empty _))
    · refine mem_chainHistories_succ (r := 0) (hr := by omega) ?_ ?_ ?_ ?_
      · exact mem_validGChoices (Finset.empty_subset _) (by change st₃.tmem.card ≤ 1; rw [hst₃_mem]; simp)
      · intro p hp; simp [hL1_eq] at hp
      · refine mem_validOChoices (Finset.empty_subset _) ?_ (by change st₄.tmem.card ≤ 1; rw [hst₄_mem]; simp)
        refine mem_validReturns (by change ({tok₀} : Finset _) ⊆ st₃.tmem; rw [hst₃_mem]) ?_ ?_
        · intro x hx
          rw [Finset.mem_singleton.mp hx]
          exact ⟨by simp [hL1_eq, hL2_eq, tok₀], rfl⟩
        · intro x hx y hy _
          rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
          rw [hx, hy]
      · refine mem_chainHistories_zero ?_ hst₅_mem
        exact mem_validGChoices (Finset.empty_subset _) (by change st₅.tmem.card ≤ 1; rw [hst₅_mem]; simp)
  have hact_eq : traceActive (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h_ret = {s₀} :=
    hst₅_act
  have hls_eq : traceListSlot (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h_ret 0 = some s₀ :=
    hst₅_ls
  have hinj_ret :
      Set.InjOn (traceVal (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h_ret)
        (traceActive (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h_ret :
          Set (Fin (slotCount 1 1 2 1))) := by
    rw [hact_eq]
    intro x hx y hy _
    rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
    rw [hx, hy]
  have hcoeff_eq :
      traceCoeff (Line := fun _ => Unit) 1 1 2 1 0 lists hL₀ hstep z η V ν ϑ h_ret =
        ν 0 * (1 - η 1) * (((V 0)⁻¹ : ℝˣ) : ℝ) := by
    change (∏ p ∈ lists 0, ν p) *
      (gWeight (fun p => z p 0) (η 0) V ν ϑ st₀.tmem gEmpty *
        (oWeight (lists 0) (lists 1) (fun p => z p 0) (fun p => z p 1) V ν ϑ st₁ oDep *
          (gWeight (fun p => z p 1) (η 1) V ν ϑ st₂.tmem gEmpty *
            (oWeight (lists 1) (lists 2) (fun p => z p 1) (fun p => z p 2) V ν ϑ st₃ oRet *
              gWeight (fun p => z p (Fin.last 2)) (η (Fin.last 2)) V ν ϑ st₄.tmem gEmpty)))) = _
    have hg0 : gWeight (fun p => z p 0) (η 0) V ν ϑ st₀.tmem gEmpty = 1 := by
      simp [gWeight, st₀, initState, gEmpty]
    have ho0 : oWeight (lists 0) (lists 1) (fun p => z p 0) (fun p => z p 1) V ν ϑ st₁ oDep =
        (ϑ : ℝ) := by
      unfold oWeight
      have hmem2 : (st₁.tmem ∪ depToks (fun p => z p 0) st₁.listSlot oDep.dep) \ oDep.tret = {tok₀} :=
        hst₂_mem
      rw [hmem2]
      simp [hst₁_mem, oDep, lists, z]
    have hg1 : gWeight (fun p => z p 1) (η 1) V ν ϑ st₂.tmem gEmpty =
        (1 - η 1) * ((ϑ⁻¹ : ℝˣ) : ℝ) ^ 2 := by
      unfold gWeight
      have hfilt : st₂.tmem.filter (fun x => x.2.2 = z x.2.1 1) = {tok₀} := by
        rw [hst₂_mem]; ext x; simp [z]
      rw [hfilt]
      simp [gEmpty]
    have ho1 : oWeight (lists 1) (lists 2) (fun p => z p 1) (fun p => z p 2) V ν ϑ st₃ oRet =
        (ϑ : ℝ) * (((V 0)⁻¹ : ℝˣ) : ℝ) := by
      unfold oWeight
      have hfilt1 : st₃.tmem.filter (fun x => x.2.2 = z x.2.1 1) = {tok₀} := by
        rw [hst₃_mem]; ext x; simp [z]
      have hmem2 : (st₃.tmem ∪ depToks (fun p => z p 1) st₃.listSlot oRet.dep) \ oRet.tret = ∅ :=
        hst₄_mem
      rw [hfilt1, hmem2, hret_img]
      simp [lists]
    have hg2 : gWeight (fun p => z p (Fin.last 2)) (η (Fin.last 2)) V ν ϑ st₄.tmem gEmpty = 1 := by
      simp [gWeight, hst₄_mem, gEmpty]
    rw [hg0, ho0, hg1, ho1, hg2, hL0_eq, Finset.prod_singleton]
    have hϑ : (ϑ : ℝ) * ((ϑ⁻¹ : ℝˣ) : ℝ) = 1 := by
      exact_mod_cast Units.mul_inv ϑ
    calc
      ν 0 * (1 * ((ϑ : ℝ) * ((1 - η 1) * ((ϑ⁻¹ : ℝˣ) : ℝ) ^ 2 * ((ϑ : ℝ) * (((V 0)⁻¹ : ℝˣ) : ℝ) * 1))))
          = ν 0 * (1 - η 1) * (((V 0)⁻¹ : ℝˣ) : ℝ) * (((ϑ : ℝ) * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ 2) := by ring
      _ = ν 0 * (1 - η 1) * (((V 0)⁻¹ : ℝˣ) : ℝ) := by rw [hϑ]; ring
  refine ⟨hmem_ret, hact_eq, hls_eq, hinj_ret, hcoeff_eq,
    cappedMatrixElement_eq_slot_sum 0 lists hL₀ hstep z η V ν ϑ⟩

end ConcreteExercises

/-! ## Axiom Audit -/

#print axioms cappedMatrixElement_eq_slot_sum
#print axioms hCapped_reflected_walks
#print axioms operator_MR_ref_eq_rank_split_add_firstExcess
#print axioms exercise_repeated_fresh_choice
#print axioms exercise_genuine_memory_return

end
end Goldbach.ReturnMomentHistory.SlotExpansion
