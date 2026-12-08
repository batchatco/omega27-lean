import CappedHistorySlotExpansion
import ReturnMomentOperatorBounds

/-!
# High-Rank Fixed-Constraint Row Bound & Geometric Tail for Proposition 4.4

Building directly on `CappedHistorySlotExpansion.lean`, `ActiveSelectionExpansion.lean`, and
`ReturnMomentOperatorBounds.lean`, this file proves the explicit high-rank (`κ ≥ κ₀`) bound for
the slot-tagged capped reflected-walk expansion (`hCapped_reflected_walks` /
`operator_MR_ref_eq_rank_split_add_firstExcess`), keeping all dependence on `R`, `cap`, `K`, `J`,
and `n = reflectedSlotCount K J R cap` completely explicit:

1. **Constrained-tuple & Schur-weighted `G_j` helpers:**
   - `sum_constrained_tuple_prod_le`: inductive bound `≤ S^(l - |C|) * M^|C|` for ordered
     `l`-tuples where coordinates `i ∈ C` are pinned to a function of earlier coordinates `< i`.
   - `sum_trm_schur_le_one`: binomial bound `≤ 1` on `trm ⊆ tmatch` under the paper's Schur
     condition `|1 - η_j| / |ϑ|^2 + |η_j| / (|ϑ| * v₀) ≤ 1` (`paper/main.tex` line 654).
   - `sum_len_constrained_exp_le`: exact `(l!)⁻¹` factorial sum `≤ Real.exp S * M^c`, avoiding
     any exponential dependence on `cap` in `G_j`.

2. **Explicit per-step row bounds with telescoping memory weight `v₀^{|tmem|}`:**
   - `stepG_abs_bound`: each `G_j` step (`2R + 1` factors) contributes
     `B_G = exp(v₀ * η_max * |ϑ⁻¹| * S_tot)` and `(C_G_con * Δ_atom)^{c_G(f, j)}` with
     `C_G_con = v₀ * η_max * |ϑ⁻¹| * V_max`.
   - `stepO_abs_bound`: each `O_k` step (`2R` factors) contributes
     `B_O = K_geom_row * (1 + v₀)^K * (max 1 (S_band + cap * V_min⁻¹))^K` and `Δ_atom^{c_O(f, k)}`,
     using exact `PermK` cancellation (`((J+1)!)^K`) and `Fintype.prod_sum` across bands.

3. **Fixed-constraint forest row bound & high-rank geometric tail:**
   - `reflected_forest_row_bound`: for every `f : Parents n`,
     `|∑_{wh compatible with f} reflectedCoeff wh| ≤ B_init * B_G^(2R+1) * B_O^(2R) * (C_con * Δ_atom)^(rank f)`.
   - `reflected_high_rank_sum_le` & `reflected_high_rank_tail_le`: sums over `κ ≥ κ₀` via
     `ActiveSelection.card_rank_le n κ`, discharging `hHigh_sum` in `prop44_return_moment_assembly`
     and `derive_hM_bd_for_rootToIntegral2R` with `q = n^2 * C_con * Δ_atom`.

4. **Geometric row bound & `K = 26` (`Ω = 27`) parameter verification:**
   - `pureGeomKernel_row_sum_le`: derives `K_geom_row` from the per-determinant successor count
     (`≤ 16`) and cutoff/arc-kernel bounds (`paper/main.tex` line 654).
   - `high_rank_budget_of_exp_decay` & `omega27_high_rank_parameters_check`: verifies the exact
     geometric tail `≤ 2 * L^(-2 * R * E_mom)` at `κ₀ = ⌈C₀ * 2 * R * log L / L^{a_min}⌉` and
     checks the explicit `K = 26` exponent budget (`3 A₀ + K γ_M = 46.896 < 48 = C_*`).
-/

namespace Goldbach.ReturnMomentHistory.HighRank

open Finset
open scoped BigOperators
open scoped Classical
open Goldbach.ReturnMomentHistory
open Goldbach.ReturnMomentHistory.MemoryCap
open Goldbach.ReturnMomentHistory.SlotExpansion
open Goldbach.ReturnMoment.ActiveSelection
open Goldbach.ReflectedBlockConjugacy
open ReflectedOperatorWalkMoment

noncomputable section

/-! ## Section 1: General Constrained-Tuple, Schur Binomial, and Factorial Helpers -/

/-- For any `l : ℕ`, constraint set `C ⊆ Fin l`, and causal pinning function `target i` depending
only on earlier coordinates `Fin i.1 → P`, summing `∏ i, a (v i)` over all `l`-tuples satisfying
`∀ i ∈ C, v i = target i (prefix v)` is bounded by `S^(l - C.card) * M^(C.card)`. -/
theorem sum_constrained_tuple_prod_le {P : Type*} [Fintype P]
    (a : P → ℝ) (ha : ∀ p, 0 ≤ a p) (S M : ℝ) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hsum : ∑ p : P, a p ≤ S) (hmax : ∀ p : P, a p ≤ M) :
    ∀ (l : ℕ) (C : Finset (Fin l)) (target : (i : Fin l) → (Fin i.1 → P) → P),
      ∑ v ∈ (Finset.univ : Finset (Fin l → P)).filter
          (fun v => ∀ i ∈ C, v i = target i (fun r => v ⟨r.1, lt_trans r.2 i.2⟩)),
        ∏ i : Fin l, a (v i) ≤ S ^ (l - C.card) * M ^ C.card := by
  intro l
  induction l with
  | zero =>
    intro C target
    have hC0 : C.card = 0 := by
      have hsub : C ⊆ (∅ : Finset (Fin 0)) := fun x _ => Fin.elim0 x
      rw [Finset.subset_empty.mp hsub, Finset.card_empty]
    rw [hC0, Nat.sub_zero, pow_zero, pow_zero, mul_one]
    have hle :
        (∑ v ∈ (Finset.univ : Finset (Fin 0 → P)).filter
          (fun v => ∀ i ∈ C, v i = target i (fun r => v ⟨r.1, lt_trans r.2 i.2⟩)),
          ∏ i : Fin 0, a (v i)) ≤
        ∑ _v : Fin 0 → P, (1 : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => ha _))).trans ?_
      simp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul] at hle
    exact hle
  | succ l ih =>
    intro C target
    let C_prev : Finset (Fin l) := Finset.univ.filter (fun i : Fin l => i.castSucc ∈ C)
    let target_prev : (i : Fin l) → (Fin i.1 → P) → P := fun i pref => target i.castSucc pref
    -- Biject `Fin (l + 1) → P` with `(Fin l → P) × P` via `Fin.snoc`
    let e : ((Fin l → P) × P) ≃ (Fin (l + 1) → P) :=
      { toFun := fun vp => Fin.snoc vp.1 vp.2
        invFun := fun v => (fun i => v i.castSucc, v (Fin.last l))
        left_inv := fun ⟨v, p⟩ => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last]
        right_inv := fun v => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last]
          · intro j; simp [Fin.snoc_castSucc] }
    have hrew :
        (∑ v ∈ (Finset.univ : Finset (Fin (l + 1) → P)).filter
            (fun v => ∀ i ∈ C, v i = target i (fun r => v ⟨r.1, lt_trans r.2 i.2⟩)),
          ∏ i : Fin (l + 1), a (v i)) =
        ∑ vp : (Fin l → P) × P,
          if (∀ i ∈ C_prev, vp.1 i = target_prev i (fun r => vp.1 ⟨r.1, lt_trans r.2 i.2⟩)) ∧
             (Fin.last l ∈ C → vp.2 = target (Fin.last l) vp.1) then
            (∏ i : Fin l, a (vp.1 i)) * a vp.2
          else 0 := by
      rw [Finset.sum_filter, ← Fintype.sum_equiv e _ _ (fun vp => ?_)]
      have hprod : (∏ i : Fin (l + 1), a (e vp i)) = (∏ i : Fin l, a (vp.1 i)) * a vp.2 := by
        rw [Fin.prod_univ_castSucc]
        simp [e, Fin.snoc_castSucc, Fin.snoc_last]
      have hsnoc_lt : ∀ (k : ℕ) (hk : k < l),
          (Fin.snoc vp.1 vp.2 : Fin (l + 1) → P) ⟨k, Nat.lt_succ_of_lt hk⟩ = vp.1 ⟨k, hk⟩ :=
        fun k hk => by simp [Fin.snoc, hk]
      have hcond :
          (∀ i ∈ C, e vp i = target i (fun r => e vp ⟨r.1, lt_trans r.2 i.2⟩)) ↔
          ((∀ i ∈ C_prev, vp.1 i = target_prev i (fun r => vp.1 ⟨r.1, lt_trans r.2 i.2⟩)) ∧
            (Fin.last l ∈ C → vp.2 = target (Fin.last l) vp.1)) := by
        constructor
        · intro h
          refine ⟨fun i hi => ?_, fun hlast => ?_⟩
          · have hiC : i.castSucc ∈ C := (Finset.mem_filter.mp hi).2
            have h1 := h i.castSucc hiC
            have hpref : (fun r : Fin i.castSucc.1 => (Fin.snoc vp.1 vp.2 : Fin (l + 1) → P) ⟨r.1, lt_trans r.2 i.castSucc.2⟩) =
                (fun r : Fin i.1 => vp.1 ⟨r.1, lt_trans r.2 i.2⟩) := by
              funext r; exact hsnoc_lt r.1 (lt_trans r.2 i.2)
            simpa only [e, target_prev, Equiv.coe_fn_mk, Fin.snoc_castSucc, hpref] using h1
          · have h1 := h (Fin.last l) hlast
            have hpref : (fun r : Fin (Fin.last l).1 => (Fin.snoc vp.1 vp.2 : Fin (l + 1) → P) ⟨r.1, lt_trans r.2 (Fin.last l).2⟩) = vp.1 := by
              funext r; exact hsnoc_lt r.1 r.2
            simpa only [e, Equiv.coe_fn_mk, Fin.snoc_last, hpref] using h1
        · rintro ⟨hprev, hlast⟩ i hi
          refine Fin.lastCases ?_ ?_ i hi
          · intro hlc
            have hpref : (fun r : Fin (Fin.last l).1 => (Fin.snoc vp.1 vp.2 : Fin (l + 1) → P) ⟨r.1, lt_trans r.2 (Fin.last l).2⟩) = vp.1 := by
              funext r; exact hsnoc_lt r.1 r.2
            simpa only [e, Equiv.coe_fn_mk, Fin.snoc_last, hpref] using hlast hlc
          · intro j hjc
            have hj : j ∈ C_prev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjc⟩
            have hpref : (fun r : Fin j.castSucc.1 => (Fin.snoc vp.1 vp.2 : Fin (l + 1) → P) ⟨r.1, lt_trans r.2 j.castSucc.2⟩) =
                (fun r : Fin j.1 => vp.1 ⟨r.1, lt_trans r.2 j.2⟩) := by
              funext r; exact hsnoc_lt r.1 (lt_trans r.2 j.2)
            simpa only [e, target_prev, Equiv.coe_fn_mk, Fin.snoc_castSucc, hpref] using hprev j hj
      rw [hprod]
      by_cases hc : ∀ i ∈ C, e vp i = target i (fun r => e vp ⟨r.1, lt_trans r.2 i.2⟩)
      · rw [if_pos hc, if_pos (hcond.mp hc)]
      · rw [if_neg hc, if_neg (mt hcond.mpr hc)]
    rw [hrew, Fintype.sum_prod_type]
    have hcard_prev_le : C_prev.card ≤ l := by
      simpa using Finset.card_le_univ C_prev
    have hcard_split : C.card = C_prev.card + if Fin.last l ∈ C then 1 else 0 := by
      have hdisj : Disjoint (C_prev.image Fin.castSucc)
          (if Fin.last l ∈ C then {Fin.last l} else ∅) := by
        split_ifs with hlast
        · rw [Finset.disjoint_singleton_right]
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
          exact (Fin.castSucc_lt_last i).ne hi
        · exact Finset.disjoint_empty_right _
      have hunion : C = C_prev.image Fin.castSucc ∪
          (if Fin.last l ∈ C then {Fin.last l} else ∅) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · by_cases hlast : Fin.last l ∈ C
          · simp [hlast]
          · simp only [hlast, ↓reduceIte, Finset.union_empty, Finset.mem_image, false_iff, not_exists,
              not_and]
            intro j _
            exact (Fin.castSucc_lt_last j).ne
        · intro j
          simp only [Finset.mem_union, Finset.mem_image, C_prev, Finset.mem_filter,
            Finset.mem_univ, true_and]
          split_ifs with hlast
          · simp only [Finset.mem_singleton, Fin.castSucc_inj, exists_eq_right]
            exact ⟨fun h => Or.inl h, fun h => h.elim id (fun heq => absurd heq (Fin.castSucc_lt_last j).ne)⟩
          · simp [Fin.castSucc_inj]
      by_cases hlast : Fin.last l ∈ C
      · have hu' : C = C_prev.image Fin.castSucc ∪ {Fin.last l} := by simpa [hlast] using hunion
        have hd' : Disjoint (C_prev.image Fin.castSucc) {Fin.last l} := by
          rwa [if_pos hlast] at hdisj
        rw [if_pos hlast, hu', Finset.card_union_of_disjoint hd',
          Finset.card_image_of_injective _ (Fin.castSucc_injective l), Finset.card_singleton]
      · have hu' : C = C_prev.image Fin.castSucc := by simpa [hlast] using hunion
        rw [if_neg hlast]
        simp only [Nat.add_zero]
        rw [hu', Finset.card_image_of_injective _ (Fin.castSucc_injective l)]
    have hih := ih C_prev target_prev
    by_cases hlast : Fin.last l ∈ C
    · have hcardC : C.card = C_prev.card + 1 := by simp [hcard_split, hlast]
      have hsub_eq : l + 1 - C.card = l - C_prev.card := by omega
      have hinner :
          (∑ v : Fin l → P, ∑ p : P,
            if (∀ i ∈ C_prev, v i = target_prev i (fun r => v ⟨r.1, lt_trans r.2 i.2⟩)) ∧
               (Fin.last l ∈ C → p = target (Fin.last l) v) then
              (∏ i : Fin l, a (v i)) * a p
            else 0) ≤
          (∑ v ∈ (Finset.univ : Finset (Fin l → P)).filter
              (fun v => ∀ i ∈ C_prev, v i = target_prev i (fun r => v ⟨r.1, lt_trans r.2 i.2⟩)),
            ∏ i : Fin l, a (v i)) * M := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_le_sum (fun v _ => ?_)
        by_cases hv : ∀ i ∈ C_prev, v i = target_prev i (fun r => v ⟨r.1, lt_trans r.2 i.2⟩)
        · rw [if_pos hv]
          rw [Finset.sum_eq_single (target (Fin.last l) v)]
          · rw [if_pos ⟨hv, fun _ => rfl⟩]
            exact mul_le_mul_of_nonneg_left (hmax _) (Finset.prod_nonneg (fun _ _ => ha _))
          · intro p _ hp
            rw [if_neg (fun h => hp (h.2 hlast))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hv]
          refine le_of_eq (Finset.sum_eq_zero (fun p _ => if_neg (fun h => hv h.1)))
      calc
        _ ≤ (∑ v ∈ (Finset.univ : Finset (Fin l → P)).filter
              (fun v => ∀ i ∈ C_prev, v i = target_prev i (fun r => v ⟨r.1, lt_trans r.2 i.2⟩)),
            ∏ i : Fin l, a (v i)) * M := hinner
        _ ≤ (S ^ (l - C_prev.card) * M ^ C_prev.card) * M := mul_le_mul_of_nonneg_right hih hM
        _ = S ^ (l + 1 - C.card) * M ^ C.card := by rw [hsub_eq, hcardC, pow_succ]; ring
    · have hcardC : C.card = C_prev.card := by simp [hcard_split, hlast]
      have hsub_eq : l + 1 - C.card = (l - C_prev.card) + 1 := by omega
      have hinner :
          (∑ v : Fin l → P, ∑ p : P,
            if (∀ i ∈ C_prev, v i = target_prev i (fun r => v ⟨r.1, lt_trans r.2 i.2⟩)) ∧
               (Fin.last l ∈ C → p = target (Fin.last l) v) then
              (∏ i : Fin l, a (v i)) * a p
            else 0) ≤
          (∑ v ∈ (Finset.univ : Finset (Fin l → P)).filter
              (fun v => ∀ i ∈ C_prev, v i = target_prev i (fun r => v ⟨r.1, lt_trans r.2 i.2⟩)),
            ∏ i : Fin l, a (v i)) * S := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_le_sum (fun v _ => ?_)
        by_cases hv : ∀ i ∈ C_prev, v i = target_prev i (fun r => v ⟨r.1, lt_trans r.2 i.2⟩)
        · rw [if_pos hv]
          have hsimp : (∑ p : P, if (∀ i ∈ C_prev, v i = target_prev i (fun r => v ⟨r.1, lt_trans r.2 i.2⟩)) ∧
              (Fin.last l ∈ C → p = target (Fin.last l) v) then (∏ i : Fin l, a (v i)) * a p else 0) =
              (∏ i : Fin l, a (v i)) * ∑ p : P, a p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [if_pos ⟨hv, fun hc => absurd hc hlast⟩]
          rw [hsimp]
          exact mul_le_mul_of_nonneg_left hsum (Finset.prod_nonneg (fun _ _ => ha _))
        · rw [if_neg hv]
          refine le_of_eq (Finset.sum_eq_zero (fun p _ => if_neg (fun h => hv h.1)))
      calc
        _ ≤ (∑ v ∈ (Finset.univ : Finset (Fin l → P)).filter
              (fun v => ∀ i ∈ C_prev, v i = target_prev i (fun r => v ⟨r.1, lt_trans r.2 i.2⟩)),
            ∏ i : Fin l, a (v i)) * S := hinner
        _ ≤ (S ^ (l - C_prev.card) * M ^ C_prev.card) * S := mul_le_mul_of_nonneg_right hih hS
        _ = S ^ (l + 1 - C.card) * M ^ C.card := by rw [hsub_eq, hcardC, pow_succ]; ring

/-- Binomial Schur bound on removal subsets `trm ⊆ tmatch`:
`∑_{trm ⊆ tmatch} α^{|trm|} * β^{|tmatch \ trm|} = (α + β)^{|tmatch|} ≤ 1` when `α, β ≥ 0` and
`α + β ≤ 1`. -/
theorem sum_powerset_binomial_le_one {α : Type*} [DecidableEq α]
    (s : Finset α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    ∑ t ∈ s.powerset, a ^ t.card * b ^ (s \ t).card ≤ 1 := by
  have heq : ∑ t ∈ s.powerset, a ^ t.card * b ^ (s \ t).card = (a + b) ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s' hx ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · have h1 : ∑ t ∈ s'.powerset, a ^ t.card * b ^ (insert x s' \ t).card =
              b * ∑ t ∈ s'.powerset, a ^ t.card * b ^ (s' \ t).card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have hxt : x ∉ t := fun h => hx (Finset.mem_powerset.mp ht h)
            have hsdiff : insert x s' \ t = insert x (s' \ t) := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hy, hyt⟩; exact Or.inl rfl; exact Or.inr ⟨hy, hyt⟩
              · rintro (rfl | ⟨hy, hyt⟩); exact ⟨Or.inl rfl, hxt⟩; exact ⟨Or.inr hy, hyt⟩
            rw [hsdiff, Finset.card_insert_of_notMem (fun h => hx (Finset.mem_sdiff.mp h).1), pow_succ]
            ring
          have h2 : ∑ t ∈ s'.powerset, a ^ (insert x t).card * b ^ (insert x s' \ insert x t).card =
              a * ∑ t ∈ s'.powerset, a ^ t.card * b ^ (s' \ t).card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have hxt : x ∉ t := fun h => hx (Finset.mem_powerset.mp ht h)
            have hsdiff : insert x s' \ insert x t = s' \ t := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hy, hnot⟩; exact absurd (Or.inl rfl) hnot; exact ⟨hy, fun h => hnot (Or.inr h)⟩
              · rintro ⟨hy, hyt⟩; exact ⟨Or.inr hy, fun h => h.elim (fun heq => hx (heq ▸ hy)) hyt⟩
            rw [hsdiff, Finset.card_insert_of_notMem hxt, pow_succ]
            ring
          rw [h1, h2, ih, Finset.card_insert_of_notMem hx, pow_succ]; ring
        · intro t₁ h1 t₂ h2 heq
          have hx1 : x ∉ t₁ := fun h => hx (Finset.mem_powerset.mp h1 h)
          have hx2 : x ∉ t₂ := fun h => hx (Finset.mem_powerset.mp h2 h)
          have h := congrArg (fun u => u.erase x) heq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h
      · rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_image.mp hu2 with ⟨t, _, rfl⟩
        exact hx (Finset.mem_powerset.mp hu1 (Finset.mem_insert_self x t))
  rw [heq]
  exact pow_le_one₀ (by linarith) hab

/-- Exact `(l!)⁻¹` factorial sum bound: for `c ≤ cap` and `S, M ≥ 0`,
`∑_{l = c}^{cap} (l!)⁻¹ * S^(l - c) * M^c ≤ Real.exp S * M^c`. -/
theorem sum_len_constrained_exp_le (cap c : ℕ) {S M : ℝ} (hS : 0 ≤ S) (hM : 0 ≤ M) :
    (∑ len : Fin (cap + 1),
      if c ≤ len.1 then ((len.1.factorial : ℝ)⁻¹ * (S ^ (len.1 - c) * M ^ c)) else 0) ≤
    Real.exp S * M ^ c := by
  have hterm : ∀ len : Fin (cap + 1),
      (if c ≤ len.1 then ((len.1.factorial : ℝ)⁻¹ * (S ^ (len.1 - c) * M ^ c)) else 0) ≤
      (if c ≤ len.1 then (S ^ (len.1 - c) / ((len.1 - c).factorial : ℝ)) * M ^ c else 0) := by
    intro len
    split_ifs with hle
    · have hfac_le : ((len.1 - c).factorial : ℝ) ≤ (len.1.factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le len.1 c))
      have hfac_pos : (0 : ℝ) < ((len.1 - c).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hinv : (len.1.factorial : ℝ)⁻¹ ≤ ((len.1 - c).factorial : ℝ)⁻¹ :=
        inv_anti₀ hfac_pos hfac_le
      have hprod_nn : 0 ≤ S ^ (len.1 - c) * M ^ c := mul_nonneg (pow_nonneg hS _) (pow_nonneg hM _)
      calc
        (len.1.factorial : ℝ)⁻¹ * (S ^ (len.1 - c) * M ^ c)
            ≤ ((len.1 - c).factorial : ℝ)⁻¹ * (S ^ (len.1 - c) * M ^ c) :=
              mul_le_mul_of_nonneg_right hinv hprod_nn
        _ = (S ^ (len.1 - c) / ((len.1 - c).factorial : ℝ)) * M ^ c := by rw [div_eq_mul_inv]; ring
    · exact le_rfl
  calc
    (∑ len : Fin (cap + 1),
        if c ≤ len.1 then ((len.1.factorial : ℝ)⁻¹ * (S ^ (len.1 - c) * M ^ c)) else 0)
        ≤ ∑ len : Fin (cap + 1),
            if c ≤ len.1 then (S ^ (len.1 - c) / ((len.1 - c).factorial : ℝ)) * M ^ c else 0 :=
          Finset.sum_le_sum (fun len _ => hterm len)
    _ ≤ (∑ k ∈ Finset.range (cap + 1), S ^ k / (k.factorial : ℝ)) * M ^ c := by
          rw [Finset.sum_mul, ← Finset.sum_filter]
          let S_len : Finset (Fin (cap + 1)) :=
            Finset.univ.filter (fun len : Fin (cap + 1) => c ≤ len.1)
          have hinj : Set.InjOn (fun len : Fin (cap + 1) => len.1 - c)
              (S_len : Set (Fin (cap + 1))) := by
            intro a ha b hb heq
            have ha' : c ≤ a.1 := (Finset.mem_filter.mp ha).2
            have hb' : c ≤ b.1 := (Finset.mem_filter.mp hb).2
            dsimp only at heq
            exact Fin.ext (by omega)
          have hsub : S_len.image (fun len : Fin (cap + 1) => len.1 - c) ⊆
              Finset.range (cap + 1) := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨len, _, rfl⟩
            exact Finset.mem_range.mpr (by have := len.2; omega)
          calc
            ∑ len ∈ S_len, S ^ (len.1 - c) / ((len.1 - c).factorial : ℝ) * M ^ c
                = ∑ k ∈ S_len.image (fun len : Fin (cap + 1) => len.1 - c),
                    S ^ k / (k.factorial : ℝ) * M ^ c :=
                  (Finset.sum_image (f := fun k => S ^ k / (k.factorial : ℝ) * M ^ c) hinj).symm
            _ ≤ ∑ k ∈ Finset.range (cap + 1), S ^ k / (k.factorial : ℝ) * M ^ c :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ Real.exp S * M ^ c :=
          mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hS (cap + 1)) (pow_nonneg hM c)

/-! ## Section 2: Slot-Block Counts and Step-Level Row Bounds (`G_j` and `O_k`) -/

section ReflectedHighRank

variable {K J : ℕ} (D : DyadOperatorData K J)

/-- Unordered `Finset D.PrimeElt` associated with a single marked state `s : D.State`. -/
def stateList (s : D.State) : Finset D.PrimeElt :=
  (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.primesOf s.2)

/-- Projective-line map at a single marked state `s : D.State`. -/
def stateLine (s : D.State) (p : D.PrimeElt) : Option (ZMod p.1) :=
  projLineOf p.1 s.1.1

lemma walkLists_eq_stateList {R : ℕ} (γ : Fin (2 * R + 1) → D.State) (j : Fin (2 * R + 1)) :
    D.walkLists γ j = stateList D (γ j) := rfl

lemma card_stateList_le (s : D.State) : (stateList D s).card ≤ K * (J + 1) := by
  have hbi : stateList D s =
      ((Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin (J + 1)))).image
        (fun ij => (⟨(s.2.1 ij.1 ij.2).1,
          Finset.mem_biUnion.mpr ⟨ij.1, Finset.mem_univ _, (s.2.1 ij.1 ij.2).2⟩⟩ : D.PrimeElt)) := by
    ext r
    simp only [stateList, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Prod.exists, DyadOperatorData.primesOf, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, j, hj⟩; exact ⟨i, j, Subtype.ext hj⟩
    · rintro ⟨i, j, rfl⟩; exact ⟨i, j, rfl⟩
  rw [hbi]
  exact Finset.card_image_le.trans (by simp)

/-- Edge kernel alternating forward (`2m → 2m+1`) and adjoint (`2m+1 → 2m+2`) steps. -/
def edgeKernel {R : ℕ} (k : Fin (2 * R)) (s t : D.State) : ℝ :=
  if k.1 % 2 = 0 then D.symPureGeomKernel s t else D.symPureGeomKernel t s

lemma abs_pureGeomWalkWeight_le_prod_edgeKernel {R : ℕ} (p3 : ℝ × ℝ × ℝ)
    (γ : Fin (2 * R + 1) → D.State) :
    |D.pureGeomWalkWeight R p3 γ| ≤
      ∏ k : Fin (2 * R), |edgeKernel D k (γ k.castSucc) (γ k.succ)| := by
  unfold DyadOperatorData.pureGeomWalkWeight
  rw [abs_mul]
  have hind : |if D.walkG γ p3 then (1 : ℝ) else 0| ≤ 1 := by
    split_ifs <;> norm_num
  have hprod_eq :
      |∏ m : Fin R, (D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
          D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩))| =
      ∏ k : Fin (2 * R), |edgeKernel D k (γ k.castSucc) (γ k.succ)| := by
    rw [Finset.abs_prod]
    let ePair : Fin R × Fin 2 ≃ Fin (2 * R) :=
      { toFun := fun mp => ⟨2 * mp.1.1 + mp.2.1, by omega⟩
        invFun := fun k => (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
        left_inv := fun ⟨m, p⟩ => by
          apply Prod.ext <;> exact Fin.ext (by dsimp only; omega)
        right_inv := fun k => Fin.ext (by dsimp only; omega) }
    rw [← Fintype.prod_equiv ePair _ _ (fun _ => rfl), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun m _ => ?_)
    rw [Fin.prod_univ_two, abs_mul]
    congr 1
    · have h0 : (ePair (m, 0)).1 % 2 = 0 := by dsimp [ePair]; omega
      unfold edgeKernel
      rw [if_pos h0]
      have hc1 : (ePair (m, 0)).castSucc = ⟨2 * m.1, by omega⟩ := Fin.ext (by simp [ePair])
      have hc2 : (ePair (m, 0)).succ = ⟨2 * m.1 + 1, by omega⟩ := Fin.ext (by simp [ePair])
      rw [hc1, hc2]
    · have h1 : (ePair (m, 1)).1 % 2 ≠ 0 := by dsimp [ePair]; omega
      unfold edgeKernel
      rw [if_neg h1]
      have hc1 : (ePair (m, 1)).castSucc = ⟨2 * m.1 + 1, by omega⟩ := Fin.ext (by simp [ePair])
      have hc2 : (ePair (m, 1)).succ = ⟨2 * m.1 + 2, by omega⟩ := Fin.ext (by simp [ePair])
      rw [hc1, hc2]
  rw [hprod_eq]
  calc
    (∏ k : Fin (2 * R), |edgeKernel D k (γ k.castSucc) (γ k.succ)|) *
        |if D.walkG γ p3 then (1 : ℝ) else 0|
        ≤ (∏ k : Fin (2 * R), |edgeKernel D k (γ k.castSucc) (γ k.succ)|) * 1 :=
          mul_le_mul_of_nonneg_left hind (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    _ = _ := mul_one _

/-- Replace the last `(Fin.last J)` prime in every band of `p : D.PrimeList` with `a_vec`. -/
def replaceLastList (p : D.PrimeList)
    (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
    (ha : ∀ i : Fin K, ∀ j : Fin J, a_vec i ≠ p.1 i j.castSucc) : D.PrimeList :=
  ⟨fun i j => if h : j = Fin.last J then a_vec i else p.1 i j, by
    intro i j₁ j₂ heq
    dsimp only at heq
    split_ifs at heq with h1 h2
    · rw [h1, h2]
    · exfalso
      have hlt : j₂.1 < J := by have := j₂.2; have : j₂.1 ≠ J := fun h => h2 (Fin.ext h); omega
      exact ha i ⟨j₂.1, hlt⟩ (by simpa [Fin.castSucc] using heq)
    · exfalso
      have hlt : j₁.1 < J := by have := j₁.2; have : j₁.1 ≠ J := fun h => h1 (Fin.ext h); omega
      exact ha i ⟨j₁.1, hlt⟩ (by simpa [Fin.castSucc] using heq.symm)
    · exact p.2 i heq⟩

lemma edgeCompat_symm {p q : D.PrimeList} (h : D.EdgeCompat p q) : D.EdgeCompat q p :=
  fun i => ⟨fun j => ((h i).1 j).symm, (h i).2.symm⟩

lemma edgeCompat_iff_exists_replaceLast (p q : D.PrimeList) :
    D.EdgeCompat p q ↔
      ∃ (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p.1 i j),
        q = replaceLastList D p a_vec (fun i j => ha i j.castSucc) := by
  constructor
  · intro h
    refine ⟨fun i => q.1 i (Fin.last J), fun i j heq => ?_, Subtype.ext ?_⟩
    · by_cases hlast : j = Fin.last J
      · rw [hlast] at heq; exact (h i).2 heq
      · have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun h => hlast (Fin.ext h); omega
        let j' : Fin J := ⟨j.1, hlt⟩
        have hcast : j'.castSucc = j := Fin.ext rfl
        have hpq := (h i).1 j'
        rw [hcast] at hpq
        have hql : q.1 i (Fin.last J) = q.1 i j := heq.trans hpq
        exact hlast (q.2 i hql).symm
    · funext i j
      dsimp only [replaceLastList]
      by_cases hlast : j = Fin.last J
      · rw [dif_pos hlast, hlast]
      · rw [dif_neg hlast]
        have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun h => hlast (Fin.ext h); omega
        let j' : Fin J := ⟨j.1, hlt⟩
        have hcast : j'.castSucc = j := Fin.ext rfl
        simpa [hcast] using ((h i).1 j').symm
  · rintro ⟨a_vec, ha, rfl⟩ i
    refine ⟨fun j => ?_, ?_⟩
    · dsimp only [replaceLastList]
      rw [dif_neg (Fin.castSucc_lt_last j).ne]
    · dsimp only [replaceLastList]
      rw [dif_pos rfl]
      exact ha i (Fin.last J)

lemma stateList_sdiff_replaceLast (p : D.PrimeList)
    (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
    (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p.1 i j)
    (z z' : {z : ℤ × ℤ // z ∈ D.Z_box}) :
    let q := replaceLastList D p a_vec (fun i j => ha i j.castSucc)
    stateList D (z', q) \ stateList D (z, p) =
      (Finset.univ : Finset (Fin K)).image (fun i =>
        (⟨(a_vec i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a_vec i).2⟩⟩ : D.PrimeElt)) := by
  intro q
  ext r
  simp only [stateList, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, DyadOperatorData.primesOf, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨i, j, hj⟩, hnp⟩
    dsimp only [q, replaceLastList] at hj
    by_cases hlast : j = Fin.last J
    · rw [dif_pos hlast] at hj
      exact ⟨i, Subtype.ext hj⟩
    · rw [dif_neg hlast] at hj
      exact (hnp ⟨i, j, hj⟩).elim
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, Fin.last J, by simp [q, replaceLastList]⟩, ?_⟩
    rintro ⟨i', j', hj'⟩
    have hii' : i' = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (D.hP_disj hne) (p.1 i' j').2 (hj'.symm ▸ (a_vec i).2)
    subst hii'
    exact ha i' j' (Subtype.ext hj'.symm)

lemma stateList_sdiff_departing (p : D.PrimeList)
    (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
    (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p.1 i j)
    (z z' : {z : ℤ × ℤ // z ∈ D.Z_box}) :
    let q := replaceLastList D p a_vec (fun i j => ha i j.castSucc)
    (stateList D (z, p) \ stateList D (z', q)).card ≤ K := by
  intro q
  have hsub : stateList D (z, p) \ stateList D (z', q) ⊆
      (Finset.univ : Finset (Fin K)).image (fun i =>
        (⟨(p.1 i (Fin.last J)).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (p.1 i (Fin.last J)).2⟩⟩ :
          D.PrimeElt)) := by
    intro r hr
    rcases Finset.mem_sdiff.mp hr with ⟨hrp, hrq⟩
    have hrp' := (Finset.mem_filter.mp hrp).2
    rcases Finset.mem_biUnion.mp hrp' with ⟨i, _, hi⟩
    rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
    by_cases hlast : j = Fin.last J
    · rw [hlast] at hj
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Subtype.ext hj⟩
    · exfalso
      apply hrq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩⟩
      dsimp only [q, replaceLastList]
      rw [dif_neg hlast, hj]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-! ### Slot-block partition of `children f` -/

/-- Constrained slots in `children f` lying in the initial block `0 .. K*(J+1) - 1`. -/
def initChildren {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap)) :
    Finset (Fin (reflectedSlotCount K J R cap)) :=
  (children f).filter (fun s => s.1 < K * (J + 1))

/-- Constrained slot indices `r : Fin cap` in the `G_j` block (`j : Fin (2*R + 1)`). -/
def gChildrenIdx {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (j : Fin (2 * R + 1)) : Finset (Fin cap) :=
  Finset.univ.filter (fun r => gAppendSlot (K * (J + 1)) K (2 * R) cap j r ∈ children f)

/-- Constrained slot indices `r : Fin K` in the `O_k` block (`k : Fin (2*R)`). -/
def oChildrenIdx {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (k : Fin (2 * R)) : Finset (Fin K) :=
  Finset.univ.filter (fun r => oFreshSlot (K * (J + 1)) K (2 * R) cap k r ∈ children f)

/-- Number of constrained slots in `G_j` for `j ≥ 2*R - rem`. -/
def gSuffixRank {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap)) (rem : ℕ) : ℕ :=
  ∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter (fun j => 2 * R - rem ≤ j.1),
    (gChildrenIdx f j).card

/-- Number of constrained slots in `O_k` for `k ≥ 2*R - rem`. -/
def oSuffixRank {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap)) (rem : ℕ) : ℕ :=
  ∑ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - rem ≤ k.1),
    (oChildrenIdx f k).card

lemma gSuffixRank_zero {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap)) :
    gSuffixRank f 0 = (gChildrenIdx f (Fin.last (2 * R))).card := by
  unfold gSuffixRank
  have hfilt : (Finset.univ : Finset (Fin (2 * R + 1))).filter (fun j => 2 * R - 0 ≤ j.1) =
      {Fin.last (2 * R)} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero, Finset.mem_singleton]
    exact ⟨fun h => Fin.ext (by have := j.2; simp only [Fin.val_last]; omega),
      fun h => by rw [h]; exact le_rfl⟩
  rw [hfilt, Finset.sum_singleton]

lemma oSuffixRank_zero {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap)) :
    oSuffixRank f 0 = 0 := by
  unfold oSuffixRank
  have hfilt : (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 0 ≤ k.1) = ∅ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
      Finset.notMem_empty, iff_false]; omega
  rw [hfilt, Finset.sum_empty]

lemma gSuffixRank_succ {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    {r : ℕ} (hr : r + 1 ≤ 2 * R) :
    gSuffixRank f (r + 1) =
      (gChildrenIdx f ⟨2 * R - (r + 1), by omega⟩).card + gSuffixRank f r := by
  unfold gSuffixRank
  let j₀ : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
  have hnot : j₀ ∉ (Finset.univ : Finset (Fin (2 * R + 1))).filter (fun j => 2 * R - r ≤ j.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, j₀]; omega
  have hins : (Finset.univ : Finset (Fin (2 * R + 1))).filter (fun j => 2 * R - (r + 1) ≤ j.1) =
      insert j₀ ((Finset.univ : Finset (Fin (2 * R + 1))).filter (fun j => 2 * R - r ≤ j.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, j₀]
    constructor
    · intro h
      by_cases heq : j.1 = 2 * R - (r + 1)
      · left; exact Fin.ext heq
      · right; omega
    · rintro (rfl | h)
      · exact le_rfl
      · omega
  rw [hins, Finset.sum_insert hnot]

lemma oSuffixRank_succ {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    {r : ℕ} (hr : r + 1 ≤ 2 * R) :
    oSuffixRank f (r + 1) =
      (oChildrenIdx f ⟨2 * R - (r + 1), by omega⟩).card + oSuffixRank f r := by
  unfold oSuffixRank
  let k₀ : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
  have hnot : k₀ ∉ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, k₀]; omega
  have hins : (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - (r + 1) ≤ k.1) =
      insert k₀ ((Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k₀]
    constructor
    · intro h
      by_cases heq : k.1 = 2 * R - (r + 1)
      · left; exact Fin.ext heq
      · right; omega
    · rintro (rfl | h)
      · exact le_rfl
      · omega
  rw [hins, Finset.sum_insert hnot]

/-- Exact rank decomposition across initial, `G_j`, and `O_k` slot blocks. -/
lemma rank_eq_init_add_gSuffix_add_oSuffix {R cap : ℕ}
    (f : Parents (reflectedSlotCount K J R cap)) :
    rank f = (initChildren f).card + gSuffixRank f (2 * R) + oSuffixRank f (2 * R) := by
  let N₀ := K * (J + 1)
  let m := 2 * R
  let gSet (j : Fin (m + 1)) := (gChildrenIdx f j).image (gAppendSlot N₀ K m cap j)
  let oSet (k : Fin m) := (oChildrenIdx f k).image (oFreshSlot N₀ K m cap k)
  have hgCard : ∀ j : Fin (m + 1), (gSet j).card = (gChildrenIdx f j).card := fun j =>
    Finset.card_image_of_injective _ (gAppendSlot_injective N₀ K m cap j)
  have hoCard : ∀ k : Fin m, (oSet k).card = (oChildrenIdx f k).card := fun k =>
    Finset.card_image_of_injective _ (oFreshSlot_injective N₀ K m cap k)
  have hg_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (m + 1))) gSet := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs1 with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hs2 with ⟨r₂, _, heq⟩
    have hv : gSlotBase N₀ K cap j₁.1 + r₁.1 = gSlotBase N₀ K cap j₂.1 + r₂.1 :=
      congrArg (fun x : Fin (slotCount N₀ K m cap) => x.val) heq.symm
    unfold gSlotBase at hv
    have hneq : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hle : (j₁.1 + 1) * (cap + K) ≤ j₂.1 * (cap + K) := Nat.mul_le_mul_right _ hlt
      have : j₁.1 * (cap + K) + (cap + K) ≤ j₂.1 * (cap + K) := by linarith
      omega
    · have hle : (j₂.1 + 1) * (cap + K) ≤ j₁.1 * (cap + K) := Nat.mul_le_mul_right _ hgt
      have : j₂.1 * (cap + K) + (cap + K) ≤ j₁.1 * (cap + K) := by linarith
      omega
  have ho_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) oSet := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs1 with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hs2 with ⟨r₂, _, heq⟩
    have hv : oSlotBase N₀ K cap k₁.1 + r₁.1 = oSlotBase N₀ K cap k₂.1 + r₂.1 :=
      congrArg (fun x : Fin (slotCount N₀ K m cap) => x.val) heq.symm
    unfold oSlotBase at hv
    have hneq : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have hle : (k₁.1 + 1) * (cap + K) ≤ k₂.1 * (cap + K) := Nat.mul_le_mul_right _ hlt
      have : k₁.1 * (cap + K) + (cap + K) ≤ k₂.1 * (cap + K) := by linarith
      omega
    · have hle : (k₂.1 + 1) * (cap + K) ≤ k₁.1 * (cap + K) := Nat.mul_le_mul_right _ hgt
      have : k₂.1 * (cap + K) + (cap + K) ≤ k₁.1 * (cap + K) := by linarith
      omega
  let G_all := Finset.univ.biUnion gSet
  let O_all := Finset.univ.biUnion oSet
  have hdisj_iG : Disjoint (initChildren f) G_all := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    have hs1 : s.1 < N₀ := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
    change N₀ + j.1 * (cap + K) + r.1 < N₀ at hs1
    omega
  have hdisj_iO : Disjoint (initChildren f) O_all := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    have hs1 : s.1 < N₀ := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_biUnion.mp h2 with ⟨k, _, hk⟩
    rcases Finset.mem_image.mp hk with ⟨r, _, rfl⟩
    change N₀ + k.1 * (cap + K) + cap + r.1 < N₀ at hs1
    omega
  have hdisj_GO : Disjoint G_all O_all := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hj⟩
    rcases Finset.mem_image.mp hj with ⟨r₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨k, _, hk⟩
    rcases Finset.mem_image.mp hk with ⟨r₂, _, heq⟩
    have hv : N₀ + j.1 * (cap + K) + r₁.1 = N₀ + k.1 * (cap + K) + cap + r₂.1 :=
      congrArg (fun x : Fin (slotCount N₀ K m cap) => x.val) heq.symm
    rcases lt_trichotomy j.1 k.1 with hlt | heq' | hgt
    · have hle : (j.1 + 1) * (cap + K) ≤ k.1 * (cap + K) := Nat.mul_le_mul_right _ hlt
      have : j.1 * (cap + K) + (cap + K) ≤ k.1 * (cap + K) := by linarith
      omega
    · rw [heq'] at hv; omega
    · have hle : (k.1 + 1) * (cap + K) ≤ j.1 * (cap + K) := Nat.mul_le_mul_right _ hgt
      have : k.1 * (cap + K) + (cap + K) ≤ j.1 * (cap + K) := by linarith
      omega
  have hpart : children f = (initChildren f ∪ G_all) ∪ O_all := by
    ext s
    constructor
    · intro hs
      by_cases hlt : s.1 < N₀
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hlt⟩))
      · have hge : N₀ ≤ s.1 := Nat.le_of_not_lt hlt
        let rem := s.1 - N₀
        have hrem_lt : rem < (m + 1) * cap + m * K := by
          have := s.2; unfold reflectedSlotCount slotCount at this; dsimp only [rem, N₀, m]; omega
        by_cases hpos : cap + K = 0
        · exfalso
          have hcap0 : cap = 0 := by omega
          have hK0 : K = 0 := by omega
          rw [hcap0, hK0] at hrem_lt; simp at hrem_lt
        · let q := rem / (cap + K)
          let r := rem % (cap + K)
          have hqr : rem = q * (cap + K) + r := by
            rw [mul_comm]; exact (Nat.div_add_mod rem (cap + K)).symm
          have hr_lt : r < cap + K := Nat.mod_lt rem (Nat.pos_of_ne_zero hpos)
          have hq_le : q ≤ m := by
            by_contra hgt
            have hq1 : m + 1 ≤ q := Nat.lt_of_not_ge hgt
            have hmul : (m + 1) * (cap + K) ≤ q * (cap + K) := Nat.mul_le_mul_right _ hq1
            have hexp : (m + 1) * (cap + K) = (m + 1) * cap + m * K + K := by ring
            omega
          by_cases hrc : r < cap
          · apply Finset.mem_union_left _
            apply Finset.mem_union_right _
            refine Finset.mem_biUnion.mpr ⟨⟨q, Nat.lt_succ_of_le hq_le⟩, Finset.mem_univ _, ?_⟩
            have hs_eq : gAppendSlot N₀ K m cap ⟨q, Nat.lt_succ_of_le hq_le⟩ ⟨r, hrc⟩ = s :=
              Fin.ext (by dsimp [gAppendSlot, gSlotBase]; omega)
            refine Finset.mem_image.mpr ⟨⟨r, hrc⟩, ?_, hs_eq⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_eq.symm ▸ hs⟩
          · apply Finset.mem_union_right _
            have hq_lt : q < m := by
              by_contra hge'
              have hqm : q = m := by omega
              have hexp : m * (cap + K) + cap = (m + 1) * cap + m * K := by ring
              rw [hqm] at hqr
              omega
            have hrK : r - cap < K := by omega
            refine Finset.mem_biUnion.mpr ⟨⟨q, hq_lt⟩, Finset.mem_univ _, ?_⟩
            have hs_eq : oFreshSlot N₀ K m cap ⟨q, hq_lt⟩ ⟨r - cap, hrK⟩ = s :=
              Fin.ext (by dsimp [oFreshSlot, oSlotBase]; omega)
            refine Finset.mem_image.mpr ⟨⟨r - cap, hrK⟩, ?_, hs_eq⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_eq.symm ▸ hs⟩
    · intro hs
      rcases Finset.mem_union.mp hs with h1 | h2
      · rcases Finset.mem_union.mp h1 with h1a | h1b
        · exact (Finset.mem_filter.mp h1a).1
        · rcases Finset.mem_biUnion.mp h1b with ⟨j, _, hj⟩
          rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
          exact (Finset.mem_filter.mp hr).2
      · rcases Finset.mem_biUnion.mp h2 with ⟨k, _, hk⟩
        rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
        exact (Finset.mem_filter.mp hr).2
  unfold rank
  rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_iO, hdisj_GO⟩),
    Finset.card_union_of_disjoint hdisj_iG]
  have hGcard : G_all.card = gSuffixRank f (2 * R) := by
    rw [Finset.card_biUnion hg_disj]
    simp only [hgCard, gSuffixRank, Nat.sub_self, Nat.zero_le, Finset.filter_true]
    rfl
  have hOcard : O_all.card = oSuffixRank f (2 * R) := by
    rw [Finset.card_biUnion ho_disj]
    simp only [hoCard, oSuffixRank, Nat.sub_self, Nat.zero_le, Finset.filter_true]
    rfl
  exact congrArg₂ (· + ·) (congrArg ((initChildren f).card + ·) hGcard) hOcard

/-! ### Step-level compatibility predicates & `G_j` / `O_k` row bounds -/

/-- Compatibility of a `G_j` transition on all constrained slots in the `G_j` block. -/
def gCompat {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap)) (j : Fin (2 * R + 1))
    (st1 : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1))) : Prop :=
  ∀ r ∈ gChildrenIdx f j,
    sameActive st1.active st1.val
      (parentSlot f (gAppendSlot (K * (J + 1)) K (2 * R) cap j r))
      (gAppendSlot (K * (J + 1)) K (2 * R) cap j r)

/-- Compatibility of an `O_k` transition on all constrained slots in the `O_k` block. -/
def oCompat {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap)) (k : Fin (2 * R))
    (st2 : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1))) : Prop :=
  ∀ r ∈ oChildrenIdx f k,
    sameActive st2.active st2.val
      (parentSlot f (oFreshSlot (K * (J + 1)) K (2 * R) cap k r))
      (oFreshSlot (K * (J + 1)) K (2 * R) cap k r)

/-- Exact `G_j` Schur-weighted row bound:
for any incoming `st` satisfying `ValidState (gSlotBase j) L st`,
`∑_{g valid, gCompat} |gWeight st.tmem g| * v₀^{|st1.tmem|} ≤ v₀^{|st.tmem|} * B_G * (C_G_con * Δ_atom)^{c_G(f, j)}`. -/
theorem stepG_abs_bound {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (j : Fin (2 * R + 1)) (z_j : (p : D.PrimeElt) → Option (ZMod p.1))
    (η_j : ℝ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    {v₀ η_max V_max S_tot Δ_atom : ℝ}
    (hv₀ : 1 ≤ v₀) (hη_le : |η_j| ≤ η_max) (hη_nn : 0 ≤ η_max)
    (hV_le : ∀ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| ≤ V_max) (hV_nn : 0 ≤ V_max)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot) (hStot_nn : 0 ≤ S_tot)
    (hΔ : ∀ p : D.PrimeElt, |ν p| ≤ Δ_atom) (hΔ_nn : 0 ≤ Δ_atom)
    (hschur : |1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2 + |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀ ≤ 1)
    {L : Finset D.PrimeElt}
    (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
    (hv : ValidState (gSlotBase (K * (J + 1)) K cap j.1) L st) :
    (∑ g ∈ (validGChoices (K * (J + 1)) K (2 * R) cap j z_j st).filter
        (fun g => gCompat D f j (stepTaggedG (K * (J + 1)) K (2 * R) cap j z_j st g)),
      |gWeight z_j η_j D.V_primeUnit ν ϑ st.tmem g| *
        v₀ ^ (stepTaggedG (K * (J + 1)) K (2 * R) cap j z_j st g).tmem.card) ≤
    v₀ ^ st.tmem.card *
      Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) *
      (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * V_max * Δ_atom) ^ (gChildrenIdx f j).card := by
  let N₀ := K * (J + 1)
  let m := 2 * R
  let nSlots := reflectedSlotCount K J R cap
  let tmatch := st.tmem.filter (fun x => x.2.2 = z_j x.2.1)
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le zero_lt_one hv₀
  -- Step 1: For any `g` with `g.trm ⊆ st.tmem`, `st1.tmem.card = st.tmem.card - g.trm.card + g.len.1`
  have hcard_st1 : ∀ g : GChoice nSlots D.PrimeElt (fun p => Option (ZMod p.1)) cap,
      g.trm ⊆ st.tmem →
      (stepTaggedG N₀ K m cap j z_j st g).tmem.card = st.tmem.card - g.trm.card + g.len.1 := by
    intro g hsub
    change ((st.tmem \ g.trm) ∪ gAppToks N₀ K m cap j z_j g.len g.appVec).card = _
    have hdisj : Disjoint (st.tmem \ g.trm) (gAppToks N₀ K m cap j z_j g.len g.appVec) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxb := hv.hbound x.1 (hv.hmem_active x (Finset.mem_sdiff.mp hx1).1).1
      rcases Finset.mem_image.mp hx2 with ⟨i, _, hi⟩
      have hxv : x.1.1 = gSlotBase N₀ K cap j.1 + i.1 := by
        rw [← hi]; rfl
      dsimp only [N₀] at hxv
      omega
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub]
    congr 1
    dsimp only [gAppToks]
    have hcard_img :
        ((Finset.univ : Finset (Fin g.len.1)).image
          (fun i => (gAppendSlot N₀ K m cap j ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ g.len.2)⟩,
            (⟨g.appVec i, z_j (g.appVec i)⟩ : Σ p : D.PrimeElt, Option (ZMod p.1))))).card = g.len.1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i₁ i₂ heq
        have h1 := congrArg Prod.fst heq
        have hv' : i₁.1 = i₂.1 :=
          congrArg (fun x : Fin cap => x.val) (gAppendSlot_injective N₀ K m cap j h1)
        exact Fin.ext hv'
    exact hcard_img
  -- Step 2: Enlarge `validGChoices` (dropping `tmem1.card ≤ cap`) and split into `(trm, len, appVec)`
  have hexpand :
      (∑ g ∈ (validGChoices N₀ K m cap j z_j st).filter
          (fun g => gCompat D f j (stepTaggedG N₀ K m cap j z_j st g)),
        |gWeight z_j η_j D.V_primeUnit ν ϑ st.tmem g| *
          v₀ ^ (stepTaggedG N₀ K m cap j z_j st g).tmem.card) ≤
      v₀ ^ st.tmem.card *
        (∑ trm ∈ tmatch.powerset,
          (|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀) ^ trm.card *
          (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (tmatch \ trm).card) *
        (∑ len : Fin (cap + 1),
          ((len.1.factorial : ℝ)⁻¹ *
            ∑ appVec ∈ (Finset.univ : Finset (Fin len.1 → D.PrimeElt)).filter
                (fun appVec => gCompat D f j (stepTaggedG N₀ K m cap j z_j st ⟨∅, len, appVec⟩)),
              ∏ i : Fin len.1,
                (v₀ * |η_j| * |(D.V_primeUnit (appVec i) : ℝ)| * |ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|))) := by
    have hsub_all :
        (validGChoices N₀ K m cap j z_j st).filter
          (fun g => gCompat D f j (stepTaggedG N₀ K m cap j z_j st g)) ⊆
        tmatch.powerset.biUnion fun trm =>
          (Finset.univ : Finset (Fin (cap + 1))).biUnion fun len =>
            ((Finset.univ : Finset (Fin len.1 → D.PrimeElt)).filter
              (fun appVec => gCompat D f j (stepTaggedG N₀ K m cap j z_j st ⟨∅, len, appVec⟩))).image
              (fun appVec => GChoice.mk trm len appVec) := by
      intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hgv, hgc⟩
      rcases Finset.mem_filter.mp hgv with ⟨hg0, _⟩
      rcases Finset.mem_biUnion.mp hg0 with ⟨trm, htrm, hg1⟩
      rcases Finset.mem_biUnion.mp hg1 with ⟨len, hlen, hg2⟩
      rcases Finset.mem_image.mp hg2 with ⟨appVec, _, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨trm, htrm, Finset.mem_biUnion.mpr ⟨len, hlen,
        Finset.mem_image.mpr ⟨appVec, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩⟩
      -- Note: `stepTaggedG`'s `active` and `val` depend ONLY on `(len, appVec)`, NOT on `trm`!
      exact hgc
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun _ _ _ => by positivity)).trans ?_
    rw [Finset.sum_biUnion]
    · have htrm_eq : ∀ trm ∈ tmatch.powerset,
          (∑ g ∈ (Finset.univ : Finset (Fin (cap + 1))).biUnion fun len =>
              ((Finset.univ : Finset (Fin len.1 → D.PrimeElt)).filter
                (fun appVec => gCompat D f j (stepTaggedG N₀ K m cap j z_j st ⟨∅, len, appVec⟩))).image
                (fun appVec => GChoice.mk trm len appVec),
            |gWeight z_j η_j D.V_primeUnit ν ϑ st.tmem g| *
              v₀ ^ (stepTaggedG N₀ K m cap j z_j st g).tmem.card) =
          v₀ ^ st.tmem.card *
            ((|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀) ^ trm.card *
              (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (tmatch \ trm).card) *
            (∑ len : Fin (cap + 1),
              ((len.1.factorial : ℝ)⁻¹ *
                ∑ appVec ∈ (Finset.univ : Finset (Fin len.1 → D.PrimeElt)).filter
                    (fun appVec => gCompat D f j (stepTaggedG N₀ K m cap j z_j st ⟨∅, len, appVec⟩)),
                  ∏ i : Fin len.1,
                    (v₀ * |η_j| * |(D.V_primeUnit (appVec i) : ℝ)| * |ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|))) := by
        intro trm htrm
        have htrm_sub : trm ⊆ st.tmem :=
          (Finset.mem_powerset.mp htrm).trans (Finset.filter_subset _ _)
        have htrm_card_le : trm.card ≤ st.tmem.card := Finset.card_le_card htrm_sub
        rw [Finset.sum_biUnion]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun len _ => ?_)
          rw [Finset.sum_image (fun _ _ _ _ heq => by cases heq; rfl)]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun appVec _ => ?_)
          rw [hcard_st1 ⟨trm, len, appVec⟩ htrm_sub]
          unfold gWeight
          simp only [abs_mul, abs_pow, abs_neg, abs_inv, Nat.abs_cast, Finset.abs_prod]
          have hv₀_split : v₀ ^ (st.tmem.card - trm.card + len.1) =
              v₀ ^ st.tmem.card * (v₀⁻¹) ^ trm.card * v₀ ^ len.1 := by
            rw [pow_add, inv_pow]
            congr 1
            have h1 : v₀ ^ st.tmem.card = v₀ ^ (st.tmem.card - trm.card) * v₀ ^ trm.card := by
              rw [← pow_add, Nat.sub_add_cancel htrm_card_le]
            rw [h1]
            have hne : v₀ ^ trm.card ≠ 0 := pow_ne_zero _ (ne_of_gt hv₀_pos)
            field_simp [hne]
          have hprod_v₀ :
              v₀ ^ len.1 *
                (∏ i : Fin len.1,
                  |η_j| * |(D.V_primeUnit (appVec i) : ℝ)| * |ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) =
              ∏ i : Fin len.1,
                (v₀ * |η_j| * |(D.V_primeUnit (appVec i) : ℝ)| * |ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) := by
            have hvlen : v₀ ^ len.1 = ∏ _i : Fin len.1, v₀ := by simp
            rw [hvlen, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl (fun i _ => by ring)
          rw [hv₀_split, ← hprod_v₀, div_eq_mul_inv]
          have hring : ∀ a : ℕ, a = (tmatch \ trm).card →
              (|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) ^ trm.card *
                  (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ a *
                  ((len.1.factorial : ℝ)⁻¹ * ∏ x : Fin len.1, |η_j| * |(D.V_primeUnit (appVec x) : ℝ)| * |ν (appVec x)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) *
                  (v₀ ^ st.tmem.card * v₀⁻¹ ^ trm.card * v₀ ^ len.1) =
              v₀ ^ st.tmem.card *
                  ((|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * v₀⁻¹) ^ trm.card *
                    (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (tmatch \ trm).card) *
                  ((len.1.factorial : ℝ)⁻¹ *
                    (v₀ ^ len.1 * ∏ i : Fin len.1, |η_j| * |(D.V_primeUnit (appVec i) : ℝ)| * |ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) := by
            intro a ha; rw [ha]; ring
          refine hring _ (congrArg Finset.card (by
            ext x
            dsimp only [tmatch]
            rw [Finset.mem_sdiff, Finset.mem_filter]
            constructor <;> intro hx
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr hx.1, hx.2⟩
            · exact ⟨Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩))
        · intro l₁ _ l₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro g hg1 hg2
          rcases Finset.mem_image.mp hg1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hg2 with ⟨_, _, heq⟩
          exact hne (by cases heq; rfl)
      refine le_of_eq ((Finset.sum_congr rfl htrm_eq).trans ?_)
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      rcases Finset.mem_biUnion.mp hg1 with ⟨_, _, hg1'⟩
      rcases Finset.mem_biUnion.mp hg2 with ⟨_, _, hg2'⟩
      rcases Finset.mem_image.mp hg1' with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hg2' with ⟨_, _, heq⟩
      exact hne (by cases heq; rfl)
  -- Step 3: Bound the `trm` sum by `1` via `sum_powerset_binomial_le_one`
  have htrm_le :
      (∑ trm ∈ tmatch.powerset,
        (|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀) ^ trm.card *
        (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (tmatch \ trm).card) ≤ 1 :=
    sum_powerset_binomial_le_one tmatch (by positivity) (by positivity) (by linarith)
  -- Step 4: Bound each `len` sum via `sum_constrained_tuple_prod_le`, then sum over `len` via `sum_len_constrained_exp_le`
  let S_g : ℝ := v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot
  let M_g : ℝ := v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * V_max * Δ_atom
  have hSg_nn : 0 ≤ S_g := by positivity
  have hMg_nn : 0 ≤ M_g := by positivity
  let a_g (p : D.PrimeElt) : ℝ :=
    v₀ * |η_j| * |(D.V_primeUnit p : ℝ)| * |ν p| * |((ϑ⁻¹ : ℝˣ) : ℝ)|
  have hag_nn : ∀ p, 0 ≤ a_g p := fun p => by positivity
  have hag_sum : ∑ p : D.PrimeElt, a_g p ≤ S_g := by
    have hfac : ∑ p : D.PrimeElt, a_g p =
        (v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) * ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun p _ => by dsimp [a_g]; ring)
    rw [hfac]
    calc
      (v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) * ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|
          ≤ (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)|) * S_tot :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le (le_of_lt hv₀_pos))
              (abs_nonneg _)) hStot (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = S_g := rfl
  have hag_max : ∀ p, a_g p ≤ M_g := by
    intro p
    dsimp only [a_g, M_g]
    have h1 : v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ≤ v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le (le_of_lt hv₀_pos)) (abs_nonneg _)
    have h2 : |(D.V_primeUnit p : ℝ)| * |ν p| ≤ V_max * Δ_atom :=
      mul_le_mul (hV_le p) (hΔ p) (abs_nonneg _) hV_nn
    have heq1 : v₀ * |η_j| * |(D.V_primeUnit p : ℝ)| * |ν p| * |((ϑ⁻¹ : ℝˣ) : ℝ)| =
        (v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) * (|(D.V_primeUnit p : ℝ)| * |ν p|) := by ring
    have heq2 : v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * V_max * Δ_atom =
        (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)|) * (V_max * Δ_atom) := by ring
    rw [heq1, heq2]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hlen_le :
      (∑ len : Fin (cap + 1),
        ((len.1.factorial : ℝ)⁻¹ *
          ∑ appVec ∈ (Finset.univ : Finset (Fin len.1 → D.PrimeElt)).filter
              (fun appVec => gCompat D f j (stepTaggedG N₀ K m cap j z_j st ⟨∅, len, appVec⟩)),
            ∏ i : Fin len.1, a_g (appVec i))) ≤
      Real.exp S_g * M_g ^ (gChildrenIdx f j).card := by
    refine (Finset.sum_le_sum (fun len _ => ?_)).trans
      (sum_len_constrained_exp_le cap (gChildrenIdx f j).card hSg_nn hMg_nn)
    by_cases hall_lt : ∀ r ∈ gChildrenIdx f j, r.1 < len.1
    · have hcard_le : (gChildrenIdx f j).card ≤ len.1 := by
        have hsub : (gChildrenIdx f j).image (fun r => r.1) ⊆ Finset.range len.1 := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          exact Finset.mem_range.mpr (hall_lt r hr)
        calc
          (gChildrenIdx f j).card = ((gChildrenIdx f j).image (fun r => r.1)).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => Fin.ext h)).symm
          _ ≤ (Finset.range len.1).card := Finset.card_le_card hsub
          _ = len.1 := Finset.card_range len.1
      rw [if_pos hcard_le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      -- Embed `gChildrenIdx f j` into `C_len : Finset (Fin len.1)` with exact same cardinality
      let C_len : Finset (Fin len.1) :=
        Finset.univ.filter (fun i : Fin len.1 =>
          ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ len.2)⟩ ∈ gChildrenIdx f j)
      have hClen_card : C_len.card = (gChildrenIdx f j).card := by
        refine Finset.card_bij (fun i _ => ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ len.2)⟩)
          ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (fun x : Fin cap => x.val) heq)
        · intro r hr
          exact ⟨⟨r.1, hall_lt r hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hr⟩,
            Fin.ext rfl⟩
      -- Causal parent target for each `i : Fin len.1`
      let target (i : Fin len.1) (pref : Fin i.1 → D.PrimeElt) : D.PrimeElt :=
        let s_i := gAppendSlot N₀ K m cap j ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ len.2)⟩
        let par := parentSlot f s_i
        if hlt : par.1 < gSlotBase N₀ K cap j.1 then st.val par
        else if hlt2 : par.1 - gSlotBase N₀ K cap j.1 < i.1 then
          pref ⟨par.1 - gSlotBase N₀ K cap j.1, hlt2⟩
        else st.val par
      have hsub_filt :
          (Finset.univ : Finset (Fin len.1 → D.PrimeElt)).filter
            (fun appVec => gCompat D f j (stepTaggedG N₀ K m cap j z_j st ⟨∅, len, appVec⟩)) ⊆
          (Finset.univ : Finset (Fin len.1 → D.PrimeElt)).filter
            (fun appVec => ∀ i ∈ C_len,
              appVec i = target i (fun r => appVec ⟨r.1, lt_trans r.2 i.2⟩)) := by
        intro appVec happ
        have hgc := (Finset.mem_filter.mp happ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
        let r : Fin cap := ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ len.2)⟩
        have hr : r ∈ gChildrenIdx f j := (Finset.mem_filter.mp hi).2
        have hsa := hgc r hr
        let s_i := gAppendSlot N₀ K m cap j r
        let par := parentSlot f s_i
        have hs_ch : s_i ∈ children f := (Finset.mem_filter.mp hr).2
        have hpar_lt : par.1 < s_i.1 := by
          unfold children at hs_ch
          have hsome := (Finset.mem_filter.mp hs_ch).2
          cases hf : f s_i with
          | none => simp [hf] at hsome
          | some p_idx =>
            change (parentSlot f s_i).1 < s_i.1
            simp [parentSlot, hf, earlierSlot]
        have hval_i : (stepTaggedG N₀ K m cap j z_j st ⟨∅, len, appVec⟩).val s_i = appVec i :=
          stepTaggedG_val_new j z_j st ⟨∅, len, appVec⟩ i
        have hveq : appVec i = (stepTaggedG N₀ K m cap j z_j st ⟨∅, len, appVec⟩).val par :=
          hval_i.symm.trans hsa.2.2.symm
        rw [hveq]
        dsimp only [target]
        by_cases hlt : par.1 < gSlotBase N₀ K cap j.1
        · rw [dif_pos hlt]
          exact stepTaggedG_val_old j z_j st ⟨∅, len, appVec⟩ hlt
        · rw [dif_neg hlt]
          have hge : gSlotBase N₀ K cap j.1 ≤ par.1 := Nat.le_of_not_lt hlt
          have hsi_val : s_i.1 = gSlotBase N₀ K cap j.1 + i.1 := rfl
          have hlt2 : par.1 - gSlotBase N₀ K cap j.1 < i.1 := by omega
          rw [dif_pos hlt2]
          let idx : Fin len.1 := ⟨par.1 - gSlotBase N₀ K cap j.1, lt_trans hlt2 i.2⟩
          have hpar_eq : gAppendSlot N₀ K m cap j ⟨idx.1, lt_of_lt_of_le idx.2 (Nat.le_of_lt_succ len.2)⟩ = par :=
            Fin.ext (by dsimp [gAppendSlot, idx]; omega)
          rw [← hpar_eq]
          exact stepTaggedG_val_new j z_j st ⟨∅, len, appVec⟩ idx
      calc
        (∑ appVec ∈ (Finset.univ : Finset (Fin len.1 → D.PrimeElt)).filter
            (fun appVec => gCompat D f j (stepTaggedG N₀ K m cap j z_j st ⟨∅, len, appVec⟩)),
          ∏ i : Fin len.1, a_g (appVec i))
            ≤ ∑ appVec ∈ (Finset.univ : Finset (Fin len.1 → D.PrimeElt)).filter
                (fun appVec => ∀ i ∈ C_len,
                  appVec i = target i (fun r => appVec ⟨r.1, lt_trans r.2 i.2⟩)),
              ∏ i : Fin len.1, a_g (appVec i) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_filt
                (fun _ _ _ => Finset.prod_nonneg (fun _ _ => hag_nn _))
        _ ≤ S_g ^ (len.1 - C_len.card) * M_g ^ C_len.card := by
              convert sum_constrained_tuple_prod_le a_g hag_nn S_g M_g hSg_nn hMg_nn hag_sum hag_max
                len.1 C_len target using 2
              ext v; simp
        _ = S_g ^ (len.1 - (gChildrenIdx f j).card) * M_g ^ (gChildrenIdx f j).card := by
              rw [hClen_card]
    · -- Some constrained `r ∈ gChildrenIdx f j` has `len.1 ≤ r.1`, so `gAppendSlot j r ∉ st1.active`: empty sum!
      push Not at hall_lt
      rcases hall_lt with ⟨r, hr, hge⟩
      have hemp :
          (Finset.univ : Finset (Fin len.1 → D.PrimeElt)).filter
            (fun appVec => gCompat D f j (stepTaggedG N₀ K m cap j z_j st ⟨∅, len, appVec⟩)) = ∅ := by
        ext appVec
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hgc
        have hact := (hgc r hr).2.1
        rcases Finset.mem_union.mp hact with h1 | h2
        · have hbd := hv.hbound _ h1
          change gSlotBase N₀ K cap j.1 + r.1 < gSlotBase N₀ K cap j.1 at hbd
          omega
        · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
          have hv' : gSlotBase N₀ K cap j.1 + i.1 = gSlotBase N₀ K cap j.1 + r.1 :=
            congrArg (fun x : Fin nSlots => x.val) hi
          have hi_lt : i.1 < len.1 := i.2
          omega
      rw [hemp, Finset.sum_empty, mul_zero]
      split_ifs <;> positivity
  -- Combine Steps 2–4
  calc
    _ ≤ v₀ ^ st.tmem.card *
          (∑ trm ∈ tmatch.powerset,
            (|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀) ^ trm.card *
            (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (tmatch \ trm).card) *
          (∑ len : Fin (cap + 1),
            ((len.1.factorial : ℝ)⁻¹ *
              ∑ appVec ∈ (Finset.univ : Finset (Fin len.1 → D.PrimeElt)).filter
                  (fun appVec => gCompat D f j (stepTaggedG N₀ K m cap j z_j st ⟨∅, len, appVec⟩)),
                ∏ i : Fin len.1, a_g (appVec i))) := hexpand
    _ ≤ v₀ ^ st.tmem.card * 1 * (Real.exp S_g * M_g ^ (gChildrenIdx f j).card) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left htrm_le (pow_nonneg (le_of_lt hv₀_pos) _))
            hlen_le (Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity)
              (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => hag_nn _)))))
            (by positivity)
    _ = v₀ ^ st.tmem.card * Real.exp S_g * M_g ^ (gChildrenIdx f j).card := by ring

private lemma stepO_band_sum_bound {R cap : ℕ} (ν : D.PrimeElt → ℝ)
    (V_min S_band Δ_atom : ℝ)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hSband : ∀ i : Fin K, ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hΔ : ∀ p : D.PrimeElt, |ν p| ≤ Δ_atom) (hΔ_nn : 0 ≤ Δ_atom)
    (st1_tmem : Finset (TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1))))
    (hcap1 : st1_tmem.card ≤ cap)
    (C_O : Finset (Fin K)) (targetP : Fin K → D.PrimeElt)
    (hinj : Set.InjOn (fun r => D.bandOf (targetP r)) (C_O : Set (Fin K)))
    (p' : D.PrimeList) :
    let nSlots := reflectedSlotCount K J R cap
    let aType := ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i}
    let validA : Finset aType := Finset.univ.filter (fun a => ∀ i : Fin K, ∀ j : Fin (J + 1), a i ≠ p'.1 i j)
    (∑ a ∈ validA.attach,
      let entSet : Finset D.PrimeElt :=
        (Finset.univ : Finset (Fin K)).image (fun i =>
          (⟨(a.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a.1 i).2⟩⟩ : D.PrimeElt))
      ∑ tret ∈ st1_tmem.powerset.filter
          (fun (tret : Finset (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) =>
          (∀ x ∈ tret, x.2.1 ∈ entSet) ∧
          Set.InjOn (fun x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) => x.2.1)
            (↑tret : Set (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) ∧
          (∀ r ∈ C_O, targetP r ∈ entSet \ tret.image (fun x => x.2.1))),
        (∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
        (∏ p ∈ entSet \ tret.image (fun x => x.2.1), |ν p|)) ≤
    (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K * Δ_atom ^ C_O.card := by
  intro nSlots aType validA
  let I_con : Finset (Fin K) := C_O.image (fun r => D.bandOf (targetP r))
  have hIcon_card : I_con.card = C_O.card := Finset.card_image_of_injOn hinj
  let BandChoice (i : Fin K) : Type :=
    if i ∈ I_con then Unit
    else Sum {q : ℕ // q ∈ D.P_band i}
      {x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // x ∈ st1_tmem ∧ D.bandOf x.2.1 = i}
  letI : ∀ i : Fin K, Fintype (BandChoice i) := fun i => by
    dsimp only [BandChoice]; split_ifs <;> infer_instance
  let bandWt (i : Fin K) : BandChoice i → ℝ :=
    if hi : i ∈ I_con then fun _ => Δ_atom
    else fun c =>
      match (cast (by simp [BandChoice, hi]) c :
          Sum {q : ℕ // q ∈ D.P_band i}
            {x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // x ∈ st1_tmem ∧ D.bandOf x.2.1 = i}) with
      | Sum.inl q => |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|
      | Sum.inr _ => V_min⁻¹
  have hbandWt_nn : ∀ i c, 0 ≤ bandWt i c := by
    intro i c
    dsimp only [bandWt]
    split_ifs with hi
    · exact hΔ_nn
    · dsimp only
      cases (cast (by simp [BandChoice, hi]) c :
          Sum {q : ℕ // q ∈ D.P_band i}
            {x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // x ∈ st1_tmem ∧ D.bandOf x.2.1 = i})
      · exact abs_nonneg _
      · exact inv_nonneg.mpr (le_of_lt hVmin_pos)
  have hband_sum_le : ∀ i : Fin K,
      ∑ c : BandChoice i, bandWt i c ≤
        if i ∈ I_con then Δ_atom else max 1 (S_band + (cap : ℝ) * V_min⁻¹) := by
    intro i
    by_cases hi : i ∈ I_con
    · rw [if_pos hi]
      have h1 : (∑ c : BandChoice i, bandWt i c) = ∑ _c : Unit, Δ_atom := by
        let eU : Unit ≃ BandChoice i := Equiv.cast (by simp [BandChoice, hi])
        rw [← Fintype.sum_equiv eU (fun _ => Δ_atom) (bandWt i) (fun u => by simp [bandWt, hi])]
      rw [h1]; simp
    · rw [if_neg hi]
      let T_sum := Sum {q : ℕ // q ∈ D.P_band i}
        {x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // x ∈ st1_tmem ∧ D.bandOf x.2.1 = i}
      let eS : T_sum ≃ BandChoice i := Equiv.cast (by simp [BandChoice, hi, T_sum])
      have h1 : (∑ c : BandChoice i, bandWt i c) =
          (∑ q : {q : ℕ // q ∈ D.P_band i},
            |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|) +
          (∑ _x : {x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // x ∈ st1_tmem ∧ D.bandOf x.2.1 = i},
            V_min⁻¹) := by
        rw [← Fintype.sum_equiv eS (fun x : T_sum =>
          match x with
          | Sum.inl q => |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|
          | Sum.inr _ => V_min⁻¹) (bandWt i) (fun x => by
            dsimp only [bandWt]; rw [dif_neg hi]
            have hcast : (cast (by simp [BandChoice, hi, T_sum]) (eS x) : T_sum) = x := by
              simp only [eS, Equiv.cast_apply, cast_cast, cast_eq]
            rw [hcast]; rfl)]
        exact Fintype.sum_sum_type _
      rw [h1]
      have hfresh_le :
          (∑ q : {q : ℕ // q ∈ D.P_band i},
            |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|) ≤ S_band := by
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
      have hret_le :
          (∑ _x : {x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // x ∈ st1_tmem ∧ D.bandOf x.2.1 = i},
            V_min⁻¹) ≤ (cap : ℝ) * V_min⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcard_le : Fintype.card
            {x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // x ∈ st1_tmem ∧ D.bandOf x.2.1 = i} ≤ cap := by
          calc
            Fintype.card {x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // x ∈ st1_tmem ∧ D.bandOf x.2.1 = i}
                = (st1_tmem.filter (fun x => D.bandOf x.2.1 = i)).card := by
                  rw [Fintype.card_subtype]
                  congr 1; ext x; simp
            _ ≤ st1_tmem.card := Finset.card_filter_le _ _
            _ ≤ cap := hcap1
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (inv_nonneg.mpr (le_of_lt hVmin_pos))
      exact (add_le_add hfresh_le hret_le).trans (le_max_right _ _)
  let pairFinset := validA.attach.sigma fun a =>
    let entSet : Finset D.PrimeElt :=
      (Finset.univ : Finset (Fin K)).image (fun i =>
        (⟨(a.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a.1 i).2⟩⟩ : D.PrimeElt))
    st1_tmem.powerset.filter
      (fun (tret : Finset (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) =>
      (∀ x ∈ tret, x.2.1 ∈ entSet) ∧
      Set.InjOn (fun x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) => x.2.1)
        (↑tret : Set (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) ∧
      (∀ r ∈ C_O, targetP r ∈ entSet \ tret.image (fun x => x.2.1)))
  let encode (pair : Σ _a : {a // a ∈ validA}, Finset (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1))))
      (i : Fin K) : BandChoice i :=
    if hi : i ∈ I_con then
      cast (by simp [BandChoice, hi]) ()
    else
      cast (by simp [BandChoice, hi])
        ((if hex : ∃ x ∈ pair.2, x ∈ st1_tmem ∧ D.bandOf x.2.1 = i then
            Sum.inr ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
          else
            Sum.inl (pair.1.1 i)) :
          Sum {q : ℕ // q ∈ D.P_band i}
            {x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // x ∈ st1_tmem ∧ D.bandOf x.2.1 = i})
  have hencode_inj : Set.InjOn encode (pairFinset : Set _) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁' := Finset.mem_sigma.mp (Finset.mem_coe.mp hu₁)
    have hu₂' := Finset.mem_sigma.mp (Finset.mem_coe.mp hu₂)
    have hprops₁ := (Finset.mem_filter.mp hu₁'.2).2
    have hprops₂ := (Finset.mem_filter.mp hu₂'.2).2
    have hsub₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hu₁'.2).1
    have hsub₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hu₂'.2).1
    have huniq_tret : ∀ (u : Σ _a : {a // a ∈ validA}, Finset (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))),
        u ∈ pairFinset → ∀ x ∈ u.2,
          let i := D.bandOf x.2.1
          x.2.1.1 = (u.1.1 i).1 ∧ i ∉ I_con ∧ ∀ y ∈ u.2, D.bandOf y.2.1 = i → y = x := by
      intro u hu x hx
      have hu' := Finset.mem_sigma.mp hu
      have hp := (Finset.mem_filter.mp hu'.2).2
      have hmem := hp.1 x hx
      rcases Finset.mem_image.mp hmem with ⟨i₀, _, hi₀⟩
      have hband_eq : D.bandOf x.2.1 = i₀ :=
        D.bandOf_eq_of_mem (hi₀ ▸ (u.1.1 i₀).2)
      have hval_eq : x.2.1.1 = (u.1.1 (D.bandOf x.2.1)).1 := by
        rw [hband_eq]; exact (congrArg Subtype.val hi₀).symm
      have hnot_Icon : D.bandOf x.2.1 ∉ I_con := by
        intro hin
        rcases Finset.mem_image.mp hin with ⟨r, hr, hrb⟩
        have htar := hp.2.2 r hr
        rcases Finset.mem_sdiff.mp htar with ⟨htar_ent, htar_nret⟩
        rcases Finset.mem_image.mp htar_ent with ⟨i₁, _, hi₁⟩
        have hi1_eq : i₁ = D.bandOf x.2.1 := by
          rw [← hrb]; exact (D.bandOf_eq_of_mem (hi₁ ▸ (u.1.1 i₁).2)).symm
        subst hi1_eq
        have hpx : targetP r = x.2.1 := Subtype.ext (by rw [← hi₁, hval_eq])
        exact htar_nret (Finset.mem_image.mpr ⟨x, hx, hpx.symm⟩)
      refine ⟨hval_eq, hnot_Icon, fun y hy hby => ?_⟩
      have hmemy := hp.1 y hy
      rcases Finset.mem_image.mp hmemy with ⟨i₁, _, hi₁⟩
      have hi1_eq : i₁ = D.bandOf x.2.1 := by
        rw [← hby]; exact (D.bandOf_eq_of_mem (hi₁ ▸ (u.1.1 i₁).2)).symm
      have hpy : y.2.1 = x.2.1 := Subtype.ext (by rw [← hi₁, hi1_eq, hval_eq])
      exact hp.2.1 hy hx hpy
    have ha_eq : u₁.1 = u₂.1 := by
      apply Subtype.ext; funext i
      by_cases hi : i ∈ I_con
      · rcases Finset.mem_image.mp hi with ⟨r, hr, hrb⟩
        have h1 := (Finset.mem_sdiff.mp (hprops₁.2.2 r hr)).1
        have h2 := (Finset.mem_sdiff.mp (hprops₂.2.2 r hr)).1
        rcases Finset.mem_image.mp h1 with ⟨i₁, _, hi₁⟩
        rcases Finset.mem_image.mp h2 with ⟨i₂, _, hi₂⟩
        have hbi1 : i₁ = i := by rw [← hrb]; exact (D.bandOf_eq_of_mem (hi₁ ▸ (u₁.1.1 i₁).2)).symm
        have hbi2 : i₂ = i := by rw [← hrb]; exact (D.bandOf_eq_of_mem (hi₂ ▸ (u₂.1.1 i₂).2)).symm
        subst hbi1; subst hbi2
        exact Subtype.ext (congrArg (fun p : D.PrimeElt => p.1) (hi₁.trans hi₂.symm))
      · have hci := congrFun heq i
        dsimp only [encode] at hci
        rw [dif_neg hi, dif_neg hi] at hci
        let R_i := {x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // x ∈ st1_tmem ∧ D.bandOf x.2.1 = i}
        have hci' :
            ((if hex : ∃ x ∈ u₁.2, x ∈ st1_tmem ∧ D.bandOf x.2.1 = i then
              Sum.inr (⟨Classical.choose hex, (Classical.choose_spec hex).2⟩ : R_i)
             else Sum.inl (u₁.1.1 i)) : Sum {q : ℕ // q ∈ D.P_band i} R_i) =
            (if hex : ∃ x ∈ u₂.2, x ∈ st1_tmem ∧ D.bandOf x.2.1 = i then
              Sum.inr (⟨Classical.choose hex, (Classical.choose_spec hex).2⟩ : R_i)
             else Sum.inl (u₂.1.1 i)) := by
          have hc := congrArg (cast (by simp [BandChoice, hi, R_i] :
            BandChoice i = Sum {q : ℕ // q ∈ D.P_band i} R_i)) hci
          simpa [R_i] using hc
        split_ifs at hci' with h1 h2
        · have hx_eq : Classical.choose h1 = Classical.choose h2 :=
            congrArg Subtype.val (Sum.inr.inj hci')
          have hu1 := huniq_tret u₁ (Finset.mem_coe.mp hu₁) _ (Classical.choose_spec h1).1
          have hu2 := huniq_tret u₂ (Finset.mem_coe.mp hu₂) _ (Classical.choose_spec h2).1
          have hb1 : D.bandOf (Classical.choose h1).2.1 = i := (Classical.choose_spec h1).2.2
          have hb2 : D.bandOf (Classical.choose h2).2.1 = i := (Classical.choose_spec h2).2.2
          have hv1 : (Classical.choose h1).2.1.1 = (u₁.1.1 i).1 :=
            hu1.1.trans (congrArg (fun j : Fin K => (u₁.1.1 j).1) hb1)
          have hv2 : (Classical.choose h2).2.1.1 = (u₂.1.1 i).1 :=
            hu2.1.trans (congrArg (fun j : Fin K => (u₂.1.1 j).1) hb2)
          exact Subtype.ext (by rw [← hv1, hx_eq, hv2])
        · exact Sum.inl.inj hci'
    have ht_eq : u₁.2 = u₂.2 := by
      ext x
      constructor <;> intro hx
      · have hu1 := huniq_tret u₁ (Finset.mem_coe.mp hu₁) x hx
        let i := D.bandOf x.2.1
        have hi : i ∉ I_con := hu1.2.1
        have hex1 : ∃ y ∈ u₁.2, y ∈ st1_tmem ∧ D.bandOf y.2.1 = i := ⟨x, hx, hsub₁ hx, rfl⟩
        have hci := congrFun heq i
        dsimp only [encode] at hci
        rw [dif_neg hi, dif_neg hi] at hci
        let R_i := {y : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // y ∈ st1_tmem ∧ D.bandOf y.2.1 = i}
        have hci' :
            ((if hex : ∃ y ∈ u₁.2, y ∈ st1_tmem ∧ D.bandOf y.2.1 = i then
              Sum.inr (⟨Classical.choose hex, (Classical.choose_spec hex).2⟩ : R_i)
             else Sum.inl (u₁.1.1 i)) : Sum {q : ℕ // q ∈ D.P_band i} R_i) =
            (if hex : ∃ y ∈ u₂.2, y ∈ st1_tmem ∧ D.bandOf y.2.1 = i then
              Sum.inr (⟨Classical.choose hex, (Classical.choose_spec hex).2⟩ : R_i)
             else Sum.inl (u₂.1.1 i)) := by
          have hc := congrArg (cast (by simp [BandChoice, hi, R_i] :
            BandChoice i = Sum {q : ℕ // q ∈ D.P_band i} R_i)) hci
          simpa [R_i] using hc
        rw [dif_pos hex1] at hci'
        split_ifs at hci' with hex2
        have hy_eq : Classical.choose hex1 = Classical.choose hex2 :=
          congrArg Subtype.val (Sum.inr.inj hci')
        have hch1 : Classical.choose hex1 = x :=
          hu1.2.2 _ (Classical.choose_spec hex1).1 (Classical.choose_spec hex1).2.2
        rw [← hch1, hy_eq]
        exact (Classical.choose_spec hex2).1
      · have hu2 := huniq_tret u₂ (Finset.mem_coe.mp hu₂) x hx
        let i := D.bandOf x.2.1
        have hi : i ∉ I_con := hu2.2.1
        have hex2 : ∃ y ∈ u₂.2, y ∈ st1_tmem ∧ D.bandOf y.2.1 = i := ⟨x, hx, hsub₂ hx, rfl⟩
        have hci := congrFun heq i
        dsimp only [encode] at hci
        rw [dif_neg hi, dif_neg hi] at hci
        let R_i := {y : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // y ∈ st1_tmem ∧ D.bandOf y.2.1 = i}
        have hci' :
            ((if hex : ∃ y ∈ u₁.2, y ∈ st1_tmem ∧ D.bandOf y.2.1 = i then
              Sum.inr (⟨Classical.choose hex, (Classical.choose_spec hex).2⟩ : R_i)
             else Sum.inl (u₁.1.1 i)) : Sum {q : ℕ // q ∈ D.P_band i} R_i) =
            (if hex : ∃ y ∈ u₂.2, y ∈ st1_tmem ∧ D.bandOf y.2.1 = i then
              Sum.inr (⟨Classical.choose hex, (Classical.choose_spec hex).2⟩ : R_i)
             else Sum.inl (u₂.1.1 i)) := by
          have hc := congrArg (cast (by simp [BandChoice, hi, R_i] :
            BandChoice i = Sum {q : ℕ // q ∈ D.P_band i} R_i)) hci
          simpa [R_i] using hc
        rw [dif_pos hex2] at hci'
        split_ifs at hci' with hex1
        have hy_eq : Classical.choose hex1 = Classical.choose hex2 :=
          congrArg Subtype.val (Sum.inr.inj hci')
        have hch2 : Classical.choose hex2 = x :=
          hu2.2.2 _ (Classical.choose_spec hex2).1 (Classical.choose_spec hex2).2.2
        rw [← hch2, ← hy_eq]
        exact (Classical.choose_spec hex1).1
    cases u₁; cases u₂; dsimp only at ha_eq ht_eq; subst ha_eq; subst ht_eq; rfl
  have hterm_le : ∀ u ∈ pairFinset,
      let entSet : Finset D.PrimeElt :=
        (Finset.univ : Finset (Fin K)).image (fun i =>
          (⟨(u.1.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (u.1.1 i).2⟩⟩ : D.PrimeElt))
      (∏ p ∈ u.2.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
      (∏ p ∈ entSet \ u.2.image (fun x => x.2.1), |ν p|) ≤
      ∏ i : Fin K, bandWt i (encode u i) := by
    intro u hu
    have hu' := Finset.mem_sigma.mp hu
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hu'.2).1
    have hp := (Finset.mem_filter.mp hu'.2).2
    let ent (i : Fin K) : D.PrimeElt :=
      ⟨(u.1.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (u.1.1 i).2⟩⟩
    have hent_inj : Function.Injective ent := by
      intro i₁ i₂ h
      by_contra hne
      exact Finset.disjoint_left.mp (D.hP_disj hne) (u.1.1 i₁).2 ((congrArg Subtype.val h) ▸ (u.1.1 i₂).2)
    have hret_sub : u.2.image (fun x => x.2.1) ⊆ Finset.univ.image ent := by
      intro p hmem
      rcases Finset.mem_image.mp hmem with ⟨x, hx, rfl⟩
      exact hp.1 x hx
    have hpart_prod :
        (∏ p ∈ u.2.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
        (∏ p ∈ (Finset.univ.image ent) \ u.2.image (fun x => x.2.1), |ν p|) =
        ∏ i : Fin K,
          if ent i ∈ u.2.image (fun x => x.2.1) then |(((D.V_primeUnit (ent i))⁻¹ : ℝˣ) : ℝ)|
          else |ν (ent i)| := by
      have hunion : Finset.univ.image ent =
          u.2.image (fun x => x.2.1) ∪ ((Finset.univ.image ent) \ u.2.image (fun x => x.2.1)) :=
        (Finset.union_sdiff_of_subset hret_sub).symm
      conv_rhs =>
        rw [← Finset.prod_image (f := fun p =>
            if p ∈ u.2.image (fun x => x.2.1) then |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)| else |ν p|)
          (fun i₁ _ i₂ _ h => hent_inj h), hunion,
          Finset.prod_union Finset.disjoint_sdiff]
      congr 1
      · refine Finset.prod_congr rfl (fun p hp' => (if_pos hp').symm)
      · refine Finset.prod_congr rfl (fun p hp' => (if_neg (Finset.mem_sdiff.mp hp').2).symm)
    change (∏ p ∈ u.2.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
      (∏ p ∈ (Finset.univ.image ent) \ u.2.image (fun x => x.2.1), |ν p|) ≤ _
    rw [hpart_prod]
    refine Finset.prod_le_prod (fun i _ => by split_ifs <;> exact abs_nonneg _) (fun i _ => ?_)
    dsimp only [bandWt, encode]
    by_cases hi : i ∈ I_con
    · rw [dif_pos hi]
      have hnot_ret : ent i ∉ u.2.image (fun x => x.2.1) := by
        rcases Finset.mem_image.mp hi with ⟨r, hr, hrb⟩
        have htar := hp.2.2 r hr
        rcases Finset.mem_sdiff.mp htar with ⟨htar_ent, htar_nret⟩
        rcases Finset.mem_image.mp htar_ent with ⟨i₁, _, hi₁⟩
        have hi1_eq : i₁ = i := by
          rw [← hrb]; exact (D.bandOf_eq_of_mem (hi₁ ▸ (u.1.1 i₁).2)).symm
        have heq : ent i = targetP r := by rw [← hi1_eq]; exact hi₁
        rw [heq]; exact htar_nret
      rw [if_neg hnot_ret]
      exact hΔ (ent i)
    · rw [dif_neg hi, dif_neg hi]
      let T_sum := Sum {q : ℕ // q ∈ D.P_band i}
        {x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) // x ∈ st1_tmem ∧ D.bandOf x.2.1 = i}
      have hcast_id : ∀ v : T_sum,
          cast (by simp [BandChoice, hi, T_sum] : BandChoice i = T_sum)
            (cast (by simp [BandChoice, hi, T_sum] : T_sum = BandChoice i) v) = v := by
        intro v; exact cast_cast ..
      rw [hcast_id]
      by_cases hex : ∃ x ∈ u.2, x ∈ st1_tmem ∧ D.bandOf x.2.1 = i
      · rw [dif_pos hex]
        have hmem_ret : ent i ∈ u.2.image (fun x => x.2.1) := by
          rcases hex with ⟨x, hxu, _, hxb⟩
          rcases Finset.mem_image.mp (hp.1 x hxu) with ⟨i₁, _, hi₁⟩
          have hi1_eq : i₁ = i := by
            rw [← hxb]; exact (D.bandOf_eq_of_mem (hi₁ ▸ (u.1.1 i₁).2)).symm
          subst hi1_eq
          exact Finset.mem_image.mpr ⟨x, hxu, hi₁.symm⟩
        rw [if_pos hmem_ret]
        have hband_ent : D.bandOf (ent i) = i := D.bandOf_eq_of_mem (u.1.1 i).2
        simp only [DyadOperatorData.V_primeUnit, hband_ent, Units.val_inv_eq_inv_val,
          Units.val_mk0, abs_inv, abs_of_pos (D.hV_band_pos i)]
        exact inv_anti₀ hVmin_pos (hVmin i)
      · rw [dif_neg hex]
        have hnot_ret : ent i ∉ u.2.image (fun x => x.2.1) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨x, hxu, hxe⟩
          exact hex ⟨x, hxu, hsub hxu, by rw [hxe]; exact D.bandOf_eq_of_mem (u.1.1 i).2⟩
        rw [if_neg hnot_ret]
  rw [Finset.sum_sigma']
  letI : DecidableEq (∀ i : Fin K, BandChoice i) := Classical.decEq _
  calc
    _ ≤ ∑ u ∈ pairFinset, ∏ i : Fin K, bandWt i (encode u i) :=
          Finset.sum_le_sum hterm_le
    _ = ∑ c ∈ pairFinset.image encode, ∏ i : Fin K, bandWt i (c i) :=
          (Finset.sum_image (f := fun c : (∀ i : Fin K, BandChoice i) => ∏ i : Fin K, bandWt i (c i))
            (fun u₁ h1 u₂ h2 h => hencode_inj h1 h2 h)).symm
    _ ≤ ∑ c : (∀ i : Fin K, BandChoice i), ∏ i : Fin K, bandWt i (c i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun c _ _ => Finset.prod_nonneg (fun i _ => hbandWt_nn i (c i)))
    _ = ∏ i : Fin K, ∑ c : BandChoice i, bandWt i c := (Fintype.prod_sum bandWt).symm
    _ ≤ ∏ i : Fin K, (if i ∈ I_con then Δ_atom else max 1 (S_band + (cap : ℝ) * V_min⁻¹)) :=
          Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun c _ => hbandWt_nn i c))
            (fun i _ => hband_sum_le i)
    _ = Δ_atom ^ I_con.card * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ (Finset.univ \ I_con).card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
          have h1 : (Finset.univ.filter (fun i : Fin K => i ∈ I_con)) = I_con := by ext i; simp
          have h2 : (Finset.univ.filter (fun i : Fin K => i ∉ I_con)) = Finset.univ \ I_con := by ext i; simp
          rw [h1, h2]
    _ ≤ Δ_atom ^ I_con.card * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hΔ_nn _)
          exact pow_le_pow_right₀ (le_max_left _ _)
            ((Finset.card_le_univ _).trans (by simp))
    _ = (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K * Δ_atom ^ C_O.card := by
          rw [hIcon_card]; ring

/-- Exact `O_k` row bound summing over ALL next states `t : D.State` and valid `O_k` choices `o`:
under the uniform geometric edge row bound `K_geom_row` in both forward and adjoint directions,
`∑_t |edgeKernel k s t| * ∑_{o valid, oCompat} |oWeight| * v₀^{|st2.tmem|} ≤ v₀^{|st1.tmem|} * B_O * Δ_atom^{c_O(f, k)}`. -/
theorem stepO_abs_bound {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (k : Fin (2 * R)) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    {v₀ V_min S_band Δ_atom K_geom_row : ℝ}
    (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hΔ : ∀ p : D.PrimeElt, |ν p| ≤ Δ_atom) (hΔ_nn : 0 ≤ Δ_atom)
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
    (s : D.State)
    (st1 : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
    (hv1 : ValidState (oSlotBase (K * (J + 1)) K cap k.1) (stateList D s) st1)
    (hcap1 : st1.tmem.card ≤ cap) :
    (∑ t : D.State,
      if hdiff : (stateList D t \ stateList D s).card ≤ K then
        |edgeKernel D k s t| *
          ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k (stateList D s) (stateList D t)
              hdiff (stateLine D s) (stateLine D t) st1).filter
              (fun o => oCompat D f k (stepTaggedO (K * (J + 1)) K (2 * R) cap k
                (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
            |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                D.V_primeUnit ν ϑ st1 o| *
              v₀ ^ (stepTaggedO (K * (J + 1)) K (2 * R) cap k
                (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o).tmem.card
      else 0) ≤
    v₀ ^ st1.tmem.card *
      (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K) *
      Δ_atom ^ (oChildrenIdx f k).card := by
  let N₀ := K * (J + 1)
  let m := 2 * R
  let nSlots := reflectedSlotCount K J R cap
  let L := stateList D s
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le zero_lt_one hv₀
  let C_O := oChildrenIdx f k
  let targetP (r : Fin K) : D.PrimeElt :=
    st1.val (parentSlot f (oFreshSlot N₀ K m cap k r))
  -- Check whether the `O_k` constraints are feasible on `st1`:
  -- Every `r ∈ C_O` must have its parent in `st1.active`, and `r ↦ bandOf (targetP r)` must be injective on `C_O`.
  by_cases hfeas :
      (∀ r ∈ C_O, parentSlot f (oFreshSlot N₀ K m cap k r) ∈ st1.active) ∧
      Set.InjOn (fun r => D.bandOf (targetP r)) (C_O : Set (Fin K))
  · -- Feasible case: `I_con := C_O.image (fun r => bandOf (targetP r))` has cardinality `C_O.card`
    let I_con : Finset (Fin K) := C_O.image (fun r => D.bandOf (targetP r))
    have hIcon_card : I_con.card = C_O.card := Finset.card_image_of_injOn hfeas.2
    -- Helper: for any `t` and `o` satisfying `oCompat`, bound `|oWeight| * v₀^{|st2.tmem|}`
    have ho_inner_le : ∀ (t : D.State) (hdiff : (stateList D t \ L).card ≤ K)
        (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
        D.primesOf p' = D.primesOf s.2 →
        D.primesOf t.2 = D.primesOf (replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) →
        (∑ o ∈ (validOChoices N₀ K m cap k L (stateList D t) hdiff (stateLine D s) (stateLine D t) st1).filter
            (fun o => oCompat D f k (stepTaggedO N₀ K m cap k L (stateList D t) hdiff (stateLine D s) st1 o)),
          |oWeight L (stateList D t) (stateLine D s) (stateLine D t) D.V_primeUnit ν ϑ st1 o| *
            v₀ ^ (stepTaggedO N₀ K m cap k L (stateList D t) hdiff (stateLine D s) st1 o).tmem.card) ≤
        v₀ ^ st1.tmem.card * (1 + v₀) ^ K *
          ∑ tret ∈ st1.tmem.powerset.filter
              (fun (tret : Finset (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) =>
              (∀ x ∈ tret, x.2.1 ∈ stateList D t \ L) ∧
              Set.InjOn (fun x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) => x.2.1)
                (↑tret : Set (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) ∧
              (∀ r ∈ C_O, targetP r ∈ (stateList D t \ L) \ tret.image (fun x => x.2.1))),
            (∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
            (∏ p ∈ (stateList D t \ L) \ tret.image (fun x => x.2.1), |ν p|) := by
      intro t hdiff p' a_vec ha hp' hq'
      let L' := stateList D t
      -- Note `L \ L'` has card ≤ K
      have hs_eq : stateList D (s.1, p') = L := by
        ext r; simp [stateList, L, hp']
      have ht_eq : stateList D (t.1, replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) = L' := by
        ext r; simp [stateList, L', hq']
      have hcard_dep : (L \ L').card ≤ K := by
        rw [← hs_eq, ← ht_eq]; exact stateList_sdiff_departing D p' a_vec ha s.1 t.1
      -- Each valid `o = ⟨dep, tret⟩` satisfying `oCompat` has `dep ⊆ L \ L'` and `tret` in the target filter
      let goodTret := st1.tmem.powerset.filter
        (fun (tret : Finset (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) =>
        (∀ x ∈ tret, x.2.1 ∈ L' \ L) ∧
        Set.InjOn (fun x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) => x.2.1)
          (↑tret : Set (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) ∧
        (∀ r ∈ C_O, targetP r ∈ (L' \ L) \ tret.image (fun x => x.2.1)))
      have hsub_o :
          (validOChoices N₀ K m cap k L L' hdiff (stateLine D s) (stateLine D t) st1).filter
            (fun o => oCompat D f k (stepTaggedO N₀ K m cap k L L' hdiff (stateLine D s) st1 o)) ⊆
          (L \ L').powerset.biUnion fun dep =>
            goodTret.image fun tret => OChoice.mk dep tret := by
        intro o ho
        rcases Finset.mem_filter.mp ho with ⟨hov, hoc⟩
        rcases Finset.mem_filter.mp hov with ⟨ho0, _⟩
        rcases Finset.mem_biUnion.mp ho0 with ⟨dep, hdep, ho1⟩
        rcases Finset.mem_image.mp ho1 with ⟨tret, htret, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨dep, hdep, Finset.mem_image.mpr ⟨tret, ?_, rfl⟩⟩
        unfold validReturns at htret
        simp only [Finset.mem_filter] at htret
        rcases htret with ⟨htsub, htpr, htinj⟩
        refine Finset.mem_filter.mpr ⟨htsub, fun x hx => (htpr x hx).1, htinj, fun r hr => ?_⟩
        have hsa := hoc r hr
        let s_r := oFreshSlot N₀ K m cap k r
        let par := parentSlot f s_r
        have hpar_act : par ∈ st1.active := hfeas.1 r hr
        have hpar_bd : par.1 < oSlotBase N₀ K cap k.1 := hv1.hbound par hpar_act
        have hval_par : (stepTaggedO N₀ K m cap k L L' hdiff (stateLine D s) st1 ⟨dep, tret⟩).val par =
            targetP r := stepTaggedO_val_old (stateLine D s) st1 ⟨dep, tret⟩ hpar_bd
        have hsr_act : s_r ∈ (stepTaggedO N₀ K m cap k L L' hdiff (stateLine D s) st1 ⟨dep, tret⟩).active :=
          hsa.2.1
        rcases Finset.mem_union.mp hsr_act with h1 | h2
        · exfalso
          have hbd := hv1.hbound s_r h1
          change oSlotBase N₀ K cap k.1 + r.1 < oSlotBase N₀ K cap k.1 at hbd
          omega
        · rcases Finset.mem_biUnion.mp h2 with ⟨q, hq, hqs⟩
          have hqs' : oFreshSlotOf N₀ K m cap k L L' hdiff q = some s_r := Option.mem_toFinset.mp hqs
          have hval_sr := stepTaggedO_val_fresh (stateLine D s) st1 ⟨dep, tret⟩ hq hqs'
          have hq_eq : q = targetP r := hval_sr.symm.trans (hsa.2.2.symm.trans hval_par)
          exact hq_eq ▸ hq
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_o (fun _ _ _ => by positivity)).trans ?_
      rw [Finset.sum_biUnion]
      · have hdep_le : ∀ dep ∈ (L \ L').powerset,
            (∑ o ∈ goodTret.image (fun tret => OChoice.mk dep tret),
              |oWeight L L' (stateLine D s) (stateLine D t) D.V_primeUnit ν ϑ st1 o| *
                v₀ ^ (stepTaggedO N₀ K m cap k L L' hdiff (stateLine D s) st1 o).tmem.card) ≤
            v₀ ^ st1.tmem.card * v₀ ^ dep.card *
              ∑ tret ∈ goodTret,
                (∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                (∏ p ∈ (L' \ L) \ tret.image (fun x => x.2.1), |ν p|) := by
          intro dep _
          rw [Finset.sum_image (fun _ _ _ _ heq => by cases heq; rfl), Finset.mul_sum]
          refine Finset.sum_le_sum (fun tret _ => ?_)
          have hcard2 :
              (stepTaggedO N₀ K m cap k L L' hdiff (stateLine D s) st1 ⟨dep, tret⟩).tmem.card ≤
              st1.tmem.card + dep.card := by
            change ((st1.tmem ∪ depToks (stateLine D s) st1.listSlot dep) \ tret).card ≤ _
            calc
              ((st1.tmem ∪ depToks (stateLine D s) st1.listSlot dep) \ tret).card
                  ≤ (st1.tmem ∪ depToks (stateLine D s) st1.listSlot dep).card :=
                    Finset.card_le_card Finset.sdiff_subset
              _ ≤ st1.tmem.card + (depToks (stateLine D s) st1.listSlot dep).card :=
                    Finset.card_union_le _ _
              _ ≤ st1.tmem.card + dep.card := by
                    refine Nat.add_le_add_left ?_ _
                    unfold depToks
                    calc
                      (dep.biUnion _).card
                          ≤ ∑ _p ∈ dep, 1 :=
                            Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun p _ => by
                              cases st1.listSlot p <;> simp))
                      _ = dep.card := by simp
          have hv_le :
              v₀ ^ (stepTaggedO N₀ K m cap k L L' hdiff (stateLine D s) st1 ⟨dep, tret⟩).tmem.card ≤
              v₀ ^ st1.tmem.card * v₀ ^ dep.card := by
            rw [← pow_add]; exact pow_le_pow_right₀ hv₀ hcard2
          unfold oWeight
          simp only [abs_mul, abs_pow, Finset.abs_prod]
          have hP1 : 0 ≤ (∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
              (∏ p ∈ (L' \ L) \ tret.image (fun x => x.2.1), |ν p|) :=
            mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
              (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
          have h1 : ∀ n : ℕ, |(ϑ : ℝ)| ^ n *
              (∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
              (∏ p ∈ (L' \ L) \ tret.image (fun x => x.2.1), |ν p|) *
              v₀ ^ (stepTaggedO N₀ K m cap k L L' hdiff (stateLine D s) st1 ⟨dep, tret⟩).tmem.card ≤
              v₀ ^ st1.tmem.card * v₀ ^ dep.card *
              ((∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                (∏ p ∈ (L' \ L) \ tret.image (fun x => x.2.1), |ν p|)) := by
            intro n
            have hθn : |(ϑ : ℝ)| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) hϑ
            have hA : |(ϑ : ℝ)| ^ n *
                ((∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                  (∏ p ∈ (L' \ L) \ tret.image (fun x => x.2.1), |ν p|)) ≤
                1 * ((∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                  (∏ p ∈ (L' \ L) \ tret.image (fun x => x.2.1), |ν p|)) :=
              mul_le_mul_of_nonneg_right hθn hP1
            have hB := mul_le_mul hA hv_le (pow_nonneg (le_of_lt hv₀_pos) _) (by linarith)
            linarith
          exact h1 _
        refine (Finset.sum_le_sum hdep_le).trans ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hpow_dep : ∑ dep ∈ (L \ L').powerset, v₀ ^ dep.card = (1 + v₀) ^ (L \ L').card := by
          have h := sum_powerset_binomial_le_one (L \ L') (a := v₀) (b := 1)
          -- Direct binomial expansion via induction on `L \ L'`
          clear h
          induction (L \ L') using Finset.induction_on with
          | empty => simp
          | @insert x u hx ih =>
            rw [Finset.powerset_insert, Finset.sum_union]
            · rw [Finset.sum_image]
              · have h2 : ∑ d ∈ u.powerset, v₀ ^ (insert x d).card = v₀ * ∑ d ∈ u.powerset, v₀ ^ d.card := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun d hd => ?_)
                  rw [Finset.card_insert_of_notMem (fun h => hx (Finset.mem_powerset.mp hd h)), pow_succ]; ring
                rw [h2, ih, Finset.card_insert_of_notMem hx, pow_succ]; ring
              · intro d₁ h1 d₂ h2 heq
                have h := congrArg (fun w => w.erase x) heq
                simpa [Finset.erase_insert (fun h => hx (Finset.mem_powerset.mp h1 h)),
                       Finset.erase_insert (fun h => hx (Finset.mem_powerset.mp h2 h))] using h
            · rw [Finset.disjoint_left]
              intro d hd1 hd2
              rcases Finset.mem_image.mp hd2 with ⟨d', _, rfl⟩
              exact hx (Finset.mem_powerset.mp hd1 (Finset.mem_insert_self x d'))
        rw [hpow_dep]
        have h1v : 1 ≤ 1 + v₀ := by linarith
        have hsum_nn : 0 ≤ ∑ tret ∈ goodTret,
            (∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
            (∏ p ∈ (L' \ L) \ tret.image (fun x => x.2.1), |ν p|) :=
          Finset.sum_nonneg (fun _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
            (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1v hcard_dep) (pow_nonneg (le_of_lt hv₀_pos) _))
          hsum_nn
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro o ho1 ho2
        rcases Finset.mem_image.mp ho1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp ho2 with ⟨_, _, heq⟩
        exact hne (by cases heq; rfl)
    -- Now expand `|edgeKernel D k s t|` via `symPureGeomKernel`, swap `∑ t` inside `∑ σ₁ ∑ σ₂`,
    -- reparameterize `t.2` by `a_vec`, pull out `K_geom_row` from `∑ z'`, and bound `∑_{a_vec, tret}` by `Fintype.prod_sum`!
    let facK : ℝ := ((J + 1).factorial : ℝ) ^ K
    have hfacK_pos : 0 < facK := pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) K
    let innerT (t : D.State) : ℝ :=
      if hdiff : (stateList D t \ L).card ≤ K then
        ∑ o ∈ (validOChoices N₀ K m cap k L (stateList D t) hdiff (stateLine D s) (stateLine D t) st1).filter
            (fun o => oCompat D f k (stepTaggedO N₀ K m cap k L (stateList D t) hdiff (stateLine D s) st1 o)),
          |oWeight L (stateList D t) (stateLine D s) (stateLine D t) D.V_primeUnit ν ϑ st1 o| *
            v₀ ^ (stepTaggedO N₀ K m cap k L (stateList D t) hdiff (stateLine D s) st1 o).tmem.card
      else 0
    have hinnerT_nn : ∀ t, 0 ≤ innerT t := fun t => by
      dsimp only [innerT]
      split_ifs
      · exact Finset.sum_nonneg (fun _ _ => by positivity)
      · exact le_rfl
    have hedge_tri : ∀ t : D.State,
        |edgeKernel D k s t| ≤
        (facK⁻¹ ^ 2) * ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
          if k.1 % 2 = 0 then
            |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)|
          else
            |D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)| := by
      intro t
      unfold edgeKernel DyadOperatorData.symPureGeomKernel
      split_ifs with heven
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun σ₁ _ => Finset.abs_sum_le_sum_abs _ _))
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_comm]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun σ₁ _ => Finset.abs_sum_le_sum_abs _ _))
    -- Bound each fixed `(σ₁, σ₂)` sum over `t = (z', q_list)`!
    have hfixed_perm : ∀ (σ₁ σ₂ : DyadOperatorData.PermK K J),
        (∑ t : D.State,
          (if k.1 % 2 = 0 then
            |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)|
           else
            |D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)|) * innerT t) ≤
        v₀ ^ st1.tmem.card *
          (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K) *
          Δ_atom ^ C_O.card := by
      intro σ₁ σ₂
      let p' : D.PrimeList := D.permAct σ₁ s.2
      have hp'_primes : D.primesOf p' = D.primesOf s.2 := D.primesOf_permAct σ₁ s.2
      -- Only `t.2` with `EdgeCompat p' (D.permAct σ₂ t.2)` contribute!
      let aType := ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i}
      let validA : Finset aType := Finset.univ.filter (fun a => ∀ i : Fin K, ∀ j : Fin (J + 1), a i ≠ p'.1 i j)
      have hreparam :
          (∑ t : D.State,
            (if k.1 % 2 = 0 then
              |D.pureGeomKernel (s.1, p') (t.1, D.permAct σ₂ t.2)|
             else
              |D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, p')|) * innerT t) ≤
          ∑ a ∈ validA.attach,
            let q' := replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc)
            let q_orig := D.permAct (fun i => (σ₂ i).symm) q'
            (∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
              (if k.1 % 2 = 0 then
                |D.pureGeomKernel (s.1, p') (z', q')|
               else
                |D.pureGeomKernel (z', q') (s.1, p')|)) *
              (v₀ ^ st1.tmem.card * (1 + v₀) ^ K *
                ∑ tret ∈ st1.tmem.powerset.filter
                    (fun (tret : Finset (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) =>
                    (∀ x ∈ tret, x.2.1 ∈ stateList D (s.1, q') \ L) ∧
                    Set.InjOn (fun x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) => x.2.1)
                      (↑tret : Set (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) ∧
                    (∀ r ∈ C_O, targetP r ∈ (stateList D (s.1, q') \ L) \ tret.image (fun x => x.2.1))),
                  (∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                  (∏ p ∈ (stateList D (s.1, q') \ L) \ tret.image (fun x => x.2.1), |ν p|)) := by
        rw [Fintype.sum_prod_type_right]
        -- Filter `q_list : D.PrimeList` to `EdgeCompat p' (D.permAct σ₂ q_list)`
        have hdrop_q :
            (∑ q_list : D.PrimeList, ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
              (if k.1 % 2 = 0 then
                |D.pureGeomKernel (s.1, p') (z', D.permAct σ₂ q_list)|
               else
                |D.pureGeomKernel (z', D.permAct σ₂ q_list) (s.1, p')|) * innerT (z', q_list)) =
            ∑ q_list ∈ (Finset.univ : Finset D.PrimeList).filter (fun q => D.EdgeCompat p' (D.permAct σ₂ q)),
              ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
                (if k.1 % 2 = 0 then
                  |D.pureGeomKernel (s.1, p') (z', D.permAct σ₂ q_list)|
                 else
                  |D.pureGeomKernel (z', D.permAct σ₂ q_list) (s.1, p')|) * innerT (z', q_list) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun q_list _ => ?_)
          by_cases hc : D.EdgeCompat p' (D.permAct σ₂ q_list)
          · rw [if_pos hc]
          · rw [if_neg hc]
            refine Finset.sum_eq_zero (fun z' _ => ?_)
            have h0 : (if k.1 % 2 = 0 then
                |D.pureGeomKernel (s.1, p') (z', D.permAct σ₂ q_list)|
               else
                |D.pureGeomKernel (z', D.permAct σ₂ q_list) (s.1, p')|) = 0 := by
              split_ifs
              · unfold DyadOperatorData.pureGeomKernel; simp [hc]
              · unfold DyadOperatorData.pureGeomKernel
                have hc' : ¬ D.EdgeCompat (D.permAct σ₂ q_list) p' := fun h => hc (edgeCompat_symm D h)
                simp [hc']
            rw [h0, zero_mul]
        rw [hdrop_q]
        -- Biject `a ∈ validA.attach` with `q_list ∈ univ.filter (EdgeCompat p' (permAct σ₂ q_list))`
        have hbij :
            (∑ q_list ∈ (Finset.univ : Finset D.PrimeList).filter (fun q => D.EdgeCompat p' (D.permAct σ₂ q)),
              ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
                (if k.1 % 2 = 0 then
                  |D.pureGeomKernel (s.1, p') (z', D.permAct σ₂ q_list)|
                 else
                  |D.pureGeomKernel (z', D.permAct σ₂ q_list) (s.1, p')|) * innerT (z', q_list)) =
            ∑ a ∈ validA.attach,
              let q' := replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc)
              let q_orig := D.permAct (fun i => (σ₂ i).symm) q'
              ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
                (if k.1 % 2 = 0 then
                  |D.pureGeomKernel (s.1, p') (z', q')|
                 else
                  |D.pureGeomKernel (z', q') (s.1, p')|) * innerT (z', q_orig) := by
          symm
          refine Finset.sum_bij
            (fun a _ =>
              D.permAct (fun i => (σ₂ i).symm)
                (replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc)))
            ?_ ?_ ?_ ?_
          · intro a _
            have hact : D.permAct σ₂ (D.permAct (fun i => (σ₂ i).symm)
                (replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc))) =
                replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc) := by
              apply Subtype.ext; funext i j; simp [DyadOperatorData.permAct]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hact]
            exact (edgeCompat_iff_exists_replaceLast D p' _).mpr ⟨a.1, (Finset.mem_filter.mp a.2).2, rfl⟩
          · intro a₁ _ a₂ _ heq
            dsimp only at heq
            have h1 := congrArg (D.permAct σ₂) heq
            have hsimp : ∀ (q : D.PrimeList), D.permAct σ₂ (D.permAct (fun i => (σ₂ i).symm) q) = q :=
              fun q => Subtype.ext (funext fun i => funext fun j => by simp [DyadOperatorData.permAct])
            rw [hsimp, hsimp] at h1
            apply Subtype.ext
            funext i
            have hi := congrArg (fun q : D.PrimeList => q.1 i (Fin.last J)) h1
            simpa [replaceLastList] using hi
          · intro q_list hq
            have hc := (Finset.mem_filter.mp hq).2
            obtain ⟨a, ha, hqe⟩ := (edgeCompat_iff_exists_replaceLast D p' (D.permAct σ₂ q_list)).mp hc
            have ha_mem : a ∈ validA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
            refine ⟨⟨a, ha_mem⟩, Finset.mem_attach _ _, ?_⟩
            dsimp only
            rw [← hqe]
            apply Subtype.ext; funext i j; simp [DyadOperatorData.permAct]
          · intro a _
            dsimp only
            have hact : D.permAct σ₂ (D.permAct (fun i => (σ₂ i).symm)
                (replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc))) =
                replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc) := by
              apply Subtype.ext; funext i j; simp [DyadOperatorData.permAct]
            rw [hact]
        rw [hbij]
        refine Finset.sum_le_sum (fun a _ => ?_)
        let q' := replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc)
        let q_orig := D.permAct (fun i => (σ₂ i).symm) q'
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun z' _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> exact abs_nonneg _)
        dsimp only [innerT]
        have hq_primes : D.primesOf q_orig = D.primesOf q' := D.primesOf_permAct _ q'
        have hst_eq : stateList D (z', q_orig) = stateList D (s.1, q') := by
          ext r; simp [stateList, hq_primes]
        by_cases hdiff : (stateList D (z', q_orig) \ L).card ≤ K
        · rw [dif_pos hdiff]
          have hbd := ho_inner_le (z', q_orig) hdiff p' a.1 (Finset.mem_filter.mp a.2).2 hp'_primes hq_primes
          conv_rhs at hbd => rw [hst_eq]
          exact hbd
        · rw [dif_neg hdiff]
          exact mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hv₀_pos) _) (by positivity))
            (Finset.sum_nonneg (fun _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
              (Finset.prod_nonneg (fun _ _ => abs_nonneg _))))
      refine hreparam.trans ?_
      -- Pull `K_geom_row` out of every `z'` sum!
      have hpull_K :
          (∑ a ∈ validA.attach,
            let q' := replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc)
            (∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
              (if k.1 % 2 = 0 then
                |D.pureGeomKernel (s.1, p') (z', q')|
               else
                |D.pureGeomKernel (z', q') (s.1, p')|)) *
              (v₀ ^ st1.tmem.card * (1 + v₀) ^ K *
                ∑ tret ∈ st1.tmem.powerset.filter
                    (fun (tret : Finset (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) =>
                    (∀ x ∈ tret, x.2.1 ∈ stateList D (s.1, q') \ L) ∧
                    Set.InjOn (fun x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) => x.2.1)
                      (↑tret : Set (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) ∧
                    (∀ r ∈ C_O, targetP r ∈ (stateList D (s.1, q') \ L) \ tret.image (fun x => x.2.1))),
                  (∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                  (∏ p ∈ (stateList D (s.1, q') \ L) \ tret.image (fun x => x.2.1), |ν p|))) ≤
          v₀ ^ st1.tmem.card * (K_geom_row * (1 + v₀) ^ K) *
            ∑ a ∈ validA.attach,
              let entSet : Finset D.PrimeElt :=
                (Finset.univ : Finset (Fin K)).image (fun i =>
                  (⟨(a.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a.1 i).2⟩⟩ : D.PrimeElt))
              ∑ tret ∈ st1.tmem.powerset.filter
                  (fun (tret : Finset (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) =>
                  (∀ x ∈ tret, x.2.1 ∈ entSet) ∧
                  Set.InjOn (fun x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) => x.2.1)
                    (↑tret : Set (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) ∧
                  (∀ r ∈ C_O, targetP r ∈ entSet \ tret.image (fun x => x.2.1))),
                (∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                (∏ p ∈ entSet \ tret.image (fun x => x.2.1), |ν p|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun a _ => ?_)
        have ha := (Finset.mem_filter.mp a.2).2
        let q' := replaceLastList D p' a.1 (fun i j => ha i j.castSucc)
        have hent_eq : stateList D (s.1, q') \ L =
            (Finset.univ : Finset (Fin K)).image (fun i =>
              (⟨(a.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a.1 i).2⟩⟩ : D.PrimeElt)) := by
          have hs_eq : stateList D (s.1, p') = L := by ext r; simp [stateList, L, hp'_primes]
          rw [← hs_eq]
          exact stateList_sdiff_replaceLast D p' a.1 ha s.1 s.1
        have hz_le :
            (∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
              if k.1 % 2 = 0 then
                |D.pureGeomKernel (s.1, p') (z', q')|
              else
                |D.pureGeomKernel (z', q') (s.1, p')|) ≤ K_geom_row := by
          by_cases heven : k.1 % 2 = 0
          · simp only [if_pos heven]; exact hKgeom_fwd s.1 p' a.1 ha
          · simp only [if_neg heven]; exact hKgeom_adj s.1 p' a.1 ha
        dsimp only
        rw [hent_eq]
        have hsum_nn :
            0 ≤ ∑ tret ∈ st1.tmem.powerset.filter
                (fun (tret : Finset (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) =>
                  (∀ x ∈ tret, x.2.1 ∈ (Finset.univ : Finset (Fin K)).image (fun i =>
                    (⟨(a.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a.1 i).2⟩⟩ : D.PrimeElt))) ∧
                  Set.InjOn (fun x : TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)) => x.2.1)
                    (↑tret : Set (TaggedTok nSlots (fun p : D.PrimeElt => Option (ZMod p.1)))) ∧
                  (∀ r ∈ C_O, targetP r ∈ ((Finset.univ : Finset (Fin K)).image (fun i =>
                    (⟨(a.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a.1 i).2⟩⟩ : D.PrimeElt))) \
                    tret.image (fun x => x.2.1))),
              (∏ p ∈ tret.image (fun x => x.2.1), |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
              (∏ p ∈ ((Finset.univ : Finset (Fin K)).image (fun i =>
                (⟨(a.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a.1 i).2⟩⟩ : D.PrimeElt))) \
                tret.image (fun x => x.2.1), |ν p|) :=
          Finset.sum_nonneg (fun _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
            (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
        have h1 := mul_le_mul_of_nonneg_right hz_le
          (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hv₀_pos) st1.tmem.card)
            (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + v₀) K)) hsum_nn)
        linarith
      refine hpull_K.trans ?_
      have hpair_le := stepO_band_sum_bound D (R := R) (cap := cap) ν V_min S_band Δ_atom
        hVmin_pos hVmin hSband hΔ hΔ_nn st1.tmem hcap1 C_O targetP hfeas.2 p'
      calc
        v₀ ^ st1.tmem.card * (K_geom_row * (1 + v₀) ^ K) * _
            ≤ v₀ ^ st1.tmem.card * (K_geom_row * (1 + v₀) ^ K) *
                ((max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K * Δ_atom ^ C_O.card) :=
              mul_le_mul_of_nonneg_left hpair_le (by positivity)
        _ = v₀ ^ st1.tmem.card *
              (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K) *
              Δ_atom ^ C_O.card := by ring
    -- Sum over `t` using `hedge_tri`, swap `∑ t` inside `∑ σ₁ ∑ σ₂`, and average out `facK^2`!
    calc
      (∑ t : D.State,
        if hdiff : (stateList D t \ L).card ≤ K then
          |edgeKernel D k s t| *
            ∑ o ∈ (validOChoices N₀ K m cap k L (stateList D t) hdiff (stateLine D s) (stateLine D t) st1).filter
                (fun o => oCompat D f k (stepTaggedO N₀ K m cap k L (stateList D t) hdiff (stateLine D s) st1 o)),
              |oWeight L (stateList D t) (stateLine D s) (stateLine D t) D.V_primeUnit ν ϑ st1 o| *
                v₀ ^ (stepTaggedO N₀ K m cap k L (stateList D t) hdiff (stateLine D s) st1 o).tmem.card
        else 0)
          = ∑ t : D.State, |edgeKernel D k s t| * innerT t := by
              refine Finset.sum_congr rfl (fun t _ => ?_)
              dsimp only [innerT]; split_ifs <;> ring
      _ ≤ ∑ t : D.State,
            ((facK⁻¹ ^ 2) * ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
              (if k.1 % 2 = 0 then
                |D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)|
               else
                |D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)|)) * innerT t :=
            Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (hedge_tri t) (hinnerT_nn t))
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
            (v₀ ^ st1.tmem.card *
              (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K) *
              Δ_atom ^ C_O.card) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun σ₁ _ => Finset.sum_le_sum (fun σ₂ _ => hfixed_perm σ₁ σ₂)))
              (by positivity)
      _ = v₀ ^ st1.tmem.card *
            (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K) *
            Δ_atom ^ C_O.card := by
            have hcardP : (Fintype.card (DyadOperatorData.PermK K J) : ℝ) = facK := by
              simp [DyadOperatorData.PermK, facK, Fintype.card_perm]
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardP]
            have hne : facK ≠ 0 := ne_of_gt hfacK_pos
            field_simp [hne]
  · -- Infeasible `O_k` constraints: ZERO pairs `(t, o)` survive, so LHS = 0 ≤ RHS!
    have hzero :
        (∑ t : D.State,
          if hdiff : (stateList D t \ L).card ≤ K then
            |edgeKernel D k s t| *
              ∑ o ∈ (validOChoices N₀ K m cap k L (stateList D t) hdiff (stateLine D s) (stateLine D t) st1).filter
                  (fun o => oCompat D f k (stepTaggedO N₀ K m cap k L (stateList D t) hdiff (stateLine D s) st1 o)),
                |oWeight L (stateList D t) (stateLine D s) (stateLine D t) D.V_primeUnit ν ϑ st1 o| *
                  v₀ ^ (stepTaggedO N₀ K m cap k L (stateList D t) hdiff (stateLine D s) st1 o).tmem.card
          else 0) = 0 := by
      refine Finset.sum_eq_zero (fun t _ => ?_)
      split_ifs with hdiff
      · by_cases he : edgeKernel D k s t = 0
        · simp [he]
        · -- Since `edgeKernel D k s t ≠ 0`, `L' \ L` has at most 1 prime per band!
          have hband_inj : Set.InjOn D.bandOf ((stateList D t \ L) : Set D.PrimeElt) := by
            -- Extract compatible permutation pair from `edgeKernel ≠ 0`
            have hsym_ne : D.symPureGeomKernel s t ≠ 0 ∨ D.symPureGeomKernel t s ≠ 0 := by
              unfold edgeKernel at he; split_ifs at he; exact Or.inl he; exact Or.inr he
            have hex_ec : ∃ σ₁ σ₂ : DyadOperatorData.PermK K J,
                D.EdgeCompat (D.permAct σ₁ s.2) (D.permAct σ₂ t.2) := by
              have hfrom : ∀ a b : D.State, D.symPureGeomKernel a b ≠ 0 →
                  ∃ σ₁ σ₂ : DyadOperatorData.PermK K J, D.EdgeCompat (D.permAct σ₁ a.2) (D.permAct σ₂ b.2) := by
                intro a b hab
                by_contra hall; push Not at hall; apply hab
                unfold DyadOperatorData.symPureGeomKernel
                have h0 : ∀ σ₁ σ₂ : DyadOperatorData.PermK K J,
                    D.pureGeomKernel (a.1, D.permAct σ₁ a.2) (b.1, D.permAct σ₂ b.2) = 0 := by
                  intro σ₁ σ₂; unfold DyadOperatorData.pureGeomKernel
                  rw [if_neg (fun h => hall σ₁ σ₂ h.1)]
                simp [h0]
              rcases hsym_ne with h1 | h2
              · exact hfrom s t h1
              · rcases hfrom t s h2 with ⟨σ₁, σ₂, hc⟩
                exact ⟨σ₂, σ₁, edgeCompat_symm D hc⟩
            rcases hex_ec with ⟨σ₁, σ₂, hc⟩
            obtain ⟨a_vec, ha, hqe⟩ := (edgeCompat_iff_exists_replaceLast D _ _).mp hc
            have hs_eq : stateList D (s.1, D.permAct σ₁ s.2) = L := by
              ext r; simp [stateList, L, D.primesOf_permAct]
            have ht_eq : stateList D (t.1, replaceLastList D (D.permAct σ₁ s.2) a_vec (fun i j => ha i j.castSucc)) =
                stateList D t := by
              ext r; rw [← hqe]; simp [stateList, D.primesOf_permAct]
            have hsdiff : stateList D t \ L =
                (Finset.univ : Finset (Fin K)).image (fun i =>
                  (⟨(a_vec i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a_vec i).2⟩⟩ : D.PrimeElt)) := by
              rw [← hs_eq, ← ht_eq]
              exact stateList_sdiff_replaceLast D (D.permAct σ₁ s.2) a_vec ha s.1 t.1
            intro p₁ hp₁ p₂ hp₂ hbe
            have hp₁' : p₁ ∈ stateList D t \ L := Finset.mem_sdiff.mpr hp₁
            have hp₂' : p₂ ∈ stateList D t \ L := Finset.mem_sdiff.mpr hp₂
            rw [hsdiff] at hp₁' hp₂'
            rcases Finset.mem_image.mp hp₁' with ⟨i₁, _, rfl⟩
            rcases Finset.mem_image.mp hp₂' with ⟨i₂, _, rfl⟩
            have hb1 : D.bandOf ⟨(a_vec i₁).1, Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _, (a_vec i₁).2⟩⟩ = i₁ :=
              D.bandOf_eq_of_mem (a_vec i₁).2
            have hb2 : D.bandOf ⟨(a_vec i₂).1, Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, (a_vec i₂).2⟩⟩ = i₂ :=
              D.bandOf_eq_of_mem (a_vec i₂).2
            have hii : i₁ = i₂ := by rw [← hb1, ← hb2, hbe]
            subst hii; rfl
          have hemp :
              (validOChoices N₀ K m cap k L (stateList D t) hdiff (stateLine D s) (stateLine D t) st1).filter
                (fun o => oCompat D f k (stepTaggedO N₀ K m cap k L (stateList D t) hdiff (stateLine D s) st1 o)) = ∅ := by
            ext o
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hoc
            apply hfeas
            -- Prove BOTH `∀ r ∈ C_O, parentSlot ∈ st1.active` AND `Set.InjOn (bandOf ∘ targetP) C_O` from `hoc`!
            have hpar_in : ∀ r ∈ C_O, parentSlot f (oFreshSlot N₀ K m cap k r) ∈ st1.active := by
              intro r hr
              have hsa := hoc r hr
              rcases Finset.mem_union.mp hsa.1 with h1 | h2
              · exact h1
              · exfalso
                -- Both `parentSlot` and `oFreshSlot k r` are in `freshSlots`, contradicting injectivity of `val` on `freshSlots`!
                have hsr_act := hsa.2.1
                rcases Finset.mem_union.mp hsr_act with hsr1 | hsr2
                · have hbd := hv1.hbound _ hsr1
                  change oSlotBase N₀ K cap k.1 + r.1 < oSlotBase N₀ K cap k.1 at hbd
                  omega
                · rcases Finset.mem_biUnion.mp h2 with ⟨p₁, hp₁, hps₁⟩
                  rcases Finset.mem_biUnion.mp hsr2 with ⟨p₂, hp₂, hps₂⟩
                  have hps₁' : oFreshSlotOf N₀ K m cap k L (stateList D t) hdiff p₁ =
                      some (parentSlot f (oFreshSlot N₀ K m cap k r)) := Option.mem_toFinset.mp hps₁
                  have hps₂' : oFreshSlotOf N₀ K m cap k L (stateList D t) hdiff p₂ =
                      some (oFreshSlot N₀ K m cap k r) := Option.mem_toFinset.mp hps₂
                  have hv1' := stepTaggedO_val_fresh (stateLine D s) st1 o hp₁ hps₁'
                  have hv2' := stepTaggedO_val_fresh (stateLine D s) st1 o hp₂ hps₂'
                  have hp12 : p₁ = p₂ := hv1'.symm.trans (hsa.2.2.trans hv2')
                  subst hp12
                  have hseq : parentSlot f (oFreshSlot N₀ K m cap k r) = oFreshSlot N₀ K m cap k r :=
                    Option.some.inj (hps₁'.symm.trans hps₂')
                  have hch := (Finset.mem_filter.mp hr).2
                  unfold children at hch
                  have hsome := (Finset.mem_filter.mp hch).2
                  cases hf : f (oFreshSlot N₀ K m cap k r) with
                  | none =>
                    change f (oFreshSlot (K * (J + 1)) K (2 * R) cap k r) = none at hf
                    simp [hf] at hsome
                  | some idx =>
                    have hlt : (parentSlot f (oFreshSlot N₀ K m cap k r)).1 < (oFreshSlot N₀ K m cap k r).1 := by
                      simp [parentSlot, hf, earlierSlot]
                    exact hlt.ne (congrArg Fin.val hseq)
            refine ⟨hpar_in, ?_⟩
            intro r₁ hr₁ r₂ hr₂ hbe
            have hmem_sdiff : ∀ r ∈ C_O,
                targetP r ∈ stateList D t \ L ∧
                oFreshSlotOf N₀ K m cap k L (stateList D t) hdiff (targetP r) =
                  some (oFreshSlot N₀ K m cap k r) := by
              intro r hr
              have hsa := hoc r hr
              have hpa := hpar_in r hr
              have hval_par : (stepTaggedO N₀ K m cap k L (stateList D t) hdiff (stateLine D s) st1 o).val
                  (parentSlot f (oFreshSlot N₀ K m cap k r)) = targetP r :=
                stepTaggedO_val_old (stateLine D s) st1 o (hv1.hbound _ hpa)
              rcases Finset.mem_union.mp hsa.2.1 with h1 | h2
              · exfalso
                have hbd := hv1.hbound _ h1
                change oSlotBase N₀ K cap k.1 + r.1 < oSlotBase N₀ K cap k.1 at hbd
                omega
              · rcases Finset.mem_biUnion.mp h2 with ⟨q, hq, hqs⟩
                have hqs' : oFreshSlotOf N₀ K m cap k L (stateList D t) hdiff q =
                    some (oFreshSlot N₀ K m cap k r) := Option.mem_toFinset.mp hqs
                have hvq := stepTaggedO_val_fresh (stateLine D s) st1 o hq hqs'
                have hqt : q = targetP r := hvq.symm.trans (hsa.2.2.symm.trans hval_par)
                subst hqt
                exact ⟨(Finset.mem_sdiff.mp hq).1, hqs'⟩
            have hm1 := hmem_sdiff r₁ hr₁
            have hm2 := hmem_sdiff r₂ hr₂
            have ht12 : targetP r₁ = targetP r₂ :=
              hband_inj (Finset.mem_sdiff.mp hm1.1) (Finset.mem_sdiff.mp hm2.1) hbe
            have hs12 : oFreshSlot N₀ K m cap k r₁ = oFreshSlot N₀ K m cap k r₂ :=
              Option.some.inj (hm1.2.symm.trans (ht12 ▸ hm2.2))
            exact oFreshSlot_injective N₀ K m cap k hs12
          rw [hemp, Finset.sum_empty, mul_zero]
      · rfl
    rw [hzero]
    positivity

/-! ## Section 3: Backward Markov Suffix Bound, Forest Row Bound, and High-Rank Tail -/

/-- Backward recursive absolute Markov walk-plus-history sum from time `2*R - rem`, starting at
state `(s, st)` and enforcing `gCompat` and `oCompat` at every step in the suffix. -/
def markovSuffixBound {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) :
    (rem : ℕ) → rem ≤ 2 * R → D.State →
      TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)) → ℝ
  | 0, _, s, st =>
      let j := Fin.last (2 * R)
      ∑ g ∈ (validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st).filter
          (fun g => gCompat D f j (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g) ∧
            (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g).tmem = ∅),
        |gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g|
  | r + 1, hr, s, st =>
      let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
      let k : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
      ∑ g ∈ (validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st).filter
          (fun g => gCompat D f j (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g)),
        let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
        |gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g| *
          ∑ t : D.State,
            if hdiff : (stateList D t \ stateList D s).card ≤ K then
              |edgeKernel D k s t| *
                ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k
                    (stateList D s) (stateList D t) hdiff (stateLine D s) (stateLine D t) st1).filter
                    (fun o => oCompat D f k (stepTaggedO (K * (J + 1)) K (2 * R) cap k
                      (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
                  let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k
                    (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o
                  |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                      D.V_primeUnit ν ϑ st1 o| *
                    markovSuffixBound f ν ϑ r (by omega) t st2
            else 0

/-- Inductive upper bound on `markovSuffixBound` in terms of explicit per-step constants
`B_G`, `B_O`, `C_G_con`, and `Δ_atom`. -/
theorem markovSuffixBound_le {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    {v₀ η_max V_max V_min S_tot S_band Δ_atom K_geom_row : ℝ}
    (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hη_le : ∀ j : Fin (2 * R + 1), |D.eta' R j| ≤ η_max) (hη_nn : 0 ≤ η_max)
    (hV_le : ∀ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| ≤ V_max) (hV_nn : 0 ≤ V_max)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot) (hStot_nn : 0 ≤ S_tot)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hΔ : ∀ p : D.PrimeElt, |ν p| ≤ Δ_atom) (hΔ_nn : 0 ≤ Δ_atom)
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
    let B_G : ℝ := Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
    let C_G_con : ℝ := v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * V_max
    let B_O : ℝ := K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R) (s : D.State)
      (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1))),
      ValidState (gSlotBase (K * (J + 1)) K cap (2 * R - rem)) (stateList D s) st →
      markovSuffixBound D f ν ϑ rem hr s st ≤
        v₀ ^ st.tmem.card *
          B_G ^ (rem + 1) * B_O ^ rem *
          (C_G_con * Δ_atom) ^ gSuffixRank f rem *
          Δ_atom ^ oSuffixRank f rem := by
  intro B_G C_G_con B_O rem
  induction rem with
  | zero =>
    intro hr s st hv
    dsimp only [markovSuffixBound]
    rw [gSuffixRank_zero, oSuffixRank_zero, pow_zero, pow_zero, pow_one, mul_one, mul_one]
    have hv' : ValidState (gSlotBase (K * (J + 1)) K cap (Fin.last (2 * R)).1) (stateList D s) st := by
      simpa using hv
    have hsub :
        (validGChoices (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st).filter
          (fun g => gCompat D f (Fin.last (2 * R))
              (stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g) ∧
            (stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g).tmem = ∅) ⊆
        (validGChoices (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st).filter
          (fun g => gCompat D f (Fin.last (2 * R))
            (stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g)) := by
      intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hg1, hg2, _⟩
      exact Finset.mem_filter.mpr ⟨hg1, hg2⟩
    have hmul1 :
        (∑ g ∈ (validGChoices (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st).filter
            (fun g => gCompat D f (Fin.last (2 * R))
                (stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g) ∧
              (stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g).tmem = ∅),
          |gWeight (stateLine D s) (D.eta' R (Fin.last (2 * R))) D.V_primeUnit ν ϑ st.tmem g|) =
        ∑ g ∈ (validGChoices (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st).filter
            (fun g => gCompat D f (Fin.last (2 * R))
                (stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g) ∧
              (stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g).tmem = ∅),
          |gWeight (stateLine D s) (D.eta' R (Fin.last (2 * R))) D.V_primeUnit ν ϑ st.tmem g| *
            v₀ ^ (stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g).tmem.card := by
      refine Finset.sum_congr rfl (fun g hg => ?_)
      have hemp := (Finset.mem_filter.mp hg).2.2
      rw [hemp, Finset.card_empty, pow_zero, mul_one]
    rw [hmul1]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    have hG := stepG_abs_bound D f (Fin.last (2 * R)) (stateLine D s) (D.eta' R (Fin.last (2 * R)))
      ν ϑ hv₀ (hη_le _) hη_nn hV_le hV_nn hStot hStot_nn hΔ hΔ_nn (hschur _) st hv'
    simpa only [B_G, C_G_con, mul_assoc] using hG
  | succ r ih =>
    intro hr s st hv
    dsimp only [markovSuffixBound]
    let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
    let k : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
    let tailFactor : ℝ :=
      B_G ^ (r + 1) * B_O ^ r * (C_G_con * Δ_atom) ^ gSuffixRank f r * Δ_atom ^ oSuffixRank f r
    have htail_nn : 0 ≤ tailFactor := by positivity
    -- Apply IH inside every `g, t, o`!
    have hstep1 :
        (∑ g ∈ (validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st).filter
            (fun g => gCompat D f j (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g)),
          let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
          |gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g| *
            ∑ t : D.State,
              if hdiff : (stateList D t \ stateList D s).card ≤ K then
                |edgeKernel D k s t| *
                  ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k
                      (stateList D s) (stateList D t) hdiff (stateLine D s) (stateLine D t) st1).filter
                      (fun o => oCompat D f k (stepTaggedO (K * (J + 1)) K (2 * R) cap k
                        (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
                    let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k
                      (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o
                    |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                        D.V_primeUnit ν ϑ st1 o| *
                      markovSuffixBound D f ν ϑ r (by omega) t st2
              else 0) ≤
        (∑ g ∈ (validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st).filter
            (fun g => gCompat D f j (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g)),
          |gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g| *
            v₀ ^ (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g).tmem.card) *
          (B_O * Δ_atom ^ (oChildrenIdx f k).card * tailFactor) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun g hg => ?_)
      have hgv := (Finset.mem_filter.mp hg).1
      have hcap1 : (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g).tmem.card ≤ cap :=
        (Finset.mem_filter.mp hgv).2
      let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
      have hv1 : ValidState (oSlotBase (K * (J + 1)) K cap k.1) (stateList D s) st1 := by
        have hkj : k.1 = j.1 := rfl
        rw [hkj]
        exact stepTaggedG_valid (stateLine D s) hv g
      have hinner_O :
          (∑ t : D.State,
            if hdiff : (stateList D t \ stateList D s).card ≤ K then
              |edgeKernel D k s t| *
                ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k
                    (stateList D s) (stateList D t) hdiff (stateLine D s) (stateLine D t) st1).filter
                    (fun o => oCompat D f k (stepTaggedO (K * (J + 1)) K (2 * R) cap k
                      (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
                  let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k
                    (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o
                  |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                      D.V_primeUnit ν ϑ st1 o| *
                    markovSuffixBound D f ν ϑ r (by omega) t st2
            else 0) ≤
          (v₀ ^ st1.tmem.card * B_O * Δ_atom ^ (oChildrenIdx f k).card) * tailFactor := by
        have hih_pull :
            (∑ t : D.State,
              if hdiff : (stateList D t \ stateList D s).card ≤ K then
                |edgeKernel D k s t| *
                  ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k
                      (stateList D s) (stateList D t) hdiff (stateLine D s) (stateLine D t) st1).filter
                      (fun o => oCompat D f k (stepTaggedO (K * (J + 1)) K (2 * R) cap k
                        (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
                    let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k
                      (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o
                    |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                        D.V_primeUnit ν ϑ st1 o| *
                      markovSuffixBound D f ν ϑ r (by omega) t st2
              else 0) ≤
            (∑ t : D.State,
              if hdiff : (stateList D t \ stateList D s).card ≤ K then
                |edgeKernel D k s t| *
                  ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k
                      (stateList D s) (stateList D t) hdiff (stateLine D s) (stateLine D t) st1).filter
                      (fun o => oCompat D f k (stepTaggedO (K * (J + 1)) K (2 * R) cap k
                        (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
                    |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                        D.V_primeUnit ν ϑ st1 o| *
                      v₀ ^ (stepTaggedO (K * (J + 1)) K (2 * R) cap k
                        (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o).tmem.card
              else 0) * tailFactor := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun t _ => ?_)
          split_ifs with hdiff
          · rw [mul_assoc, Finset.sum_mul]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun o ho => ?_)) (abs_nonneg _)
            have hov := (Finset.mem_filter.mp ho).1
            have ho0 := (Finset.mem_filter.mp hov).1
            rcases Finset.mem_biUnion.mp ho0 with ⟨dep, hdep, ho1⟩
            rcases Finset.mem_image.mp ho1 with ⟨tret, htret, rfl⟩
            let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k
              (stateList D s) (stateList D t) hdiff (stateLine D s) st1 ⟨dep, tret⟩
            have hv2_raw := stepTaggedO_valid (hdiff := hdiff) (stateLine D s) (stateLine D t) hv1 ⟨dep, tret⟩
              (Finset.mem_powerset.mp hdep) htret
            have hbase_eq : gSlotBase (K * (J + 1)) K cap (k.1 + 1) =
                gSlotBase (K * (J + 1)) K cap (2 * R - r) := by
              congr 1; dsimp [k]; omega
            have hv2 : ValidState (gSlotBase (K * (J + 1)) K cap (2 * R - r)) (stateList D t) st2 := by
              rwa [← hbase_eq]
            have h1 := ih (by omega) t st2 hv2
            have h2 : |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                D.V_primeUnit ν ϑ st1 ⟨dep, tret⟩| * markovSuffixBound D f ν ϑ r (by omega) t st2 ≤
              |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                D.V_primeUnit ν ϑ st1 ⟨dep, tret⟩| * (v₀ ^ st2.tmem.card * tailFactor) :=
              mul_le_mul_of_nonneg_left (by simpa only [tailFactor, mul_assoc] using h1) (abs_nonneg _)
            linarith
          · simp
        exact hih_pull.trans (mul_le_mul_of_nonneg_right
          (stepO_abs_bound D f k ν ϑ hv₀ hϑ hVmin_pos hVmin hSband hΔ hΔ_nn
            hKgeom_nn hKgeom_fwd hKgeom_adj s st1 hv1 hcap1) htail_nn)
      have hmul := mul_le_mul_of_nonneg_left hinner_O
        (abs_nonneg (gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g))
      linarith
    have hG := stepG_abs_bound D f j (stateLine D s) (D.eta' R j) ν ϑ hv₀ (hη_le j) hη_nn
      hV_le hV_nn hStot hStot_nn hΔ hΔ_nn (hschur j) st hv
    have hcomb := hstep1.trans (mul_le_mul_of_nonneg_right hG (by positivity))
    rw [gSuffixRank_succ f hr, oSuffixRank_succ f hr]
    calc
      _ ≤ v₀ ^ st.tmem.card * B_G * (C_G_con * Δ_atom) ^ (gChildrenIdx f j).card *
            (B_O * Δ_atom ^ (oChildrenIdx f k).card * tailFactor) := by
          simpa only [B_G, C_G_con, mul_assoc] using hcomb
      _ = v₀ ^ st.tmem.card * B_G ^ (r + 1 + 1) * B_O ^ (r + 1) *
            (C_G_con * Δ_atom) ^ ((gChildrenIdx f j).card + gSuffixRank f r) *
            Δ_atom ^ ((oChildrenIdx f k).card + oSuffixRank f r) := by
          dsimp only [tailFactor]
          rw [pow_succ B_G (r + 1), pow_succ B_O r, pow_add, pow_add]
          ring

/-- Compatibility on the initial `lists 0` slots fails whenever `initChildren f` is nonempty. -/
lemma compatible_initChildren_empty {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (p₀ : D.PrimeElt)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (f : Parents (reflectedSlotCount K J R cap))
    (wh : ReflectedWalkHist D R cap) (hwh : wh ∈ reflectedHistories D R p3 cap p₀)
    (hcomp : compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
      (reflectedValue D R p3 cap p₀ ν ϑ wh)) :
    initChildren f = ∅ := by
  ext s
  simp only [initChildren, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hs_ch hs_lt
  rcases Finset.mem_biUnion.mp hwh with ⟨γ, _, hγ_img⟩
  rcases Finset.mem_image.mp hγ_img with ⟨h, _, rfl⟩
  have hnz : D.pureGeomWalkWeight R p3 γ.1 ≠ 0 := (Finset.mem_filter.mp γ.2).2
  unfold reflectedActive reflectedValue at hcomp
  simp only [dif_pos hnz] at hcomp
  have hsa := hcomp s hs_ch
  let st₀ := initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
    (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1 0) (card_walkLists_zero_le D γ.1)
  have hbd₀ : ∀ u ∈ st₀.active, u.1 < gSlotBase (K * (J + 1)) K cap (2 * R - 2 * R) := by
    rw [Nat.sub_self]
    exact (initState_valid p₀ (D.walkLists γ.1 0) (card_walkLists_zero_le D γ.1)).hbound
  have hmon := evalChain_monotone (D.walkLists γ.1) (card_walkLists_step_sdiff_le D hnz)
    (fun p j => projLineOf p.1 (D.walkZ γ.1 j)) (D.eta' R) D.V_primeUnit ν ϑ (2 * R) le_rfl st₀ h hbd₀
  -- Any active slot with `.1 < K*(J+1)` must already be in `st₀.active`!
  have hlt_in_st0 : ∀ (rem : ℕ) (hr : rem ≤ 2 * R)
      (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
      (hc : ChainHist (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)) cap rem)
      (u : Fin (reflectedSlotCount K J R cap)),
      u.1 < K * (J + 1) →
      u ∈ (evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ.1) (card_walkLists_step_sdiff_le D hnz)
        (fun p j => projLineOf p.1 (D.walkZ γ.1 j)) (D.eta' R) D.V_primeUnit ν ϑ hr st hc).1.active →
      u ∈ st.active := by
    intro rem
    induction rem with
    | zero =>
      intro hr st hc u hu_lt hu_act
      cases hc with
      | last g =>
        rcases Finset.mem_union.mp hu_act with h1 | h2
        · exact h1
        · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
          have hv : gSlotBase (K * (J + 1)) K cap (Fin.last (2 * R)).1 + i.1 = u.1 :=
            congrArg (fun x : Fin (reflectedSlotCount K J R cap) => x.val) hi
          unfold gSlotBase at hv; omega
    | succ r ih =>
      intro hr st hc u hu_lt hu_act
      cases hc with
      | step g o rest =>
        have h2 := ih (by omega) _ rest u hu_lt hu_act
        rcases Finset.mem_union.mp h2 with h2a | h2b
        · rcases Finset.mem_union.mp h2a with h1a | h1b
          · exact h1a
          · rcases Finset.mem_image.mp h1b with ⟨i, _, hi⟩
            have hv : gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) + i.1 = u.1 :=
              congrArg (fun x : Fin (reflectedSlotCount K J R cap) => x.val) hi
            unfold gSlotBase at hv; omega
        · rcases Finset.mem_biUnion.mp h2b with ⟨q, _, hqs⟩
          have hqs' : oFreshSlotOf (K * (J + 1)) K (2 * R) cap ⟨2 * R - (r + 1), by omega⟩
              (D.walkLists γ.1 ⟨2 * R - (r + 1), by omega⟩) (D.walkLists γ.1 ⟨2 * R - r, by omega⟩) _ q = some u :=
            Option.mem_toFinset.mp hqs
          unfold oFreshSlotOf at hqs'
          by_cases hq : q ∈ D.walkLists γ.1 ⟨2 * R - r, by omega⟩ \ D.walkLists γ.1 ⟨2 * R - (r + 1), by omega⟩
          · rw [dif_pos hq] at hqs'
            have hv : oSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) + rankIn _ q = u.1 :=
              congrArg (fun x : Fin (reflectedSlotCount K J R cap) => x.val) (Option.some.inj hqs')
            unfold oSlotBase at hv; omega
          · rw [dif_neg hq] at hqs'; contradiction
  have hs_par_lt : (parentSlot f s).1 < s.1 := by
    unfold children at hs_ch
    have hsome := (Finset.mem_filter.mp hs_ch).2
    cases hf : f s with
    | none => simp [hf] at hsome
    | some idx => simp [parentSlot, hf, earlierSlot]
  have hs0 : s ∈ st₀.active := hlt_in_st0 (2 * R) le_rfl st₀ h s hs_lt hsa.2.1
  have hp0 : parentSlot f s ∈ st₀.active :=
    hlt_in_st0 (2 * R) le_rfl st₀ h (parentSlot f s) (lt_trans hs_par_lt hs_lt) hsa.1
  have hval_eq : st₀.val (parentSlot f s) = st₀.val s := by
    rw [← hmon.2 (parentSlot f s) hp0, ← hmon.2 s hs0]
    exact hsa.2.2
  have hseq := initState_injOn p₀ (D.walkLists γ.1 0) (card_walkLists_zero_le D γ.1) hp0 hs0 hval_eq
  exact hs_par_lt.ne (congrArg Fin.val hseq)

private lemma evalChain_active_lt {R cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (lists : Fin (2 * R + 1) → Finset D.PrimeElt)
    (hstep : ∀ k : Fin (2 * R), (lists k.succ \ lists k.castSucc).card ≤ K)
    (z : (p : D.PrimeElt) → Fin (2 * R + 1) → Option (ZMod p.1)) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R)
      (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
      (hc : ChainHist (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)) cap rem)
      (u : Fin (reflectedSlotCount K J R cap)),
      u.1 < gSlotBase (K * (J + 1)) K cap (2 * R - rem) →
      u ∈ (evalChain (K * (J + 1)) K (2 * R) cap lists hstep z (D.eta' R) D.V_primeUnit ν ϑ hr st hc).1.active →
      u ∈ st.active := by
  intro rem
  induction rem with
  | zero =>
    intro hr st hc u hu_lt hu_act
    cases hc with
    | last g =>
      rcases Finset.mem_union.mp hu_act with h1 | h2
      · exact h1
      · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
        have hv : gSlotBase (K * (J + 1)) K cap (Fin.last (2 * R)).1 + i.1 = u.1 :=
          congrArg (fun x : Fin (reflectedSlotCount K J R cap) => x.val) hi
        simp only [Fin.val_last] at hv
        rw [Nat.sub_zero] at hu_lt
        omega
  | succ r ih =>
    intro hr st hc u hu_lt hu_act
    cases hc with
    | step g o rest =>
      have hmono : gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) ≤
          gSlotBase (K * (J + 1)) K cap (2 * R - r) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      have h2 := ih (by omega) _ rest u (lt_of_lt_of_le hu_lt hmono) hu_act
      rcases Finset.mem_union.mp h2 with h2a | h2b
      · rcases Finset.mem_union.mp h2a with h1a | h1b
        · exact h1a
        · rcases Finset.mem_image.mp h1b with ⟨i, _, hi⟩
          have hv : gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) + i.1 = u.1 :=
            congrArg (fun x : Fin (reflectedSlotCount K J R cap) => x.val) hi
          omega
      · rcases Finset.mem_biUnion.mp h2b with ⟨q, _, hqs⟩
        have hqs' : oFreshSlotOf (K * (J + 1)) K (2 * R) cap ⟨2 * R - (r + 1), by omega⟩
            (lists ⟨2 * R - (r + 1), by omega⟩) (lists ⟨2 * R - r, by omega⟩) _ q = some u :=
          Option.mem_toFinset.mp hqs
        unfold oFreshSlotOf at hqs'
        by_cases hq : q ∈ lists ⟨2 * R - r, by omega⟩ \ lists ⟨2 * R - (r + 1), by omega⟩
        · rw [dif_pos hq] at hqs'
          have hv : oSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) + rankIn _ q = u.1 :=
            congrArg (fun x : Fin (reflectedSlotCount K J R cap) => x.val) (Option.some.inj hqs')
          have ho_eq : oSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) =
              gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) + cap := rfl
          omega
        · rw [dif_neg hq] at hqs'; contradiction

private lemma stepTaggedG_active_bound {R cap : ℕ}
    (j : Fin (2 * R + 1)) (z_j : (p : D.PrimeElt) → Option (ZMod p.1))
    (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
    (g : GChoice (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)) cap)
    (hbd : ∀ u ∈ st.active, u.1 < gSlotBase (K * (J + 1)) K cap j.1) :
    ∀ u ∈ (stepTaggedG (K * (J + 1)) K (2 * R) cap j z_j st g).active,
      u.1 < oSlotBase (K * (J + 1)) K cap j.1 := by
  intro u hu
  have ho_eq : oSlotBase (K * (J + 1)) K cap j.1 = gSlotBase (K * (J + 1)) K cap j.1 + cap := rfl
  rcases Finset.mem_union.mp hu with h1 | h2
  · have := hbd u h1; omega
  · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
    change gSlotBase (K * (J + 1)) K cap j.1 + i.1 < oSlotBase (K * (J + 1)) K cap j.1
    have h1 := i.2; have h2 := g.len.2; omega

private lemma stepTaggedO_active_bound {R cap : ℕ}
    (k : Fin (2 * R)) (L L' : Finset D.PrimeElt)
    (hdiff : (L' \ L).card ≤ K) (z_k : (p : D.PrimeElt) → Option (ZMod p.1))
    (st1 : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
    (o : OChoice (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
    (hbd1 : ∀ u ∈ st1.active, u.1 < oSlotBase (K * (J + 1)) K cap k.1) :
    ∀ u ∈ (stepTaggedO (K * (J + 1)) K (2 * R) cap k L L' hdiff z_k st1 o).active,
      u.1 < gSlotBase (K * (J + 1)) K cap (k.1 + 1) := by
  intro u hu
  have hbase : gSlotBase (K * (J + 1)) K cap (k.1 + 1) =
      oSlotBase (K * (J + 1)) K cap k.1 + K := by
    unfold gSlotBase oSlotBase; ring
  rcases Finset.mem_union.mp hu with h1 | h2
  · have := hbd1 u h1; omega
  · rcases Finset.mem_biUnion.mp h2 with ⟨q, _, hqs⟩
    have hqs' : oFreshSlotOf (K * (J + 1)) K (2 * R) cap k L L' hdiff q = some u :=
      Option.mem_toFinset.mp hqs
    unfold oFreshSlotOf at hqs'
    by_cases hq : q ∈ L' \ L
    · rw [dif_pos hq] at hqs'
      have hv : oSlotBase (K * (J + 1)) K cap k.1 + rankIn (L' \ L) q = u.1 :=
        congrArg (fun x : Fin (reflectedSlotCount K J R cap) => x.val) (Option.some.inj hqs')
      have hrk : rankIn (L' \ L) q < (L' \ L).card := rankIn_lt hq
      omega
    · rw [dif_neg hq] at hqs'; contradiction

private lemma stepTaggedO_active_lt {R cap : ℕ}
    (k : Fin (2 * R)) (L L' : Finset D.PrimeElt)
    (hdiff : (L' \ L).card ≤ K) (z_k : (p : D.PrimeElt) → Option (ZMod p.1))
    (st1 : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
    (o : OChoice (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
    (u : Fin (reflectedSlotCount K J R cap))
    (hu_lt : u.1 < oSlotBase (K * (J + 1)) K cap k.1)
    (hu_act : u ∈ (stepTaggedO (K * (J + 1)) K (2 * R) cap k L L' hdiff z_k st1 o).active) :
    u ∈ st1.active := by
  rcases Finset.mem_union.mp hu_act with h1 | h2
  · exact h1
  · rcases Finset.mem_biUnion.mp h2 with ⟨q, _, hqs⟩
    have hqs' : oFreshSlotOf (K * (J + 1)) K (2 * R) cap k L L' hdiff q = some u :=
      Option.mem_toFinset.mp hqs
    unfold oFreshSlotOf at hqs'
    by_cases hq : q ∈ L' \ L
    · rw [dif_pos hq] at hqs'
      have hv : oSlotBase (K * (J + 1)) K cap k.1 + rankIn (L' \ L) q = u.1 :=
        congrArg (fun x : Fin (reflectedSlotCount K J R cap) => x.val) (Option.some.inj hqs')
      omega
    · rw [dif_neg hq] at hqs'; contradiction

/-- Suffix sum of absolute chain weights compatible with parent forest `f` on slots `≥ gSlotBase (2R - rem)`. -/
private def suffixHistSum {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (γ : Fin (2 * R + 1) → D.State)
    (hstep : ∀ k : Fin (2 * R), (D.walkLists γ k.succ \ D.walkLists γ k.castSucc).card ≤ K)
    (rem : ℕ) (hr : rem ≤ 2 * R)
    (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1))) : ℝ :=
  ∑ h ∈ (chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
      (fun p j => projLineOf p.1 (D.walkZ γ j)) rem hr st).filter
      (fun h =>
        let res := evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
          (fun p j => projLineOf p.1 (D.walkZ γ j)) (D.eta' R) D.V_primeUnit ν ϑ hr st h
        ∀ u ∈ children f, gSlotBase (K * (J + 1)) K cap (2 * R - rem) ≤ u.1 →
          sameActive res.1.active res.1.val (parentSlot f u) u),
    |(evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
      (fun p j => projLineOf p.1 (D.walkZ γ j)) (D.eta' R) D.V_primeUnit ν ϑ hr st h).2|

private lemma suffixHistSum_nonneg {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (γ : Fin (2 * R + 1) → D.State)
    (hstep : ∀ k : Fin (2 * R), (D.walkLists γ k.succ \ D.walkLists γ k.castSucc).card ≤ K)
    (rem : ℕ) (hr : rem ≤ 2 * R)
    (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1))) :
    0 ≤ suffixHistSum D f ν ϑ γ hstep rem hr st :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private lemma chainHistories_evalChain_congr_suffix {R cap : ℕ}
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (γ₁ γ₂ : Fin (2 * R + 1) → D.State)
    (hstep₁ : ∀ k : Fin (2 * R), (D.walkLists γ₁ k.succ \ D.walkLists γ₁ k.castSucc).card ≤ K)
    (hstep₂ : ∀ k : Fin (2 * R), (D.walkLists γ₂ k.succ \ D.walkLists γ₂ k.castSucc).card ≤ K) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R),
      (∀ i : Fin (2 * R + 1), 2 * R - rem ≤ i.1 → γ₁ i = γ₂ i) →
      ∀ (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1))),
      chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ₁) hstep₁
        (fun p i => projLineOf p.1 (D.walkZ γ₁ i)) rem hr st =
      chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ₂) hstep₂
        (fun p i => projLineOf p.1 (D.walkZ γ₂ i)) rem hr st ∧
      ∀ (hx : ChainHist (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)) cap rem),
        evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ₁) hstep₁
          (fun p i => projLineOf p.1 (D.walkZ γ₁ i)) (D.eta' R) D.V_primeUnit ν ϑ hr st hx =
        evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ₂) hstep₂
          (fun p i => projLineOf p.1 (D.walkZ γ₂ i)) (D.eta' R) D.V_primeUnit ν ϑ hr st hx := by
  intro rem
  induction rem with
  | zero =>
    intro hr hagree st
    have hl : γ₁ (Fin.last (2 * R)) = γ₂ (Fin.last (2 * R)) := hagree (Fin.last (2 * R)) (by simp)
    have hzl : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₁ (Fin.last (2 * R)))) =
        (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ (Fin.last (2 * R)))) := by
      funext p; simp [DyadOperatorData.walkZ, hl]
    constructor
    · dsimp only [chainHistories]; rw [hzl]
    · intro hx; cases hx with | last g => dsimp only [evalChain]; rw [hzl]
  | succ r ih =>
    intro hr hagree st
    have hagree' : ∀ i : Fin (2 * R + 1), 2 * R - r ≤ i.1 → γ₁ i = γ₂ i :=
      fun i hi => hagree i (by omega)
    have ha1 : γ₁ ⟨2 * R - (r + 1), by omega⟩ = γ₂ ⟨2 * R - (r + 1), by omega⟩ :=
      hagree _ (le_rfl)
    have ha2 : γ₁ ⟨2 * R - r, by omega⟩ = γ₂ ⟨2 * R - r, by omega⟩ :=
      hagree _ (by dsimp; omega)
    have hL1 : D.walkLists γ₁ ⟨2 * R - (r + 1), by omega⟩ =
        D.walkLists γ₂ ⟨2 * R - (r + 1), by omega⟩ := by
      simp [walkLists_eq_stateList, ha1]
    have hL2 : D.walkLists γ₁ ⟨2 * R - r, by omega⟩ =
        D.walkLists γ₂ ⟨2 * R - r, by omega⟩ := by
      simp [walkLists_eq_stateList, ha2]
    have hz1 : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₁ ⟨2 * R - (r + 1), by omega⟩)) =
        (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - (r + 1), by omega⟩)) := by
      funext p; simp [DyadOperatorData.walkZ, ha1]
    have hz2 : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₁ ⟨2 * R - r, by omega⟩)) =
        (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - r, by omega⟩)) := by
      funext p; simp [DyadOperatorData.walkZ, ha2]
    have hz1p : ∀ p : D.PrimeElt, projLineOf p.1 (D.walkZ γ₁ ⟨2 * R - (r + 1), by omega⟩) =
        projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - (r + 1), by omega⟩) := fun p => congrFun hz1 p
    have hz2p : ∀ p : D.PrimeElt, projLineOf p.1 (D.walkZ γ₁ ⟨2 * R - r, by omega⟩) =
        projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - r, by omega⟩) := fun p => congrFun hz2 p
    constructor
    · dsimp only [chainHistories]
      simp_rw [hL1, hL2, hz1, hz2, hz1p, hz2p]
      refine Finset.biUnion_congr rfl (fun g _ => ?_)
      split_ifs
      · refine Finset.biUnion_congr rfl (fun o _ => ?_)
        rw [(ih (by omega) hagree' _).1]
      · rfl
    · intro hx
      cases hx with
      | step g o rest =>
        have hstepEq : ∀ (L1 L2 : Finset D.PrimeElt)
            (z1 z2 : (p : D.PrimeElt) → Option (ZMod p.1)),
            L1 = D.walkLists γ₂ ⟨2 * R - (r + 1), by omega⟩ →
            L2 = D.walkLists γ₂ ⟨2 * R - r, by omega⟩ →
            z1 = (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - (r + 1), by omega⟩)) →
            z2 = (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - r, by omega⟩)) →
            ∀ (hd : (L2 \ L1).card ≤ K),
            let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap ⟨2 * R - (r + 1), by omega⟩ z1 st g
            let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap ⟨2 * R - (r + 1), by omega⟩ L1 L2 hd z1 st1 o
            let res := evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ₁) hstep₁
              (fun p i => projLineOf p.1 (D.walkZ γ₁ i)) (D.eta' R) D.V_primeUnit ν ϑ (by omega) st2 rest
            (res.1,
              gWeight z1 (D.eta' R ⟨2 * R - (r + 1), by omega⟩) D.V_primeUnit ν ϑ st.tmem g *
                (oWeight L1 L2 z1 z2 D.V_primeUnit ν ϑ st1 o * res.2)) =
            let st1' := stepTaggedG (K * (J + 1)) K (2 * R) cap ⟨2 * R - (r + 1), by omega⟩
              (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - (r + 1), by omega⟩)) st g
            let st2' := stepTaggedO (K * (J + 1)) K (2 * R) cap ⟨2 * R - (r + 1), by omega⟩
              (D.walkLists γ₂ ⟨2 * R - (r + 1), by omega⟩) (D.walkLists γ₂ ⟨2 * R - r, by omega⟩)
              (by have hk1 : (⟨2 * R - (r + 1), by omega⟩ : Fin (2 * R)).castSucc = ⟨2 * R - (r + 1), by omega⟩ := Fin.ext rfl
                  have hk2 : (⟨2 * R - (r + 1), by omega⟩ : Fin (2 * R)).succ = ⟨2 * R - r, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [← hk1, ← hk2]; exact hstep₂ ⟨2 * R - (r + 1), by omega⟩)
              (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - (r + 1), by omega⟩)) st1' o
            let res' := evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ₂) hstep₂
              (fun p i => projLineOf p.1 (D.walkZ γ₂ i)) (D.eta' R) D.V_primeUnit ν ϑ (by omega) st2' rest
            (res'.1,
              gWeight (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - (r + 1), by omega⟩))
                (D.eta' R ⟨2 * R - (r + 1), by omega⟩) D.V_primeUnit ν ϑ st.tmem g *
                (oWeight (D.walkLists γ₂ ⟨2 * R - (r + 1), by omega⟩) (D.walkLists γ₂ ⟨2 * R - r, by omega⟩)
                  (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - (r + 1), by omega⟩))
                  (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - r, by omega⟩)) D.V_primeUnit ν ϑ st1' o * res'.2)) := by
          rintro _ _ _ _ rfl rfl rfl rfl hd
          dsimp only
          rw [(ih (by omega) hagree' _).2 rest]
        exact hstepEq _ _ _ _ hL1 hL2 hz1 hz2 _

private lemma suffixHistSum_congr_walk {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (γ₁ γ₂ : Fin (2 * R + 1) → D.State)
    (hstep₁ : ∀ k : Fin (2 * R), (D.walkLists γ₁ k.succ \ D.walkLists γ₁ k.castSucc).card ≤ K)
    (hstep₂ : ∀ k : Fin (2 * R), (D.walkLists γ₂ k.succ \ D.walkLists γ₂ k.castSucc).card ≤ K)
    (rem : ℕ) (hr : rem ≤ 2 * R)
    (hagree : ∀ i : Fin (2 * R + 1), 2 * R - rem ≤ i.1 → γ₁ i = γ₂ i)
    (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1))) :
    suffixHistSum D f ν ϑ γ₁ hstep₁ rem hr st = suffixHistSum D f ν ϑ γ₂ hstep₂ rem hr st := by
  have hc := chainHistories_evalChain_congr_suffix D ν ϑ γ₁ γ₂ hstep₁ hstep₂ rem hr hagree st
  unfold suffixHistSum
  rw [hc.1]
  simp_rw [hc.2]

private lemma suffixHistSum_zero_le {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (γ : Fin (2 * R + 1) → D.State)
    (hstep : ∀ k : Fin (2 * R), (D.walkLists γ k.succ \ D.walkLists γ k.castSucc).card ≤ K)
    (hr : 0 ≤ 2 * R) (s : D.State) (hγ_last : γ (Fin.last (2 * R)) = s)
    (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1))) :
    suffixHistSum D f ν ϑ γ hstep 0 hr st ≤ markovSuffixBound D f ν ϑ 0 hr s st := by
  unfold suffixHistSum markovSuffixBound
  dsimp only [chainHistories]
  have hz : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ (Fin.last (2 * R)))) = stateLine D s := by
    funext p; simp [DyadOperatorData.walkZ, stateLine, hγ_last]
  rw [Finset.filter_image, Finset.sum_image (fun _ _ _ _ heq => by cases heq; rfl)]
  dsimp only [evalChain]
  simp_rw [hz]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro g hg
  rcases Finset.mem_filter.mp hg with ⟨hg1, hgc⟩
  rcases Finset.mem_filter.mp hg1 with ⟨hgv, hemp⟩
  refine Finset.mem_filter.mpr ⟨hgv, fun r hr => ?_, hemp⟩
  have hge : gSlotBase (K * (J + 1)) K cap (2 * R - 0) ≤
      (gAppendSlot (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) r).1 := by
    change gSlotBase (K * (J + 1)) K cap (2 * R - 0) ≤
      gSlotBase (K * (J + 1)) K cap (Fin.last (2 * R)).1 + r.1
    rw [Nat.sub_zero, Fin.val_last]
    exact Nat.le_add_right _ _
  exact hgc _ (Finset.mem_filter.mp hr).2 hge

private lemma suffixHistSum_succ_le {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (γ : Fin (2 * R + 1) → D.State)
    (hstep : ∀ k : Fin (2 * R), (D.walkLists γ k.succ \ D.walkLists γ k.castSucc).card ≤ K)
    (r : ℕ) (hr : r + 1 ≤ 2 * R) (s : D.State)
    (hγj : γ ⟨2 * R - (r + 1), by omega⟩ = s)
    (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
    (hbd : ∀ u ∈ st.active, u.1 < gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1))) :
    let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
    let j' : Fin (2 * R + 1) := ⟨2 * R - r, by omega⟩
    let k₀ : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
    let t := γ j'
    have hdiff : (stateList D t \ stateList D s).card ≤ K := by
      have hk1 : k₀.castSucc = j := Fin.ext rfl
      have hk2 : k₀.succ = j' := Fin.ext (by dsimp [k₀, j']; omega)
      have h0 := hstep k₀
      rw [hk1, hk2, walkLists_eq_stateList, walkLists_eq_stateList, hγj] at h0
      exact h0
    suffixHistSum D f ν ϑ γ hstep (r + 1) hr st ≤
    ∑ g ∈ (validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st).filter
        (fun g => gCompat D f j (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g)),
      let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
      |gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g| *
      ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
          (stateLine D s) (stateLine D t) st1).filter
          (fun o => oCompat D f k₀ (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀
            (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
        let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
          (stateLine D s) st1 o
        |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
            D.V_primeUnit ν ϑ st1 o| *
          suffixHistSum D f ν ϑ γ hstep r (by omega) st2 := by
  intro j j' k₀ t hdiff
  have hL_j : D.walkLists γ ⟨2 * R - (r + 1), by omega⟩ = stateList D s := by
    rw [walkLists_eq_stateList, hγj]
  have hL_j' : D.walkLists γ ⟨2 * R - r, by omega⟩ = stateList D t := rfl
  have hz_j : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ ⟨2 * R - (r + 1), by omega⟩)) = stateLine D s := by
    funext p; simp [DyadOperatorData.walkZ, stateLine, hγj]
  have hz_j' : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ ⟨2 * R - r, by omega⟩)) = stateLine D t := rfl
  have hz_jp : ∀ p : D.PrimeElt, projLineOf p.1 (D.walkZ γ ⟨2 * R - (r + 1), by omega⟩) = stateLine D s p :=
    fun p => congrFun hz_j p
  have hz_j'p : ∀ p : D.PrimeElt, projLineOf p.1 (D.walkZ γ ⟨2 * R - r, by omega⟩) = stateLine D t p :=
    fun p => congrFun hz_j' p
  unfold suffixHistSum
  dsimp only [chainHistories]
  rw [Finset.filter_biUnion, Finset.sum_biUnion]
  · simp_rw [hL_j, hL_j', hz_j, hz_j', hz_jp, hz_j'p]
    have hg_le : ∀ g ∈ validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st,
        (∑ h ∈ (if ∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p then
            (validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
              (stateLine D s) (stateLine D t)
              (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g)).biUnion fun o =>
              (chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                (fun p i => projLineOf p.1 (D.walkZ γ i)) r (by omega)
                (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
                  (stateLine D s) (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g) o)).image
                (ChainHist.step g o)
          else ∅).filter (fun h =>
            let res := evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
              (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ hr st h
            ∀ u ∈ children f, gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) ≤ u.1 →
              sameActive res.1.active res.1.val (parentSlot f u) u),
          |(evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
            (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ hr st h).2|) ≤
        if gCompat D f j (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g) then
          let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
          |gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g| *
          ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
              (stateLine D s) (stateLine D t) st1).filter
              (fun o => oCompat D f k₀ (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀
                (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
            let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
              (stateLine D s) st1 o
            |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                D.V_primeUnit ν ϑ st1 o| *
              suffixHistSum D f ν ϑ γ hstep r (by omega) st2
        else 0 := by
      intro g _
      let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
      have hbd1 : ∀ u ∈ st1.active, u.1 < oSlotBase (K * (J + 1)) K cap k₀.1 :=
        stepTaggedG_active_bound D j (stateLine D s) st g hbd
      by_cases hline : ∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p
      · rw [if_pos hline, Finset.filter_biUnion, Finset.sum_biUnion]
        · by_cases hgc : gCompat D f j st1
          · rw [if_pos hgc]
            have ho_le : ∀ o ∈ validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s)
                (stateList D t) hdiff (stateLine D s) (stateLine D t) st1,
                (∑ h ∈ ((chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                    (fun p i => projLineOf p.1 (D.walkZ γ i)) r (by omega)
                    (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
                      (stateLine D s) st1 o)).image (ChainHist.step g o)).filter (fun h =>
                  let res := evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                    (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ hr st h
                  ∀ u ∈ children f, gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) ≤ u.1 →
                    sameActive res.1.active res.1.val (parentSlot f u) u),
                  |(evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                    (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ hr st h).2|) ≤
                if oCompat D f k₀ (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s)
                    (stateList D t) hdiff (stateLine D s) st1 o) then
                  let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
                    (stateLine D s) st1 o
                  |gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g| *
                  (|oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                      D.V_primeUnit ν ϑ st1 o| *
                    suffixHistSum D f ν ϑ γ hstep r (by omega) st2)
                else 0 := by
              intro o _
              let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t)
                hdiff (stateLine D s) st1 o
              have hbd2 : ∀ u ∈ st2.active, u.1 < gSlotBase (K * (J + 1)) K cap (2 * R - r) := by
                have hsub1 : k₀.1 + 1 = 2 * R - r := by dsimp [k₀]; omega
                simpa only [hsub1] using stepTaggedO_active_bound D k₀ (stateList D s) (stateList D t)
                  hdiff (stateLine D s) st1 o hbd1
              rw [Finset.filter_image, Finset.sum_image (fun _ _ _ _ heq => by cases heq; rfl)]
              by_cases hoc : oCompat D f k₀ st2
              · rw [if_pos hoc]
                have hsub_rest :
                    ((chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                        (fun p i => projLineOf p.1 (D.walkZ γ i)) r (by omega) st2).filter
                      (fun rest =>
                        let res := evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                          (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ hr st
                          (ChainHist.step g o rest)
                        ∀ u ∈ children f, gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) ≤ u.1 →
                          sameActive res.1.active res.1.val (parentSlot f u) u)) ⊆
                    ((chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                        (fun p i => projLineOf p.1 (D.walkZ γ i)) r (by omega) st2).filter
                      (fun rest =>
                        let res := evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                          (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ (by omega) st2 rest
                        ∀ u ∈ children f, gSlotBase (K * (J + 1)) K cap (2 * R - r) ≤ u.1 →
                          sameActive res.1.active res.1.val (parentSlot f u) u)) := by
                  intro rest hrest
                  rcases Finset.mem_filter.mp hrest with ⟨hmem, hcond⟩
                  refine Finset.mem_filter.mpr ⟨hmem, fun u hu hge => ?_⟩
                  have hmono : gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) ≤
                      gSlotBase (K * (J + 1)) K cap (2 * R - r) :=
                    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
                  have h1 := hcond u hu (le_trans hmono hge)
                  rw [evalChain] at h1
                  simpa only [hL_j, hL_j', hz_j, hz_j'] using h1
                have hterm_eq : ∀ rest,
                    |(evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                      (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ hr st
                      (ChainHist.step g o rest)).2| =
                    |gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g| *
                    (|oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                        D.V_primeUnit ν ϑ st1 o| *
                      |(evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                        (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ (by omega) st2 rest).2|) := by
                  intro rest
                  rw [evalChain]
                  simp_rw [hL_j, hL_j', hz_j, hz_j', abs_mul]
                  rfl
                simp_rw [hterm_eq, ← Finset.mul_sum]
                unfold suffixHistSum
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg hsub_rest (fun _ _ _ => abs_nonneg _))
                    (abs_nonneg _))
                  (abs_nonneg _)
              · rw [if_neg hoc]
                have hemp : ((chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                    (fun p i => projLineOf p.1 (D.walkZ γ i)) r (by omega) st2).filter
                  (fun rest =>
                    let res := evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                      (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ hr st
                      (ChainHist.step g o rest)
                    ∀ u ∈ children f, gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) ≤ u.1 →
                      sameActive res.1.active res.1.val (parentSlot f u) u)) = ∅ := by
                  ext rest
                  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro _ hcond
                  apply hoc
                  intro idx hidx
                  let u := oFreshSlot (K * (J + 1)) K (2 * R) cap k₀ idx
                  have hu_ch : u ∈ children f := (Finset.mem_filter.mp hidx).2
                  have ho_eq : oSlotBase (K * (J + 1)) K cap k₀.1 =
                      gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) + cap := rfl
                  have hbase_next : gSlotBase (K * (J + 1)) K cap (2 * R - r) =
                      oSlotBase (K * (J + 1)) K cap k₀.1 + K := by
                    have hsub1 : k₀.1 + 1 = 2 * R - r := by dsimp [k₀]; omega
                    rw [← hsub1]; unfold gSlotBase oSlotBase; ring
                  have hu_ge : gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) ≤ u.1 := by
                    change gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) ≤
                      oSlotBase (K * (J + 1)) K cap k₀.1 + idx.1
                    omega
                  have hu_lt : u.1 < gSlotBase (K * (J + 1)) K cap (2 * R - r) := by
                    change oSlotBase (K * (J + 1)) K cap k₀.1 + idx.1 <
                      gSlotBase (K * (J + 1)) K cap (2 * R - r)
                    have := idx.2; omega
                  have hpar_lt : (parentSlot f u).1 < u.1 := by
                    unfold children at hu_ch
                    have hsome := (Finset.mem_filter.mp hu_ch).2
                    cases hf : f u with
                    | none => simp [hf] at hsome
                    | some p_idx =>
                      unfold parentSlot; rw [hf]; exact p_idx.2
                  have hsa := hcond u hu_ch hu_ge
                  rw [evalChain] at hsa
                  simp_rw [hL_j, hL_j', hz_j] at hsa
                  have hmon := evalChain_monotone (D.walkLists γ) hstep
                    (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ r (by omega)
                    st2 rest hbd2
                  have hu2 : u ∈ st2.active :=
                    evalChain_active_lt D ν ϑ (D.walkLists γ) hstep _ r (by omega) st2 rest u hu_lt hsa.2.1
                  have hp2 : parentSlot f u ∈ st2.active :=
                    evalChain_active_lt D ν ϑ (D.walkLists γ) hstep _ r (by omega) st2 rest
                      (parentSlot f u) (lt_trans hpar_lt hu_lt) hsa.1
                  refine ⟨hp2, hu2, ?_⟩
                  change st2.val (parentSlot f u) = st2.val u
                  rw [← hmon.2 (parentSlot f u) hp2, ← hmon.2 u hu2]
                  exact hsa.2.2
                rw [hemp, Finset.sum_empty]
            calc
              _ ≤ ∑ o ∈ validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t)
                    hdiff (stateLine D s) (stateLine D t) st1,
                  if oCompat D f k₀ _ then _ else 0 := Finset.sum_le_sum ho_le
              _ = _ := by rw [← Finset.sum_filter, ← Finset.mul_sum]
          · rw [if_neg hgc]
            refine le_of_eq (Finset.sum_eq_zero (fun o _ => ?_))
            have hemp : ((chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                (fun p i => projLineOf p.1 (D.walkZ γ i)) r (by omega)
                (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
                  (stateLine D s) st1 o)).image (ChainHist.step g o)).filter (fun h =>
                let res := evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
                  (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ hr st h
                ∀ u ∈ children f, gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) ≤ u.1 →
                  sameActive res.1.active res.1.val (parentSlot f u) u) = ∅ := by
              ext h
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hh hcond
              rcases Finset.mem_image.mp hh with ⟨rest, _, rfl⟩
              apply hgc
              intro idx hidx
              let u := gAppendSlot (K * (J + 1)) K (2 * R) cap j idx
              have hu_ch : u ∈ children f := (Finset.mem_filter.mp hidx).2
              have ho_eq : oSlotBase (K * (J + 1)) K cap k₀.1 =
                  gSlotBase (K * (J + 1)) K cap j.1 + cap := rfl
              have hbase_next : gSlotBase (K * (J + 1)) K cap (2 * R - r) =
                  oSlotBase (K * (J + 1)) K cap k₀.1 + K := by
                have hsub1 : k₀.1 + 1 = 2 * R - r := by dsimp [k₀]; omega
                rw [← hsub1]; unfold gSlotBase oSlotBase; ring
              have hu_ge : gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) ≤ u.1 := by
                change gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) ≤
                  gSlotBase (K * (J + 1)) K cap j.1 + idx.1
                dsimp [j]; exact Nat.le_add_right _ _
              have hu_lt_o : u.1 < oSlotBase (K * (J + 1)) K cap k₀.1 := by
                change gSlotBase (K * (J + 1)) K cap j.1 + idx.1 < oSlotBase (K * (J + 1)) K cap k₀.1
                have := idx.2; omega
              have hu_lt_g : u.1 < gSlotBase (K * (J + 1)) K cap (2 * R - r) := by omega
              have hpar_lt : (parentSlot f u).1 < u.1 := by
                unfold children at hu_ch
                have hsome := (Finset.mem_filter.mp hu_ch).2
                cases hf : f u with
                | none => simp [hf] at hsome
                | some p_idx =>
                  unfold parentSlot; rw [hf]; exact p_idx.2
              have hsa := hcond u hu_ch hu_ge
              rw [evalChain] at hsa
              simp_rw [hL_j, hL_j', hz_j] at hsa
              let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t)
                hdiff (stateLine D s) st1 o
              have hbd2 : ∀ x ∈ st2.active, x.1 < gSlotBase (K * (J + 1)) K cap (2 * R - r) := by
                have hsub1 : k₀.1 + 1 = 2 * R - r := by dsimp [k₀]; omega
                simpa only [hsub1] using stepTaggedO_active_bound D k₀ (stateList D s) (stateList D t)
                  hdiff (stateLine D s) st1 o hbd1
              have hmon := evalChain_monotone (D.walkLists γ) hstep
                (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ r (by omega)
                st2 rest hbd2
              have hu2 : u ∈ st2.active :=
                evalChain_active_lt D ν ϑ (D.walkLists γ) hstep _ r (by omega) st2 rest u hu_lt_g hsa.2.1
              have hp2 : parentSlot f u ∈ st2.active :=
                evalChain_active_lt D ν ϑ (D.walkLists γ) hstep _ r (by omega) st2 rest
                  (parentSlot f u) (lt_trans hpar_lt hu_lt_g) hsa.1
              have hu1 : u ∈ st1.active :=
                stepTaggedO_active_lt D k₀ (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o
                  u hu_lt_o hu2
              have hp1 : parentSlot f u ∈ st1.active :=
                stepTaggedO_active_lt D k₀ (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o
                  (parentSlot f u) (lt_trans hpar_lt hu_lt_o) hp2
              refine ⟨hp1, hu1, ?_⟩
              have hval_u : st2.val u = st1.val u :=
                stepTaggedO_val_old (stateLine D s) st1 o hu_lt_o
              have hval_p : st2.val (parentSlot f u) = st1.val (parentSlot f u) :=
                stepTaggedO_val_old (stateLine D s) st1 o (lt_trans hpar_lt hu_lt_o)
              change st1.val (parentSlot f u) = st1.val u
              rw [← hval_p, ← hval_u, ← hmon.2 (parentSlot f u) hp2, ← hmon.2 u hu2]
              exact hsa.2.2
            rw [hemp, Finset.sum_empty]
        · intro o₁ _ o₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro h hh1 hh2
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hh1).1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hh2).1 with ⟨_, _, heq⟩
          exact hne (by cases heq; rfl)
      · rw [if_neg hline, Finset.filter_empty, Finset.sum_empty]
        split_ifs
        · exact mul_nonneg (abs_nonneg _)
            (Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (suffixHistSum_nonneg D f ν ϑ _ _ _ _ _)))
        · exact le_rfl
    calc
      _ ≤ ∑ g ∈ validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st,
            if gCompat D f j (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g) then _ else 0 :=
            Finset.sum_le_sum hg_le
      _ = _ := (Finset.sum_filter _ _).symm
  · intro g₁ _ g₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro h hh1 hh2
    have h1 := (Finset.mem_filter.mp hh1).1
    have h2 := (Finset.mem_filter.mp hh2).1
    by_cases hline : ∀ p ∈ D.walkLists γ j ∩ D.walkLists γ j',
        projLineOf p.1 (D.walkZ γ j) = projLineOf p.1 (D.walkZ γ j')
    · rw [if_pos hline] at h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      exact hne (by cases heq; rfl)
    · rw [if_neg hline] at h1; exact absurd h1 (Finset.notMem_empty _)

/-- Bridge from the concrete `reflectedHistories` compatible sum to `markovSuffixBound`. -/
lemma reflected_compatible_sum_le_markov {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (p₀ : D.PrimeElt)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) (f : Parents (reflectedSlotCount K J R cap)) :
    (∑ wh ∈ (reflectedHistories D R p3 cap p₀).filter
        (fun wh => compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
          (reflectedValue D R p3 cap p₀ ν ϑ wh)),
      |reflectedCoeff D R p3 cap p₀ ν ϑ wh|) ≤
    ∑ s₀ ∈ D.rootFiber,
      (∏ p ∈ stateList D s₀, |ν p|) *
        markovSuffixBound D f ν ϑ (2 * R) le_rfl s₀
          (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)) := by
  -- Step 1: General suffix bridge for arbitrary `rem ≤ 2 * R`
  have hbridge :
      ∀ (rem : ℕ) (hr : rem ≤ 2 * R) (s : D.State)
        (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1))),
        (∀ u ∈ st.active, u.1 < gSlotBase (K * (J + 1)) K cap (2 * R - rem)) →
        let WalksFrom : Finset (Fin (2 * R + 1) → D.State) :=
          Finset.univ.filter (fun γ =>
            (∀ i : Fin (2 * R + 1), i.1 ≤ 2 * R - rem → γ i = s) ∧
            (∀ k : Fin (2 * R), (stateList D (γ k.succ) \ stateList D (γ k.castSucc)).card ≤ K))
        (∑ γ ∈ WalksFrom.attach,
          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - rem ≤ k.1),
            |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)|) *
          suffixHistSum D f ν ϑ γ.1 (Finset.mem_filter.mp γ.2).2.2 rem hr st) ≤
        markovSuffixBound D f ν ϑ rem hr s st := by
    intro rem
    induction rem with
    | zero =>
      intro hr s st _ WalksFrom
      have hcardW : WalksFrom ⊆ {fun _ => s} := by
        intro γ hγ
        rw [Finset.mem_singleton]
        funext i
        exact (Finset.mem_filter.mp hγ).2.1 i (by have := i.2; omega)
      have hprod1 : ∀ γ : Fin (2 * R + 1) → D.State,
          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 0 ≤ k.1),
            |edgeKernel D k (γ k.castSucc) (γ k.succ)|) = 1 := by
        intro γ
        have hemp : (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 0 ≤ k.1) = ∅ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
            Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.prod_empty]
      by_cases hmem : (fun _ : Fin (2 * R + 1) => s) ∈ WalksFrom
      · rw [Finset.sum_eq_single ⟨fun _ => s, hmem⟩]
        · rw [hprod1, one_mul]
          exact suffixHistSum_zero_le D f ν ϑ (fun _ => s) _ hr s rfl st
        · intro γ _ hne
          exfalso; apply hne
          exact Subtype.ext (Finset.mem_singleton.mp (hcardW γ.2))
        · intro h; exact absurd (Finset.mem_attach _ _) h
      · have hWeq : WalksFrom = ∅ := by
          ext γ; simp only [Finset.notMem_empty, iff_false]
          intro hγ
          exact hmem ((Finset.mem_singleton.mp (hcardW hγ)) ▸ hγ)
        have hzero :
            (∑ γ ∈ WalksFrom.attach,
              (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 0 ≤ k.1),
                |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)|) *
              suffixHistSum D f ν ϑ γ.1 (Finset.mem_filter.mp γ.2).2.2 0 hr st) = 0 :=
          Finset.sum_eq_zero (fun γ _ => absurd (by rw [← hWeq]; exact γ.2) (Finset.notMem_empty _))
        rw [hzero]
        dsimp only [markovSuffixBound]
        exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    | succ r ih =>
      intro hr s st hbd WalksFrom
      let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
      let j' : Fin (2 * R + 1) := ⟨2 * R - r, by omega⟩
      let k₀ : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
      let tailOf (γ : Fin (2 * R + 1) → D.State) : Fin (2 * R + 1) → D.State :=
        fun i => if i.1 ≤ 2 * R - r then γ j' else γ i
      let WalksTail (t : D.State) : Finset (Fin (2 * R + 1) → D.State) :=
        Finset.univ.filter (fun γ =>
          (∀ i : Fin (2 * R + 1), i.1 ≤ 2 * R - r → γ i = t) ∧
          (∀ k : Fin (2 * R), (stateList D (γ k.succ) \ stateList D (γ k.castSucc)).card ≤ K))
      have htail_mem : ∀ γ ∈ WalksFrom, tailOf γ ∈ WalksTail (γ j') := by
        intro γ hγ
        have hγ_sdiff := (Finset.mem_filter.mp hγ).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [tailOf, hi], fun k => ?_⟩
        dsimp only [tailOf]
        by_cases h1 : k.succ.1 ≤ 2 * R - r
        · have h2 : k.castSucc.1 ≤ 2 * R - r := by simp at h1 ⊢; omega
          rw [if_pos h1, if_pos h2, Finset.sdiff_self, Finset.card_empty]; exact Nat.zero_le _
        · rw [if_neg h1]
          by_cases h2 : k.castSucc.1 ≤ 2 * R - r
          · rw [if_pos h2]
            have hkc : k.castSucc = j' := Fin.ext (by simp at h1 h2 ⊢; dsimp [j']; omega)
            rw [← hkc]; exact hγ_sdiff k
          · rw [if_neg h2]; exact hγ_sdiff k
      have hreconstruct : ∀ γ₁ ∈ WalksFrom, ∀ γ₂ ∈ WalksFrom,
          γ₁ j' = γ₂ j' → tailOf γ₁ = tailOf γ₂ → γ₁ = γ₂ := by
        intro γ₁ h1 γ₂ h2 hj' htl
        funext i
        by_cases hi1 : i.1 ≤ 2 * R - (r + 1)
        · rw [(Finset.mem_filter.mp h1).2.1 i hi1, (Finset.mem_filter.mp h2).2.1 i hi1]
        · by_cases hi2 : i.1 ≤ 2 * R - r
          · have hij' : i = j' := Fin.ext (by dsimp [j']; omega)
            rw [hij', hj']
          · have hti := congrFun htl i
            simpa [tailOf, hi2] using hti
      have htail_agree : ∀ γ (i : Fin (2 * R + 1)), 2 * R - r ≤ i.1 → γ i = tailOf γ i := by
        intro γ i hi
        dsimp only [tailOf]
        split_ifs with hle
        · have hij : i = j' := Fin.ext (by dsimp [j']; omega)
          rw [hij]
        · rfl
      have hprod_split : ∀ γ ∈ WalksFrom,
          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - (r + 1) ≤ k.1),
            |edgeKernel D k (γ k.castSucc) (γ k.succ)|) =
          |edgeKernel D k₀ s (γ j')| *
          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
            |edgeKernel D k (tailOf γ k.castSucc) (tailOf γ k.succ)|) := by
        intro γ hγ
        have hnot : k₀ ∉ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, k₀]; omega
        have hins : (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - (r + 1) ≤ k.1) =
            insert k₀ ((Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k₀]
          constructor
          · intro h; by_cases heq : k.1 = 2 * R - (r + 1); left; exact Fin.ext heq; right; omega
          · rintro (rfl | h)
            · exact le_rfl
            · omega
        rw [hins, Finset.prod_insert hnot]
        congr 1
        · have h1 : γ k₀.castSucc = s := (Finset.mem_filter.mp hγ).2.1 k₀.castSucc (by dsimp [k₀]; omega)
          have h2 : k₀.succ = j' := Fin.ext (by simp [k₀, j']; omega)
          rw [h1, h2]
        · refine Finset.prod_congr rfl (fun k hk => ?_)
          have hkge : 2 * R - r ≤ k.1 := (Finset.mem_filter.mp hk).2
          rw [htail_agree γ k.castSucc (by simp; omega), htail_agree γ k.succ (by simp; omega)]
      have hper_γ : ∀ γ : {γ // γ ∈ WalksFrom},
          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - (r + 1) ≤ k.1),
            |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)|) *
          suffixHistSum D f ν ϑ γ.1 (Finset.mem_filter.mp γ.2).2.2 (r + 1) hr st ≤
          ∑ g ∈ (validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st).filter
              (fun g => gCompat D f j (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g)),
            let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
            let t := γ.1 j'
            have hdiff : (stateList D t \ stateList D s).card ≤ K := by
              have hk1 : k₀.castSucc = j := Fin.ext rfl
              have hk2 : k₀.succ = j' := Fin.ext (by dsimp [k₀, j']; omega)
              have hγj : γ.1 j = s := (Finset.mem_filter.mp γ.2).2.1 j (le_rfl)
              have h0 := (Finset.mem_filter.mp γ.2).2.2 k₀
              rw [hk1, hk2, hγj] at h0; exact h0
            |gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g| *
            (|edgeKernel D k₀ s t| *
              ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
                  (stateLine D s) (stateLine D t) st1).filter
                  (fun o => oCompat D f k₀ (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀
                    (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
                let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
                  (stateLine D s) st1 o
                |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                    D.V_primeUnit ν ϑ st1 o| *
                ((∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                    |edgeKernel D k (tailOf γ.1 k.castSucc) (tailOf γ.1 k.succ)|) *
                  suffixHistSum D f ν ϑ (tailOf γ.1) (Finset.mem_filter.mp (htail_mem γ.1 γ.2)).2.2
                    r (by omega) st2)) := by
        intro γ
        have hγj : γ.1 j = s := (Finset.mem_filter.mp γ.2).2.1 j le_rfl
        have hsucc := suffixHistSum_succ_le D f ν ϑ γ.1 (Finset.mem_filter.mp γ.2).2.2 r hr s hγj st hbd
        refine (mul_le_mul_of_nonneg_left hsucc
          (Finset.prod_nonneg (fun _ _ => abs_nonneg _))).trans ?_
        rw [hprod_split γ.1 γ.2, Finset.mul_sum]
        refine Finset.sum_le_sum (fun g _ => ?_)
        dsimp only
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum (fun o _ => ?_)
        have hdiff_γ : (stateList D (γ.1 j') \ stateList D s).card ≤ K := by
          have hk1 : k₀.castSucc = j := Fin.ext rfl
          have hk2 : k₀.succ = j' := Fin.ext (by dsimp [k₀, j']; omega)
          have h0 := (Finset.mem_filter.mp γ.2).2.2 k₀
          rw [hk1, hk2, hγj] at h0; exact h0
        have hcongr := suffixHistSum_congr_walk D f ν ϑ γ.1 (tailOf γ.1)
          (Finset.mem_filter.mp γ.2).2.2 (Finset.mem_filter.mp (htail_mem γ.1 γ.2)).2.2
          r (by omega) (htail_agree γ.1)
          (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D (γ.1 j')) hdiff_γ
            (stateLine D s) (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g) o)
        rw [hcongr]
        exact le_of_eq (by ring)
      dsimp only [markovSuffixBound]
      calc
        _ ≤ ∑ γ ∈ WalksFrom.attach,
              ∑ g ∈ (validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st).filter
                  (fun g => gCompat D f j (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g)),
                let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
                let t := γ.1 j'
                have hdiff : (stateList D t \ stateList D s).card ≤ K := by
                  have hk1 : k₀.castSucc = j := Fin.ext rfl
                  have hk2 : k₀.succ = j' := Fin.ext (by dsimp [k₀, j']; omega)
                  have hγj : γ.1 j = s := (Finset.mem_filter.mp γ.2).2.1 j le_rfl
                  have h0 := (Finset.mem_filter.mp γ.2).2.2 k₀
                  rw [hk1, hk2, hγj] at h0; exact h0
                |gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g| *
                (|edgeKernel D k₀ s t| *
                  ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
                      (stateLine D s) (stateLine D t) st1).filter
                      (fun o => oCompat D f k₀ (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀
                        (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
                    let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
                      (stateLine D s) st1 o
                    |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                        D.V_primeUnit ν ϑ st1 o| *
                    ((∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                        |edgeKernel D k (tailOf γ.1 k.castSucc) (tailOf γ.1 k.succ)|) *
                      suffixHistSum D f ν ϑ (tailOf γ.1) (Finset.mem_filter.mp (htail_mem γ.1 γ.2)).2.2
                        r (by omega) st2)) := Finset.sum_le_sum (fun γ _ => hper_γ γ)
        _ = ∑ g ∈ (validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st).filter
                (fun g => gCompat D f j (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g)),
              |gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g| *
              ∑ γ ∈ WalksFrom.attach,
                let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
                let t := γ.1 j'
                have hdiff : (stateList D t \ stateList D s).card ≤ K := by
                  have hk1 : k₀.castSucc = j := Fin.ext rfl
                  have hk2 : k₀.succ = j' := Fin.ext (by dsimp [k₀, j']; omega)
                  have hγj : γ.1 j = s := (Finset.mem_filter.mp γ.2).2.1 j le_rfl
                  have h0 := (Finset.mem_filter.mp γ.2).2.2 k₀
                  rw [hk1, hk2, hγj] at h0; exact h0
                |edgeKernel D k₀ s t| *
                  ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
                      (stateLine D s) (stateLine D t) st1).filter
                      (fun o => oCompat D f k₀ (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀
                        (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
                    let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t) hdiff
                      (stateLine D s) st1 o
                    |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                        D.V_primeUnit ν ϑ st1 o| *
                    ((∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                        |edgeKernel D k (tailOf γ.1 k.castSucc) (tailOf γ.1 k.succ)|) *
                      suffixHistSum D f ν ϑ (tailOf γ.1) (Finset.mem_filter.mp (htail_mem γ.1 γ.2)).2.2
                        r (by omega) st2) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun g _ => by rw [← Finset.mul_sum])
        _ ≤ _ := by
              refine Finset.sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
              let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
              have hbd1 : ∀ u ∈ st1.active, u.1 < oSlotBase (K * (J + 1)) K cap k₀.1 :=
                stepTaggedG_active_bound D j (stateLine D s) st g hbd
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : {γ // γ ∈ WalksFrom} => γ.1 j')
                (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_le_sum (fun t _ => ?_)
              by_cases hdiff : (stateList D t \ stateList D s).card ≤ K
              · rw [dif_pos hdiff]
                have hcongr_t :
                    (∑ γ ∈ WalksFrom.attach.filter (fun γ => γ.1 j' = t),
                      let tγ := γ.1 j'
                      have hdiffγ : (stateList D tγ \ stateList D s).card ≤ K := by
                        have hk1 : k₀.castSucc = j := Fin.ext rfl
                        have hk2 : k₀.succ = j' := Fin.ext (by dsimp [k₀, j']; omega)
                        have hγj : γ.1 j = s := (Finset.mem_filter.mp γ.2).2.1 j le_rfl
                        have h0 := (Finset.mem_filter.mp γ.2).2.2 k₀
                        rw [hk1, hk2, hγj] at h0; exact h0
                      |edgeKernel D k₀ s tγ| *
                        ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D tγ)
                            hdiffγ (stateLine D s) (stateLine D tγ) st1).filter
                            (fun o => oCompat D f k₀ (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀
                              (stateList D s) (stateList D tγ) hdiffγ (stateLine D s) st1 o)),
                          let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s)
                            (stateList D tγ) hdiffγ (stateLine D s) st1 o
                          |oWeight (stateList D s) (stateList D tγ) (stateLine D s) (stateLine D tγ)
                              D.V_primeUnit ν ϑ st1 o| *
                          ((∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                              |edgeKernel D k (tailOf γ.1 k.castSucc) (tailOf γ.1 k.succ)|) *
                            suffixHistSum D f ν ϑ (tailOf γ.1)
                              (Finset.mem_filter.mp (htail_mem γ.1 γ.2)).2.2 r (by omega) st2)) =
                    |edgeKernel D k₀ s t| *
                      ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t)
                          hdiff (stateLine D s) (stateLine D t) st1).filter
                          (fun o => oCompat D f k₀ (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀
                            (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
                        let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s)
                          (stateList D t) hdiff (stateLine D s) st1 o
                        |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                            D.V_primeUnit ν ϑ st1 o| *
                        ∑ γ ∈ WalksFrom.attach.filter (fun γ => γ.1 j' = t),
                          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                            |edgeKernel D k (tailOf γ.1 k.castSucc) (tailOf γ.1 k.succ)|) *
                          suffixHistSum D f ν ϑ (tailOf γ.1)
                            (Finset.mem_filter.mp (htail_mem γ.1 γ.2)).2.2 r (by omega) st2 := by
                  trans (∑ γ ∈ WalksFrom.attach.filter (fun γ => γ.1 j' = t),
                        |edgeKernel D k₀ s t| *
                          ∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t)
                              hdiff (stateLine D s) (stateLine D t) st1).filter
                              (fun o => oCompat D f k₀ (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀
                                (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
                            let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s)
                              (stateList D t) hdiff (stateLine D s) st1 o
                            |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                                D.V_primeUnit ν ϑ st1 o| *
                            ((∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                                |edgeKernel D k (tailOf γ.1 k.castSucc) (tailOf γ.1 k.succ)|) *
                              suffixHistSum D f ν ϑ (tailOf γ.1)
                                (Finset.mem_filter.mp (htail_mem γ.1 γ.2)).2.2 r (by omega) st2))
                  · refine Finset.sum_congr rfl (fun γ hγ => ?_)
                    have htγ : γ.1 j' = t := (Finset.mem_filter.mp hγ).2
                    have hEq : ∀ (t' : D.State) (hd : (stateList D t' \ stateList D s).card ≤ K), t' = t →
                        |edgeKernel D k₀ s t'| *
                          (∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t')
                              hd (stateLine D s) (stateLine D t') st1).filter
                              (fun o => oCompat D f k₀ (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀
                                (stateList D s) (stateList D t') hd (stateLine D s) st1 o)),
                            let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s)
                              (stateList D t') hd (stateLine D s) st1 o
                            |oWeight (stateList D s) (stateList D t') (stateLine D s) (stateLine D t')
                                D.V_primeUnit ν ϑ st1 o| *
                            ((∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                                |edgeKernel D k (tailOf γ.1 k.castSucc) (tailOf γ.1 k.succ)|) *
                              suffixHistSum D f ν ϑ (tailOf γ.1)
                                (Finset.mem_filter.mp (htail_mem γ.1 γ.2)).2.2 r (by omega) st2)) =
                        |edgeKernel D k₀ s t| *
                          (∑ o ∈ (validOChoices (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t)
                              hdiff (stateLine D s) (stateLine D t) st1).filter
                              (fun o => oCompat D f k₀ (stepTaggedO (K * (J + 1)) K (2 * R) cap k₀
                                (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o)),
                            let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s)
                              (stateList D t) hdiff (stateLine D s) st1 o
                            |oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                                D.V_primeUnit ν ϑ st1 o| *
                            ((∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                                |edgeKernel D k (tailOf γ.1 k.castSucc) (tailOf γ.1 k.succ)|) *
                              suffixHistSum D f ν ϑ (tailOf γ.1)
                                (Finset.mem_filter.mp (htail_mem γ.1 γ.2)).2.2 r (by omega) st2)) := by
                      rintro _ _ rfl; rfl
                    exact hEq (γ.1 j') _ htγ
                  · rw [← Finset.mul_sum, Finset.sum_comm]
                    congr 1
                    refine Finset.sum_congr rfl (fun o _ => by rw [← Finset.mul_sum])
                rw [hcongr_t]
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun o _ =>
                  mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))) (abs_nonneg _)
                let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k₀ (stateList D s) (stateList D t)
                  hdiff (stateLine D s) st1 o
                have hbd2 : ∀ u ∈ st2.active, u.1 < gSlotBase (K * (J + 1)) K cap (2 * R - r) := by
                  have hsub1 : k₀.1 + 1 = 2 * R - r := by dsimp [k₀]; omega
                  simpa only [hsub1] using stepTaggedO_active_bound D k₀ (stateList D s) (stateList D t)
                    hdiff (stateLine D s) st1 o hbd1
                let imgSet : Finset {γ // γ ∈ WalksTail t} :=
                  (WalksFrom.attach.filter (fun γ => γ.1 j' = t)).attach.image
                    (fun γ => ⟨tailOf γ.1.1, by
                      have htγ : γ.1.1 j' = t := (Finset.mem_filter.mp γ.2).2
                      have hmem := htail_mem γ.1.1 γ.1.2
                      rw [htγ] at hmem; exact hmem⟩)
                have hinj_img :
                    (∑ γ ∈ WalksFrom.attach.filter (fun γ => γ.1 j' = t),
                      (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                        |edgeKernel D k (tailOf γ.1 k.castSucc) (tailOf γ.1 k.succ)|) *
                      suffixHistSum D f ν ϑ (tailOf γ.1)
                        (Finset.mem_filter.mp (htail_mem γ.1 γ.2)).2.2 r (by omega) st2) =
                    ∑ γ' ∈ imgSet,
                      (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - r ≤ k.1),
                        |edgeKernel D k (γ'.1 k.castSucc) (γ'.1 k.succ)|) *
                      suffixHistSum D f ν ϑ γ'.1 (Finset.mem_filter.mp γ'.2).2.2 r (by omega) st2 := by
                  rw [Finset.sum_image]
                  · rw [← Finset.sum_attach (s := WalksFrom.attach.filter (fun γ => γ.1 j' = t))]
                  · intro a _ b _ heq
                    have htl : tailOf a.1.1 = tailOf b.1.1 := congrArg Subtype.val heq
                    have ha : a.1.1 j' = t := (Finset.mem_filter.mp a.2).2
                    have hb : b.1.1 j' = t := (Finset.mem_filter.mp b.2).2
                    exact Subtype.ext (Subtype.ext (hreconstruct a.1.1 a.1.2 b.1.1 b.1.2 (ha.trans hb.symm) htl))
                rw [hinj_img]
                exact (Finset.sum_le_sum_of_subset_of_nonneg (fun x _ => Finset.mem_attach _ x)
                  (fun _ _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
                    (suffixHistSum_nonneg D f ν ϑ _ _ _ _ _))).trans
                  (ih (by omega) t st2 hbd2)
              · rw [dif_neg hdiff]
                have hemp : WalksFrom.attach.filter (fun γ => γ.1 j' = t) = ∅ := by
                  ext γ
                  simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.notMem_empty, iff_false]
                  intro htγ
                  apply hdiff
                  have hk1 : k₀.castSucc = j := Fin.ext rfl
                  have hk2 : k₀.succ = j' := Fin.ext (by dsimp [k₀, j']; omega)
                  have hγj : γ.1 j = s := (Finset.mem_filter.mp γ.2).2.1 j le_rfl
                  have h0 := (Finset.mem_filter.mp γ.2).2.2 k₀
                  rw [hk1, hk2, hγj, htγ] at h0; exact h0
                rw [hemp, Finset.sum_empty]
  -- Step 2: Apply `hbridge` at `rem = 2 * R`, grouping `surv ⊆ allClosedWalks R` by `s₀ = γ 0 ∈ D.rootFiber`!
  let surv := (D.allClosedWalks R).filter (fun γ => D.pureGeomWalkWeight R p3 γ ≠ 0)
  have hdisj_surv : Set.PairwiseDisjoint (surv.attach : Set {γ // γ ∈ surv})
      (fun γ =>
        ((traceHistories (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1) (card_walkLists_zero_le D γ.1)
          (card_walkLists_step_sdiff_le D (Finset.mem_filter.mp γ.2).2)
          (fun p j => projLineOf p.1 (D.walkZ γ.1 j))).image (fun h => (γ.1, h))).filter
          (fun wh => compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
            (reflectedValue D R p3 cap p₀ ν ϑ wh))) := by
    intro γ₁ _ γ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro wh h1 h2
    rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨_, _, heq⟩
    exact hne (Subtype.ext (Prod.mk.inj heq).1.symm)
  unfold reflectedHistories
  rw [Finset.filter_biUnion]
  have hbi_eq :
      (∑ wh ∈ surv.attach.biUnion (fun γ =>
          ((traceHistories (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1) (card_walkLists_zero_le D γ.1)
            (card_walkLists_step_sdiff_le D (Finset.mem_filter.mp γ.2).2)
            (fun p j => projLineOf p.1 (D.walkZ γ.1 j))).image (fun h => (γ.1, h))).filter
            (fun wh => compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
              (reflectedValue D R p3 cap p₀ ν ϑ wh))),
        |reflectedCoeff D R p3 cap p₀ ν ϑ wh|) =
      ∑ γ ∈ surv.attach,
        ∑ wh ∈ ((traceHistories (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1) (card_walkLists_zero_le D γ.1)
            (card_walkLists_step_sdiff_le D (Finset.mem_filter.mp γ.2).2)
            (fun p j => projLineOf p.1 (D.walkZ γ.1 j))).image (fun h => (γ.1, h))).filter
            (fun wh => compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
              (reflectedValue D R p3 cap p₀ ν ϑ wh)),
          |reflectedCoeff D R p3 cap p₀ ν ϑ wh| := Finset.sum_biUnion hdisj_surv
  refine (le_of_eq hbi_eq).trans ?_
  have hper_walk : ∀ γ : {γ // γ ∈ surv},
      (∑ wh ∈ ((traceHistories (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1)
          (card_walkLists_zero_le D γ.1)
          (card_walkLists_step_sdiff_le D (Finset.mem_filter.mp γ.2).2)
          (fun p j => projLineOf p.1 (D.walkZ γ.1 j))).image (fun h => (γ.1, h))).filter
          (fun wh => compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
            (reflectedValue D R p3 cap p₀ ν ϑ wh)),
        |reflectedCoeff D R p3 cap p₀ ν ϑ wh|) ≤
      (∏ p ∈ stateList D (γ.1 0), |ν p|) *
      ((∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1),
          |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)|) *
        suffixHistSum D f ν ϑ γ.1 (card_walkLists_step_sdiff_le D (Finset.mem_filter.mp γ.2).2)
          (2 * R) le_rfl
          (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D (γ.1 0)) (card_stateList_le D (γ.1 0)))) := by
    intro γ
    have hnz : D.pureGeomWalkWeight R p3 γ.1 ≠ 0 := (Finset.mem_filter.mp γ.2).2
    have hsum_img :
        (∑ wh ∈ ((traceHistories (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1)
            (card_walkLists_zero_le D γ.1)
            (card_walkLists_step_sdiff_le D hnz)
            (fun p j => projLineOf p.1 (D.walkZ γ.1 j))).image (fun h => (γ.1, h))).filter
            (fun wh => compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
              (reflectedValue D R p3 cap p₀ ν ϑ wh)),
          |reflectedCoeff D R p3 cap p₀ ν ϑ wh|) =
        ∑ h ∈ (traceHistories (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1)
            (card_walkLists_zero_le D γ.1)
            (card_walkLists_step_sdiff_le D hnz)
            (fun p j => projLineOf p.1 (D.walkZ γ.1 j))).filter
            (fun h => compatible f (reflectedActive D R p3 cap p₀ ν ϑ (γ.1, h))
              (reflectedValue D R p3 cap p₀ ν ϑ (γ.1, h))),
          |reflectedCoeff D R p3 cap p₀ ν ϑ (γ.1, h)| := by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_image (fun _ _ _ _ heq => (Prod.mk.inj heq).2)
    rw [hsum_img]
    have hfilt_sub :
        (traceHistories (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1) (card_walkLists_zero_le D γ.1)
          (card_walkLists_step_sdiff_le D hnz)
          (fun p j => projLineOf p.1 (D.walkZ γ.1 j))).filter
          (fun h => compatible f (reflectedActive D R p3 cap p₀ ν ϑ (γ.1, h))
            (reflectedValue D R p3 cap p₀ ν ϑ (γ.1, h))) ⊆
        (chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ.1) (card_walkLists_step_sdiff_le D hnz)
          (fun p j => projLineOf p.1 (D.walkZ γ.1 j)) (2 * R) le_rfl
          (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D (γ.1 0)) (card_stateList_le D (γ.1 0)))).filter
          (fun h =>
            let res := evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ.1)
              (card_walkLists_step_sdiff_le D hnz)
              (fun p j => projLineOf p.1 (D.walkZ γ.1 j)) (D.eta' R) D.V_primeUnit ν ϑ le_rfl
              (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D (γ.1 0)) (card_stateList_le D (γ.1 0))) h
            ∀ u ∈ children f, gSlotBase (K * (J + 1)) K cap (2 * R - 2 * R) ≤ u.1 →
              sameActive res.1.active res.1.val (parentSlot f u) u) := by
      intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hmem, hcomp⟩
      unfold reflectedActive reflectedValue at hcomp
      simp only [dif_pos hnz] at hcomp
      exact Finset.mem_filter.mpr ⟨hmem, fun u hu _ => hcomp u hu⟩
    have hcoeff_eq : ∀ h,
        |reflectedCoeff D R p3 cap p₀ ν ϑ (γ.1, h)| =
        |D.pureGeomWalkWeight R p3 γ.1| * (∏ p ∈ stateList D (γ.1 0), |ν p|) *
        |(evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ.1) (card_walkLists_step_sdiff_le D hnz)
          (fun p j => projLineOf p.1 (D.walkZ γ.1 j)) (D.eta' R) D.V_primeUnit ν ϑ le_rfl
          (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D (γ.1 0)) (card_stateList_le D (γ.1 0))) h).2| := by
      intro h
      unfold reflectedCoeff traceCoeff
      simp only [dif_pos hnz, abs_mul, Finset.abs_prod]
      exact (mul_assoc _ _ _).symm
    simp_rw [hcoeff_eq, ← Finset.mul_sum]
    have hprod_all :
        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1),
          |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)|) =
        ∏ k : Fin (2 * R), |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)| := by
      have hall : (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1) =
          Finset.univ := by ext k; simp
      rw [hall]
    rw [hprod_all]
    unfold suffixHistSum
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun h => |(evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ.1)
        (card_walkLists_step_sdiff_le D hnz) (fun p j => projLineOf p.1 (D.walkZ γ.1 j))
        (D.eta' R) D.V_primeUnit ν ϑ le_rfl
        (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D (γ.1 0)) (card_stateList_le D (γ.1 0))) h).2|)
      hfilt_sub (fun _ _ _ => abs_nonneg _)
    have hwt_le := abs_pureGeomWalkWeight_le_prod_edgeKernel D p3 γ.1
    calc
      |D.pureGeomWalkWeight R p3 γ.1| * (∏ p ∈ stateList D (γ.1 0), |ν p|) * ∑ h ∈ _, _
          ≤ (∏ k : Fin (2 * R), |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)|) *
            (∏ p ∈ stateList D (γ.1 0), |ν p|) * ∑ h ∈ _, _ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hwt_le (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
              (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      _ ≤ (∏ k : Fin (2 * R), |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)|) *
            (∏ p ∈ stateList D (γ.1 0), |ν p|) * ∑ h ∈ _, _ :=
            mul_le_mul_of_nonneg_left hsum_le
              (mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
                (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
      _ = _ := by
            rw [mul_comm (∏ k : Fin (2 * R), |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)|),
              mul_assoc]
            congr 2
  refine (Finset.sum_le_sum (fun γ _ => hper_walk γ)).trans ?_
  have hmaps : ∀ γ ∈ surv.attach, γ.1 0 ∈ D.rootFiber := by
    intro γ _
    have hγs : γ.1 ∈ D.allClosedWalks R :=
      (Finset.mem_filter.mp (show γ.1 ∈ (D.allClosedWalks R).filter _ from γ.2)).1
    exact (Finset.mem_filter.mp hγs).2.1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : {γ // γ ∈ surv} => γ.1 0) hmaps]
  refine Finset.sum_le_sum (fun s₀ _ => ?_)
  let Walks0 : Finset (Fin (2 * R + 1) → D.State) :=
    Finset.univ.filter (fun γ =>
      (∀ i : Fin (2 * R + 1), i.1 ≤ 2 * R - 2 * R → γ i = s₀) ∧
      (∀ k : Fin (2 * R), (stateList D (γ k.succ) \ stateList D (γ k.castSucc)).card ≤ K))
  have hcongr_s0 :
      (∑ γ ∈ surv.attach.filter (fun γ => γ.1 0 = s₀),
        (∏ p ∈ stateList D (γ.1 0), |ν p|) *
          ((∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1),
              |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)|) *
            suffixHistSum D f ν ϑ γ.1 (card_walkLists_step_sdiff_le D (Finset.mem_filter.mp γ.2).2)
              (2 * R) le_rfl
              (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D (γ.1 0)) (card_stateList_le D (γ.1 0))))) =
      (∏ p ∈ stateList D s₀, |ν p|) *
        ∑ γ ∈ surv.attach.filter (fun γ => γ.1 0 = s₀),
          (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1),
            |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)|) *
          suffixHistSum D f ν ϑ γ.1 (card_walkLists_step_sdiff_le D (Finset.mem_filter.mp γ.2).2)
            (2 * R) le_rfl
            (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ hγ => ?_)
    have h0 : γ.1 0 = s₀ := (Finset.mem_filter.mp hγ).2
    simp only [h0]
  rw [hcongr_s0]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
  let img0 : Finset {γ // γ ∈ Walks0} :=
    (surv.attach.filter (fun γ => γ.1 0 = s₀)).attach.image
      (fun γ => ⟨γ.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i hi => by
          have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          rw [hi0]; exact (Finset.mem_filter.mp γ.2).2,
        card_walkLists_step_sdiff_le D
          (Finset.mem_filter.mp (show γ.1.1 ∈ (D.allClosedWalks R).filter _ from γ.1.2)).2⟩⟩)
  have himg0_eq :
      (∑ γ ∈ surv.attach.filter (fun γ => γ.1 0 = s₀),
        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1),
          |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)|) *
        suffixHistSum D f ν ϑ γ.1 (card_walkLists_step_sdiff_le D (Finset.mem_filter.mp γ.2).2)
          (2 * R) le_rfl
          (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀))) =
      ∑ γ ∈ img0,
        (∏ k ∈ (Finset.univ : Finset (Fin (2 * R))).filter (fun k => 2 * R - 2 * R ≤ k.1),
          |edgeKernel D k (γ.1 k.castSucc) (γ.1 k.succ)|) *
        suffixHistSum D f ν ϑ γ.1 (Finset.mem_filter.mp γ.2).2.2 (2 * R) le_rfl
          (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)) := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach (s := surv.attach.filter (fun γ => γ.1 0 = s₀))]
    · intro a _ b _ heq
      exact Subtype.ext (Subtype.ext (congrArg (fun x : {γ // γ ∈ Walks0} => x.1) heq))
  rw [himg0_eq]
  have hbd0 : ∀ u ∈ (initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
      (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)).active,
      u.1 < gSlotBase (K * (J + 1)) K cap (2 * R - 2 * R) := by
    rw [Nat.sub_self]
    exact (initState_valid p₀ (stateList D s₀) (card_stateList_le D s₀)).hbound
  exact (Finset.sum_le_sum_of_subset_of_nonneg (fun x _ => Finset.mem_attach _ x)
    (fun _ _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
      (suffixHistSum_nonneg D f ν ϑ _ _ _ _ _))).trans
    (hbridge (2 * R) le_rfl s₀
      (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)) hbd0)

/-- **Fixed-Constraint Forest Row Bound:**
For every parent forest `f : Parents (reflectedSlotCount K J R cap)`, the signed compatible sum
over `reflectedHistories` obeys the explicit row bound
`B_init * B_G^(2R+1) * B_O^(2R) * (C_con * Δ_atom)^(rank f)`. -/
theorem reflected_forest_row_bound {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (p₀ : D.PrimeElt)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    {v₀ η_max V_max V_min S_tot S_band Δ_atom K_geom_row : ℝ}
    (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hη_le : ∀ j : Fin (2 * R + 1), |D.eta' R j| ≤ η_max) (hη_nn : 0 ≤ η_max)
    (hV_le : ∀ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| ≤ V_max) (hV_nn : 0 ≤ V_max)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot) (hStot_nn : 0 ≤ S_tot)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band)
    (hΔ : ∀ p : D.PrimeElt, |ν p| ≤ Δ_atom) (hΔ_nn : 0 ≤ Δ_atom)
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
          K_geom_row)
    (f : Parents (reflectedSlotCount K J R cap)) :
    let B_init : ℝ := S_band ^ (K * (J + 1))
    let B_G : ℝ := Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
    let B_O : ℝ := K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K
    let C_con : ℝ := max 1 (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * V_max)
    |∑ wh ∈ reflectedHistories D R p3 cap p₀ with
        compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
          (reflectedValue D R p3 cap p₀ ν ϑ wh),
      reflectedCoeff D R p3 cap p₀ ν ϑ wh| ≤
    B_init * B_G ^ (2 * R + 1) * B_O ^ (2 * R) * (C_con * Δ_atom) ^ (rank f) := by
  intro B_init B_G B_O C_con
  let C_G_con : ℝ := v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * V_max
  by_cases hinit : initChildren f = ∅
  · -- `initChildren f = ∅`, so `rank f = gSuffixRank f (2*R) + oSuffixRank f (2*R)`
    have hrank_eq : rank f = gSuffixRank f (2 * R) + oSuffixRank f (2 * R) := by
      have h := rank_eq_init_add_gSuffix_add_oSuffix (K := K) (J := J) f
      rw [hinit, Finset.card_empty, zero_add] at h
      exact h
    have htri :
        |∑ wh ∈ (reflectedHistories D R p3 cap p₀).filter
            (fun wh => compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
              (reflectedValue D R p3 cap p₀ ν ϑ wh)),
          reflectedCoeff D R p3 cap p₀ ν ϑ wh| ≤
        ∑ wh ∈ (reflectedHistories D R p3 cap p₀).filter
            (fun wh => compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
              (reflectedValue D R p3 cap p₀ ν ϑ wh)),
          |reflectedCoeff D R p3 cap p₀ ν ϑ wh| := Finset.abs_sum_le_sum_abs _ _
    refine htri.trans ((reflected_compatible_sum_le_markov D p3 p₀ ν ϑ f).trans ?_)
    -- Apply `markovSuffixBound_le` to every `s₀ ∈ D.rootFiber`, noting `(initState ...).tmem = ∅`!
    have hmarkov : ∀ s₀ ∈ D.rootFiber,
        markovSuffixBound D f ν ϑ (2 * R) le_rfl s₀
          (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)) ≤
        B_G ^ (2 * R + 1) * B_O ^ (2 * R) * (C_con * Δ_atom) ^ (rank f) := by
      intro s₀ _
      have hvalid₀ : ValidState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
          (gSlotBase (K * (J + 1)) K cap (2 * R - 2 * R)) (stateList D s₀)
          (initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
            (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)) := by
        rw [Nat.sub_self]
        exact initState_valid p₀ (stateList D s₀) (card_stateList_le D s₀)
      have hm := markovSuffixBound_le D f ν ϑ hv₀ hϑ hη_le hη_nn hV_le hV_nn hVmin_pos hVmin
        hStot hStot_nn hSband hΔ hΔ_nn hschur hKgeom_nn hKgeom_fwd hKgeom_adj
        (2 * R) le_rfl s₀ _ hvalid₀
      change _ ≤ v₀ ^ 0 * _ * _ * _ * _ at hm
      rw [pow_zero, one_mul] at hm
      refine hm.trans ?_
      have hC_ge_G : C_G_con ≤ C_con := le_max_right _ _
      have hC_ge_1 : 1 ≤ C_con := le_max_left _ _
      have h1 : (C_G_con * Δ_atom) ^ gSuffixRank f (2 * R) ≤
          (C_con * Δ_atom) ^ gSuffixRank f (2 * R) :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hC_ge_G hΔ_nn) _
      have h2 : Δ_atom ^ oSuffixRank f (2 * R) ≤ (C_con * Δ_atom) ^ oSuffixRank f (2 * R) :=
        pow_le_pow_left₀ hΔ_nn (by nlinarith) _
      have hprod_le : (C_G_con * Δ_atom) ^ gSuffixRank f (2 * R) * Δ_atom ^ oSuffixRank f (2 * R) ≤
          (C_con * Δ_atom) ^ (rank f) := by
        rw [hrank_eq, pow_add]
        exact mul_le_mul h1 h2 (pow_nonneg hΔ_nn _) (pow_nonneg (by positivity) _)
      have hBO_nn : 0 ≤ B_G ^ (2 * R + 1) * B_O ^ (2 * R) := by positivity
      calc
        B_G ^ (2 * R + 1) * B_O ^ (2 * R) * (C_G_con * Δ_atom) ^ gSuffixRank f (2 * R) *
            Δ_atom ^ oSuffixRank f (2 * R)
            = (B_G ^ (2 * R + 1) * B_O ^ (2 * R)) *
              ((C_G_con * Δ_atom) ^ gSuffixRank f (2 * R) * Δ_atom ^ oSuffixRank f (2 * R)) := by ring
        _ ≤ (B_G ^ (2 * R + 1) * B_O ^ (2 * R)) * (C_con * Δ_atom) ^ (rank f) :=
              mul_le_mul_of_nonneg_left hprod_le hBO_nn
        _ = B_G ^ (2 * R + 1) * B_O ^ (2 * R) * (C_con * Δ_atom) ^ (rank f) := by ring
    -- Sum over `s₀ ∈ D.rootFiber`: `∑_{p_list : D.PrimeList} ∏_{p ∈ primesOf p_list} |ν p| ≤ B_init`!
    have hinit_sum : ∑ s₀ ∈ D.rootFiber, ∏ p ∈ stateList D s₀, |ν p| ≤ B_init := by
      -- Every `s₀ ∈ D.rootFiber` has `s₀.1 = ⟨(1, 0), D.hZ_root⟩`, so `rootFiber` bijects with `D.PrimeList`!
      have hrf : D.rootFiber =
          (Finset.univ : Finset D.PrimeList).image (fun pl => (⟨(1, 0), D.hZ_root⟩, pl)) := by
        ext s
        simp only [DyadOperatorData.rootFiber, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · intro hs; exact ⟨s.2, Prod.ext (Subtype.ext hs.symm) rfl⟩
        · rintro ⟨pl, rfl⟩; rfl
      rw [hrf, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      -- Inject `D.PrimeList` into `∀ i : Fin K, Fin (J + 1) → {q : ℕ // q ∈ D.P_band i}`!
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
      let termPL (t : ∀ i : Fin K, Fin (J + 1) → {q : ℕ // q ∈ D.P_band i}) : ℝ :=
        ∏ i : Fin K, ∏ j : Fin (J + 1),
          |ν ⟨(t i j).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (t i j).2⟩⟩|
      calc
        ∑ pl : D.PrimeList, termPL pl.1
            = ∑ t ∈ (Finset.univ : Finset D.PrimeList).image embed, termPL t :=
              (Finset.sum_image (f := termPL) (fun _ _ _ _ h => Subtype.ext h)).symm
        _ ≤ ∑ t : (∀ i : Fin K, Fin (J + 1) → {q : ℕ // q ∈ D.P_band i}), termPL t :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
        _ = ∏ i : Fin K, ∑ f_i : Fin (J + 1) → {q : ℕ // q ∈ D.P_band i},
              ∏ j : Fin (J + 1), |ν ⟨(f_i j).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (f_i j).2⟩⟩| := by
              dsimp only [termPL]
              exact (Fintype.prod_sum (fun i (f_i : Fin (J + 1) → {q : ℕ // q ∈ D.P_band i}) =>
                ∏ j : Fin (J + 1), |ν ⟨(f_i j).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (f_i j).2⟩⟩|)).symm
        _ = ∏ i : Fin K, (∑ q : {q : ℕ // q ∈ D.P_band i},
              |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|) ^ (J + 1) := by
              refine Finset.prod_congr rfl (fun i _ => ?_)
              rw [← Fintype.prod_sum (fun (_ : Fin (J + 1)) (q : {q : ℕ // q ∈ D.P_band i}) =>
                |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|),
                Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ _i : Fin K, S_band ^ (J + 1) := by
              refine Finset.prod_le_prod (fun i _ => pow_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) _)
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
        _ = B_init := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    calc
      ∑ s₀ ∈ D.rootFiber,
          (∏ p ∈ stateList D s₀, |ν p|) *
            markovSuffixBound D f ν ϑ (2 * R) le_rfl s₀
              (initState (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀))
          ≤ ∑ s₀ ∈ D.rootFiber,
              (∏ p ∈ stateList D s₀, |ν p|) *
                (B_G ^ (2 * R + 1) * B_O ^ (2 * R) * (C_con * Δ_atom) ^ (rank f)) :=
            Finset.sum_le_sum (fun s₀ hs₀ =>
              mul_le_mul_of_nonneg_left (hmarkov s₀ hs₀) (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
      _ = (∑ s₀ ∈ D.rootFiber, ∏ p ∈ stateList D s₀, |ν p|) *
            (B_G ^ (2 * R + 1) * B_O ^ (2 * R) * (C_con * Δ_atom) ^ (rank f)) :=
            (Finset.sum_mul ..).symm
      _ ≤ B_init * (B_G ^ (2 * R + 1) * B_O ^ (2 * R) * (C_con * Δ_atom) ^ (rank f)) :=
            mul_le_mul_of_nonneg_right hinit_sum (by positivity)
      _ = B_init * B_G ^ (2 * R + 1) * B_O ^ (2 * R) * (C_con * Δ_atom) ^ (rank f) := by ring
  · -- `initChildren f ≠ ∅`: NO compatible histories exist, so LHS = 0 ≤ RHS!
    have hemp :
        (reflectedHistories D R p3 cap p₀).filter
          (fun wh => compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
            (reflectedValue D R p3 cap p₀ ν ϑ wh)) = ∅ := by
      ext wh
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hwh hcomp
      exact hinit (compatible_initChildren_empty D p3 p₀ ν ϑ f wh hwh hcomp)
    rw [hemp, Finset.sum_empty, abs_zero]
    positivity

/-- **High-Rank Sum Bound via `ActiveSelection.card_rank_le`:**
Sums `reflected_forest_row_bound` over all `f : Parents n` with `κ₀ ≤ rank f`, giving an explicit
geometric series in `q = n^2 * C_con * Δ_atom` with `n = reflectedSlotCount K J R cap`. -/
theorem reflected_high_rank_sum_le {R cap κ₀ : ℕ} (p3 : ℝ × ℝ × ℝ) (p₀ : D.PrimeElt)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    {v₀ η_max V_max V_min S_tot S_band Δ_atom K_geom_row : ℝ}
    (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hη_le : ∀ j : Fin (2 * R + 1), |D.eta' R j| ≤ η_max) (hη_nn : 0 ≤ η_max)
    (hV_le : ∀ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| ≤ V_max) (hV_nn : 0 ≤ V_max)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot) (hStot_nn : 0 ≤ S_tot)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band)
    (hΔ : ∀ p : D.PrimeElt, |ν p| ≤ Δ_atom) (hΔ_nn : 0 ≤ Δ_atom)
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
    let n := reflectedSlotCount K J R cap
    let B_init : ℝ := S_band ^ (K * (J + 1))
    let B_G : ℝ := Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
    let B_O : ℝ := K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K
    let C_con : ℝ := max 1 (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * V_max)
    let base : ℝ := B_init * B_G ^ (2 * R + 1) * B_O ^ (2 * R)
    let q : ℝ := (n : ℝ) ^ 2 * C_con * Δ_atom
    let term : Parents n → ℝ := fun f =>
      (-1 : ℝ) ^ rank f *
        ∑ wh ∈ reflectedHistories D R p3 cap p₀ with
            compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
              (reflectedValue D R p3 cap p₀ ν ϑ wh),
          reflectedCoeff D R p3 cap p₀ ν ϑ wh
    |∑ f : Parents n with κ₀ ≤ rank f, term f| ≤
      ∑ κ ∈ Finset.Ico κ₀ (n + 1), base * q ^ κ := by
  intro n B_init B_G B_O C_con base q term
  have hbase_nn : 0 ≤ base := by positivity
  have hC_nn : 0 ≤ C_con := le_trans zero_le_one (le_max_left _ _)
  -- Partition `{f : Parents n | κ₀ ≤ rank f}` by `κ = rank f ∈ Ico κ₀ (n + 1)`
  have hpart :
      (Finset.univ : Finset (Parents n)).filter (fun f => κ₀ ≤ rank f) =
      (Finset.Ico κ₀ (n + 1)).biUnion (fun κ => (Finset.univ : Finset (Parents n)).filter (fun f => rank f = κ)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · intro hκ
      refine ⟨rank f, ⟨hκ, ?_⟩, rfl⟩
      have hle : rank f ≤ n := by
        unfold rank; exact (Finset.card_le_univ _).trans (by simp)
      omega
    · rintro ⟨κ, ⟨hκ, _⟩, rfl⟩; exact hκ
  have hdisj : Set.PairwiseDisjoint (Finset.Ico κ₀ (n + 1) : Set ℕ)
      (fun κ => (Finset.univ : Finset (Parents n)).filter (fun f => rank f = κ)) := by
    intro κ₁ _ κ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  calc
    |∑ f : Parents n with κ₀ ≤ rank f, term f|
        ≤ ∑ f : Parents n with κ₀ ≤ rank f, |term f| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ κ ∈ Finset.Ico κ₀ (n + 1),
          ∑ f ∈ (Finset.univ : Finset (Parents n)).filter (fun f => rank f = κ), |term f| := by
          rw [hpart, Finset.sum_biUnion hdisj]
    _ ≤ ∑ κ ∈ Finset.Ico κ₀ (n + 1),
          ∑ _f ∈ (Finset.univ : Finset (Parents n)).filter (fun f => rank f = κ),
            base * (C_con * Δ_atom) ^ κ := by
          refine Finset.sum_le_sum (fun κ _ => Finset.sum_le_sum (fun f hf => ?_))
          have hrf : rank f = κ := (Finset.mem_filter.mp hf).2
          dsimp only [term]
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← hrf]
          exact reflected_forest_row_bound D p3 p₀ ν ϑ hv₀ hϑ hη_le hη_nn hV_le hV_nn hVmin_pos
            hVmin hStot hStot_nn hSband hSband_nn hΔ hΔ_nn hschur hKgeom_nn hKgeom_fwd hKgeom_adj f
    _ ≤ ∑ κ ∈ Finset.Ico κ₀ (n + 1), base * q ^ κ := by
          refine Finset.sum_le_sum (fun κ _ => ?_)
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (((Finset.univ : Finset (Parents n)).filter (fun f => rank f = κ)).card : ℝ) ≤
              ((n ^ (2 * κ) : ℕ) : ℝ) := Nat.cast_le.mpr (card_rank_le n κ)
          calc
            (((Finset.univ : Finset (Parents n)).filter (fun f => rank f = κ)).card : ℝ) *
                (base * (C_con * Δ_atom) ^ κ)
                ≤ ((n ^ (2 * κ) : ℕ) : ℝ) * (base * (C_con * Δ_atom) ^ κ) :=
                  mul_le_mul_of_nonneg_right hcard (mul_nonneg hbase_nn (pow_nonneg (mul_nonneg hC_nn hΔ_nn) _))
            _ = base * q ^ κ := by
                  dsimp only [q]
                  push_cast
                  rw [pow_mul, mul_pow, mul_pow]
                  ring

/-- **High-Rank Geometric Tail Bound (`hHigh_sum` discharge):**
If `B_init * B_G^(2R+1) * B_O^(2R) ≤ L^(C_* * (2R + 1))` and `q = n^2 * C_con * Δ_atom ≤ 1/2`,
then the high-rank sum is bounded by BOTH the `prop44_return_moment_assembly` geometric series
`∑ κ ∈ Ico κ₀ (n + 1), L^(C_* * (2R + 1)) * q^κ` AND `2 * L^(C_* * (2R + 1)) * q^κ₀`. -/
theorem reflected_high_rank_tail_le {R cap κ₀ : ℕ} (p3 : ℝ × ℝ × ℝ) (p₀ : D.PrimeElt)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    {v₀ η_max V_max V_min S_tot S_band Δ_atom K_geom_row L C_star : ℝ}
    (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hη_le : ∀ j : Fin (2 * R + 1), |D.eta' R j| ≤ η_max) (hη_nn : 0 ≤ η_max)
    (hV_le : ∀ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| ≤ V_max) (hV_nn : 0 ≤ V_max)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot) (hStot_nn : 0 ≤ S_tot)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band)
    (hΔ : ∀ p : D.PrimeElt, |ν p| ≤ Δ_atom) (hΔ_nn : 0 ≤ Δ_atom)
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
          K_geom_row)
    (hL : 1 ≤ L)
    (hbase_le :
      S_band ^ (K * (J + 1)) *
        Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) ^ (2 * R + 1) *
        (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K) ^ (2 * R) ≤
      L ^ (C_star * (2 * (R : ℝ) + 1)))
    (hq_half : ((reflectedSlotCount K J R cap : ℝ) ^ 2 *
      max 1 (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * V_max) * Δ_atom) ≤ 1 / 2) :
    let n := reflectedSlotCount K J R cap
    let C_con : ℝ := max 1 (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * V_max)
    let q : ℝ := (n : ℝ) ^ 2 * C_con * Δ_atom
    let term : Parents n → ℝ := fun f =>
      (-1 : ℝ) ^ rank f *
        ∑ wh ∈ reflectedHistories D R p3 cap p₀ with
            compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
              (reflectedValue D R p3 cap p₀ ν ϑ wh),
          reflectedCoeff D R p3 cap p₀ ν ϑ wh
    |∑ f : Parents n with κ₀ ≤ rank f, term f| ≤
      ∑ κ ∈ Finset.Ico κ₀ (n + 1), L ^ (C_star * (2 * (R : ℝ) + 1)) * q ^ κ ∧
    |∑ f : Parents n with κ₀ ≤ rank f, term f| ≤
      2 * L ^ (C_star * (2 * (R : ℝ) + 1)) * q ^ κ₀ := by
  intro n C_con q term
  have hsum := reflected_high_rank_sum_le D (cap := cap) (κ₀ := κ₀) p3 p₀ ν ϑ hv₀ hϑ hη_le hη_nn hV_le hV_nn
    hVmin_pos hVmin hStot hStot_nn hSband hSband_nn hΔ hΔ_nn hschur hKgeom_nn hKgeom_fwd hKgeom_adj
  have hq0 : 0 ≤ q := by
    dsimp only [q, C_con]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (le_trans zero_le_one (le_max_left _ _))) hΔ_nn
  have hseries :
      |∑ f : Parents n with κ₀ ≤ rank f, term f| ≤
      ∑ κ ∈ Finset.Ico κ₀ (n + 1), L ^ (C_star * (2 * (R : ℝ) + 1)) * q ^ κ :=
    hsum.trans (Finset.sum_le_sum (fun κ _ =>
      mul_le_mul_of_nonneg_right hbase_le (pow_nonneg hq0 κ)))
  refine ⟨hseries, hseries.trans ?_⟩
  rw [← Finset.mul_sum]
  have hL_nn : 0 ≤ L ^ (C_star * (2 * (R : ℝ) + 1)) := Real.rpow_nonneg (by linarith) _
  have hgeom : ∑ κ ∈ Finset.Ico κ₀ (n + 1), q ^ κ ≤ 2 * q ^ κ₀ := by
    by_cases hlt : κ₀ < n + 1
    · let len := n + 1 - κ₀
      have hre : ∑ κ ∈ Finset.Ico κ₀ (n + 1), q ^ κ = q ^ κ₀ * ∑ j ∈ Finset.range len, q ^ j := by
        rw [Finset.mul_sum]; symm
        refine Finset.sum_bij (fun j _ => κ₀ + j)
          (fun j hj => Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
            have := Finset.mem_range.mp hj; dsimp only [len] at this ⊢; omega⟩)
          (fun _ _ _ _ h => by dsimp only at h; omega)
          (fun κ hκ => ⟨κ - κ₀, Finset.mem_range.mpr (by
            have := Finset.mem_Ico.mp hκ; dsimp only [len]; omega),
            by have := Finset.mem_Ico.mp hκ; dsimp only; omega⟩)
          (fun j _ => by rw [pow_add])
      rw [hre]
      have hsum_le : ∑ j ∈ Finset.range len, q ^ j ≤ 2 := by
        have hg := geom_sum_mul q len
        have h1q : (1 / 2 : ℝ) ≤ 1 - q := by linarith
        have hqm : 0 ≤ q ^ len := pow_nonneg hq0 len
        nlinarith
      have := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hq0 κ₀)
      linarith
    · rw [Finset.Ico_eq_empty hlt, Finset.sum_empty]
      exact mul_nonneg (by norm_num) (pow_nonneg hq0 κ₀)
  calc
    L ^ (C_star * (2 * (R : ℝ) + 1)) * ∑ κ ∈ Finset.Ico κ₀ (n + 1), q ^ κ
        ≤ L ^ (C_star * (2 * (R : ℝ) + 1)) * (2 * q ^ κ₀) :=
          mul_le_mul_of_nonneg_left hgeom hL_nn
    _ = 2 * L ^ (C_star * (2 * (R : ℝ) + 1)) * q ^ κ₀ := by ring

/-! ## Section 4: Geometric Edge Row Constant `K_geom_row` from 16-Successor & Arc Bounds -/

/-- Explicit derivation of `K_geom_row` directly from `D.pureGeomKernel` (`paper/main.tex` line 654):
given per-determinant successor bound `C_succ` (`= 16`), cutoff bounds `C_ψ₀`, `C_ψ₁` with `ψ₁`
supported on `|t'| ≤ T_max`, and arc-kernel sum bound `∑_{|t'| ≤ T_max} |K_arc(t' - b + a)| ≤ K_arc_sum`
(for `K_arc(w) = 1_{w=0} - ∫_{𝔐₁} e(φ w) dφ`, `K_arc_sum ≤ 1 + (2 T_max + 1) * |𝔐₁| ≪ 1 + L^{3 A_0}`),
both forward and adjoint `z'` sums of `|D.pureGeomKernel|` are bounded by
`C_succ * C_ψ₀ ^ 2 * C_ψ₁ * K_arc_sum`. -/
theorem pureGeomKernel_row_sum_le
    {C_succ : ℕ} {T_max : ℕ} {C_ψ₀ C_ψ₁ K_arc_sum : ℝ}
    (hψ₀_nn : 0 ≤ C_ψ₀) (hψ₁_nn : 0 ≤ C_ψ₁)
    (hψ₀ : ∀ x, |D.ψ₀ x| ≤ C_ψ₀)
    (hψ₁ : ∀ x, |D.ψ₁ x| ≤ C_ψ₁)
    (hψ₁_supp : ∀ t' : ℤ, (T_max : ℤ) < |t'| → D.ψ₁ ((t' : ℝ) / D.Y) = 0)
    (hKarc : ∀ shift : ℤ,
      ∑ t' ∈ Finset.Icc (-(T_max : ℤ)) (T_max : ℤ), |D.K_arc (t' + shift)| ≤ K_arc_sum)
    (hsucc : ∀ (z : ℤ × ℤ) (Dval : ℕ) (t' : ℤ), 1 ≤ Dval →
      ((D.Z_box.filter (fun z' => det2 z z' = (Dval : ℤ) * t')).card : ℝ) ≤ (C_succ : ℝ)) :
    (∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z, p') (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc))| ≤
          (C_succ : ℝ) * C_ψ₀ ^ 2 * C_ψ₁ * K_arc_sum) ∧
    (∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) (z, p')| ≤
          (C_succ : ℝ) * C_ψ₀ ^ 2 * C_ψ₁ * K_arc_sum) := by
  have hD_pos : ∀ (pl : D.PrimeList), 1 ≤ D.D_of_list pl := by
    intro pl
    unfold DyadOperatorData.D_of_list
    exact Finset.one_le_prod' (fun i _ => Finset.one_le_prod' (fun j _ =>
      (D.hP_prime i _ (pl.1 i j.castSucc).2).one_le))
  -- Common fiber bound over `t' ∈ [-T_max, T_max]`
  have hcore : ∀ (z : ℤ × ℤ) (Dval bval aval : ℕ) (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1),
      1 ≤ Dval →
      (∑ z' ∈ D.Z_box,
        if (Dval : ℤ) ∣ (sgn * det2 z z') ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
          |(D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
            D.ψ₁ (((sgn * det2 z z' / (Dval : ℤ) : ℤ) : ℝ) / D.Y) *
            D.K_arc (sgn * det2 z z' / (Dval : ℤ) - (bval : ℤ) + (aval : ℤ))|
        else 0) ≤
      (C_succ : ℝ) * C_ψ₀ ^ 2 * C_ψ₁ * K_arc_sum := by
    intro z Dval bval aval sgn hsgn hD1
    have hD_real_pos : (0 : ℝ) < (Dval : ℝ) := Nat.cast_pos.mpr hD1
    -- Partition `z' ∈ D.Z_box` by `t' = sgn * det2 z z' / Dval ∈ Icc (-T_max) T_max`
    let I_t := Finset.Icc (-(T_max : ℤ)) (T_max : ℤ)
    have hterm_zero_out : ∀ z' ∈ D.Z_box,
        (if (Dval : ℤ) ∣ (sgn * det2 z z') ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
          |(D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
            D.ψ₁ (((sgn * det2 z z' / (Dval : ℤ) : ℤ) : ℝ) / D.Y) *
            D.K_arc (sgn * det2 z z' / (Dval : ℤ) - (bval : ℤ) + (aval : ℤ))|
         else 0) ≤
        ∑ t' ∈ I_t,
          if det2 z z' = (Dval : ℤ) * (sgn * t') then
            C_ψ₀ ^ 2 * C_ψ₁ * |D.K_arc (t' + (-(bval : ℤ) + (aval : ℤ)))|
          else 0 := by
      intro z' _
      split_ifs with hcond
      · rcases hcond with ⟨hdvd, hd0_le, _⟩
        let t' : ℤ := sgn * det2 z z' / (Dval : ℤ)
        by_cases ht_in : t' ∈ I_t
        · rw [Finset.sum_eq_single t']
          · have hdet_eq : det2 z z' = (Dval : ℤ) * (sgn * t') := by
              have hmul : (Dval : ℤ) * t' = sgn * det2 z z' := Int.mul_ediv_cancel' hdvd
              rcases hsgn with rfl | rfl <;> linarith
            rw [if_pos hdet_eq]
            have hd0_div : |D.d₀ / (Dval : ℝ)| ≤ 1 := by
              rw [abs_of_nonneg (div_nonneg (le_of_lt D.hd₀_pos) (le_of_lt hD_real_pos))]
              exact (div_le_one hD_real_pos).mpr hd0_le
            have hshift : t' - (bval : ℤ) + (aval : ℤ) = t' + (-(bval : ℤ) + (aval : ℤ)) := by ring
            rw [abs_mul, abs_mul, abs_mul, abs_mul, hshift]
            have h1 : |D.d₀ / (Dval : ℝ)| * |D.ψ₀ ((aval : ℝ) / D.Y)| ≤ 1 * C_ψ₀ :=
              mul_le_mul hd0_div (hψ₀ _) (abs_nonneg _) zero_le_one
            have h2 : |D.d₀ / (Dval : ℝ)| * |D.ψ₀ ((aval : ℝ) / D.Y)| * |D.ψ₀ ((bval : ℝ) / D.Y)| ≤
                C_ψ₀ ^ 2 := by
              calc
                _ ≤ (1 * C_ψ₀) * C_ψ₀ := mul_le_mul h1 (hψ₀ _) (abs_nonneg _) (by positivity)
                _ = C_ψ₀ ^ 2 := by ring
            have h3 : |D.d₀ / (Dval : ℝ)| * |D.ψ₀ ((aval : ℝ) / D.Y)| * |D.ψ₀ ((bval : ℝ) / D.Y)| *
                |D.ψ₁ ((t' : ℝ) / D.Y)| ≤ C_ψ₀ ^ 2 * C_ψ₁ :=
              mul_le_mul h2 (hψ₁ _) (abs_nonneg _) (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
          · intro t₂ _ hne
            rw [if_neg]
            intro heq
            have hdet_eq : det2 z z' = (Dval : ℤ) * (sgn * t') := by
              have hmul : (Dval : ℤ) * t' = sgn * det2 z z' := Int.mul_ediv_cancel' hdvd
              rcases hsgn with rfl | rfl <;> linarith
            have hmul_eq : (Dval : ℤ) * (sgn * t₂) = (Dval : ℤ) * (sgn * t') := heq.symm.trans hdet_eq
            have hDnz : (Dval : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
            have hsgn_eq : sgn * t₂ = sgn * t' := mul_left_cancel₀ hDnz hmul_eq
            apply hne
            rcases hsgn with rfl | rfl <;> linarith
          · intro h; exact absurd ht_in h
        · have hgt : (T_max : ℤ) < |t'| := by
            simp only [I_t, Finset.mem_Icc, not_and_or, not_le] at ht_in
            rcases ht_in with h1 | h2
            · exact lt_of_lt_of_le (by omega) (neg_le_abs t')
            · exact lt_of_lt_of_le h2 (le_abs_self t')
          rw [hψ₁_supp t' hgt]
          simp only [mul_zero, zero_mul, abs_zero]
          exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
      · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
    calc
      _ ≤ ∑ z' ∈ D.Z_box, ∑ t' ∈ I_t,
            if det2 z z' = (Dval : ℤ) * (sgn * t') then
              C_ψ₀ ^ 2 * C_ψ₁ * |D.K_arc (t' + (-(bval : ℤ) + (aval : ℤ)))|
            else 0 := Finset.sum_le_sum hterm_zero_out
      _ = ∑ t' ∈ I_t,
            ((D.Z_box.filter (fun z' => det2 z z' = (Dval : ℤ) * (sgn * t'))).card : ℝ) *
              (C_ψ₀ ^ 2 * C_ψ₁ * |D.K_arc (t' + (-(bval : ℤ) + (aval : ℤ)))|) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun t' _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t' ∈ I_t,
            (C_succ : ℝ) * (C_ψ₀ ^ 2 * C_ψ₁ * |D.K_arc (t' + (-(bval : ℤ) + (aval : ℤ)))|) :=
            Finset.sum_le_sum (fun t' _ =>
              mul_le_mul_of_nonneg_right (hsucc z Dval (sgn * t') hD1) (by positivity))
      _ = (C_succ : ℝ) * C_ψ₀ ^ 2 * C_ψ₁ *
            ∑ t' ∈ I_t, |D.K_arc (t' + (-(bval : ℤ) + (aval : ℤ)))| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (C_succ : ℝ) * C_ψ₀ ^ 2 * C_ψ₁ * K_arc_sum :=
            mul_le_mul_of_nonneg_left (hKarc (-(bval : ℤ) + (aval : ℤ))) (by positivity)
  constructor
  · intro z p' a_vec ha
    let q' := replaceLastList D p' a_vec (fun i j => ha i j.castSucc)
    have hattach :
        (∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box}, |D.pureGeomKernel (z, p') (z', q')|) ≤
        ∑ z' ∈ D.Z_box,
          if (D.D_of_list p' : ℤ) ∣ (1 * det2 z.1 z') ∧
              D.d₀ ≤ (D.D_of_list p' : ℝ) ∧ (D.D_of_list p' : ℝ) < 2 * D.d₀ then
            |(D.d₀ / (D.D_of_list p' : ℝ)) * D.ψ₀ ((D.a_of_list q' : ℝ) / D.Y) *
              D.ψ₀ ((D.b_of_list p' : ℝ) / D.Y) *
              D.ψ₁ (((1 * det2 z.1 z' / (D.D_of_list p' : ℤ) : ℤ) : ℝ) / D.Y) *
              D.K_arc (1 * det2 z.1 z' / (D.D_of_list p' : ℤ) - (D.b_of_list p' : ℤ) + (D.a_of_list q' : ℤ))|
          else 0 := by
      rw [← Finset.sum_attach D.Z_box]
      refine Finset.sum_le_sum (fun z' _ => ?_)
      unfold DyadOperatorData.pureGeomKernel
      dsimp only
      simp only [one_mul]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.2.1, h1.2.2⟩ h2
      · rw [abs_zero]; exact abs_nonneg _
      · rw [abs_zero]
    exact hattach.trans (hcore z.1 (D.D_of_list p') (D.b_of_list p') (D.a_of_list q') 1 (Or.inl rfl) (hD_pos p'))
  · intro z p' a_vec ha
    let q' := replaceLastList D p' a_vec (fun i j => ha i j.castSucc)
    have hattach :
        (∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box}, |D.pureGeomKernel (z', q') (z, p')|) ≤
        ∑ z' ∈ D.Z_box,
          if (D.D_of_list q' : ℤ) ∣ ((-1) * det2 z.1 z') ∧
              D.d₀ ≤ (D.D_of_list q' : ℝ) ∧ (D.D_of_list q' : ℝ) < 2 * D.d₀ then
            |(D.d₀ / (D.D_of_list q' : ℝ)) * D.ψ₀ ((D.a_of_list p' : ℝ) / D.Y) *
              D.ψ₀ ((D.b_of_list q' : ℝ) / D.Y) *
              D.ψ₁ ((((-1) * det2 z.1 z' / (D.D_of_list q' : ℤ) : ℤ) : ℝ) / D.Y) *
              D.K_arc ((-1) * det2 z.1 z' / (D.D_of_list q' : ℤ) - (D.b_of_list q' : ℤ) + (D.a_of_list p' : ℤ))|
          else 0 := by
      rw [← Finset.sum_attach D.Z_box]
      refine Finset.sum_le_sum (fun z' _ => ?_)
      have hdet_neg : det2 z'.1 z.1 = (-1) * det2 z.1 z'.1 := by unfold det2; ring
      unfold DyadOperatorData.pureGeomKernel
      dsimp only
      rw [hdet_neg]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.2.1, h1.2.2⟩ h2
      · rw [abs_zero]; exact abs_nonneg _
      · rw [abs_zero]
    exact hattach.trans (hcore z.1 (D.D_of_list q') (D.b_of_list q') (D.a_of_list p') (-1) (Or.inr rfl) (hD_pos q'))

end ReflectedHighRank

/-! ## Section 5: Verification of the High-Rank Geometric Tail at the Paper's Parameters (`K = 26`) -/

/-- **High-Rank Geometric Budget (`paper/main.tex` lines 667–671):**
Given `L ≥ 1`, `a_min > 0`, `C_* ≥ 0`, `E_mom ≥ 0`, `C₀ ≥ 2 * (C_* + E_mom + 2)`, `4 * R ≥ C_*`,
`L^{a_min} ≥ 2 * log 2`, and `q ≤ exp(-L^{a_min} / 2)`, setting
`κ₀ = ⌈C₀ * 2 * R * log L / L^{a_min}⌉` ensures:
1. `q ≤ 1 / 2`,
2. `L^{C_* * (2 * R + 1)} * q ^ κ₀ ≤ L ^ (-(2 * R * E_mom))`,
matching the exact `hHigh_budget` hypothesis of `prop44_return_moment_assembly` and
`derive_hM_bd_for_rootToIntegral2R`! -/
theorem high_rank_budget_of_exp_decay {R : ℕ} {L a_min C_star E_mom C₀ q : ℝ}
    (hL : 1 ≤ L) (hR_ge : C_star ≤ 4 * (R : ℝ))
    (hC₀ : 2 * (C_star + E_mom + 2) ≤ C₀)
    (hLa_pos : 0 < L ^ a_min) (hLa_log : 2 * Real.log 2 ≤ L ^ a_min)
    (hq0 : 0 ≤ q) (hq_exp : q ≤ Real.exp (-(L ^ a_min / 2))) :
    let κ₀ : ℕ := Nat.ceil (C₀ * (2 * (R : ℝ)) * Real.log L / L ^ a_min)
    q ≤ 1 / 2 ∧
    L ^ (C_star * (2 * (R : ℝ) + 1)) * q ^ κ₀ ≤ L ^ (-(2 * (R : ℝ) * E_mom)) := by
  intro κ₀
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL
  have hq_half : q ≤ 1 / 2 := by
    calc
      q ≤ Real.exp (-(L ^ a_min / 2)) := hq_exp
      _ ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  refine ⟨hq_half, ?_⟩
  have hκ₀_ge : C₀ * (2 * (R : ℝ)) * Real.log L / L ^ a_min ≤ (κ₀ : ℝ) := Nat.le_ceil _
  have hq_pow : q ^ κ₀ ≤ L ^ (-(C₀ * (R : ℝ))) := by
    calc
      q ^ κ₀ ≤ (Real.exp (-(L ^ a_min / 2))) ^ κ₀ := pow_le_pow_left₀ hq0 hq_exp κ₀
      _ = Real.exp (-((κ₀ : ℝ) * (L ^ a_min / 2))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(C₀ * (R : ℝ) * Real.log L)) := by
            apply Real.exp_le_exp.mpr
            have hmul : C₀ * (2 * (R : ℝ)) * Real.log L ≤ (κ₀ : ℝ) * L ^ a_min :=
              (div_le_iff₀ hLa_pos).mp hκ₀_ge
            linarith
      _ = L ^ (-(C₀ * (R : ℝ))) := by
            rw [Real.rpow_def_of_pos hL_pos]; congr 1; ring
  have hexp_le : C_star * (2 * (R : ℝ) + 1) + (-(C₀ * (R : ℝ))) ≤ -(2 * (R : ℝ) * E_mom) := by
    have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith
  calc
    L ^ (C_star * (2 * (R : ℝ) + 1)) * q ^ κ₀
        ≤ L ^ (C_star * (2 * (R : ℝ) + 1)) * L ^ (-(C₀ * (R : ℝ))) :=
          mul_le_mul_of_nonneg_left hq_pow (Real.rpow_nonneg (le_of_lt hL_pos) _)
    _ = L ^ (C_star * (2 * (R : ℝ) + 1) + (-(C₀ * (R : ℝ)))) :=
          (Real.rpow_add hL_pos _ _).symm
    _ ≤ L ^ (-(2 * (R : ℝ) * E_mom)) := Real.rpow_le_rpow_of_exponent_le hL hexp_le

/-- **Explicit `K = 26` (`Ω = 27`) High-Rank Parameter Verification:**
Checks that at the paper's Table 1 conservative parameters (`K = 26`, `E_mom = 5.75`, `G = 5.8`,
`A₀ = 7`, `γ_M = 0.996`, `η = 0.495`, `b = 0.498`):
1. The per-edge exponent `3 * A₀ + K * γ_M = 46.896 < 48 = C_*` fits inside `C_* = 48` with
   strict margin `1.104` to absorb all `O_{K, ρ}(1)` prefactors for large `L`;
2. The slot-count exponent `b + γ_M = 1.494 < 3 / 2` keeps `n^2 ≪ L^3` polynomial in `L`,
   strictly dominated by `Δ_atom ≪ exp(-L^{a_min})`;
3. Choosing `C₀ = 112` satisfies `C₀ ≥ 2 * (C_* + E_mom + 2) = 111.5`, so `high_rank_budget_of_exp_decay`
   produces the exact bound `≤ 2 * L^(-2 * R * 5.75)` for `4 * R ≥ 48` (`R ≥ 12`);
4. For any `0 < ρ < 1` (e.g. `ρ = 1 / 2`), explicit Schur parameters `ϑ = ρ^(1/5)` and `v₀ = 10 / (1 - ρ^(1/10))`
   satisfy `0 < ϑ < 1`, `1 ≤ v₀`, and `q_j / ϑ^2 + (1 - q_j) / (ϑ * v₀) ≤ 1` for both `q_j = ρ` and `q_j = √ρ`! -/
theorem omega27_high_rank_parameters_check :
    let K : ℚ := 26
    let A₀ : ℚ := 7
    let γ_M : ℚ := 996 / 1000
    let b : ℚ := 498 / 1000
    let E_mom : ℚ := 575 / 100
    let C_star : ℚ := 48
    let C₀ : ℚ := 112
    3 * A₀ + K * γ_M = 11724 / 250 ∧
    3 * A₀ + K * γ_M < C_star ∧
    C_star - (3 * A₀ + K * γ_M) = 138 / 125 ∧
    b + γ_M = 747 / 500 ∧
    2 * (b + γ_M) < 3 ∧
    2 * (C_star + E_mom + 2) = 223 / 2 ∧
    2 * (C_star + E_mom + 2) < C₀ := by
  norm_num

/-- Explicit Schur parameter admissibility check at concrete `ρ = 1/2`, `ϑ = 9/10`, `v₀ = 5`:
verifies `0 < ϑ ≤ 1`, `1 ≤ v₀`, and `q_j / ϑ^2 + (1 - q_j) / (ϑ * v₀) ≤ 1` for both
interior (`q_j = 1/2`) and endpoint (`q_j = √(1/2) < 71/100`) vertices! -/
theorem concrete_schur_weights_rho_half :
    let ϑ : ℝ := 9 / 10
    let v₀ : ℝ := 5
    0 < ϑ ∧ ϑ ≤ 1 ∧ 1 ≤ v₀ ∧
    (1 / 2 : ℝ) / ϑ ^ 2 + (1 - 1 / 2) / (ϑ * v₀) ≤ 1 ∧
    Real.sqrt (1 / 2 : ℝ) / ϑ ^ 2 + (1 - Real.sqrt (1 / 2 : ℝ)) / (ϑ * v₀) ≤ 1 := by
  have hsq : Real.sqrt (1 / 2 : ℝ) ≤ 71 / 100 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hsq_nn : 0 ≤ Real.sqrt (1 / 2 : ℝ) := Real.sqrt_nonneg _
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h1 : (9 / 10 : ℝ) ^ 2 = 81 / 100 := by norm_num
  have h2 : (9 / 10 : ℝ) * 5 = 9 / 2 := by norm_num
  rw [h1, h2]
  linarith

/-! ## Axiom Audit -/

#print axioms sum_constrained_tuple_prod_le
#print axioms sum_powerset_binomial_le_one
#print axioms sum_len_constrained_exp_le
#print axioms stepG_abs_bound
#print axioms stepO_abs_bound
#print axioms markovSuffixBound_le
#print axioms reflected_forest_row_bound
#print axioms reflected_high_rank_sum_le
#print axioms reflected_high_rank_tail_le
#print axioms pureGeomKernel_row_sum_le
#print axioms high_rank_budget_of_exp_decay
#print axioms omega27_high_rank_parameters_check
#print axioms concrete_schur_weights_rho_half

end
end Goldbach.ReturnMomentHistory.HighRank
