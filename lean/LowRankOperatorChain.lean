import HighRankRowBound
import FirstExcessMemoryTail

/-!
# Low-Rank Fourier-Modified Operator-Chain Bound (`hLow_sum`) & Full Proposition 4.4 Assembly

Building directly on `CappedHistorySlotExpansion.lean`, `ActiveSelectionExpansion.lean`,
`ReturnMomentHistoryIdentity.lean`, `ReturnMomentOperatorBounds.lean`, `HighRankRowBound.lean`,
and `FirstExcessMemoryTail.lean`, this file proves the low-rank (`rank f < κ₀`) Fourier-modified
operator-chain bound on the actual slot-tagged reflected expansion and assembles all three
Proposition 4.4 obligations (`hLow_sum`, `hHigh_sum`, `hEmem`) into the pointwise return-moment
bound `|D.M_ref_walk R p3| ≤ (3 + b_norm_sq) * L ^ (-(2 * R * 5.75))`:

1. **Section 1 (Discrete Fourier Orthogonality & Slot-Phase Factorization):**
   - Exact discrete Fourier orthogonality on any nonempty finite type `P` via `eP : P ≃ Fin M`;
   - Exact factorization of `compatible f A v` into `M^(-rank f) * ∑_ξ (1_{touched f ⊆ A} * ∏_u slotPhase f ξ u (v u))`,
     with `‖slotPhase‖ = 1` and `slotPhase = 1` outside `touched f`;
   - Two-vector weighted operator-chain bound `operator_chain_inner_le_two`.

2. **Section 2 (Symmetric Multiset State Space `SymState D cap` & Combinatorial Identities):**
   - Finite state space `SymState D cap = D.State × {M : Multiset (Tok D) // M.card ≤ cap}`
     carrying the symmetrized Hilbert-space measure
     `μ(s, M) = (∏_{p ∈ stateList D s} ν p) * (∏_{u : Tok D} (V_{u.1} ν_{u.1})^{M.count u}) / (∏_u (M.count u)!)`;
   - Exact powerset multiplicity `count_powerset_eq_prod_choose`, multinomial append count
     `card_appVec_eq_multiset`, and multiset powerset binomial identity `sum_map_powerset_binomial`.

3. **Section 3 (Symmetric Operators `symG`, `symO`, Adjoint Symmetries & Schur Norm Bounds):**
   - Exact self-adjointness `symGKernelAbs_mul_mu_symm` and weighted Schur norm bound
     `‖symG_mod‖_{L²(μ)} ≤ B_G = exp(v₀ * η_max * |ϑ⁻¹| * S_tot)` uniformly in `(f, ξ)` via
     `norm_appendPhaseAverage_le_one`;
   - Exact adjoint symmetry `symOKernelAbs_mul_mu_symm` and weighted Schur norm bound
     `‖symO_mod‖_{L²(μ)} ≤ B_O = K_geom_row * (1 + v₀)^K * (max 1 (S_band + cap * V_min⁻¹))^K`
     uniformly in `(f, ξ)` for modified edges;
   - Exact identity `symO_mod k = symO k` for every unmodified edge `k ∉ modEdges f`.

4. **Section 4 (Slot-Tagged → Symmetric Multiset Quotient Bridge):**
   - Exact factorization of `reflectedHistories` restricted to `compatible f` into the Fourier
     average `M^(-rank f) * ∑_ξ wInner μ (bInit f ξ) (symChainOp f ξ bEnd)`, using
     `Multiset.powerset_map`, `weighted_sum_appendPhaseAverage`, and exact return-token counting.

5. **Section 5 (Low-Rank Sum Bound `hLow_sum` & Complete Proposition 4.4 Assembly):**
   - `reflected_low_rank_sum_le`: discharges `hLow_sum` using `card_touched_sites_le` (`≤ 2κ`
     modified edges) and `card_rank_le` (`≤ n^{2κ}`);
   - `low_rank_budget_of_log_bound` & `omega27_low_rank_parameters_check`;
   - `proposition44_reflected_MR_walk_bound`: wires `operator_MR_ref_eq_rank_split_add_firstExcess`,
     `reflected_high_rank_tail_le`, `reflected_first_excess_tail_le`, `reflected_low_rank_sum_le`,
     and `derive_hM_bd_for_rootToIntegral2R`.
-/

namespace Goldbach.ReturnMomentHistory.LowRank

open Finset
open scoped BigOperators
open Goldbach.ReturnMomentHistory
open Goldbach.ReturnMomentHistory.MemoryCap
open Goldbach.ReturnMomentHistory.SlotExpansion
open Goldbach.ReturnMomentHistory.HighRank
open Goldbach.ReturnMomentHistory.FirstExcess
open Goldbach.ReturnMoment.ActiveSelection
open Goldbach.ReturnMomentOperatorBounds
open Goldbach.ReflectedBlockConjugacy
open ReflectedOperatorWalkMoment
open RootToIntegral2R
open Proposition45OneEdge

noncomputable section

/-! ## Section 1: Discrete Fourier Orthogonality, Slot-Phase Factorization & Operator-Chain Lemma -/

/-- Discrete Fourier character on a finite type `P` via an equivalence `eP : P ≃ Fin M`:
`χ(ξ, p) = exp(2 π i * ξ * eP(p) / M)`. -/
def fourierChar {P : Type*} {M : ℕ} (eP : P ≃ Fin M) (ξ : Fin M) (p : P) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((ξ.1 : ℂ) * ((eP p).1 : ℂ) / (M : ℂ)))

lemma norm_fourierChar {P : Type*} {M : ℕ} (eP : P ≃ Fin M) (ξ : Fin M) (p : P) :
    ‖fourierChar eP ξ p‖ = 1 := by
  unfold fourierChar
  have hrew :
      2 * (Real.pi : ℂ) * Complex.I * ((ξ.1 : ℂ) * ((eP p).1 : ℂ) / (M : ℂ)) =
        (((2 * Real.pi * ((ξ.1 : ℝ) * ((eP p).1 : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

lemma fourierChar_mul_conj_eq_pow {P : Type*} {M : ℕ} (eP : P ≃ Fin M) (ξ : Fin M) (p q : P) :
    fourierChar eP ξ p * starRingEnd ℂ (fourierChar eP ξ q) =
      (Complex.exp (2 * Real.pi * Complex.I * ((((eP p).1 : ℂ) - ((eP q).1 : ℂ)) / (M : ℂ)))) ^ ξ.1 := by
  unfold fourierChar
  have hconj :
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((ξ.1 : ℂ) * ((eP q).1 : ℂ) / (M : ℂ)))) =
        Complex.exp (-(2 * Real.pi * Complex.I * ((ξ.1 : ℂ) * ((eP q).1 : ℂ) / (M : ℂ)))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  rw [hconj, ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Exact discrete Fourier orthogonality on any finite type `P` with `eP : P ≃ Fin M` (`0 < M`):
`∑ ξ : Fin M, χ(ξ, p) * conj(χ(ξ, q)) = if p = q then M else 0`. -/
theorem sum_fourierChar_orthog {P : Type*} [DecidableEq P] {M : ℕ} (hM : 0 < M)
    (eP : P ≃ Fin M) (p q : P) :
    (∑ ξ : Fin M, fourierChar eP ξ p * starRingEnd ℂ (fourierChar eP ξ q)) =
      if p = q then (M : ℂ) else 0 := by
  simp_rw [fourierChar_mul_conj_eq_pow]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((((eP p).1 : ℂ) - ((eP q).1 : ℂ)) / (M : ℂ)))
  have hsum_range : (∑ ξ : Fin M, ζ ^ ξ.1) = ∑ k ∈ Finset.range M, ζ ^ k :=
    Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) M
  rw [hsum_range]
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl]
    have hζ1 : ζ = 1 := by simp [ζ]
    simp [hζ1]
  · rw [if_neg hpq]
    have hne_val : (eP p).1 ≠ (eP q).1 := fun h => hpq (eP.injective (Fin.ext h))
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (2 * Real.pi * Complex.I * ((((eP p).1 : ℂ) - ((eP q).1 : ℂ)) / (M : ℂ))) =
          ((((eP p).1 : ℤ) - ((eP q).1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hM_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hratio : ((((eP p).1 : ℂ) - ((eP q).1 : ℂ)) / (M : ℂ)) = (n : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc
          2 * (Real.pi : ℂ) * Complex.I * ((((eP p).1 : ℂ) - ((eP q).1 : ℂ)) / (M : ℂ))
              = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
          _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
      have hdiff_c : (((eP p).1 : ℂ) - ((eP q).1 : ℂ)) = (n : ℂ) * (M : ℂ) := by
        calc
          (((eP p).1 : ℂ) - ((eP q).1 : ℂ))
              = ((((eP p).1 : ℂ) - ((eP q).1 : ℂ)) / (M : ℂ)) * (M : ℂ) := by field_simp [hM_ne]
          _ = (n : ℂ) * (M : ℂ) := by rw [hratio]
      have hdiff_z : (((eP p).1 : ℤ) - ((eP q).1 : ℤ)) = n * (M : ℤ) := by
        have hcast : (((((eP p).1 : ℤ) - ((eP q).1 : ℤ) : ℤ) : ℂ)) = (((n * (M : ℤ) : ℤ) : ℂ)) := by
          push_cast; exact hdiff_c
        exact Int.cast_injective hcast
      have hp_lt : (eP p).1 < M := (eP p).2
      have hq_lt : (eP q).1 < M := (eP q).2
      have hn_ne0 : n ≠ 0 := by
        intro hn0
        rw [hn0, zero_mul] at hdiff_z
        exact hne_val (by omega)
      have habs_lt : |((eP p).1 : ℤ) - ((eP q).1 : ℤ)| < (M : ℤ) := by
        rw [abs_lt]; omega
      have habs_ge : (M : ℤ) ≤ |n * (M : ℤ)| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg M)]
        have hn1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn_ne0
        nlinarith
      rw [hdiff_z] at habs_lt
      omega
    have hgeom := geom_sum_mul ζ M
    rw [hζM, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- All slots touched by a parent forest `f : Parents n` (children and their parents). -/
def touched {n : ℕ} (f : Parents n) : Finset (Fin n) :=
  children f ∪ (children f).image (parentSlot f)

lemma compatible_iff_touched {n : ℕ} {P : Type*} (f : Parents n) (A : Finset (Fin n)) (v : Fin n → P) :
    compatible f A v ↔ touched f ⊆ A ∧ ∀ c ∈ children f, v (parentSlot f c) = v c := by
  unfold compatible sameActive touched
  constructor
  · intro h
    refine ⟨?_, fun c hc => (h c hc).2.2⟩
    intro u hu
    rcases Finset.mem_union.mp hu with hc | hp
    · exact (h u hc).2.1
    · rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
      exact (h c hc).1
  · rintro ⟨hsub, heq⟩ c hc
    refine ⟨hsub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)),
      hsub (Finset.mem_union_left _ hc), heq c hc⟩

/-- Combined unit-modulus Fourier phase attached to slot `u : Fin n` for a forest `f : Parents n`
and frequency tuple `ξ : children f → Fin M`:
- contributes `χ(ξ c, p)` if `u = c ∈ children f`,
- contributes `conj(χ(ξ c, p))` for every `c ∈ children f` with `parentSlot f c = u`. -/
def slotPhase {n M : ℕ} {P : Type*} (eP : P ≃ Fin M) (f : Parents n)
    (ξ : {c : Fin n // c ∈ children f} → Fin M) (u : Fin n) (p : P) : ℂ :=
  (if hc : u ∈ children f then fourierChar eP (ξ ⟨u, hc⟩) p else 1) *
    ∏ c ∈ (children f).attach.filter (fun c => parentSlot f c.1 = u),
      starRingEnd ℂ (fourierChar eP (ξ c) p)

lemma norm_slotPhase {n M : ℕ} {P : Type*} (eP : P ≃ Fin M) (f : Parents n)
    (ξ : {c : Fin n // c ∈ children f} → Fin M) (u : Fin n) (p : P) :
    ‖slotPhase eP f ξ u p‖ = 1 := by
  unfold slotPhase
  rw [norm_mul, norm_prod]
  have h1 : ‖if hc : u ∈ children f then fourierChar eP (ξ ⟨u, hc⟩) p else 1‖ = 1 := by
    split_ifs
    · exact norm_fourierChar eP _ p
    · exact norm_one
  have h2 : ∏ c ∈ (children f).attach.filter (fun c => parentSlot f c.1 = u),
      ‖starRingEnd ℂ (fourierChar eP (ξ c) p)‖ = 1 := by
    refine Finset.prod_eq_one (fun c _ => ?_)
    rw [RCLike.norm_conj, norm_fourierChar]
  rw [h1, h2, mul_one]

lemma slotPhase_eq_one_of_notMem_touched {n M : ℕ} {P : Type*} (eP : P ≃ Fin M) (f : Parents n)
    (ξ : {c : Fin n // c ∈ children f} → Fin M) {u : Fin n} (hu : u ∉ touched f) (p : P) :
    slotPhase eP f ξ u p = 1 := by
  unfold slotPhase
  have hnc : u ∉ children f := fun hc => hu (Finset.mem_union_left _ hc)
  have hfilt : (children f).attach.filter (fun c => parentSlot f c.1 = u) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro c _ heq
    exact hu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c.1, c.2, heq⟩))
  rw [dif_neg hnc, hfilt, Finset.prod_empty, mul_one]

lemma prod_slotPhase_eq_prod_children {n M : ℕ} {P : Type*} (eP : P ≃ Fin M) (f : Parents n)
    (ξ : {c : Fin n // c ∈ children f} → Fin M) (v : Fin n → P) :
    (∏ u : Fin n, slotPhase eP f ξ u (v u)) =
      ∏ c : {c : Fin n // c ∈ children f},
        fourierChar eP (ξ c) (v c.1) * starRingEnd ℂ (fourierChar eP (ξ c) (v (parentSlot f c.1))) := by
  unfold slotPhase
  rw [Finset.prod_mul_distrib]
  have h1 :
      (∏ u : Fin n, if hc : u ∈ children f then fourierChar eP (ξ ⟨u, hc⟩) (v u) else 1) =
        ∏ c : {c : Fin n // c ∈ children f}, fourierChar eP (ξ c) (v c.1) := by
    rw [← Finset.prod_filter_of_ne (p := fun u => u ∈ children f)]
    · have hfilt : (Finset.univ : Finset (Fin n)).filter (fun u => u ∈ children f) = children f := by
        ext u; simp
      rw [hfilt, ← Finset.prod_attach (children f)]
      refine Finset.prod_bij (fun c _ => c) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => h) (fun c _ => ⟨c, Finset.mem_attach _ c, rfl⟩) (fun c _ => ?_)
      simp [c.2]
    · intro u _ hne
      by_contra hnc
      exact hne (dif_neg hnc)
  have h2 :
      (∏ u : Fin n, ∏ c ∈ (children f).attach.filter (fun c => parentSlot f c.1 = u),
          starRingEnd ℂ (fourierChar eP (ξ c) (v u))) =
        ∏ c : {c : Fin n // c ∈ children f}, starRingEnd ℂ (fourierChar eP (ξ c) (v (parentSlot f c.1))) := by
    have hcongr :
        (∏ u : Fin n, ∏ c ∈ (children f).attach.filter (fun c => parentSlot f c.1 = u),
            starRingEnd ℂ (fourierChar eP (ξ c) (v u))) =
        ∏ u : Fin n, ∏ c ∈ (children f).attach.filter (fun c => parentSlot f c.1 = u),
            starRingEnd ℂ (fourierChar eP (ξ c) (v (parentSlot f c.1))) := by
      refine Finset.prod_congr rfl (fun u _ => Finset.prod_congr rfl (fun c hc => ?_))
      rw [(Finset.mem_filter.mp hc).2]
    rw [hcongr]
    have hfib := Finset.prod_fiberwise_of_maps_to
      (s := (children f).attach) (t := (Finset.univ : Finset (Fin n)))
      (g := fun c => parentSlot f c.1)
      (f := fun c => starRingEnd ℂ (fourierChar eP (ξ c) (v (parentSlot f c.1))))
      (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    exact Finset.prod_bij (fun c _ => c) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => h) (fun c _ => ⟨c, Finset.mem_attach _ c, rfl⟩) (fun _ _ => rfl)
  rw [h1, h2, ← Finset.prod_mul_distrib]

/-- **Exact Fourier Orthogonality Expansion of `compatible f A v`:**
For any finite nonempty type `P` (`eP : P ≃ Fin M`, `0 < M`), forest `f : Parents n`,
active slot set `A`, and prime assignment `v : Fin n → P`:
`1_{compatible f A v} = M^(-rank f) * ∑ ξ, (if touched f ⊆ A then ∏ u, slotPhase f ξ u (v u) else 0)`. -/
theorem compatible_indicator_eq_fourier_avg {n M : ℕ} {P : Type*} [DecidableEq P]
    (hM : 0 < M) (eP : P ≃ Fin M) (f : Parents n) (A : Finset (Fin n)) (v : Fin n → P)
    [Decidable (compatible f A v)] :
    (if compatible f A v then (1 : ℂ) else 0) =
      (((M : ℂ) ^ rank f)⁻¹) *
        ∑ ξ : {c : Fin n // c ∈ children f} → Fin M,
          if touched f ⊆ A then ∏ u : Fin n, slotPhase eP f ξ u (v u) else 0 := by
  classical
  have hiff := compatible_iff_touched f A v
  by_cases hsub : touched f ⊆ A
  · simp_rw [if_pos hsub, prod_slotPhase_eq_prod_children]
    rw [← Fintype.prod_sum (fun (c : {c : Fin n // c ∈ children f}) (ξc : Fin M) =>
      fourierChar eP ξc (v c.1) * starRingEnd ℂ (fourierChar eP ξc (v (parentSlot f c.1))))]
    have hprod_orth :
        (∏ c : {c : Fin n // c ∈ children f},
          ∑ ξc : Fin M, fourierChar eP ξc (v c.1) * starRingEnd ℂ (fourierChar eP ξc (v (parentSlot f c.1)))) =
        ∏ c : {c : Fin n // c ∈ children f}, if v c.1 = v (parentSlot f c.1) then (M : ℂ) else 0 :=
      Finset.prod_congr rfl (fun c _ => sum_fourierChar_orthog hM eP (v c.1) (v (parentSlot f c.1)))
    rw [hprod_orth]
    have hM_ne : ((M : ℂ) ^ rank f) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM))
    by_cases heq : ∀ c ∈ children f, v (parentSlot f c) = v c
    · rw [if_pos (hiff.mpr ⟨hsub, heq⟩)]
      have hconst :
          (∏ c : {c : Fin n // c ∈ children f}, if v c.1 = v (parentSlot f c.1) then (M : ℂ) else 0) =
            (M : ℂ) ^ rank f := by
        have h1 : ∀ c : {c : Fin n // c ∈ children f},
            (if v c.1 = v (parentSlot f c.1) then (M : ℂ) else 0) = (M : ℂ) :=
          fun c => if_pos (heq c.1 c.2).symm
        simp_rw [h1]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        rfl
      rw [hconst, inv_mul_cancel₀ hM_ne]
    · rw [if_neg (fun h => heq (hiff.mp h).2)]
      push Not at heq
      rcases heq with ⟨c₀, hc₀, hne⟩
      have hzero :
          (∏ c : {c : Fin n // c ∈ children f}, if v c.1 = v (parentSlot f c.1) then (M : ℂ) else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨c₀, hc₀⟩ : {c : Fin n // c ∈ children f})) ?_
        exact if_neg (Ne.symm hne)
      rw [hzero, mul_zero]
  · rw [if_neg (fun h => hsub (hiff.mp h).1)]
    simp [hsub]

/-- **Two-vector operator-chain matrix-element bound:**
generalizes `ReturnMomentOperatorBounds.operator_chain_inner_le` to distinct endpoint vectors `bL, bR`. -/
theorem operator_chain_inner_le_two {X : Type*} [Fintype X]
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (ops : List ((X → ℂ) → (X → ℂ))) (bounds : List ℝ)
    (hlen : ops.length = bounds.length)
    (hbd_nonneg : ∀ c ∈ bounds, 0 ≤ c)
    (hop : ∀ (i : ℕ) (hi : i < ops.length) (v : X → ℂ),
      wNorm μ (ops[i] v) ≤ bounds[i]'(hlen ▸ hi) * wNorm μ v)
    (bL bR : X → ℂ) :
    ‖wInner μ bL (ops.foldr (fun f acc => f acc) bR)‖ ≤ bounds.prod * wNorm μ bL * wNorm μ bR := by
  have hnorm_chain : ∀ (ops' : List ((X → ℂ) → (X → ℂ))) (bds' : List ℝ)
      (hl : ops'.length = bds'.length)
      (hnn : ∀ c ∈ bds', 0 ≤ c)
      (ho : ∀ (i : ℕ) (hi : i < ops'.length) (v : X → ℂ),
        wNorm μ (ops'[i] v) ≤ bds'[i]'(hl ▸ hi) * wNorm μ v)
      (v : X → ℂ),
      wNorm μ (ops'.foldr (fun f acc => f acc) v) ≤ bds'.prod * wNorm μ v := by
    intro ops'
    induction ops' with
    | nil =>
        intro bds' hl _ _ v
        cases bds' with
        | nil => simp
        | cons _ _ => simp at hl
    | cons A rest ih =>
        intro bds' hl hnn ho v
        cases bds' with
        | nil => simp at hl
        | cons c cre =>
            have hl' : rest.length = cre.length := by simpa using hl
            have hc0 : 0 ≤ c := hnn c (List.mem_cons_self ..)
            have hnn' : ∀ x ∈ cre, 0 ≤ x := fun x hx => hnn x (List.mem_cons_of_mem c hx)
            have ho' : ∀ (i : ℕ) (hi : i < rest.length) (w : X → ℂ),
                wNorm μ (rest[i] w) ≤ cre[i]'(hl' ▸ hi) * wNorm μ w := by
              intro i hi w
              simpa using ho (i + 1) (Nat.succ_lt_succ hi) w
            have hA := ho 0 (Nat.zero_lt_succ _) (rest.foldr (fun f acc => f acc) v)
            have hrest := ih cre hl' hnn' ho' v
            simp only [List.foldr_cons, List.prod_cons]
            calc
              wNorm μ (A (rest.foldr (fun f acc => f acc) v))
                  ≤ c * wNorm μ (rest.foldr (fun f acc => f acc) v) := hA
              _ ≤ c * (cre.prod * wNorm μ v) := mul_le_mul_of_nonneg_left hrest hc0
              _ = c * cre.prod * wNorm μ v := by ring
  calc
    ‖wInner μ bL (ops.foldr (fun f acc => f acc) bR)‖
        ≤ wNorm μ bL * wNorm μ (ops.foldr (fun f acc => f acc) bR) := wInner_le_wNorm_mul_wNorm hμ _ _
    _ ≤ wNorm μ bL * (bounds.prod * wNorm μ bR) :=
        mul_le_mul_of_nonneg_left (hnorm_chain ops bounds hlen hbd_nonneg hop bR) (wNorm_nonneg _ _)
    _ = bounds.prod * wNorm μ bL * wNorm μ bR := by ring

/-! ## Section 2: Multiset Combinatorics & Symmetric Multiset State Space `SymState D cap` -/

section MultisetCombinatorics

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Product of count factorials `∏ u : α, (M.count u)!` of a multiset `M : Multiset α`. -/
def multFact (M : Multiset α) : ℕ :=
  ∏ u : α, (M.count u).factorial

lemma multFact_pos (M : Multiset α) : 0 < multFact M :=
  Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

lemma multFact_zero : multFact (0 : Multiset α) = 1 := by
  simp [multFact]

lemma multFact_cons (x : α) (M : Multiset α) :
    multFact (x ::ₘ M) = (M.count x + 1) * multFact M := by
  unfold multFact
  rw [← Finset.mul_prod_erase Finset.univ (fun u => ((x ::ₘ M).count u).factorial) (Finset.mem_univ x)]
  rw [← Finset.mul_prod_erase Finset.univ (fun u => (M.count u).factorial) (Finset.mem_univ x)]
  have hx : (x ::ₘ M).count x = M.count x + 1 := by simp [Multiset.count_cons_self]
  have hrest :
      (∏ u ∈ Finset.univ.erase x, ((x ::ₘ M).count u).factorial) =
        ∏ u ∈ Finset.univ.erase x, (M.count u).factorial := by
    refine Finset.prod_congr rfl (fun u hu => ?_)
    have hne : u ≠ x := (Finset.mem_erase.mp hu).1
    rw [Multiset.count_cons_of_ne hne]
  rw [hx, hrest, Nat.factorial_succ, mul_assoc]

private lemma count_map_of_inj {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (f : β → γ) (hf : Function.Injective f) (s : Multiset β) (a : β) :
    (s.map f).count (f a) = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons]
    by_cases hba : b = a
    · subst hba; rw [Multiset.count_cons_self, Multiset.count_cons_self, ih]
    · rw [Multiset.count_cons_of_ne (fun h => hba (hf h.symm)),
          Multiset.count_cons_of_ne (Ne.symm hba), ih]

/-- Exact multiplicity of a submultiset `T` inside `S.powerset`:
`(S.powerset).count T = ∏ u : α, (S.count u).choose (T.count u)`. -/
theorem count_powerset_eq_prod_choose (S T : Multiset α) :
    S.powerset.count T = ∏ u : α, (S.count u).choose (T.count u) := by
  induction S using Multiset.induction_on generalizing T with
  | empty =>
    rw [Multiset.powerset_zero, Multiset.count_singleton]
    by_cases hT : T = 0
    · subst hT; simp
    · rw [if_neg hT]
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hT
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      have hpos : 0 < T.count x := Multiset.count_pos.mpr hx
      simp only [Multiset.count_zero]
      exact Nat.choose_eq_zero_of_lt hpos
  | cons x S ih =>
    rw [Multiset.powerset_cons, Multiset.count_add, ih T]
    have hmap_count : (S.powerset.map (Multiset.cons x)).count T =
        if x ∈ T then S.powerset.count (T.erase x) else 0 := by
      by_cases hx : x ∈ T
      · rw [if_pos hx]
        have hT_eq : x ::ₘ T.erase x = T := Multiset.cons_erase hx
        conv_lhs => rw [← hT_eq]
        exact count_map_of_inj (Multiset.cons x) (fun _ _ h => (Multiset.cons_inj_right x).mp h) S.powerset (T.erase x)
      · rw [if_neg hx, Multiset.count_eq_zero]
        intro hmem
        rcases Multiset.mem_map.mp hmem with ⟨U, _, rfl⟩
        exact hx (Multiset.mem_cons_self x U)
    rw [hmap_count]
    -- Peel off factor `x` from both sides
    have hprod_S :
        (∏ u : α, (S.count u).choose (T.count u)) =
          (S.count x).choose (T.count x) *
            ∏ u ∈ Finset.univ.erase x, (S.count u).choose (T.count u) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)).symm
    have hprod_cons :
        (∏ u : α, ((x ::ₘ S).count u).choose (T.count u)) =
          (S.count x + 1).choose (T.count x) *
            ∏ u ∈ Finset.univ.erase x, (S.count u).choose (T.count u) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
      congr 1
      · rw [Multiset.count_cons_self]
      · refine Finset.prod_congr rfl (fun u hu => ?_)
        rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hu).1]
    rw [hprod_S, hprod_cons]
    by_cases hx : x ∈ T
    · rw [if_pos hx, ih (T.erase x)]
      have hprod_er :
          (∏ u : α, (S.count u).choose ((T.erase x).count u)) =
            (S.count x).choose (T.count x - 1) *
              ∏ u ∈ Finset.univ.erase x, (S.count u).choose (T.count u) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
        congr 1
        · rw [Multiset.count_erase_self]
        · refine Finset.prod_congr rfl (fun u hu => ?_)
          rw [Multiset.count_erase_of_ne (Finset.mem_erase.mp hu).1]
      rw [hprod_er, ← add_mul]
      congr 1
      have hpos : 0 < T.count x := Multiset.count_pos.mpr hx
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hk, Nat.succ_sub_one, Nat.choose_succ_succ, add_comm]
    · rw [if_neg hx, add_zero]
      have h0 : T.count x = 0 := Multiset.count_eq_zero.mpr hx
      rw [h0, Nat.choose_zero_right, Nat.choose_zero_right]

omit [Fintype α] [DecidableEq α] in
/-- Multiset powerset binomial identity:
`(S.powerset.map (fun T => a ^ T.card * b ^ (S.card - T.card))).sum = (a + b) ^ S.card`. -/
theorem sum_map_powerset_binomial (S : Multiset α) (a b : ℝ) :
    (S.powerset.map (fun T => a ^ T.card * b ^ (S.card - T.card))).sum = (a + b) ^ S.card := by
  induction S using Multiset.induction_on with
  | empty =>
    simp
  | cons x S ih =>
    rw [Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    have h1 :
        (S.powerset.map (fun T => a ^ T.card * b ^ ((x ::ₘ S).card - T.card))).sum =
          b * (S.powerset.map (fun T => a ^ T.card * b ^ (S.card - T.card))).sum := by
      have hcongr :
          S.powerset.map (fun T => a ^ T.card * b ^ ((x ::ₘ S).card - T.card)) =
            S.powerset.map (fun T => b * (a ^ T.card * b ^ (S.card - T.card))) := by
        refine Multiset.map_congr rfl (fun T hT => ?_)
        have hle : T.card ≤ S.card := Multiset.card_le_card (Multiset.mem_powerset.mp hT)
        rw [Multiset.card_cons]
        have hsub : S.card + 1 - T.card = (S.card - T.card) + 1 := by omega
        rw [hsub, pow_succ]; ring
      rw [hcongr, Multiset.sum_map_mul_left]
    have h2 :
        (S.powerset.map ((fun T => a ^ T.card * b ^ ((x ::ₘ S).card - T.card)) ∘ Multiset.cons x)).sum =
          a * (S.powerset.map (fun T => a ^ T.card * b ^ (S.card - T.card))).sum := by
      have hcongr :
          S.powerset.map ((fun T => a ^ T.card * b ^ ((x ::ₘ S).card - T.card)) ∘ Multiset.cons x) =
            S.powerset.map (fun T => a * (a ^ T.card * b ^ (S.card - T.card))) := by
        refine Multiset.map_congr rfl (fun T _ => ?_)
        simp only [Function.comp_apply, Multiset.card_cons, Nat.add_sub_add_right]
        rw [pow_succ]; ring
      rw [hcongr, Multiset.sum_map_mul_left]
    rw [h1, h2, ih, Multiset.card_cons, pow_succ]
    ring

/-- Sum of `Multiset.map` grouped by unique elements (via `count`). -/
lemma multiset_map_sum_eq_finset_sum {β γ : Type*} [DecidableEq β] [AddCommMonoid γ]
    (s : Multiset β) (f : β → γ) :
    (s.map f).sum = ∑ x ∈ s.toFinset, s.count x • f x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s
    · have ha' : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      rw [Finset.insert_eq_of_mem ha']
      rw [← Finset.add_sum_erase s.toFinset (fun x => s.count x • f x) ha']
      rw [← Finset.add_sum_erase s.toFinset (fun x => (a ::ₘ s).count x • f x) ha']
      have hrest :
          (∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x • f x) =
            ∑ x ∈ s.toFinset.erase a, s.count x • f x := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]
      rw [hrest, Multiset.count_cons_self, succ_nsmul', add_assoc]
    · have ha' : a ∉ s.toFinset := fun h => ha (Multiset.mem_toFinset.mp h)
      rw [Finset.sum_insert ha', Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha,
        zero_add, one_nsmul]
      congr 1
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hne : x ≠ a := fun h => ha' (h ▸ hx)
      rw [Multiset.count_cons_of_ne hne]

/-- Exact multinomial tuple count: for an injective map `emb : P → α` and any multiset `A : Multiset α`
of cardinality `l` supported in `Set.range emb`, the number of tuples `v : Fin l → P` whose
image multiset equals `A` satisfies `card * multFact A = l!`. -/
theorem card_tuple_map_eq_multiset {P : Type*} [Fintype P] [DecidableEq P]
    (emb : P → α) (hemb : Function.Injective emb) :
    ∀ (l : ℕ) (A : Multiset α), A.card = l → (∀ u ∈ A, ∃ p : P, emb p = u) →
      ((Finset.univ : Finset (Fin l → P)).filter
          (fun v => (Finset.univ : Finset (Fin l)).val.map (fun i => emb (v i)) = A)).card *
        multFact A = l.factorial := by
  intro l
  induction l with
  | zero =>
    intro A hcard _
    have hA0 : A = 0 := Multiset.card_eq_zero.mp hcard
    subst hA0
    rw [multFact_zero, mul_one, Nat.factorial_zero]
    have hall :
        ((Finset.univ : Finset (Fin 0 → P)).filter
          (fun v => (Finset.univ : Finset (Fin 0)).val.map (fun i => emb (v i)) = 0)) = Finset.univ := by
      ext v; simp
    rw [hall, Finset.card_univ, Fintype.card_unique]
  | succ l ih =>
    intro A hcard hsupp
    -- Equivalence `(Fin l → P) × P ≃ (Fin (l + 1) → P)` via `Fin.snoc`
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
    have hmap_snoc : ∀ (v : Fin l → P) (p : P),
        (Finset.univ : Finset (Fin (l + 1))).val.map (fun i => emb (Fin.snoc (α := fun _ => P) v p i)) =
          emb p ::ₘ (Finset.univ : Finset (Fin l)).val.map (fun i => emb (v i)) := by
      intro v p
      have huniv : (Finset.univ : Finset (Fin (l + 1))) =
          insert (Fin.last l) ((Finset.univ : Finset (Fin l)).image Fin.castSucc) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
      have hnot : Fin.last l ∉ (Finset.univ : Finset (Fin l)).image Fin.castSucc := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j; exact (Fin.castSucc_lt_last j).ne
      rw [huniv, Finset.insert_val_of_notMem hnot, Multiset.map_cons, Fin.snoc_last]
      congr 1
      rw [Finset.image_val_of_injOn (fun a _ b _ h => Fin.castSucc_injective l h), Multiset.map_map]
      refine Multiset.map_congr rfl (fun j _ => ?_)
      simp [Fin.snoc_castSucc]
    have hcard_split :
        ((Finset.univ : Finset (Fin (l + 1) → P)).filter
          (fun v => (Finset.univ : Finset (Fin (l + 1))).val.map (fun i => emb (v i)) = A)).card =
        ∑ p : P, if emb p ∈ A then
          ((Finset.univ : Finset (Fin l → P)).filter
            (fun v => (Finset.univ : Finset (Fin l)).val.map (fun i => emb (v i)) = A.erase (emb p))).card
          else 0 := by
      have hrew :
          ((Finset.univ : Finset (Fin (l + 1) → P)).filter
            (fun v => (Finset.univ : Finset (Fin (l + 1))).val.map (fun i => emb (v i)) = A)).card =
          ∑ vp : (Fin l → P) × P,
            if emb vp.2 ::ₘ (Finset.univ : Finset (Fin l)).val.map (fun i => emb (vp.1 i)) = A then 1 else 0 := by
        rw [Finset.card_filter, ← Fintype.sum_equiv e _ _ (fun vp => ?_)]
        dsimp only [e, Equiv.coe_fn_mk]
        rw [hmap_snoc]
      rw [hrew, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases hp : emb p ∈ A
      · rw [if_pos hp, Finset.card_filter]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        have hiff :
            (emb p ::ₘ (Finset.univ : Finset (Fin l)).val.map (fun i => emb (v i)) = A) ↔
              ((Finset.univ : Finset (Fin l)).val.map (fun i => emb (v i)) = A.erase (emb p)) := by
          constructor
          · intro h; rw [← h, Multiset.erase_cons_head]
          · intro h; rw [h, Multiset.cons_erase hp]
        by_cases hc : emb p ::ₘ (Finset.univ : Finset (Fin l)).val.map (fun i => emb (v i)) = A
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
      · rw [if_neg hp]
        refine Finset.sum_eq_zero (fun v _ => ?_)
        rw [if_neg]
        intro h
        exact hp (h ▸ Multiset.mem_cons_self _ _)
    rw [hcard_split, Finset.sum_mul]
    have hterm : ∀ p : P,
        (if emb p ∈ A then
          ((Finset.univ : Finset (Fin l → P)).filter
            (fun v => (Finset.univ : Finset (Fin l)).val.map (fun i => emb (v i)) = A.erase (emb p))).card
          else 0) * multFact A = A.count (emb p) * l.factorial := by
      intro p
      by_cases hp : emb p ∈ A
      · rw [if_pos hp]
        have hcons : emb p ::ₘ A.erase (emb p) = A := Multiset.cons_erase hp
        have hcard_er : (A.erase (emb p)).card = l := by
          have := congrArg Multiset.card hcons
          rw [Multiset.card_cons, hcard] at this
          omega
        have hsupp_er : ∀ u ∈ A.erase (emb p), ∃ q : P, emb q = u :=
          fun u hu => hsupp u (Multiset.mem_of_mem_erase hu)
        have hmf : multFact A = A.count (emb p) * multFact (A.erase (emb p)) := by
          conv_lhs => rw [← hcons]
          rw [multFact_cons, Multiset.count_erase_self]
          have hpos : 0 < A.count (emb p) := Multiset.count_pos.mpr hp
          congr 1; omega
        rw [hmf]
        calc
          _ = A.count (emb p) *
                (((Finset.univ : Finset (Fin l → P)).filter
                  (fun v => (Finset.univ : Finset (Fin l)).val.map (fun i => emb (v i)) = A.erase (emb p))).card *
                multFact (A.erase (emb p))) := by ring
          _ = A.count (emb p) * l.factorial := by rw [ih (A.erase (emb p)) hcard_er hsupp_er]
      · rw [if_neg hp, zero_mul, Multiset.count_eq_zero.mpr hp, zero_mul]
    simp_rw [hterm, ← Finset.sum_mul]
    have hsum_count : ∑ p : P, A.count (emb p) = A.card := by
      have htot : ∑ u : α, A.count u = A.card := by
        simp [Multiset.sum_count_eq_card]
      rw [← htot]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
      · exact Finset.sum_image (fun p₁ _ p₂ _ h => hemb h)
      · intro u _ hnu
        rw [Multiset.count_eq_zero]
        intro huA
        rcases hsupp u huA with ⟨p, rfl⟩
        exact hnu (Finset.mem_image_of_mem emb (Finset.mem_univ p))
    rw [hsum_count, hcard, Nat.factorial_succ]

end MultisetCombinatorics

section SymStateSpace

variable {K J : ℕ} (D : DyadOperatorData K J)

/-- Untagged memory token `(p, ℓ)` with prime `p : D.PrimeElt` and projective line `ℓ : Option (ZMod p.1)`. -/
abbrev Tok (D : DyadOperatorData K J) := Sigma (fun p : D.PrimeElt => Option (ZMod p.1))

/-- Capped symmetric memory multiset `M : Multiset (Tok D)` with `M.card ≤ cap`. -/
abbrev SymMem (D : DyadOperatorData K J) (cap : ℕ) := {M : Multiset (Tok D) // M.card ≤ cap}

/-- `Fintype` instance on `SymMem D cap` via the injective count vector `M ↦ (u ↦ M.count u)`. -/
noncomputable instance instFintypeSymMem (cap : ℕ) : Fintype (SymMem D cap) :=
  Fintype.ofInjective
    (fun M : SymMem D cap => fun u : Tok D =>
      (⟨M.1.count u, Nat.lt_succ_of_le ((Multiset.count_le_card u M.1).trans M.2)⟩ : Fin (cap + 1)))
    (fun M₁ M₂ h => by
      apply Subtype.ext
      ext u
      exact congrArg Fin.val (congrFun h u))

/-- Symmetric operator state space `D.State × SymMem D cap`. -/
abbrev SymState (D : DyadOperatorData K J) (cap : ℕ) := D.State × SymMem D cap

/-- Appended multiset of `(appVec i, z_j (appVec i))` for an ordered tuple `appVec : Fin l → D.PrimeElt`. -/
def appMultiset (z_j : (p : D.PrimeElt) → Option (ZMod p.1)) {l : ℕ}
    (appVec : Fin l → D.PrimeElt) : Multiset (Tok D) :=
  (Finset.univ : Finset (Fin l)).val.map (fun i => (⟨appVec i, z_j (appVec i)⟩ : Tok D))

lemma card_appMultiset (z_j : (p : D.PrimeElt) → Option (ZMod p.1)) {l : ℕ}
    (appVec : Fin l → D.PrimeElt) :
    (appMultiset D z_j appVec).card = l := by
  simp [appMultiset]

lemma appMultiset_comp_perm (z_j : (p : D.PrimeElt) → Option (ZMod p.1)) {l : ℕ}
    (appVec : Fin l → D.PrimeElt) (σ : Equiv.Perm (Fin l)) :
    appMultiset D z_j (appVec ∘ σ) = appMultiset D z_j appVec := by
  unfold appMultiset
  have hperm : (Finset.univ : Finset (Fin l)).val.map σ = (Finset.univ : Finset (Fin l)).val := by
    rw [← Finset.image_val_of_injOn (fun a _ b _ h => σ.injective h)]
    have himg : (Finset.univ : Finset (Fin l)).image σ = Finset.univ := by
      ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨σ.symm i, σ.apply_symm_apply i⟩
    rw [himg]
  conv_rhs => rw [← hperm]
  rw [Multiset.map_map]
  rfl

/-- Symmetrized Fock measure on memory multisets:
`muMem ν M = (∏ u : Tok D, |(V_{u.1} * ν_{u.1})|^(M.count u)) / (∏ u : Tok D, (M.count u)!)`. -/
def muMem (ν : D.PrimeElt → ℝ) (M : Multiset (Tok D)) : ℝ :=
  (∏ u : Tok D, (|(D.V_primeUnit u.1 : ℝ) * ν u.1|) ^ (M.count u)) / (multFact M : ℝ)

/-- State-list measure `∏_{p ∈ stateList D s} |ν p|`. -/
def muState (ν : D.PrimeElt → ℝ) (s : D.State) : ℝ :=
  ∏ p ∈ stateList D s, |ν p|

/-- Product Hilbert-space measure `μ(s, M) = muState ν s * muMem ν M` on `SymState D cap`. -/
def muSym (ν : D.PrimeElt → ℝ) {cap : ℕ} (x : SymState D cap) : ℝ :=
  muState D ν x.1 * muMem D ν x.2.1

lemma muMem_zero (ν : D.PrimeElt → ℝ) : muMem D ν 0 = 1 := by
  simp [muMem, multFact_zero]

lemma muMem_pos (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) (M : Multiset (Tok D)) :
    0 < muMem D ν M := by
  unfold muMem
  refine div_pos ?_ (Nat.cast_pos.mpr (multFact_pos M))
  refine Finset.prod_pos (fun u _ => pow_pos ?_ _)
  have hVp : (0 : ℝ) < (D.V_primeUnit u.1 : ℝ) := D.hV_band_pos (D.bandOf u.1)
  have hmul : 0 < (D.V_primeUnit u.1 : ℝ) * ν u.1 := mul_pos hVp (hν u.1)
  rwa [abs_of_pos hmul]

lemma muState_pos (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) (s : D.State) :
    0 < muState D ν s :=
  Finset.prod_pos (fun p _ => abs_pos.mpr (ne_of_gt (hν p)))

lemma muSym_pos (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) {cap : ℕ} (x : SymState D cap) :
    0 < muSym D ν x :=
  mul_pos (muState_pos D ν hν x.1) (muMem_pos D ν hν x.2.1)

lemma muState_eq_prod_nu (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) (s : D.State) :
    muState D ν s = ∏ p ∈ stateList D s, ν p := by
  unfold muState
  exact Finset.prod_congr rfl (fun p _ => abs_of_pos (hν p))

/-! ## Section 3: Symmetric Operators `symG`, `symO`, Adjoint Symmetries & Schur Bounds -/

/-- Vertex-local good-state & reflected-position predicate at `p3 ∈ box3`. -/
def vertexOK (p3 : ℝ × ℝ × ℝ) (s : D.State) : Prop :=
  refPositionOK (D.N : ℝ) D.U D.V s.1.1 p3 ∧
  Int.fract (tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2) ∉ (D.gd_at (D.primesOf s.2)).badSet

lemma walkG_iff_forall_vertexOK {R : ℕ} (p3 : ℝ × ℝ × ℝ) (γ : Fin (2 * R + 1) → D.State) :
    D.walkG γ p3 ↔ ∀ j : Fin (2 * R + 1), vertexOK D p3 (γ j) := by
  unfold DyadOperatorData.walkG walkRegion vertexOK DyadOperatorData.walkZ
  constructor
  · rintro ⟨h1, h2⟩ j; exact ⟨h1 j, h2 j⟩
  · intro h; exact ⟨fun j => (h j).1, fun j => (h j).2⟩

/-- Good-state projected edge kernel `1_{vertexOK s ∧ vertexOK t} * edgeKernel D k s t`. -/
def edgeKernelGood (p3 : ℝ × ℝ × ℝ) {R : ℕ} (k : Fin (2 * R)) (s t : D.State) : ℝ := by
  classical
  exact if vertexOK D p3 s ∧ vertexOK D p3 t then edgeKernel D k s t else 0

lemma abs_edgeKernelGood_le (p3 : ℝ × ℝ × ℝ) {R : ℕ} (k : Fin (2 * R)) (s t : D.State) :
    |edgeKernelGood D p3 k s t| ≤ |edgeKernel D k s t| := by
  unfold edgeKernelGood
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

/-! ### 3A: Fourier-Modified `symGKernel`, Self-Adjointness of `symGKernelAbs`, and Schur Norm `≤ B_G` -/

/-- Fourier-modified `G_j` matrix kernel on `SymState D cap` (using `appendPhaseAverage` so
the kernel depends only on multisets and retains unit-modulus phase bound `≤ 1`). -/
def symGKernel {R cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (j : Fin (2 * R + 1))
    (Φ : (len : Fin (cap + 1)) → (Fin len.1 → D.PrimeElt) → ℂ)
    (x y : SymState D cap) : ℂ :=
  if x.1 = y.1 then
    let z_j := stateLine D x.1
    let η_j := D.eta' R j
    let M := x.2.1
    let M_match := M.filter (fun u => u.2 = z_j u.1)
    (M_match.powerset.map fun trm =>
      ((((-η_j * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ trm.card *
        ((1 - η_j) * ((ϑ⁻¹ : ℝˣ) : ℝ) ^ 2) ^ (M_match.card - trm.card) : ℝ)) : ℂ) *
      ∑ len : Fin (cap + 1),
        ((len.1.factorial : ℂ)⁻¹) *
          ∑ appVec : Fin len.1 → D.PrimeElt,
            if (M - trm) + appMultiset D z_j appVec = y.2.1 then
              (∏ i : Fin len.1,
                ((-η_j * (D.V_primeUnit (appVec i) : ℝ) * ν (appVec i) * ((ϑ⁻¹ : ℝˣ) : ℝ) : ℝ) : ℂ)) *
                appendPhaseAverage (Φ len) appVec
            else 0).sum
  else 0

/-- Positive real majorant kernel `symGKernelAbs` for `symGKernel` (independent of phases `Φ`). -/
def symGKernelAbs {R cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (j : Fin (2 * R + 1)) (x y : SymState D cap) : ℝ :=
  if x.1 = y.1 then
    let z_j := stateLine D x.1
    let η_j := D.eta' R j
    let M := x.2.1
    let M_match := M.filter (fun u => u.2 = z_j u.1)
    (M_match.powerset.map fun trm =>
      ((|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) ^ trm.card *
        (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (M_match.card - trm.card)) *
      ∑ len : Fin (cap + 1),
        ((len.1.factorial : ℝ)⁻¹) *
          ∑ appVec : Fin len.1 → D.PrimeElt,
            if (M - trm) + appMultiset D z_j appVec = y.2.1 then
              ∏ i : Fin len.1,
                (|η_j| * |(D.V_primeUnit (appVec i) : ℝ) * ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)
            else 0).sum
  else 0

lemma symGKernelAbs_nonneg {R cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (j : Fin (2 * R + 1)) (x y : SymState D cap) :
    0 ≤ symGKernelAbs D ν ϑ j x y := by
  unfold symGKernelAbs
  split_ifs
  · refine Multiset.sum_nonneg (fun r hr => ?_)
    rcases Multiset.mem_map.mp hr with ⟨trm, _, rfl⟩
    refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun len _ => mul_nonneg (by positivity) ?_))
    refine Finset.sum_nonneg (fun appVec _ => ?_)
    split_ifs
    · exact Finset.prod_nonneg (fun _ _ => by positivity)
    · exact le_rfl
  · exact le_rfl

private lemma norm_multiset_sum_le {β : Type*} (s : Multiset β) (f : β → ℂ) :
    ‖(s.map f).sum‖ ≤ (s.map (fun x => ‖f x‖)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Pointwise modulus bound `‖symGKernel j Φ x y‖ ≤ symGKernelAbs j x y` whenever `‖Φ‖ ≤ 1`,
using `norm_appendPhaseAverage_le_one`. -/
lemma norm_symGKernel_le {R cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (j : Fin (2 * R + 1))
    (Φ : (len : Fin (cap + 1)) → (Fin len.1 → D.PrimeElt) → ℂ)
    (hΦ : ∀ len v, ‖Φ len v‖ ≤ 1)
    (x y : SymState D cap) :
    ‖symGKernel D ν ϑ j Φ x y‖ ≤ symGKernelAbs D ν ϑ j x y := by
  unfold symGKernel symGKernelAbs
  split_ifs with hxy
  · refine (norm_multiset_sum_le _ _).trans ?_
    have hle : ∀ (s : Multiset (Multiset (Tok D))) (f g : Multiset (Tok D) → ℝ),
        (∀ t ∈ s, f t ≤ g t) → (s.map f).sum ≤ (s.map g).sum := by
      intro s f g hfg
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
        exact add_le_add (hfg a (Multiset.mem_cons_self _ _))
          (ih (fun t ht => hfg t (Multiset.mem_cons_of_mem ht)))
    refine hle _ _ _ (fun trm _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
      abs_mul, abs_neg, abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun len _ => ?_))
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun appVec _ => ?_))
    split_ifs with heq
    · rw [norm_mul, norm_prod]
      have havg : ‖appendPhaseAverage (Φ len) appVec‖ ≤ 1 :=
        norm_appendPhaseAverage_le_one (Φ len) (hΦ len) appVec
      have hprod_eq :
          (∏ i : Fin len.1, ‖((-D.eta' R j * (D.V_primeUnit (appVec i) : ℝ) * ν (appVec i) *
              ((ϑ⁻¹ : ℝˣ) : ℝ) : ℝ) : ℂ)‖) =
          ∏ i : Fin len.1,
            (|D.eta' R j| * |(D.V_primeUnit (appVec i) : ℝ) * ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hrew : -D.eta' R j * (D.V_primeUnit (appVec i) : ℝ) * ν (appVec i) * ((ϑ⁻¹ : ℝˣ) : ℝ) =
            -(D.eta' R j) * ((D.V_primeUnit (appVec i) : ℝ) * ν (appVec i)) * ((ϑ⁻¹ : ℝˣ) : ℝ) := by ring
        rw [hrew, abs_mul, abs_mul, abs_neg]
      rw [hprod_eq]
      calc
        (∏ i : Fin len.1, _) * ‖appendPhaseAverage (Φ len) appVec‖
            ≤ (∏ i : Fin len.1, _) * 1 :=
              mul_le_mul_of_nonneg_left havg (Finset.prod_nonneg (fun _ _ => by positivity))
        _ = _ := mul_one _
    · rw [norm_zero]
  · rw [norm_zero]

/-- **Exact Self-Adjointness of `symGKernelAbs` with respect to `muSym`:**
`symGKernelAbs j x y * muSym x = symGKernelAbs j y x * muSym y` for all `x, y : SymState D cap`. -/
theorem symGKernelAbs_mul_mu_symm {R cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (j : Fin (2 * R + 1)) (x y : SymState D cap) :
    symGKernelAbs D ν ϑ j x y * muSym D ν x =
      symGKernelAbs D ν ϑ j y x * muSym D ν y := by
  by_cases hst : x.1 = y.1
  · -- Core symmetric formula on a fixed `s = x.1 = y.1`!
    have hcore : ∀ (s : D.State) (M₁ M₂ : SymMem D cap),
        let z_j := stateLine D s
        let η_j := D.eta' R j
        let c_rm := |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|
        let c_stay := |1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2
        let a : D.PrimeElt → ℝ := fun p => |(D.V_primeUnit p : ℝ) * ν p|
        symGKernelAbs D ν ϑ j (s, M₁) (s, M₂) * muMem D ν M₁.1 =
          ∑ K ∈ (M₁.1.powerset.toFinset ∩ M₂.1.powerset.toFinset).filter (fun K =>
              (∀ u ∈ M₁.1 - K, u.2 = z_j u.1) ∧ (∀ u ∈ M₂.1 - K, u.2 = z_j u.1)),
            c_rm ^ ((M₁.1 - K).card + (M₂.1 - K).card) *
            c_stay ^ ((K.filter (fun u => u.2 = z_j u.1)).card) *
            ∏ u : Tok D,
              (a u.1) ^ (K.count u + (M₁.1 - K).count u + (M₂.1 - K).count u) /
                (((K.count u).factorial * ((M₁.1 - K).count u).factorial *
                  ((M₂.1 - K).count u).factorial : ℕ) : ℝ) := by
      intro s M₁ M₂ z_j η_j c_rm c_stay a
      let M_match := M₁.1.filter (fun u => u.2 = z_j u.1)
      let emb : D.PrimeElt → Tok D := fun p => ⟨p, z_j p⟩
      have hemb : Function.Injective emb := fun _ _ h => congrArg Sigma.fst h
      -- Express `symGKernelAbs` as a sum over `trm ∈ M_match.powerset.toFinset`
      unfold symGKernelAbs
      rw [if_pos rfl]
      dsimp only
      change (M_match.powerset.map fun trm => _).sum * muMem D ν M₁.1 = _
      rw [multiset_map_sum_eq_finset_sum, Finset.sum_mul]
      -- Simplify the inner `(len, appVec)` sum for each `trm ≤ M_match`
      have hinner_trm : ∀ trm ∈ M_match.powerset.toFinset,
          ((M_match.powerset.count trm : ℝ) *
            ((c_rm ^ trm.card * c_stay ^ (M_match.card - trm.card)) *
              ∑ len : Fin (cap + 1),
                ((len.1.factorial : ℝ)⁻¹) *
                  ∑ appVec : Fin len.1 → D.PrimeElt,
                    if (M₁.1 - trm) + appMultiset D z_j appVec = M₂.1 then
                      ∏ i : Fin len.1, (|η_j| * a (appVec i) * |((ϑ⁻¹ : ℝˣ) : ℝ)|)
                    else 0)) * muMem D ν M₁.1 =
          if (M₁.1 - trm ≤ M₂.1 ∧ ∀ u ∈ M₂.1 - (M₁.1 - trm), u.2 = z_j u.1) then
            let K := M₁.1 - trm
            c_rm ^ (trm.card + (M₂.1 - K).card) *
            c_stay ^ ((K.filter (fun u => u.2 = z_j u.1)).card) *
            ∏ u : Tok D,
              (a u.1) ^ (K.count u + trm.count u + (M₂.1 - K).count u) /
                (((K.count u).factorial * (trm.count u).factorial *
                  ((M₂.1 - K).count u).factorial : ℕ) : ℝ)
          else 0 := by
        intro trm htrm
        have htrm_le_match : trm ≤ M_match := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp htrm)
        have htrm_le_M₁ : trm ≤ M₁.1 := htrm_le_match.trans (Multiset.filter_le _ _)
        let K := M₁.1 - trm
        have hKM₁ : K + trm = M₁.1 := Multiset.sub_add_cancel htrm_le_M₁
        have htrm_supp : ∀ u ∈ trm, u.2 = z_j u.1 := fun u hu =>
          (Multiset.mem_filter.mp (Multiset.mem_of_le htrm_le_match hu)).2
        have hMmatch_eq : M_match = K.filter (fun u => u.2 = z_j u.1) + trm := by
          dsimp only [M_match]
          rw [← hKM₁, Multiset.filter_add, Multiset.filter_eq_self.mpr htrm_supp]
        have hcard_stay : M_match.card - trm.card = (K.filter (fun u => u.2 = z_j u.1)).card := by
          rw [hMmatch_eq, Multiset.card_add, Nat.add_sub_cancel]
        by_cases hcond : K ≤ M₂.1 ∧ ∀ u ∈ M₂.1 - K, u.2 = z_j u.1
        · rw [if_pos hcond]
          let A := M₂.1 - K
          have hKA : K + A = M₂.1 := by rw [add_comm]; exact Multiset.sub_add_cancel hcond.1
          have hA_card_le : A.card ≤ cap := (Multiset.card_le_card (Multiset.sub_le_self M₂.1 K)).trans M₂.2
          let lenA : Fin (cap + 1) := ⟨A.card, Nat.lt_succ_of_le hA_card_le⟩
          have hsum_len :
              (∑ len : Fin (cap + 1),
                ((len.1.factorial : ℝ)⁻¹) *
                  ∑ appVec : Fin len.1 → D.PrimeElt,
                    if K + appMultiset D z_j appVec = M₂.1 then
                      ∏ i : Fin len.1, (|η_j| * a (appVec i) * |((ϑ⁻¹ : ℝˣ) : ℝ)|)
                    else 0) =
              c_rm ^ A.card * (∏ u : Tok D, (a u.1) ^ (A.count u)) / (multFact A : ℝ) := by
            rw [Finset.sum_eq_single lenA]
            · have hiff_app : ∀ appVec : Fin lenA.1 → D.PrimeElt,
                  (K + appMultiset D z_j appVec = M₂.1) ↔ (appMultiset D z_j appVec = A) := by
                intro appVec
                constructor
                · intro h; exact add_left_cancel (h.trans hKA.symm)
                · intro h; rw [h, hKA]
              have hprod_app : ∀ appVec : Fin lenA.1 → D.PrimeElt,
                  appMultiset D z_j appVec = A →
                  (∏ i : Fin lenA.1, (|η_j| * a (appVec i) * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) =
                    c_rm ^ A.card * ∏ u : Tok D, (a u.1) ^ (A.count u) := by
                intro appVec happ
                have hsplit :
                    (∏ i : Fin lenA.1, (|η_j| * a (appVec i) * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) =
                      c_rm ^ lenA.1 * ∏ i : Fin lenA.1, a (appVec i) := by
                  have hrew : ∀ i : Fin lenA.1,
                      |η_j| * a (appVec i) * |((ϑ⁻¹ : ℝˣ) : ℝ)| = c_rm * a (appVec i) := fun _ => by ring
                  simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                rw [hsplit]
                congr 1
                have hmprod : (∏ i : Fin lenA.1, a (appVec i)) = (A.map (fun u => a u.1)).prod := by
                  rw [← happ, appMultiset, Multiset.map_map]
                  rfl
                rw [hmprod]
                -- Rewrite `(A.map (fun u => a u.1)).prod` as `∏ u : Tok D, (a u.1) ^ A.count u`
                have hA_prod : ∀ S : Multiset (Tok D),
                    (S.map (fun u => a u.1)).prod = ∏ u : Tok D, (a u.1) ^ (S.count u) := by
                  intro S
                  induction S using Multiset.induction_on with
                  | empty => simp
                  | cons w S ihS =>
                    rw [Multiset.map_cons, Multiset.prod_cons, ihS]
                    rw [← Finset.mul_prod_erase Finset.univ (fun u : Tok D => (a u.1) ^ ((w ::ₘ S).count u)) (Finset.mem_univ w)]
                    rw [← Finset.mul_prod_erase Finset.univ (fun u : Tok D => (a u.1) ^ (S.count u)) (Finset.mem_univ w)]
                    have hrest :
                        (∏ u ∈ Finset.univ.erase w, (a u.1) ^ ((w ::ₘ S).count u)) =
                          ∏ u ∈ Finset.univ.erase w, (a u.1) ^ (S.count u) := by
                      refine Finset.prod_congr rfl (fun u hu => ?_)
                      rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hu).1]
                    rw [hrest, Multiset.count_cons_self, pow_succ]; ring
                exact hA_prod A
              have hinner_eq :
                  (∑ appVec : Fin lenA.1 → D.PrimeElt,
                    if K + appMultiset D z_j appVec = M₂.1 then
                      ∏ i : Fin lenA.1, (|η_j| * a (appVec i) * |((ϑ⁻¹ : ℝˣ) : ℝ)|)
                    else 0) =
                  (((Finset.univ : Finset (Fin lenA.1 → D.PrimeElt)).filter
                    (fun v => appMultiset D z_j v = A)).card : ℝ) *
                    (c_rm ^ A.card * ∏ u : Tok D, (a u.1) ^ (A.count u)) := by
                rw [← Finset.sum_filter]
                have hf_eq :
                    (Finset.univ : Finset (Fin lenA.1 → D.PrimeElt)).filter
                      (fun v => K + appMultiset D z_j v = M₂.1) =
                    (Finset.univ : Finset (Fin lenA.1 → D.PrimeElt)).filter
                      (fun v => appMultiset D z_j v = A) := by
                  ext v; simp [hiff_app]
                rw [hf_eq]
                calc
                  ∑ v ∈ (Finset.univ : Finset (Fin lenA.1 → D.PrimeElt)).filter
                        (fun v => appMultiset D z_j v = A),
                      ∏ i : Fin lenA.1, (|η_j| * a (v i) * |((ϑ⁻¹ : ℝˣ) : ℝ)|)
                      = ∑ _v ∈ (Finset.univ : Finset (Fin lenA.1 → D.PrimeElt)).filter
                          (fun v => appMultiset D z_j v = A),
                        (c_rm ^ A.card * ∏ u : Tok D, (a u.1) ^ (A.count u)) :=
                          Finset.sum_congr rfl (fun v hv => hprod_app v (Finset.mem_filter.mp hv).2)
                  _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
              rw [hinner_eq]
              have hcnt := card_tuple_map_eq_multiset emb hemb lenA.1 A rfl
                (fun u hu => ⟨u.1, Sigma.ext rfl (heq_of_eq (hcond.2 u hu).symm)⟩)
              have hcnt_r :
                  (((Finset.univ : Finset (Fin lenA.1 → D.PrimeElt)).filter
                      (fun v => appMultiset D z_j v = A)).card : ℝ) * (multFact A : ℝ) =
                    (lenA.1.factorial : ℝ) := by
                exact_mod_cast hcnt
              have hfac_ne : (lenA.1.factorial : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              have hmf_ne : (multFact A : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.ne_of_gt (multFact_pos A))
              have hratio :
                  (lenA.1.factorial : ℝ)⁻¹ *
                    (((Finset.univ : Finset (Fin lenA.1 → D.PrimeElt)).filter
                      (fun v => appMultiset D z_j v = A)).card : ℝ) = (multFact A : ℝ)⁻¹ := by
                field_simp [hfac_ne, hmf_ne]
                linarith [hcnt_r]
              calc
                (lenA.1.factorial : ℝ)⁻¹ *
                    ((((Finset.univ : Finset (Fin lenA.1 → D.PrimeElt)).filter
                      (fun v => appMultiset D z_j v = A)).card : ℝ) *
                      (c_rm ^ A.card * ∏ u : Tok D, (a u.1) ^ (A.count u)))
                    = ((lenA.1.factorial : ℝ)⁻¹ *
                        (((Finset.univ : Finset (Fin lenA.1 → D.PrimeElt)).filter
                          (fun v => appMultiset D z_j v = A)).card : ℝ)) *
                        (c_rm ^ A.card * ∏ u : Tok D, (a u.1) ^ (A.count u)) := by ring
                _ = (multFact A : ℝ)⁻¹ * (c_rm ^ A.card * ∏ u : Tok D, (a u.1) ^ (A.count u)) := by
                      rw [hratio]
                _ = _ := by rw [div_eq_inv_mul]
            · intro len _ hne
              suffices h0 : ∀ appVec : Fin len.1 → D.PrimeElt, K + appMultiset D z_j appVec ≠ M₂.1 by
                simp [h0]
              intro appVec heq
              have hcard_eq := congrArg Multiset.card heq
              rw [Multiset.card_add, card_appMultiset, ← hKA, Multiset.card_add] at hcard_eq
              exact hne (Fin.ext (by dsimp [lenA]; omega))
            · intro h; exact absurd (Finset.mem_univ lenA) h
          rw [hsum_len, hcard_stay, count_powerset_eq_prod_choose]
          -- Combine all four `∏ u : Tok D` factors!
          unfold muMem multFact
          have hchoose_prod :
              (((∏ u : Tok D, (M_match.count u).choose (trm.count u) : ℕ) : ℝ)) =
                ∏ u : Tok D, (((M₁.1.count u).factorial : ℝ) /
                  (((K.count u).factorial * (trm.count u).factorial : ℕ) : ℝ)) := by
            push_cast
            refine Finset.prod_congr rfl (fun u _ => ?_)
            have hM₁_cnt : M₁.1.count u = K.count u + trm.count u := by
              rw [← hKM₁, Multiset.count_add]
            by_cases hu : u.2 = z_j u.1
            · have hmatch_u : M_match.count u = M₁.1.count u := by
                dsimp only [M_match]; rw [Multiset.count_filter, if_pos hu]
              rw [hmatch_u]
              have hle : trm.count u ≤ M₁.1.count u := by omega
              have hch := Nat.choose_mul_factorial_mul_factorial hle
              have hsub : M₁.1.count u - trm.count u = K.count u := by omega
              rw [hsub] at hch
              have hch_r :
                  ((M₁.1.count u).choose (trm.count u) : ℝ) *
                    (((K.count u).factorial : ℝ) * ((trm.count u).factorial : ℝ)) =
                  ((M₁.1.count u).factorial : ℝ) := by
                have hnat : (M₁.1.count u).choose (trm.count u) * ((K.count u).factorial * (trm.count u).factorial) =
                    (M₁.1.count u).factorial := by linarith [hch]
                have := congrArg (fun n : ℕ => (n : ℝ)) hnat
                simpa [Nat.cast_mul] using this
              have hden_ne : (((K.count u).factorial : ℝ) * ((trm.count u).factorial : ℝ)) ≠ 0 :=
                mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
                  (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
              exact (eq_div_iff hden_ne).mpr hch_r
            · have ht0 : trm.count u = 0 := Multiset.count_eq_zero.mpr (fun h => hu (htrm_supp u h))
              have hKeq : K.count u = M₁.1.count u := by omega
              have hfac_ne : ((M₁.1.count u).factorial : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              simp only [ht0, hKeq, Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, mul_one]
              exact (div_self hfac_ne).symm
          rw [hchoose_prod]
          have hprod_combine :
              (∏ u : Tok D, (((M₁.1.count u).factorial : ℝ) /
                  (((K.count u).factorial * (trm.count u).factorial : ℕ) : ℝ))) *
              ((∏ u : Tok D, (a u.1) ^ (A.count u)) /
                (((∏ u : Tok D, (A.count u).factorial : ℕ) : ℝ))) *
              ((∏ u : Tok D, (a u.1) ^ (M₁.1.count u)) /
                (((∏ u : Tok D, (M₁.1.count u).factorial : ℕ) : ℝ))) =
              ∏ u : Tok D,
                (a u.1) ^ (K.count u + trm.count u + A.count u) /
                  (((K.count u).factorial * (trm.count u).factorial * (A.count u).factorial : ℕ) : ℝ) := by
            push_cast
            rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib,
              ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl (fun u _ => ?_)
            have hM₁_cnt : M₁.1.count u = K.count u + trm.count u := by
              rw [← hKM₁, Multiset.count_add]
            have hf1 : ((M₁.1.count u).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hf2 : ((K.count u).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hf3 : ((trm.count u).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hf4 : ((A.count u).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            rw [hM₁_cnt, pow_add, pow_add]
            field_simp [hf1, hf2, hf3, hf4]
            ring
          calc
            _ = (c_rm ^ (trm.card + A.card) * c_stay ^ ((K.filter (fun u => u.2 = z_j u.1)).card)) *
                ((∏ u : Tok D, (((M₁.1.count u).factorial : ℝ) /
                    (((K.count u).factorial * (trm.count u).factorial : ℕ) : ℝ))) *
                 ((∏ u : Tok D, (a u.1) ^ (A.count u)) /
                    (((∏ u : Tok D, (A.count u).factorial : ℕ) : ℝ))) *
                 ((∏ u : Tok D, (a u.1) ^ (M₁.1.count u)) /
                    (((∏ u : Tok D, (M₁.1.count u).factorial : ℕ) : ℝ)))) := by
                  rw [pow_add]; ring
            _ = _ := by rw [hprod_combine]
        · rw [if_neg hcond]
          suffices h0 : ∀ (len : Fin (cap + 1)) (appVec : Fin len.1 → D.PrimeElt),
              M₁.1 - trm + appMultiset D z_j appVec ≠ M₂.1 by
            simp [h0]
          intro len appVec heq
          apply hcond
          refine ⟨heq ▸ Multiset.le_add_right K _, ?_⟩
          have hsub : M₂.1 - K = appMultiset D z_j appVec := by
            rw [← heq]; exact add_tsub_cancel_left K _
          rw [hsub]
          intro u hu
          rcases Multiset.mem_map.mp hu with ⟨i, _, rfl⟩
          rfl
      have hlhs_rew :
          (∑ trm ∈ M_match.powerset.toFinset,
            (M_match.powerset.count trm •
              ((c_rm ^ trm.card * c_stay ^ (M_match.card - trm.card)) *
                ∑ len : Fin (cap + 1),
                  ((len.1.factorial : ℝ)⁻¹) *
                    ∑ appVec : Fin len.1 → D.PrimeElt,
                      if (M₁.1 - trm) + appMultiset D z_j appVec = M₂.1 then
                        ∏ i : Fin len.1, (|η_j| * a (appVec i) * |((ϑ⁻¹ : ℝˣ) : ℝ)|)
                      else 0)) * muMem D ν M₁.1) =
          ∑ trm ∈ M_match.powerset.toFinset.filter
              (fun trm => M₁.1 - trm ≤ M₂.1 ∧ ∀ u ∈ M₂.1 - (M₁.1 - trm), u.2 = z_j u.1),
            let K := M₁.1 - trm
            c_rm ^ (trm.card + (M₂.1 - K).card) *
            c_stay ^ ((K.filter (fun u => u.2 = z_j u.1)).card) *
            ∏ u : Tok D,
              (a u.1) ^ (K.count u + trm.count u + (M₂.1 - K).count u) /
                (((K.count u).factorial * (trm.count u).factorial *
                  ((M₂.1 - K).count u).factorial : ℕ) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun trm htrm => ?_)
        rw [nsmul_eq_mul]
        exact hinner_trm trm htrm
      rw [hlhs_rew]
      -- Biject `trm ↦ K := M₁.1 - trm` (inverse `K ↦ M₁.1 - K`)!
      refine Finset.sum_bij (fun trm _ => M₁.1 - trm) ?_ ?_ ?_ ?_
      · intro trm htrm
        rcases Finset.mem_filter.mp htrm with ⟨htrm_p, hle2, hsupp2⟩
        have htrm_match : trm ≤ M_match := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp htrm_p)
        have htrm_le1 : trm ≤ M₁.1 := htrm_match.trans (Multiset.filter_le _ _)
        have hK_le1 : M₁.1 - trm ≤ M₁.1 := Multiset.sub_le_self M₁.1 trm
        have hM1_sub_K : M₁.1 - (M₁.1 - trm) = trm := by
          ext u
          rw [Multiset.count_sub, Multiset.count_sub]
          have := Multiset.count_le_of_le u htrm_le1
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hK_le1),
           Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr hle2)⟩,
          ?_, hsupp2⟩
        rw [hM1_sub_K]
        intro u hu
        exact (Multiset.mem_filter.mp (Multiset.mem_of_le htrm_match hu)).2
      · intro trm₁ h1 trm₂ h2 heq
        have hle1 : trm₁ ≤ M₁.1 :=
          (Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h1).1)).trans
            (Multiset.filter_le _ _)
        have hle2 : trm₂ ≤ M₁.1 :=
          (Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp h2).1)).trans
            (Multiset.filter_le _ _)
        ext u
        have hc := congrArg (fun S : Multiset (Tok D) => S.count u) heq
        dsimp only at hc
        rw [Multiset.count_sub, Multiset.count_sub] at hc
        have h1u := Multiset.count_le_of_le u hle1
        have h2u := Multiset.count_le_of_le u hle2
        omega
      · intro K hK
        rcases Finset.mem_filter.mp hK with ⟨hK_int, hsupp1, hsupp2⟩
        rcases Finset.mem_inter.mp hK_int with ⟨hK1, hK2⟩
        have hKle1 : K ≤ M₁.1 := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hK1)
        have hKle2 : K ≤ M₂.1 := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hK2)
        let trm := M₁.1 - K
        have hM1_sub_trm : M₁.1 - trm = K := by
          ext u
          rw [Multiset.count_sub, Multiset.count_sub]
          have := Multiset.count_le_of_le u hKle1
          omega
        have htrm_match : trm ≤ M_match := by
          rw [Multiset.le_iff_count]
          intro u
          by_cases hu : u ∈ trm
          · have hzu := hsupp1 u hu
            dsimp only [M_match]
            rw [Multiset.count_filter, if_pos hzu, Multiset.count_sub]
            omega
          · rw [Multiset.count_eq_zero.mpr hu]; exact Nat.zero_le _
        refine ⟨trm, Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr htrm_match),
           by rw [hM1_sub_trm]; exact ⟨hKle2, hsupp2⟩⟩, hM1_sub_trm⟩
      · intro trm htrm
        have hle1 : trm ≤ M₁.1 :=
          (Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp htrm).1)).trans
            (Multiset.filter_le _ _)
        have hM1_sub_K : M₁.1 - (M₁.1 - trm) = trm := by
          ext u
          rw [Multiset.count_sub, Multiset.count_sub]
          have := Multiset.count_le_of_le u hle1
          omega
        dsimp only
        rw [hM1_sub_K]
    rcases x with ⟨s, M₁⟩
    rcases y with ⟨t, M₂⟩
    dsimp only at hst
    subst hst
    unfold muSym
    dsimp only
    rw [show symGKernelAbs D ν ϑ j (s, M₁) (s, M₂) * (muState D ν s * muMem D ν M₁.1) =
        muState D ν s * (symGKernelAbs D ν ϑ j (s, M₁) (s, M₂) * muMem D ν M₁.1) by ring]
    rw [show symGKernelAbs D ν ϑ j (s, M₂) (s, M₁) * (muState D ν s * muMem D ν M₂.1) =
        muState D ν s * (symGKernelAbs D ν ϑ j (s, M₂) (s, M₁) * muMem D ν M₂.1) by ring]
    congr 1
    rw [hcore s M₁ M₂, hcore s M₂ M₁]
    have hfilt_eq :
        (M₁.1.powerset.toFinset ∩ M₂.1.powerset.toFinset).filter (fun K =>
            (∀ u ∈ M₁.1 - K, u.2 = stateLine D s u.1) ∧ (∀ u ∈ M₂.1 - K, u.2 = stateLine D s u.1)) =
        (M₂.1.powerset.toFinset ∩ M₁.1.powerset.toFinset).filter (fun K =>
            (∀ u ∈ M₂.1 - K, u.2 = stateLine D s u.1) ∧ (∀ u ∈ M₁.1 - K, u.2 = stateLine D s u.1)) := by
      ext K; simp [and_comm]
    rw [hfilt_eq]
    refine Finset.sum_congr rfl (fun K _ => ?_)
    have h1 : (M₁.1 - K).card + (M₂.1 - K).card = (M₂.1 - K).card + (M₁.1 - K).card := add_comm _ _
    rw [h1]
    congr 1
    refine Finset.prod_congr rfl (fun u _ => ?_)
    have h2 : K.count u + (M₁.1 - K).count u + (M₂.1 - K).count u =
        K.count u + (M₂.1 - K).count u + (M₁.1 - K).count u := by omega
    have h3 : (K.count u).factorial * ((M₁.1 - K).count u).factorial * ((M₂.1 - K).count u).factorial =
        (K.count u).factorial * ((M₂.1 - K).count u).factorial * ((M₁.1 - K).count u).factorial := by ring
    rw [h2, h3]
  · unfold symGKernelAbs
    rw [if_neg hst, if_neg (Ne.symm hst), zero_mul, zero_mul]

/-- Row-sum Schur bound for `symGKernelAbs` with weight `w(s, M) = v₀ ^ M.card`:
`∑ y, symGKernelAbs j x y * (v₀^|y.2| / v₀^|x.2|) ≤ exp(v₀ * η_max * |ϑ⁻¹| * S_tot)`. -/
theorem symGKernelAbs_row_sum_le {R cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (j : Fin (2 * R + 1))
    {v₀ η_max S_tot : ℝ}
    (hv₀ : 1 ≤ v₀)
    (hη_le : |D.eta' R j| ≤ η_max)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot)
    (hschur : |1 - D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2 + |D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀ ≤ 1)
    (x : SymState D cap) :
    ∑ y : SymState D cap, symGKernelAbs D ν ϑ j x y * (v₀ ^ y.2.1.card / v₀ ^ x.2.1.card) ≤
      Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) := by
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le zero_lt_one hv₀
  let s := x.1
  let M := x.2.1
  let z_j := stateLine D s
  let η_j := D.eta' R j
  let M_match := M.filter (fun u => u.2 = z_j u.1)
  -- Collapse `y.1 = s`
  have hcol_s :
      (∑ y : SymState D cap, symGKernelAbs D ν ϑ j x y * (v₀ ^ y.2.1.card / v₀ ^ M.card)) =
        ∑ M' : SymMem D cap, symGKernelAbs D ν ϑ j x (s, M') * (v₀ ^ M'.1.card / v₀ ^ M.card) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_single s (fun t _ hne => ?_) (fun h => absurd (Finset.mem_univ s) h)
    refine Finset.sum_eq_zero (fun M' _ => ?_)
    unfold symGKernelAbs
    rw [if_neg (Ne.symm hne), zero_mul]
  rw [hcol_s]
  -- Swap `∑ M'` inside `M_match.powerset`, `len`, and `appVec`
  have hswap :
      (∑ M' : SymMem D cap, symGKernelAbs D ν ϑ j x (s, M') * (v₀ ^ M'.1.card / v₀ ^ M.card)) ≤
      (M_match.powerset.map fun trm =>
        ((|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀) ^ trm.card *
          (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (M_match.card - trm.card))).sum *
      (∑ len : Fin (cap + 1),
        ((len.1.factorial : ℝ)⁻¹) *
          (v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|) ^ len.1) := by
    have hstep1 :
        (∑ M' : SymMem D cap, symGKernelAbs D ν ϑ j x (s, M') * (v₀ ^ M'.1.card / v₀ ^ M.card)) =
        (M_match.powerset.map fun trm =>
          ((|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) ^ trm.card *
            (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (M_match.card - trm.card)) *
          ∑ len : Fin (cap + 1),
            ((len.1.factorial : ℝ)⁻¹) *
              ∑ appVec : Fin len.1 → D.PrimeElt,
                ∑ M' : SymMem D cap,
                  if (M - trm) + appMultiset D z_j appVec = M'.1 then
                    (∏ i : Fin len.1,
                      (|η_j| * |(D.V_primeUnit (appVec i) : ℝ) * ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) *
                      (v₀ ^ M'.1.card / v₀ ^ M.card)
                  else 0).sum := by
      have hterm_M' : ∀ M' : SymMem D cap,
          symGKernelAbs D ν ϑ j x (s, M') * (v₀ ^ M'.1.card / v₀ ^ M.card) =
          (M_match.powerset.map fun trm =>
            ((|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) ^ trm.card *
              (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (M_match.card - trm.card)) *
            ∑ len : Fin (cap + 1),
              ((len.1.factorial : ℝ)⁻¹) *
                ∑ appVec : Fin len.1 → D.PrimeElt,
                  if (M - trm) + appMultiset D z_j appVec = M'.1 then
                    (∏ i : Fin len.1,
                      (|η_j| * |(D.V_primeUnit (appVec i) : ℝ) * ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) *
                      (v₀ ^ M'.1.card / v₀ ^ M.card)
                  else 0).sum := by
        intro M'
        unfold symGKernelAbs
        rw [if_pos rfl]
        dsimp only
        rw [← Multiset.sum_map_mul_right]
        refine congrArg Multiset.sum (Multiset.map_congr rfl (fun trm _ => ?_))
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl (fun len _ => ?_)
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl (fun appVec _ => ?_)
        dsimp only [s, M, z_j, η_j, M_match]
        split_ifs <;> ring
      simp_rw [hterm_M']
      -- Pull `∑ M'` inside `Multiset.sum`
      have hsum_ms : ∀ (S : Multiset (Multiset (Tok D))) (F : Multiset (Tok D) → SymMem D cap → ℝ),
          (∑ M' : SymMem D cap, (S.map (fun t => F t M')).sum) =
            (S.map (fun t => ∑ M' : SymMem D cap, F t M')).sum := by
        intro S F
        induction S using Multiset.induction_on with
        | empty => simp
        | cons a S ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
      rw [hsum_ms]
      refine congrArg Multiset.sum (Multiset.map_congr rfl (fun trm _ => ?_))
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun len _ => ?_)
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
    rw [hstep1]
    rw [← Multiset.sum_map_mul_right]
    have hle_ms : ∀ (S : Multiset (Multiset (Tok D))) (f g : Multiset (Tok D) → ℝ),
        (∀ t ∈ S, f t ≤ g t) → (S.map f).sum ≤ (S.map g).sum := by
      intro S f g hfg
      induction S using Multiset.induction_on with
      | empty => simp
      | cons a S ih =>
        rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
        exact add_le_add (hfg a (Multiset.mem_cons_self _ _))
          (ih (fun t ht => hfg t (Multiset.mem_cons_of_mem ht)))
    refine hle_ms _ _ _ (fun trm htrm => ?_)
    have htrm_le : trm ≤ M := (Multiset.mem_powerset.mp htrm).trans (Multiset.filter_le _ _)
    have htrm_card_le : trm.card ≤ M.card := Multiset.card_le_card htrm_le
    -- For each `(len, appVec)`, the `∑ M'` has at most one nonzero term with `v₀^|M'| / v₀^|M| = v₀^len / v₀^|trm|`
    have hinner_le :
        (∑ len : Fin (cap + 1),
          ((len.1.factorial : ℝ)⁻¹) *
            ∑ appVec : Fin len.1 → D.PrimeElt,
              ∑ M' : SymMem D cap,
                if (M - trm) + appMultiset D z_j appVec = M'.1 then
                  (∏ i : Fin len.1,
                    (|η_j| * |(D.V_primeUnit (appVec i) : ℝ) * ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) *
                    (v₀ ^ M'.1.card / v₀ ^ M.card)
                else 0) ≤
        (v₀ ^ trm.card)⁻¹ *
          ∑ len : Fin (cap + 1),
            ((len.1.factorial : ℝ)⁻¹) *
              (v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|) ^ len.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun len _ => ?_)
      have hrew_rhs :
          (v₀ ^ trm.card)⁻¹ * (((len.1.factorial : ℝ)⁻¹) *
            (v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|) ^ len.1) =
          ((len.1.factorial : ℝ)⁻¹) *
            ((v₀ ^ trm.card)⁻¹ *
              (v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|) ^ len.1) := by
        ring
      rw [hrew_rhs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hvec_le : ∀ appVec : Fin len.1 → D.PrimeElt,
          (∑ M' : SymMem D cap,
            if (M - trm) + appMultiset D z_j appVec = M'.1 then
              (∏ i : Fin len.1,
                (|η_j| * |(D.V_primeUnit (appVec i) : ℝ) * ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|)) *
                (v₀ ^ M'.1.card / v₀ ^ M.card)
            else 0) ≤
          (v₀ ^ trm.card)⁻¹ *
            ∏ i : Fin len.1,
              (v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * (|(D.V_primeUnit (appVec i) : ℝ)| * |ν (appVec i)|)) := by
        intro appVec
        let M_new := (M - trm) + appMultiset D z_j appVec
        have hcard_new : M_new.card = M.card - trm.card + len.1 := by
          dsimp only [M_new]
          rw [Multiset.card_add, card_appMultiset, Multiset.card_sub htrm_le]
        have hv_ratio : v₀ ^ M_new.card / v₀ ^ M.card = (v₀ ^ trm.card)⁻¹ * v₀ ^ len.1 := by
          rw [hcard_new, pow_add]
          have hM_eq : M.card = (M.card - trm.card) + trm.card := (Nat.sub_add_cancel htrm_card_le).symm
          have hv1 : v₀ ^ M.card = v₀ ^ (M.card - trm.card) * v₀ ^ trm.card := by
            conv_lhs => rw [hM_eq]; rw [pow_add]
          rw [hv1]
          have hne1 : v₀ ^ (M.card - trm.card) ≠ 0 := pow_ne_zero _ (ne_of_gt hv₀_pos)
          have hne2 : v₀ ^ trm.card ≠ 0 := pow_ne_zero _ (ne_of_gt hv₀_pos)
          field_simp [hne1, hne2]
        by_cases hcap : M_new.card ≤ cap
        · rw [Finset.sum_eq_single (⟨M_new, hcap⟩ : SymMem D cap)]
          · rw [if_pos rfl, hv_ratio]
            refine le_of_eq ?_
            have hprod_v :
                (∏ i : Fin len.1,
                  (v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * (|(D.V_primeUnit (appVec i) : ℝ)| * |ν (appVec i)|))) =
                v₀ ^ len.1 *
                  ∏ i : Fin len.1,
                    (|η_j| * |(D.V_primeUnit (appVec i) : ℝ) * ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) := by
              have hcongr : ∀ i : Fin len.1,
                  v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * (|(D.V_primeUnit (appVec i) : ℝ)| * |ν (appVec i)|) =
                  v₀ * (|η_j| * |(D.V_primeUnit (appVec i) : ℝ) * ν (appVec i)| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) := by
                intro i; rw [abs_mul]; ring
              simp_rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [hprod_v]; ring
          · intro M' _ hne
            rw [if_neg (fun h => hne (Subtype.ext h.symm))]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have h0 : ∀ M' : SymMem D cap, M_new ≠ M'.1 := fun M' heq => hcap (heq ▸ M'.2)
          simp only [M_new] at h0
          rw [Finset.sum_eq_zero (fun M' _ => if_neg (h0 M'))]
          exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => by positivity))
      refine (Finset.sum_le_sum (fun appVec _ => hvec_le appVec)).trans (le_of_eq ?_)
      rw [← Finset.mul_sum]
      congr 1
      rw [← Fintype.prod_sum (fun (_ : Fin len.1) (p : D.PrimeElt) =>
        v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * (|(D.V_primeUnit p : ℝ)| * |ν p|))]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    calc
      _ ≤ ((|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)|) ^ trm.card *
            (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (M_match.card - trm.card)) *
          ((v₀ ^ trm.card)⁻¹ *
            ∑ len : Fin (cap + 1),
              ((len.1.factorial : ℝ)⁻¹) *
                (v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|) ^ len.1) :=
        mul_le_mul_of_nonneg_left hinner_le (by positivity)
      _ = _ := by
        rw [div_pow, div_eq_mul_inv]
        ring
  -- Bound the two factors: powerset binomial `≤ 1` and truncated exponential `≤ Real.exp (...)`
  have hpow_le_one :
      (M_match.powerset.map fun trm =>
        ((|η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀) ^ trm.card *
          (|1 - η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2) ^ (M_match.card - trm.card))).sum ≤ 1 := by
    rw [sum_map_powerset_binomial]
    exact pow_le_one₀ (by positivity) (by linarith [hschur])
  have hS_arg_le :
      v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * (∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|) ≤
        v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot := by
    have hsum_nn : 0 ≤ ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hη_nn : 0 ≤ η_max := le_trans (abs_nonneg _) hη_le
    calc
      v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * (∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|)
          ≤ v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * (∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|) := by
            have h1 : v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ≤ v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le (le_of_lt hv₀_pos)) (abs_nonneg _)
            exact mul_le_mul_of_nonneg_right h1 hsum_nn
      _ ≤ v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot :=
            mul_le_mul_of_nonneg_left hStot (by positivity)
  have hexp_le :
      (∑ len : Fin (cap + 1),
        ((len.1.factorial : ℝ)⁻¹) *
          (v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|) ^ len.1) ≤
      Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) := by
    set X := v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|
    have hX_nn : 0 ≤ X := by
      have hsum_nn : 0 ≤ ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      dsimp only [X]; positivity
    calc
      (∑ len : Fin (cap + 1), ((len.1.factorial : ℝ)⁻¹) * X ^ len.1)
          = ∑ k ∈ Finset.range (cap + 1), X ^ k / (k.factorial : ℝ) := by
            rw [Fin.sum_univ_eq_sum_range (fun k => ((k.factorial : ℝ)⁻¹) * X ^ k) (cap + 1)]
            refine Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ Real.exp X := Real.sum_le_exp_of_nonneg hX_nn (cap + 1)
      _ ≤ Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) := Real.exp_le_exp.mpr hS_arg_le
  have hsum_len_nn : 0 ≤ ∑ len : Fin (cap + 1),
      ((len.1.factorial : ℝ)⁻¹) *
        (v₀ * |η_j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| * ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|) ^ len.1 := by
    refine Finset.sum_nonneg (fun len _ => mul_nonneg (by positivity) (pow_nonneg ?_ _))
    have hsum_nn : 0 ≤ ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    positivity
  calc
    _ ≤ _ := hswap
    _ ≤ 1 * Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) :=
        mul_le_mul hpow_le_one hexp_le hsum_len_nn zero_le_one
    _ = Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) := one_mul _

/-- **Uniform `L²(μ)` Operator-Norm Bound for Every Fourier-Modified `G_j` Operator:**
using `weighted_schur_norm_le` + exact self-adjointness `symGKernelAbs_mul_mu_symm`! -/
theorem symG_mod_norm_le {R cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (hν : ∀ p, 0 < ν p)
    (j : Fin (2 * R + 1))
    (Φ : (len : Fin (cap + 1)) → (Fin len.1 → D.PrimeElt) → ℂ)
    (hΦ : ∀ len v, ‖Φ len v‖ ≤ 1)
    {v₀ η_max S_tot : ℝ}
    (hv₀ : 1 ≤ v₀)
    (hη_le : |D.eta' R j| ≤ η_max)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot)
    (hschur : |1 - D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2 + |D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀ ≤ 1)
    (g : SymState D cap → ℂ) :
    wNorm (muSym D ν) (kernelOp (symGKernel D ν ϑ j Φ) g) ≤
      Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot) * wNorm (muSym D ν) g := by
  let B_G := Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
  have hBG_nn : 0 ≤ B_G := le_of_lt (Real.exp_pos _)
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le zero_lt_one hv₀
  let w : SymState D cap → ℝ := fun x => v₀ ^ x.2.1.card
  have hw_pos : ∀ x, 0 < w x := fun x => pow_pos hv₀_pos _
  have hrow : ∀ x : SymState D cap,
      ∑ y : SymState D cap, ‖symGKernel D ν ϑ j Φ x y‖ * (w y / w x) ≤ B_G := by
    intro x
    calc
      ∑ y : SymState D cap, ‖symGKernel D ν ϑ j Φ x y‖ * (w y / w x)
          ≤ ∑ y : SymState D cap, symGKernelAbs D ν ϑ j x y * (w y / w x) :=
            Finset.sum_le_sum (fun y _ =>
              mul_le_mul_of_nonneg_right (norm_symGKernel_le D ν ϑ j Φ hΦ x y) (by positivity))
      _ ≤ B_G := symGKernelAbs_row_sum_le D ν ϑ j hv₀ hη_le hStot hschur x
  have hcol : ∀ y : SymState D cap,
      ∑ x : SymState D cap, ‖symGKernel D ν ϑ j Φ x y‖ * (muSym D ν x / muSym D ν y) * (w x / w y) ≤ B_G := by
    intro y
    have hμy_pos : 0 < muSym D ν y := muSym_pos D ν hν y
    calc
      ∑ x : SymState D cap, ‖symGKernel D ν ϑ j Φ x y‖ * (muSym D ν x / muSym D ν y) * (w x / w y)
          ≤ ∑ x : SymState D cap,
              symGKernelAbs D ν ϑ j x y * (muSym D ν x / muSym D ν y) * (w x / w y) :=
            Finset.sum_le_sum (fun x _ =>
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (norm_symGKernel_le D ν ϑ j Φ hΦ x y)
                  (div_nonneg (le_of_lt (muSym_pos D ν hν x)) (le_of_lt hμy_pos)))
                (div_nonneg (le_of_lt (hw_pos x)) (le_of_lt (hw_pos y))))
      _ = ∑ x : SymState D cap, symGKernelAbs D ν ϑ j y x * (w x / w y) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            have hsym := symGKernelAbs_mul_mu_symm D ν ϑ j x y
            have hne : muSym D ν y ≠ 0 := ne_of_gt hμy_pos
            have h1 : symGKernelAbs D ν ϑ j x y * (muSym D ν x / muSym D ν y) = symGKernelAbs D ν ϑ j y x := by
              rw [← mul_div_assoc, hsym, mul_div_cancel_right₀ _ hne]
            rw [h1]
      _ ≤ B_G := symGKernelAbs_row_sum_le D ν ϑ j hv₀ hη_le hStot hschur y
  have hsch := weighted_schur_norm_le (muSym D ν) w (muSym_pos D ν hν) hw_pos
    (symGKernel D ν ϑ j Φ) B_G B_G hBG_nn hBG_nn hrow hcol g
  rwa [Real.sqrt_mul_self hBG_nn] at hsch

/-! ### 3B: Symmetric `symOKernel`, Unmodified `symO`, Adjoint Symmetry of `symOKernelAbs`, and Schur Norm `≤ B_O` -/

/-- Multiset of tokens `(p, z p)` for a `Finset D.PrimeElt`. -/
def tokMultiset (z : (p : D.PrimeElt) → Option (ZMod p.1)) (S : Finset D.PrimeElt) : Multiset (Tok D) :=
  S.val.map (fun p => (⟨p, z p⟩ : Tok D))

lemma count_tokMultiset (z : (p : D.PrimeElt) → Option (ZMod p.1)) (S : Finset D.PrimeElt) (u : Tok D) :
    (tokMultiset D z S).count u = if u.1 ∈ S ∧ u.2 = z u.1 then 1 else 0 := by
  unfold tokMultiset
  have hnodup : (S.val.map (fun p => (⟨p, z p⟩ : Tok D))).Nodup :=
    Multiset.Nodup.map (fun _ _ h => congrArg Sigma.fst h) S.nodup
  have hiff : (u ∈ S.val.map (fun p => (⟨p, z p⟩ : Tok D))) ↔ (u.1 ∈ S ∧ u.2 = z u.1) := by
    simp only [Multiset.mem_map, Finset.mem_val]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨hp, rfl⟩
    · rintro ⟨hp, hz⟩; exact ⟨u.1, hp, Sigma.ext rfl (heq_of_eq hz.symm)⟩
  by_cases hc : u.1 ∈ S ∧ u.2 = z u.1
  · rw [if_pos hc, Multiset.count_eq_one_of_mem hnodup (hiff.mpr hc)]
  · rw [if_neg hc, Multiset.count_eq_zero.mpr (mt hiff.mp hc)]

lemma card_tokMultiset (z : (p : D.PrimeElt) → Option (ZMod p.1)) (S : Finset D.PrimeElt) :
    (tokMultiset D z S).card = S.card := by
  simp [tokMultiset]

/-- Fourier-modified `O_k` matrix kernel on `SymState D cap`. -/
def symOKernel {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (k : Fin (2 * R))
    (ψ_O : D.State → D.State → Finset D.PrimeElt → ℂ)
    (x y : SymState D cap) : ℂ :=
  let s := x.1
  let t := y.1
  let M := x.2.1
  let M' := y.2.1
  let L := stateList D s
  let L' := stateList D t
  let z_s := stateLine D s
  let z_t := stateLine D t
  if ∀ p ∈ L ∩ L', z_s p = z_t p then
    (edgeKernelGood D p3 k s t : ℂ) *
      ∑ dep ∈ (L \ L').powerset,
        ∑ ret ∈ (L' \ L).powerset,
          if (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧
             (M + tokMultiset D z_s dep) - tokMultiset D z_t ret = M' then
            (((∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
              ((ϑ : ℝ) ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
                (M'.filter (fun u => u.2 = z_t u.1)).card)) *
              (∏ p ∈ ret, (((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)) *
              (∏ p ∈ (L' \ L) \ ret, ν p) : ℝ) : ℂ) *
              ψ_O s t ret
          else 0
  else 0

/-- **The Canonical Unmodified Edge Operator `symO` on `L²(SymState D cap, muSym D ν)`:**
obtained from `symOKernel` with trivial phase `ψ_O = 1`. -/
def symO {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (k : Fin (2 * R)) : (SymState D cap → ℂ) → (SymState D cap → ℂ) :=
  kernelOp (symOKernel D p3 ν ϑ k (fun _ _ _ => 1))

/-- Parameterized positive real majorant kernel `symOKernelAbs` for `O_k` with arbitrary edge kernel
`K_edge : D.State → D.State → ℝ`. -/
def symOKernelAbs {cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (K_edge : D.State → D.State → ℝ) (x y : SymState D cap) : ℝ :=
  let s := x.1
  let t := y.1
  let M := x.2.1
  let M' := y.2.1
  let L := stateList D s
  let L' := stateList D t
  let z_s := stateLine D s
  let z_t := stateLine D t
  if ∀ p ∈ L ∩ L', z_s p = z_t p then
    |K_edge s t| *
      ∑ dep ∈ (L \ L').powerset,
        ∑ ret ∈ (L' \ L).powerset,
          if (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧
             (M + tokMultiset D z_s dep) - tokMultiset D z_t ret = M' then
            (∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
              (|(ϑ : ℝ)| ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
                (M'.filter (fun u => u.2 = z_t u.1)).card)) *
              (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
              (∏ p ∈ (L' \ L) \ ret, |ν p|)
          else 0
  else 0

lemma norm_symOKernel_le {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (k : Fin (2 * R))
    (ψ_O : D.State → D.State → Finset D.PrimeElt → ℂ)
    (hψ : ∀ s t ret, ‖ψ_O s t ret‖ ≤ 1)
    (x y : SymState D cap) :
    ‖symOKernel D p3 ν ϑ k ψ_O x y‖ ≤ symOKernelAbs D ν ϑ (edgeKernelGood D p3 k) x y := by
  unfold symOKernel symOKernelAbs
  dsimp only
  split_ifs with hline
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun dep _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ret _ => ?_))
    split_ifs with hc
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_pow, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
      have hcnt_abs :
          (∏ p ∈ ret, |(x.2.1.count ⟨p, stateLine D y.1 p⟩ : ℝ)|) =
            ∏ p ∈ ret, (x.2.1.count ⟨p, stateLine D y.1 p⟩ : ℝ) :=
        Finset.prod_congr rfl (fun p _ => abs_of_nonneg (Nat.cast_nonneg _))
      rw [hcnt_abs]
      calc
        _ * ‖ψ_O x.1 y.1 ret‖ ≤ _ * 1 :=
          mul_le_mul_of_nonneg_left (hψ x.1 y.1 ret) (by
            refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (by positivity)) ?_) ?_
            · exact Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
            · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
            · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _))
        _ = _ := mul_one _
    · rw [norm_zero]
  · rw [norm_zero]

/-- Helper for `symOKernelAbs_mul_mu_symm`: exact Fock-measure ratio across a disjoint deposit/return move. -/
private lemma muMem_dep_ret_ratio (ν : D.PrimeElt → ℝ)
    (z_s z_t : (p : D.PrimeElt) → Option (ZMod p.1))
    (M M' : Multiset (Tok D)) (dep ret : Finset D.PrimeElt)
    (hdisj_pr : Disjoint dep ret)
    (hcnt_rel : ∀ u : Tok D,
      (u.1 ∈ dep ∧ u.2 = z_s u.1 → M'.count u = M.count u + 1) ∧
      (u.1 ∈ ret ∧ u.2 = z_t u.1 → M.count u = M'.count u + 1) ∧
      (¬ (u.1 ∈ dep ∧ u.2 = z_s u.1) → ¬ (u.1 ∈ ret ∧ u.2 = z_t u.1) → M'.count u = M.count u)) :
    muMem D ν M * (∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
      (∏ p ∈ dep, |(D.V_primeUnit p : ℝ) * ν p|) =
    muMem D ν M' * (∏ p ∈ dep, (M'.count ⟨p, z_s p⟩ : ℝ)) *
      (∏ p ∈ ret, |(D.V_primeUnit p : ℝ) * ν p|) := by
  let depTok : Finset (Tok D) := dep.image (fun p => (⟨p, z_s p⟩ : Tok D))
  let retTok : Finset (Tok D) := ret.image (fun p => (⟨p, z_t p⟩ : Tok D))
  have hdisj_tok : Disjoint depTok retTok := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rcases Finset.mem_image.mp hu1 with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hu2 with ⟨p₂, hp₂, heq⟩
    have hp12 : p₂ = p₁ := congrArg Sigma.fst heq
    exact Finset.disjoint_left.mp hdisj_pr hp₁ (hp12 ▸ hp₂)
  have hmem_depTok : ∀ u : Tok D, u ∈ depTok ↔ u.1 ∈ dep ∧ u.2 = z_s u.1 := by
    intro u; simp only [depTok, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨hp, rfl⟩
    · rintro ⟨hp, hz⟩; exact ⟨u.1, hp, Sigma.ext rfl (heq_of_eq hz.symm)⟩
  have hmem_retTok : ∀ u : Tok D, u ∈ retTok ↔ u.1 ∈ ret ∧ u.2 = z_t u.1 := by
    intro u; simp only [retTok, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨hp, rfl⟩
    · rintro ⟨hp, hz⟩; exact ⟨u.1, hp, Sigma.ext rfl (heq_of_eq hz.symm)⟩
  have hprod_dep : ∀ f : Tok D → ℝ, (∏ p ∈ dep, f ⟨p, z_s p⟩) =
      ∏ u : Tok D, if u ∈ depTok then f u else 1 := by
    intro f
    rw [← Finset.prod_filter_of_ne (p := fun u => u ∈ depTok)]
    · have hf : (Finset.univ : Finset (Tok D)).filter (fun u => u ∈ depTok) = depTok := by
        ext u; simp
      rw [hf, Finset.prod_image (fun _ _ _ _ h => congrArg Sigma.fst h)]
      exact Finset.prod_congr rfl (fun p hp => (if_pos ((hmem_depTok _).mpr ⟨hp, rfl⟩)).symm)
    · intro u _ hne; by_contra h; exact hne (if_neg h)
  have hprod_ret : ∀ f : Tok D → ℝ, (∏ p ∈ ret, f ⟨p, z_t p⟩) =
      ∏ u : Tok D, if u ∈ retTok then f u else 1 := by
    intro f
    rw [← Finset.prod_filter_of_ne (p := fun u => u ∈ retTok)]
    · have hf : (Finset.univ : Finset (Tok D)).filter (fun u => u ∈ retTok) = retTok := by
        ext u; simp
      rw [hf, Finset.prod_image (fun _ _ _ _ h => congrArg Sigma.fst h)]
      exact Finset.prod_congr rfl (fun p hp => (if_pos ((hmem_retTok _).mpr ⟨hp, rfl⟩)).symm)
    · intro u _ hne; by_contra h; exact hne (if_neg h)
  unfold muMem multFact
  rw [hprod_ret (fun u => (M.count u : ℝ)),
      hprod_dep (fun u => |(D.V_primeUnit u.1 : ℝ) * ν u.1|),
      hprod_dep (fun u => (M'.count u : ℝ)),
      hprod_ret (fun u => |(D.V_primeUnit u.1 : ℝ) * ν u.1|)]
  push_cast
  rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun u _ => ?_)
  by_cases h1 : u ∈ depTok
  · have h2 : u ∉ retTok := Finset.disjoint_left.mp hdisj_tok h1
    have hM'u : M'.count u = M.count u + 1 := (hcnt_rel u).1 ((hmem_depTok u).mp h1)
    simp only [h1, h2, ↓reduceIte, hM'u, pow_succ, Nat.factorial_succ]
    push_cast
    have hf1 : ((M.count u).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((M.count u : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hf1, hf2]
  · by_cases h2 : u ∈ retTok
    · have hMu : M.count u = M'.count u + 1 := (hcnt_rel u).2.1 ((hmem_retTok u).mp h2)
      simp only [h1, h2, ↓reduceIte, hMu, pow_succ, Nat.factorial_succ]
      push_cast
      have hf1 : ((M'.count u).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((M'.count u : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hf1, hf2]
    · have hMeq : M'.count u = M.count u :=
        (hcnt_rel u).2.2 (mt (hmem_depTok u).mpr h1) (mt (hmem_retTok u).mpr h2)
      simp only [h1, h2, ↓reduceIte, hMeq]

/-- **Exact Adjoint Symmetry of `symOKernelAbs` with respect to `muSym`:**
`symOKernelAbs K_edge x y * muSym x = symOKernelAbs (flip K_edge) y x * muSym y`! -/
theorem symOKernelAbs_mul_mu_symm {cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (hν : ∀ p, 0 < ν p)
    (K_edge : D.State → D.State → ℝ) (x y : SymState D cap) :
    symOKernelAbs D ν ϑ K_edge x y * muSym D ν x =
      symOKernelAbs D ν ϑ (fun t s => K_edge s t) y x * muSym D ν y := by
  let s := x.1; let t := y.1
  let M := x.2.1; let M' := y.2.1
  let L := stateList D s; let L' := stateList D t
  let z_s := stateLine D s; let z_t := stateLine D t
  unfold symOKernelAbs
  dsimp only
  have hline_iff : (∀ p ∈ L ∩ L', z_s p = z_t p) ↔ (∀ p ∈ L' ∩ L, z_t p = z_s p) := by
    constructor
    · intro h p hp; exact (h p (Finset.inter_comm L' L ▸ hp)).symm
    · intro h p hp; exact (h p (Finset.inter_comm L L' ▸ hp)).symm
  by_cases hline : ∀ p ∈ L ∩ L', z_s p = z_t p
  · rw [if_pos hline, if_pos (hline_iff.mp hline)]
    rw [mul_assoc, mul_assoc]
    refine congrArg (|K_edge s t| * ·) ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ret hret => ?_)
    refine Finset.sum_congr rfl (fun dep hdep => ?_)
    have hdep_sub : dep ⊆ L \ L' := Finset.mem_powerset.mp hdep
    have hret_sub : ret ⊆ L' \ L := Finset.mem_powerset.mp hret
    have hdisj_pr : Disjoint dep ret := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_sdiff.mp (hdep_sub hp1)).2 (Finset.mem_sdiff.mp (hret_sub hp2)).1
    have hiff_M :
        ((∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧
          (M + tokMultiset D z_s dep) - tokMultiset D z_t ret = M') ↔
        ((∀ p ∈ dep, 1 ≤ M'.count ⟨p, z_s p⟩) ∧
          (M' + tokMultiset D z_t ret) - tokMultiset D z_s dep = M) := by
      have hcount_step : ∀ (A B : Multiset (Tok D)) (S₁ S₂ : Finset D.PrimeElt)
          (z₁ z₂ : (p : D.PrimeElt) → Option (ZMod p.1)),
          Disjoint S₁ S₂ →
          (∀ p ∈ S₂, 1 ≤ A.count ⟨p, z₂ p⟩) →
          (A + tokMultiset D z₁ S₁) - tokMultiset D z₂ S₂ = B →
          (∀ p ∈ S₁, 1 ≤ B.count ⟨p, z₁ p⟩) ∧
            (B + tokMultiset D z₂ S₂) - tokMultiset D z₁ S₁ = A := by
        intro A B S₁ S₂ z₁ z₂ hdj hge heq
        have hBcnt : ∀ u : Tok D, B.count u =
            A.count u + (if u.1 ∈ S₁ ∧ u.2 = z₁ u.1 then 1 else 0) -
              (if u.1 ∈ S₂ ∧ u.2 = z₂ u.1 then 1 else 0) := by
          intro u
          rw [← heq, Multiset.count_sub, Multiset.count_add, count_tokMultiset, count_tokMultiset]
        refine ⟨fun p hp => ?_, ?_⟩
        · have h1 := hBcnt ⟨p, z₁ p⟩
          have hnp2 : p ∉ S₂ := Finset.disjoint_left.mp hdj hp
          simp only [hp, true_and, ↓reduceIte, hnp2, false_and] at h1
          omega
        · ext u
          rw [Multiset.count_sub, Multiset.count_add, count_tokMultiset, count_tokMultiset, hBcnt u]
          by_cases h1 : u.1 ∈ S₁ ∧ u.2 = z₁ u.1
          · have h2 : ¬ (u.1 ∈ S₂ ∧ u.2 = z₂ u.1) := fun h => Finset.disjoint_left.mp hdj h1.1 h.1
            rw [if_pos h1, if_neg h2]; omega
          · by_cases h2 : u.1 ∈ S₂ ∧ u.2 = z₂ u.1
            · have hge_u : 1 ≤ A.count u := by
                have := hge u.1 h2.1
                have hu_eq : (⟨u.1, z₂ u.1⟩ : Tok D) = u := Sigma.ext rfl (heq_of_eq h2.2.symm)
                rwa [hu_eq] at this
              rw [if_neg h1, if_pos h2]; omega
            · rw [if_neg h1, if_neg h2]; omega
      exact ⟨fun ⟨h1, h2⟩ => hcount_step M M' dep ret z_s z_t hdisj_pr h1 h2,
             fun ⟨h1, h2⟩ => hcount_step M' M ret dep z_t z_s hdisj_pr.symm h1 h2⟩
    by_cases hc : (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧
        (M + tokMultiset D z_s dep) - tokMultiset D z_t ret = M'
    · rw [if_pos hc, if_pos (hiff_M.mp hc)]
      have hcnt_rel : ∀ u : Tok D,
          (u.1 ∈ dep ∧ u.2 = z_s u.1 → M'.count u = M.count u + 1) ∧
          (u.1 ∈ ret ∧ u.2 = z_t u.1 → M.count u = M'.count u + 1) ∧
          (¬ (u.1 ∈ dep ∧ u.2 = z_s u.1) → ¬ (u.1 ∈ ret ∧ u.2 = z_t u.1) → M'.count u = M.count u) := by
        intro u
        have hB : M'.count u = M.count u + (if u.1 ∈ dep ∧ u.2 = z_s u.1 then 1 else 0) -
            (if u.1 ∈ ret ∧ u.2 = z_t u.1 then 1 else 0) := by
          rw [← hc.2, Multiset.count_sub, Multiset.count_add, count_tokMultiset, count_tokMultiset]
        refine ⟨fun h1 => ?_, fun h2 => ?_, fun hn1 hn2 => ?_⟩
        · have hn2 : ¬ (u.1 ∈ ret ∧ u.2 = z_t u.1) := fun h => Finset.disjoint_left.mp hdisj_pr h1.1 h.1
          rw [if_pos h1, if_neg hn2] at hB; omega
        · have hn1 : ¬ (u.1 ∈ dep ∧ u.2 = z_s u.1) := fun h => Finset.disjoint_left.mp hdisj_pr h.1 h2.1
          have hge_u : 1 ≤ M.count u := by
            have := hc.1 u.1 h2.1
            have hu_eq : (⟨u.1, z_t u.1⟩ : Tok D) = u := Sigma.ext rfl (heq_of_eq h2.2.symm)
            rwa [hu_eq] at this
          rw [if_neg hn1, if_pos h2] at hB; omega
        · rw [if_neg hn1, if_neg hn2] at hB; omega
      have hμmem_eq := muMem_dep_ret_ratio D ν z_s z_t M M' dep ret hdisj_pr hcnt_rel
      have hμst_s :
          muState D ν s =
            (∏ p ∈ L ∩ L', |ν p|) * (∏ p ∈ dep, |ν p|) * (∏ p ∈ (L \ L') \ dep, |ν p|) := by
        unfold muState
        have h1 : L = (L \ L') ∪ (L ∩ L') := (Finset.sdiff_union_inter L L').symm
        have h2 : L \ L' = dep ∪ ((L \ L') \ dep) := (Finset.union_sdiff_of_subset hdep_sub).symm
        have hd1 : Disjoint (L \ L') (L ∩ L') := Finset.disjoint_sdiff_inter L L'
        change ∏ p ∈ L, |ν p| = _
        conv_lhs => rw [h1, Finset.prod_union hd1, h2, Finset.prod_union Finset.disjoint_sdiff]
        ring
      have hμst_t :
          muState D ν t =
            (∏ p ∈ L ∩ L', |ν p|) * (∏ p ∈ ret, |ν p|) * (∏ p ∈ (L' \ L) \ ret, |ν p|) := by
        unfold muState
        have h1 : L' = (L' \ L) ∪ (L' ∩ L) := (Finset.sdiff_union_inter L' L).symm
        have h2 : L' \ L = ret ∪ ((L' \ L) \ ret) := (Finset.union_sdiff_of_subset hret_sub).symm
        have hd1 : Disjoint (L' \ L) (L' ∩ L) := Finset.disjoint_sdiff_inter L' L
        change ∏ p ∈ L', |ν p| = _
        conv_lhs => rw [h1, Finset.prod_union hd1, Finset.inter_comm L' L, h2, Finset.prod_union Finset.disjoint_sdiff]
        ring
      have hV_cancel : ∀ S : Finset D.PrimeElt,
          (∏ p ∈ S, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) * (∏ p ∈ S, |(D.V_primeUnit p : ℝ) * ν p|) =
            ∏ p ∈ S, |ν p| := by
        intro S
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        rw [Units.val_inv_eq_inv_val, abs_inv, abs_mul]
        have hVp : |(D.V_primeUnit p : ℝ)| ≠ 0 := abs_ne_zero.mpr (D.V_primeUnit p).ne_zero
        field_simp [hVp]
      have hV_ne : ∀ S : Finset D.PrimeElt, (∏ p ∈ S, |(D.V_primeUnit p : ℝ) * ν p|) ≠ 0 := fun S =>
        Finset.prod_ne_zero_iff.mpr (fun p _ => abs_ne_zero.mpr (mul_ne_zero (D.V_primeUnit p).ne_zero (ne_of_gt (hν p))))
      apply mul_right_cancel₀ (mul_ne_zero (hV_ne dep) (hV_ne ret))
      unfold muSym
      dsimp only [s, t, M, M', L, L', z_s, z_t] at hμst_s hμst_t hμmem_eq ⊢
      have hθ_sym :
          |(ϑ : ℝ)| ^ ((x.2.1.filter (fun u => u.2 = stateLine D x.1 u.1)).card +
            (y.2.1.filter (fun u => u.2 = stateLine D y.1 u.1)).card) =
          |(ϑ : ℝ)| ^ ((y.2.1.filter (fun u => u.2 = stateLine D y.1 u.1)).card +
            (x.2.1.filter (fun u => u.2 = stateLine D x.1 u.1)).card) := by
        rw [add_comm]
      rw [hθ_sym, hμst_s, hμst_t]
      calc
        _ = |(ϑ : ℝ)| ^ ((y.2.1.filter (fun u => u.2 = stateLine D y.1 u.1)).card +
              (x.2.1.filter (fun u => u.2 = stateLine D x.1 u.1)).card) *
            (∏ p ∈ stateList D x.1 ∩ stateList D y.1, |ν p|) *
            (∏ p ∈ (stateList D x.1 \ stateList D y.1) \ dep, |ν p|) *
            (∏ p ∈ (stateList D y.1 \ stateList D x.1) \ ret, |ν p|) *
            (∏ p ∈ dep, |ν p|) *
            ((∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) * (∏ p ∈ ret, |(D.V_primeUnit p : ℝ) * ν p|)) *
            (muMem D ν x.2.1 * (∏ p ∈ ret, (x.2.1.count ⟨p, stateLine D y.1 p⟩ : ℝ)) *
              (∏ p ∈ dep, |(D.V_primeUnit p : ℝ) * ν p|)) := by ring
        _ = |(ϑ : ℝ)| ^ ((y.2.1.filter (fun u => u.2 = stateLine D y.1 u.1)).card +
              (x.2.1.filter (fun u => u.2 = stateLine D x.1 u.1)).card) *
            (∏ p ∈ stateList D x.1 ∩ stateList D y.1, |ν p|) *
            (∏ p ∈ (stateList D x.1 \ stateList D y.1) \ dep, |ν p|) *
            (∏ p ∈ (stateList D y.1 \ stateList D x.1) \ ret, |ν p|) *
            ((∏ p ∈ dep, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) * (∏ p ∈ dep, |(D.V_primeUnit p : ℝ) * ν p|)) *
            (∏ p ∈ ret, |ν p|) *
            (muMem D ν y.2.1 * (∏ p ∈ dep, (y.2.1.count ⟨p, stateLine D x.1 p⟩ : ℝ)) *
              (∏ p ∈ ret, |(D.V_primeUnit p : ℝ) * ν p|)) := by
              rw [hV_cancel ret, ← hV_cancel dep, hμmem_eq]
        _ = _ := by ring
    · rw [if_neg hc, if_neg (mt hiff_M.mpr hc), zero_mul, zero_mul]
  · rw [if_neg hline, if_neg (mt hline_iff.mpr hline), zero_mul, zero_mul]

/-- Per-target-state memory sum bound for `symOKernelAbs` in terms of the prime-only count `cM`. -/
private lemma symOKernelAbs_per_state_le {cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (K_edge : D.State → D.State → ℝ)
    {v₀ V_min : ℝ} (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (x : SymState D cap) (t : D.State) :
    let cM : D.PrimeElt → ℕ := fun p => (x.2.1.filter (fun u => u.1 = p)).card
    (∑ M' : SymMem D cap, symOKernelAbs D ν ϑ K_edge x (t, M') * (v₀ ^ M'.1.card / v₀ ^ x.2.1.card)) ≤
      |K_edge x.1 t| * (1 + v₀) ^ (stateList D x.1 \ stateList D t).card *
        ∏ p ∈ stateList D t \ stateList D x.1, ((cM p : ℝ) * V_min⁻¹ + |ν p|) := by
  intro cM
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le zero_lt_one hv₀
  let s := x.1; let M := x.2.1
  let L := stateList D s; let L' := stateList D t
  let z_s := stateLine D s; let z_t := stateLine D t
  have hcM_ge : ∀ (p : D.PrimeElt) (ℓ : Option (ZMod p.1)), M.count ⟨p, ℓ⟩ ≤ cM p := by
    intro p ℓ
    dsimp only [cM]
    have hle : Multiset.replicate (M.count ⟨p, ℓ⟩) (⟨p, ℓ⟩ : Tok D) ≤ M.filter (fun u => u.1 = p) := by
      rw [Multiset.le_iff_count]
      intro u
      rw [Multiset.count_replicate, Multiset.count_filter]
      split_ifs with h1 h2
      · subst h1; exact le_rfl
      · subst h1; exact absurd rfl h2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    simpa using Multiset.card_le_card hle
  by_cases hline : ∀ p ∈ L ∩ L', z_s p = z_t p
  · have hswap :
        (∑ M' : SymMem D cap, symOKernelAbs D ν ϑ K_edge x (t, M') * (v₀ ^ M'.1.card / v₀ ^ M.card)) =
        |K_edge s t| *
          ∑ dep ∈ (L \ L').powerset,
            ∑ ret ∈ (L' \ L).powerset,
              ∑ M' : SymMem D cap,
                if (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧
                   (M + tokMultiset D z_s dep) - tokMultiset D z_t ret = M'.1 then
                  (∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
                    (|(ϑ : ℝ)| ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
                      (M'.1.filter (fun u => u.2 = z_t u.1)).card)) *
                    (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                    (∏ p ∈ (L' \ L) \ ret, |ν p|) *
                    (v₀ ^ M'.1.card / v₀ ^ M.card)
                else 0 := by
      have hstep : ∀ M' : SymMem D cap,
          symOKernelAbs D ν ϑ K_edge x (t, M') * (v₀ ^ M'.1.card / v₀ ^ M.card) =
          |K_edge s t| *
            ∑ dep ∈ (L \ L').powerset,
              ∑ ret ∈ (L' \ L).powerset,
                if (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧
                   (M + tokMultiset D z_s dep) - tokMultiset D z_t ret = M'.1 then
                  (∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
                    (|(ϑ : ℝ)| ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
                      (M'.1.filter (fun u => u.2 = z_t u.1)).card)) *
                    (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                    (∏ p ∈ (L' \ L) \ ret, |ν p|) *
                    (v₀ ^ M'.1.card / v₀ ^ M.card)
                else 0 := by
        intro M'
        unfold symOKernelAbs
        dsimp only
        rw [if_pos hline, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl (fun dep _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun ret _ => ?_)
        dsimp only [s, M, L, L', z_s, z_t]
        split_ifs <;> ring
      simp_rw [hstep, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun dep _ => Finset.sum_comm)
    rw [hswap, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hterm_le : ∀ dep ∈ (L \ L').powerset, ∀ ret ∈ (L' \ L).powerset,
        (∑ M' : SymMem D cap,
          if (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧
             (M + tokMultiset D z_s dep) - tokMultiset D z_t ret = M'.1 then
            (∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
              (|(ϑ : ℝ)| ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
                (M'.1.filter (fun u => u.2 = z_t u.1)).card)) *
              (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
              (∏ p ∈ (L' \ L) \ ret, |ν p|) *
              (v₀ ^ M'.1.card / v₀ ^ M.card)
          else 0) ≤
        v₀ ^ dep.card *
          ((∏ p ∈ ret, ((cM p : ℝ) * V_min⁻¹)) * (∏ p ∈ (L' \ L) \ ret, |ν p|)) := by
      intro dep _ ret _
      let M_new := (M + tokMultiset D z_s dep) - tokMultiset D z_t ret
      by_cases hc : (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧ M_new.card ≤ cap
      · rw [Finset.sum_eq_single (⟨M_new, hc.2⟩ : SymMem D cap)]
        · rw [if_pos ⟨hc.1, rfl⟩]
          have hcard_new_le : M_new.card ≤ M.card + dep.card := by
            dsimp only [M_new]
            calc
              ((M + tokMultiset D z_s dep) - tokMultiset D z_t ret).card
                  ≤ (M + tokMultiset D z_s dep).card := Multiset.card_le_card (Multiset.sub_le_self _ _)
              _ = M.card + dep.card := by rw [Multiset.card_add, card_tokMultiset]
          have hv_le : v₀ ^ M_new.card / v₀ ^ M.card ≤ v₀ ^ dep.card := by
            have h1 : v₀ ^ M_new.card ≤ v₀ ^ (M.card + dep.card) := pow_le_pow_right₀ hv₀ hcard_new_le
            rw [pow_add] at h1
            exact (div_le_iff₀ (pow_pos hv₀_pos _)).mpr (by linarith)
          set θ_pow : ℝ := |(ϑ : ℝ)| ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
              (M_new.filter (fun u => u.2 = z_t u.1)).card)
          have hθ_le : θ_pow ≤ 1 := pow_le_one₀ (abs_nonneg _) hϑ
          have hret_prod_le :
              (∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
                (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) ≤
              ∏ p ∈ ret, ((cM p : ℝ) * V_min⁻¹) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_le_prod
              (fun p _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
              (fun p _ => ?_)
            have h1 : (M.count ⟨p, z_t p⟩ : ℝ) ≤ (cM p : ℝ) := Nat.cast_le.mpr (hcM_ge p (z_t p))
            have h2 : |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)| ≤ V_min⁻¹ := by
              rw [Units.val_inv_eq_inv_val, abs_inv]
              have hVp : (0 : ℝ) < (D.V_primeUnit p : ℝ) := D.hV_band_pos (D.bandOf p)
              rw [abs_of_pos hVp]
              exact inv_anti₀ hVmin_pos (hVmin (D.bandOf p))
            exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
          have hnu_nn : 0 ≤ ∏ p ∈ (L' \ L) \ ret, |ν p| :=
            Finset.prod_nonneg (fun _ _ => abs_nonneg _)
          have hprod_nn : 0 ≤ (∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
              (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) :=
            mul_nonneg (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
              (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
          calc
            (∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) * θ_pow *
                (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
                (∏ p ∈ (L' \ L) \ ret, |ν p|) *
                (v₀ ^ M_new.card / v₀ ^ M.card)
                = θ_pow *
                  ((∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
                    (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|)) *
                  (∏ p ∈ (L' \ L) \ ret, |ν p|) *
                  (v₀ ^ M_new.card / v₀ ^ M.card) := by ring
            _ ≤ 1 * (∏ p ∈ ret, ((cM p : ℝ) * V_min⁻¹)) *
                  (∏ p ∈ (L' \ L) \ ret, |ν p|) * v₀ ^ dep.card := by
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul hθ_le hret_prod_le hprod_nn zero_le_one) hnu_nn)
                    hv_le (div_nonneg (pow_nonneg (le_of_lt hv₀_pos) _) (pow_nonneg (le_of_lt hv₀_pos) _))
                    (mul_nonneg (mul_nonneg zero_le_one (Finset.prod_nonneg (fun _ _ => by positivity))) hnu_nn)
            _ = _ := by ring
        · intro M' _ hne
          rw [if_neg (fun (h : (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧ M_new = M'.1) =>
            hne (Subtype.ext h.2.symm))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero (fun M' _ =>
            if_neg (fun (h : (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧ M_new = M'.1) =>
              hc ⟨h.1, h.2 ▸ M'.2⟩))]
        exact mul_nonneg (pow_nonneg (le_of_lt hv₀_pos) _)
          (mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
            (Finset.prod_nonneg (fun _ _ => abs_nonneg _)))
    have hpow_dep : ∑ dep ∈ (L \ L').powerset, v₀ ^ dep.card = (1 + v₀) ^ (L \ L').card := by
      have h1 : (1 + v₀) ^ (L \ L').card = ∏ _p ∈ L \ L', (v₀ + 1) := by
        rw [Finset.prod_const, add_comm]
      rw [h1, Finset.prod_add]
      refine Finset.sum_congr rfl (fun dep _ => by simp)
    calc
      ∑ dep ∈ (L \ L').powerset, ∑ ret ∈ (L' \ L).powerset, _
          ≤ ∑ dep ∈ (L \ L').powerset, ∑ ret ∈ (L' \ L).powerset,
              v₀ ^ dep.card * ((∏ p ∈ ret, ((cM p : ℝ) * V_min⁻¹)) * (∏ p ∈ (L' \ L) \ ret, |ν p|)) :=
            Finset.sum_le_sum (fun dep hdep => Finset.sum_le_sum (fun ret hret => hterm_le dep hdep ret hret))
      _ = (∑ dep ∈ (L \ L').powerset, v₀ ^ dep.card) *
            (∑ ret ∈ (L' \ L).powerset, (∏ p ∈ ret, ((cM p : ℝ) * V_min⁻¹)) * (∏ p ∈ (L' \ L) \ ret, |ν p|)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun dep _ => (Finset.mul_sum ..).symm)
      _ = (1 + v₀) ^ (L \ L').card * ∏ p ∈ L' \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|) := by
            rw [hpow_dep, Finset.prod_add]
  · have h0 : ∀ M' : SymMem D cap, symOKernelAbs D ν ϑ K_edge x (t, M') = 0 := fun M' => by
      unfold symOKernelAbs; dsimp only; exact if_neg hline
    simp_rw [h0, zero_mul, Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _))
      (Finset.prod_nonneg (fun _ _ => by positivity))

/-- Core state-sum bound for `symOKernelAbs_row_sum_le`, parameterized by `fwd : Bool`
(`true` = forward `|pureGeomKernel u v|`, `false` = adjoint `|pureGeomKernel v u|`). -/
private lemma symOKernelAbs_state_sum_core {cap : ℕ} (ν : D.PrimeElt → ℝ)
    (K_edge : D.State → D.State → ℝ) (fwd : Bool)
    {v₀ V_min S_band K_geom_row : ℝ}
    (hv₀ : 1 ≤ v₀) (hVmin_pos : 0 < V_min)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hKgeom_nn : 0 ≤ K_geom_row)
    (hKedge_dom : ∀ s t, |K_edge s t| ≤ if fwd then |D.symPureGeomKernel s t| else |D.symPureGeomKernel t s|)
    (hKgeom : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
        (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
        (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        (if fwd then |D.pureGeomKernel (z, p') (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc))|
         else |D.pureGeomKernel (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) (z, p')|) ≤
          K_geom_row)
    (s : D.State) (cM : D.PrimeElt → ℕ) (hcM_sum : ∑ p : D.PrimeElt, cM p ≤ cap) :
    (∑ t : D.State,
        |K_edge s t| * (1 + v₀) ^ (stateList D s \ stateList D t).card *
          ∏ p ∈ stateList D t \ stateList D s, ((cM p : ℝ) * V_min⁻¹ + |ν p|)) ≤
      K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K := by
  classical
  let L := stateList D s
  let PermK := Fin K → Equiv.Perm (Fin (J + 1))
  have hcard_permK : (Fintype.card PermK : ℝ) = ((J + 1).factorial : ℝ) ^ K := by
    have hc : Fintype.card PermK = ((J + 1).factorial) ^ K := by
      dsimp only [PermK]; rw [Fintype.card_pi]; simp [Fintype.card_perm]
    exact_mod_cast hc
  have hcard_permK_pos : (0 : ℝ) < ((J + 1).factorial : ℝ) ^ K := by positivity
  let gKer (u v : D.State) : ℝ :=
    if fwd then |D.pureGeomKernel u v| else |D.pureGeomKernel v u|
  have hgKer_nn : ∀ u v, 0 ≤ gKer u v := fun u v => by
    dsimp only [gKer]; split_ifs <;> exact abs_nonneg _
  have hKedge_le_avg : ∀ t : D.State,
      |K_edge s t| ≤ (((J + 1).factorial : ℝ) ^ K)⁻¹ * (((J + 1).factorial : ℝ) ^ K)⁻¹ *
        ∑ σ₁ : PermK, ∑ σ₂ : PermK, gKer (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2) := by
    intro t
    cases fwd with
    | true =>
      have hdom := hKedge_dom s t; simp only [↓reduceIte] at hdom
      refine hdom.trans ?_
      unfold DyadOperatorData.symPureGeomKernel
      dsimp only [gKer]; simp only [↓reduceIte]
      rw [abs_mul, abs_of_nonneg (by positivity), sq]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun σ₁ _ => Finset.abs_sum_le_sum_abs _ _))) (by positivity)
    | false =>
      have hdom := hKedge_dom s t; simp only [Bool.false_eq_true, ↓reduceIte] at hdom
      refine hdom.trans ?_
      unfold DyadOperatorData.symPureGeomKernel
      dsimp only [gKer]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [abs_mul, abs_of_nonneg (by positivity), sq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_comm]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun σ₁ _ => Finset.abs_sum_le_sum_abs _ _))
  have hper_σ₁ : ∀ σ₁ : PermK,
      (∑ σ₂ : PermK, ∑ t : D.State,
        gKer (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2) *
          (1 + v₀) ^ (L \ stateList D t).card *
          ∏ p ∈ stateList D t \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|)) ≤
      ((J + 1).factorial : ℝ) ^ K *
        (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K) := by
    intro σ₁
    let p' : D.PrimeList := D.permAct σ₁ s.2
    have hL_p' : stateList D (s.1, p') = L := by
      ext r; simp [stateList, L, p', D.primesOf_permAct]
    have hper_σ₂ : ∀ σ₂ : PermK,
        (∑ t : D.State,
          gKer (s.1, p') (t.1, D.permAct σ₂ t.2) *
            (1 + v₀) ^ (L \ stateList D t).card *
            ∏ p ∈ stateList D t \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|)) ≤
        K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K := by
      intro σ₂
      let eP : D.PrimeList ≃ D.PrimeList :=
        { toFun := D.permAct σ₂
          invFun := D.permAct (fun i => (σ₂ i).symm)
          left_inv := fun q => by apply Subtype.ext; funext i j; simp [DyadOperatorData.permAct]
          right_inv := fun q => by apply Subtype.ext; funext i j; simp [DyadOperatorData.permAct] }
      have hreidx :
          (∑ t : D.State,
            gKer (s.1, p') (t.1, D.permAct σ₂ t.2) *
              (1 + v₀) ^ (L \ stateList D t).card *
              ∏ p ∈ stateList D t \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|)) =
          ∑ q' : D.PrimeList, ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
            gKer (s.1, p') (z', q') *
              (1 + v₀) ^ (L \ stateList D (z', q')).card *
              ∏ p ∈ stateList D (z', q') \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|) := by
        rw [Fintype.sum_prod_type_right]
        refine Fintype.sum_equiv eP _ _ (fun q => ?_)
        refine Finset.sum_congr rfl (fun z' _ => ?_)
        have hst_eq : stateList D (z', eP q) = stateList D (z', q) := by
          ext r; simp [stateList, eP, D.primesOf_permAct]
        rw [hst_eq]; rfl
      rw [hreidx]
      have hgKer_compat : ∀ (q' : D.PrimeList) (z' : {z : ℤ × ℤ // z ∈ D.Z_box}),
          gKer (s.1, p') (z', q') ≠ 0 → D.EdgeCompat p' q' := by
        intro q' z' hnz
        cases fwd with
        | true =>
          dsimp only [gKer] at hnz; simp only [↓reduceIte] at hnz
          by_contra hnc
          apply hnz; unfold DyadOperatorData.pureGeomKernel; rw [if_neg (fun h => hnc h.1), abs_zero]
        | false =>
          dsimp only [gKer] at hnz; simp only [Bool.false_eq_true, ↓reduceIte] at hnz
          by_contra hnc
          apply hnz; unfold DyadOperatorData.pureGeomKernel
          rw [if_neg (fun h => hnc (fun i => ⟨fun j => ((h.1 i).1 j).symm, (h.1 i).2.symm⟩)), abs_zero]
      let aType := ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i}
      let validA : Finset aType :=
        Finset.univ.filter (fun a => ∀ i : Fin K, ∀ j : Fin (J + 1), a i ≠ p'.1 i j)
      have hdrop_q' :
          (∑ q' : D.PrimeList, ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
            gKer (s.1, p') (z', q') *
              (1 + v₀) ^ (L \ stateList D (z', q')).card *
              ∏ p ∈ stateList D (z', q') \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|)) =
          ∑ a ∈ validA.attach,
            let q' := replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc)
            (∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box}, gKer (s.1, p') (z', q')) *
              (1 + v₀) ^ (L \ stateList D (s.1, q')).card *
              ∏ p ∈ stateList D (s.1, q') \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|) := by
        rw [← Finset.sum_filter_of_ne (p := fun q' => D.EdgeCompat p' q')]
        · symm
          refine Finset.sum_bij
            (fun a _ => replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc))
            ?_ ?_ ?_ ?_
          · intro a _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            exact (edgeCompat_iff_exists_replaceLast D p' _).mpr
              ⟨a.1, (Finset.mem_filter.mp a.2).2, rfl⟩
          · intro a₁ _ a₂ _ heq
            apply Subtype.ext; funext i
            have hlast := congrArg (fun q : D.PrimeList => q.1 i (Fin.last J)) heq
            simpa [replaceLastList] using hlast
          · intro q' hq'
            rcases (edgeCompat_iff_exists_replaceLast D p' q').mp (Finset.mem_filter.mp hq').2 with ⟨a, ha, rfl⟩
            exact ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩, Finset.mem_attach _ _, rfl⟩
          · intro a _
            dsimp only
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun z' _ => rfl)
        · intro q' _ hne
          by_contra hnc
          apply hne
          refine Finset.sum_eq_zero (fun z' _ => ?_)
          have hg0 : gKer (s.1, p') (z', q') = 0 := by
            by_contra hnz; exact hnc (hgKer_compat q' z' hnz)
          rw [hg0, zero_mul, zero_mul]
      rw [hdrop_q']
      let bandTerm (i : Fin K) (q : {q : ℕ // q ∈ D.P_band i}) : ℝ :=
        (cM ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩ : ℝ) * V_min⁻¹ +
          |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|
      have hterm_a : ∀ a ∈ validA.attach,
          let q' := replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc)
          (∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box}, gKer (s.1, p') (z', q')) *
            (1 + v₀) ^ (L \ stateList D (s.1, q')).card *
            ∏ p ∈ stateList D (s.1, q') \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|) ≤
          K_geom_row * (1 + v₀) ^ K * ∏ i : Fin K, bandTerm i (a.1 i) := by
        intro a _
        dsimp only
        let q' := replaceLastList D p' a.1 (fun i j => (Finset.mem_filter.mp a.2).2 i j.castSucc)
        have ha := (Finset.mem_filter.mp a.2).2
        have hgeom_le : (∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box}, gKer (s.1, p') (z', q')) ≤ K_geom_row :=
          hKgeom s.1 p' a.1 ha
        have hdep_le : (L \ stateList D (s.1, q')).card ≤ K := by
          rw [← hL_p']; exact stateList_sdiff_departing D p' a.1 ha s.1 s.1
        have hpow_le : (1 + v₀) ^ (L \ stateList D (s.1, q')).card ≤ (1 + v₀) ^ K :=
          pow_le_pow_right₀ (by linarith) hdep_le
        have hent_eq : stateList D (s.1, q') \ L =
            (Finset.univ : Finset (Fin K)).image (fun i =>
              (⟨(a.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a.1 i).2⟩⟩ : D.PrimeElt)) := by
          rw [← hL_p']; exact stateList_sdiff_replaceLast D p' a.1 ha s.1 s.1
        have hinj_a : Function.Injective (fun i : Fin K =>
            (⟨(a.1 i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a.1 i).2⟩⟩ : D.PrimeElt)) := by
          intro i₁ i₂ heq
          by_contra hne
          exact Finset.disjoint_left.mp (D.hP_disj hne) (a.1 i₁).2
            ((congrArg Subtype.val heq).symm ▸ (a.1 i₂).2)
        have hprod_eq :
            (∏ p ∈ stateList D (s.1, q') \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|)) =
            ∏ i : Fin K, bandTerm i (a.1 i) := by
          rw [hent_eq, Finset.prod_image (fun i₁ _ i₂ _ h => hinj_a h)]
        rw [hprod_eq]
        have hg_nn : 0 ≤ ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box}, gKer (s.1, p') (z', q') :=
          Finset.sum_nonneg (fun z' _ => hgKer_nn _ _)
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul hgeom_le hpow_le (pow_nonneg (by linarith) _) hKgeom_nn)
          (Finset.prod_nonneg (fun _ _ => by dsimp [bandTerm]; positivity))
      refine (Finset.sum_le_sum hterm_a).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hKgeom_nn (pow_nonneg (by linarith) _))
      calc
        (∑ a ∈ validA.attach, ∏ i : Fin K, bandTerm i (a.1 i))
            = ∑ a ∈ validA, ∏ i : Fin K, bandTerm i (a i) :=
              Finset.sum_attach validA (fun a => ∏ i : Fin K, bandTerm i (a i))
        _ ≤ ∑ a : aType, ∏ i : Fin K, bandTerm i (a i) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by dsimp [bandTerm]; positivity))
        _ = ∏ i : Fin K, ∑ q : {q : ℕ // q ∈ D.P_band i}, bandTerm i q :=
              (Fintype.prod_sum bandTerm).symm
        _ ≤ ∏ _i : Fin K, max 1 (S_band + (cap : ℝ) * V_min⁻¹) := by
              refine Finset.prod_le_prod
                (fun i _ => Finset.sum_nonneg (fun q _ => by dsimp [bandTerm]; positivity))
                (fun i _ => ?_)
              dsimp only [bandTerm]
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_comm]
              have h1 : (∑ q : {q : ℕ // q ∈ D.P_band i},
                  |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|) ≤ S_band := by
                have heq : (∑ q : {q : ℕ // q ∈ D.P_band i},
                    |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|) =
                    ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| :=
                  Finset.sum_bij
                    (fun q _ => ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩)
                    (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
                    (fun _ _ _ _ h => Subtype.ext (congrArg (fun p : D.PrimeElt => p.1) h))
                    (fun p hp => ⟨⟨p.1, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
                    (fun _ _ => rfl)
                rw [heq]; exact hSband i
              have h2 : (∑ q : {q : ℕ // q ∈ D.P_band i},
                  (cM ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩ : ℝ)) ≤ (cap : ℝ) := by
                have hle_nat : (∑ q : {q : ℕ // q ∈ D.P_band i},
                    cM ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩) ≤ cap := by
                  have heq : (∑ q : {q : ℕ // q ∈ D.P_band i},
                      cM ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩) =
                      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), cM p :=
                    Finset.sum_bij
                      (fun q _ => ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩)
                      (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
                      (fun _ _ _ _ h => Subtype.ext (congrArg (fun p : D.PrimeElt => p.1) h))
                      (fun p hp => ⟨⟨p.1, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
                      (fun _ _ => rfl)
                  rw [heq]
                  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ => Nat.zero_le _)).trans hcM_sum
                exact_mod_cast hle_nat
              have h3 : (∑ q : {q : ℕ // q ∈ D.P_band i},
                  (cM ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩ : ℝ)) * V_min⁻¹ ≤
                  (cap : ℝ) * V_min⁻¹ :=
                mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (le_of_lt hVmin_pos))
              exact (add_le_add h1 h3).trans (le_max_right _ _)
        _ = (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      ∑ σ₂ : PermK, ∑ t : D.State, _
          ≤ ∑ _σ₂ : PermK, (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K) :=
            Finset.sum_le_sum (fun σ₂ _ => hper_σ₂ σ₂)
      _ = ((J + 1).factorial : ℝ) ^ K *
            (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_permK]
  calc
    (∑ t : D.State,
        |K_edge s t| * (1 + v₀) ^ (L \ stateList D t).card *
          ∏ p ∈ stateList D t \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|))
        ≤ ∑ t : D.State,
            ((((J + 1).factorial : ℝ) ^ K)⁻¹ * (((J + 1).factorial : ℝ) ^ K)⁻¹ *
              ∑ σ₁ : PermK, ∑ σ₂ : PermK, gKer (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)) *
              (1 + v₀) ^ (L \ stateList D t).card *
              ∏ p ∈ stateList D t \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|) := by
          refine Finset.sum_le_sum (fun t _ => ?_)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hKedge_le_avg t) (pow_nonneg (by linarith) _))
            (Finset.prod_nonneg (fun _ _ => by positivity))
    _ = (((J + 1).factorial : ℝ) ^ K)⁻¹ * (((J + 1).factorial : ℝ) ^ K)⁻¹ *
          ∑ σ₁ : PermK, ∑ σ₂ : PermK, ∑ t : D.State,
            gKer (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2) *
              (1 + v₀) ^ (L \ stateList D t).card *
              ∏ p ∈ stateList D t \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|) := by
          have hpull : ∀ t : D.State,
              ((((J + 1).factorial : ℝ) ^ K)⁻¹ * (((J + 1).factorial : ℝ) ^ K)⁻¹ *
                ∑ σ₁ : PermK, ∑ σ₂ : PermK, gKer (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)) *
                (1 + v₀) ^ (L \ stateList D t).card *
                ∏ p ∈ stateList D t \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|) =
              (((J + 1).factorial : ℝ) ^ K)⁻¹ * (((J + 1).factorial : ℝ) ^ K)⁻¹ *
                ∑ σ₁ : PermK, ∑ σ₂ : PermK,
                  gKer (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2) *
                    (1 + v₀) ^ (L \ stateList D t).card *
                    ∏ p ∈ stateList D t \ L, ((cM p : ℝ) * V_min⁻¹ + |ν p|) := by
            intro t
            rw [mul_assoc, mul_assoc, ← mul_assoc (∑ _ : PermK, _)]
            refine congrArg ((((J + 1).factorial : ℝ) ^ K)⁻¹ * (((J + 1).factorial : ℝ) ^ K)⁻¹ * ·) ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun σ₁ _ => ?_)
            rw [Finset.sum_mul, Finset.sum_mul]
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun σ₁ _ => Finset.sum_comm)
    _ ≤ (((J + 1).factorial : ℝ) ^ K)⁻¹ * (((J + 1).factorial : ℝ) ^ K)⁻¹ *
          ∑ _σ₁ : PermK,
            (((J + 1).factorial : ℝ) ^ K *
              (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun σ₁ _ => hper_σ₁ σ₁)) (by positivity)
    _ = K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_permK]
          have hne : ((J + 1).factorial : ℝ) ^ K ≠ 0 := ne_of_gt hcard_permK_pos
          field_simp [hne]

/-- Row-sum Schur bound for `symOKernelAbs` with weight `w(s, M) = v₀ ^ M.card`, for ANY edge kernel
`K_edge : D.State → D.State → ℝ` bounded pointwise by `|D.symPureGeomKernel s t|` OR
`|D.symPureGeomKernel t s|`:
`∑ y, symOKernelAbs K_edge x y * (v₀^|y.2| / v₀^|x.2|) ≤ K_geom_row * (1 + v₀)^K * (max 1 (S_band + cap * V_min⁻¹))^K`. -/
theorem symOKernelAbs_row_sum_le {cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (K_edge : D.State → D.State → ℝ)
    {v₀ V_min S_band K_geom_row : ℝ}
    (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hKgeom_nn : 0 ≤ K_geom_row)
    (hKedge_dom : (∀ s t, |K_edge s t| ≤ |D.symPureGeomKernel s t|) ∨
      (∀ s t, |K_edge s t| ≤ |D.symPureGeomKernel t s|))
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
    (x : SymState D cap) :
    ∑ y : SymState D cap, symOKernelAbs D ν ϑ K_edge x y * (v₀ ^ y.2.1.card / v₀ ^ x.2.1.card) ≤
      K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K := by
  let cM : D.PrimeElt → ℕ := fun p => (x.2.1.filter (fun u => u.1 = p)).card
  have hcM_sum : ∑ p : D.PrimeElt, cM p ≤ cap := by
    have h1 : ∀ S : Multiset (Tok D), ∑ p : D.PrimeElt, (S.filter (fun u => u.1 = p)).card = S.card := by
      intro S
      induction S using Multiset.induction_on with
      | empty => simp
      | cons w S ih =>
        rw [Multiset.card_cons, ← ih]
        rw [← Finset.add_sum_erase Finset.univ (fun p => ((w ::ₘ S).filter (fun u => u.1 = p)).card) (Finset.mem_univ w.1)]
        rw [← Finset.add_sum_erase Finset.univ (fun p => (S.filter (fun u => u.1 = p)).card) (Finset.mem_univ w.1)]
        have hself : ((w ::ₘ S).filter (fun u => u.1 = w.1)).card = (S.filter (fun u => u.1 = w.1)).card + 1 := by
          simp
        have hrest :
            (∑ p ∈ Finset.univ.erase w.1, ((w ::ₘ S).filter (fun u => u.1 = p)).card) =
              ∑ p ∈ Finset.univ.erase w.1, (S.filter (fun u => u.1 = p)).card := by
          refine Finset.sum_congr rfl (fun p hp => ?_)
          have hne : w.1 ≠ p := Ne.symm (Finset.mem_erase.mp hp).1
          simp [hne]
        rw [hself, hrest]; omega
    exact (h1 x.2.1).symm ▸ x.2.2
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (fun t _ =>
    symOKernelAbs_per_state_le D ν ϑ K_edge hv₀ hϑ hVmin_pos hVmin x t)).trans ?_
  rcases hKedge_dom with hdom | hdom
  · exact symOKernelAbs_state_sum_core D ν K_edge true hv₀ hVmin_pos hSband hKgeom_nn
      (fun s t => by simpa using hdom s t) (fun z p' a ha => by simpa using hKgeom_fwd z p' a ha)
      x.1 cM hcM_sum
  · exact symOKernelAbs_state_sum_core D ν K_edge false hv₀ hVmin_pos hSband hKgeom_nn
      (fun s t => by simpa using hdom s t) (fun z p' a ha => by simpa using hKgeom_adj z p' a ha)
      x.1 cM hcM_sum

/-- **Uniform `L²(μ)` Operator-Norm Bound for Every Fourier-Modified `O_k` Operator:**
using `weighted_schur_norm_le` + exact adjoint symmetry `symOKernelAbs_mul_mu_symm`! -/
theorem symO_mod_norm_le {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (hν : ∀ p, 0 < ν p)
    (k : Fin (2 * R))
    (ψ_O : D.State → D.State → Finset D.PrimeElt → ℂ)
    (hψ : ∀ s t ret, ‖ψ_O s t ret‖ ≤ 1)
    {v₀ V_min S_band K_geom_row : ℝ}
    (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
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
    (g : SymState D cap → ℂ) :
    wNorm (muSym D ν) (kernelOp (symOKernel D p3 ν ϑ k ψ_O) g) ≤
      (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K) *
        wNorm (muSym D ν) g := by
  let B_O := K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K
  have hBO_nn : 0 ≤ B_O := by dsimp [B_O]; positivity
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le zero_lt_one hv₀
  let w : SymState D cap → ℝ := fun x => v₀ ^ x.2.1.card
  have hw_pos : ∀ x, 0 < w x := fun x => pow_pos hv₀_pos _
  have hdom_fwd : (∀ s t, |edgeKernelGood D p3 k s t| ≤ |D.symPureGeomKernel s t|) ∨
      (∀ s t, |edgeKernelGood D p3 k s t| ≤ |D.symPureGeomKernel t s|) := by
    by_cases heven : k.1 % 2 = 0
    · left; intro s t
      refine (abs_edgeKernelGood_le D p3 k s t).trans (le_of_eq ?_)
      unfold edgeKernel; rw [if_pos heven]
    · right; intro s t
      refine (abs_edgeKernelGood_le D p3 k s t).trans (le_of_eq ?_)
      unfold edgeKernel; rw [if_neg heven]
  have hdom_rev : (∀ t s, |edgeKernelGood D p3 k s t| ≤ |D.symPureGeomKernel t s|) ∨
      (∀ t s, |edgeKernelGood D p3 k s t| ≤ |D.symPureGeomKernel s t|) :=
    hdom_fwd.elim (fun h => Or.inr (fun t s => h s t)) (fun h => Or.inl (fun t s => h s t))
  have hrow : ∀ x : SymState D cap,
      ∑ y : SymState D cap, ‖symOKernel D p3 ν ϑ k ψ_O x y‖ * (w y / w x) ≤ B_O := by
    intro x
    calc
      ∑ y : SymState D cap, ‖symOKernel D p3 ν ϑ k ψ_O x y‖ * (w y / w x)
          ≤ ∑ y : SymState D cap, symOKernelAbs D ν ϑ (edgeKernelGood D p3 k) x y * (w y / w x) :=
            Finset.sum_le_sum (fun y _ =>
              mul_le_mul_of_nonneg_right (norm_symOKernel_le D p3 ν ϑ k ψ_O hψ x y) (by positivity))
      _ ≤ B_O := symOKernelAbs_row_sum_le D ν ϑ (edgeKernelGood D p3 k)
            hv₀ hϑ hVmin_pos hVmin hSband hKgeom_nn hdom_fwd hKgeom_fwd hKgeom_adj x
  have hcol : ∀ y : SymState D cap,
      ∑ x : SymState D cap,
        ‖symOKernel D p3 ν ϑ k ψ_O x y‖ * (muSym D ν x / muSym D ν y) * (w x / w y) ≤ B_O := by
    intro y
    have hμy_pos : 0 < muSym D ν y := muSym_pos D ν hν y
    calc
      ∑ x : SymState D cap,
          ‖symOKernel D p3 ν ϑ k ψ_O x y‖ * (muSym D ν x / muSym D ν y) * (w x / w y)
          ≤ ∑ x : SymState D cap,
              symOKernelAbs D ν ϑ (edgeKernelGood D p3 k) x y *
                (muSym D ν x / muSym D ν y) * (w x / w y) :=
            Finset.sum_le_sum (fun x _ =>
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (norm_symOKernel_le D p3 ν ϑ k ψ_O hψ x y)
                  (div_nonneg (le_of_lt (muSym_pos D ν hν x)) (le_of_lt hμy_pos)))
                (div_nonneg (le_of_lt (hw_pos x)) (le_of_lt (hw_pos y))))
      _ = ∑ x : SymState D cap,
            symOKernelAbs D ν ϑ (fun t s => edgeKernelGood D p3 k s t) y x * (w x / w y) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            have hsym := symOKernelAbs_mul_mu_symm D ν ϑ hν (edgeKernelGood D p3 k) x y
            have hne : muSym D ν y ≠ 0 := ne_of_gt hμy_pos
            have h1 : symOKernelAbs D ν ϑ (edgeKernelGood D p3 k) x y * (muSym D ν x / muSym D ν y) =
                symOKernelAbs D ν ϑ (fun t s => edgeKernelGood D p3 k s t) y x := by
              rw [← mul_div_assoc, hsym, mul_div_cancel_right₀ _ hne]
            rw [h1]
      _ ≤ B_O := symOKernelAbs_row_sum_le D ν ϑ (fun t s => edgeKernelGood D p3 k s t)
            hv₀ hϑ hVmin_pos hVmin hSband hKgeom_nn hdom_rev hKgeom_fwd hKgeom_adj y
  have hsch := weighted_schur_norm_le (muSym D ν) w (muSym_pos D ν hν) hw_pos
    (symOKernel D p3 ν ϑ k ψ_O) B_O B_O hBO_nn hBO_nn hrow hcol g
  rwa [Real.sqrt_mul_self hBO_nn] at hsch

/-! ## Section 4: Slot-Tagged → Symmetric Multiset Quotient Bridge -/

section QuotientBridge

/-! ### 4A: Touched-Slot Block Decomposition & Block Phase Factors -/

/-- Touched slots in the initial block `0 .. K*(J+1) - 1`. -/
def initTouched {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap)) :
    Finset (Fin (reflectedSlotCount K J R cap)) :=
  (touched f).filter (fun u => u.1 < K * (J + 1))

/-- Touched slot indices `i : Fin cap` in the `G_j` block (`j : Fin (2 * R + 1)`). -/
def gTouchedIdx {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (j : Fin (2 * R + 1)) : Finset (Fin cap) :=
  Finset.univ.filter (fun i => gAppendSlot (K * (J + 1)) K (2 * R) cap j i ∈ touched f)

/-- Touched slot indices `r : Fin K` in the `O_k` block (`k : Fin (2 * R)`). -/
def oTouchedIdx {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (k : Fin (2 * R)) : Finset (Fin K) :=
  Finset.univ.filter (fun r => oFreshSlot (K * (J + 1)) K (2 * R) cap k r ∈ touched f)

/-- Modified edges `k : Fin (2 * R)`: edges whose `O_k` fresh-slot block contains at least one
slot touched by `f`. All other edges are unmodified (`oFactor = 1`). -/
def modEdges {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap)) : Finset (Fin (2 * R)) :=
  Finset.univ.filter (fun k => (oTouchedIdx (K := K) (J := J) f k).Nonempty)

/-- **Each forest `f` of rank `κ` modifies at most `2κ` edges (`card_touched_sites_le`).** -/
theorem card_modEdges_le {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap)) :
    (modEdges (K := K) (J := J) f).card ≤ 2 * rank f := by
  have htouch : (touched f).card ≤ 2 * rank f := by
    have h := card_touched_sites_le f (fun u => u)
    simpa [touched] using h
  -- Inject `modEdges f` into `touched f` by picking any touched slot in each modified `O_k` block
  have hcard_le : (modEdges (K := K) (J := J) f).card ≤ (touched f).card := by
    let pick : {k : Fin (2 * R) // k ∈ modEdges (K := K) (J := J) f} →
        Fin (reflectedSlotCount K J R cap) :=
      fun k => oFreshSlot (K * (J + 1)) K (2 * R) cap k.1
        ((oTouchedIdx (K := K) (J := J) f k.1).min' (Finset.mem_filter.mp k.2).2)
    have hmem : ∀ k : {k : Fin (2 * R) // k ∈ modEdges (K := K) (J := J) f}, pick k ∈ touched f := by
      intro k
      have hm := Finset.min'_mem (oTouchedIdx (K := K) (J := J) f k.1) (Finset.mem_filter.mp k.2).2
      exact (Finset.mem_filter.mp hm).2
    have hinj : Function.Injective pick := by
      intro k₁ k₂ heq
      apply Subtype.ext
      let r₁ := (oTouchedIdx (K := K) (J := J) f k₁.1).min' (Finset.mem_filter.mp k₁.2).2
      let r₂ := (oTouchedIdx (K := K) (J := J) f k₂.1).min' (Finset.mem_filter.mp k₂.2).2
      have hv : oSlotBase (K * (J + 1)) K cap k₁.1.1 + r₁.1 =
          oSlotBase (K * (J + 1)) K cap k₂.1.1 + r₂.1 :=
        congrArg Fin.val heq
      unfold oSlotBase at hv
      have hk_eq : k₁.1.1 = k₂.1.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (k₁.1.1 + 1) * (cap + K) ≤ k₂.1.1 * (cap + K) := Nat.mul_le_mul_right _ hlt
          have : k₁.1.1 * (cap + K) + (cap + K) ≤ k₂.1.1 * (cap + K) := by linarith
          omega
        · have hle : (k₂.1.1 + 1) * (cap + K) ≤ k₁.1.1 * (cap + K) := Nat.mul_le_mul_right _ hgt
          have : k₂.1.1 * (cap + K) + (cap + K) ≤ k₁.1.1 * (cap + K) := by linarith
          omega
      exact Fin.ext hk_eq
    calc
      (modEdges (K := K) (J := J) f).card
          = (modEdges (K := K) (J := J) f).attach.card := (Finset.card_attach).symm
      _ = ((modEdges (K := K) (J := J) f).attach.image pick).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (touched f).card := Finset.card_le_card (fun u hu => by
            rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩; exact hmem k)
  exact hcard_le.trans htouch

/-- Every state `s : D.State` has `(stateList D s).card ≤ K * (J + 1)`. -/
lemma card_stateList_le (s : D.State) : (stateList D s).card ≤ K * (J + 1) := by
  have hbi : stateList D s =
      ((Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin (J + 1)))).image
        (fun ij => (⟨(s.2.1 ij.1 ij.2).1,
          Finset.mem_biUnion.mpr ⟨ij.1, Finset.mem_univ _, (s.2.1 ij.1 ij.2).2⟩⟩ : D.PrimeElt)) := by
    ext r
    simp only [stateList, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_product, Prod.exists, DyadOperatorData.primesOf, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, j, hj⟩; exact ⟨i, j, Subtype.ext hj⟩
    · rintro ⟨i, j, rfl⟩; exact ⟨i, j, rfl⟩
  rw [hbi]
  exact Finset.card_image_le.trans (by simp)

/-- Initial-block activity & Fourier phase factor at `s₀ : D.State`. -/
def initFactor {R cap M : ℕ} (p₀ : D.PrimeElt) (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    (s₀ : D.State) : ℂ :=
  let st₀ := initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
    (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)
  if initTouched (K := K) (J := J) f ⊆ st₀.active then
    ∏ u ∈ initTouched (K := K) (J := J) f, slotPhase eP f ξ u (st₀.val u)
  else 0

lemma norm_initFactor_le_one {R cap M : ℕ} (p₀ : D.PrimeElt) (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    (s₀ : D.State) :
    ‖initFactor D p₀ eP f ξ s₀‖ ≤ 1 := by
  unfold initFactor
  dsimp only
  split_ifs
  · rw [norm_prod]
    exact le_of_eq (Finset.prod_eq_one (fun u _ => norm_slotPhase eP f ξ u _))
  · rw [norm_zero]; exact zero_le_one

/-- `G_j`-block activity & Fourier phase factor for an append tuple `(len, appVec)`. -/
def gFactor {R cap M : ℕ} (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    (j : Fin (2 * R + 1)) (len : Fin (cap + 1)) (appVec : Fin len.1 → D.PrimeElt) : ℂ :=
  if hlen : ∀ i ∈ gTouchedIdx (K := K) (J := J) f j, i.1 < len.1 then
    ∏ i ∈ (gTouchedIdx (K := K) (J := J) f j).attach,
      slotPhase eP f ξ (gAppendSlot (K * (J + 1)) K (2 * R) cap j i.1) (appVec ⟨i.1.1, hlen i.1 i.2⟩)
  else 0

lemma norm_gFactor_le_one {R cap M : ℕ} (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    (j : Fin (2 * R + 1)) (len : Fin (cap + 1)) (appVec : Fin len.1 → D.PrimeElt) :
    ‖gFactor D eP f ξ j len appVec‖ ≤ 1 := by
  unfold gFactor
  split_ifs with hlen
  · rw [norm_prod]
    exact le_of_eq (Finset.prod_eq_one (fun i _ => norm_slotPhase eP f ξ _ _))
  · rw [norm_zero]; exact zero_le_one

/-- `O_k`-block activity & Fourier phase factor for transition `(s, t)` and return primes `ret`.
Identically equal to `1` whenever `k ∉ modEdges f`! -/
def oFactor {R cap M : ℕ} (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    (k : Fin (2 * R)) (s t : D.State) (ret : Finset D.PrimeElt) : ℂ := by
  classical
  exact if hdiff : (stateList D t \ stateList D s).card ≤ K then
    let L := stateList D s
    let L' := stateList D t
    let fresh := (L' \ L) \ ret
    let freshSlots := fresh.biUnion
      (fun p => (oFreshSlotOf (K * (J + 1)) K (2 * R) cap k L L' hdiff p).toFinset)
    let oSlots := (oTouchedIdx (K := K) (J := J) f k).image (oFreshSlot (K * (J + 1)) K (2 * R) cap k)
    if oSlots ⊆ freshSlots then
      ∏ u ∈ oSlots,
        if hex : ∃ p ∈ fresh, oFreshSlotOf (K * (J + 1)) K (2 * R) cap k L L' hdiff p = some u then
          slotPhase eP f ξ u (Classical.choose hex)
        else 1
    else 0
  else 1

lemma norm_oFactor_le_one {R cap M : ℕ} (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    (k : Fin (2 * R)) (s t : D.State) (ret : Finset D.PrimeElt) :
    ‖oFactor D eP f ξ k s t ret‖ ≤ 1 := by
  classical
  unfold oFactor
  dsimp only
  split_ifs with hdiff hsub
  · rw [norm_prod]
    have h1 : ∀ u ∈ (oTouchedIdx (K := K) (J := J) f k).image (oFreshSlot (K * (J + 1)) K (2 * R) cap k),
        ‖if hex : ∃ p ∈ (stateList D t \ stateList D s) \ ret,
            oFreshSlotOf (K * (J + 1)) K (2 * R) cap k (stateList D s) (stateList D t) hdiff p = some u then
          slotPhase eP f ξ u (Classical.choose hex)
         else 1‖ = 1 := by
      intro u _
      split_ifs
      · exact norm_slotPhase eP f ξ u _
      · exact norm_one
    rw [Finset.prod_congr rfl h1, Finset.prod_const_one]
  · rw [norm_zero]; exact zero_le_one
  · rw [norm_one]

/-- **Crucial Unmodified-Edge Identity:** whenever `k ∉ modEdges f`, `oFactor f ξ k = 1` identically! -/
lemma oFactor_eq_one_of_notMem_modEdges {R cap M : ℕ} (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    {k : Fin (2 * R)} (hk : k ∉ modEdges (K := K) (J := J) f)
    (s t : D.State) (ret : Finset D.PrimeElt) :
    oFactor D eP f ξ k s t ret = 1 := by
  classical
  have hemp : oTouchedIdx (K := K) (J := J) f k = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (fun hne => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
  unfold oFactor
  dsimp only
  split_ifs with hdiff hsub
  · simp [hemp]
  · exfalso; apply hsub; simp [hemp]
  · rfl

lemma symOKernel_oFactor_eq_symO {R cap M : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    {k : Fin (2 * R)} (hk : k ∉ modEdges (K := K) (J := J) f) :
    kernelOp (symOKernel D (cap := cap) p3 ν ϑ k (oFactor D eP f ξ k)) =
      symO D (cap := cap) p3 ν ϑ k := by
  have hfun : oFactor D eP f ξ k = fun _ _ _ => 1 := by
    funext s t ret
    exact oFactor_eq_one_of_notMem_modEdges D eP f ξ hk s t ret
  unfold symO
  rw [hfun]

/-! ### 4B: Exact Step-Level Quotient Lemmas (`stepG_sym_quotient`, `stepO_sym_quotient`) -/

/-- Exact `G_j`-step quotient: summing over slot-tagged `validGChoices` with a symmetric continuation
`v : SymState D cap → ℂ` equals `kernelOp (symGKernel j Φ) v` on the untagged multiset, using
`Multiset.powerset_map` and `weighted_sum_appendPhaseAverage`! -/
theorem stepG_sym_quotient {R cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (j : Fin (2 * R + 1)) (s : D.State)
    (Φ : (len : Fin (cap + 1)) → (Fin len.1 → D.PrimeElt) → ℂ)
    (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
    (hv : ValidState (gSlotBase (K * (J + 1)) K cap j.1) (stateList D s) st)
    (hcap : st.tmem.card ≤ cap)
    (v : SymState D cap → ℂ) :
    (∑ g ∈ validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st,
      let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
      ((gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g : ℝ) : ℂ) *
        Φ g.len g.appVec *
        (if h1 : st1.tmem.card ≤ cap then v (s, ⟨st1.tmem.val.map Prod.snd, by simpa using h1⟩) else 0)) =
      kernelOp (symGKernel D ν ϑ j Φ) v (s, ⟨st.tmem.val.map Prod.snd, by simpa using hcap⟩) := by
  let N₀ := K * (J + 1); let m := 2 * R
  let z_j := stateLine D s; let η_j := D.eta' R j
  let M : Multiset (Tok D) := st.tmem.val.map Prod.snd
  let tmatch := st.tmem.filter (fun x => x.2.2 = z_j x.2.1)
  let M_match := M.filter (fun u => u.2 = z_j u.1)
  classical
  have hMmatch_eq : tmatch.val.map Prod.snd = M_match := by
    dsimp only [tmatch, M_match, M]
    rw [Finset.filter_val, Multiset.filter_map]
    rfl
  -- Helper: untagged multiset of `stepTaggedG` is `(M - trm.val.map Prod.snd) + appMultiset D z_j appVec`
  have hst1_map : ∀ (trm : Finset (TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1))))
      (htrm : trm ⊆ st.tmem) (len : Fin (cap + 1)) (appVec : Fin len.1 → D.PrimeElt),
      ((stepTaggedG N₀ K m cap j z_j st ⟨trm, len, appVec⟩).tmem.val.map Prod.snd) =
        (M - trm.val.map Prod.snd) + appMultiset D z_j appVec := by
    intro trm htrm len appVec
    have hdisj : Disjoint (st.tmem \ trm) (gAppToks N₀ K m cap j z_j len appVec) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxb := hv.hbound x.1 (hv.hmem_active x (Finset.mem_sdiff.mp hx1).1).1
      rcases Finset.mem_image.mp hx2 with ⟨i, _, hi⟩
      have hv' : gSlotBase N₀ K cap j.1 + i.1 = x.1.1 := congrArg (fun t => t.1.1) hi
      dsimp only [N₀] at hv'
      omega
    have hsdiff_map : (st.tmem \ trm).val.map Prod.snd = M - trm.val.map Prod.snd := by
      have hu : (st.tmem \ trm) ∪ trm = st.tmem := Finset.sdiff_union_of_subset htrm
      have hval : (st.tmem \ trm).val + trm.val = st.tmem.val := by
        calc
          (st.tmem \ trm).val + trm.val
              = ((st.tmem \ trm).disjUnion trm Finset.sdiff_disjoint).val := rfl
          _ = ((st.tmem \ trm) ∪ trm).val := congrArg Finset.val (Finset.disjUnion_eq_union _ _ _)
          _ = st.tmem.val := congrArg Finset.val hu
      have hmap := congrArg (Multiset.map Prod.snd) hval
      rw [Multiset.map_add] at hmap
      dsimp only [M]
      rw [← hmap]; exact (add_tsub_cancel_right _ _).symm
    have happ_map : (gAppToks N₀ K m cap j z_j len appVec).val.map Prod.snd = appMultiset D z_j appVec := by
      unfold gAppToks appMultiset
      have hinj : Set.InjOn
          (fun i : Fin len.1 => (gAppendSlot N₀ K m cap j ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt_succ len.2)⟩,
            (⟨appVec i, z_j (appVec i)⟩ : Tok D)))
          ((Finset.univ : Finset (Fin len.1)) : Set (Fin len.1)) := by
        intro i₁ _ i₂ _ h
        have hs := congrArg Prod.fst h
        exact Fin.ext (congrArg (Fin.val (n := cap)) (gAppendSlot_injective N₀ K m cap j hs))
      rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
      rfl
    change (((st.tmem \ trm) ∪ gAppToks N₀ K m cap j z_j len appVec).val.map Prod.snd) = _
    let lhsSet : Finset (TaggedTok (slotCount N₀ K m cap) (fun p : D.PrimeElt => Option (ZMod p.1))) := st.tmem \ trm
    have hdisj' : Disjoint lhsSet (gAppToks N₀ K m cap j z_j len appVec) := hdisj
    have hunion_val :
        (lhsSet ∪ gAppToks N₀ K m cap j z_j len appVec).val =
          lhsSet.val + (gAppToks N₀ K m cap j z_j len appVec).val :=
      congrArg Finset.val (Finset.disjUnion_eq_union lhsSet (gAppToks N₀ K m cap j z_j len appVec) hdisj').symm
    change ((lhsSet ∪ gAppToks N₀ K m cap j z_j len appVec).val.map Prod.snd) = _
    rw [hunion_val, Multiset.map_add, happ_map]
    exact congrArg (· + appMultiset D z_j appVec) hsdiff_map
  -- Expand LHS (`validGChoices`) into nested sums over `(trm, len, appVec)`
  have hlhs_expand :
      (∑ g ∈ validGChoices N₀ K m cap j z_j st,
        let st1 := stepTaggedG N₀ K m cap j z_j st g
        ((gWeight z_j η_j D.V_primeUnit ν ϑ st.tmem g : ℝ) : ℂ) *
          Φ g.len g.appVec *
          (if h1 : st1.tmem.card ≤ cap then v (s, ⟨st1.tmem.val.map Prod.snd, by simpa using h1⟩) else 0)) =
      ∑ trm ∈ tmatch.powerset,
        let T := trm.val.map Prod.snd
        ((((-η_j * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ T.card *
          ((1 - η_j) * ((ϑ⁻¹ : ℝˣ) : ℝ) ^ 2) ^ (M_match.card - T.card) : ℝ)) : ℂ) *
        ∑ len : Fin (cap + 1),
          ((len.1.factorial : ℂ)⁻¹) *
            ∑ appVec : Fin len.1 → D.PrimeElt,
              let M' := (M - T) + appMultiset D z_j appVec
              (∏ i : Fin len.1,
                ((-η_j * (D.V_primeUnit (appVec i) : ℝ) * ν (appVec i) * ((ϑ⁻¹ : ℝˣ) : ℝ) : ℝ) : ℂ)) *
              (if h1 : M'.card ≤ cap then v (s, ⟨M', h1⟩) else 0) *
              Φ len appVec := by
    unfold validGChoices
    rw [Finset.sum_filter, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun trm htrm => ?_)
      have htrm_sub : trm ⊆ st.tmem := (Finset.mem_powerset.mp htrm).trans (Finset.filter_subset _ _)
      have htrm_card : trm.card = (trm.val.map Prod.snd).card := by simp
      have hsdiff_card : (tmatch \ trm).card = M_match.card - (trm.val.map Prod.snd).card := by
        have hadd := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp htrm)
        have htm : tmatch.card = M_match.card := by rw [← hMmatch_eq]; simp
        rw [← htm, ← htrm_card]
        exact Nat.eq_sub_of_add_eq hadd
      rw [Finset.sum_biUnion, Finset.mul_sum]
      · refine Finset.sum_congr rfl (fun len _ => ?_)
        rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl), ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun appVec _ => ?_)
        have hmap := hst1_map trm htrm_sub len appVec
        have hcard1 : (stepTaggedG N₀ K m cap j z_j st ⟨trm, len, appVec⟩).tmem.card =
            ((M - trm.val.map Prod.snd) + appMultiset D z_j appVec).card := by
          rw [Finset.card_def, ← Multiset.card_map Prod.snd, hmap]; rfl
        have hgW :
            gWeight z_j η_j D.V_primeUnit ν ϑ st.tmem ⟨trm, len, appVec⟩ =
              (-η_j * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ (trm.val.map Prod.snd).card *
              ((1 - η_j) * ((ϑ⁻¹ : ℝˣ) : ℝ) ^ 2) ^ (M_match.card - (trm.val.map Prod.snd).card) *
              (((len.1.factorial : ℝ)⁻¹) *
                ∏ i : Fin len.1, (-η_j * (D.V_primeUnit (appVec i) : ℝ) * ν (appVec i) * ((ϑ⁻¹ : ℝˣ) : ℝ))) := by
          unfold gWeight; dsimp only
          congr 1; congr 1
          · exact congrArg _ htrm_card
          · refine congrArg _ ((congrArg Finset.card ?_).trans hsdiff_card)
            ext x
            exact ⟨fun h => Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1), (Finset.mem_sdiff.mp h).2⟩,
              fun h => Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1), (Finset.mem_sdiff.mp h).2⟩⟩
        rw [hgW]
        dsimp only
        by_cases hc : ((M - trm.val.map Prod.snd) + appMultiset D z_j appVec).card ≤ cap
        · have hc' : (stepTaggedG N₀ K m cap j z_j st ⟨trm, len, appVec⟩).tmem.card ≤ cap := hcard1 ▸ hc
          rw [if_pos hc', dif_pos hc']
          split_ifs with h1
          · have hv_eq :
                v (s, ⟨(stepTaggedG N₀ K m cap j z_j st ⟨trm, len, appVec⟩).tmem.val.map Prod.snd,
                  by simpa using hc'⟩) =
                v (s, ⟨(M - trm.val.map Prod.snd) + appMultiset D z_j appVec, h1⟩) :=
              congrArg (fun X => v (s, X)) (Subtype.ext hmap)
            rw [hv_eq, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
                Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_prod]
            conv_rhs => rw [Complex.ofReal_mul]
            ac_rfl
          · exact absurd hc h1
        · have hc' : ¬ (stepTaggedG N₀ K m cap j z_j st ⟨trm, len, appVec⟩).tmem.card ≤ cap := hcard1 ▸ hc
          rw [if_neg hc']
          split_ifs with h1
          · exact absurd h1 hc
          · simp only [mul_zero, zero_mul]
      · intro l₁ _ l₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro g hg1 hg2
        rcases Finset.mem_image.mp hg1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hg2 with ⟨_, _, heq⟩
        exact hne (by cases heq; rfl)
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro g hg1 hg2
      rcases Finset.mem_biUnion.mp hg1 with ⟨_, _, hg1'⟩
      rcases Finset.mem_biUnion.mp hg2 with ⟨_, _, hg2'⟩
      rcases Finset.mem_image.mp hg1' with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hg2' with ⟨_, _, heq⟩
      exact hne (by cases heq; rfl)
  rw [hlhs_expand]
  -- Apply `weighted_sum_appendPhaseAverage` on the inner `appVec` sum!
  have havg_step : ∀ (T : Multiset (Tok D)) (len : Fin (cap + 1)),
      (∑ appVec : Fin len.1 → D.PrimeElt,
        let M' := (M - T) + appMultiset D z_j appVec
        (∏ i : Fin len.1,
          ((-η_j * (D.V_primeUnit (appVec i) : ℝ) * ν (appVec i) * ((ϑ⁻¹ : ℝˣ) : ℝ) : ℝ) : ℂ)) *
        (if h1 : M'.card ≤ cap then v (s, ⟨M', h1⟩) else 0) *
        Φ len appVec) =
      ∑ appVec : Fin len.1 → D.PrimeElt,
        let M' := (M - T) + appMultiset D z_j appVec
        (∏ i : Fin len.1,
          ((-η_j * (D.V_primeUnit (appVec i) : ℝ) * ν (appVec i) * ((ϑ⁻¹ : ℝˣ) : ℝ) : ℝ) : ℂ)) *
        (if h1 : M'.card ≤ cap then v (s, ⟨M', h1⟩) else 0) *
        appendPhaseAverage (Φ len) appVec := by
    intro T len
    symm
    exact weighted_sum_appendPhaseAverage
      (fun p => ((-η_j * (D.V_primeUnit p : ℝ) * ν p * ((ϑ⁻¹ : ℝˣ) : ℝ) : ℝ) : ℂ))
      (fun appVec =>
        let M' := (M - T) + appMultiset D z_j appVec
        if h1 : M'.card ≤ cap then v (s, ⟨M', h1⟩) else 0)
      (Φ len)
      (fun appVec σ => by simp only [appMultiset_comp_perm])
  simp_rw [havg_step]
  -- Rewrite the outer `∑ trm ∈ tmatch.powerset` as `(M_match.powerset.map H).sum` via `Multiset.powerset_map`!
  let H : Multiset (Tok D) → ℂ := fun T =>
    ((((-η_j * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ T.card *
      ((1 - η_j) * ((ϑ⁻¹ : ℝˣ) : ℝ) ^ 2) ^ (M_match.card - T.card) : ℝ)) : ℂ) *
    ∑ len : Fin (cap + 1),
      ((len.1.factorial : ℂ)⁻¹) *
        ∑ appVec : Fin len.1 → D.PrimeElt,
          let M' := (M - T) + appMultiset D z_j appVec
          (∏ i : Fin len.1,
            ((-η_j * (D.V_primeUnit (appVec i) : ℝ) * ν (appVec i) * ((ϑ⁻¹ : ℝˣ) : ℝ) : ℝ) : ℂ)) *
          (if h1 : M'.card ≤ cap then v (s, ⟨M', h1⟩) else 0) *
          appendPhaseAverage (Φ len) appVec
  have hpow_map : ∀ (ms : Multiset (TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1)))),
      (ms.map Prod.snd).powerset = ms.powerset.map (Multiset.map Prod.snd) := by
    intro ms
    induction ms using Multiset.induction_on with
    | empty => simp
    | cons a ms ih =>
      simp only [Multiset.map_cons, Multiset.powerset_cons, ih, Multiset.map_add, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl (fun x _ => ?_)
      exact (Multiset.map_cons Prod.snd a x).symm
  have hpow_val : ∀ s : Finset (TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1))),
      s.powerset.val.map Finset.val = s.val.powerset := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.insert_val_of_notMem ha, Multiset.powerset_cons]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
        exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
      have hinj : Set.InjOn (insert a)
          (s.powerset : Set (Finset (TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1))))) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have h1 : a ∉ u₁ := fun h => ha (Finset.mem_powerset.mp hu₁ h)
        have h2 : a ∉ u₂ := fun h => ha (Finset.mem_powerset.mp hu₂ h)
        ext x; by_cases hx : x = a
        · subst hx; exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        · have := Finset.ext_iff.mp heq x; simpa [hx] using this
      have hu : (s.powerset ∪ s.powerset.image (insert a)).val =
          s.powerset.val + (s.powerset.image (insert a)).val :=
        congrArg Finset.val (Finset.disjUnion_eq_union _ _ hdisj).symm
      rw [hu, Multiset.map_add, ih, Finset.image_val_of_injOn hinj, Multiset.map_map, ← ih, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl (fun t ht => ?_)
      have hna : a ∉ t := fun h => ha (Finset.mem_powerset.mp (Finset.mem_val.mp ht) h)
      exact Finset.insert_val_of_notMem hna
  have hlhs_ms : (∑ trm ∈ tmatch.powerset, H (trm.val.map Prod.snd)) = (M_match.powerset.map H).sum := by
    rw [← hMmatch_eq, hpow_map tmatch.val, Multiset.map_map, ← hpow_val tmatch, Multiset.map_map]
    rfl
  change (∑ trm ∈ tmatch.powerset, H (trm.val.map Prod.snd)) = _
  rw [hlhs_ms]
  -- Collapse RHS `kernelOp (symGKernel ...) v (s, M)` to `(M_match.powerset.map H).sum`!
  unfold kernelOp
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · have hrhs_M' : ∀ M' : SymMem D cap,
        symGKernel D ν ϑ j Φ (s, ⟨M, by simpa [M] using hcap⟩) (s, M') * v (s, M') =
        (M_match.powerset.map fun T =>
          ((((-η_j * ((ϑ⁻¹ : ℝˣ) : ℝ)) ^ T.card *
            ((1 - η_j) * ((ϑ⁻¹ : ℝˣ) : ℝ) ^ 2) ^ (M_match.card - T.card) : ℝ)) : ℂ) *
          ∑ len : Fin (cap + 1),
            ((len.1.factorial : ℂ)⁻¹) *
              ∑ appVec : Fin len.1 → D.PrimeElt,
                if (M - T) + appMultiset D z_j appVec = M'.1 then
                  (∏ i : Fin len.1,
                    ((-η_j * (D.V_primeUnit (appVec i) : ℝ) * ν (appVec i) * ((ϑ⁻¹ : ℝˣ) : ℝ) : ℝ) : ℂ)) *
                  appendPhaseAverage (Φ len) appVec * v (s, M')
                else 0).sum := by
      intro M'
      unfold symGKernel
      rw [if_pos rfl]
      dsimp only
      rw [← Multiset.sum_map_mul_right]
      refine congrArg Multiset.sum (Multiset.map_congr rfl (fun T _ => ?_))
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun len _ => ?_)
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun appVec _ => ?_)
      dsimp only [z_j, η_j, M, M_match]
      split_ifs <;> ring
    change _ = ∑ M' : SymMem D cap, symGKernel D ν ϑ j Φ (s, ⟨M, by simpa [M] using hcap⟩) (s, M') * v (s, M')
    simp_rw [hrhs_M']
    have hsum_ms : ∀ (S : Multiset (Multiset (Tok D))) (F : Multiset (Tok D) → SymMem D cap → ℂ),
        (∑ M' : SymMem D cap, (S.map (fun t => F t M')).sum) =
          (S.map (fun t => ∑ M' : SymMem D cap, F t M')).sum := by
      intro S F
      induction S using Multiset.induction_on with
      | empty => simp
      | cons a S ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
    rw [hsum_ms]
    refine congrArg Multiset.sum (Multiset.map_congr rfl (fun T _ => ?_))
    dsimp only [H]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun len _ => ?_)
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun appVec _ => ?_)
    let M_new := (M - T) + appMultiset D z_j appVec
    by_cases hc : M_new.card ≤ cap
    · rw [dif_pos hc]
      symm
      rw [Finset.sum_eq_single (⟨M_new, hc⟩ : SymMem D cap)]
      · rw [if_pos rfl]; ring
      · intro M' _ hne; exact if_neg (fun h => hne (Subtype.ext h.symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hc, mul_zero, zero_mul]
      symm
      exact Finset.sum_eq_zero (fun M' _ => if_neg (fun (h : M_new = M'.1) => hc (h ▸ M'.2)))
  · intro t _ hne
    refine Finset.sum_eq_zero (fun M' _ => ?_)
    unfold symGKernel; rw [if_neg (Ne.symm hne), zero_mul]
  · intro h; exact absurd (Finset.mem_univ s) h

private lemma mem_validReturns_elim {N₀ N_step m cap : ℕ} {P : Type*} [DecidableEq P]
    {Line : P → Type*} [∀ p, DecidableEq (Line p)]
    {L L' : Finset P} {z_t : (p : P) → Line p}
    {tmem tret : Finset (TaggedTok (slotCount N₀ N_step m cap) Line)}
    (h : tret ∈ validReturns (N₀ := N₀) (N_step := N_step) (m := m) (cap := cap) L L' z_t tmem) :
    tret ⊆ tmem ∧ (∀ x ∈ tret, x.2.1 ∈ L' \ L ∧ x.2.2 = z_t x.2.1) ∧
      Set.InjOn (fun x : TaggedTok (slotCount N₀ N_step m cap) Line => x.2.1)
        (tret : Set (TaggedTok (slotCount N₀ N_step m cap) Line)) := by
  unfold validReturns at h
  have hf := Finset.mem_filter.mp h
  exact ⟨Finset.mem_powerset.mp hf.1, hf.2.1, hf.2.2⟩

/-- Exact return-token fiber cardinality: the number of `tret ∈ validReturns L L' z_t st1.tmem`
with `tret.image (·.2.1) = ret` equals `∏ p ∈ ret, (st1.tmem.val.map Prod.snd).count ⟨p, z_t p⟩`! -/
private lemma card_validReturns_fiber {R cap : ℕ}
    (L L' : Finset D.PrimeElt) (z_t : (p : D.PrimeElt) → Option (ZMod p.1))
    (tmem : Finset (TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1))))
    (ret : Finset D.PrimeElt) (hret : ret ⊆ L' \ L) :
    ((validReturns (N₀ := K * (J + 1)) (N_step := K) (m := 2 * R) (cap := cap) L L' z_t tmem).filter
        (fun tret => tret.image (fun x => x.2.1) = ret)).card =
      ∏ p ∈ ret, (tmem.val.map Prod.snd).count (⟨p, z_t p⟩ : Tok D) := by
  classical
  let Fib := (validReturns (N₀ := K * (J + 1)) (N_step := K) (m := 2 * R) (cap := cap) L L' z_t tmem).filter
    (fun tret => tret.image (fun x => x.2.1) = ret)
  let bucket (p : {p : D.PrimeElt // p ∈ ret}) :
      Finset (TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1))) :=
    tmem.filter (fun x => x.2 = ⟨p.1, z_t p.1⟩)
  let Choice := ∀ p : {p : D.PrimeElt // p ∈ ret}, {x // x ∈ bucket p}
  let e : {tret // tret ∈ Fib} ≃ Choice :=
    { toFun := fun tret p =>
        have hmem : p.1 ∈ tret.1.image (fun x => x.2.1) := (Finset.mem_filter.mp tret.2).2.symm ▸ p.2
        let x := Classical.choose (Finset.mem_image.mp hmem)
        have hx := Classical.choose_spec (Finset.mem_image.mp hmem)
        have hvr := mem_validReturns_elim (Finset.mem_filter.mp tret.2).1
        have h2 : x.2 = ⟨p.1, z_t p.1⟩ := by
          have hq : x.2.1 = p.1 := hx.2
          have hz : x.2.2 = z_t x.2.1 := (hvr.2.1 x hx.1).2
          rcases x with ⟨sl, ⟨q, l⟩⟩
          dsimp only at hq hz ⊢
          subst hq; subst hz; rfl
        ⟨x, Finset.mem_filter.mpr ⟨hvr.1 hx.1, h2⟩⟩
      invFun := fun ch =>
        let tret : Finset (TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1))) :=
          ret.attach.image (fun p => (ch p).1)
        have htret_sub : tret ⊆ tmem := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
          exact (Finset.mem_filter.mp (ch p).2).1
        have htret_pr : ∀ x ∈ tret, x.2.1 ∈ L' \ L ∧ x.2.2 = z_t x.2.1 := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
          have h2 : (ch p).1.2 = ⟨p.1, z_t p.1⟩ := (Finset.mem_filter.mp (ch p).2).2
          rcases hch : (ch p).1 with ⟨sl, ⟨q, l⟩⟩
          rw [hch] at h2; dsimp only at h2 ⊢
          obtain ⟨hq, hl⟩ := Sigma.mk.inj_iff.mp h2
          subst hq
          exact ⟨hret p.2, eq_of_heq hl⟩
        have htret_inj : Set.InjOn
            (fun x : TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1)) => x.2.1)
            (tret : Set (TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1)))) := by
          intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨p₁, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨p₂, _, rfl⟩
          have hp1 : (ch p₁).1.2.1 = p₁.1 := congrArg Sigma.fst (Finset.mem_filter.mp (ch p₁).2).2
          have hp2 : (ch p₂).1.2.1 = p₂.1 := congrArg Sigma.fst (Finset.mem_filter.mp (ch p₂).2).2
          have hp12 : p₁ = p₂ := Subtype.ext (hp1.symm.trans (hxy.trans hp2))
          subst hp12; rfl
        have htret_img : tret.image (fun x => x.2.1) = ret := by
          ext q
          constructor
          · intro hq
            rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
            rcases Finset.mem_image.mp hw with ⟨p, _, rfl⟩
            have hp : (ch p).1.2.1 = p.1 := congrArg Sigma.fst (Finset.mem_filter.mp (ch p).2).2
            rw [hp]; exact p.2
          · intro hq
            refine Finset.mem_image.mpr ⟨(ch ⟨q, hq⟩).1,
              Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩,
              congrArg Sigma.fst (Finset.mem_filter.mp (ch ⟨q, hq⟩).2).2⟩
        ⟨tret, Finset.mem_filter.mpr ⟨mem_validReturns htret_sub htret_pr htret_inj, htret_img⟩⟩
      left_inv := fun tret => by
        apply Subtype.ext
        ext x
        dsimp only
        have hvr := mem_validReturns_elim (Finset.mem_filter.mp tret.2).1
        have himg := (Finset.mem_filter.mp tret.2).2
        constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
          exact (Classical.choose_spec (Finset.mem_image.mp (himg.symm ▸ p.2))).1
        · intro hx
          have hp : x.2.1 ∈ ret := himg ▸ Finset.mem_image_of_mem _ hx
          refine Finset.mem_image.mpr ⟨⟨x.2.1, hp⟩, Finset.mem_attach _ _, ?_⟩
          have hspec := Classical.choose_spec (Finset.mem_image.mp (himg.symm ▸ hp))
          exact hvr.2.2 hspec.1 hx hspec.2
      right_inv := fun ch => by
        funext p
        apply Subtype.ext
        dsimp only
        generalize_proofs hp1
        have hspec := Classical.choose_spec hp1
        rcases Finset.mem_image.mp hspec.1 with ⟨q, _, hq⟩
        have hqp : q.1 = p.1 :=
          (congrArg Sigma.fst (Finset.mem_filter.mp (ch q).2).2).symm.trans
            ((congrArg (fun x => x.2.1) hq).trans hspec.2)
        have hqp' : q = p := Subtype.ext hqp
        exact hq.symm.trans (congrArg (fun r => (ch r).1) hqp') }
  have hcard_fib : Fib.card = Fintype.card Choice := by
    rw [← Fintype.card_coe Fib]
    exact Fintype.card_congr e
  rw [hcard_fib]
  dsimp only [Choice]
  rw [Fintype.card_pi]
  have hprod_coe :
      (∏ p : {p : D.PrimeElt // p ∈ ret}, Fintype.card {x // x ∈ bucket p}) =
      ∏ p ∈ ret, (tmem.val.map Prod.snd).count (⟨p, z_t p⟩ : Tok D) := by
    rw [← Finset.prod_coe_sort ret]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [Fintype.card_coe]
    dsimp only [bucket]
    rw [← Finset.card_val, Finset.filter_val]
    have hcount_map : ∀ (S : Multiset (TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1)))) (y : Tok D),
        (S.filter (fun x => x.2 = y)).card = (S.map Prod.snd).count y := by
      intro S y
      induction S using Multiset.induction_on with
      | empty => simp
      | cons a S ih =>
        rw [Multiset.map_cons]
        by_cases ha : a.2 = y
        · rw [ha, Multiset.count_cons_self, ← ih]
          simp [ha]
        · rw [Multiset.count_cons_of_ne (Ne.symm ha), ← ih]
          simp [ha]
    exact hcount_map tmem.val ⟨p.1, z_t p.1⟩
  exact hprod_coe

/-- If `edgeKernel D k s t ≠ 0`, then `(stateList D t \ stateList D s).card ≤ K`. -/
lemma card_stateList_sdiff_le_of_edgeKernel_ne_zero {R : ℕ} {k : Fin (2 * R)} {s t : D.State}
    (hne : edgeKernel D k s t ≠ 0) :
    (stateList D t \ stateList D s).card ≤ K := by
  have hex : ∀ u v : D.State, D.symPureGeomKernel u v ≠ 0 →
      ∃ σ₁ σ₂ : Fin K → Equiv.Perm (Fin (J + 1)), D.EdgeCompat (D.permAct σ₁ u.2) (D.permAct σ₂ v.2) := by
    intro u v huv
    by_contra hall; push Not at hall; apply huv
    unfold DyadOperatorData.symPureGeomKernel
    have h0 : ∀ σ₁ σ₂, D.pureGeomKernel (u.1, D.permAct σ₁ u.2) (v.1, D.permAct σ₂ v.2) = 0 := by
      intro σ₁ σ₂; unfold DyadOperatorData.pureGeomKernel; rw [if_neg (fun h => hall σ₁ σ₂ h.1)]
    simp [h0]
  have hsdiff_eq : stateList D t \ stateList D s =
      (Finset.univ : Finset D.PrimeElt).filter (fun r => r.1 ∈ D.primesOf t.2 ∧ r.1 ∉ D.primesOf s.2) := by
    ext r; simp [stateList]
  rw [hsdiff_eq]
  unfold edgeKernel at hne
  by_cases heven : k.1 % 2 = 0
  · rw [if_pos heven] at hne
    obtain ⟨σ₁, σ₂, hc⟩ := hex s t hne
    simpa [D.primesOf_permAct] using (card_sdiff_of_edgeCompat D hc).1
  · rw [if_neg heven] at hne
    obtain ⟨σ₁, σ₂, hc⟩ := hex t s hne
    simpa [D.primesOf_permAct] using (card_sdiff_of_edgeCompat D hc).2

/-- Exact `O_k`-step quotient: summing over `(t, o ∈ validOChoices)` with a symmetric continuation
`v : SymState D cap → ℂ` equals `kernelOp (symOKernel k ψ_O) v` on the untagged multiset! -/
theorem stepO_sym_quotient {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (k : Fin (2 * R)) (s : D.State)
    (ψ_O : D.State → D.State → Finset D.PrimeElt → ℂ)
    (st1 : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
    (hv1 : ValidState (oSlotBase (K * (J + 1)) K cap k.1) (stateList D s) st1)
    (hcap1 : st1.tmem.card ≤ cap)
    (v : SymState D cap → ℂ) :
    (∑ t : D.State,
      if hdiff : (stateList D t \ stateList D s).card ≤ K then
        if ∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p then
          (edgeKernelGood D p3 k s t : ℂ) *
            ∑ o ∈ validOChoices (K * (J + 1)) K (2 * R) cap k (stateList D s) (stateList D t) hdiff
                (stateLine D s) (stateLine D t) st1,
              let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k (stateList D s) (stateList D t) hdiff
                (stateLine D s) st1 o
              ((oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                  D.V_primeUnit ν ϑ st1 o : ℝ) : ℂ) *
                ψ_O s t (o.tret.image (fun x => x.2.1)) *
                (if h2 : st2.tmem.card ≤ cap then v (t, ⟨st2.tmem.val.map Prod.snd, by simpa using h2⟩) else 0)
        else 0
      else 0) =
      kernelOp (symOKernel D p3 ν ϑ k ψ_O) v (s, ⟨st1.tmem.val.map Prod.snd, by simpa using hcap1⟩) := by
  classical
  let N₀ := K * (J + 1); let m := 2 * R
  let L := stateList D s; let z_s := stateLine D s
  let M : Multiset (Tok D) := st1.tmem.val.map Prod.snd
  unfold kernelOp
  rw [Fintype.sum_prod_type (f := fun y : SymState D cap =>
    symOKernel D p3 ν ϑ k ψ_O (s, ⟨M, by simpa [M] using hcap1⟩) y * v y)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  let L' := stateList D t; let z_t := stateLine D t
  by_cases hdiff : (L' \ L).card ≤ K
  · rw [dif_pos hdiff]
    by_cases hline : ∀ p ∈ L ∩ L', z_s p = z_t p
    · rw [if_pos hline]
      -- Expand LHS `validOChoices` into `dep ∈ (L \ L').powerset`, `tret ∈ validReturns`, then group by `ret = tret.image (·.2.1)`!
      have hdep_map : ∀ dep : Finset D.PrimeElt, dep ⊆ L \ L' →
          (depToks z_s st1.listSlot dep).val.map Prod.snd = tokMultiset D z_s dep ∧
          Disjoint st1.tmem (depToks z_s st1.listSlot dep) := by
        intro dep hdep
        have hdisj : Disjoint st1.tmem (depToks z_s st1.listSlot dep) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_biUnion.mp hx2 with ⟨p, hp, hxp⟩
          have hpL : p ∈ L := (Finset.mem_sdiff.mp (hdep hp)).1
          rcases hv1.hlist_active p hpL with ⟨sl, hsl, _, _⟩
          rw [hsl] at hxp
          have hx_eq : x = (sl, ⟨p, z_s p⟩) := Finset.mem_singleton.mp hxp
          exact hv1.hdisj x hx1 p hpL sl hsl (congrArg Prod.fst hx_eq)
        have hdep_eq : depToks z_s st1.listSlot dep =
            dep.attach.image (fun p =>
              (Classical.choose (hv1.hlist_active p.1 (Finset.mem_sdiff.mp (hdep p.2)).1),
                (⟨p.1, z_s p.1⟩ : Tok D))) := by
          ext x
          constructor
          · intro hx
            rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
            have hpL : p ∈ L := (Finset.mem_sdiff.mp (hdep hp)).1
            have hspec := Classical.choose_spec (hv1.hlist_active p hpL)
            rw [hspec.1] at hxp
            exact Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, (Finset.mem_singleton.mp hxp).symm⟩
          · intro hx
            rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
            refine Finset.mem_biUnion.mpr ⟨p.1, p.2, ?_⟩
            set sl := Classical.choose (hv1.hlist_active p.1 (Finset.mem_sdiff.mp (hdep p.2)).1)
            have hsl : st1.listSlot p.1 = some sl :=
              (Classical.choose_spec (hv1.hlist_active p.1 (Finset.mem_sdiff.mp (hdep p.2)).1)).1
            rw [hsl]; exact Finset.mem_singleton_self _
        have hinj : Set.InjOn
            (fun p : {p : D.PrimeElt // p ∈ dep} =>
              (Classical.choose (hv1.hlist_active p.1 (Finset.mem_sdiff.mp (hdep p.2)).1),
                (⟨p.1, z_s p.1⟩ : Tok D)))
            (dep.attach : Set _) :=
          fun _ _ _ _ h => Subtype.ext (congrArg (fun t => t.2.1) h)
        refine ⟨?_, hdisj⟩
        rw [hdep_eq, Finset.image_val_of_injOn hinj]
        refine (Multiset.map_map Prod.snd _ dep.attach.val).trans ?_
        unfold tokMultiset
        have hval_att : dep.attach.val.map Subtype.val = dep.val := Multiset.attach_map_val dep.val
        conv_rhs => rw [← hval_att]
        rw [Multiset.map_map]; rfl
      have hst2_map : ∀ (dep : Finset D.PrimeElt) (hdep : dep ⊆ L \ L')
          (tret : Finset (TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1))))
          (htret : tret ∈ validReturns (N₀ := N₀) (N_step := K) (m := m) (cap := cap) L L' z_t st1.tmem),
          let ret := tret.image (fun x => x.2.1)
          ((stepTaggedO N₀ K m cap k L L' hdiff z_s st1 ⟨dep, tret⟩).tmem.val.map Prod.snd) =
            (M + tokMultiset D z_s dep) - tokMultiset D z_t ret := by
        intro dep hdep tret htret ret
        have hvr := mem_validReturns_elim htret
        have htret_sub : tret ⊆ st1.tmem := hvr.1
        have hdep_m := hdep_map dep hdep
        have htret_sub_u : tret ⊆ st1.tmem ∪ depToks z_s st1.listSlot dep :=
          htret_sub.trans Finset.subset_union_left
        have htret_map : tret.val.map Prod.snd = tokMultiset D z_t ret := by
          unfold tokMultiset
          have hret_val : ret.val = tret.val.map (fun x => x.2.1) :=
            Finset.image_val_of_injOn hvr.2.2
          rw [hret_val, Multiset.map_map]
          refine Multiset.map_congr rfl (fun x hx => ?_)
          have hz := (hvr.2.1 x (Finset.mem_val.mp hx)).2
          exact Sigma.ext rfl (heq_of_eq hz)
        let depT : Finset (TaggedTok (reflectedSlotCount K J R cap) (fun p : D.PrimeElt => Option (ZMod p.1))) :=
          depToks z_s st1.listSlot dep
        have hdisj_dep : Disjoint st1.tmem depT := hdep_m.2
        have hu : ((st1.tmem ∪ depT) \ tret) ∪ tret = st1.tmem ∪ depT :=
          Finset.sdiff_union_of_subset htret_sub_u
        have hval : ((st1.tmem ∪ depT) \ tret).val + tret.val = st1.tmem.val + depT.val := by
          calc
            ((st1.tmem ∪ depT) \ tret).val + tret.val
                = (((st1.tmem ∪ depT) \ tret).disjUnion tret Finset.sdiff_disjoint).val := rfl
            _ = (((st1.tmem ∪ depT) \ tret) ∪ tret).val :=
                  congrArg Finset.val (Finset.disjUnion_eq_union _ _ _)
            _ = (st1.tmem ∪ depT).val := congrArg Finset.val hu
            _ = (st1.tmem.disjUnion depT hdisj_dep).val :=
                  congrArg Finset.val (Finset.disjUnion_eq_union _ _ hdisj_dep).symm
            _ = st1.tmem.val + depT.val := rfl
        have hmap := congrArg (Multiset.map Prod.snd) hval
        have hdepT_map : depT.val.map Prod.snd = tokMultiset D z_s dep := hdep_m.1
        rw [Multiset.map_add, Multiset.map_add, hdepT_map, htret_map] at hmap
        change (((st1.tmem ∪ depT) \ tret).val.map Prod.snd) = _
        dsimp only [M]
        rw [← hmap]; exact (add_tsub_cancel_right _ _).symm
      -- Expand LHS `validOChoices` and group `tret` by `ret = tret.image (·.2.1)`
      have hlhs_expand :
          (∑ o ∈ validOChoices N₀ K m cap k L L' hdiff z_s z_t st1,
            let st2 := stepTaggedO N₀ K m cap k L L' hdiff z_s st1 o
            ((oWeight L L' z_s z_t D.V_primeUnit ν ϑ st1 o : ℝ) : ℂ) *
              ψ_O s t (o.tret.image (fun x => x.2.1)) *
              (if h2 : st2.tmem.card ≤ cap then v (t, ⟨st2.tmem.val.map Prod.snd, by simpa using h2⟩) else 0)) =
          ∑ dep ∈ (L \ L').powerset,
            ∑ ret ∈ (L' \ L).powerset,
              let M_new := (M + tokMultiset D z_s dep) - tokMultiset D z_t ret
              if hcond : (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧ M_new.card ≤ cap then
                (((∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
                  ((ϑ : ℝ) ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
                    (M_new.filter (fun u => u.2 = z_t u.1)).card)) *
                  (∏ p ∈ ret, (((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)) *
                  (∏ p ∈ (L' \ L) \ ret, ν p) : ℝ) : ℂ) *
                  ψ_O s t ret * v (t, ⟨M_new, hcond.2⟩)
              else 0 := by
        unfold validOChoices
        rw [Finset.sum_filter, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl (fun dep hdep => ?_)
          have hdep_sub : dep ⊆ L \ L' := Finset.mem_powerset.mp hdep
          rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
          have hmaps : ∀ tret ∈ validReturns (N₀ := N₀) (N_step := K) (m := m) (cap := cap) L L' z_t st1.tmem,
              tret.image (fun x => x.2.1) ∈ (L' \ L).powerset := by
            intro tret htret
            rw [Finset.mem_powerset]
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
            exact ((mem_validReturns_elim htret).2.1 x hx).1
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl (fun ret hret => ?_)
          have hret_sub : ret ⊆ L' \ L := Finset.mem_powerset.mp hret
          let M_new := (M + tokMultiset D z_s dep) - tokMultiset D z_t ret
          have hfib_card := card_validReturns_fiber D L L' z_t st1.tmem ret hret_sub
          -- Every `tret` in the fiber gives the SAME term!
          have hconst : ∀ tret ∈ (validReturns L L' z_t st1.tmem).filter (fun tret => tret.image (fun x => x.2.1) = ret),
              (if (stepTaggedO N₀ K m cap k L L' hdiff z_s st1 ⟨dep, tret⟩).tmem.card ≤ cap then
                ((oWeight L L' z_s z_t D.V_primeUnit ν ϑ st1 ⟨dep, tret⟩ : ℝ) : ℂ) *
                  ψ_O s t (tret.image (fun x => x.2.1)) *
                  (if h2 : (stepTaggedO N₀ K m cap k L L' hdiff z_s st1 ⟨dep, tret⟩).tmem.card ≤ cap then
                    v (t, ⟨(stepTaggedO N₀ K m cap k L L' hdiff z_s st1 ⟨dep, tret⟩).tmem.val.map Prod.snd,
                      by simpa using h2⟩)
                   else 0)
               else 0) =
              if h2 : M_new.card ≤ cap then
                (((ϑ : ℝ) ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
                    (M_new.filter (fun u => u.2 = z_t u.1)).card) *
                  (∏ p ∈ ret, (((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)) *
                  (∏ p ∈ (L' \ L) \ ret, ν p) : ℝ) : ℂ) *
                  ψ_O s t ret * v (t, ⟨M_new, h2⟩)
              else 0 := by
            intro tret htret
            rcases Finset.mem_filter.mp htret with ⟨hvr, himg⟩
            have hmap' := hst2_map dep hdep_sub tret hvr
            have hmap : ((stepTaggedO N₀ K m cap k L L' hdiff z_s st1 ⟨dep, tret⟩).tmem.val.map Prod.snd) = M_new := by
              refine hmap'.trans ?_
              dsimp only [M_new]
              congr 1; congr 1
            have hcard2 : (stepTaggedO N₀ K m cap k L L' hdiff z_s st1 ⟨dep, tret⟩).tmem.card = M_new.card := by
              rw [← hmap]; simp
            have hhs : (st1.tmem.filter (fun x => x.2.2 = z_s x.2.1)).card =
                (M.filter (fun u => u.2 = z_s u.1)).card := by
              have : (st1.tmem.filter (fun x => x.2.2 = z_s x.2.1)).val.map Prod.snd =
                  M.filter (fun u => u.2 = z_s u.1) := by
                dsimp only [M]; rw [Finset.filter_val, Multiset.filter_map]; rfl
              rw [← this, Multiset.card_map]; rfl
            have hht : (((st1.tmem ∪ depToks z_s st1.listSlot dep) \ tret).filter (fun x => x.2.2 = z_t x.2.1)).card =
                (M_new.filter (fun u => u.2 = z_t u.1)).card := by
              have : (((st1.tmem ∪ depToks z_s st1.listSlot dep) \ tret).filter (fun x => x.2.2 = z_t x.2.1)).val.map Prod.snd =
                  M_new.filter (fun u => u.2 = z_t u.1) := by
                rw [← hmap, Finset.filter_val, Multiset.filter_map]; rfl
              rw [← this, Multiset.card_map]; rfl
            by_cases hc2 : M_new.card ≤ cap
            · have hc2' : (stepTaggedO N₀ K m cap k L L' hdiff z_s st1 ⟨dep, tret⟩).tmem.card ≤ cap := hcard2 ▸ hc2
              rw [if_pos hc2', dif_pos hc2', dif_pos hc2, himg]
              have hoW :
                  oWeight L L' z_s z_t D.V_primeUnit ν ϑ st1 ⟨dep, tret⟩ =
                    (ϑ : ℝ) ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
                      (M_new.filter (fun u => u.2 = z_t u.1)).card) *
                    (∏ p ∈ ret, (((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)) *
                    (∏ p ∈ (L' \ L) \ ret, ν p) := by
                unfold oWeight; dsimp only
                congr 1; congr 1
                · congr 1; congr 1
                · rw [himg]
                · rw [himg]
              rw [hoW]
              have hv_eq :
                  v (t, ⟨(stepTaggedO N₀ K m cap k L L' hdiff z_s st1 ⟨dep, tret⟩).tmem.val.map Prod.snd,
                    by simpa using hc2'⟩) =
                  v (t, ⟨M_new, hc2⟩) := congrArg (fun X => v (t, X)) (Subtype.ext hmap)
              rw [hv_eq]
            · have hc2' : ¬ (stepTaggedO N₀ K m cap k L L' hdiff z_s st1 ⟨dep, tret⟩).tmem.card ≤ cap := hcard2 ▸ hc2
              rw [if_neg hc2', dif_neg hc2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card]
          by_cases hcnt : ∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩
          · by_cases hc2 : M_new.card ≤ cap
            · rw [dif_pos hc2, dif_pos ⟨hcnt, hc2⟩]
              push_cast; ring
            · rw [dif_neg hc2, mul_zero, dif_neg (fun h => hc2 h.2)]
          · conv_rhs => rw [dif_neg (fun h => hcnt h.1)]
            push Not at hcnt
            rcases hcnt with ⟨p₀, hp₀, hlt⟩
            have h0 : M.count ⟨p₀, z_t p₀⟩ = 0 := by omega
            have hprod0 : (∏ p ∈ ret, M.count ⟨p, z_t p⟩) = 0 :=
              Finset.prod_eq_zero hp₀ h0
            rw [hprod0, Nat.cast_zero, zero_mul]
        · intro d₁ _ d₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro o ho1 ho2
          rcases Finset.mem_image.mp ho1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ho2 with ⟨_, _, heq⟩
          exact hne (by cases heq; rfl)
      rw [hlhs_expand]
      -- Collapse RHS `∑ M' : SymMem D cap, symOKernel ... (s, M) (t, M') * v (t, M')`!
      have hrhs_M' : ∀ M' : SymMem D cap,
          symOKernel D p3 ν ϑ k ψ_O (s, ⟨M, by simpa [M] using hcap1⟩) (t, M') * v (t, M') =
          (edgeKernelGood D p3 k s t : ℂ) *
            ∑ dep ∈ (L \ L').powerset,
              ∑ ret ∈ (L' \ L).powerset,
                if (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧
                   (M + tokMultiset D z_s dep) - tokMultiset D z_t ret = M'.1 then
                  (((∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
                    ((ϑ : ℝ) ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
                      (M'.1.filter (fun u => u.2 = z_t u.1)).card)) *
                    (∏ p ∈ ret, (((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)) *
                    (∏ p ∈ (L' \ L) \ ret, ν p) : ℝ) : ℂ) *
                    ψ_O s t ret * v (t, M')
                else 0 := by
        intro M'
        unfold symOKernel
        dsimp only
        rw [if_pos hline, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl (fun dep _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun ret _ => ?_)
        dsimp only [L, L', z_s, z_t, M]
        split_ifs <;> ring
      simp_rw [hrhs_M', ← Finset.mul_sum]
      congr 1
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun dep _ => ?_)
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ret _ => ?_)
      let M_new := (M + tokMultiset D z_s dep) - tokMultiset D z_t ret
      by_cases hcond : (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧ M_new.card ≤ cap
      · rw [dif_pos hcond]
        symm
        rw [Finset.sum_eq_single (⟨M_new, hcond.2⟩ : SymMem D cap)]
        · rw [if_pos ⟨hcond.1, rfl⟩]
        · intro M' _ hne
          exact if_neg (fun (h : (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧ M_new = M'.1) =>
            hne (Subtype.ext h.2.symm))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg hcond]
        symm
        exact Finset.sum_eq_zero (fun M' _ =>
          if_neg (fun (h : (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧ M_new = M'.1) =>
            hcond ⟨h.1, h.2 ▸ M'.2⟩))
    · rw [if_neg hline]
      symm
      refine Finset.sum_eq_zero (fun M' _ => ?_)
      unfold symOKernel; dsimp only; rw [if_neg hline, zero_mul]
  · rw [dif_neg hdiff]
    symm
    refine Finset.sum_eq_zero (fun M' _ => ?_)
    have hedge0 : edgeKernelGood D p3 k s t = 0 := by
      unfold edgeKernelGood
      split_ifs with hv
      · by_contra hne
        exact hdiff (card_stateList_sdiff_le_of_edgeKernel_ne_zero D hne)
      · rfl
    unfold symOKernel; dsimp only; rw [hedge0, Complex.ofReal_zero, zero_mul]; split_ifs <;> simp

/-! ### 4C: Chain-Phase Factorization & Exact Fourier Matrix-Element Bridge -/

/-- Recursive block-phase product along a concrete `ChainHist` for a walk `γ`. -/
def chainPhase {R cap M : ℕ} (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    (γ : Fin (2 * R + 1) → D.State) :
    (rem : ℕ) → rem ≤ 2 * R →
      ChainHist (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)) cap rem → ℂ
  | 0, _, ChainHist.last g =>
      gFactor D eP f ξ (Fin.last (2 * R)) g.len g.appVec
  | r + 1, hr, ChainHist.step g o rest =>
      let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
      let j' : Fin (2 * R + 1) := ⟨2 * R - r, by omega⟩
      let k : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
      gFactor D eP f ξ j g.len g.appVec *
        oFactor D eP f ξ k (γ j) (γ j') (o.tret.image (fun x => x.2.1)) *
        chainPhase eP f ξ γ r (by omega) rest

/-- Suffix slots `u ≥ base` in `touched f`. -/
def touchedFrom {n : ℕ} (f : Parents n) (base : ℕ) : Finset (Fin n) :=
  (touched f).filter (fun u => base ≤ u.1)

private lemma stepTaggedO_active_lt_aux {R cap : ℕ} (k : Fin (2 * R))
    (L L' : Finset D.PrimeElt) (hdiff : (L' \ L).card ≤ K)
    (z_j : (p : D.PrimeElt) → Option (ZMod p.1))
    (st1 : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
    (o : OChoice (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
    (u : Fin (reflectedSlotCount K J R cap))
    (hu_lt : u.1 < oSlotBase (K * (J + 1)) K cap k.1)
    (hu : u ∈ (stepTaggedO (K * (J + 1)) K (2 * R) cap k L L' hdiff z_j st1 o).active) :
    u ∈ st1.active := by
  rcases Finset.mem_union.mp hu with h1 | h2
  · exact h1
  · exfalso
    rcases Finset.mem_biUnion.mp h2 with ⟨p, _, hps⟩
    have hps' : oFreshSlotOf (K * (J + 1)) K (2 * R) cap k L L' hdiff p = some u :=
      Option.mem_toFinset.mp hps
    unfold oFreshSlotOf at hps'
    split_ifs at hps' with hp'
    have hv' : oSlotBase (K * (J + 1)) K cap k.1 + rankIn (L' \ L) p = u.1 :=
      congrArg Fin.val (Option.some.inj hps')
    omega

private lemma evalChain_active_lt_aux {R cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (lists : Fin (2 * R + 1) → Finset D.PrimeElt)
    (hstep : ∀ k : Fin (2 * R), (lists k.succ \ lists k.castSucc).card ≤ K)
    (z : (p : D.PrimeElt) → Fin (2 * R + 1) → Option (ZMod p.1)) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R)
      (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
      (h : ChainHist (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)) cap rem)
      (u : Fin (reflectedSlotCount K J R cap)),
      u.1 < gSlotBase (K * (J + 1)) K cap (2 * R - rem) →
      u ∈ (evalChain (K * (J + 1)) K (2 * R) cap lists hstep z (D.eta' R) D.V_primeUnit ν ϑ hr st h).1.active →
      u ∈ st.active := by
  intro rem
  induction rem with
  | zero =>
    intro hr st h u hu_lt hu
    cases h with
    | last g =>
      dsimp only [evalChain] at hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact h1
      · exfalso
        rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
        have hv' : gSlotBase (K * (J + 1)) K cap (2 * R) + i.1 = u.1 := congrArg Fin.val hi
        rw [Nat.sub_zero] at hu_lt
        omega
  | succ r ih =>
    intro hr st h u hu_lt hu
    cases h with
    | step g o rest =>
      let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
      let k : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
      have hlt_next : u.1 < gSlotBase (K * (J + 1)) K cap (2 * R - r) := by
        have h1 : gSlotBase (K * (J + 1)) K cap (2 * R - (r + 1)) ≤
            gSlotBase (K * (J + 1)) K cap (2 * R - r) := by
          unfold gSlotBase
          have hsub : 2 * R - (r + 1) ≤ 2 * R - r := by omega
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hsub) _
        omega
      have hu2 := ih (by omega) _ rest u hlt_next hu
      have hlt_o : u.1 < oSlotBase (K * (J + 1)) K cap k.1 := by
        change u.1 < gSlotBase (K * (J + 1)) K cap k.1 + cap
        dsimp [k]; omega
      have hu1 := stepTaggedO_active_lt_aux D k _ _ _ _ _ o u hlt_o hu2
      rcases Finset.mem_union.mp hu1 with h1 | h2
      · exact h1
      · exfalso
        rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
        have hv' : gSlotBase (K * (J + 1)) K cap j.1 + i.1 = u.1 := congrArg Fin.val hi
        dsimp [j] at hv'; omega

/-- Exact block-phase factorization along any `ChainHist`:
for every `rem ≤ 2 * R`, every `st` with active slots `< gSlotBase (2*R - rem)`, and every `h`,
the suffix activity indicator and slot-phase product on `touchedFrom f (gSlotBase (2*R - rem))`
equals `chainPhase eP f ξ γ rem hr h`! -/
theorem evalChain_touchedFrom_phase_eq {R cap M : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    (γ : Fin (2 * R + 1) → D.State)
    (hstep : ∀ k : Fin (2 * R), (D.walkLists γ k.succ \ D.walkLists γ k.castSucc).card ≤ K) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R)
      (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)))
      (h : ChainHist (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)) cap rem),
      (∀ u ∈ st.active, u.1 < gSlotBase (K * (J + 1)) K cap (2 * R - rem)) →
      let res := evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ) hstep
        (fun p j => projLineOf p.1 (D.walkZ γ j)) (D.eta' R) D.V_primeUnit ν ϑ hr st h
      (if touchedFrom f (gSlotBase (K * (J + 1)) K cap (2 * R - rem)) ⊆ res.1.active then
        ∏ u ∈ touchedFrom f (gSlotBase (K * (J + 1)) K cap (2 * R - rem)),
          slotPhase eP f ξ u (res.1.val u)
       else 0) =
      chainPhase D eP f ξ γ rem hr h := by
  let N₀ := K * (J + 1); let m := 2 * R
  intro rem
  induction rem with
  | zero =>
    intro hr st h hbound
    cases h with
    | last g =>
      dsimp only [evalChain, chainPhase, gFactor]
      have hm0 : m - 0 = m := Nat.sub_zero m
      let j := Fin.last m
      let st1 := stepTaggedG N₀ K m cap j (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ j)) st g
      have htf_eq : touchedFrom f (gSlotBase N₀ K cap (m - 0)) =
          (gTouchedIdx (K := K) (J := J) f j).image (gAppendSlot N₀ K m cap j) := by
        ext u
        constructor
        · intro hu
          rcases Finset.mem_filter.mp hu with ⟨hu_t, hge⟩
          rw [hm0] at hge
          have hlt : u.1 < gSlotBase N₀ K cap m + cap := by
            have hu2 := u.2
            unfold reflectedSlotCount slotCount at hu2
            unfold gSlotBase
            have hlin : N₀ + (m + 1) * cap + m * K = N₀ + m * (cap + K) + cap := by ring
            dsimp only [N₀, m] at hu2 hlin ⊢
            omega
          let idx : Fin cap := ⟨u.1 - gSlotBase N₀ K cap m, by omega⟩
          have heq : gAppendSlot N₀ K m cap j idx = u := Fin.ext (by dsimp [gAppendSlot, j, idx]; omega)
          exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hu_t⟩, heq⟩
        · intro hu
          rcases Finset.mem_image.mp hu with ⟨idx, hi, rfl⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, by rw [hm0]; exact Nat.le_add_right _ _⟩
      rw [htf_eq]
      have hsub_iff :
          ((gTouchedIdx (K := K) (J := J) f j).image (gAppendSlot N₀ K m cap j) ⊆ st1.active) ↔
          (∀ i ∈ gTouchedIdx (K := K) (J := J) f j, i.1 < g.len.1) := by
        constructor
        · intro hsub i hi
          have hmem := hsub (Finset.mem_image_of_mem _ hi)
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exfalso
            have hbd := hbound _ h1
            rw [hm0] at hbd
            change gSlotBase N₀ K cap m + i.1 < gSlotBase N₀ K cap m at hbd
            omega
          · rcases Finset.mem_image.mp h2 with ⟨idx, _, hidx⟩
            have hv' : idx.1 = i.1 :=
              congrArg Fin.val (gAppendSlot_injective N₀ K m cap j hidx)
            exact hv' ▸ idx.2
        · intro hlen u hu
          rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i.1, hlen i hi⟩, Finset.mem_univ _, ?_⟩)
          rfl
      change (if (gTouchedIdx (K := K) (J := J) f j).image (gAppendSlot N₀ K m cap j) ⊆ st1.active then
        ∏ u ∈ (gTouchedIdx (K := K) (J := J) f j).image (gAppendSlot N₀ K m cap j),
          slotPhase eP f ξ u (st1.val u) else 0) = _
      by_cases hlen : ∀ i ∈ gTouchedIdx (K := K) (J := J) f j, i.1 < g.len.1
      · rw [dif_pos hlen, if_pos (hsub_iff.mpr hlen)]
        rw [Finset.prod_image (fun _ _ _ _ h => gAppendSlot_injective N₀ K m cap j h),
            ← Finset.prod_attach (gTouchedIdx (K := K) (J := J) f j)]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hval := stepTaggedG_val_new (N₀ := N₀) (N_step := K) (m := m) (cap := cap)
          j (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ j)) st g ⟨i.1.1, hlen i.1 i.2⟩
        have hslot : gAppendSlot N₀ K m cap j ⟨i.1.1, lt_of_lt_of_le (hlen i.1 i.2) (Nat.le_of_lt_succ g.len.2)⟩ =
            gAppendSlot N₀ K m cap j i.1 := rfl
        rw [hslot] at hval
        exact congrArg (slotPhase eP f ξ _) hval
      · rw [dif_neg hlen, if_neg (mt hsub_iff.mp hlen)]
  | succ r ih =>
    intro hr st h hbound
    cases h with
    | step g o rest =>
      let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
      let j' : Fin (m + 1) := ⟨m - r, by omega⟩
      let k : Fin m := ⟨m - (r + 1), by omega⟩
      have hk1 : k.castSucc = j := Fin.ext rfl
      have hk2 : k.succ = j' := Fin.ext (by dsimp [k, j']; omega)
      have hdiff : (D.walkLists γ j' \ D.walkLists γ j).card ≤ K := by rw [← hk1, ← hk2]; exact hstep k
      let st1 := stepTaggedG N₀ K m cap j (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ j)) st g
      let st2 := stepTaggedO N₀ K m cap k (D.walkLists γ j) (D.walkLists γ j') hdiff
        (fun p => projLineOf p.1 (D.walkZ γ j)) st1 o
      let res := evalChain N₀ K m cap (D.walkLists γ) hstep
        (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ (by omega) st2 rest
      have hbd1 : ∀ u ∈ st1.active, u.1 < oSlotBase N₀ K cap k.1 := by
        intro u hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · have := hbound u h1
          change u.1 < gSlotBase N₀ K cap k.1 + cap
          dsimp only [N₀, m, k] at *; omega
        · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
          change gSlotBase N₀ K cap j.1 + i.1 < gSlotBase N₀ K cap k.1 + cap
          have hi : i.1 < cap := lt_of_lt_of_le i.2 (Nat.le_of_lt_succ g.len.2)
          dsimp [j, k]; omega
      have hbd2 : ∀ u ∈ st2.active, u.1 < gSlotBase N₀ K cap (m - r) := by
        have hmr : m - r = k.1 + 1 := by dsimp [k]; omega
        rw [hmr, ← oSlotBase_add_step]
        intro u hu
        rcases Finset.mem_union.mp hu with h1 | h2
        · have := hbd1 u h1; omega
        · rcases Finset.mem_biUnion.mp h2 with ⟨p, _, hps⟩
          rw [Option.mem_toFinset] at hps
          unfold oFreshSlotOf at hps
          split_ifs at hps with hp' <;> [skip; contradiction]
          have hv' : oSlotBase N₀ K cap k.1 + rankIn (D.walkLists γ j' \ D.walkLists γ j) p = u.1 :=
            congrArg Fin.val (Option.some.inj hps)
          have hr' : rankIn (D.walkLists γ j' \ D.walkLists γ j) p < K :=
            lt_of_lt_of_le (rankIn_lt hp') hdiff
          omega
      have hmon := evalChain_monotone (D.walkLists γ) hstep
        (fun p i => projLineOf p.1 (D.walkZ γ i)) (D.eta' R) D.V_primeUnit ν ϑ r (by omega) st2 rest hbd2
      have hact_lt2 : ∀ u : Fin (reflectedSlotCount K J R cap),
          u.1 < gSlotBase N₀ K cap (m - r) → u ∈ res.1.active → u ∈ st2.active :=
        fun u hu hmem => evalChain_active_lt_aux D ν ϑ (D.walkLists γ) hstep _ r (by omega) st2 rest u hu hmem
      have hact_lt1 : ∀ u : Fin (reflectedSlotCount K J R cap),
          u.1 < oSlotBase N₀ K cap k.1 → u ∈ st2.active → u ∈ st1.active :=
        fun u hu hmem => stepTaggedO_active_lt_aux D k (D.walkLists γ j) (D.walkLists γ j') hdiff
          (fun p => projLineOf p.1 (D.walkZ γ j)) st1 o u hu hmem
      let gSet := (gTouchedIdx (K := K) (J := J) f j).image (gAppendSlot N₀ K m cap j)
      let oSet := (oTouchedIdx (K := K) (J := J) f k).image (oFreshSlot N₀ K m cap k)
      let rSet := touchedFrom f (gSlotBase N₀ K cap (m - r))
      have hmr_eq : gSlotBase N₀ K cap (m - r) = oSlotBase N₀ K cap k.1 + K := by
        have h1 : m - r = k.1 + 1 := by dsimp [k]; omega
        rw [h1, ← oSlotBase_add_step]
      have ho_eq : oSlotBase N₀ K cap k.1 = gSlotBase N₀ K cap j.1 + cap := rfl
      have hpart : touchedFrom f (gSlotBase N₀ K cap (m - (r + 1))) = (gSet ∪ oSet) ∪ rSet := by
        ext u
        constructor
        · intro hu
          rcases Finset.mem_filter.mp hu with ⟨hu_t, hge⟩
          by_cases hlt_o : u.1 < oSlotBase N₀ K cap k.1
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
            let idx : Fin cap := ⟨u.1 - gSlotBase N₀ K cap j.1, by dsimp [j] at *; omega⟩
            have heq : gAppendSlot N₀ K m cap j idx = u := Fin.ext (by dsimp [gAppendSlot, idx, j]; omega)
            exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hu_t⟩, heq⟩
          · by_cases hlt_g : u.1 < gSlotBase N₀ K cap (m - r)
            · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              let idx : Fin K := ⟨u.1 - oSlotBase N₀ K cap k.1, by omega⟩
              have heq : oFreshSlot N₀ K m cap k idx = u := Fin.ext (by dsimp [oFreshSlot, idx]; omega)
              exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hu_t⟩, heq⟩
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu_t, Nat.le_of_not_lt hlt_g⟩)
        · intro hu
          rcases Finset.mem_union.mp hu with hgo | hr_mem
          · rcases Finset.mem_union.mp hgo with hg_mem | ho_mem
            · rcases Finset.mem_image.mp hg_mem with ⟨idx, hi, rfl⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, Nat.le_add_right _ _⟩
            · rcases Finset.mem_image.mp ho_mem with ⟨idx, hi, rfl⟩
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, ?_⟩
              change gSlotBase N₀ K cap (m - (r + 1)) ≤ gSlotBase N₀ K cap j.1 + cap + idx.1
              dsimp [j]; omega
          · rcases Finset.mem_filter.mp hr_mem with ⟨hu_t, hge⟩
            exact Finset.mem_filter.mpr ⟨hu_t, by dsimp [j] at *; omega⟩
      have hdisj_go : Disjoint gSet oSet := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_image.mp hu1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hu2 with ⟨i₂, _, heq⟩
        have hv' : gSlotBase N₀ K cap j.1 + i₁.1 = gSlotBase N₀ K cap j.1 + cap + i₂.1 :=
          congrArg Fin.val heq.symm
        omega
      have hdisj_gor : Disjoint (gSet ∪ oSet) rSet := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have hge : gSlotBase N₀ K cap (m - r) ≤ u.1 := (Finset.mem_filter.mp hu2).2
        rcases Finset.mem_union.mp hu1 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
          change gSlotBase N₀ K cap (m - r) ≤ gSlotBase N₀ K cap j.1 + i₁.1 at hge
          omega
        · rcases Finset.mem_image.mp h2 with ⟨i₂, _, rfl⟩
          change gSlotBase N₀ K cap (m - r) ≤ oSlotBase N₀ K cap k.1 + i₂.1 at hge
          omega
      have hg_eq :
          (if gSet ⊆ res.1.active then ∏ u ∈ gSet, slotPhase eP f ξ u (res.1.val u) else 0) =
            gFactor D eP f ξ j g.len g.appVec := by
        have hiff : gSet ⊆ res.1.active ↔ ∀ i ∈ gTouchedIdx (K := K) (J := J) f j, i.1 < g.len.1 := by
          constructor
          · intro hsub i hi
            let u := gAppendSlot N₀ K m cap j i
            have hu_lt_o : u.1 < oSlotBase N₀ K cap k.1 := by change gSlotBase N₀ K cap j.1 + i.1 < _; omega
            have hu_lt_g : u.1 < gSlotBase N₀ K cap (m - r) := by omega
            have hu1 : u ∈ st1.active := hact_lt1 u hu_lt_o (hact_lt2 u hu_lt_g (hsub (Finset.mem_image_of_mem _ hi)))
            rcases Finset.mem_union.mp hu1 with ha | hb
            · exfalso; have hbd := hbound u ha
              change gSlotBase N₀ K cap j.1 + i.1 < gSlotBase N₀ K cap (m - (r + 1)) at hbd
              dsimp [j] at hbd; omega
            · rcases Finset.mem_image.mp hb with ⟨idx, _, hidx⟩
              have hv' : idx.1 = i.1 := congrArg Fin.val (gAppendSlot_injective N₀ K m cap j hidx)
              exact hv' ▸ idx.2
          · intro hlen u hu
            rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
            have hu1 : gAppendSlot N₀ K m cap j i ∈ st1.active :=
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i.1, hlen i hi⟩, Finset.mem_univ _, rfl⟩)
            exact hmon.1 (Finset.mem_union_left _ hu1)
        unfold gFactor
        by_cases hlen : ∀ i ∈ gTouchedIdx (K := K) (J := J) f j, i.1 < g.len.1
        · rw [if_pos (hiff.mpr hlen), dif_pos hlen]
          dsimp only [gSet]
          rw [Finset.prod_image (fun _ _ _ _ h => gAppendSlot_injective N₀ K m cap j h),
              ← Finset.prod_attach (gTouchedIdx (K := K) (J := J) f j)]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          let u := gAppendSlot N₀ K m cap j i.1
          have hu_lt_o : u.1 < oSlotBase N₀ K cap k.1 := by change gSlotBase N₀ K cap j.1 + i.1.1 < _; omega
          have hu1 : u ∈ st1.active :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i.1.1, hlen i.1 i.2⟩, Finset.mem_univ _, rfl⟩)
          have hval2 : res.1.val u = st2.val u := hmon.2 u (Finset.mem_union_left _ hu1)
          have hval1 : st2.val u = st1.val u := stepTaggedO_val_old _ st1 o hu_lt_o
          have hval0 : st1.val u = g.appVec ⟨i.1.1, hlen i.1 i.2⟩ :=
            stepTaggedG_val_new j _ st g ⟨i.1.1, hlen i.1 i.2⟩
          rw [hval2, hval1, hval0]
        · rw [if_neg (mt hiff.mp hlen), dif_neg hlen]
      have ho_eq_fac :
          (if oSet ⊆ res.1.active then ∏ u ∈ oSet, slotPhase eP f ξ u (res.1.val u) else 0) =
            oFactor D eP f ξ k (γ j) (γ j') (o.tret.image (fun x => x.2.1)) := by
        have hLj : D.walkLists γ j = stateList D (γ j) := walkLists_eq_stateList D γ j
        have hLj' : D.walkLists γ j' = stateList D (γ j') := walkLists_eq_stateList D γ j'
        have hdiff' : (stateList D (γ j') \ stateList D (γ j)).card ≤ K := by rwa [← hLj, ← hLj']
        unfold oFactor
        dsimp only
        rw [dif_pos hdiff']
        let fresh := (D.walkLists γ j' \ D.walkLists γ j) \ o.tret.image (fun x => x.2.1)
        let freshSlots := fresh.biUnion (fun p => (oFreshSlotOf N₀ K m cap k (D.walkLists γ j) (D.walkLists γ j') hdiff p).toFinset)
        have hiff : oSet ⊆ res.1.active ↔ oSet ⊆ freshSlots := by
          constructor
          · intro hsub u hu
            rcases Finset.mem_image.mp hu with ⟨idx, _, rfl⟩
            have hu_lt_g : (oFreshSlot N₀ K m cap k idx).1 < gSlotBase N₀ K cap (m - r) := by
              change oSlotBase N₀ K cap k.1 + idx.1 < _; omega
            have hu2 : oFreshSlot N₀ K m cap k idx ∈ st2.active := hact_lt2 _ hu_lt_g (hsub hu)
            rcases Finset.mem_union.mp hu2 with h1 | h2
            · exfalso; have hbd := hbd1 _ h1
              change oSlotBase N₀ K cap k.1 + idx.1 < oSlotBase N₀ K cap k.1 at hbd; omega
            · exact h2
          · intro hsub u hu
            exact hmon.1 (Finset.mem_union_right _ (hsub hu))
        have hfresh_eq : fresh = (stateList D (γ j') \ stateList D (γ j)) \ o.tret.image (fun x => x.2.1) := by
          simp [fresh, hLj, hLj']
        have hfs_eq : freshSlots =
            ((stateList D (γ j') \ stateList D (γ j)) \ o.tret.image (fun x => x.2.1)).biUnion
              (fun p => (oFreshSlotOf N₀ K m cap k (stateList D (γ j)) (stateList D (γ j')) hdiff' p).toFinset) := by
          simp only [freshSlots, hfresh_eq, hLj, hLj']
        rw [← hfs_eq]
        by_cases hsub : oSet ⊆ freshSlots
        · rw [if_pos (hiff.mpr hsub), if_pos hsub]
          refine Finset.prod_congr rfl (fun u hu => ?_)
          have hu_fs : u ∈ freshSlots := hsub hu
          rcases Finset.mem_biUnion.mp hu_fs with ⟨p, hp, hps⟩
          have hps' : oFreshSlotOf N₀ K m cap k (D.walkLists γ j) (D.walkLists γ j') hdiff p = some u :=
            Option.mem_toFinset.mp hps
          have hval2 : res.1.val u = st2.val u := hmon.2 u (Finset.mem_union_right _ hu_fs)
          have hval1 : st2.val u = p := stepTaggedO_val_fresh _ st1 o hp hps'
          have hex : ∃ q ∈ (stateList D (γ j') \ stateList D (γ j)) \ o.tret.image (fun x => x.2.1),
              oFreshSlotOf N₀ K m cap k (stateList D (γ j)) (stateList D (γ j')) hdiff' q = some u := by
            refine ⟨p, hfresh_eq ▸ hp, ?_⟩
            simpa only [hLj, hLj'] using hps'
          rw [dif_pos hex, hval2, hval1]
          have hcho := Classical.choose_spec hex
          have hcho_eq : Classical.choose hex = p :=
            oFreshSlotOf_inj hcho.2 (by simpa only [hLj, hLj'] using hps')
          rw [hcho_eq]
        · rw [if_neg (mt hiff.mp hsub), if_neg hsub]
      have hih :
          (if rSet ⊆ res.1.active then ∏ u ∈ rSet, slotPhase eP f ξ u (res.1.val u) else 0) =
            chainPhase D eP f ξ γ r (by omega) rest := ih (by omega) st2 rest hbd2
      dsimp only [evalChain, chainPhase]
      change (if touchedFrom f (gSlotBase N₀ K cap (m - (r + 1))) ⊆ res.1.active then
        ∏ u ∈ touchedFrom f (gSlotBase N₀ K cap (m - (r + 1))), slotPhase eP f ξ u (res.1.val u) else 0) =
        gFactor D eP f ξ j g.len g.appVec *
          oFactor D eP f ξ k (γ j) (γ j') (o.tret.image (fun x => x.2.1)) *
          chainPhase D eP f ξ γ r (by omega) rest
      rw [hpart, ← hg_eq, ← ho_eq_fac, ← hih]
      have hiff_all : (gSet ∪ oSet) ∪ rSet ⊆ res.1.active ↔
          gSet ⊆ res.1.active ∧ oSet ⊆ res.1.active ∧ rSet ⊆ res.1.active := by
        rw [Finset.union_subset_iff, Finset.union_subset_iff, and_assoc]
        rfl
      split_ifs with h1 h2 h3 h4
      · have h1' := Finset.prod_union (f := fun u : Fin (reflectedSlotCount K J R cap) => slotPhase eP f ξ u (res.1.val u)) hdisj_gor
        have h2' := Finset.prod_union (f := fun u : Fin (reflectedSlotCount K J R cap) => slotPhase eP f ξ u (res.1.val u)) hdisj_go
        exact h1'.trans (congrArg (· * _) h2')
      all_goals
        first
        | (simp only [mul_zero, zero_mul]; done)
        | (exfalso; exact h1 (hiff_all.mpr ⟨by assumption, by assumption, by assumption⟩))
        | (exfalso; rcases hiff_all.mp h1 with ⟨_, _, _⟩; contradiction)

/-- Full-trace phase factorization starting from `initState`:
`if touched f ⊆ traceActive h then ∏ u, slotPhase u (traceVal h u) else 0 = initFactor (γ 0) * chainPhase (2*R) h`! -/
lemma trace_phase_eq_init_mul_chainPhase {R cap M : ℕ} (p₀ : D.PrimeElt)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    (γ : Fin (2 * R + 1) → D.State)
    (hstep : ∀ k : Fin (2 * R), (D.walkLists γ k.succ \ D.walkLists γ k.castSucc).card ≤ K)
    (h : ChainHist (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)) cap (2 * R)) :
    let act := traceActive (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ) (card_walkLists_zero_le D γ)
      hstep (fun p j => projLineOf p.1 (D.walkZ γ j)) (D.eta' R) D.V_primeUnit ν ϑ h
    let val := traceVal (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ) (card_walkLists_zero_le D γ)
      hstep (fun p j => projLineOf p.1 (D.walkZ γ j)) (D.eta' R) D.V_primeUnit ν ϑ h
    (if touched f ⊆ act then ∏ u : Fin (reflectedSlotCount K J R cap), slotPhase eP f ξ u (val u) else 0) =
      initFactor D p₀ eP f ξ (γ 0) * chainPhase D eP f ξ γ (2 * R) le_rfl h := by
  classical
  let N₀ := K * (J + 1); let m := 2 * R
  let st₀ := initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
    N₀ K m cap p₀ (D.walkLists γ 0) (card_walkLists_zero_le D γ)
  let res := evalChain N₀ K m cap (D.walkLists γ) hstep
    (fun p j => projLineOf p.1 (D.walkZ γ j)) (D.eta' R) D.V_primeUnit ν ϑ le_rfl st₀ h
  have hv₀ := initState_valid (Line := fun p : D.PrimeElt => Option (ZMod p.1))
    (N₀ := N₀) (N_step := K) (m := m) (cap := cap) p₀ (D.walkLists γ 0) (card_walkLists_zero_le D γ)
  have hbd₀ : ∀ u ∈ st₀.active, u.1 < gSlotBase N₀ K cap (m - m) := by
    simpa only [Nat.sub_self] using hv₀.hbound
  have hmon := evalChain_monotone (D.walkLists γ) hstep
    (fun p j => projLineOf p.1 (D.walkZ γ j)) (D.eta' R) D.V_primeUnit ν ϑ m le_rfl st₀ h hbd₀
  have hchain := evalChain_touchedFrom_phase_eq D ν ϑ eP f ξ γ hstep m le_rfl st₀ h hbd₀
  have hpart : touched f = initTouched (K := K) (J := J) f ∪ touchedFrom f (gSlotBase N₀ K cap (m - m)) := by
    ext u
    simp only [initTouched, touchedFrom, Finset.mem_union, Finset.mem_filter, Nat.sub_self, gSlotBase_zero]
    constructor
    · intro hu
      by_cases hlt : u.1 < K * (J + 1)
      · exact Or.inl ⟨hu, hlt⟩
      · exact Or.inr ⟨hu, Nat.le_of_not_lt hlt⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have hdisj : Disjoint (initTouched (K := K) (J := J) f) (touchedFrom f (gSlotBase N₀ K cap (m - m))) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    have hlt := (Finset.mem_filter.mp h1).2
    have hge := (Finset.mem_filter.mp h2).2
    rw [Nat.sub_self, gSlotBase_zero] at hge
    omega
  have hprod_touch :
      (∏ u : Fin (reflectedSlotCount K J R cap), slotPhase eP f ξ u (res.1.val u)) =
        ∏ u ∈ touched f, slotPhase eP f ξ u (res.1.val u) := by
    rw [← Finset.prod_subset (Finset.subset_univ (touched f))]
    intro u _ hnu
    exact slotPhase_eq_one_of_notMem_touched eP f ξ hnu _
  have hinit_eq :
      (if initTouched (K := K) (J := J) f ⊆ res.1.active then
        ∏ u ∈ initTouched (K := K) (J := J) f, slotPhase eP f ξ u (res.1.val u)
       else 0) = initFactor D p₀ eP f ξ (γ 0) := by
    have hL0 : D.walkLists γ 0 = stateList D (γ 0) := walkLists_eq_stateList D γ 0
    have hst₀_eq : st₀ = initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
        N₀ K m cap p₀ (stateList D (γ 0)) (card_stateList_le D (γ 0)) := by
      simp only [st₀, hL0]
    have hiff : initTouched (K := K) (J := J) f ⊆ res.1.active ↔
        initTouched (K := K) (J := J) f ⊆ st₀.active := by
      constructor
      · intro hsub u hu
        have hlt : u.1 < gSlotBase N₀ K cap (m - m) := by
          rw [Nat.sub_self, gSlotBase_zero]; exact (Finset.mem_filter.mp hu).2
        exact evalChain_active_lt_aux D ν ϑ (D.walkLists γ) hstep _ m le_rfl st₀ h u hlt (hsub hu)
      · exact fun hsub => hsub.trans hmon.1
    unfold initFactor
    rw [← hst₀_eq]
    by_cases hsub : initTouched (K := K) (J := J) f ⊆ st₀.active
    · rw [if_pos (hiff.mpr hsub), if_pos hsub]
      refine Finset.prod_congr rfl (fun u hu => ?_)
      rw [hmon.2 u (hsub hu)]
    · rw [if_neg (mt hiff.mp hsub), if_neg hsub]
  change (if touched f ⊆ res.1.active then
    ∏ u : Fin (reflectedSlotCount K J R cap), slotPhase eP f ξ u (res.1.val u) else 0) = _
  rw [hprod_touch, hpart, ← hinit_eq, ← hchain]
  by_cases h1 : initTouched (K := K) (J := J) f ⊆ res.1.active <;>
    by_cases h2 : touchedFrom f (gSlotBase N₀ K cap (m - m)) ⊆ res.1.active
  · rw [if_pos (Finset.union_subset h1 h2), if_pos h1, if_pos h2, Finset.prod_union hdisj]
  · rw [if_neg (fun h => h2 (Finset.subset_union_right.trans h)), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (Finset.subset_union_left.trans h)), if_neg h1, zero_mul]
  · rw [if_neg (fun h => h1 (Finset.subset_union_left.trans h)), if_neg h1, zero_mul]

open Classical in
/-- Exact vertex-by-vertex factorization of `D.pureGeomWalkWeight R p3 γ` into `edgeKernelGood`
and endpoint `vertexOK` indicators. -/
lemma pureGeomWalkWeight_eq_prod_edgeKernelGood {R : ℕ} (p3 : ℝ × ℝ × ℝ)
    (γ : Fin (2 * R + 1) → D.State) :
    D.pureGeomWalkWeight R p3 γ =
      (if vertexOK D p3 (γ 0) then (1 : ℝ) else 0) *
        (∏ k : Fin (2 * R), edgeKernelGood D p3 k (γ k.castSucc) (γ k.succ)) *
        (if vertexOK D p3 (γ (Fin.last (2 * R))) then (1 : ℝ) else 0) := by
  classical
  have hprod_edge :
      (∏ m : Fin R,
        (D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
         D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩))) =
      ∏ k : Fin (2 * R), edgeKernel D k (γ k.castSucc) (γ k.succ) := by
    -- Pair `k = 2*m` and `k = 2*m + 1` via `Fin R × Fin 2 ≃ Fin (2 * R)`!
    let e : (Fin R × Fin 2) ≃ Fin (2 * R) :=
      { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun k => (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨m, b⟩ => by
          ext <;> dsimp <;> omega
        right_inv := fun k => by
          ext; dsimp; omega }
    rw [← Fintype.prod_equiv e (fun p => edgeKernel D (e p) (γ (e p).castSucc) (γ (e p).succ))
      (fun k => edgeKernel D k (γ k.castSucc) (γ k.succ)) (fun _ => rfl)]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun m _ => ?_)
    rw [Fin.prod_univ_two]
    have h0 : (e (m, 0)).1 % 2 = 0 := by dsimp [e]; omega
    have h1 : ¬ ((e (m, 1)).1 % 2 = 0) := by dsimp [e]; omega
    unfold edgeKernel
    rw [if_pos h0, if_neg h1]
    rfl
  unfold DyadOperatorData.pureGeomWalkWeight
  rw [hprod_edge]
  by_cases hG : D.walkG γ p3
  · have hall := (walkG_iff_forall_vertexOK D p3 γ).mp hG
    rw [if_pos hG, mul_one, if_pos (hall 0), if_pos (hall (Fin.last (2 * R))), one_mul, mul_one]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    unfold edgeKernelGood
    rw [if_pos ⟨hall k.castSucc, hall k.succ⟩]
  · rw [if_neg hG, mul_zero]
    have hex : ∃ j : Fin (2 * R + 1), ¬ vertexOK D p3 (γ j) := by
      by_contra hall; push Not at hall
      exact hG ((walkG_iff_forall_vertexOK D p3 γ).mpr hall)
    rcases hex with ⟨j, hj⟩
    by_cases hj0 : j.1 = 0
    · have hjeq : j = 0 := Fin.ext hj0
      rw [if_neg (hjeq ▸ hj), zero_mul, zero_mul]
    · by_cases hjl : j.1 = 2 * R
      · have hjeq : j = Fin.last (2 * R) := Fin.ext hjl
        have hlast : ¬ vertexOK D p3 (γ (Fin.last (2 * R))) := hjeq ▸ hj
        rw [if_neg hlast, mul_zero]
      · have hjlt : j.1 < 2 * R := by omega
        let k : Fin (2 * R) := ⟨j.1, hjlt⟩
        have hkc : k.castSucc = j := Fin.ext rfl
        have hprod0 : (∏ k' : Fin (2 * R), edgeKernelGood D p3 k' (γ k'.castSucc) (γ k'.succ)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          unfold edgeKernelGood
          rw [if_neg (fun h => hj (hkc ▸ h.1))]
        rw [hprod0, mul_zero, zero_mul]

/-- Right endpoint vector `bEnd (s, M) = 1_{s ∈ rootFiber ∧ M = 0 ∧ vertexOK s}` on `SymState D cap`. -/
def bEnd (p3 : ℝ × ℝ × ℝ) (cap : ℕ) (x : SymState D cap) : ℂ := by
  classical
  exact if x.1 ∈ D.rootFiber ∧ x.2.1 = 0 ∧ vertexOK D p3 x.1 then 1 else 0

/-- Left endpoint vector `bInit (s, M) = conj(initFactor f ξ s) * bEnd (s, M)` on `SymState D cap`. -/
def bInit {R cap M : ℕ} (p3 : ℝ × ℝ × ℝ) (p₀ : D.PrimeElt) (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    (x : SymState D cap) : ℂ := by
  classical
  exact if x.1 ∈ D.rootFiber ∧ x.2.1 = 0 ∧ vertexOK D p3 x.1 then
    starRingEnd ℂ (initFactor D p₀ eP f ξ x.1)
  else 0

lemma wNorm_bInit_le_wNorm_bEnd {R cap M : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ)
    (hν : ∀ p, 0 < ν p) (p₀ : D.PrimeElt) (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M) :
    wNorm (muSym D ν) (bInit D p3 p₀ eP f ξ) ≤ wNorm (muSym D ν) (bEnd D p3 cap) := by
  classical
  refine Real.sqrt_le_sqrt ?_
  unfold wNormSq
  refine Finset.sum_le_sum (fun x _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (muSym_pos D ν hν x))
  unfold bInit bEnd
  split_ifs
  · rw [RCLike.norm_conj, norm_one, one_pow]
    have h1 := norm_initFactor_le_one D p₀ eP f ξ x.1
    nlinarith [norm_nonneg (initFactor D p₀ eP f ξ x.1)]
  · rfl

lemma wNormSq_bEnd_le_rootFiber_sum (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ)
    (hν : ∀ p, 0 < ν p) (cap : ℕ) :
    wNormSq (muSym D ν) (bEnd D p3 cap) ≤ ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p := by
  classical
  unfold wNormSq
  rw [Fintype.sum_prod_type]
  have hterm : ∀ s : D.State,
      (∑ M : SymMem D cap, ‖bEnd D p3 cap (s, M)‖ ^ 2 * muSym D ν (s, M)) ≤
        if s ∈ D.rootFiber then ∏ p ∈ stateList D s, ν p else 0 := by
    intro s
    rw [Finset.sum_eq_single (⟨0, Nat.zero_le cap⟩ : SymMem D cap)]
    · unfold bEnd muSym
      dsimp only
      rw [muMem_zero, mul_one, muState_eq_prod_nu D ν hν]
      by_cases hs : s ∈ D.rootFiber
      · rw [if_pos hs]
        by_cases hv : vertexOK D p3 s
        · rw [if_pos ⟨hs, rfl, hv⟩, norm_one, one_pow, one_mul]
        · rw [if_neg (fun h => hv h.2.2), norm_zero, zero_pow (by norm_num), zero_mul]
          exact Finset.prod_nonneg (fun p _ => le_of_lt (hν p))
      · rw [if_neg hs, if_neg (fun h => hs h.1), norm_zero, zero_pow (by norm_num), zero_mul]
    · intro M _ hne
      have hM0 : M.1 ≠ 0 := fun h => hne (Subtype.ext h)
      unfold bEnd; rw [if_neg (fun h => hM0 h.2.1), norm_zero, zero_pow (by norm_num), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine (Finset.sum_le_sum (fun s _ => hterm s)).trans (le_of_eq ?_)
  simp [Finset.sum_ite_mem]

/-- Operator list `[G_0, O_0, G_1, O_1, …, O_{2R-1}, G_{2R}]` for fixed `(f, ξ)` on `SymState D cap`. -/
def symChainOps {R cap M : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M) :
    (rem : ℕ) → rem ≤ 2 * R → List ((SymState D cap → ℂ) → (SymState D cap → ℂ))
  | 0, _ =>
      [kernelOp (symGKernel D ν ϑ (Fin.last (2 * R)) (gFactor D eP f ξ (Fin.last (2 * R))))]
  | r + 1, hr =>
      let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
      let k : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
      kernelOp (symGKernel D ν ϑ j (gFactor D eP f ξ j)) ::
      kernelOp (symOKernel D p3 ν ϑ k (oFactor D eP f ξ k)) ::
      symChainOps p3 ν ϑ eP f ξ r (by omega)

/-- Recursive tagged suffix Fourier sum starting at time `2*R - rem`, state `(s, st)`. -/
def taggedSuffixFourier {R cap M : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M) :
    (rem : ℕ) → rem ≤ 2 * R → D.State →
      TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)) → ℂ
  | 0, _, s, st => by
      classical
      exact if s ∈ D.rootFiber ∧ vertexOK D p3 s then
        let j := Fin.last (2 * R)
        ∑ g ∈ validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st,
          let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
          if st1.tmem = ∅ then
            ((gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g : ℝ) : ℂ) *
              gFactor D eP f ξ j g.len g.appVec
          else 0
      else 0
  | r + 1, hr, s, st =>
      let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
      let k : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
      ∑ g ∈ validGChoices (K * (J + 1)) K (2 * R) cap j (stateLine D s) st,
        let st1 := stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
        ((gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g : ℝ) : ℂ) *
          gFactor D eP f ξ j g.len g.appVec *
          ∑ t : D.State,
            if hdiff : (stateList D t \ stateList D s).card ≤ K then
              if ∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p then
                (edgeKernelGood D p3 k s t : ℂ) *
                  ∑ o ∈ validOChoices (K * (J + 1)) K (2 * R) cap k
                      (stateList D s) (stateList D t) hdiff (stateLine D s) (stateLine D t) st1,
                    let st2 := stepTaggedO (K * (J + 1)) K (2 * R) cap k
                      (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o
                    ((oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                        D.V_primeUnit ν ϑ st1 o : ℝ) : ℂ) *
                      oFactor D eP f ξ k s t (o.tret.image (fun x => x.2.1)) *
                      taggedSuffixFourier p3 ν ϑ eP f ξ r (by omega) t st2
              else 0
            else 0

/-- **Exact Multiset-Quotient Induction Theorem:**
`taggedSuffixFourier` at any valid tagged state `(s, st)` equals the operator chain
`(symChainOps rem).foldr (· ·) bEnd` evaluated at `(s, st.tmem.val.map Prod.snd)`! -/
theorem taggedSuffixFourier_eq_symChainOps {R cap M : ℕ} (p3 : ℝ × ℝ × ℝ)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R) (s : D.State)
      (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1))),
      ValidState (gSlotBase (K * (J + 1)) K cap (2 * R - rem)) (stateList D s) st →
      (hcap : st.tmem.card ≤ cap) →
      taggedSuffixFourier D p3 ν ϑ eP f ξ rem hr s st =
        ((symChainOps D p3 ν ϑ eP f ξ rem hr).foldr (fun A acc => A acc) (bEnd D p3 cap))
          (s, ⟨st.tmem.val.map Prod.snd, by simpa using hcap⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro hr s st hv hcap
    dsimp only [taggedSuffixFourier, symChainOps, List.foldr_cons, List.foldr_nil]
    have hv' : ValidState (gSlotBase (K * (J + 1)) K cap (Fin.last (2 * R)).1) (stateList D s) st := by
      simpa only [Nat.sub_zero, Fin.val_last] using hv
    rw [← stepG_sym_quotient D ν ϑ (Fin.last (2 * R)) s _ st hv' hcap (bEnd D p3 cap)]
    classical
    by_cases hs : s ∈ D.rootFiber ∧ vertexOK D p3 s
    · rw [if_pos hs]
      refine Finset.sum_congr rfl (fun g hg => ?_)
      have hcap1 : (stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g).tmem.card ≤ cap :=
        (Finset.mem_filter.mp hg).2
      dsimp only
      rw [dif_pos hcap1]
      unfold bEnd
      dsimp only
      by_cases hemp : (stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g).tmem = ∅
      · have hm0 : (stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g).tmem.val.map Prod.snd = 0 := by
          simp [hemp]
        rw [if_pos hemp, if_pos ⟨hs.1, hm0, hs.2⟩, mul_one]
      · have hm0 : ¬ ((stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g).tmem.val.map Prod.snd = 0) := by
          intro h0; apply hemp
          have hc : (stepTaggedG (K * (J + 1)) K (2 * R) cap (Fin.last (2 * R)) (stateLine D s) st g).tmem.card = 0 := by
            have := congrArg Multiset.card h0; simpa using this
          exact Finset.card_eq_zero.mp hc
        rw [if_neg hemp, if_neg (fun h => hm0 h.2.1), mul_zero]
    · rw [if_neg hs]
      symm
      refine Finset.sum_eq_zero (fun g _ => ?_)
      unfold bEnd
      dsimp only
      split_ifs with h1 h2
      · exact absurd ⟨h2.1, h2.2.2⟩ hs
      · rw [mul_zero]
      · rw [mul_zero]
  | succ r ih =>
    intro hr s st hv hcap
    dsimp only [taggedSuffixFourier, symChainOps, List.foldr_cons]
    let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
    let k : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
    let v_next := (symChainOps D p3 ν ϑ eP f ξ r (by omega)).foldr (fun A acc => A acc) (bEnd D p3 cap)
    let v_O := kernelOp (symOKernel D p3 ν ϑ k (oFactor D eP f ξ k)) v_next
    rw [← stepG_sym_quotient D ν ϑ j s _ st hv hcap v_O]
    refine Finset.sum_congr rfl (fun g hg => ?_)
    have hcap1 : (stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g).tmem.card ≤ cap :=
      (Finset.mem_filter.mp hg).2
    dsimp only
    rw [dif_pos hcap1]
    congr 1
    let st1 : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1)) :=
      stepTaggedG (K * (J + 1)) K (2 * R) cap j (stateLine D s) st g
    have hv1 : ValidState (oSlotBase (K * (J + 1)) K cap k.1) (stateList D s) st1 :=
      stepTaggedG_valid (j := j) (stateLine D s) hv g
    refine Eq.trans ?_ (stepO_sym_quotient D p3 ν ϑ k s (oFactor D eP f ξ k) st1 hv1 hcap1 v_next)
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases hdiff : (stateList D t \ stateList D s).card ≤ K
    · rw [dif_pos hdiff, dif_pos hdiff]
      by_cases hline : ∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p
      · rw [if_pos hline, if_pos hline]
        congr 1
        refine Finset.sum_congr rfl (fun o ho => ?_)
        have hcap2 : (stepTaggedO (K * (J + 1)) K (2 * R) cap k (stateList D s) (stateList D t)
            hdiff (stateLine D s) st1 o).tmem.card ≤ cap := (Finset.mem_filter.mp ho).2
        dsimp only
        rw [dif_pos hcap2]
        congr 1
        classical
        have ho_mem := (Finset.mem_filter.mp ho).1
        rcases Finset.mem_biUnion.mp ho_mem with ⟨dep, hdep, ho_img⟩
        rcases Finset.mem_image.mp ho_img with ⟨tret, htret, rfl⟩
        have hv2' := stepTaggedO_valid (j := k) (hdiff := hdiff) (stateLine D s) (stateLine D t)
          hv1 ⟨dep, tret⟩ (Finset.mem_powerset.mp hdep) htret
        have hmr : k.1 + 1 = 2 * R - r := by dsimp [k]; omega
        have hv2 : ValidState (gSlotBase (K * (J + 1)) K cap (2 * R - r)) (stateList D t)
            (stepTaggedO (K * (J + 1)) K (2 * R) cap k (stateList D s) (stateList D t) hdiff (stateLine D s) st1 ⟨dep, tret⟩) := by
          rwa [← hmr]
        exact ih (by omega) t _ hv2 hcap2
      · rw [if_neg hline, if_neg hline]
    · rw [dif_neg hdiff, dif_neg hdiff]

/-- Extend a suffix walk `δ : Fin (rem + 1) → D.State` starting at `s` to a full walk `Fin (2 * R + 1) → D.State`. -/
private def extendSuffWalk {R rem : ℕ} (hr : rem ≤ 2 * R) (s : D.State)
    (δ : Fin (rem + 1) → D.State) : Fin (2 * R + 1) → D.State :=
  fun j => if h : 2 * R - rem ≤ j.1 then δ ⟨j.1 - (2 * R - rem), by omega⟩ else s

private lemma extendSuffWalk_step_le {R rem : ℕ} (hr : rem ≤ 2 * R) (s : D.State)
    (δ : Fin (rem + 1) → D.State) (h0 : δ 0 = s)
    (hstep : ∀ i : Fin rem, (stateList D (δ i.succ) \ stateList D (δ i.castSucc)).card ≤ K)
    (k : Fin (2 * R)) :
    (D.walkLists (extendSuffWalk D hr s δ) k.succ \
      D.walkLists (extendSuffWalk D hr s δ) k.castSucc).card ≤ K := by
  rw [walkLists_eq_stateList, walkLists_eq_stateList]
  by_cases hk : 2 * R - rem ≤ k.1
  · have hk2 : 2 * R - rem ≤ k.1 + 1 := by omega
    have h1 : extendSuffWalk D hr s δ k.castSucc = δ ⟨k.1 - (2 * R - rem), by omega⟩ := by
      unfold extendSuffWalk; exact dif_pos hk
    have h2 : extendSuffWalk D hr s δ k.succ = δ ⟨k.1 - (2 * R - rem) + 1, by omega⟩ := by
      unfold extendSuffWalk
      change (if h : 2 * R - rem ≤ k.1 + 1 then δ ⟨k.1 + 1 - (2 * R - rem), by omega⟩ else s) = _
      rw [dif_pos hk2]
      congr 1; exact Fin.ext (by dsimp; omega)
    rw [h1, h2]
    exact hstep ⟨k.1 - (2 * R - rem), by omega⟩
  · have h1 : extendSuffWalk D hr s δ k.castSucc = s := by
      unfold extendSuffWalk; exact dif_neg hk
    by_cases hk2 : 2 * R - rem ≤ k.1 + 1
    · have h2 : extendSuffWalk D hr s δ k.succ = s := by
        unfold extendSuffWalk
        change (if h : 2 * R - rem ≤ k.1 + 1 then δ ⟨k.1 + 1 - (2 * R - rem), by omega⟩ else s) = s
        rw [dif_pos hk2]
        have hz : (⟨k.1 + 1 - (2 * R - rem), by omega⟩ : Fin (rem + 1)) = 0 := Fin.ext (by dsimp; omega)
        rw [hz]; exact h0
      rw [h1, h2, Finset.sdiff_self, Finset.card_empty]; exact Nat.zero_le _
    · have h2 : extendSuffWalk D hr s δ k.succ = s := by
        unfold extendSuffWalk
        change (if h : 2 * R - rem ≤ k.1 + 1 then δ ⟨k.1 + 1 - (2 * R - rem), by omega⟩ else s) = s
        exact dif_neg hk2
      rw [h1, h2, Finset.sdiff_self, Finset.card_empty]; exact Nat.zero_le _

/-- Suffix congruence for `chainHistories`, `evalChain`, and `chainPhase`. -/
private lemma chain_congr_suffix {R cap M : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    (γ₁ γ₂ : Fin (2 * R + 1) → D.State)
    (hs₁ : ∀ k' : Fin (2 * R), (D.walkLists γ₁ k'.succ \ D.walkLists γ₁ k'.castSucc).card ≤ K)
    (hs₂ : ∀ k' : Fin (2 * R), (D.walkLists γ₂ k'.succ \ D.walkLists γ₂ k'.castSucc).card ≤ K) :
    ∀ (r' : ℕ) (hr' : r' ≤ 2 * R)
      (st' : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1))),
      (∀ idx : Fin (2 * R + 1), 2 * R - r' ≤ idx.1 → γ₁ idx = γ₂ idx) →
      chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ₁) hs₁
          (fun p i => projLineOf p.1 (D.walkZ γ₁ i)) r' hr' st' =
        chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ₂) hs₂
          (fun p i => projLineOf p.1 (D.walkZ γ₂ i)) r' hr' st' ∧
      ∀ ch,
        evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ₁) hs₁
          (fun p i => projLineOf p.1 (D.walkZ γ₁ i)) (D.eta' R) D.V_primeUnit ν ϑ hr' st' ch =
        evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ₂) hs₂
          (fun p i => projLineOf p.1 (D.walkZ γ₂ i)) (D.eta' R) D.V_primeUnit ν ϑ hr' st' ch ∧
        chainPhase D eP f ξ γ₁ r' hr' ch = chainPhase D eP f ξ γ₂ r' hr' ch := by
  classical
  intro r'
  induction r' with
  | zero =>
    intro hr' st' hag
    have hl : γ₁ (Fin.last (2 * R)) = γ₂ (Fin.last (2 * R)) := hag (Fin.last (2 * R)) (by simp)
    have hz : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₁ (Fin.last (2 * R)))) =
        (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ (Fin.last (2 * R)))) := by
      funext p; simp [DyadOperatorData.walkZ, hl]
    refine ⟨by dsimp only [chainHistories]; rw [hz], fun ch => ?_⟩
    cases ch with
    | last g' =>
      refine ⟨by dsimp only [evalChain]; rw [hz], rfl⟩
  | succ r'' ihr =>
    intro hr' st' hag
    have hag' : ∀ idx : Fin (2 * R + 1), 2 * R - r'' ≤ idx.1 → γ₁ idx = γ₂ idx :=
      fun idx hidx => hag idx (by omega)
    let j₁ : Fin (2 * R + 1) := ⟨2 * R - (r'' + 1), by omega⟩
    let j₂ : Fin (2 * R + 1) := ⟨2 * R - r'', by omega⟩
    have ha1 : γ₁ j₁ = γ₂ j₁ := hag j₁ le_rfl
    have ha2 : γ₁ j₂ = γ₂ j₂ := hag j₂ (by dsimp [j₂]; omega)
    have hL1 : D.walkLists γ₁ j₁ = D.walkLists γ₂ j₁ := by simp [walkLists_eq_stateList, ha1]
    have hL2 : D.walkLists γ₁ j₂ = D.walkLists γ₂ j₂ := by simp [walkLists_eq_stateList, ha2]
    have hz1 : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₁ j₁)) =
        (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ j₁)) := by
      funext p; simp [DyadOperatorData.walkZ, ha1]
    have hz2 : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₁ j₂)) =
        (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ γ₂ j₂)) := by
      funext p; simp [DyadOperatorData.walkZ, ha2]
    dsimp only [j₁, j₂] at hL1 hL2 hz1 hz2
    have hz1p : ∀ p : D.PrimeElt, projLineOf p.1 (D.walkZ γ₁ ⟨2 * R - (r'' + 1), by omega⟩) =
        projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - (r'' + 1), by omega⟩) := fun p => congrFun hz1 p
    have hz2p : ∀ p : D.PrimeElt, projLineOf p.1 (D.walkZ γ₁ ⟨2 * R - r'', by omega⟩) =
        projLineOf p.1 (D.walkZ γ₂ ⟨2 * R - r'', by omega⟩) := fun p => congrFun hz2 p
    constructor
    · dsimp only [chainHistories]
      simp only [hL1, hL2, hz1p, hz2p]
      refine Finset.biUnion_congr rfl (fun g' _ => ?_)
      split_ifs with hl'
      · refine Finset.biUnion_congr rfl (fun o' _ => ?_)
        rw [(ihr (by omega) _ hag').1]
      · rfl
    · intro ch
      cases ch with
      | step g' o' rest' =>
        dsimp only [j₁, j₂] at ha1 ha2
        refine ⟨?_, ?_⟩
        · rw [evalChain, evalChain]
          simp only [hL1, hL2, hz1p, hz2p]
          exact congrArg (fun p => (p.1, _ * (_ * p.2))) ((ihr (by omega) _ hag').2 rest').1
        · change gFactor D eP f ξ ⟨2 * R - (r'' + 1), by omega⟩ g'.len g'.appVec *
              oFactor D eP f ξ ⟨2 * R - (r'' + 1), by omega⟩ (γ₁ ⟨2 * R - (r'' + 1), by omega⟩)
                (γ₁ ⟨2 * R - r'', by omega⟩) (o'.tret.image (fun x => x.2.1)) *
              chainPhase D eP f ξ γ₁ r'' (by omega) rest' =
            gFactor D eP f ξ ⟨2 * R - (r'' + 1), by omega⟩ g'.len g'.appVec *
              oFactor D eP f ξ ⟨2 * R - (r'' + 1), by omega⟩ (γ₂ ⟨2 * R - (r'' + 1), by omega⟩)
                (γ₂ ⟨2 * R - r'', by omega⟩) (o'.tret.image (fun x => x.2.1)) *
              chainPhase D eP f ξ γ₂ r'' (by omega) rest'
          rw [ha1, ha2, ((ihr (by omega) st' hag').2 rest').2]

open Classical in
/-- Exact walk-sum expansion of `taggedSuffixFourier` over all suffix walks starting at `s` and
ending in `D.rootFiber` (for fixed `rem ≤ 2 * R` and fixed `st`). -/
private lemma taggedSuffixFourier_eq_walk_sum {R cap M : ℕ} (p3 : ℝ × ℝ × ℝ)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R) (s : D.State)
      (st : TaggedState (reflectedSlotCount K J R cap) D.PrimeElt (fun p => Option (ZMod p.1))),
      let suffWalks : Finset (Fin (rem + 1) → D.State) :=
        Finset.univ.filter (fun δ => δ 0 = s ∧ δ (Fin.last rem) ∈ D.rootFiber ∧
          ∀ i : Fin rem, (stateList D (δ i.succ) \ stateList D (δ i.castSucc)).card ≤ K)
      taggedSuffixFourier D p3 ν ϑ eP f ξ rem hr s st =
        ∑ δ ∈ suffWalks.attach,
          let γ_ext := extendSuffWalk D hr s δ.1
          let hstep_ext := extendSuffWalk_step_le D hr s δ.1
            (Finset.mem_filter.mp δ.2).2.1 (Finset.mem_filter.mp δ.2).2.2.2
          (if vertexOK D p3 (δ.1 (Fin.last rem)) then (1 : ℂ) else 0) *
            (∏ i : Fin rem,
              (edgeKernelGood D p3 (R := R) ⟨2 * R - rem + i.1, by omega⟩ (δ.1 i.castSucc) (δ.1 i.succ) : ℂ)) *
            ∑ h ∈ chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists γ_ext) hstep_ext
                (fun p j => projLineOf p.1 (D.walkZ γ_ext j)) rem hr st,
              (((evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ_ext) hstep_ext
                (fun p j => projLineOf p.1 (D.walkZ γ_ext j)) (D.eta' R) D.V_primeUnit ν ϑ hr st h).2 : ℝ) : ℂ) *
                chainPhase D eP f ξ γ_ext rem hr h := by
  let N₀ := K * (J + 1); let m := 2 * R
  intro rem
  induction rem with
  | zero =>
    intro hr s st suffWalks
    dsimp only [taggedSuffixFourier]
    by_cases hs_rf : s ∈ D.rootFiber
    · let δ₀ : Fin 1 → D.State := fun _ => s
      have hδ₀_mem : δ₀ ∈ suffWalks :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hs_rf, fun i => Fin.elim0 i⟩
      have hsuff_eq : suffWalks = {δ₀} := by
        ext δ; simp only [suffWalks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h0, _, _⟩; funext i; rw [Fin.eq_zero i]; exact h0
        · rintro rfl; exact ⟨rfl, hs_rf, fun i => Fin.elim0 i⟩
      symm
      rw [Finset.sum_eq_single (⟨δ₀, hδ₀_mem⟩ : {δ // δ ∈ suffWalks})]
      · change ((if vertexOK D p3 s then (1 : ℂ) else 0) * _) * _ = _
        by_cases hv : vertexOK D p3 s
        · rw [if_pos hv, if_pos ⟨hs_rf, hv⟩, one_mul, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
          dsimp only [chainHistories, evalChain, chainPhase]
          rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl), Finset.sum_filter]
          have hz_eq : (fun p : D.PrimeElt => projLineOf p.1 (D.walkZ (R := R)
              (extendSuffWalk D hr s δ₀) (Fin.last (2 * R)))) = stateLine D s := by
            funext p; simp [DyadOperatorData.walkZ, stateLine, extendSuffWalk, δ₀]
          simp only [hz_eq]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          dsimp only [evalChain, chainPhase]
          simp only [hz_eq]
        · rw [if_neg hv, if_neg (fun h => hv h.2), zero_mul, zero_mul]
      · intro δ _ hne
        exfalso; apply hne; apply Subtype.ext
        exact Finset.mem_singleton.mp (hsuff_eq ▸ δ.2)
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · rw [if_neg (fun h => hs_rf h.1)]
      symm
      refine Finset.sum_eq_zero (fun δ _ => ?_)
      exfalso
      have h0 := (Finset.mem_filter.mp δ.2).2.1
      have hlast := (Finset.mem_filter.mp δ.2).2.2.1
      have : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [this, h0] at hlast
      exact hs_rf hlast
  | succ r ih =>
    intro hr s st suffWalks
    let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
    let k : Fin m := ⟨m - (r + 1), by omega⟩
    let T_set : Finset D.State :=
      Finset.univ.filter (fun t => (stateList D t \ stateList D s).card ≤ K)
    let subSet (t : D.State) : Finset (Fin (r + 1) → D.State) :=
      Finset.univ.filter (fun δ => δ 0 = t ∧ δ (Fin.last r) ∈ D.rootFiber ∧
        ∀ i : Fin r, (stateList D (δ i.succ) \ stateList D (δ i.castSucc)).card ≤ K)
    -- Helper: `Fin.cons s δ'.1` belongs to `suffWalks`
    have hcons_mem : ∀ (t : {t // t ∈ T_set}) (δ' : {δ // δ ∈ subSet t.1}),
        Fin.cons (α := fun _ => D.State) s δ'.1 ∈ suffWalks := by
      intro t δ'
      have ht := (Finset.mem_filter.mp t.2).2
      have hδ' := (Finset.mem_filter.mp δ'.2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hδ'.2.1, fun i => ?_⟩
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero]
        have h1 : Fin.cons (α := fun _ => D.State) s δ'.1 1 = t.1 := by
          change Fin.cons (α := fun _ => D.State) s δ'.1 (Fin.succ 0) = t.1
          rw [Fin.cons_succ]; exact hδ'.1
        rw [h1]; exact ht
      · intro i'; exact hδ'.2.2 i'
    dsimp only [taggedSuffixFourier]
    -- Step 1: Pull `∑ t ∈ T_set.attach` outside `∑ g`, apply `ih`, pull `∑ δ'` outside `(g, o)`
    have hstep1 :
        (∑ g ∈ validGChoices N₀ K m cap j (stateLine D s) st,
          let st1 := stepTaggedG N₀ K m cap j (stateLine D s) st g
          ((gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g : ℝ) : ℂ) *
            gFactor D eP f ξ j g.len g.appVec *
            ∑ t : D.State,
              if hdiff : (stateList D t \ stateList D s).card ≤ K then
                if ∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p then
                  (edgeKernelGood D p3 k s t : ℂ) *
                    ∑ o ∈ validOChoices N₀ K m cap k
                        (stateList D s) (stateList D t) hdiff (stateLine D s) (stateLine D t) st1,
                      let st2 := stepTaggedO N₀ K m cap k
                        (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o
                      ((oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                          D.V_primeUnit ν ϑ st1 o : ℝ) : ℂ) *
                        oFactor D eP f ξ k s t (o.tret.image (fun x => x.2.1)) *
                        taggedSuffixFourier D p3 ν ϑ eP f ξ r (by omega) t st2
                else 0
              else 0) =
        ∑ p ∈ T_set.attach.sigma (fun t => (subSet t.1).attach),
          let δ : Fin (r + 2) → D.State := Fin.cons s p.2.1
          let hmem := hcons_mem p.1 p.2
          let γ_ext := extendSuffWalk D hr s δ
          let hstep_ext := extendSuffWalk_step_le D hr s δ
            (Finset.mem_filter.mp hmem).2.1 (Finset.mem_filter.mp hmem).2.2.2
          (if vertexOK D p3 (δ (Fin.last (r + 1))) then (1 : ℂ) else 0) *
            (∏ i : Fin (r + 1),
              (edgeKernelGood D p3 (R := R) ⟨2 * R - (r + 1) + i.1, by omega⟩ (δ i.castSucc) (δ i.succ) : ℂ)) *
            ∑ h ∈ chainHistories N₀ K m cap (D.walkLists γ_ext) hstep_ext
                (fun q idx => projLineOf q.1 (D.walkZ γ_ext idx)) (r + 1) hr st,
              (((evalChain N₀ K m cap (D.walkLists γ_ext) hstep_ext
                (fun q idx => projLineOf q.1 (D.walkZ γ_ext idx))
                (D.eta' R) D.V_primeUnit ν ϑ hr st h).2 : ℝ) : ℂ) *
                chainPhase D eP f ξ γ_ext (r + 1) hr h := by
      conv_lhs => arg 2; ext g; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hfilt_T :
          (∑ t : D.State, ∑ g ∈ validGChoices N₀ K m cap j (stateLine D s) st,
            let st1 := stepTaggedG N₀ K m cap j (stateLine D s) st g
            ((gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g : ℝ) : ℂ) *
              gFactor D eP f ξ j g.len g.appVec *
              if hdiff : (stateList D t \ stateList D s).card ≤ K then
                if ∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p then
                  (edgeKernelGood D p3 k s t : ℂ) *
                    ∑ o ∈ validOChoices N₀ K m cap k
                        (stateList D s) (stateList D t) hdiff (stateLine D s) (stateLine D t) st1,
                      let st2 := stepTaggedO N₀ K m cap k
                        (stateList D s) (stateList D t) hdiff (stateLine D s) st1 o
                      ((oWeight (stateList D s) (stateList D t) (stateLine D s) (stateLine D t)
                          D.V_primeUnit ν ϑ st1 o : ℝ) : ℂ) *
                        oFactor D eP f ξ k s t (o.tret.image (fun x => x.2.1)) *
                        taggedSuffixFourier D p3 ν ϑ eP f ξ r (by omega) t st2
                else 0
              else 0) =
          ∑ t ∈ T_set.attach, ∑ g ∈ validGChoices N₀ K m cap j (stateLine D s) st,
            let st1 := stepTaggedG N₀ K m cap j (stateLine D s) st g
            let hdiff : (stateList D t.1 \ stateList D s).card ≤ K := (Finset.mem_filter.mp t.2).2
            ((gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g : ℝ) : ℂ) *
              gFactor D eP f ξ j g.len g.appVec *
              if ∀ p ∈ stateList D s ∩ stateList D t.1, stateLine D s p = stateLine D t.1 p then
                (edgeKernelGood D p3 k s t.1 : ℂ) *
                  ∑ o ∈ validOChoices N₀ K m cap k
                      (stateList D s) (stateList D t.1) hdiff (stateLine D s) (stateLine D t.1) st1,
                    let st2 := stepTaggedO N₀ K m cap k
                      (stateList D s) (stateList D t.1) hdiff (stateLine D s) st1 o
                    ((oWeight (stateList D s) (stateList D t.1) (stateLine D s) (stateLine D t.1)
                        D.V_primeUnit ν ϑ st1 o : ℝ) : ℂ) *
                      oFactor D eP f ξ k s t.1 (o.tret.image (fun x => x.2.1)) *
                      taggedSuffixFourier D p3 ν ϑ eP f ξ r (by omega) t.1 st2
              else 0 := by
        rw [← Finset.sum_filter_of_ne (p := fun t : D.State => (stateList D t \ stateList D s).card ≤ K)]
        · rw [← Finset.sum_attach T_set]
          refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun g _ => ?_))
          dsimp only
          rw [dif_pos (Finset.mem_filter.mp t.2).2]
        · intro t _ hne; by_contra hd; apply hne
          refine Finset.sum_eq_zero (fun g _ => ?_); dsimp only; rw [dif_neg hd, mul_zero]
      rw [hfilt_T, Finset.sum_sigma]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have hdiff : (stateList D t.1 \ stateList D s).card ≤ K := (Finset.mem_filter.mp t.2).2
      -- For fixed `t ∈ T_set.attach`, expand each `g` over `δ' ∈ (subSet t.1).attach` and swap `∑ g` and `∑ δ'`!
      have hper_g : ∀ g ∈ validGChoices N₀ K m cap j (stateLine D s) st,
          let st1 := stepTaggedG N₀ K m cap j (stateLine D s) st g
          ((gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g : ℝ) : ℂ) *
            gFactor D eP f ξ j g.len g.appVec *
            (if ∀ p ∈ stateList D s ∩ stateList D t.1, stateLine D s p = stateLine D t.1 p then
              (edgeKernelGood D p3 k s t.1 : ℂ) *
                ∑ o ∈ validOChoices N₀ K m cap k
                    (stateList D s) (stateList D t.1) hdiff (stateLine D s) (stateLine D t.1) st1,
                  let st2 := stepTaggedO N₀ K m cap k
                    (stateList D s) (stateList D t.1) hdiff (stateLine D s) st1 o
                  ((oWeight (stateList D s) (stateList D t.1) (stateLine D s) (stateLine D t.1)
                      D.V_primeUnit ν ϑ st1 o : ℝ) : ℂ) *
                    oFactor D eP f ξ k s t.1 (o.tret.image (fun x => x.2.1)) *
                    taggedSuffixFourier D p3 ν ϑ eP f ξ r (by omega) t.1 st2
             else 0) =
          ∑ δ' ∈ (subSet t.1).attach,
            let δ : Fin (r + 2) → D.State := Fin.cons s δ'.1
            let hmem := hcons_mem t δ'
            let γ_ext := extendSuffWalk D hr s δ
            let hstep_ext := extendSuffWalk_step_le D hr s δ
              (Finset.mem_filter.mp hmem).2.1 (Finset.mem_filter.mp hmem).2.2.2
            (if vertexOK D p3 (δ (Fin.last (r + 1))) then (1 : ℂ) else 0) *
              (∏ i : Fin (r + 1),
                (edgeKernelGood D p3 (R := R) ⟨2 * R - (r + 1) + i.1, by omega⟩ (δ i.castSucc) (δ i.succ) : ℂ)) *
              if ∀ p ∈ stateList D s ∩ stateList D t.1, stateLine D s p = stateLine D t.1 p then
                ∑ o ∈ validOChoices N₀ K m cap k
                    (stateList D s) (stateList D t.1) hdiff (stateLine D s) (stateLine D t.1) st1,
                  let st2 := stepTaggedO N₀ K m cap k
                    (stateList D s) (stateList D t.1) hdiff (stateLine D s) st1 o
                  ∑ rest ∈ chainHistories N₀ K m cap (D.walkLists γ_ext) hstep_ext
                      (fun q idx => projLineOf q.1 (D.walkZ γ_ext idx)) r (by omega) st2,
                    ((gWeight (stateLine D s) (D.eta' R j) D.V_primeUnit ν ϑ st.tmem g : ℝ) : ℂ) *
                      ((oWeight (stateList D s) (stateList D t.1) (stateLine D s) (stateLine D t.1)
                        D.V_primeUnit ν ϑ st1 o : ℝ) : ℂ) *
                      (((evalChain N₀ K m cap (D.walkLists γ_ext) hstep_ext
                        (fun q idx => projLineOf q.1 (D.walkZ γ_ext idx))
                        (D.eta' R) D.V_primeUnit ν ϑ (by omega) st2 rest).2 : ℝ) : ℂ) *
                      (gFactor D eP f ξ j g.len g.appVec *
                        oFactor D eP f ξ k s t.1 (o.tret.image (fun x => x.2.1)) *
                        chainPhase D eP f ξ γ_ext r (by omega) rest)
              else 0 := by
        intro g _
        dsimp only
        let st1 := stepTaggedG N₀ K m cap j (stateLine D s) st g
        by_cases hline : ∀ p ∈ stateList D s ∩ stateList D t.1, stateLine D s p = stateLine D t.1 p
        · rw [if_pos hline]
          simp_rw [if_pos hline, ih (by omega) t.1, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun δ' _ => ?_)
          let δ : Fin (r + 2) → D.State := Fin.cons s δ'.1
          let γ₁ := extendSuffWalk D (by omega : r ≤ 2 * R) t.1 δ'.1
          let γ₂ := extendSuffWalk D hr s δ
          have hag : ∀ idx : Fin (m + 1), m - r ≤ idx.1 → γ₁ idx = γ₂ idx := by
            intro idx hidx
            have hidx2 : m - (r + 1) ≤ idx.1 := by omega
            unfold γ₁ γ₂ extendSuffWalk
            rw [dif_pos hidx, dif_pos hidx2]
            have hfin : (⟨idx.1 - (2 * R - (r + 1)), by omega⟩ : Fin (r + 2)) =
                Fin.succ ⟨idx.1 - (2 * R - r), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin]; rfl
          have hprod_split :
              (∏ i : Fin (r + 1),
                (edgeKernelGood D p3 (R := R) ⟨2 * R - (r + 1) + i.1, by omega⟩ (δ i.castSucc) (δ i.succ) : ℂ)) =
              (edgeKernelGood D p3 k s t.1 : ℂ) *
                ∏ i : Fin r, (edgeKernelGood D p3 (R := R) ⟨2 * R - r + i.1, by omega⟩ (δ'.1 i.castSucc) (δ'.1 i.succ) : ℂ) := by
            rw [Fin.prod_univ_succ]
            congr 1
            · have h0 : (⟨2 * R - (r + 1) + (0 : Fin (r + 1)).1, by omega⟩ : Fin (2 * R)) = k :=
                Fin.ext (by change 2 * R - (r + 1) + 0 = 2 * R - (r + 1); omega)
              have hs1 : δ (Fin.succ 0) = t.1 := by
                change Fin.cons (α := fun _ => D.State) s δ'.1 (Fin.succ 0) = t.1
                rw [Fin.cons_succ]; exact (Finset.mem_filter.mp δ'.2).2.1
              rw [h0, hs1]; rfl
            · refine Finset.prod_congr rfl (fun i _ => ?_)
              have hk' : (⟨2 * R - (r + 1) + i.succ.1, by omega⟩ : Fin (2 * R)) = ⟨2 * R - r + i.1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hk']; rfl
          have hlast_eq : δ (Fin.last (r + 1)) = δ'.1 (Fin.last r) := rfl
          dsimp only [δ] at hlast_eq hprod_split
          refine Finset.sum_congr rfl (fun o _ => ?_)
          have hcs := chain_congr_suffix D ν ϑ eP f ξ γ₁ γ₂
            (extendSuffWalk_step_le D (by omega : r ≤ 2 * R) t.1 δ'.1
              (Finset.mem_filter.mp δ'.2).2.1 (Finset.mem_filter.mp δ'.2).2.2.2)
            (extendSuffWalk_step_le D hr s δ
              (Finset.mem_filter.mp (hcons_mem t δ')).2.1 (Finset.mem_filter.mp (hcons_mem t δ')).2.2.2)
            r (by omega)
            (stepTaggedO N₀ K m cap k (stateList D s) (stateList D t.1) hdiff (stateLine D s) st1 o) hag
          rw [hcs.1]
          refine Finset.sum_congr rfl (fun rest _ => ?_)
          have hvk : (if vertexOK D p3 (Fin.cons (α := fun _ => D.State) s δ'.1 (Fin.last (r + 1))) then (1 : ℂ) else 0) =
              (if vertexOK D p3 (δ'.1 (Fin.last r)) then (1 : ℂ) else 0) := by
            rw [hlast_eq]
          rw [hvk, hprod_split, (hcs.2 rest).1, (hcs.2 rest).2]
          ring
        · rw [if_neg hline, mul_zero]
          symm
          refine Finset.sum_eq_zero (fun δ' _ => ?_)
          dsimp only; rw [if_neg hline, mul_zero]
      rw [Finset.sum_congr rfl hper_g, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun δ' _ => ?_)
      rw [← Finset.mul_sum]
      congr 1
      let δ : Fin (r + 2) → D.State := Fin.cons s δ'.1
      let hmem := hcons_mem t δ'
      let γ_ext := extendSuffWalk D hr s δ
      have hγj : γ_ext j = s := by
        unfold γ_ext extendSuffWalk; rw [dif_pos (le_refl _)]
        have hz : (⟨j.1 - (2 * R - (r + 1)), by omega⟩ : Fin (r + 2)) = 0 := Fin.ext (by dsimp [j, m]; omega)
        rw [hz]; rfl
      have hγj' : γ_ext ⟨m - r, by omega⟩ = t.1 := by
        unfold γ_ext extendSuffWalk; rw [dif_pos (by dsimp [m]; omega)]
        have h1 : (⟨m - r - (2 * R - (r + 1)), by omega⟩ : Fin (r + 2)) = Fin.succ 0 :=
          Fin.ext (by change m - r - (2 * R - (r + 1)) = 1; dsimp [m]; omega)
        rw [h1]; change Fin.cons (α := fun _ => D.State) s δ'.1 (Fin.succ 0) = t.1
        rw [Fin.cons_succ]; exact (Finset.mem_filter.mp δ'.2).2.1
      have hLj : D.walkLists γ_ext j = stateList D s := by rw [walkLists_eq_stateList, hγj]
      have hLj' : D.walkLists γ_ext ⟨m - r, by omega⟩ = stateList D t.1 := by rw [walkLists_eq_stateList, hγj']
      have hzj : (fun q : D.PrimeElt => projLineOf q.1 (D.walkZ γ_ext j)) = stateLine D s := by
        funext q; simp [DyadOperatorData.walkZ, stateLine, hγj]
      have hzj' : (fun q : D.PrimeElt => projLineOf q.1 (D.walkZ γ_ext ⟨m - r, by omega⟩)) = stateLine D t.1 := by
        funext q; simp [DyadOperatorData.walkZ, stateLine, hγj']
      dsimp only [j, γ_ext, δ] at hLj hLj' hzj hzj'
      have hzjp : ∀ q : D.PrimeElt, projLineOf q.1 (D.walkZ (extendSuffWalk D hr s (Fin.cons s δ'.1)) ⟨m - (r + 1), by omega⟩) = stateLine D s q :=
        fun q => congrFun hzj q
      have hzj'p : ∀ q : D.PrimeElt, projLineOf q.1 (D.walkZ (extendSuffWalk D hr s (Fin.cons s δ'.1)) ⟨m - r, by omega⟩) = stateLine D t.1 q :=
        fun q => congrFun hzj' q
      symm
      rw [chainHistories]
      simp only [hLj, hLj', hzjp, hzj'p]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun g _ => ?_)
        split_ifs with hl
        · rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl (fun o _ => ?_)
            rw [Finset.sum_image (fun _ _ _ _ h => by cases h; rfl)]
            refine Finset.sum_congr rfl (fun rest _ => ?_)
            dsimp only [j, γ_ext, δ] at hγj hγj'
            rw [evalChain]
            refine congrArg₂ (· * ·) ?_ ?_
            · dsimp only
              simp only [hLj, hLj', hzjp, hzj'p]
              push_cast; ring
            · change gFactor D eP f ξ j g.len g.appVec *
                  oFactor D eP f ξ k (extendSuffWalk D hr s (Fin.cons s δ'.1) ⟨m - (r + 1), by omega⟩)
                    (extendSuffWalk D hr s (Fin.cons s δ'.1) ⟨m - r, by omega⟩) (o.tret.image (fun x => x.2.1)) *
                  chainPhase D eP f ξ (extendSuffWalk D hr s (Fin.cons s δ'.1)) r (by omega) rest = _
              rw [hγj, hγj']
          · intro o₁ _ o₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro h hh1 hh2
            rcases Finset.mem_image.mp hh1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hh2 with ⟨_, _, heq⟩
            exact hne (by cases heq; rfl)
        · simp
      · intro g₁ _ g₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro h hh1 hh2
        by_cases hl : ∀ q ∈ stateList D s ∩ stateList D t.1, stateLine D s q = stateLine D t.1 q
        · rw [if_pos hl] at hh1 hh2
          rcases Finset.mem_biUnion.mp hh1 with ⟨_, _, hh1'⟩
          rcases Finset.mem_biUnion.mp hh2 with ⟨_, _, hh2'⟩
          rcases Finset.mem_image.mp hh1' with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hh2' with ⟨_, _, heq⟩
          exact hne (by cases heq; rfl)
        · rw [if_neg hl] at hh1; exact absurd hh1 (Finset.notMem_empty _)
    rw [hstep1]
    -- Step 2: Biject `T_set.attach.sigma (fun t => (subSet t.1).attach)` with `suffWalks.attach` via `Fin.cons s`!
    refine Finset.sum_bij
      (fun p _ => ⟨Fin.cons s p.2.1, hcons_mem p.1 p.2⟩)
      (fun _ _ => Finset.mem_attach _ _) ?_ ?_ (fun _ _ => rfl)
    · intro p₁ _ p₂ _ heq
      have hδ : Fin.cons (α := fun _ => D.State) s p₁.2.1 = Fin.cons s p₂.2.1 := congrArg Subtype.val heq
      have hδ' : p₁.2.1 = p₂.2.1 := by
        funext i; have := congrFun hδ i.succ; simpa using this
      have ht : p₁.1.1 = p₂.1.1 := by
        rw [← (Finset.mem_filter.mp p₁.2.2).2.1, ← (Finset.mem_filter.mp p₂.2.2).2.1, hδ']
      refine Sigma.ext (Subtype.ext ht) ?_
      cases p₁ with | mk t₁ d₁ =>
      cases p₂ with | mk t₂ d₂ =>
      dsimp only at ht hδ'
      have ht' : t₁ = t₂ := Subtype.ext ht
      subst ht'
      exact heq_of_eq (Subtype.ext hδ')
    · intro δ _
      have hδ := (Finset.mem_filter.mp δ.2).2
      let t := δ.1 (Fin.succ 0)
      have ht_mem : t ∈ T_set := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have := hδ.2.2 0
        simpa [t, hδ.1] using this
      let δ' : Fin (r + 1) → D.State := fun i => δ.1 i.succ
      have hδ'_mem : δ' ∈ subSet t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hδ.2.1, fun i => hδ.2.2 i.succ⟩
      refine ⟨⟨⟨t, ht_mem⟩, ⟨δ', hδ'_mem⟩⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [hδ.1]
      · intro i'; rfl

open Classical in
/-- **Exact Main Fourier-Operator Bridge Theorem:**
For every parent forest `f : Parents (reflectedSlotCount K J R cap)`, the compatible reflected
history sum equals the exact Fourier average of `wInner (muSym D ν) (bInit f ξ) (symChainOps f ξ bEnd)`! -/
theorem reflected_compatible_sum_eq_fourier_wInner {R cap : ℕ} (p3 : ℝ × ℝ × ℝ)
    (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) (ϑ : ℝˣ) (p₀ : D.PrimeElt)
    (f : Parents (reflectedSlotCount K J R cap)) :
    let M := Fintype.card D.PrimeElt
    let eP : D.PrimeElt ≃ Fin M := Fintype.equivFin D.PrimeElt
    (((∑ wh ∈ reflectedHistories D R p3 cap p₀ with
        compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
          (reflectedValue D R p3 cap p₀ ν ϑ wh),
        reflectedCoeff D R p3 cap p₀ ν ϑ wh : ℝ)) : ℂ) =
      (((M : ℂ) ^ rank f)⁻¹) *
        ∑ ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M,
          wInner (muSym D ν) (bInit D p3 p₀ eP f ξ)
            ((symChainOps D p3 ν ϑ eP f ξ (2 * R) le_rfl).foldr (fun A acc => A acc) (bEnd D p3 cap)) := by
  classical
  intro M eP
  have hM : 0 < M := Fintype.card_pos_iff.mpr ⟨p₀⟩
  -- Step 1: Expand LHS using `compatible_indicator_eq_fourier_avg` and swap `∑ ξ` outside!
  have hlhs_fourier :
      (((∑ wh ∈ reflectedHistories D R p3 cap p₀ with
          compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
            (reflectedValue D R p3 cap p₀ ν ϑ wh),
          reflectedCoeff D R p3 cap p₀ ν ϑ wh : ℝ)) : ℂ) =
      (((M : ℂ) ^ rank f)⁻¹) *
        ∑ ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M,
          ∑ wh ∈ reflectedHistories D R p3 cap p₀,
            (reflectedCoeff D R p3 cap p₀ ν ϑ wh : ℂ) *
              if touched f ⊆ reflectedActive D R p3 cap p₀ ν ϑ wh then
                ∏ u : Fin (reflectedSlotCount K J R cap),
                  slotPhase eP f ξ u (reflectedValue D R p3 cap p₀ ν ϑ wh u)
              else 0 := by
    rw [Finset.sum_filter, Complex.ofReal_sum]
    have hterm : ∀ wh ∈ reflectedHistories D R p3 cap p₀,
        ((if compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh) (reflectedValue D R p3 cap p₀ ν ϑ wh) then
            reflectedCoeff D R p3 cap p₀ ν ϑ wh else 0 : ℝ) : ℂ) =
        (((M : ℂ) ^ rank f)⁻¹) *
          ∑ ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M,
            (reflectedCoeff D R p3 cap p₀ ν ϑ wh : ℂ) *
              if touched f ⊆ reflectedActive D R p3 cap p₀ ν ϑ wh then
                ∏ u : Fin (reflectedSlotCount K J R cap),
                  slotPhase eP f ξ u (reflectedValue D R p3 cap p₀ ν ϑ wh u)
              else 0 := by
      intro wh _
      have hind := compatible_indicator_eq_fourier_avg hM eP f
        (reflectedActive D R p3 cap p₀ ν ϑ wh) (reflectedValue D R p3 cap p₀ ν ϑ wh)
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((M : ℂ) ^ rank f)⁻¹), mul_assoc, ← hind]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  rw [hlhs_fourier]
  congr 1
  -- Step 2: For each fixed `ξ`, match `∑ wh ∈ reflectedHistories` with `wInner (muSym D ν) (bInit f ξ) (symChainOps bEnd)`!
  refine Finset.sum_congr rfl (fun ξ _ => ?_)
  -- Expand RHS `wInner` over `s₀ ∈ D.rootFiber` and apply `taggedSuffixFourier_eq_symChainOps` + `taggedSuffixFourier_eq_walk_sum`!
  have hrhs_s0 :
      wInner (muSym D ν) (bInit D p3 p₀ eP f ξ)
        ((symChainOps D p3 ν ϑ eP f ξ (2 * R) le_rfl).foldr (fun A acc => A acc) (bEnd D p3 cap)) =
      ∑ s₀ ∈ D.rootFiber,
        (if vertexOK D p3 s₀ then (1 : ℂ) else 0) *
          (∏ p ∈ stateList D s₀, (ν p : ℂ)) *
          initFactor D p₀ eP f ξ s₀ *
          taggedSuffixFourier D p3 ν ϑ eP f ξ (2 * R) le_rfl s₀
            (initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
              (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)) := by
    unfold wInner
    rw [Fintype.sum_prod_type]
    have hper_s : ∀ s₀ : D.State,
        (∑ M₀ : SymMem D cap,
          starRingEnd ℂ (bInit D p3 p₀ eP f ξ (s₀, M₀)) *
            ((symChainOps D p3 ν ϑ eP f ξ (2 * R) le_rfl).foldr (fun A acc => A acc) (bEnd D p3 cap)) (s₀, M₀) *
            (muSym D ν (s₀, M₀) : ℂ)) =
        if s₀ ∈ D.rootFiber then
          (if vertexOK D p3 s₀ then (1 : ℂ) else 0) *
            (∏ p ∈ stateList D s₀, (ν p : ℂ)) *
            initFactor D p₀ eP f ξ s₀ *
            taggedSuffixFourier D p3 ν ϑ eP f ξ (2 * R) le_rfl s₀
              (initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
                (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀))
        else 0 := by
      intro s₀
      rw [Finset.sum_eq_single (⟨0, Nat.zero_le cap⟩ : SymMem D cap)]
      · unfold bInit muSym
        dsimp only
        rw [muMem_zero, mul_one, muState_eq_prod_nu D ν hν]
        by_cases hs : s₀ ∈ D.rootFiber
        · rw [if_pos hs]
          by_cases hv : vertexOK D p3 s₀
          · rw [if_pos ⟨hs, rfl, hv⟩, if_pos hv, starRingEnd_self_apply, one_mul]
            let st₀ := initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
              (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)
            have hv₀ : ValidState (gSlotBase (K * (J + 1)) K cap (2 * R - 2 * R)) (stateList D s₀) st₀ := by
              simpa only [Nat.sub_self] using initState_valid (Line := fun p : D.PrimeElt => Option (ZMod p.1))
                (N₀ := K * (J + 1)) (N_step := K) (m := 2 * R) (cap := cap) p₀ (stateList D s₀) (card_stateList_le D s₀)
            have hcap₀ : st₀.tmem.card ≤ cap := by simp [st₀, initState]
            have heq_tag := taggedSuffixFourier_eq_symChainOps D p3 ν ϑ eP f ξ (2 * R) le_rfl s₀ st₀ hv₀ hcap₀
            have hm0 : (⟨st₀.tmem.val.map Prod.snd, by simpa using hcap₀⟩ : SymMem D cap) = ⟨0, Nat.zero_le cap⟩ := by
              apply Subtype.ext; simp [st₀, initState]
            have heq_tag' :
                taggedSuffixFourier D p3 ν ϑ eP f ξ (2 * R) le_rfl s₀ st₀ =
                  ((symChainOps D p3 ν ϑ eP f ξ (2 * R) le_rfl).foldr (fun A acc => A acc) (bEnd D p3 cap))
                    (s₀, ⟨0, Nat.zero_le cap⟩) := by
              rw [← hm0]; exact heq_tag
            rw [← heq_tag', Complex.ofReal_prod]
            ring
          · rw [if_neg (fun h => hv h.2.2), if_neg hv, map_zero, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul]
        · rw [if_neg hs, if_neg (fun h => hs h.1), map_zero, zero_mul, zero_mul]
      · intro M₀ _ hne
        have hM0 : M₀.1 ≠ 0 := fun h => hne (Subtype.ext h)
        unfold bInit; rw [if_neg (fun h => hM0 h.2.1), map_zero, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine (Finset.sum_congr rfl (fun s₀ _ => hper_s s₀)).trans ?_
    exact (Finset.sum_subset (Finset.subset_univ D.rootFiber) (fun s₀ _ hs => if_neg hs)).symm.trans
      (Finset.sum_congr rfl (fun s₀ hs => if_pos hs))
  rw [hrhs_s0]
  -- Expand `taggedSuffixFourier` into the walk sum over ALL closed walks with `step_sdiff ≤ K`, then match with `reflectedHistories`!
  let validWalks : Finset (Fin (2 * R + 1) → D.State) :=
    (D.allClosedWalks R).filter (fun γ => ∀ k : Fin (2 * R), (stateList D (γ k.succ) \ stateList D (γ k.castSucc)).card ≤ K)
  have hrhs_walk :
      (∑ s₀ ∈ D.rootFiber,
        (if vertexOK D p3 s₀ then (1 : ℂ) else 0) *
          (∏ p ∈ stateList D s₀, (ν p : ℂ)) *
          initFactor D p₀ eP f ξ s₀ *
          taggedSuffixFourier D p3 ν ϑ eP f ξ (2 * R) le_rfl s₀
            (initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
              (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀))) =
      ∑ γ ∈ validWalks.attach,
        have hstep : ∀ k : Fin (2 * R), (D.walkLists γ.1 k.succ \ D.walkLists γ.1 k.castSucc).card ≤ K := by
          intro k; rw [walkLists_eq_stateList, walkLists_eq_stateList]; exact (Finset.mem_filter.mp γ.2).2 k
        (D.pureGeomWalkWeight R p3 γ.1 : ℂ) *
          (∏ p ∈ D.walkLists γ.1 0, (ν p : ℂ)) *
          initFactor D p₀ eP f ξ (γ.1 0) *
          ∑ h ∈ traceHistories (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1)
              (card_walkLists_zero_le D γ.1) hstep (fun p j => projLineOf p.1 (D.walkZ γ.1 j)),
            (((evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ.1) hstep
              (fun p j => projLineOf p.1 (D.walkZ γ.1 j)) (D.eta' R) D.V_primeUnit ν ϑ le_rfl
              (initState (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1 0) (card_walkLists_zero_le D γ.1)) h).2 : ℝ) : ℂ) *
              chainPhase D eP f ξ γ.1 (2 * R) le_rfl h := by
    have hper_s0 : ∀ s₀ ∈ D.rootFiber,
        (if vertexOK D p3 s₀ then (1 : ℂ) else 0) *
          (∏ p ∈ stateList D s₀, (ν p : ℂ)) *
          initFactor D p₀ eP f ξ s₀ *
          taggedSuffixFourier D p3 ν ϑ eP f ξ (2 * R) le_rfl s₀
            (initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
              (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)) =
        ∑ γ ∈ (validWalks.filter (fun γ => γ 0 = s₀)).attach,
          have hstep : ∀ k : Fin (2 * R), (D.walkLists γ.1 k.succ \ D.walkLists γ.1 k.castSucc).card ≤ K := by
            intro k; rw [walkLists_eq_stateList, walkLists_eq_stateList]
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp γ.2).1).2 k
          (D.pureGeomWalkWeight R p3 γ.1 : ℂ) *
            (∏ p ∈ D.walkLists γ.1 0, (ν p : ℂ)) *
            initFactor D p₀ eP f ξ (γ.1 0) *
            ∑ h ∈ traceHistories (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1)
                (card_walkLists_zero_le D γ.1) hstep (fun p j => projLineOf p.1 (D.walkZ γ.1 j)),
              (((evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists γ.1) hstep
                (fun p j => projLineOf p.1 (D.walkZ γ.1 j)) (D.eta' R) D.V_primeUnit ν ϑ le_rfl
                (initState (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists γ.1 0) (card_walkLists_zero_le D γ.1)) h).2 : ℝ) : ℂ) *
                chainPhase D eP f ξ γ.1 (2 * R) le_rfl h := by
      intro s₀ hs₀
      rw [taggedSuffixFourier_eq_walk_sum D p3 ν ϑ eP f ξ (2 * R) le_rfl s₀ _, Finset.mul_sum]
      refine Finset.sum_bij
        (fun δ _ => ⟨δ.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp δ.2).2.1.symm ▸ hs₀,
            (Finset.mem_filter.mp δ.2).2.2.1⟩,
           (Finset.mem_filter.mp δ.2).2.2.2⟩,
          (Finset.mem_filter.mp δ.2).2.1⟩⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun γ _ =>
          have h1 := Finset.mem_filter.mp γ.2
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_filter.mp h2.1
          ⟨⟨γ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2, h3.2.2, h2.2⟩⟩,
            Finset.mem_attach _ _, Subtype.ext rfl⟩)
        (fun δ _ => ?_)
      have hδ0 : δ.1 0 = s₀ := (Finset.mem_filter.mp δ.2).2.1
      have hγext : extendSuffWalk D le_rfl s₀ δ.1 = δ.1 := by
        funext j
        unfold extendSuffWalk
        rw [dif_pos (by omega : 2 * R - 2 * R ≤ j.1)]
        exact congrArg δ.1 (Fin.ext (by dsimp; omega))
      have hL0 : D.walkLists δ.1 0 = stateList D s₀ := by rw [walkLists_eq_stateList, hδ0]
      have hwt := pureGeomWalkWeight_eq_prod_edgeKernelGood D p3 δ.1
      have hwt_c : (D.pureGeomWalkWeight R p3 δ.1 : ℂ) =
          (if vertexOK D p3 s₀ then (1 : ℂ) else 0) *
            (∏ i : Fin (2 * R),
              (edgeKernelGood D p3 (R := R) ⟨2 * R - 2 * R + i.1, by omega⟩ (δ.1 i.castSucc) (δ.1 i.succ) : ℂ)) *
            (if vertexOK D p3 (δ.1 (Fin.last (2 * R))) then (1 : ℂ) else 0) := by
        rw [hwt, hδ0]; push_cast
        congr 1; congr 1
        · split_ifs <;> simp
        · refine Finset.prod_congr rfl (fun i _ => ?_)
          have hi : (⟨2 * R - 2 * R + i.1, by omega⟩ : Fin (2 * R)) = i := Fin.ext (by dsimp; omega)
          rw [hi]
        · split_ifs <;> simp
      have hst0_eq :
          initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
            (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀) =
          initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
            (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists δ.1 0) (card_walkLists_zero_le D δ.1) := by
        have haux : ∀ {L₁ L₂ : Finset D.PrimeElt} (h₁ : L₁.card ≤ K * (J + 1)) (h₂ : L₂.card ≤ K * (J + 1)),
            L₁ = L₂ →
            initState (Line := fun p : D.PrimeElt => Option (ZMod p.1)) (K * (J + 1)) K (2 * R) cap p₀ L₁ h₁ =
            initState (Line := fun p : D.PrimeElt => Option (ZMod p.1)) (K * (J + 1)) K (2 * R) cap p₀ L₂ h₂ := by
          rintro _ _ _ _ rfl; rfl
        exact haux _ _ hL0.symm
      have hstep_δ : ∀ k : Fin (2 * R), (D.walkLists δ.1 k.succ \ D.walkLists δ.1 k.castSucc).card ≤ K := by
        intro k; rw [walkLists_eq_stateList, walkLists_eq_stateList]
        exact (Finset.mem_filter.mp δ.2).2.2.2 k
      have hcongr := chain_congr_suffix D ν ϑ eP f ξ (extendSuffWalk D le_rfl s₀ δ.1) δ.1
        (extendSuffWalk_step_le D le_rfl s₀ δ.1 hδ0 (Finset.mem_filter.mp δ.2).2.2.2)
        hstep_δ (2 * R) le_rfl
        (initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
          (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀))
        (fun idx _ => congrFun hγext idx)
      have hsum_ch :
          (∑ h ∈ chainHistories (K * (J + 1)) K (2 * R) cap (D.walkLists (extendSuffWalk D le_rfl s₀ δ.1))
              (extendSuffWalk_step_le D le_rfl s₀ δ.1 hδ0 (Finset.mem_filter.mp δ.2).2.2.2)
              (fun p j => projLineOf p.1 (D.walkZ (extendSuffWalk D le_rfl s₀ δ.1) j)) (2 * R) le_rfl
              (initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
                (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)),
            (((evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists (extendSuffWalk D le_rfl s₀ δ.1))
                (extendSuffWalk_step_le D le_rfl s₀ δ.1 hδ0 (Finset.mem_filter.mp δ.2).2.2.2)
                (fun p j => projLineOf p.1 (D.walkZ (extendSuffWalk D le_rfl s₀ δ.1) j))
                (D.eta' R) D.V_primeUnit ν ϑ le_rfl
                (initState (Line := fun p : D.PrimeElt => Option (ZMod p.1))
                  (K * (J + 1)) K (2 * R) cap p₀ (stateList D s₀) (card_stateList_le D s₀)) h).2 : ℝ) : ℂ) *
              chainPhase D eP f ξ (extendSuffWalk D le_rfl s₀ δ.1) (2 * R) le_rfl h) =
          ∑ h ∈ traceHistories (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists δ.1)
              (card_walkLists_zero_le D δ.1) hstep_δ (fun p j => projLineOf p.1 (D.walkZ δ.1 j)),
            (((evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists δ.1) hstep_δ
              (fun p j => projLineOf p.1 (D.walkZ δ.1 j)) (D.eta' R) D.V_primeUnit ν ϑ le_rfl
              (initState (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists δ.1 0) (card_walkLists_zero_le D δ.1)) h).2 : ℝ) : ℂ) *
              chainPhase D eP f ξ δ.1 (2 * R) le_rfl h := by
        unfold traceHistories
        rw [hst0_eq] at hcongr ⊢
        rw [hcongr.1]
        refine Finset.sum_congr rfl (fun ch _ => ?_)
        have hc := hcongr.2 ch
        rw [hc.1, hc.2]
      dsimp only
      rw [hsum_ch]
      generalize (∑ h ∈ traceHistories (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists δ.1)
          (card_walkLists_zero_le D δ.1) hstep_δ (fun p j => projLineOf p.1 (D.walkZ δ.1 j)),
        (((evalChain (K * (J + 1)) K (2 * R) cap (D.walkLists δ.1) hstep_δ
          (fun p j => projLineOf p.1 (D.walkZ δ.1 j)) (D.eta' R) D.V_primeUnit ν ϑ le_rfl
          (initState (K * (J + 1)) K (2 * R) cap p₀ (D.walkLists δ.1 0) (card_walkLists_zero_le D δ.1)) h).2 : ℝ) : ℂ) *
          chainPhase D eP f ξ δ.1 (2 * R) le_rfl h) = S
      rw [hwt_c, hL0, hδ0]
      ring
    rw [Finset.sum_congr rfl hper_s0]
    have hmaps : ∀ γ ∈ validWalks, γ 0 ∈ D.rootFiber := fun γ hγ =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2.1
    -- Reassemble fiberwise sum over `γ 0 ∈ D.rootFiber`
    rw [← Finset.sum_fiberwise_of_maps_to (s := validWalks.attach) (t := D.rootFiber)
      (g := fun γ => γ.1 0) (fun γ _ => hmaps γ.1 γ.2)]
    refine Finset.sum_congr rfl (fun s₀ _ => ?_)
    refine Finset.sum_bij
      (fun γ _ => ⟨γ.1, (Finset.mem_filter.mp γ.2).1⟩)
      (fun γ _ => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp γ.2).2⟩)
      (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun γ hγ => ⟨⟨γ.1, Finset.mem_filter.mpr ⟨γ.2, (Finset.mem_filter.mp hγ).2⟩⟩,
        Finset.mem_attach _ _, Subtype.ext rfl⟩)
      (fun _ _ => rfl)
  rw [hrhs_walk]
  -- Step 3: Compare `∑ wh ∈ reflectedHistories` with `∑ γ ∈ validWalks.attach` (dropping `pureGeomWalkWeight = 0`)!
  let surv := (D.allClosedWalks R).filter (fun γ => D.pureGeomWalkWeight R p3 γ ≠ 0)
  have hsurv_sub : surv ⊆ validWalks := by
    intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hcl, hnz⟩
    refine Finset.mem_filter.mpr ⟨hcl, fun k => ?_⟩
    rw [← walkLists_eq_stateList, ← walkLists_eq_stateList]
    exact card_walkLists_step_sdiff_le D hnz k
  unfold reflectedHistories
  rw [Finset.sum_biUnion]
  · -- First restrict RHS `validWalks.attach` to `surv` (terms with `pureGeomWalkWeight = 0` vanish!)
    symm
    rw [← Finset.sum_filter_of_ne (p := fun γ : {γ // γ ∈ validWalks} => D.pureGeomWalkWeight R p3 γ.1 ≠ 0)]
    · refine Finset.sum_bij
        (fun γ hγ => ⟨γ.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp γ.2).1, (Finset.mem_filter.mp hγ).2⟩⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun γ _ => ⟨⟨γ.1, hsurv_sub γ.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp γ.2).2⟩, Subtype.ext rfl⟩)
        (fun γ hγ => ?_)
      have hnz : D.pureGeomWalkWeight R p3 γ.1 ≠ 0 := (Finset.mem_filter.mp hγ).2
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      unfold reflectedCoeff reflectedActive reflectedValue traceCoeff
      simp only [dif_pos hnz]
      rw [trace_phase_eq_init_mul_chainPhase D p₀ ν ϑ eP f ξ γ.1 _ h]
      push_cast; ring
    · intro γ _ hne
      by_contra h0
      apply hne; simp [h0]
  · intro γ₁ _ γ₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro wh hw1 hw2
    rcases Finset.mem_image.mp hw1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hw2 with ⟨_, _, heq⟩
    exact hne (Subtype.ext (Prod.mk.inj heq).1.symm)

end QuotientBridge

/-! ## Section 5: Low-Rank Sum Bound (`hLow_sum`) & Complete Proposition 4.4 Assembly -/

section LowRankAndAssembly

/-- Operator-norm bound list matching `symChainOps` step-by-step. -/
private def symChainBounds {R cap : ℕ} (f : Parents (reflectedSlotCount K J R cap))
    (B_G B_O B_unmod : ℝ) : (rem : ℕ) → rem ≤ 2 * R → List ℝ
  | 0, _ => [B_G]
  | r + 1, hr =>
      let k : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
      B_G :: (if k ∈ modEdges (K := K) (J := J) f then B_O else B_unmod) ::
        symChainBounds f B_G B_O B_unmod r (by omega)

private lemma symChainOps_length_eq_bounds {R cap M : ℕ} (p3 : ℝ × ℝ × ℝ)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) (eP : D.PrimeElt ≃ Fin M)
    (f : Parents (reflectedSlotCount K J R cap))
    (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M)
    (B_G B_O B_unmod : ℝ) :
    ∀ (rem : ℕ) (hr : rem ≤ 2 * R),
      (symChainOps D p3 ν ϑ eP f ξ rem hr).length =
        (symChainBounds (K := K) (J := J) f B_G B_O B_unmod rem hr).length := by
  intro rem
  induction rem with
  | zero => intro hr; rfl
  | succ r ih =>
    intro hr
    simp only [symChainOps, symChainBounds, List.length_cons, ih (by omega)]

open Classical in
/-- **Per-Forest Operator-Chain Bound:**
For every parent forest `f : Parents (reflectedSlotCount K J R cap)`, the compatible reflected
history sum is bounded by `B_G^(2R+1) * b_norm_sq * B_O^(|modEdges f|) * B_unmod^(2R - |modEdges f|)`. -/
theorem reflected_forest_operator_bound {R cap : ℕ} (p3 : ℝ × ℝ × ℝ)
    (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) (ϑ : ℝˣ) (p₀ : D.PrimeElt)
    {v₀ η_max V_min S_tot S_band K_geom_row B_unmod : ℝ}
    (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hη_le : ∀ j : Fin (2 * R + 1), |D.eta' R j| ≤ η_max)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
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
    (hBunmod_nn : 0 ≤ B_unmod)
    (hUnmod : ∀ (k : Fin (2 * R)) (v : SymState D cap → ℂ),
      wNorm (muSym D ν) (symO D p3 ν ϑ k v) ≤ B_unmod * wNorm (muSym D ν) v)
    (f : Parents (reflectedSlotCount K J R cap)) :
    let B_G : ℝ := Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
    let B_O : ℝ := K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K
    let b_norm_sq : ℝ := ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p
    |∑ wh ∈ reflectedHistories D R p3 cap p₀ with
        compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
          (reflectedValue D R p3 cap p₀ ν ϑ wh),
        reflectedCoeff D R p3 cap p₀ ν ϑ wh| ≤
      B_G ^ (2 * R + 1) * b_norm_sq *
        B_O ^ (modEdges (K := K) (J := J) f).card *
        B_unmod ^ (2 * R - (modEdges (K := K) (J := J) f).card) := by
  classical
  intro B_G B_O b_norm_sq
  let M := Fintype.card D.PrimeElt
  let eP : D.PrimeElt ≃ Fin M := Fintype.equivFin D.PrimeElt
  have hM_pos : 0 < M := Fintype.card_pos_iff.mpr ⟨p₀⟩
  have hBG_nn : 0 ≤ B_G := le_of_lt (Real.exp_pos _)
  have hBO_nn : 0 ≤ B_O := by dsimp [B_O]; positivity
  -- Prove nonnegativity, product, and operator-norm hypotheses by induction on `rem`
  have hbounds_props : ∀ (rem : ℕ) (hr : rem ≤ 2 * R)
      (ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M),
      (∀ c ∈ symChainBounds (K := K) (J := J) f B_G B_O B_unmod rem hr, 0 ≤ c) ∧
      (symChainBounds (K := K) (J := J) f B_G B_O B_unmod rem hr).prod =
        B_G ^ (rem + 1) *
          B_O ^ ((modEdges (K := K) (J := J) f).filter (fun k => 2 * R - rem ≤ k.1)).card *
          B_unmod ^ (rem - ((modEdges (K := K) (J := J) f).filter (fun k => 2 * R - rem ≤ k.1)).card) ∧
      (∀ (i : ℕ) (hi : i < (symChainOps D p3 ν ϑ eP f ξ rem hr).length) (v : SymState D cap → ℂ),
        wNorm (muSym D ν) ((symChainOps D p3 ν ϑ eP f ξ rem hr)[i] v) ≤
          (symChainBounds (K := K) (J := J) f B_G B_O B_unmod rem hr)[i]'(
            (symChainOps_length_eq_bounds D p3 ν ϑ eP f ξ B_G B_O B_unmod rem hr) ▸ hi) *
            wNorm (muSym D ν) v) := by
    intro rem
    induction rem with
    | zero =>
      intro hr ξ
      have hemp : (modEdges (K := K) (J := J) f).filter (fun k => 2 * R ≤ k.1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro k _; have := k.2; omega
      refine ⟨fun c hc => by simp only [symChainBounds, List.mem_singleton] at hc; exact hc ▸ hBG_nn,
        by simp [symChainBounds, hemp], ?_⟩
      intro i hi v
      have hi0 : i = 0 := by simp [symChainOps] at hi; omega
      subst hi0
      exact symG_mod_norm_le D ν ϑ hν (Fin.last (2 * R)) _ (norm_gFactor_le_one D eP f ξ _)
        hv₀ (hη_le _) hStot (hschur _) v
    | succ r ih =>
      intro hr ξ
      have hih := ih (by omega) ξ
      let j : Fin (2 * R + 1) := ⟨2 * R - (r + 1), by omega⟩
      let k : Fin (2 * R) := ⟨2 * R - (r + 1), by omega⟩
      have hnn : ∀ c ∈ symChainBounds (K := K) (J := J) f B_G B_O B_unmod (r + 1) hr, 0 ≤ c := by
        intro c hc
        simp only [symChainBounds, List.mem_cons] at hc
        rcases hc with rfl | rfl | hrest
        · exact hBG_nn
        · split_ifs <;> assumption
        · exact hih.1 c hrest
      have hcard_step :
          ((modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - (r + 1) ≤ k'.1)).card =
            ((modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - r ≤ k'.1)).card +
              if k ∈ modEdges (K := K) (J := J) f then 1 else 0 := by
        have hnot : k ∉ (modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - r ≤ k'.1) := by
          simp only [Finset.mem_filter, k]; omega
        by_cases hk : k ∈ modEdges (K := K) (J := J) f
        · rw [if_pos hk]
          have hins : (modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - (r + 1) ≤ k'.1) =
              insert k ((modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - r ≤ k'.1)) := by
            ext k'; simp only [Finset.mem_filter, Finset.mem_insert, k]
            constructor
            · rintro ⟨hm, hge⟩
              by_cases heq : k'.1 = 2 * R - (r + 1)
              · left; exact Fin.ext heq
              · right; exact ⟨hm, by omega⟩
            · rintro (rfl | ⟨hm, hge⟩)
              · exact ⟨hk, le_rfl⟩
              · exact ⟨hm, by omega⟩
          rw [hins, Finset.card_insert_of_notMem hnot]
        · rw [if_neg hk, add_zero]
          congr 1; ext k'; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hm, hge⟩
            refine ⟨hm, ?_⟩
            have hne : k'.1 ≠ 2 * R - (r + 1) := fun h => hk ((Fin.ext h : k' = k) ▸ hm)
            omega
          · rintro ⟨hm, hge⟩; exact ⟨hm, by omega⟩
      have hcard_le_r : ((modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - r ≤ k'.1)).card ≤ r := by
        have hsub : (modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - r ≤ k'.1) ⊆
            (Finset.univ : Finset (Fin (2 * R))).filter (fun k' => 2 * R - r ≤ k'.1) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        have hcard_u : ((Finset.univ : Finset (Fin (2 * R))).filter (fun k' => 2 * R - r ≤ k'.1)).card = r := by
          have himg : (Finset.univ : Finset (Fin (2 * R))).filter (fun k' => 2 * R - r ≤ k'.1) =
              (Finset.univ : Finset (Fin r)).image (fun i => ⟨2 * R - r + i.1, by omega⟩) := by
            ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hge; exact ⟨⟨k'.1 - (2 * R - r), by omega⟩, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨i, rfl⟩; dsimp; omega
          rw [himg, Finset.card_image_of_injective _ (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
          simp
        exact (Finset.card_le_card hsub).trans (le_of_eq hcard_u)
      have hprod :
          (symChainBounds (K := K) (J := J) f B_G B_O B_unmod (r + 1) hr).prod =
            B_G ^ (r + 1 + 1) *
              B_O ^ ((modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - (r + 1) ≤ k'.1)).card *
              B_unmod ^ (r + 1 - ((modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - (r + 1) ≤ k'.1)).card) := by
        simp only [symChainBounds, List.prod_cons]
        rw [hih.2.1, hcard_step]
        by_cases hk : k ∈ modEdges (K := K) (J := J) f
        · rw [if_pos hk, if_pos hk]
          have hsub : r + 1 - (((modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - r ≤ k'.1)).card + 1) =
              r - ((modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - r ≤ k'.1)).card := by omega
          rw [hsub, pow_succ B_G (r + 1), pow_succ B_O _]; ring
        · rw [if_neg hk, if_neg hk, add_zero]
          have hsub : r + 1 - ((modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - r ≤ k'.1)).card =
              (r - ((modEdges (K := K) (J := J) f).filter (fun k' => 2 * R - r ≤ k'.1)).card) + 1 := by omega
          rw [hsub, pow_succ B_G (r + 1), pow_succ B_unmod _]; ring
      refine ⟨hnn, hprod, ?_⟩
      intro i hi v
      rcases i with _ | i
      · exact symG_mod_norm_le D ν ϑ hν j _ (norm_gFactor_le_one D eP f ξ j)
          hv₀ (hη_le j) hStot (hschur j) v
      · rcases i with _ | i
        · dsimp only [symChainOps, symChainBounds, List.getElem_cons_succ, List.getElem_cons_zero]
          by_cases hk : k ∈ modEdges (K := K) (J := J) f
          · rw [if_pos hk]
            exact symO_mod_norm_le D p3 ν ϑ hν k (oFactor D eP f ξ k)
              (norm_oFactor_le_one D eP f ξ k) hv₀ hϑ hVmin_pos hVmin hSband hKgeom_nn
              hKgeom_fwd hKgeom_adj v
          · rw [if_neg hk, symOKernel_oFactor_eq_symO D (cap := cap) p3 ν ϑ eP f ξ hk]
            exact hUnmod k v
        · exact hih.2.2 i (by simp only [symChainOps, List.length_cons] at hi; omega) v
  -- Apply `reflected_compatible_sum_eq_fourier_wInner` and `operator_chain_inner_le_two` for each `ξ`!
  have hbridge := reflected_compatible_sum_eq_fourier_wInner D p3 ν hν ϑ p₀ f
  have hmod_all : (modEdges (K := K) (J := J) f).filter (fun k => 2 * R - 2 * R ≤ k.1) =
      modEdges (K := K) (J := J) f := by
    ext k; simp
  have hper_ξ : ∀ ξ : {c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M,
      ‖wInner (muSym D ν) (bInit D p3 p₀ eP f ξ)
        ((symChainOps D p3 ν ϑ eP f ξ (2 * R) le_rfl).foldr (fun A acc => A acc) (bEnd D p3 cap))‖ ≤
      B_G ^ (2 * R + 1) * b_norm_sq *
        B_O ^ (modEdges (K := K) (J := J) f).card *
        B_unmod ^ (2 * R - (modEdges (K := K) (J := J) f).card) := by
    intro ξ
    have hp := hbounds_props (2 * R) le_rfl ξ
    have hch := operator_chain_inner_le_two (muSym D ν) (fun x => le_of_lt (muSym_pos D ν hν x))
      (symChainOps D p3 ν ϑ eP f ξ (2 * R) le_rfl)
      (symChainBounds (K := K) (J := J) f B_G B_O B_unmod (2 * R) le_rfl)
      (symChainOps_length_eq_bounds D p3 ν ϑ eP f ξ B_G B_O B_unmod (2 * R) le_rfl)
      hp.1 (fun i hi v => hp.2.2 i hi v) (bInit D p3 p₀ eP f ξ) (bEnd D p3 cap)
    rw [hp.2.1, hmod_all] at hch
    have hb_le : wNorm (muSym D ν) (bInit D p3 p₀ eP f ξ) * wNorm (muSym D ν) (bEnd D p3 cap) ≤ b_norm_sq := by
      have h1 := wNorm_bInit_le_wNorm_bEnd D p3 ν hν p₀ eP f ξ
      have h2 := wNormSq_bEnd_le_rootFiber_sum D p3 ν hν cap
      calc
        wNorm (muSym D ν) (bInit D p3 p₀ eP f ξ) * wNorm (muSym D ν) (bEnd D p3 cap)
            ≤ wNorm (muSym D ν) (bEnd D p3 cap) * wNorm (muSym D ν) (bEnd D p3 cap) :=
              mul_le_mul_of_nonneg_right h1 (wNorm_nonneg _ _)
        _ = wNormSq (muSym D ν) (bEnd D p3 cap) :=
              Real.mul_self_sqrt (wNormSq_nonneg (fun x => le_of_lt (muSym_pos D ν hν x)) _)
        _ ≤ b_norm_sq := h2
    have hprod_nn : 0 ≤ B_G ^ (2 * R + 1) * B_O ^ (modEdges (K := K) (J := J) f).card *
        B_unmod ^ (2 * R - (modEdges (K := K) (J := J) f).card) := by positivity
    calc
      _ ≤ (B_G ^ (2 * R + 1) * B_O ^ (modEdges (K := K) (J := J) f).card *
            B_unmod ^ (2 * R - (modEdges (K := K) (J := J) f).card)) *
            (wNorm (muSym D ν) (bInit D p3 p₀ eP f ξ) * wNorm (muSym D ν) (bEnd D p3 cap)) := by
            linarith [hch]
      _ ≤ (B_G ^ (2 * R + 1) * B_O ^ (modEdges (K := K) (J := J) f).card *
            B_unmod ^ (2 * R - (modEdges (K := K) (J := J) f).card)) * b_norm_sq :=
            mul_le_mul_of_nonneg_left hb_le hprod_nn
      _ = _ := by ring
  -- Take `‖·‖` on both sides of `hbridge` and cancel `M ^ rank f`!
  have hnorm_lhs :
      |∑ wh ∈ reflectedHistories D R p3 cap p₀ with
          compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
            (reflectedValue D R p3 cap p₀ ν ϑ wh),
          reflectedCoeff D R p3 cap p₀ ν ϑ wh| =
      ‖(((∑ wh ∈ reflectedHistories D R p3 cap p₀ with
          compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
            (reflectedValue D R p3 cap p₀ ν ϑ wh),
          reflectedCoeff D R p3 cap p₀ ν ϑ wh : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_lhs, hbridge, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hcard_ξ : Fintype.card ({c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M) =
      M ^ rank f := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; rfl
  have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ rank f := pow_pos (Nat.cast_pos.mpr hM_pos) _
  calc
    ((M : ℝ) ^ rank f)⁻¹ * ‖∑ ξ, wInner _ _ _‖
        ≤ ((M : ℝ) ^ rank f)⁻¹ * ∑ ξ, ‖wInner _ _ _‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((M : ℝ) ^ rank f)⁻¹ * ∑ _ξ : ({c : Fin (reflectedSlotCount K J R cap) // c ∈ children f} → Fin M),
          (B_G ^ (2 * R + 1) * b_norm_sq *
            B_O ^ (modEdges (K := K) (J := J) f).card *
            B_unmod ^ (2 * R - (modEdges (K := K) (J := J) f).card)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ξ _ => hper_ξ ξ)) (by positivity)
    _ = ((M : ℝ) ^ rank f)⁻¹ * ((M : ℝ) ^ rank f *
          (B_G ^ (2 * R + 1) * b_norm_sq *
            B_O ^ (modEdges (K := K) (J := J) f).card *
            B_unmod ^ (2 * R - (modEdges (K := K) (J := J) f).card))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_ξ]; push_cast; rfl
    _ = _ := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hMpow_pos), one_mul]

open Classical in
/-- **Main Low-Rank Sum Bound (`hLow_sum` in `ReflectedOperatorWalkMoment.lean`):**
Sums `reflected_forest_operator_bound` over all `f : Parents n` with `rank f < κ₀` using
`card_modEdges_le` (`≤ 2κ`) and `ActiveSelection.card_rank_le` (`≤ n^{2κ}`), matching `hLow_sum`
character-for-character with `C_G = B_G` and `B_card = (reflectedSlotCount K J R cap : ℝ)`. -/
theorem reflected_low_rank_sum_le {R cap κ₀ : ℕ} (p3 : ℝ × ℝ × ℝ)
    (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) (ϑ : ℝˣ) (p₀ : D.PrimeElt)
    {v₀ η_max V_min S_tot S_band K_geom_row L G C_star : ℝ}
    (hL : 1 ≤ L) (hG : 0 ≤ G) (hCs : 0 ≤ C_star)
    (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (hη_le : ∀ j : Fin (2 * R + 1), |D.eta' R j| ≤ η_max)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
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
    (hBO_le : K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K ≤ L ^ C_star)
    (hUnmod : ∀ (k : Fin (2 * R)) (v : SymState D cap → ℂ),
      wNorm (muSym D ν) (symO D p3 ν ϑ k v) ≤ L ^ (-G) * wNorm (muSym D ν) v) :
    let B_G : ℝ := Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
    let b_norm_sq : ℝ := ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p
    let n : ℕ := reflectedSlotCount K J R cap
    let term : Parents n → ℝ := fun f =>
      (-1 : ℝ) ^ rank f *
        ∑ wh ∈ reflectedHistories D R p3 cap p₀ with
            compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
              (reflectedValue D R p3 cap p₀ ν ϑ wh),
          reflectedCoeff D R p3 cap p₀ ν ϑ wh
    |∑ f : Parents n with rank f < κ₀, term f| ≤
      B_G ^ (2 * R + 1) * b_norm_sq *
        ∑ κ ∈ Finset.range κ₀, (n : ℝ) ^ (2 * κ) *
          L ^ (-(G * (2 * (R : ℝ) - 2 * (κ : ℝ))) + 2 * C_star * (κ : ℝ)) := by
  classical
  intro B_G b_norm_sq n term
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hBG_nn : 0 ≤ B_G := le_of_lt (Real.exp_pos _)
  have hb_nn : 0 ≤ b_norm_sq :=
    Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun p _ => le_of_lt (hν p)))
  have hBO_nn : 0 ≤ K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K := by
    positivity
  have hBunmod_nn : 0 ≤ L ^ (-G) := Real.rpow_nonneg (le_of_lt hL_pos) _
  -- Triangle inequality + group by `κ = rank f ∈ Finset.range κ₀`
  have htri :
      |∑ f : Parents n with rank f < κ₀, term f| ≤
        ∑ f : Parents n with rank f < κ₀,
          B_G ^ (2 * R + 1) * b_norm_sq *
            L ^ (-(G * (2 * (R : ℝ) - 2 * (rank f : ℝ))) + 2 * C_star * (rank f : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun f _ => ?_))
    dsimp only [term]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hfor := reflected_forest_operator_bound D p3 ν hν ϑ p₀
      hv₀ hϑ hη_le hVmin_pos hVmin hStot hSband hschur hKgeom_nn hKgeom_fwd hKgeom_adj
      hBunmod_nn hUnmod f
    refine hfor.trans ?_
    rw [mul_assoc (B_G ^ (2 * R + 1) * b_norm_sq)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (pow_nonneg hBG_nn _) hb_nn)
    let m_f := (modEdges (K := K) (J := J) f).card
    have hm_le_2R : m_f ≤ 2 * R := by
      have := Finset.card_le_univ (modEdges (K := K) (J := J) f)
      simpa using this
    have hm_le_2k : m_f ≤ 2 * rank f := card_modEdges_le f
    have hpow_O : (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K) ^ m_f ≤
        L ^ (C_star * (m_f : ℝ)) := by
      calc
        _ ≤ (L ^ C_star) ^ m_f := pow_le_pow_left₀ hBO_nn hBO_le m_f
        _ = L ^ (C_star * (m_f : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
    have hpow_unmod : (L ^ (-G)) ^ (2 * R - m_f) = L ^ ((-G) * ((2 * R - m_f : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
    have hexp_le :
        C_star * (m_f : ℝ) + (-G) * ((2 * R - m_f : ℕ) : ℝ) ≤
          -(G * (2 * (R : ℝ) - 2 * (rank f : ℝ))) + 2 * C_star * (rank f : ℝ) := by
      have hcast_sub : ((2 * R - m_f : ℕ) : ℝ) = 2 * (R : ℝ) - (m_f : ℝ) := by
        rw [Nat.cast_sub hm_le_2R]; push_cast; rfl
      have hm_le_2k_r : (m_f : ℝ) ≤ 2 * (rank f : ℝ) := by exact_mod_cast hm_le_2k
      rw [hcast_sub]
      nlinarith
    calc
      (K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K) ^ m_f *
          (L ^ (-G)) ^ (2 * R - m_f)
          ≤ L ^ (C_star * (m_f : ℝ)) * L ^ ((-G) * ((2 * R - m_f : ℕ) : ℝ)) := by
            rw [hpow_unmod]
            exact mul_le_mul_of_nonneg_right hpow_O (Real.rpow_nonneg (le_of_lt hL_pos) _)
      _ = L ^ (C_star * (m_f : ℝ) + (-G) * ((2 * R - m_f : ℕ) : ℝ)) := (Real.rpow_add hL_pos _ _).symm
      _ ≤ L ^ (-(G * (2 * (R : ℝ) - 2 * (rank f : ℝ))) + 2 * C_star * (rank f : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hL hexp_le
  refine htri.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Parents n)).filter (fun f => rank f < κ₀))
    (t := Finset.range κ₀) (g := rank)
    (fun f hf => Finset.mem_range.mpr (Finset.mem_filter.mp hf).2)]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun κ hκ => ?_)
  have hfib_eq :
      ((Finset.univ : Finset (Parents n)).filter (fun f => rank f < κ₀)).filter (fun f => rank f = κ) =
        (Finset.univ : Finset (Parents n)).filter (fun f => rank f = κ) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ Finset.mem_range.mp hκ, h⟩⟩
  rw [hfib_eq]
  have hcongr :
      (∑ f ∈ (Finset.univ : Finset (Parents n)).filter (fun f => rank f = κ),
        B_G ^ (2 * R + 1) * b_norm_sq *
          L ^ (-(G * (2 * (R : ℝ) - 2 * (rank f : ℝ))) + 2 * C_star * (rank f : ℝ))) =
      (((Finset.univ : Finset (Parents n)).filter (fun f => rank f = κ)).card : ℝ) *
        (B_G ^ (2 * R + 1) * b_norm_sq *
          L ^ (-(G * (2 * (R : ℝ) - 2 * (κ : ℝ))) + 2 * C_star * (κ : ℝ))) := by
    calc
      _ = ∑ _f ∈ (Finset.univ : Finset (Parents n)).filter (fun f => rank f = κ),
            (B_G ^ (2 * R + 1) * b_norm_sq *
              L ^ (-(G * (2 * (R : ℝ) - 2 * (κ : ℝ))) + 2 * C_star * (κ : ℝ))) :=
            Finset.sum_congr rfl (fun f hf => by rw [(Finset.mem_filter.mp hf).2])
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hcongr]
  have hcard : (((Finset.univ : Finset (Parents n)).filter (fun f => rank f = κ)).card : ℝ) ≤
      (n : ℝ) ^ (2 * κ) := by
    exact_mod_cast card_rank_le n κ
  calc
    _ ≤ (n : ℝ) ^ (2 * κ) *
          (B_G ^ (2 * R + 1) * b_norm_sq *
            L ^ (-(G * (2 * (R : ℝ) - 2 * (κ : ℝ))) + 2 * C_star * (κ : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (mul_nonneg (pow_nonneg hBG_nn _) hb_nn) (Real.rpow_nonneg (le_of_lt hL_pos) _))
    _ = _ := by ring

/-- **Low-Rank Budget Check (`hLow_budget` in `prop44_return_moment_assembly`):**
Given `L ≥ 1`, `C_G ≤ L ^ δ_G` (`0 ≤ δ_G`), `B_card ≤ L ^ δ_B`, `κ₀ ≤ L ^ (2 * R * δ_κ)` (or directly
`(κ₀ : ℝ) ≤ L ^ (R * δ_κ)`), and `(2 R + 1) * δ_G + R * δ_κ + κ₀ * (2 δ_B + 2(G + C_*)) ≤ 2 R (G - E_mom)`,
verifies `C_G ^ (2 * R + 1) * κ₀ * (B_card ^ 2 * L ^ (2 * (G + C_*))) ^ κ₀ ≤ L ^ (2 * R * (G - E_mom))`! -/
theorem low_rank_budget_of_exp_bound {R κ₀ : ℕ}
    {L G E_mom C_star C_G B_card δ_G δ_B δ_κ : ℝ}
    (hL : 1 ≤ L) (hCG_nn : 0 ≤ C_G) (hB_nn : 0 ≤ B_card)
    (hCG_le : C_G ≤ L ^ δ_G) (hB_le : B_card ≤ L ^ δ_B)
    (hκ₀_le : (κ₀ : ℝ) ≤ L ^ ((R : ℝ) * δ_κ))
    (hexp : (2 * (R : ℝ) + 1) * δ_G + (R : ℝ) * δ_κ +
        (κ₀ : ℝ) * (2 * δ_B + 2 * (G + C_star)) ≤ 2 * (R : ℝ) * (G - E_mom)) :
    C_G ^ (2 * R + 1) * (κ₀ : ℝ) *
        (B_card ^ 2 * L ^ (2 * (G + C_star))) ^ κ₀ ≤
      L ^ (2 * (R : ℝ) * (G - E_mom)) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have h1 : C_G ^ (2 * R + 1) ≤ L ^ ((2 * (R : ℝ) + 1) * δ_G) := by
    calc
      C_G ^ (2 * R + 1) ≤ (L ^ δ_G) ^ (2 * R + 1) := pow_le_pow_left₀ hCG_nn hCG_le _
      _ = L ^ (δ_G * ((2 * R + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
      _ = L ^ ((2 * (R : ℝ) + 1) * δ_G) := by congr 1; push_cast; ring
  have h2 : (B_card ^ 2 * L ^ (2 * (G + C_star))) ^ κ₀ ≤
      L ^ ((κ₀ : ℝ) * (2 * δ_B + 2 * (G + C_star))) := by
    have hB2 : B_card ^ 2 ≤ L ^ (2 * δ_B) := by
      calc
        B_card ^ 2 ≤ (L ^ δ_B) ^ 2 := pow_le_pow_left₀ hB_nn hB_le 2
        _ = L ^ (δ_B * ((2 : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
        _ = L ^ (2 * δ_B) := by congr 1; push_cast; ring
    have hbase : B_card ^ 2 * L ^ (2 * (G + C_star)) ≤ L ^ (2 * δ_B + 2 * (G + C_star)) := by
      rw [Real.rpow_add hL_pos]
      exact mul_le_mul_of_nonneg_right hB2 (Real.rpow_nonneg (le_of_lt hL_pos) _)
    calc
      (B_card ^ 2 * L ^ (2 * (G + C_star))) ^ κ₀
          ≤ (L ^ (2 * δ_B + 2 * (G + C_star))) ^ κ₀ :=
            pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hL_pos) _)) hbase κ₀
      _ = L ^ ((2 * δ_B + 2 * (G + C_star)) * (κ₀ : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
      _ = L ^ ((κ₀ : ℝ) * (2 * δ_B + 2 * (G + C_star))) := by congr 1; ring
  calc
    C_G ^ (2 * R + 1) * (κ₀ : ℝ) * (B_card ^ 2 * L ^ (2 * (G + C_star))) ^ κ₀
        ≤ (L ^ ((2 * (R : ℝ) + 1) * δ_G) * L ^ ((R : ℝ) * δ_κ)) *
            L ^ ((κ₀ : ℝ) * (2 * δ_B + 2 * (G + C_star))) := by
          refine mul_le_mul (mul_le_mul h1 hκ₀_le (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hL_pos) _))
            h2 (pow_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hL_pos) _)) _)
            (mul_nonneg (Real.rpow_nonneg (le_of_lt hL_pos) _) (Real.rpow_nonneg (le_of_lt hL_pos) _))
    _ = L ^ ((2 * (R : ℝ) + 1) * δ_G + (R : ℝ) * δ_κ + (κ₀ : ℝ) * (2 * δ_B + 2 * (G + C_star))) := by
          rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
    _ ≤ L ^ (2 * (R : ℝ) * (G - E_mom)) := Real.rpow_le_rpow_of_exponent_le hL hexp

/-- **Explicit `K = 26` (`Ω = 27`) Low-Rank Parameter Check:**
At `G = 5.8`, `E_mom = 5.75` (`G - E_mom = 1/20`), `C_* = 48`, `δ_B = 3/2` (`b + γ_M = 1.494 < 3/2`),
verifies that `2 * δ_B + 2 * (G + C_*) = 553 / 5 = 110.6`, leaving strict room `2 * (G - E_mom) = 1/10`
for `O(1)` `C_G` (`δ_G = o(1)`), `κ₀ = O(R log L / L^{a_min})` (`κ₀ / R = o(1)`), and `log κ₀ / (R log L) = o(1)`. -/
theorem omega27_low_rank_parameters_check :
    let G : ℚ := 58 / 10
    let E_mom : ℚ := 575 / 100
    let C_star : ℚ := 48
    let δ_B : ℚ := 3 / 2
    G - E_mom = 1 / 20 ∧
    2 * (G - E_mom) = 1 / 10 ∧
    2 * δ_B + 2 * (G + C_star) = 553 / 5 := by
  norm_num

open Classical in
/-- **Complete End-to-End Proposition 4.4 Return-Moment Assembly (`K = 26`, `G = 5.8`, `E_mom = 5.75`):**
Wires ALL FOUR formal modules together:
1. `operator_MR_ref_eq_rank_split_add_firstExcess` (`CappedHistorySlotExpansion`),
2. `reflected_low_rank_sum_le` (`LowRankOperatorChain`),
3. `reflected_high_rank_tail_le` (`HighRankRowBound`),
4. `reflected_first_excess_tail_le` (`FirstExcessMemoryTail`),
5. `derive_hM_bd_for_rootToIntegral2R` (`ReflectedOperatorWalkMoment`),
to prove the exact pointwise local return-moment bound
`∀ p3 ∈ box3, |D.M_ref_walk R p3| ≤ (3 + b_norm_sq) * L ^ (-(2 * R * 5.75))`
required as `hM_bd` in `RootToIntegral2R.discharge_hroot_le_omega27` and
`RootToIntegral2R.conservative_minor_arc_RE1_omega27_concrete`!

The ONLY analytic operator input remaining is `hUnmod`: the unmodified single-edge spectral norm
`‖symO k‖_{L²(μ)} ≤ L ^ (-5.8)` on `SymState D cap` (plus the elementary Schur/geometric/budget
inequalities at the dyad parameters). -/
theorem proposition44_reflected_MR_walk_bound {R cap κ₀ : ℕ} (hR : 1 ≤ R)
    (ϑ : ℝˣ) (p₀ : D.PrimeElt)
    {L C_star β v₀ η_max V_max V_min S_tot S_band Δ_atom K_geom_row : ℝ}
    (hL : 1 ≤ L) (hCs : 0 ≤ C_star) (hβ : 1 < β) (hv₀ : 1 ≤ v₀) (hϑ : |(ϑ : ℝ)| ≤ 1)
    -- Punctured-band positivity `0 < b'_p ≤ 1`
    (hbp_lt : ∀ p : D.PrimeElt, ∑ j : Fin (2 * R + 1), D.eta' R j < (p.1 : ℝ) + 1)
    -- Vertex damping, band mass, prime-sum, and Schur hypotheses for `ν p = (V_p (p+1) b'_p)⁻¹`
    (hη_le : ∀ j : Fin (2 * R + 1), |D.eta' R j| ≤ η_max) (hη_nn : 0 ≤ η_max)
    (hV_le : ∀ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| ≤ V_max) (hV_nn : 0 ≤ V_max)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hStot :
      let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
      let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
      ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ S_tot)
    (hStot_nn : 0 ≤ S_tot)
    (hSband :
      let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
      let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
      ∀ i : Fin K,
        ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band)
    (hΔ :
      let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
      let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
      ∀ p : D.PrimeElt, |ν p| ≤ Δ_atom)
    (hΔ_nn : 0 ≤ Δ_atom)
    (hschur : ∀ j : Fin (2 * R + 1),
      |1 - D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2 + |D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / v₀ ≤ 1)
    -- Geometric row/column kernel bounds (discharged by `pureGeomKernel_row_sum_le`)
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
    -- Per-step crude bound `≤ L^{C_*}` and high-rank / first-excess / low-rank parameter budgets
    (hSlot_pos : 1 ≤ reflectedSlotCount K J R cap)
    (hBO_le : K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K ≤ L ^ C_star)
    (hHigh_pref :
      let B_init : ℝ := S_band ^ (K * (J + 1))
      let B_G : ℝ := Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
      let B_O : ℝ := K_geom_row * (1 + v₀) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K
      B_init * B_G ^ (2 * R + 1) * B_O ^ (2 * R) ≤ L ^ (C_star * (2 * (R : ℝ) + 1)))
    (hq_half :
      let n : ℕ := reflectedSlotCount K J R cap
      let C_con : ℝ := max 1 (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * V_max)
      (n : ℝ) ^ 2 * C_con * Δ_atom ≤ 1 / 2)
    (hHigh_budget :
      let n : ℕ := reflectedSlotCount K J R cap
      let C_con : ℝ := max 1 (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * V_max)
      L ^ (C_star * (2 * (R : ℝ) + 1)) * ((n : ℝ) ^ 2 * C_con * Δ_atom) ^ κ₀ ≤
        L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))))
    (hEmem_budget :
      let v_big : ℝ := β * Real.exp 1 * v₀
      let B_init : ℝ := S_band ^ (K * (J + 1))
      let B_G_big : ℝ := Real.exp (v_big * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
      let B_O_full : ℝ := K_geom_row * (1 + v_big) ^ K * (max 1 (S_band + V_min⁻¹)) ^ K *
        (2 * (4 * (K : ℝ) * (R : ℝ)) ^ K)
      let B_O_keep : ℝ := K_geom_row * (1 + v_big) ^ K * (max 1 (S_band + (cap : ℝ) * V_min⁻¹)) ^ K
      (4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * B_init * B_G_big ^ (2 * R + 1) * (max B_O_full B_O_keep) ^ (2 * R) ≤
        L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))))
    (hLow_budget :
      let n : ℕ := reflectedSlotCount K J R cap
      let B_G : ℝ := Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
      B_G ^ (2 * R + 1) * (κ₀ : ℝ) *
        ((n : ℝ) ^ 2 * L ^ (2 * ((5.8 : ℝ) + C_star))) ^ κ₀ ≤
        L ^ (2 * (R : ℝ) * ((5.8 : ℝ) - (5.75 : ℝ))))
    -- THE SINGLE REMAINING ANALYTIC OPERATOR HYPOTHESIS: unmodified edge spectral norm `‖symO k‖ ≤ L^(-5.8)`
    (hUnmod : ∀ p3 ∈ box3,
      let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
      let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
      ∀ (k : Fin (2 * R)) (v : SymState D cap → ℂ),
        wNorm (muSym D ν) (symO D p3 ν ϑ k v) ≤ L ^ (-(5.8 : ℝ)) * wNorm (muSym D ν) v) :
    let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
    let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
    let b_norm_sq : ℝ := ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p
    ∀ p3 ∈ box3,
      |D.M_ref_walk R p3| ≤ (3 + b_norm_sq) * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
  classical
  intro bp' ν b_norm_sq
  have hν_pos : ∀ p : D.PrimeElt, 0 < ν p := by
    intro p
    dsimp only [ν, bp']
    have hp1 : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
    have hbp_pos : 0 < 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1) := by
      have := (div_lt_one hp1).mpr (hbp_lt p); linarith
    have hVp : (0 : ℝ) < (D.V_primeUnit p : ℝ) := D.hV_band_pos (D.bandOf p)
    positivity
  let n : ℕ := reflectedSlotCount K J R cap
  let B_G : ℝ := Real.exp (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
  let C_con : ℝ := max 1 (v₀ * η_max * |((ϑ⁻¹ : ℝˣ) : ℝ)| * V_max)
  let q : ℝ := (n : ℝ) ^ 2 * C_con * Δ_atom
  let term : (ℝ × ℝ × ℝ) → Parents n → ℝ := fun p3 f =>
    (-1 : ℝ) ^ rank f *
      ∑ wh ∈ reflectedHistories D R p3 cap p₀ with
          compatible f (reflectedActive D R p3 cap p₀ ν ϑ wh)
            (reflectedValue D R p3 cap p₀ ν ϑ wh),
        reflectedCoeff D R p3 cap p₀ ν ϑ wh
  let M_low : ℝ × ℝ × ℝ → ℝ := fun p3 => |∑ f : Parents n with rank f < κ₀, term p3 f|
  let M_high : ℝ × ℝ × ℝ → ℝ := fun p3 => |∑ f : Parents n with κ₀ ≤ rank f, term p3 f|
  let E_mem : ℝ × ℝ × ℝ → ℝ := fun p3 =>
    |∑ γ ∈ D.allClosedWalks R, D.pureGeomWalkWeight R p3 γ *
      firstExcessMatrixElement (D.walkLists γ) (fun p j => projLineOf p.1 (D.walkZ γ j))
        (D.eta' R) D.V_primeUnit ν ϑ cap|
  refine D.derive_hM_bd_for_rootToIntegral2R (R := R) (κ₀ := κ₀) (κ_max := n + 1) hR ϑ
    (L := L) (C_star := C_star) (C_G := B_G) (B_card := (n : ℝ)) (b_norm_sq := b_norm_sq) (q := q)
    hL hCs (le_of_lt (Real.exp_pos _)) (by exact_mod_cast hSlot_pos)
    (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun p _ => le_of_lt (hν_pos p))))
    (by dsimp [q, C_con]; positivity) hq_half hbp_lt
    E_mem M_low M_high ?_ ?_ ?_ hHigh_budget ?_ hLow_budget
  · -- `hDecomp`: exact triangle inequality on `weighted_walk_sum_by_rank` + `hCapped_reflected_walks`!
    intro p3 _
    have hsplit := weighted_walk_sum_by_rank (D.eta' R) D.V_primeUnit ν ϑ
      (D.allClosedWalks R) (D.pureGeomWalkWeight R p3) D.walkLists
      (fun γ p j => projLineOf p.1 (D.walkZ γ j)) cap κ₀
      (reflectedHistories D R p3 cap p₀)
      (reflectedActive D R p3 cap p₀ ν ϑ)
      (reflectedValue D R p3 cap p₀ ν ϑ)
      (reflectedCoeff D R p3 cap p₀ ν ϑ)
      (hCapped_reflected_walks D p3 ν ϑ cap p₀)
    dsimp only [M_low, M_high, E_mem, term]
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  · -- `hEmem`: discharged by `reflected_first_excess_tail_le`!
    intro p3 _
    exact (reflected_first_excess_tail_le D hR p3 ν ϑ hβ hv₀ hϑ hη_le hVmin_pos hVmin
      hStot hSband hSband_nn hschur hKgeom_nn hKgeom_fwd hKgeom_adj).trans hEmem_budget
  · -- `hHigh_sum`: discharged by `reflected_high_rank_tail_le`!
    intro p3 _
    dsimp only [M_high, term, q, C_con, n]
    exact (reflected_high_rank_tail_le D (cap := cap) (κ₀ := κ₀) p3 p₀ ν ϑ
      hv₀ hϑ hη_le hη_nn hV_le hV_nn hVmin_pos hVmin hStot hStot_nn hSband hSband_nn
      hΔ hΔ_nn hschur hKgeom_nn hKgeom_fwd hKgeom_adj hL hHigh_pref hq_half).1
  · -- `hLow_sum`: discharged by `reflected_low_rank_sum_le`!
    intro p3 hp3
    dsimp only [M_low, term, B_G, b_norm_sq, n]
    exact reflected_low_rank_sum_le D p3 ν hν_pos ϑ p₀ hL (by norm_num) hCs hv₀ hϑ hη_le
      hVmin_pos hVmin hStot hSband hschur hKgeom_nn hKgeom_fwd hKgeom_adj hBO_le (hUnmod p3 hp3)

end LowRankAndAssembly

end SymStateSpace

/-! ## Axiom Audit -/

#print axioms sum_fourierChar_orthog
#print axioms compatible_indicator_eq_fourier_avg
#print axioms count_powerset_eq_prod_choose
#print axioms card_tuple_map_eq_multiset
#print axioms symGKernelAbs_mul_mu_symm
#print axioms symG_mod_norm_le
#print axioms symOKernelAbs_mul_mu_symm
#print axioms symO_mod_norm_le
#print axioms card_modEdges_le
#print axioms stepG_sym_quotient
#print axioms stepO_sym_quotient
#print axioms reflected_compatible_sum_eq_fourier_wInner
#print axioms reflected_forest_operator_bound
#print axioms reflected_low_rank_sum_le
#print axioms low_rank_budget_of_exp_bound
#print axioms omega27_low_rank_parameters_check
#print axioms proposition44_reflected_MR_walk_bound

end
end Goldbach.ReturnMomentHistory.LowRank
