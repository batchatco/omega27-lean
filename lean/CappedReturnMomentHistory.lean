import ReflectedOperatorWalkMoment
import ActiveSelectionExpansion

/-! Memory truncation for the distinct-selection matrix element of Proposition 4.4.
The cap is checked after each G and each O. A discarded history is counted at
its first excess, with its whole remaining signed contribution. -/

namespace Goldbach.ReturnMomentHistory
namespace MemoryCap

open Finset
open scoped BigOperators

noncomputable section

variable {P W : Type*} [Fintype P] [DecidableEq P] [Field W]
variable {Line : P → Type*} [∀ p, DecidableEq (Line p)]

abbrev Payoff (Line : P → Type*) (W : Type*) := Finset (Sigma Line) → Finset P → W

private def gStep (z : (p : P) → Line p) (η : W) (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ) :
    Payoff Line W →+ Payoff Line W where
  toFun := applyGlobalG z η V ν ϑ
  map_zero' := by
    classical
    funext mem used
    simp [applyGlobalG]
  map_add' a b := by
    classical
    funext mem used
    simp [applyGlobalG, mul_add, sum_add_distrib]

private theorem guard_add (p : Prop) [Decidable p] (a b : W) :
    (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
  split_ifs <;> simp

private def oStep (l l' : Finset P) (z z' : (p : P) → Line p)
    (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ) : Payoff Line W →+ Payoff Line W where
  toFun := applyGlobalO l l' z z' V ν ϑ
  map_zero' := by
    classical
    funext mem used
    simp [applyGlobalO]
  map_add' a b := by
    classical
    funext mem used
    simp [applyGlobalO, mul_add, sum_add_distrib, guard_add]

private abbrev Step (Line : P → Type*) (W : Type*) [Field W] := Payoff Line W →+ Payoff Line W

private def keep (cap : ℕ) (f : Payoff Line W) : Payoff Line W :=
  fun mem used => if mem.card ≤ cap then f mem used else 0

private def excess (cap : ℕ) (f : Payoff Line W) : Payoff Line W :=
  fun mem used => if mem.card ≤ cap then 0 else f mem used

private def full (steps : List (Step Line W)) (terminal : Payoff Line W) : Payoff Line W :=
  steps.foldr (fun T f => T f) terminal

private def capped (cap : ℕ) (steps : List (Step Line W)) (terminal : Payoff Line W) :
    Payoff Line W :=
  steps.foldr (fun T f => T (keep cap f)) terminal

/-- After a first excess, the suffix is unrestricted. A state within the cap
passes on only the contribution from a later first excess. -/
private def firstExcess (cap : ℕ) : List (Step Line W) → Payoff Line W → Payoff Line W
  | [], _ => 0
  | T :: tail, terminal =>
    T (excess cap (full tail terminal) + keep cap (firstExcess cap tail terminal))

omit [Fintype P] [DecidableEq P] [∀ p, DecidableEq (Line p)] in
private theorem full_eq_capped_add_firstExcess (cap : ℕ) (steps : List (Step Line W))
    (terminal : Payoff Line W) :
    full steps terminal = capped cap steps terminal + firstExcess cap steps terminal := by
  induction steps with
  | nil => simp [full, capped, firstExcess]
  | cons T tail ih =>
    change T (full tail terminal) = T (keep cap (capped cap tail terminal)) +
      T (excess cap (full tail terminal) + keep cap (firstExcess cap tail terminal))
    rw [← map_add]
    apply congrArg (fun f => T f)
    funext mem used
    by_cases h : mem.card ≤ cap
    · simpa [keep, excess, h] using congrFun (congrFun ih mem) used
    · simp [keep, excess, h]

variable {m : ℕ} (lists : Fin (m + 1) → Finset P)
variable (z : (p : P) → Fin (m + 1) → Line p) (η : Fin (m + 1) → W)
variable (V : P → Wˣ) (ν : P → W) (ϑ : Wˣ)

private def traceSteps : (rem : ℕ) → rem ≤ m → List (Step Line W)
  | 0, _ =>
    let j := Fin.last m
    [gStep (fun p => z p j) (η j) V ν ϑ]
  | r + 1, hr =>
    let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
    let j' : Fin (m + 1) := ⟨m - r, by omega⟩
    gStep (fun p => z p j) (η j) V ν ϑ ::
      oStep (lists j) (lists j') (fun p => z p j) (fun p => z p j') V ν ϑ ::
      traceSteps r (by omega)

private def emptyFinal : Payoff Line W := fun mem _ => if mem = ∅ then 1 else 0

private theorem full_traceSteps (rem : ℕ) (hr : rem ≤ m) :
    full (traceSteps lists z η V ν ϑ rem hr) emptyFinal =
      globalChainFrom m lists z η V ν ϑ rem hr := by
  induction rem with
  | zero => rfl
  | succ r ih =>
    simp only [traceSteps, full, List.foldr_cons, globalChainFrom]
    rw [← ih (by omega)]
    rfl

private def initial (f : Payoff Line W) : W :=
  (∏ p ∈ lists 0, ν p) * f ∅ (lists 0)

/-- The original distinct-selection operators with the projection
`mem.card ≤ cap` inserted after every factor, including the last G. -/
def cappedMatrixElement (cap : ℕ) : W :=
  initial lists ν (capped cap (traceSteps lists z η V ν ϑ m le_rfl) emptyFinal)

/-- Right-to-left capped operator chain `G_{m-rem} O_{m-rem} ⋯ G_m`, inserting the
`mem.card ≤ cap` projection after every `applyGlobalG` and every `applyGlobalO`. -/
def cappedChainFrom (cap : ℕ) : (rem : ℕ) → rem ≤ m → Payoff Line W
  | 0, _ =>
      let j := Fin.last m
      applyGlobalG (fun p => z p j) (η j) V ν ϑ
        (fun mem _ => if mem.card ≤ cap then (if mem = ∅ then 1 else 0) else 0)
  | r + 1, hr =>
      let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
      let j' : Fin (m + 1) := ⟨m - r, by omega⟩
      applyGlobalG (fun p => z p j) (η j) V ν ϑ
        (fun mem used => if mem.card ≤ cap then
          applyGlobalO (lists j) (lists j') (fun p => z p j) (fun p => z p j') V ν ϑ
            (fun mem' used' => if mem'.card ≤ cap then
              cappedChainFrom cap r (by omega) mem' used'
            else 0) mem used
        else 0)

private theorem capped_traceSteps (cap : ℕ) (rem : ℕ) (hr : rem ≤ m) :
    capped cap (traceSteps lists z η V ν ϑ rem hr) emptyFinal =
      cappedChainFrom lists z η V ν ϑ cap rem hr := by
  induction rem with
  | zero => rfl
  | succ r ih =>
    simp only [traceSteps, capped, List.foldr_cons, cappedChainFrom]
    rw [← ih (by omega)]
    rfl

theorem cappedMatrixElement_eq_cappedChainFrom (cap : ℕ) :
    cappedMatrixElement lists z η V ν ϑ cap =
      (∏ p ∈ lists 0, ν p) * cappedChainFrom lists z η V ν ϑ cap m le_rfl ∅ (lists 0) := by
  unfold cappedMatrixElement initial
  rw [capped_traceSteps]

/-- Signed contribution from histories which cross the cap at least once. -/
def firstExcessMatrixElement (cap : ℕ) : W :=
  initial lists ν (firstExcess cap (traceSteps lists z η V ν ϑ m le_rfl) emptyFinal)

/-- Right-to-left first-excess operator chain `firstExcess cap (traceSteps ... rem) emptyFinal`:
counts every history at its first step where `mem.card > cap`, continuing with the unrestricted
`globalChainFrom` thereafter. -/
def firstExcessChainFrom (cap : ℕ) : (rem : ℕ) → rem ≤ m → Payoff Line W
  | 0, _ => 0
  | r + 1, hr =>
      let j : Fin (m + 1) := ⟨m - (r + 1), by omega⟩
      let j' : Fin (m + 1) := ⟨m - r, by omega⟩
      applyGlobalG (fun p => z p j) (η j) V ν ϑ
        (fun mem used =>
          (if mem.card ≤ cap then 0 else
            applyGlobalO (lists j) (lists j') (fun p => z p j) (fun p => z p j') V ν ϑ
              (globalChainFrom m lists z η V ν ϑ r (by omega)) mem used) +
          (if mem.card ≤ cap then
            applyGlobalO (lists j) (lists j') (fun p => z p j) (fun p => z p j') V ν ϑ
              (fun mem' used' =>
                (if mem'.card ≤ cap then 0 else
                  globalChainFrom m lists z η V ν ϑ r (by omega) mem' used') +
                (if mem'.card ≤ cap then
                  firstExcessChainFrom cap r (by omega) mem' used'
                else 0)) mem used
          else 0))

private theorem firstExcess_traceSteps (cap : ℕ) (rem : ℕ) (hr : rem ≤ m) :
    firstExcess cap (traceSteps lists z η V ν ϑ rem hr) emptyFinal =
      firstExcessChainFrom lists z η V ν ϑ cap rem hr := by
  induction rem with
  | zero =>
    have hzero : excess cap (emptyFinal (Line := Line) (W := W)) + keep cap (0 : Payoff Line W) = 0 := by
      funext mem used
      by_cases h : mem.card ≤ cap
      · simp [excess, keep, h]
      · have hne : mem ≠ ∅ := by
          intro hempty; subst hempty; simp at h
        simp [excess, keep, emptyFinal, h, hne]
    simp only [traceSteps, firstExcess, firstExcessChainFrom, full, List.foldr_nil, hzero, map_zero]
  | succ r ih =>
    simp only [traceSteps, firstExcess, firstExcessChainFrom, full, List.foldr_cons]
    have hfull : full (traceSteps lists z η V ν ϑ r (by omega)) emptyFinal =
        globalChainFrom m lists z η V ν ϑ r (by omega) := full_traceSteps lists z η V ν ϑ r (by omega)
    dsimp only [full] at hfull
    rw [hfull, ih (by omega)]
    rfl

theorem firstExcessMatrixElement_eq_firstExcessChainFrom (cap : ℕ) :
    firstExcessMatrixElement lists z η V ν ϑ cap =
      (∏ p ∈ lists 0, ν p) * firstExcessChainFrom lists z η V ν ϑ cap m le_rfl ∅ (lists 0) := by
  unfold firstExcessMatrixElement initial
  rw [firstExcess_traceSteps]

theorem globalDistinctMatrixElement_eq_capped_add_firstExcess (cap : ℕ) :
    globalDistinctMatrixElement lists z η V ν ϑ =
      cappedMatrixElement lists z η V ν ϑ cap + firstExcessMatrixElement lists z η V ν ϑ cap := by
  unfold globalDistinctMatrixElement cappedMatrixElement firstExcessMatrixElement initial
  rw [← full_traceSteps, full_eq_capped_add_firstExcess cap]
  exact mul_add ..

/-- Splitting occurs before taking absolute values of the sum over traces. -/
theorem weighted_walk_sum_split {Walk : Type*} (walks : Finset Walk) (weight : Walk → W)
    (wl : Walk → Fin (m + 1) → Finset P)
    (wz : Walk → (p : P) → Fin (m + 1) → Line p) (cap : ℕ) :
    (∑ w ∈ walks, weight w * globalDistinctMatrixElement (wl w) (wz w) η V ν ϑ) =
      (∑ w ∈ walks, weight w * cappedMatrixElement (wl w) (wz w) η V ν ϑ cap) +
      ∑ w ∈ walks, weight w * firstExcessMatrixElement (wl w) (wz w) η V ν ϑ cap := by
  simp_rw [globalDistinctMatrixElement_eq_capped_add_firstExcess _ _ _ _ _ _ cap, mul_add,
    sum_add_distrib]

open Goldbach.ReturnMoment.ActiveSelection
open scoped Classical

/-- Given an enumeration of the capped walks by their fresh selection slots,
split the original signed matrix sum at any collision rank. The first excess
still uses the original operators. The enumeration premise specifies the
remaining connection between the tagged histories and these operators. -/
theorem weighted_walk_sum_by_rank {Walk Hist : Type*} {n : ℕ} (walks : Finset Walk)
    (weight : Walk → W) (wl : Walk → Fin (m + 1) → Finset P)
    (wz : Walk → (p : P) → Fin (m + 1) → Line p) (cap κ₀ : ℕ)
    (histories : Finset Hist) (active : Hist → Finset (Fin n))
    (value : Hist → Fin n → P) (coeff : Hist → W)
    (hCapped : (∑ w ∈ walks, weight w * cappedMatrixElement (wl w) (wz w) η V ν ϑ cap) =
      ∑ h ∈ histories, if Set.InjOn (value h) (active h : Set (Fin n)) then coeff h else 0) :
    let term := fun f : Parents n => (-1 : W) ^ rank f *
      ∑ h ∈ histories with compatible f (active h) (value h), coeff h
    (∑ w ∈ walks, weight w * globalDistinctMatrixElement (wl w) (wz w) η V ν ϑ) =
      (∑ f : Parents n with rank f < κ₀, term f) +
      (∑ f : Parents n with κ₀ ≤ rank f, term f) +
      ∑ w ∈ walks, weight w * firstExcessMatrixElement (wl w) (wz w) η V ν ϑ cap := by
  intro term
  rw [weighted_walk_sum_split η V ν ϑ walks weight wl wz cap, hCapped]
  apply congrArg (· + _)
  refine Eq.trans ?_ ((weighted_distinct_sum histories active value coeff).trans ?_)
  · apply sum_congr rfl
    intro h _
    by_cases hi : Set.InjOn (value h) (active h : Set (Fin n)) <;> simp [hi]
  · simpa only [not_lt] using
      (sum_filter_add_sum_filter_not (univ : Finset (Parents n)) (fun f => rank f < κ₀) term).symm

#print axioms globalDistinctMatrixElement_eq_capped_add_firstExcess
#print axioms weighted_walk_sum_split
#print axioms weighted_walk_sum_by_rank

end
end MemoryCap
end Goldbach.ReturnMomentHistory

namespace ReflectedOperatorWalkMoment.DyadOperatorData

open Goldbach.ReturnMomentHistory.MemoryCap
open scoped BigOperators

/-- The pointwise integrand itself, split at the first memory excess with its
original exterior product, walk weights and entering-prime measures. -/
theorem operator_MR_ref_eq_capped_add_firstExcess {K J R : ℕ} (D : DyadOperatorData K J)
    (hR : 1 ≤ R) (p3 : ℝ × ℝ × ℝ) (ϑ : ℝˣ) (cap : ℕ)
    (hgap : ∀ p : D.PrimeElt, ((p.1 : ℝ) + 1) ≠ ∑ j : Fin (2 * R + 1), D.eta' R j) :
    let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / (p.1 + 1 : ℝ)
    let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * (p.1 + 1 : ℝ) * bp' p)⁻¹
    let atLine := fun γ p j => projLineOf (p : D.PrimeElt).1 (D.walkZ (R := R) γ j)
    D.M_ref_walk R p3 = (∏ p, bp' p) *
      ((∑ γ ∈ D.allClosedWalks R, D.pureGeomWalkWeight R p3 γ *
        cappedMatrixElement (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ cap) +
       ∑ γ ∈ D.allClosedWalks R, D.pureGeomWalkWeight R p3 γ *
        firstExcessMatrixElement (D.walkLists γ) (atLine γ) (D.eta' R) D.V_primeUnit ν ϑ cap) := by
  intro bp' ν atLine
  exact (D.operator_MR_ref_eq_distinctMatrixElement hR p3 ϑ hgap).trans
    (congrArg ((∏ p, bp' p) * ·) (weighted_walk_sum_split (D.eta' R) D.V_primeUnit ν ϑ
      (D.allClosedWalks R) (D.pureGeomWalkWeight R p3) D.walkLists atLine cap))

#print axioms operator_MR_ref_eq_capped_add_firstExcess

end ReflectedOperatorWalkMoment.DyadOperatorData
