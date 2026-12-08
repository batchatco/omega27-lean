import LowRankOperatorChain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Unmodified Edge Contraction (`hUnmod`): `O_j^{(0)}`, `O_j^{(ind)}`, and `O_j^{(arc)}`

Derives the unmodified single-edge `L²(SymState D cap, muSym D ν)` spectral contraction
`‖symO D p3 ν ϑ k v‖ ≤ L^(-G) * ‖v‖` (specifically at `G = 5.8` for `K = 26`, `Ω = 27`)
from the manuscript's three-part decomposition (`paper/main.tex` lines 656–663):

1. **Section 1 — Weighted `L²` Algebra & Exact Sector Decomposition of `symO`:**
   - Minkowski triangle inequality `wNorm_add_le`, `wNorm_sub_le`, `wNorm_sum_le`, diagonal
     multiplier norm bound `wNorm_diag_le`, and `kernelOp` linearity;
   - Band-transfer sector kernels `symOKernelSector D ν ϑ K_edge S I` and positive majorants
     `symOKernelAbsSector D ν ϑ K_edge S I` for `(S, I) ∈ 𝒫(Fin K) × 𝒫(Fin K)`;
   - Exact partition of unity `symOKernel_eq_sum_sectors` and exact `K_arc = K_ind - K_maj`
     decomposition `symO_eq_zero_add_ind_sub_arc`;
   - Exact measure-weighted adjoint symmetry `symOKernelAbsSector_mul_mu_symm` swapping
     `(K_edge, S, I) ↔ (flip K_edge, I, S)` and the sector Schur bound `symOKernelSector_norm_le`;
   - Repeated-coordinate damping `(∏ p ∈ ret, M.count ⟨p, z_t p⟩) * |ϑ|^(h_s + h_t) ≤ (1 - |ϑ|)^{-|ret|}`
     via `ReturnMomentOperatorBounds.nat_mul_theta_pow_le`, and exact `PermK K J` last-entry
     averaging identity (`avg_permK_eq_avg_lastIdx`).

2. **Section 2 — Zero-Transfer Operator `O_j^{(0)}` (`S = ∅, I = ∅`):**
   - Memory fiber block-diagonality `symO_zero_norm_le_of_state_norm`: eliminates memory `M`
     completely via `|ϑ|^{h_M(s)} ≤ 1`, reducing `‖symO_zero‖_{L²(muSym)}` to the pure-state
     operator `K₀` on `L²(D.State, muState D ν)`;
   - Norm-`≤ 1` permutation-averaging projection `S_state`, prefix block-diagonality, and exact
     collision split `K₀_raw = K₀_main - K₀_coll` with unconditional Schur collision bound
     `‖K₀_coll‖ ≤ K * K_geom_row * S_band^(K - 1) * Δ_atom`;
   - Disjoint-band unique prime factorization `prod_a_vec_injective`, exact `[0, 1]` trigonometric
     Parseval identity `parseval_trig_poly_Icc`, and minor-arc Parseval energy bound (yielding
     the exact `1 / Y` normalization factor);
   - Banded slope-block tridiagonal reduction (`|block(z') - block(z)| ≤ 1` via `slope_diff_eq_det_div`),
     projective-line fiber block-diagonality, 2D Minkowski lattice-box embedding
     (`GoodStateAndLatticeBox.minkowski_2d_lattice_box`), determinant preservation
     `det2 z z' / D = -(k₁ k'₂ - k₂ k'₁)`, Dirichlet minor-arc denominator lower bound
     (`ReturnMomentOperatorBounds.dirichlet_minor_arc_denom_gt`), and 2D determinant-phase Gram
     bound (`ReturnMomentOperatorBounds.det_phase_minor_arc_norm_sq_le`), proving the complete
     `O_j^{(0)}` contraction bound `symO_zero_norm_le`.

3. **Section 3 — Indicator Transfer Operators `O_{j,S,I}^{(ind)}` (`S ∪ I ≠ ∅`)**
4. **Section 4 — Arc Transfer Operators `O_{j,S,I}^{(arc)}` (`S ∪ I ≠ ∅`)**
5. **Section 5 — Combined Unmodified Edge Contraction Theorem `symO_unmodified_contraction`**
-/

namespace Goldbach.ReturnMomentHistory.UnmodifiedEdge

open Finset
open scoped BigOperators
open MeasureTheory
open Goldbach.ReturnMomentHistory
open Goldbach.ReturnMomentHistory.MemoryCap
open Goldbach.ReturnMomentHistory.SlotExpansion
open Goldbach.ReturnMomentHistory.HighRank
open Goldbach.ReturnMomentHistory.FirstExcess
open Goldbach.ReturnMomentHistory.LowRank
open Goldbach.ReturnMoment.ActiveSelection
open Goldbach.ReturnMomentOperatorBounds hiding det2 distZ
open Goldbach.ReflectedBlockConjugacy
open ReflectedOperatorWalkMoment
open OneEdgeLineCount
open Proposition45OneEdge
open RootToIntegral2R
open GoodStateAndLatticeBox

noncomputable section

/-! ## Section 1: Weighted `L²` Algebra & Exact Sector Decomposition of `symO` -/

section WeightedL2Algebra

variable {X : Type*} [Fintype X]

lemma wNormSq_smul (μ : X → ℝ) (c : ℂ) (f : X → ℂ) :
    wNormSq μ (fun x => c * f x) = ‖c‖ ^ 2 * wNormSq μ f := by
  unfold wNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [norm_mul, mul_pow, mul_assoc]

lemma wNorm_smul (μ : X → ℝ) (c : ℂ) (f : X → ℂ) :
    wNorm μ (fun x => c * f x) = ‖c‖ * wNorm μ f := by
  unfold wNorm
  rw [wNormSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma wNorm_neg (μ : X → ℝ) (f : X → ℂ) :
    wNorm μ (fun x => -f x) = wNorm μ f := by
  unfold wNorm wNormSq
  congr 1
  refine Finset.sum_congr rfl (fun x _ => by simp)

/-- Minkowski triangle inequality in `wNorm μ` (derived directly from `wInner_le_wNorm_mul_wNorm`). -/
theorem wNorm_add_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f g : X → ℂ) :
    wNorm μ (fun x => f x + g x) ≤ wNorm μ f + wNorm μ g := by
  have hsq_le : wNormSq μ (fun x => f x + g x) ≤ (wNorm μ f + wNorm μ g) ^ 2 := by
    have hexp :
        wNormSq μ (fun x => f x + g x) ≤
          wNormSq μ f + 2 * ∑ x, ‖f x‖ * ‖g x‖ * μ x + wNormSq μ g := by
      unfold wNormSq
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun x _ => ?_)
      have htri : ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
      have hsq : ‖f x + g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hmul := mul_le_mul_of_nonneg_right hsq (hμ x)
      linarith
    have hcs : ∑ x, ‖f x‖ * ‖g x‖ * μ x ≤ wNorm μ f * wNorm μ g := by
      have hinner := wInner_le_wNorm_mul_wNorm hμ (fun x => (‖f x‖ : ℂ)) (fun x => (‖g x‖ : ℂ))
      have hfn : wNorm μ (fun x => (‖f x‖ : ℂ)) = wNorm μ f := by
        unfold wNorm wNormSq; congr 1; refine Finset.sum_congr rfl (fun x _ => by simp)
      have hgn : wNorm μ (fun x => (‖g x‖ : ℂ)) = wNorm μ g := by
        unfold wNorm wNormSq; congr 1; refine Finset.sum_congr rfl (fun x _ => by simp)
      rw [hfn, hgn] at hinner
      have heq : wInner μ (fun x => (‖f x‖ : ℂ)) (fun x => (‖g x‖ : ℂ)) =
          ((∑ x, ‖f x‖ * ‖g x‖ * μ x : ℝ) : ℂ) := by
        unfold wInner
        push_cast
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp [Complex.conj_ofReal]
      rw [heq, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg (fun x _ => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hμ x)))] at hinner
      exact hinner
    have hf2 : wNormSq μ f = wNorm μ f ^ 2 := (Real.sq_sqrt (wNormSq_nonneg hμ f)).symm
    have hg2 : wNormSq μ g = wNorm μ g ^ 2 := (Real.sq_sqrt (wNormSq_nonneg hμ g)).symm
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (add_nonneg (wNorm_nonneg μ f) (wNorm_nonneg μ g))] at hsqrt

theorem wNorm_sub_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f g : X → ℂ) :
    wNorm μ (fun x => f x - g x) ≤ wNorm μ f + wNorm μ g := by
  have heq : (fun x => f x - g x) = (fun x => f x + (-g x)) := by ext x; ring
  rw [heq]
  exact (wNorm_add_le hμ f (fun x => -g x)).trans (by rw [wNorm_neg])

theorem wNorm_sum_le {ι : Type*} [DecidableEq ι] {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (s : Finset ι) (F : ι → X → ℂ) :
    wNorm μ (fun x => ∑ i ∈ s, F i x) ≤ ∑ i ∈ s, wNorm μ (F i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : wNorm μ (fun _ => (0 : ℂ)) = 0 := by simp [wNorm, wNormSq]
      rw [h0]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (wNorm_add_le hμ (F a) (fun x => ∑ i ∈ s, F i x)).trans (add_le_add le_rfl ih)

lemma wNorm_diag_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (d : X → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x, ‖d x‖ ≤ C) (f : X → ℂ) :
    wNorm μ (fun x => d x * f x) ≤ C * wNorm μ f := by
  have hsq : wNormSq μ (fun x => d x * f x) ≤ C ^ 2 * wNormSq μ f := by
    unfold wNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [norm_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd x) 2)
      (mul_nonneg (sq_nonneg _) (hμ x))
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] at hsqrt
  exact hsqrt

lemma kernelOp_add (M₁ M₂ : X → X → ℂ) (g : X → ℂ) :
    kernelOp (fun x y => M₁ x y + M₂ x y) g = fun x => kernelOp M₁ g x + kernelOp M₂ g x := by
  ext x; simp [kernelOp, add_mul, Finset.sum_add_distrib]

lemma kernelOp_sub (M₁ M₂ : X → X → ℂ) (g : X → ℂ) :
    kernelOp (fun x y => M₁ x y - M₂ x y) g = fun x => kernelOp M₁ g x - kernelOp M₂ g x := by
  ext x; simp [kernelOp, sub_mul, Finset.sum_sub_distrib]

lemma kernelOp_sum {ι : Type*} (s : Finset ι) (M : ι → X → X → ℂ) (g : X → ℂ) :
    kernelOp (fun x y => ∑ i ∈ s, M i x y) g = fun x => ∑ i ∈ s, kernelOp (M i) g x := by
  ext x
  unfold kernelOp
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- Duality characterization of weighted `L²(μ)` operator norm:
if `|wInner μ f (kernelOp M g)| ≤ B * wNorm μ f * wNorm μ g` for all `f, g`, then
`wNorm μ (kernelOp M g) ≤ B * wNorm μ g`. -/
theorem wNorm_le_of_wInner_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) {B : ℝ} (hB : 0 ≤ B)
    (T : (X → ℂ) → (X → ℂ))
    (hbil : ∀ f g, ‖wInner μ f (T g)‖ ≤ B * wNorm μ f * wNorm μ g) (g : X → ℂ) :
    wNorm μ (T g) ≤ B * wNorm μ g := by
  have h1 := hbil (T g) g
  rw [wInner_self_eq_wNormSq, Complex.norm_real,
    Real.norm_of_nonneg (wNormSq_nonneg hμ (T g))] at h1
  have hsq : wNorm μ (T g) * wNorm μ (T g) = wNormSq μ (T g) :=
    Real.mul_self_sqrt (wNormSq_nonneg hμ (T g))
  rw [← hsq] at h1
  by_cases h0 : wNorm μ (T g) = 0
  · rw [h0]; exact mul_nonneg hB (wNorm_nonneg μ g)
  · have hpos : 0 < wNorm μ (T g) := lt_of_le_of_ne (wNorm_nonneg μ (T g)) (Ne.symm h0)
    nlinarith

/-- Block-diagonal operator norm bound on a finite product `α × β` with product measure
`μ₁ a * μ₂ b`: if `M (a₁, b₁) (a₂, b₂) = 0` whenever `b₁ ≠ b₂` and every fiber `b` has
operator norm `≤ B`, then `kernelOp M` has operator norm `≤ B` on `α × β`. -/
theorem wNorm_block_diag_prod_le {α β : Type*} [Fintype α] [Fintype β]
    {μ₁ : α → ℝ} {μ₂ : β → ℝ} (hμ₁ : ∀ a, 0 ≤ μ₁ a) (hμ₂ : ∀ b, 0 ≤ μ₂ b)
    (M : (α × β) → (α × β) → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hdiag : ∀ a₁ a₂ b₁ b₂, b₁ ≠ b₂ → M (a₁, b₁) (a₂, b₂) = 0)
    (hfiber : ∀ (b : β) (u : α → ℂ),
      wNorm μ₁ (kernelOp (fun a₁ a₂ => M (a₁, b) (a₂, b)) u) ≤ B * wNorm μ₁ u)
    (g : α × β → ℂ) :
    wNorm (fun p => μ₁ p.1 * μ₂ p.2) (kernelOp M g) ≤
      B * wNorm (fun p => μ₁ p.1 * μ₂ p.2) g := by
  have hsq :
      wNormSq (fun p => μ₁ p.1 * μ₂ p.2) (kernelOp M g) ≤
        B ^ 2 * wNormSq (fun p => μ₁ p.1 * μ₂ p.2) g := by
    have hsplit : ∀ f : α × β → ℂ,
        wNormSq (fun p => μ₁ p.1 * μ₂ p.2) f =
          ∑ b : β, μ₂ b * wNormSq μ₁ (fun a => f (a, b)) := by
      intro f
      unfold wNormSq
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => by ring)
    rw [hsplit (kernelOp M g), hsplit g, Finset.mul_sum]
    refine Finset.sum_le_sum (fun b _ => ?_)
    have hact : (fun a => kernelOp M g (a, b)) =
        kernelOp (fun a₁ a₂ => M (a₁, b) (a₂, b)) (fun a => g (a, b)) := by
      ext a
      unfold kernelOp
      rw [Fintype.sum_prod_type_right]
      exact Finset.sum_eq_single b
        (fun b' _ hb' => Finset.sum_eq_zero (fun a' _ => by rw [hdiag a a' b b' (Ne.symm hb'), zero_mul]))
        (fun h => absurd (Finset.mem_univ b) h)
    rw [hact]
    have hfb := hfiber b (fun a => g (a, b))
    have hfb_sq :
        wNormSq μ₁ (kernelOp (fun a₁ a₂ => M (a₁, b) (a₂, b)) (fun a => g (a, b))) ≤
          B ^ 2 * wNormSq μ₁ (fun a => g (a, b)) := by
      have h1 := pow_le_pow_left₀ (wNorm_nonneg _ _) hfb 2
      rw [mul_pow, wNorm, wNorm, Real.sq_sqrt (wNormSq_nonneg hμ₁ _),
        Real.sq_sqrt (wNormSq_nonneg hμ₁ _)] at h1
      exact h1
    have := mul_le_mul_of_nonneg_left hfb_sq (hμ₂ b)
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB] at hsqrt
  exact hsqrt

/-- Block-diagonal operator norm bound by an arbitrary fiber partition `π : X → ι`:
if `M x y = 0` whenever `π x ≠ π y` and every fiber restriction `i` satisfies the `L²(μ)` bound `B`,
then `wNorm μ (kernelOp M g) ≤ B * wNorm μ g`. -/
theorem wNorm_block_diag_partition_le {ι : Type*} [DecidableEq ι] [Fintype ι]
    {μ : X → ℝ} (π : X → ι)
    (M : X → X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hdiag : ∀ x y, π x ≠ π y → M x y = 0)
    (hfiber : ∀ (i : ι) (g : X → ℂ),
      ∑ x ∈ Finset.univ.filter (fun x => π x = i),
        ‖∑ y ∈ Finset.univ.filter (fun y => π y = i), M x y * g y‖ ^ 2 * μ x ≤
      B ^ 2 * ∑ y ∈ Finset.univ.filter (fun y => π y = i), ‖g y‖ ^ 2 * μ y)
    (g : X → ℂ) :
    wNorm μ (kernelOp M g) ≤ B * wNorm μ g := by
  have hsq : wNormSq μ (kernelOp M g) ≤ B ^ 2 * wNormSq μ g := by
    have hpart : ∀ f : X → ℝ,
        ∑ x : X, f x = ∑ i : ι, ∑ x ∈ Finset.univ.filter (fun x => π x = i), f x := by
      intro f
      exact (Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_univ (π x)) f).symm
    unfold wNormSq
    rw [hpart (fun x => ‖kernelOp M g x‖ ^ 2 * μ x), hpart (fun x => ‖g x‖ ^ 2 * μ x),
      Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hker : ∀ x ∈ Finset.univ.filter (fun x => π x = i),
        kernelOp M g x = ∑ y ∈ Finset.univ.filter (fun y => π y = i), M x y * g y := by
      intro x hx
      have hπx : π x = i := (Finset.mem_filter.mp hx).2
      unfold kernelOp
      rw [← Finset.sum_subset (Finset.filter_subset (fun y => π y = i) Finset.univ)]
      intro y _ hy
      have hne : π x ≠ π y := by
        rw [hπx]; intro heq; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, heq.symm⟩)
      rw [hdiag x y hne, zero_mul]
    calc
      ∑ x ∈ Finset.univ.filter (fun x => π x = i), ‖kernelOp M g x‖ ^ 2 * μ x
          = ∑ x ∈ Finset.univ.filter (fun x => π x = i),
              ‖∑ y ∈ Finset.univ.filter (fun y => π y = i), M x y * g y‖ ^ 2 * μ x :=
            Finset.sum_congr rfl (fun x hx => by rw [hker x hx])
      _ ≤ B ^ 2 * ∑ y ∈ Finset.univ.filter (fun y => π y = i), ‖g y‖ ^ 2 * μ y := hfiber i g
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB] at hsqrt
  exact hsqrt

/-- Tridiagonal block norm bound: if `π : X → ℤ` has `M x y = 0` unless `|π x - π y| ≤ 1`,
and every adjacent pair of blocks `(m, m')` with `|m - m'| ≤ 1` has `L²(μ)` norm `≤ B`,
then `wNorm μ (kernelOp M g) ≤ 3 * B * wNorm μ g`. -/
theorem wNorm_tridiag_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (π : X → ℤ)
    (M : X → X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (htri : ∀ x y, ¬ (|π x - π y| ≤ 1) → M x y = 0)
    (hblock : ∀ (m m' : ℤ), |m - m'| ≤ 1 → ∀ g : X → ℂ,
      ∑ x ∈ Finset.univ.filter (fun x => π x = m),
        ‖∑ y ∈ Finset.univ.filter (fun y => π y = m'), M x y * g y‖ ^ 2 * μ x ≤
      B ^ 2 * ∑ y ∈ Finset.univ.filter (fun y => π y = m'), ‖g y‖ ^ 2 * μ y)
    (g : X → ℂ) :
    wNorm μ (kernelOp M g) ≤ 3 * B * wNorm μ g := by
  classical
  let Mδ : ℤ → X → X → ℂ := fun δ x y => if π x - π y = δ then M x y else 0
  have hM_eq : M = fun x y => Mδ (-1) x y + Mδ 0 x y + Mδ 1 x y := by
    ext x y
    dsimp only [Mδ]
    by_cases h1 : π x - π y = -1
    · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]; ring
    · by_cases h2 : π x - π y = 0
      · rw [if_neg h1, if_pos h2, if_neg (by omega)]; ring
      · by_cases h3 : π x - π y = 1
        · rw [if_neg h1, if_neg h2, if_pos h3]; ring
        · rw [if_neg h1, if_neg h2, if_neg h3, add_zero, add_zero]
          exact htri x y (by rw [abs_le]; omega)
  have hshift : ∀ δ : ℤ, |δ| ≤ 1 → wNorm μ (kernelOp (Mδ δ) g) ≤ B * wNorm μ g := by
    intro δ hδ
    let im : Finset ℤ := Finset.univ.image π
    have hsq : wNormSq μ (kernelOp (Mδ δ) g) ≤ B ^ 2 * wNormSq μ g := by
      have hpart_lhs : wNormSq μ (kernelOp (Mδ δ) g) =
          ∑ m ∈ im, ∑ x ∈ Finset.univ.filter (fun x => π x = m),
            ‖kernelOp (Mδ δ) g x‖ ^ 2 * μ x :=
        (Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem π (Finset.mem_univ x)) _).symm
      rw [hpart_lhs]
      have hterm : ∀ m ∈ im,
          ∑ x ∈ Finset.univ.filter (fun x => π x = m), ‖kernelOp (Mδ δ) g x‖ ^ 2 * μ x ≤
            B ^ 2 * ∑ y ∈ Finset.univ.filter (fun y => π y = m - δ), ‖g y‖ ^ 2 * μ y := by
        intro m _
        have hker : ∀ x ∈ Finset.univ.filter (fun x => π x = m),
            kernelOp (Mδ δ) g x =
              ∑ y ∈ Finset.univ.filter (fun y => π y = m - δ), M x y * g y := by
          intro x hx
          have hπx : π x = m := (Finset.mem_filter.mp hx).2
          unfold kernelOp
          rw [← Finset.sum_subset (Finset.filter_subset (fun y => π y = m - δ) Finset.univ)]
          · refine Finset.sum_congr rfl (fun y hy => ?_)
            have hπy : π y = m - δ := (Finset.mem_filter.mp hy).2
            dsimp only [Mδ]; rw [if_pos (by omega)]
          · intro y _ hy
            have hne : π x - π y ≠ δ := by
              intro heq; apply hy
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩
            dsimp only [Mδ]; rw [if_neg hne, zero_mul]
        calc
          ∑ x ∈ Finset.univ.filter (fun x => π x = m), ‖kernelOp (Mδ δ) g x‖ ^ 2 * μ x
              = ∑ x ∈ Finset.univ.filter (fun x => π x = m),
                  ‖∑ y ∈ Finset.univ.filter (fun y => π y = m - δ), M x y * g y‖ ^ 2 * μ x :=
                Finset.sum_congr rfl (fun x hx => by rw [hker x hx])
          _ ≤ B ^ 2 * ∑ y ∈ Finset.univ.filter (fun y => π y = m - δ), ‖g y‖ ^ 2 * μ y :=
                hblock m (m - δ) (by simpa using hδ) g
      calc
        ∑ m ∈ im, ∑ x ∈ Finset.univ.filter (fun x => π x = m), ‖kernelOp (Mδ δ) g x‖ ^ 2 * μ x
            ≤ ∑ m ∈ im, B ^ 2 * ∑ y ∈ Finset.univ.filter (fun y => π y = m - δ), ‖g y‖ ^ 2 * μ y :=
              Finset.sum_le_sum hterm
        _ = B ^ 2 * ∑ m ∈ im, ∑ y ∈ Finset.univ.filter (fun y => π y = m - δ), ‖g y‖ ^ 2 * μ y := by
              rw [← Finset.mul_sum]
        _ ≤ B ^ 2 * ∑ m' ∈ im.image (fun m => m - δ) ∪ im,
              ∑ y ∈ Finset.univ.filter (fun y => π y = m'), ‖g y‖ ^ 2 * μ y := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg B)
              rw [← Finset.sum_image (f := fun m' => ∑ y ∈ Finset.univ.filter (fun y => π y = m'), ‖g y‖ ^ 2 * μ y)
                (g := fun m => m - δ) (by intro a _ b _ h; dsimp at h; omega)]
              exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
                (fun _ _ _ => Finset.sum_nonneg (fun y _ => mul_nonneg (sq_nonneg _) (hμ y)))
        _ = B ^ 2 * wNormSq μ g := by
              congr 1
              exact Finset.sum_fiberwise_of_maps_to
                (fun y _ => Finset.mem_union_right _ (Finset.mem_image_of_mem π (Finset.mem_univ y)))
                (fun y => ‖g y‖ ^ 2 * μ y)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB] at hsqrt
    exact hsqrt
  rw [hM_eq, kernelOp_add, kernelOp_add]
  have h1 := hshift (-1) (by norm_num)
  have h2 := hshift 0 (by norm_num)
  have h3 := hshift 1 (by norm_num)
  calc
    wNorm μ (fun x => (kernelOp (Mδ (-1)) g x + kernelOp (Mδ 0) g x) + kernelOp (Mδ 1) g x)
        ≤ wNorm μ (fun x => kernelOp (Mδ (-1)) g x + kernelOp (Mδ 0) g x) +
            wNorm μ (kernelOp (Mδ 1) g) := wNorm_add_le hμ _ _
    _ ≤ (wNorm μ (kernelOp (Mδ (-1)) g) + wNorm μ (kernelOp (Mδ 0) g)) +
          wNorm μ (kernelOp (Mδ 1) g) := add_le_add (wNorm_add_le hμ _ _) le_rfl
    _ ≤ (B * wNorm μ g + B * wNorm μ g) + B * wNorm μ g := by linarith
    _ = 3 * B * wNorm μ g := by ring

end WeightedL2Algebra

/-! ### Sector Decomposition of `symO`, Adjoint Symmetry, and Repeated-Copy Damping -/

section SectorDecomposition

variable {K J : ℕ} (D : DyadOperatorData K J)

/-- Indicator (`t' = b - a`) component of `pureGeomKernel`. -/
def pureGeomKernelInd (s t : D.State) : ℝ := by
  classical
  let Dval := D.D_of_list s.2
  let bval := D.b_of_list s.2
  let aval := D.a_of_list t.2
  let detv := det2 s.1.1 t.1.1
  let t' := detv / (Dval : ℤ)
  exact if D.EdgeCompat s.2 t.2 ∧ (Dval : ℤ) ∣ detv ∧
      D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
    (D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
      D.ψ₁ ((t' : ℝ) / D.Y) * (if t' - (bval : ℤ) + (aval : ℤ) = 0 then (1 : ℝ) else 0)
  else 0

/-- Major-arc (`K_maj`) component of `pureGeomKernel`. -/
def pureGeomKernelArc (K_maj : ℤ → ℝ) (s t : D.State) : ℝ := by
  classical
  let Dval := D.D_of_list s.2
  let bval := D.b_of_list s.2
  let aval := D.a_of_list t.2
  let detv := det2 s.1.1 t.1.1
  let t' := detv / (Dval : ℤ)
  exact if D.EdgeCompat s.2 t.2 ∧ (Dval : ℤ) ∣ detv ∧
      D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
    (D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
      D.ψ₁ ((t' : ℝ) / D.Y) * K_maj (t' - (bval : ℤ) + (aval : ℤ))
  else 0

lemma pureGeomKernel_eq_ind_sub_arc (K_maj : ℤ → ℝ)
    (hKarc : ∀ n : ℤ, D.K_arc n = (if n = 0 then (1 : ℝ) else 0) - K_maj n) (s t : D.State) :
    D.pureGeomKernel s t = pureGeomKernelInd D s t - pureGeomKernelArc D K_maj s t := by
  classical
  unfold DyadOperatorData.pureGeomKernel pureGeomKernelInd pureGeomKernelArc
  dsimp only
  by_cases h : D.EdgeCompat s.2 t.2 ∧ (D.D_of_list s.2 : ℤ) ∣ det2 s.1.1 t.1.1 ∧
      D.d₀ ≤ (D.D_of_list s.2 : ℝ) ∧ (D.D_of_list s.2 : ℝ) < 2 * D.d₀
  · rw [if_pos h, if_pos h, if_pos h, hKarc]; ring
  · rw [if_neg h, if_neg h, if_neg h, sub_zero]

/-- Permutation-averaged indicator kernel. -/
def symPureGeomKernelInd (s t : D.State) : ℝ :=
  ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
    ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
      pureGeomKernelInd D (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)

/-- Permutation-averaged major-arc kernel. -/
def symPureGeomKernelArc (K_maj : ℤ → ℝ) (s t : D.State) : ℝ :=
  ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
    ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
      pureGeomKernelArc D K_maj (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)

lemma symPureGeomKernel_eq_ind_sub_arc (K_maj : ℤ → ℝ)
    (hKarc : ∀ n : ℤ, D.K_arc n = (if n = 0 then (1 : ℝ) else 0) - K_maj n) (s t : D.State) :
    D.symPureGeomKernel s t = symPureGeomKernelInd D s t - symPureGeomKernelArc D K_maj s t := by
  unfold DyadOperatorData.symPureGeomKernel symPureGeomKernelInd symPureGeomKernelArc
  simp_rw [pureGeomKernel_eq_ind_sub_arc D K_maj hKarc, Finset.sum_sub_distrib]
  ring

/-- Good-state projected indicator edge kernel at step `k`. -/
def edgeKernelGoodInd (p3 : ℝ × ℝ × ℝ) {R : ℕ} (k : Fin (2 * R)) (s t : D.State) : ℝ := by
  classical
  exact if vertexOK D p3 s ∧ vertexOK D p3 t then
    (if k.1 % 2 = 0 then symPureGeomKernelInd D s t else symPureGeomKernelInd D t s)
  else 0

/-- Good-state projected major-arc edge kernel at step `k`. -/
def edgeKernelGoodArc (K_maj : ℤ → ℝ) (p3 : ℝ × ℝ × ℝ) {R : ℕ} (k : Fin (2 * R))
    (s t : D.State) : ℝ := by
  classical
  exact if vertexOK D p3 s ∧ vertexOK D p3 t then
    (if k.1 % 2 = 0 then symPureGeomKernelArc D K_maj s t else symPureGeomKernelArc D K_maj t s)
  else 0

lemma edgeKernelGood_eq_ind_sub_arc (K_maj : ℤ → ℝ)
    (hKarc : ∀ n : ℤ, D.K_arc n = (if n = 0 then (1 : ℝ) else 0) - K_maj n)
    (p3 : ℝ × ℝ × ℝ) {R : ℕ} (k : Fin (2 * R)) (s t : D.State) :
    edgeKernelGood D p3 k s t =
      edgeKernelGoodInd D p3 k s t - edgeKernelGoodArc D K_maj p3 k s t := by
  classical
  unfold edgeKernelGood edgeKernel edgeKernelGoodInd edgeKernelGoodArc
  split_ifs with h1 h2
  · exact symPureGeomKernel_eq_ind_sub_arc D K_maj hKarc s t
  · exact symPureGeomKernel_eq_ind_sub_arc D K_maj hKarc t s
  · ring

/-- Band-transfer sector kernel `O_{S, I}` for arbitrary edge kernel `K_edge` and band subsets
`S, I ⊆ Fin K` (`S` = prime-list-to-memory transfers, `I` = memory-to-list transfers). -/
def symOKernelSector {cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (K_edge : D.State → D.State → ℝ) (S I : Finset (Fin K))
    (x y : SymState D cap) : ℂ := by
  classical
  let s := x.1
  let t := y.1
  let M := x.2.1
  let M' := y.2.1
  let L := stateList D s
  let L' := stateList D t
  let z_s := stateLine D s
  let z_t := stateLine D t
  exact if ∀ p ∈ L ∩ L', z_s p = z_t p then
    (K_edge s t : ℂ) *
      ∑ dep ∈ (L \ L').powerset.filter (fun dep => dep.image D.bandOf = S),
        ∑ ret ∈ (L' \ L).powerset.filter (fun ret => ret.image D.bandOf = I),
          if (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧
             (M + tokMultiset D z_s dep) - tokMultiset D z_t ret = M' then
            (((∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
              ((ϑ : ℝ) ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
                (M'.filter (fun u => u.2 = z_t u.1)).card)) *
              (∏ p ∈ ret, (((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)) *
              (∏ p ∈ (L' \ L) \ ret, ν p) : ℝ) : ℂ)
          else 0
  else 0

/-- Positive real majorant kernel for sector `(S, I)`. -/
def symOKernelAbsSector {cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (K_edge : D.State → D.State → ℝ) (S I : Finset (Fin K))
    (x y : SymState D cap) : ℝ := by
  classical
  let s := x.1
  let t := y.1
  let M := x.2.1
  let M' := y.2.1
  let L := stateList D s
  let L' := stateList D t
  let z_s := stateLine D s
  let z_t := stateLine D t
  exact if ∀ p ∈ L ∩ L', z_s p = z_t p then
    |K_edge s t| *
      ∑ dep ∈ (L \ L').powerset.filter (fun dep => dep.image D.bandOf = S),
        ∑ ret ∈ (L' \ L).powerset.filter (fun ret => ret.image D.bandOf = I),
          if (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧
             (M + tokMultiset D z_s dep) - tokMultiset D z_t ret = M' then
            (∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
              (|(ϑ : ℝ)| ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
                (M'.filter (fun u => u.2 = z_t u.1)).card)) *
              (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
              (∏ p ∈ (L' \ L) \ ret, |ν p|)
          else 0
  else 0

lemma symOKernelAbsSector_nonneg {cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (K_edge : D.State → D.State → ℝ) (S I : Finset (Fin K)) (x y : SymState D cap) :
    0 ≤ symOKernelAbsSector D ν ϑ K_edge S I x y := by
  classical
  unfold symOKernelAbsSector
  dsimp only
  split_ifs
  · refine mul_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ?_)))
    split_ifs
    · refine mul_nonneg (mul_nonneg (mul_nonneg ?_ (by positivity)) ?_) ?_
      · exact Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
      · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
      · exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    · exact le_rfl
  · exact le_rfl

lemma norm_symOKernelSector_le {cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (K_edge : D.State → D.State → ℝ) (S I : Finset (Fin K)) (x y : SymState D cap) :
    ‖symOKernelSector D ν ϑ K_edge S I x y‖ ≤ symOKernelAbsSector D ν ϑ K_edge S I x y := by
  classical
  unfold symOKernelSector symOKernelAbsSector
  dsimp only
  split_ifs with hline
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun dep _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ret _ => ?_))
    split_ifs with hc
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_pow, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
      have hcnt :
          (∏ p ∈ ret, |(x.2.1.count ⟨p, stateLine D y.1 p⟩ : ℝ)|) =
            ∏ p ∈ ret, (x.2.1.count ⟨p, stateLine D y.1 p⟩ : ℝ) :=
        Finset.prod_congr rfl (fun p _ => abs_of_nonneg (Nat.cast_nonneg _))
      rw [hcnt]
    · rw [norm_zero]
  · rw [norm_zero]

/-- Exact linearity of `symOKernelSector` in `K_edge`. -/
lemma symOKernelSector_sub {cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (K₁ K₂ : D.State → D.State → ℝ) (S I : Finset (Fin K)) (x y : SymState D cap) :
    symOKernelSector D ν ϑ (fun s t => K₁ s t - K₂ s t) S I x y =
      symOKernelSector D ν ϑ K₁ S I x y - symOKernelSector D ν ϑ K₂ S I x y := by
  classical
  unfold symOKernelSector
  dsimp only
  split_ifs
  · push_cast; ring
  · ring

/-- **Exact Partition of Unity (`4^K` Band-Transfer Sectors):**
`symOKernel D p3 ν ϑ k (fun _ _ _ => 1)` equals identically the sum of `symOKernelSector` over
all pairs `(S, I) ∈ 𝒫(Fin K) × 𝒫(Fin K)`. -/
theorem symOKernel_eq_sum_sectors {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (k : Fin (2 * R)) (x y : SymState D cap) :
    symOKernel D p3 ν ϑ k (fun _ _ _ => 1) x y =
      ∑ p ∈ (Finset.univ : Finset (Fin K)).powerset ×ˢ (Finset.univ : Finset (Fin K)).powerset,
        symOKernelSector D ν ϑ (edgeKernelGood D p3 k) p.1 p.2 x y := by
  classical
  unfold symOKernel symOKernelSector
  dsimp only
  split_ifs with hline
  · rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    refine congrArg ((edgeKernelGood D p3 k x.1 y.1 : ℂ) * ·) ?_
    have hpart_dep : ∀ f : Finset D.PrimeElt → ℂ,
        ∑ dep ∈ (stateList D x.1 \ stateList D y.1).powerset, f dep =
          ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
            ∑ dep ∈ (stateList D x.1 \ stateList D y.1).powerset.filter (fun dep => dep.image D.bandOf = S),
              f dep := fun f =>
      (Finset.sum_fiberwise_of_maps_to
        (fun dep _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) f).symm
    have hpart_ret : ∀ g : Finset D.PrimeElt → ℂ,
        ∑ ret ∈ (stateList D y.1 \ stateList D x.1).powerset, g ret =
          ∑ I ∈ (Finset.univ : Finset (Fin K)).powerset,
            ∑ ret ∈ (stateList D y.1 \ stateList D x.1).powerset.filter (fun ret => ret.image D.bandOf = I),
              g ret := fun g =>
      (Finset.sum_fiberwise_of_maps_to
        (fun ret _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) g).symm
    rw [hpart_dep]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    have h1 : ∀ dep, (∑ ret ∈ (stateList D y.1 \ stateList D x.1).powerset,
        if (∀ p ∈ ret, 1 ≤ x.2.1.count ⟨p, stateLine D y.1 p⟩) ∧
            x.2.1 + tokMultiset D (stateLine D x.1) dep - tokMultiset D (stateLine D y.1) ret = y.2.1 then
          (((∏ p ∈ ret, (x.2.1.count ⟨p, stateLine D y.1 p⟩ : ℝ)) *
            (ϑ : ℝ) ^ ((x.2.1.filter (fun u => u.2 = stateLine D x.1 u.1)).card +
              (y.2.1.filter (fun u => u.2 = stateLine D y.1 u.1)).card) *
            (∏ p ∈ ret, (((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)) *
            ∏ p ∈ (stateList D y.1 \ stateList D x.1) \ ret, ν p : ℝ) : ℂ) * 1
        else 0) =
      ∑ I ∈ (Finset.univ : Finset (Fin K)).powerset,
        ∑ ret ∈ (stateList D y.1 \ stateList D x.1).powerset.filter (fun ret => ret.image D.bandOf = I),
          if (∀ p ∈ ret, 1 ≤ x.2.1.count ⟨p, stateLine D y.1 p⟩) ∧
              x.2.1 + tokMultiset D (stateLine D x.1) dep - tokMultiset D (stateLine D y.1) ret = y.2.1 then
            (((∏ p ∈ ret, (x.2.1.count ⟨p, stateLine D y.1 p⟩ : ℝ)) *
              (ϑ : ℝ) ^ ((x.2.1.filter (fun u => u.2 = stateLine D x.1 u.1)).card +
                (y.2.1.filter (fun u => u.2 = stateLine D y.1 u.1)).card) *
              (∏ p ∈ ret, (((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)) *
              ∏ p ∈ (stateList D y.1 \ stateList D x.1) \ ret, ν p : ℝ) : ℂ)
          else 0 := by
      intro dep
      simp_rw [mul_one]
      exact hpart_ret _
    rw [Finset.sum_congr rfl (fun dep _ => h1 dep)]
    exact Finset.sum_comm
  · simp

/-- **Exact Three-Part Operator Decomposition of `symO` (`paper/main.tex` lines 656–663):**
`symO = O_j^{(0)} + ∑_{(S,I) ≠ (∅,∅)} (O_{j,S,I}^{(ind)} - O_{j,S,I}^{(arc)})`
and its `wNorm (muSym D ν)` triangle inequality. -/
theorem symO_norm_le_three_parts {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ)
    (hν : ∀ p, 0 < ν p) (ϑ : ℝˣ) (K_maj : ℤ → ℝ)
    (hKarc : ∀ n : ℤ, D.K_arc n = (if n = 0 then (1 : ℝ) else 0) - K_maj n)
    (k : Fin (2 * R)) (v : SymState D cap → ℂ) :
    let pairs := ((Finset.univ : Finset (Fin K)).powerset ×ˢ
      (Finset.univ : Finset (Fin K)).powerset).filter (fun p => p.1.Nonempty ∨ p.2.Nonempty)
    wNorm (muSym D ν) (symO D p3 ν ϑ k v) ≤
      wNorm (muSym D ν) (kernelOp (symOKernelSector D ν ϑ (edgeKernelGood D p3 k) ∅ ∅) v) +
      ∑ p ∈ pairs, wNorm (muSym D ν)
        (kernelOp (symOKernelSector D ν ϑ (edgeKernelGoodInd D p3 k) p.1 p.2) v) +
      ∑ p ∈ pairs, wNorm (muSym D ν)
        (kernelOp (symOKernelSector D ν ϑ (edgeKernelGoodArc D K_maj p3 k) p.1 p.2) v) := by
  classical
  intro pairs
  have hμ : ∀ x : SymState D cap, 0 ≤ muSym D ν x := fun x => le_of_lt (muSym_pos D ν hν x)
  let allPairs := (Finset.univ : Finset (Fin K)).powerset ×ˢ (Finset.univ : Finset (Fin K)).powerset
  have hmem0 : (∅, ∅) ∈ allPairs := Finset.mem_product.mpr ⟨Finset.empty_mem_powerset _, Finset.empty_mem_powerset _⟩
  have herase : allPairs.erase (∅, ∅) = pairs := by
    ext ⟨S, I⟩
    simp only [Finset.mem_erase, Finset.mem_filter, pairs, allPairs, Prod.mk.injEq, ne_eq,
      not_and_or, Finset.nonempty_iff_ne_empty]
    tauto
  have hker_eq : (symOKernel (cap := cap) D p3 ν ϑ k (fun _ _ _ => 1) : SymState D cap → SymState D cap → ℂ) =
      fun x y => symOKernelSector D ν ϑ (edgeKernelGood D p3 k) ∅ ∅ x y +
        ∑ p ∈ pairs,
          (symOKernelSector D ν ϑ (edgeKernelGoodInd D p3 k) p.1 p.2 x y -
           symOKernelSector D ν ϑ (edgeKernelGoodArc D K_maj p3 k) p.1 p.2 x y) := by
    ext x y
    rw [symOKernel_eq_sum_sectors D p3 ν ϑ k x y, ← Finset.add_sum_erase allPairs _ hmem0, herase]
    congr 1
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hsub : edgeKernelGood D p3 k =
        fun s t => edgeKernelGoodInd D p3 k s t - edgeKernelGoodArc D K_maj p3 k s t := by
      ext s t; exact edgeKernelGood_eq_ind_sub_arc D K_maj hKarc p3 k s t
    rw [hsub, symOKernelSector_sub]
  unfold symO
  rw [hker_eq, kernelOp_add, kernelOp_sum]
  have h1 := wNorm_add_le hμ
    (kernelOp (symOKernelSector D ν ϑ (edgeKernelGood D p3 k) ∅ ∅) v)
    (fun x => ∑ p ∈ pairs, kernelOp (fun x' y' =>
      symOKernelSector D ν ϑ (edgeKernelGoodInd D p3 k) p.1 p.2 x' y' -
      symOKernelSector D ν ϑ (edgeKernelGoodArc D K_maj p3 k) p.1 p.2 x' y') v x)
  have h2 := wNorm_sum_le hμ pairs (fun p =>
    kernelOp (fun x' y' =>
      symOKernelSector D ν ϑ (edgeKernelGoodInd D p3 k) p.1 p.2 x' y' -
      symOKernelSector D ν ϑ (edgeKernelGoodArc D K_maj p3 k) p.1 p.2 x' y') v)
  have h3 : ∑ p ∈ pairs, wNorm (muSym D ν)
      (kernelOp (fun x' y' =>
        symOKernelSector D ν ϑ (edgeKernelGoodInd D p3 k) p.1 p.2 x' y' -
        symOKernelSector D ν ϑ (edgeKernelGoodArc D K_maj p3 k) p.1 p.2 x' y') v) ≤
      ∑ p ∈ pairs, (wNorm (muSym D ν)
          (kernelOp (symOKernelSector D ν ϑ (edgeKernelGoodInd D p3 k) p.1 p.2) v) +
        wNorm (muSym D ν)
          (kernelOp (symOKernelSector D ν ϑ (edgeKernelGoodArc D K_maj p3 k) p.1 p.2) v)) := by
    refine Finset.sum_le_sum (fun p _ => ?_)
    rw [kernelOp_sub]
    exact wNorm_sub_le hμ _ _
  rw [Finset.sum_add_distrib] at h3
  linarith

/-- Helper: exact Fock-measure ratio for a single disjoint `(dep, ret)` move (reproduced directly
so `symOKernelAbsSector_mul_mu_symm` does not depend on private helpers). -/
private lemma muMem_dep_ret_ratio_sector (ν : D.PrimeElt → ℝ)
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
  classical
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

/-- **Exact Sector Adjoint Symmetry (`S ↔ I` Swap):**
`symOKernelAbsSector K_edge S I x y * muSym x = symOKernelAbsSector (flip K_edge) I S y x * muSym y`! -/
theorem symOKernelAbsSector_mul_mu_symm {cap : ℕ} (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ)
    (hν : ∀ p, 0 < ν p)
    (K_edge : D.State → D.State → ℝ) (S I : Finset (Fin K)) (x y : SymState D cap) :
    symOKernelAbsSector D ν ϑ K_edge S I x y * muSym D ν x =
      symOKernelAbsSector D ν ϑ (fun t s => K_edge s t) I S y x * muSym D ν y := by
  classical
  let s := x.1; let t := y.1
  let M := x.2.1; let M' := y.2.1
  let L := stateList D s; let L' := stateList D t
  let z_s := stateLine D s; let z_t := stateLine D t
  unfold symOKernelAbsSector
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
    have hdep_sub : dep ⊆ L \ L' := Finset.mem_powerset.mp (Finset.mem_filter.mp hdep).1
    have hret_sub : ret ⊆ L' \ L := Finset.mem_powerset.mp (Finset.mem_filter.mp hret).1
    have hdisj_pr : Disjoint dep ret := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_sdiff.mp (hdep_sub hp1)).2 (Finset.mem_sdiff.mp (hret_sub hp2)).1
    have hiff_M :
        ((∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧
          M + tokMultiset D z_s dep - tokMultiset D z_t ret = M') ↔
        ((∀ p ∈ dep, 1 ≤ M'.count ⟨p, z_s p⟩) ∧
          M' + tokMultiset D z_t ret - tokMultiset D z_s dep = M) := by
      have hsub_le_L : ∀ A : Multiset (Tok D),
          (∀ p ∈ ret, 1 ≤ A.count ⟨p, z_t p⟩) ↔ tokMultiset D z_t ret ≤ A := by
        intro A
        rw [Multiset.le_iff_count]
        constructor
        · intro h u
          rw [count_tokMultiset]
          split_ifs with hu
          · have : u = ⟨u.1, z_t u.1⟩ := Sigma.ext rfl (heq_of_eq hu.2)
            rw [this]; exact h u.1 hu.1
          · exact Nat.zero_le _
        · intro h p hp
          have := h ⟨p, z_t p⟩
          rw [count_tokMultiset, if_pos ⟨hp, rfl⟩] at this
          exact this
      have hsub_le_R : ∀ A : Multiset (Tok D),
          (∀ p ∈ dep, 1 ≤ A.count ⟨p, z_s p⟩) ↔ tokMultiset D z_s dep ≤ A := by
        intro A
        rw [Multiset.le_iff_count]
        constructor
        · intro h u
          rw [count_tokMultiset]
          split_ifs with hu
          · have : u = ⟨u.1, z_s u.1⟩ := Sigma.ext rfl (heq_of_eq hu.2)
            rw [this]; exact h u.1 hu.1
          · exact Nat.zero_le _
        · intro h p hp
          have := h ⟨p, z_s p⟩
          rw [count_tokMultiset, if_pos ⟨hp, rfl⟩] at this
          exact this
      rw [hsub_le_L, hsub_le_R]
      constructor
      · rintro ⟨hle, heq⟩
        have hsum : M' + tokMultiset D z_t ret = M + tokMultiset D z_s dep := by
          rw [← heq]
          exact tsub_add_cancel_of_le (hle.trans (Multiset.le_add_right M _))
        refine ⟨?_, ?_⟩
        · rw [Multiset.le_iff_count]
          intro u
          have hc := congrArg (fun X => X.count u) hsum
          simp only [Multiset.count_add, count_tokMultiset] at hc
          rw [count_tokMultiset]
          split_ifs with hu
          · have hnot : ¬ (u.1 ∈ ret ∧ u.2 = z_t u.1) := fun hr =>
              Finset.disjoint_left.mp hdisj_pr hu.1 hr.1
            rw [if_pos hu, if_neg hnot, add_zero] at hc
            omega
          · exact Nat.zero_le _
        · rw [hsum]; exact add_tsub_cancel_right M _
      · rintro ⟨hle, heq⟩
        have hsum : M + tokMultiset D z_s dep = M' + tokMultiset D z_t ret := by
          rw [← heq]
          exact tsub_add_cancel_of_le (hle.trans (Multiset.le_add_right M' _))
        refine ⟨?_, ?_⟩
        · rw [Multiset.le_iff_count]
          intro u
          have hc := congrArg (fun X => X.count u) hsum
          simp only [Multiset.count_add, count_tokMultiset] at hc
          rw [count_tokMultiset]
          split_ifs with hu
          · have hnot : ¬ (u.1 ∈ dep ∧ u.2 = z_s u.1) := fun hd =>
              Finset.disjoint_left.mp hdisj_pr hd.1 hu.1
            rw [if_pos hu, if_neg hnot, add_zero] at hc
            omega
          · exact Nat.zero_le _
        · rw [hsum]; exact add_tsub_cancel_right M' _
    by_cases hc : (∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩) ∧
        M + tokMultiset D z_s dep - tokMultiset D z_t ret = M'
    · rw [if_pos hc, if_pos (hiff_M.mp hc)]
      have hsum : M' + tokMultiset D z_t ret = M + tokMultiset D z_s dep := by
        rw [← hc.2]
        refine tsub_add_cancel_of_le ?_
        rw [Multiset.le_iff_count]
        intro u
        rw [count_tokMultiset]
        split_ifs with hu
        · have : u = ⟨u.1, z_t u.1⟩ := Sigma.ext rfl (heq_of_eq hu.2)
          rw [this]
          exact (hc.1 u.1 hu.1).trans (by simp [Multiset.count_add])
        · exact Nat.zero_le _
      have hcnt_rel : ∀ u : Tok D,
          (u.1 ∈ dep ∧ u.2 = z_s u.1 → M'.count u = M.count u + 1) ∧
          (u.1 ∈ ret ∧ u.2 = z_t u.1 → M.count u = M'.count u + 1) ∧
          (¬ (u.1 ∈ dep ∧ u.2 = z_s u.1) → ¬ (u.1 ∈ ret ∧ u.2 = z_t u.1) → M'.count u = M.count u) := by
        intro u
        have hc' := congrArg (fun X => X.count u) hsum
        simp only [Multiset.count_add, count_tokMultiset] at hc'
        refine ⟨fun hd => ?_, fun hr => ?_, fun hnd hnr => ?_⟩
        · have hnr : ¬ (u.1 ∈ ret ∧ u.2 = z_t u.1) := fun hr => Finset.disjoint_left.mp hdisj_pr hd.1 hr.1
          rw [if_pos hd, if_neg hnr] at hc'; omega
        · have hnd : ¬ (u.1 ∈ dep ∧ u.2 = z_s u.1) := fun hd => Finset.disjoint_left.mp hdisj_pr hd.1 hr.1
          rw [if_pos hr, if_neg hnd] at hc'; omega
        · rw [if_neg hnd, if_neg hnr] at hc'; omega
      have hmem_rat := muMem_dep_ret_ratio_sector D ν z_s z_t M M' dep ret hdisj_pr hcnt_rel
      have hstate_L : muState D ν s = (∏ p ∈ L ∩ L', |ν p|) * (∏ p ∈ dep, |ν p|) *
          (∏ p ∈ (L \ L') \ dep, |ν p|) := by
        unfold muState
        have h1 : L = (L \ L') ∪ (L ∩ L') := (Finset.sdiff_union_inter L L').symm
        have h2 : L \ L' = dep ∪ ((L \ L') \ dep) := (Finset.union_sdiff_of_subset hdep_sub).symm
        have hd1 : Disjoint (L \ L') (L ∩ L') := Finset.disjoint_sdiff_inter L L'
        change ∏ p ∈ L, |ν p| = _
        conv_lhs => rw [h1, Finset.prod_union hd1, h2, Finset.prod_union Finset.disjoint_sdiff]
        ring
      have hstate_R : muState D ν t = (∏ p ∈ L ∩ L', |ν p|) * (∏ p ∈ ret, |ν p|) *
          (∏ p ∈ (L' \ L) \ ret, |ν p|) := by
        unfold muState
        have h1 : L' = (L' \ L) ∪ (L' ∩ L) := (Finset.sdiff_union_inter L' L).symm
        have h2 : L' \ L = ret ∪ ((L' \ L) \ ret) := (Finset.union_sdiff_of_subset hret_sub).symm
        have hd1 : Disjoint (L' \ L) (L' ∩ L) := Finset.disjoint_sdiff_inter L' L
        change ∏ p ∈ L', |ν p| = _
        conv_lhs => rw [h1, Finset.prod_union hd1, Finset.inter_comm L' L, h2, Finset.prod_union Finset.disjoint_sdiff]
        ring
      have hV_inv_mul : ∀ A : Finset D.PrimeElt,
          (∏ p ∈ A, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) *
            (∏ p ∈ A, |(D.V_primeUnit p : ℝ) * ν p|) = ∏ p ∈ A, |ν p| := by
        intro A
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        have hVp : (D.V_primeUnit p : ℝ) ≠ 0 := Units.ne_zero _
        rw [abs_mul, Units.val_inv_eq_inv_val, abs_inv, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hVp), one_mul]
      have hV_dep_ne : (∏ p ∈ dep, |(D.V_primeUnit p : ℝ)|) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun p _ => abs_ne_zero.mpr (Units.ne_zero _))
      have hV_ret_ne : (∏ p ∈ ret, |(D.V_primeUnit p : ℝ)|) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun p _ => abs_ne_zero.mpr (Units.ne_zero _))
      have hV_inv_dep : (∏ p ∈ dep, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) =
          (∏ p ∈ dep, |(D.V_primeUnit p : ℝ)|)⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl (fun p _ => by rw [Units.val_inv_eq_inv_val, abs_inv])
      have hV_inv_ret : (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) =
          (∏ p ∈ ret, |(D.V_primeUnit p : ℝ)|)⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl (fun p _ => by rw [Units.val_inv_eq_inv_val, abs_inv])
      have hVnu_dep : (∏ p ∈ dep, |(D.V_primeUnit p : ℝ) * ν p|) =
          (∏ p ∈ dep, |(D.V_primeUnit p : ℝ)|) * (∏ p ∈ dep, |ν p|) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun p _ => abs_mul _ _)
      have hVnu_ret : (∏ p ∈ ret, |(D.V_primeUnit p : ℝ) * ν p|) =
          (∏ p ∈ ret, |(D.V_primeUnit p : ℝ)|) * (∏ p ∈ ret, |ν p|) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun p _ => abs_mul _ _)
      have hν_dep_ne : (∏ p ∈ dep, |ν p|) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun p _ => abs_ne_zero.mpr (ne_of_gt (hν p)))
      have hν_ret_ne : (∏ p ∈ ret, |ν p|) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun p _ => abs_ne_zero.mpr (ne_of_gt (hν p)))
      rw [hVnu_dep, hVnu_ret] at hmem_rat
      unfold muSym
      change _ * (muState D ν s * muMem D ν M) = _ * (muState D ν t * muMem D ν M')
      rw [hstate_L, hstate_R, hV_inv_dep, hV_inv_ret, add_comm (M'.filter _).card]
      field_simp [hV_dep_ne, hV_ret_ne]
      linear_combination
        (∏ p ∈ L ∩ L', |ν p|) * (∏ p ∈ (L \ L') \ dep, |ν p|) *
        (∏ p ∈ (L' \ L) \ ret, |ν p|) *
        |(ϑ : ℝ)| ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
          (M'.filter (fun u => u.2 = z_t u.1)).card) * hmem_rat
    · rw [if_neg hc, if_neg (mt hiff_M.mpr hc), zero_mul, zero_mul]
  · rw [if_neg hline, if_neg (mt hline_iff.mpr hline), zero_mul, zero_mul]

/-- **General Sector Weighted Schur Norm Bound:**
if `symOKernelAbsSector K_edge S I` has `v₀^{|M|}`-weighted row sum `≤ R_bd` and
`symOKernelAbsSector (flip K_edge) I S` has `v₀^{|M|}`-weighted row sum `≤ C_bd`, then
`wNorm (muSym D ν) (kernelOp (symOKernelSector K_edge S I) g) ≤ √(R_bd * C_bd) * wNorm (muSym D ν) g`! -/
theorem symOKernelSector_norm_le {cap : ℕ} (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) (ϑ : ℝˣ)
    (K_edge : D.State → D.State → ℝ) (S I : Finset (Fin K))
    {v₀ R_bd C_bd : ℝ} (hv₀ : 0 < v₀) (hR : 0 ≤ R_bd) (hC : 0 ≤ C_bd)
    (hrow : ∀ x : SymState D cap,
      ∑ y : SymState D cap,
        symOKernelAbsSector D ν ϑ K_edge S I x y * (v₀ ^ y.2.1.card / v₀ ^ x.2.1.card) ≤ R_bd)
    (hcol : ∀ y : SymState D cap,
      ∑ x : SymState D cap,
        symOKernelAbsSector D ν ϑ (fun t s => K_edge s t) I S y x * (v₀ ^ x.2.1.card / v₀ ^ y.2.1.card) ≤ C_bd)
    (g : SymState D cap → ℂ) :
    wNorm (muSym D ν) (kernelOp (symOKernelSector D ν ϑ K_edge S I) g) ≤
      Real.sqrt (R_bd * C_bd) * wNorm (muSym D ν) g := by
  let w : SymState D cap → ℝ := fun x => v₀ ^ x.2.1.card
  have hw_pos : ∀ x : SymState D cap, 0 < w x := fun x => pow_pos hv₀ _
  refine weighted_schur_norm_le (muSym D ν) w (muSym_pos D ν hν) hw_pos
    (symOKernelSector D ν ϑ K_edge S I) R_bd C_bd hR hC ?_ ?_ g
  · intro x
    calc
      ∑ y : SymState D cap, ‖symOKernelSector D ν ϑ K_edge S I x y‖ * (w y / w x)
          ≤ ∑ y : SymState D cap, symOKernelAbsSector D ν ϑ K_edge S I x y * (w y / w x) :=
            Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right
              (norm_symOKernelSector_le D ν ϑ K_edge S I x y)
              (div_nonneg (le_of_lt (hw_pos y)) (le_of_lt (hw_pos x))))
      _ ≤ R_bd := hrow x
  · intro y
    have hμy_pos : 0 < muSym D ν y := muSym_pos D ν hν y
    calc
      ∑ x : SymState D cap, ‖symOKernelSector D ν ϑ K_edge S I x y‖ *
          (muSym D ν x / muSym D ν y) * (w x / w y)
          ≤ ∑ x : SymState D cap, symOKernelAbsSector D ν ϑ K_edge S I x y *
              (muSym D ν x / muSym D ν y) * (w x / w y) :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (norm_symOKernelSector_le D ν ϑ K_edge S I x y)
                (div_nonneg (le_of_lt (muSym_pos D ν hν x)) (le_of_lt hμy_pos)))
              (div_nonneg (le_of_lt (hw_pos x)) (le_of_lt (hw_pos y))))
      _ = ∑ x : SymState D cap,
            symOKernelAbsSector D ν ϑ (fun t s => K_edge s t) I S y x * (w x / w y) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            have hsym := symOKernelAbsSector_mul_mu_symm D ν ϑ hν K_edge S I x y
            have hne : muSym D ν y ≠ 0 := ne_of_gt hμy_pos
            have h1 : symOKernelAbsSector D ν ϑ K_edge S I x y * (muSym D ν x / muSym D ν y) =
                symOKernelAbsSector D ν ϑ (fun t s => K_edge s t) I S y x := by
              rw [← mul_div_assoc, hsym, mul_div_cancel_right₀ _ hne]
            rw [h1]
      _ ≤ C_bd := hcol y

/-- **Repeated-Coordinate Geometric Damping on `SymState D cap` (`paper/main.tex` line 658):**
if `M' = (M + tokMultiset z_s dep) - tokMultiset z_t ret` with `Disjoint dep ret`,
`∀ p ∈ ret, 1 ≤ M.count ⟨p, z_t p⟩`, and `|ϑ| < 1`, then
`(∏ p ∈ ret, M.count ⟨p, z_t p⟩) * |ϑ|^(h_s + h_t) ≤ (1 / (1 - |ϑ|)) ^ ret.card`. -/
theorem prod_count_mul_theta_pow_le {ϑ : ℝˣ} (hϑ : |(ϑ : ℝ)| < 1)
    (z_s z_t : (p : D.PrimeElt) → Option (ZMod p.1))
    (M M' : Multiset (Tok D)) (dep ret : Finset D.PrimeElt)
    (hdisj : Disjoint dep ret)
    (hM' : (M + tokMultiset D z_s dep) - tokMultiset D z_t ret = M') :
    (∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
        |(ϑ : ℝ)| ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
          (M'.filter (fun u => u.2 = z_t u.1)).card) ≤
      (1 / (1 - |(ϑ : ℝ)|)) ^ ret.card := by
  classical
  have hϑ0 : 0 ≤ |(ϑ : ℝ)| := abs_nonneg _
  have hϑ1 : |(ϑ : ℝ)| ≤ 1 := le_of_lt hϑ
  -- Show `∑ p ∈ ret, (M.count ⟨p, z_t p⟩ - 1) ≤ (M'.filter (fun u => u.2 = z_t u.1)).card`
  have hcard_ge : ∑ p ∈ ret, (M.count ⟨p, z_t p⟩ - 1) ≤
      (M'.filter (fun u => u.2 = z_t u.1)).card := by
    have hcount_M' : ∀ p ∈ ret, M'.count ⟨p, z_t p⟩ = M.count ⟨p, z_t p⟩ - 1 := by
      intro p hp
      rw [← hM', Multiset.count_sub, Multiset.count_add, count_tokMultiset, count_tokMultiset]
      have hnd : ¬ (p ∈ dep ∧ z_t p = z_s p) := fun h => Finset.disjoint_left.mp hdisj h.1 hp
      rw [if_neg hnd, if_pos ⟨hp, rfl⟩, add_zero]
    have hcard_eq : ∀ A : Multiset (Tok D),
        A.card = ∑ u : Tok D, A.count u := by
      intro A
      induction A using Multiset.induction_on with
      | empty => simp
      | cons a A ih =>
          rw [Multiset.card_cons, ih]
          simp_rw [Multiset.count_cons]
          rw [Finset.sum_add_distrib]
          have h1 : (∑ u : Tok D, if u = a then 1 else 0) = 1 := by
            rw [Finset.sum_ite_eq' Finset.univ a (fun _ => 1), if_pos (Finset.mem_univ a)]
          omega
    rw [hcard_eq]
    have hsub : ret.image (fun p => (⟨p, z_t p⟩ : Tok D)) ⊆ Finset.univ := Finset.subset_univ _
    calc
      ∑ p ∈ ret, (M.count ⟨p, z_t p⟩ - 1)
          = ∑ p ∈ ret, (M'.filter (fun u => u.2 = z_t u.1)).count ⟨p, z_t p⟩ := by
            refine Finset.sum_congr rfl (fun p hp => ?_)
            rw [Multiset.count_filter_of_pos (p := fun u : Tok D => u.2 = z_t u.1) rfl, hcount_M' p hp]
      _ = ∑ u ∈ ret.image (fun p => (⟨p, z_t p⟩ : Tok D)),
            (M'.filter (fun u => u.2 = z_t u.1)).count u := by
            symm
            exact Finset.sum_image (fun _ _ _ _ h => congrArg Sigma.fst h)
      _ ≤ ∑ u : Tok D, (M'.filter (fun u => u.2 = z_t u.1)).count u :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hpow_le :
      |(ϑ : ℝ)| ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
        (M'.filter (fun u => u.2 = z_t u.1)).card) ≤
      |(ϑ : ℝ)| ^ (∑ p ∈ ret, (M.count ⟨p, z_t p⟩ - 1)) :=
    pow_le_pow_of_le_one hϑ0 hϑ1 (hcard_ge.trans (Nat.le_add_left _ _))
  calc
    (∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
        |(ϑ : ℝ)| ^ ((M.filter (fun u => u.2 = z_s u.1)).card +
          (M'.filter (fun u => u.2 = z_t u.1)).card)
        ≤ (∏ p ∈ ret, (M.count ⟨p, z_t p⟩ : ℝ)) *
            |(ϑ : ℝ)| ^ (∑ p ∈ ret, (M.count ⟨p, z_t p⟩ - 1)) :=
          mul_le_mul_of_nonneg_left hpow_le (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
    _ = ∏ p ∈ ret, ((M.count ⟨p, z_t p⟩ : ℝ) * |(ϑ : ℝ)| ^ (M.count ⟨p, z_t p⟩ - 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ _p ∈ ret, (1 / (1 - |(ϑ : ℝ)|)) := by
          refine Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => ?_)
          exact nat_mul_theta_pow_le hϑ0 hϑ (M.count ⟨p, z_t p⟩)
    _ = (1 / (1 - |(ϑ : ℝ)|)) ^ ret.card := by
          rw [Finset.prod_const]

/-- **Exact `PermK K J` Last-Entry Averaging Identity:**
averaging any function of the last-entry indices `i ↦ σ i (Fin.last J)` over `σ : PermK K J`
equals `((J + 1 : ℝ) ^ K)⁻¹ * ∑ idx : Fin K → Fin (J + 1), f idx`! -/
theorem avg_permK_eq_avg_lastIdx (f : (Fin K → Fin (J + 1)) → ℝ) :
    ((((J + 1).factorial : ℝ) ^ K)⁻¹) *
      ∑ σ : DyadOperatorData.PermK K J, f (fun i => σ i (Fin.last J)) =
    (((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1), f idx := by
  classical
  have hfiber_one : ∀ a : Fin (J + 1),
      ((Finset.univ : Finset (Equiv.Perm (Fin (J + 1)))).filter
        (fun τ => τ (Fin.last J) = a)).card = J.factorial := by
    intro a
    -- Biject `{τ | τ (Fin.last J) = a}` with `{τ | τ (Fin.last J) = Fin.last J}` via `Equiv.swap a (Fin.last J)`
    let eSwap := Equiv.swap a (Fin.last J)
    have hcard1 :
        ((Finset.univ : Finset (Equiv.Perm (Fin (J + 1)))).filter
          (fun τ => τ (Fin.last J) = a)).card =
        ((Finset.univ : Finset (Equiv.Perm (Fin (J + 1)))).filter
          (fun τ => τ (Fin.last J) = Fin.last J)).card := by
      refine Finset.card_bij (fun τ _ => eSwap * τ) ?_ ?_ ?_
      · intro τ hτ
        rw [Finset.mem_filter] at hτ ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, hτ.2, eSwap, Equiv.swap_apply_left]
      · intro τ₁ _ τ₂ _ h; exact mul_left_cancel h
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        refine ⟨eSwap * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hτ.2, eSwap, Equiv.swap_apply_right]
        · dsimp only; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [hcard1]
    -- Every `τ` fixing `Fin.last J` restricts to a unique permutation of `Fin J` via `Fin.castSucc`
    have hcard2 :
        ((Finset.univ : Finset (Equiv.Perm (Fin (J + 1)))).filter
          (fun τ => τ (Fin.last J) = Fin.last J)).card =
        Fintype.card (Equiv.Perm (Fin J)) := by
      refine Finset.card_bij
        (fun τ hτ =>
          let hfix : τ (Fin.last J) = Fin.last J := (Finset.mem_filter.mp hτ).2
          let hlt : ∀ j : Fin J, (τ j.castSucc).1 < J := by
            intro j
            have hne : τ j.castSucc ≠ Fin.last J := by
              rw [← hfix]; intro h; exact Fin.castSucc_ne_last j (τ.injective h)
            have h1 := (τ j.castSucc).2
            have h2 : (τ j.castSucc).1 ≠ J := fun h => hne (Fin.ext h)
            omega
          Equiv.ofBijective (fun j : Fin J => ⟨(τ j.castSucc).1, hlt j⟩)
            (Finite.injective_iff_bijective.mp (fun j₁ j₂ heq => by
              have hval : (τ j₁.castSucc).1 = (τ j₂.castSucc).1 := congrArg (fun x : Fin J => x.1) heq
              exact Fin.castSucc_injective J (τ.injective (Fin.ext hval)))))
        (fun _ _ => Finset.mem_univ _)
        (fun τ₁ hτ₁ τ₂ hτ₂ heq => by
          ext x
          by_cases hx : x = Fin.last J
          · rw [hx, (Finset.mem_filter.mp hτ₁).2, (Finset.mem_filter.mp hτ₂).2]
          · have hlt : x.1 < J := by have := x.2; have : x.1 ≠ J := fun h => hx (Fin.ext h); omega
            let j : Fin J := ⟨x.1, hlt⟩
            have hj : j.castSucc = x := Fin.ext rfl
            have hval := congrArg (fun e : Equiv.Perm (Fin J) => (e j).1) heq
            simpa [hj] using hval)
        (fun ρ _ => by
          let τfun : Fin (J + 1) → Fin (J + 1) := fun x =>
            if h : x.1 < J then (ρ ⟨x.1, h⟩).castSucc else Fin.last J
          have hτ_inj : Function.Injective τfun := by
            intro x y hxy
            dsimp only [τfun] at hxy
            split_ifs at hxy with hx hy
            · have := ρ.injective (Fin.castSucc_injective J hxy)
              exact Fin.ext (congrArg (fun k : Fin J => k.1) this)
            · exact absurd hxy (Fin.castSucc_ne_last _)
            · exact absurd hxy.symm (Fin.castSucc_ne_last _)
            · have := x.2; have := y.2; exact Fin.ext (by omega)
          let τ : Equiv.Perm (Fin (J + 1)) :=
            Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτ_inj)
          refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · change τfun (Fin.last J) = Fin.last J
            simp [τfun]
          · ext j
            change (τfun j.castSucc).1 = (ρ j).1
            simp [τfun, j.2])
    rw [hcard2, Fintype.card_perm, Fintype.card_fin]
  have hfiber_K : ∀ idx : Fin K → Fin (J + 1),
      ((Finset.univ : Finset (DyadOperatorData.PermK K J)).filter
        (fun σ => (fun i => σ i (Fin.last J)) = idx)).card = (J.factorial) ^ K := by
    intro idx
    have heq : (Finset.univ : Finset (DyadOperatorData.PermK K J)).filter
          (fun σ => (fun i => σ i (Fin.last J)) = idx) =
        Fintype.piFinset (fun i : Fin K =>
          (Finset.univ : Finset (Equiv.Perm (Fin (J + 1)))).filter (fun τ => τ (Fin.last J) = idx i)) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    rw [heq, Fintype.card_piFinset]
    simp only [hfiber_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_eq :
      ∑ σ : DyadOperatorData.PermK K J, f (fun i => σ i (Fin.last J)) =
        ((J.factorial : ℝ) ^ K) * ∑ idx : Fin K → Fin (J + 1), f idx := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (f := fun σ : DyadOperatorData.PermK K J => f (fun i => σ i (Fin.last J)))
      (g := fun σ : DyadOperatorData.PermK K J => fun i => σ i (Fin.last J))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun idx _ => ?_)
    have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : DyadOperatorData.PermK K J =>
          (fun i => σ i (Fin.last J)) = idx), f (fun i => σ i (Fin.last J)) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : DyadOperatorData.PermK K J =>
          (fun i => σ i (Fin.last J)) = idx), f idx :=
      Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])
    rw [hconst, Finset.sum_const, hfiber_K idx, nsmul_eq_mul, Nat.cast_pow]
  rw [hsum_eq, ← mul_assoc]
  have hfac : (((J + 1).factorial : ℝ) ^ K) = ((J + 1 : ℝ) ^ K) * ((J.factorial : ℝ) ^ K) := by
    rw [← mul_pow, Nat.factorial_succ]; push_cast; ring
  have hne1 : ((J + 1 : ℝ) ^ K) ≠ 0 := by positivity
  have hne2 : ((J.factorial : ℝ) ^ K) ≠ 0 :=
    pow_ne_zero K (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero J))
  rw [hfac, mul_inv]
  field_simp [hne1, hne2]

end SectorDecomposition

/-! ## Section 2: Zero-Transfer Operator `O_j^{(0)}` (`S = ∅, I = ∅`) -/

section ZeroTransferOperator

variable {K J : ℕ} (D : DyadOperatorData K J)

/-- Pure-state (memory-free) `O_j^{(0)}` kernel on `(D.State, muState D ν)`. -/
def K0StateKernel {R : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ) (k : Fin (2 * R))
    (s t : D.State) : ℂ := by
  classical
  let L := stateList D s
  let L' := stateList D t
  let z_s := stateLine D s
  let z_t := stateLine D t
  exact if ∀ p ∈ L ∩ L', z_s p = z_t p then
    ((edgeKernelGood D p3 k s t * ∏ p ∈ L' \ L, ν p : ℝ) : ℂ)
  else 0

/-- **Memory Fiber Block-Diagonality of `O_j^{(0)}`:**
since `S = I = ∅` forces `M' = M` and `|ϑ| ≤ 1`, the `L²(SymState D cap, muSym D ν)` norm of
`symOKernelSector ... ∅ ∅` is bounded by the pure-state operator norm of `K0StateKernel` on
`L²(D.State, muState D ν)`! -/
theorem symO_zero_norm_le_of_state_norm {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ)
    (hν : ∀ p, 0 < ν p) (ϑ : ℝˣ) (hϑ : |(ϑ : ℝ)| ≤ 1)
    (k : Fin (2 * R)) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hK0 : ∀ u : D.State → ℂ,
      wNorm (muState D ν) (kernelOp (K0StateKernel D p3 ν k) u) ≤ B₀ * wNorm (muState D ν) u)
    (v : SymState D cap → ℂ) :
    wNorm (muSym D ν)
      (kernelOp (symOKernelSector D ν ϑ (edgeKernelGood D p3 k) ∅ ∅) v) ≤
      B₀ * wNorm (muSym D ν) v := by
  classical
  have hμ₁ : ∀ s : D.State, 0 ≤ muState D ν s := fun s => le_of_lt (muState_pos D ν hν s)
  have hμ₂ : ∀ M : SymMem D cap, 0 ≤ muMem D ν M.1 := fun M => le_of_lt (muMem_pos D ν hν M.1)
  have hzero_simp : ∀ (s t : D.State) (M M' : SymMem D cap),
      symOKernelSector D ν ϑ (edgeKernelGood D p3 k) ∅ ∅ (s, M) (t, M') =
        if M = M' then
          (((ϑ : ℝ) ^ (M.1.filter (fun u => u.2 = stateLine D s u.1)).card : ℝ) : ℂ) *
            K0StateKernel D p3 ν k s t *
            (((ϑ : ℝ) ^ (M.1.filter (fun u => u.2 = stateLine D t u.1)).card : ℝ) : ℂ)
        else 0 := by
    intro s t M M'
    unfold symOKernelSector K0StateKernel
    dsimp only
    have hdep_eq : (stateList D s \ stateList D t).powerset.filter
        (fun dep => dep.image D.bandOf = ∅) = {∅} := by
      ext dep
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.image_eq_empty]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
    have hret_eq : (stateList D t \ stateList D s).powerset.filter
        (fun ret => ret.image D.bandOf = ∅) = {∅} := by
      ext ret
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.image_eq_empty]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨Finset.empty_subset _, rfl⟩
    rw [hdep_eq, hret_eq, Finset.sum_singleton, Finset.sum_singleton]
    have htok0 : ∀ z, tokMultiset D z ∅ = 0 := fun _ => rfl
    simp only [htok0, add_zero, tsub_zero, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and, Finset.prod_empty, Finset.sdiff_empty, one_mul, mul_one]
    by_cases hM : M = M'
    · subst hM
      rw [if_pos rfl]
      by_cases hline : ∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p
      · rw [if_pos hline, if_pos hline, if_pos rfl]
        push_cast
        rw [pow_add]
        ring
      · rw [if_neg hline, if_neg hline, mul_zero, zero_mul, if_pos rfl]
    · have hMval : M.1 ≠ M'.1 := fun h => hM (Subtype.ext h)
      rw [if_neg hM]
      by_cases hline : ∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p
      · rw [if_pos hline, if_neg hMval, mul_zero]
      · rw [if_neg hline]
  change wNorm (fun p : SymState D cap => muState D ν p.1 * muMem D ν p.2.1)
    (kernelOp (symOKernelSector D ν ϑ (edgeKernelGood D p3 k) ∅ ∅) v) ≤
    B₀ * wNorm (fun p : SymState D cap => muState D ν p.1 * muMem D ν p.2.1) v
  refine wNorm_block_diag_prod_le hμ₁ hμ₂ _ hB₀ ?_ ?_ v
  · intro s t M M' hne
    rw [hzero_simp, if_neg hne]
  · intro M u
    let dM : D.State → ℂ := fun s =>
      (((ϑ : ℝ) ^ (M.1.filter (fun w => w.2 = stateLine D s w.1)).card : ℝ) : ℂ)
    have hdM : ∀ s, ‖dM s‖ ≤ 1 := by
      intro s
      dsimp only [dM]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hϑ
    have hact : kernelOp (fun s t => symOKernelSector D ν ϑ (edgeKernelGood D p3 k) ∅ ∅ (s, M) (t, M)) u =
        fun s => dM s * kernelOp (K0StateKernel D p3 ν k) (fun t => dM t * u t) s := by
      ext s
      unfold kernelOp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      dsimp only
      rw [hzero_simp, if_pos rfl]
      dsimp only [dM]
      ring
    rw [hact]
    calc
      wNorm (muState D ν) (fun s => dM s * kernelOp (K0StateKernel D p3 ν k) (fun t => dM t * u t) s)
          ≤ 1 * wNorm (muState D ν) (kernelOp (K0StateKernel D p3 ν k) (fun t => dM t * u t)) :=
            wNorm_diag_le hμ₁ dM zero_le_one hdM _
      _ = wNorm (muState D ν) (kernelOp (K0StateKernel D p3 ν k) (fun t => dM t * u t)) := one_mul _
      _ ≤ B₀ * wNorm (muState D ν) (fun t => dM t * u t) := hK0 _
      _ ≤ B₀ * (1 * wNorm (muState D ν) u) :=
            mul_le_mul_of_nonneg_left (wNorm_diag_le hμ₁ dM zero_le_one hdM u) hB₀
      _ = B₀ * wNorm (muState D ν) u := by ring

/-- Permutation-averaging operator `S_state` on `L²(D.State, muState D ν)`. -/
def S_stateOp (u : D.State → ℂ) : D.State → ℂ :=
  fun s => ((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℂ) *
    ∑ σ : DyadOperatorData.PermK K J, u (s.1, D.permAct σ s.2)

lemma stateList_permAct (z : {z : ℤ × ℤ // z ∈ D.Z_box})
    (σ : DyadOperatorData.PermK K J) (p : D.PrimeList) :
    stateList D (z, D.permAct σ p) = stateList D (z, p) := by
  ext r
  simp only [stateList, Finset.mem_filter, Finset.mem_univ, true_and,
    DyadOperatorData.primesOf_permAct]

lemma muState_permAct (ν : D.PrimeElt → ℝ) (z : {z : ℤ × ℤ // z ∈ D.Z_box})
    (σ : DyadOperatorData.PermK K J) (p : D.PrimeList) :
    muState D ν (z, D.permAct σ p) = muState D ν (z, p) := by
  unfold muState
  rw [stateList_permAct]

lemma vertexOK_permAct (p3 : ℝ × ℝ × ℝ) (z : {z : ℤ × ℤ // z ∈ D.Z_box})
    (σ : DyadOperatorData.PermK K J) (p : D.PrimeList) :
    vertexOK D p3 (z, D.permAct σ p) ↔ vertexOK D p3 (z, p) := by
  simp [vertexOK, DyadOperatorData.primesOf_permAct]

/-- `S_stateOp` is a contraction (`‖S_stateOp u‖ ≤ ‖u‖`) on `L²(D.State, muState D ν)`. -/
theorem wNorm_S_stateOp_le (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) (u : D.State → ℂ) :
    wNorm (muState D ν) (S_stateOp D u) ≤ wNorm (muState D ν) u := by
  have hμ : ∀ s, 0 ≤ muState D ν s := fun s => le_of_lt (muState_pos D ν hν s)
  have hcard : (Fintype.card (DyadOperatorData.PermK K J) : ℝ) = ((J + 1).factorial : ℝ) ^ K := by
    simp [DyadOperatorData.PermK, Fintype.card_perm]
  have hpos : (0 : ℝ) < ((J + 1).factorial : ℝ) ^ K :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) K
  have hperm_norm : ∀ σ : DyadOperatorData.PermK K J,
      wNorm (muState D ν) (fun s => u (s.1, D.permAct σ s.2)) = wNorm (muState D ν) u := by
    intro σ
    unfold wNorm wNormSq
    congr 1
    let e : D.State ≃ D.State :=
      { toFun := fun s => (s.1, D.permAct σ s.2)
        invFun := fun s => (s.1, D.permAct (fun i => (σ i)⁻¹) s.2)
        left_inv := fun ⟨z, p⟩ => by
          dsimp only; refine Prod.ext rfl ?_
          apply Subtype.ext; funext i j; simp [DyadOperatorData.permAct]
        right_inv := fun ⟨z, p⟩ => by
          dsimp only; refine Prod.ext rfl ?_
          apply Subtype.ext; funext i j; simp [DyadOperatorData.permAct] }
    refine Fintype.sum_equiv e _ _ (fun s => ?_)
    change ‖u (s.1, D.permAct σ s.2)‖ ^ 2 * muState D ν s =
      ‖u (s.1, D.permAct σ s.2)‖ ^ 2 * muState D ν (s.1, D.permAct σ s.2)
    rw [muState_permAct]
  unfold S_stateOp
  rw [wNorm_smul]
  have hnorm_c : ‖((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℂ)‖ = (((J + 1).factorial : ℝ) ^ K)⁻¹ := by
    rw [show ((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℂ) = (((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
  rw [hnorm_c]
  calc
    (((J + 1).factorial : ℝ) ^ K)⁻¹ *
        wNorm (muState D ν) (fun s => ∑ σ : DyadOperatorData.PermK K J, u (s.1, D.permAct σ s.2))
        ≤ (((J + 1).factorial : ℝ) ^ K)⁻¹ *
            ∑ σ : DyadOperatorData.PermK K J,
              wNorm (muState D ν) (fun s => u (s.1, D.permAct σ s.2)) :=
          mul_le_mul_of_nonneg_left (wNorm_sum_le hμ Finset.univ _) (inv_nonneg.mpr (le_of_lt hpos))
    _ = (((J + 1).factorial : ℝ) ^ K)⁻¹ *
          ∑ _σ : DyadOperatorData.PermK K J, wNorm (muState D ν) u := by
          congr 1; exact Finset.sum_congr rfl (fun σ _ => hperm_norm σ)
    _ = (((J + 1).factorial : ℝ) ^ K)⁻¹ * (((J + 1).factorial : ℝ) ^ K * wNorm (muState D ν) u) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    _ = wNorm (muState D ν) u := inv_mul_cancel_left₀ (ne_of_gt hpos) _

/-- Raw (un-averaged) pure-state kernel `K₀_raw` before conjugating by `S_stateOp`. -/
def K0RawKernel {R : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ) (k : Fin (2 * R))
    (s t : D.State) : ℂ := by
  classical
  let L := stateList D s
  let L' := stateList D t
  let z_s := stateLine D s
  let z_t := stateLine D t
  let Kraw := if k.1 % 2 = 0 then D.pureGeomKernel s t else D.pureGeomKernel t s
  exact if (∀ p ∈ L ∩ L', z_s p = z_t p) ∧ vertexOK D p3 s ∧ vertexOK D p3 t then
    ((Kraw * ∏ p ∈ L' \ L, ν p : ℝ) : ℂ)
  else 0

/-- Exact factorization `K0StateKernel = S_stateOp ∘ K0RawKernel ∘ S_stateOp`! -/
theorem kernelOp_K0State_eq_S_raw_S {R : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ)
    (k : Fin (2 * R)) (u : D.State → ℂ) :
    kernelOp (K0StateKernel D p3 ν k) u =
      S_stateOp D (kernelOp (K0RawKernel D p3 ν k) (S_stateOp D u)) := by
  classical
  ext s
  unfold S_stateOp kernelOp K0StateKernel K0RawKernel edgeKernelGood edgeKernel
    DyadOperatorData.symPureGeomKernel
  dsimp only
  -- Expand RHS and reindex `t ↦ (t.1, permAct σ₂⁻¹ t.2)`
  rw [Finset.mul_sum]
  have hinner : ∀ σ₁ : DyadOperatorData.PermK K J,
      (∑ t : D.State,
        (if (∀ p ∈ stateList D (s.1, D.permAct σ₁ s.2) ∩ stateList D t,
              stateLine D (s.1, D.permAct σ₁ s.2) p = stateLine D t p) ∧
            vertexOK D p3 (s.1, D.permAct σ₁ s.2) ∧ vertexOK D p3 t then
          (((if k.1 % 2 = 0 then D.pureGeomKernel (s.1, D.permAct σ₁ s.2) t
             else D.pureGeomKernel t (s.1, D.permAct σ₁ s.2)) *
            ∏ p ∈ stateList D t \ stateList D (s.1, D.permAct σ₁ s.2), ν p : ℝ) : ℂ)
        else 0) *
        (((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℂ) *
          ∑ σ₂ : DyadOperatorData.PermK K J, u (t.1, D.permAct σ₂ t.2))) =
      ((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℂ) *
        ∑ σ₂ : DyadOperatorData.PermK K J, ∑ t : D.State,
          (if (∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
              vertexOK D p3 s ∧ vertexOK D p3 t then
            (((if k.1 % 2 = 0 then D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)
               else D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)) *
              ∏ p ∈ stateList D t \ stateList D s, ν p : ℝ) : ℂ)
          else 0) * u t := by
    intro σ₁
    have hmul : ∀ t : D.State,
        (if (∀ p ∈ stateList D (s.1, D.permAct σ₁ s.2) ∩ stateList D t,
              stateLine D (s.1, D.permAct σ₁ s.2) p = stateLine D t p) ∧
            vertexOK D p3 (s.1, D.permAct σ₁ s.2) ∧ vertexOK D p3 t then
          (((if k.1 % 2 = 0 then D.pureGeomKernel (s.1, D.permAct σ₁ s.2) t
             else D.pureGeomKernel t (s.1, D.permAct σ₁ s.2)) *
            ∏ p ∈ stateList D t \ stateList D (s.1, D.permAct σ₁ s.2), ν p : ℝ) : ℂ)
        else 0) *
        (((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℂ) *
          ∑ σ₂ : DyadOperatorData.PermK K J, u (t.1, D.permAct σ₂ t.2)) =
        ((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℂ) *
          ∑ σ₂ : DyadOperatorData.PermK K J,
            (if (∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
                vertexOK D p3 s ∧ vertexOK D p3 t then
              (((if k.1 % 2 = 0 then D.pureGeomKernel (s.1, D.permAct σ₁ s.2) t
                 else D.pureGeomKernel t (s.1, D.permAct σ₁ s.2)) *
                ∏ p ∈ stateList D t \ stateList D s, ν p : ℝ) : ℂ)
            else 0) * u (t.1, D.permAct σ₂ t.2) := by
      intro t
      rcases s with ⟨sz, sp⟩
      rw [stateList_permAct, vertexOK_permAct]
      have hz : stateLine D (sz, D.permAct σ₁ sp) = stateLine D (sz, sp) := rfl
      rw [hz, ← mul_assoc, mul_comm _ (((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℂ)), mul_assoc]
      exact congrArg (fun x : ℂ => (((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℂ) * x)) (Finset.mul_sum _ _ _)
    rw [Finset.sum_congr rfl (fun t _ => hmul t), ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    -- Reindex `(σ₂, t) ↦ (σ₂⁻¹, (t.1, permAct σ₂ t.2))`
    let eσ : DyadOperatorData.PermK K J ≃ DyadOperatorData.PermK K J :=
      { toFun := fun σ i => (σ i)⁻¹
        invFun := fun σ i => (σ i)⁻¹
        left_inv := fun σ => by funext i; simp
        right_inv := fun σ => by funext i; simp }
    refine Fintype.sum_equiv eσ
      (fun σ₂ => ∑ t : D.State,
        (if (∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
            vertexOK D p3 s ∧ vertexOK D p3 t then
          (((if k.1 % 2 = 0 then D.pureGeomKernel (s.1, D.permAct σ₁ s.2) t
             else D.pureGeomKernel t (s.1, D.permAct σ₁ s.2)) *
            ∏ p ∈ stateList D t \ stateList D s, ν p : ℝ) : ℂ)
        else 0) * u (t.1, D.permAct σ₂ t.2))
      (fun σ₂ => ∑ t : D.State,
        (if (∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
            vertexOK D p3 s ∧ vertexOK D p3 t then
          (((if k.1 % 2 = 0 then D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)
             else D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)) *
            ∏ p ∈ stateList D t \ stateList D s, ν p : ℝ) : ℂ)
        else 0) * u t)
      (fun σ₂ => ?_)
    let et : D.State ≃ D.State :=
      { toFun := fun t => (t.1, D.permAct σ₂ t.2)
        invFun := fun t => (t.1, D.permAct (eσ σ₂) t.2)
        left_inv := fun ⟨z, p⟩ => by
          dsimp only; refine Prod.ext rfl ?_; apply Subtype.ext; funext i j; simp [DyadOperatorData.permAct, eσ]
        right_inv := fun ⟨z, p⟩ => by
          dsimp only; refine Prod.ext rfl ?_; apply Subtype.ext; funext i j; simp [DyadOperatorData.permAct, eσ] }
    refine Fintype.sum_equiv et _ _ (fun t => ?_)
    change (if (∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
          vertexOK D p3 s ∧ vertexOK D p3 t then
        (((if k.1 % 2 = 0 then D.pureGeomKernel (s.1, D.permAct σ₁ s.2) t
           else D.pureGeomKernel t (s.1, D.permAct σ₁ s.2)) *
          ∏ p ∈ stateList D t \ stateList D s, ν p : ℝ) : ℂ)
      else 0) * u (t.1, D.permAct σ₂ t.2) =
      (if (∀ p ∈ stateList D s ∩ stateList D (t.1, D.permAct σ₂ t.2),
            stateLine D s p = stateLine D (t.1, D.permAct σ₂ t.2) p) ∧
          vertexOK D p3 s ∧ vertexOK D p3 (t.1, D.permAct σ₂ t.2) then
        (((if k.1 % 2 = 0 then D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct (eσ σ₂) (D.permAct σ₂ t.2))
           else D.pureGeomKernel (t.1, D.permAct (eσ σ₂) (D.permAct σ₂ t.2)) (s.1, D.permAct σ₁ s.2)) *
          ∏ p ∈ stateList D (t.1, D.permAct σ₂ t.2) \ stateList D s, ν p : ℝ) : ℂ)
      else 0) * u (t.1, D.permAct σ₂ t.2)
    have hperm_inv : D.permAct (eσ σ₂) (D.permAct σ₂ t.2) = t.2 := by
      apply Subtype.ext; funext i j; simp [DyadOperatorData.permAct, eσ]
    have hzt : stateLine D (t.1, D.permAct σ₂ t.2) = stateLine D t := rfl
    rw [hperm_inv, stateList_permAct, vertexOK_permAct, hzt]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← mul_assoc]
  -- Swap sums so `t` is outermost
  have hswap : (∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
      ∑ t : D.State,
        (if (∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
            vertexOK D p3 s ∧ vertexOK D p3 t then
          (((if k.1 % 2 = 0 then D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)
             else D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)) *
            ∏ p ∈ stateList D t \ stateList D s, ν p : ℝ) : ℂ)
        else 0) * u t) =
      ∑ t : D.State, ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
        (if (∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
            vertexOK D p3 s ∧ vertexOK D p3 t then
          (((if k.1 % 2 = 0 then D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)
             else D.pureGeomKernel (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)) *
            ∏ p ∈ stateList D t \ stateList D s, ν p : ℝ) : ℂ)
        else 0) * u t := by
    calc
      ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J, ∑ t : D.State, _
          = ∑ σ₁ : DyadOperatorData.PermK K J, ∑ t : D.State, ∑ σ₂ : DyadOperatorData.PermK K J, _ :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ t : D.State, ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J, _ :=
            Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases hline : ∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p
  · by_cases hok : vertexOK D p3 s ∧ vertexOK D p3 t
    · have hboth : (∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
          vertexOK D p3 s ∧ vertexOK D p3 t := ⟨hline, hok⟩
      rw [if_pos hline, if_pos hok]
      simp_rw [if_pos hboth]
      by_cases heven : k.1 % 2 = 0
      · rw [if_pos heven]
        simp_rw [if_pos heven, Complex.ofReal_mul]
        push_cast
        simp_rw [← Finset.sum_mul]
        ring
      · rw [if_neg heven]
        simp_rw [if_neg heven, Complex.ofReal_mul]
        rw [Finset.sum_comm]
        push_cast
        simp_rw [← Finset.sum_mul]
        ring
    · have hnb : ¬ ((∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
          vertexOK D p3 s ∧ vertexOK D p3 t) := fun h => hok h.2
      rw [if_pos hline, if_neg hok]
      simp_rw [if_neg hnb]
      simp
  · have hnb : ¬ ((∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
        vertexOK D p3 s ∧ vertexOK D p3 t) := fun h => hline h.1
    rw [if_neg hline]
    simp_rw [if_neg hnb]
    simp

lemma K0State_norm_le_of_raw {R : ℕ} (p3 : ℝ × ℝ × ℝ) (ν : D.PrimeElt → ℝ)
    (hν : ∀ p, 0 < ν p) (k : Fin (2 * R)) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hraw : ∀ u : D.State → ℂ,
      wNorm (muState D ν) (kernelOp (K0RawKernel D p3 ν k) u) ≤ B₀ * wNorm (muState D ν) u)
    (u : D.State → ℂ) :
    wNorm (muState D ν) (kernelOp (K0StateKernel D p3 ν k) u) ≤ B₀ * wNorm (muState D ν) u := by
  rw [kernelOp_K0State_eq_S_raw_S]
  calc
    wNorm (muState D ν) (S_stateOp D (kernelOp (K0RawKernel D p3 ν k) (S_stateOp D u)))
        ≤ wNorm (muState D ν) (kernelOp (K0RawKernel D p3 ν k) (S_stateOp D u)) :=
          wNorm_S_stateOp_le D ν hν _
    _ ≤ B₀ * wNorm (muState D ν) (S_stateOp D u) := hraw _
    _ ≤ B₀ * wNorm (muState D ν) u :=
          mul_le_mul_of_nonneg_left (wNorm_S_stateOp_le D ν hν u) hB₀

/-- Shared `J`-prefix of a `PrimeList` (preserved by `EdgeCompat`). -/
abbrev PrimePrefix (D : DyadOperatorData K J) :=
  {pref : ∀ i : Fin K, Fin J → {q : ℕ // q ∈ D.P_band i} // ∀ i, Function.Injective (pref i)}

/-- Choice of one prime from each of the `K` bands. -/
abbrev BandChoice (D : DyadOperatorData K J) :=
  ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i}

def prefixOf (p : D.PrimeList) : PrimePrefix D :=
  ⟨fun i j => p.1 i j.castSucc, fun i _ _ h => Fin.castSucc_injective J (p.2 i h)⟩

/-- Product `D_pref` of the `K * J` primes in a shared prefix. -/
def D_of_prefix (pref : PrimePrefix D) : ℕ :=
  ∏ i : Fin K, ∏ j : Fin J, (pref.1 i j).1

lemma D_of_list_eq_prefix (p : D.PrimeList) :
    D.D_of_list p = D_of_prefix D (prefixOf D p) := rfl

lemma EdgeCompat_prefixOf_eq {p q : D.PrimeList} (h : D.EdgeCompat p q) :
    prefixOf D p = prefixOf D q := by
  apply Subtype.ext; funext i j
  exact (h i).1 j

lemma EdgeCompat_symm {p q : D.PrimeList} (h : D.EdgeCompat p q) : D.EdgeCompat q p :=
  fun i => ⟨fun j => ((h i).1 j).symm, (h i).2.symm⟩

/-- **Unique Prime Factorization on Pairwise-Disjoint Prime Bands:**
the product map `a ↦ ∏ i : Fin K, (a i).1` is injective! -/
theorem prod_a_vec_injective :
    Function.Injective (fun a : BandChoice D => ∏ i : Fin K, (a i).1) := by
  intro a₁ a₂ heq
  dsimp only at heq
  funext i
  have hpi : Nat.Prime (a₁ i).1 := D.hP_prime i (a₁ i).1 (a₁ i).2
  have hdvd : (a₁ i).1 ∣ ∏ j : Fin K, (a₂ j).1 := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rcases (hpi.prime.dvd_finset_prod_iff (fun j : Fin K => (a₂ j).1)).mp hdvd with ⟨j, _, hdiv⟩
  have hpj : Nat.Prime (a₂ j).1 := D.hP_prime j (a₂ j).1 (a₂ j).2
  have hval : (a₁ i).1 = (a₂ j).1 := (hpj.eq_one_or_self_of_dvd _ hdiv).resolve_left hpi.ne_one
  have hij : i = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (D.hP_disj hne) (a₁ i).2 (hval ▸ (a₂ j).2)
  subst hij
  exact Subtype.ext hval

/-- **Orthogonality of Exponential Characters on `[0, 1]`:**
`∫ φ in (0 : ℝ)..1, eC (φ * (k : ℝ)) = if k = 0 then 1 else 0`. -/
theorem intervalIntegral_eC_int (k : ℤ) :
    (∫ φ in (0 : ℝ)..1, eC (φ * (k : ℝ))) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [eC]
  · rw [if_neg hk]
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hk'
    have hfun : (fun φ : ℝ => eC (φ * (k : ℝ))) = (fun φ : ℝ => Complex.exp (c * (φ : ℂ))) := by
      ext φ; unfold eC; dsimp only [c]; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hexp1 : Complex.exp c = 1 := by
      dsimp only [c]
      rw [show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp1, sub_self, zero_div]

/-- **Exact Parseval Identity on `Set.Icc (0 : ℝ) 1` for Finite Trigonometric Polynomials:**
`∫ φ in Set.Icc (0 : ℝ) 1, ‖∑ n ∈ S, c n * eC (φ * (n : ℝ))‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2`. -/
theorem parseval_trig_poly_Icc (S : Finset ℤ) (c : ℤ → ℂ) :
    (∫ φ in Set.Icc (0 : ℝ) 1, ‖∑ n ∈ S, c n * eC (φ * (n : ℝ))‖ ^ 2) =
      ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have hIcc : (∫ φ in Set.Icc (0 : ℝ) 1, ‖∑ n ∈ S, c n * eC (φ * (n : ℝ))‖ ^ 2) =
      ∫ φ in (0 : ℝ)..1, ‖∑ n ∈ S, c n * eC (φ * (n : ℝ))‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hIcc]
  -- Expand as complex integral and take `.re`
  have hre :
      (∫ φ in (0 : ℝ)..1, ‖∑ n ∈ S, c n * eC (φ * (n : ℝ))‖ ^ 2) =
        (∫ φ in (0 : ℝ)..1, ((‖∑ n ∈ S, c n * eC (φ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ)).re := by
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [hre]
  have hexp : ∀ φ : ℝ,
      ((‖∑ n ∈ S, c n * eC (φ * (n : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ S, ∑ m ∈ S, starRingEnd ℂ (c n) * c m * eC (φ * ((m - n : ℤ) : ℝ)) := by
    intro φ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [map_mul]
    have hconj : starRingEnd ℂ (eC (φ * (m : ℝ))) = eC (-(φ * (m : ℝ))) := by
      unfold eC; rw [← Complex.exp_conj]; congr 1; simp [map_ofNat, Complex.conj_ofReal]
    rw [hconj]
    calc
      c n * eC (φ * (n : ℝ)) * (starRingEnd ℂ (c m) * eC (-(φ * (m : ℝ))))
          = starRingEnd ℂ (c m) * c n * (eC (φ * (n : ℝ)) * eC (-(φ * (m : ℝ)))) := by ring
      _ = starRingEnd ℂ (c m) * c n * eC (φ * ((n - m : ℤ) : ℝ)) := by
            rw [← eC_add]; congr 2; push_cast; ring
  simp_rw [hexp]
  have hint : ∀ n m : ℤ, IntervalIntegrable
      (fun φ : ℝ => starRingEnd ℂ (c n) * c m * eC (φ * ((m - n : ℤ) : ℝ))) volume 0 1 := by
    intro n m
    refine Continuous.intervalIntegrable ?_ 0 1
    unfold eC
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))
  have houter : ∀ n ∈ S, IntervalIntegrable
      (fun φ : ℝ => ∑ m ∈ S, starRingEnd ℂ (c n) * c m * eC (φ * ((m - n : ℤ) : ℝ))) volume 0 1 := by
    intro n _
    have hsum_fn : (fun φ : ℝ => ∑ m ∈ S, starRingEnd ℂ (c n) * c m * eC (φ * ((m - n : ℤ) : ℝ))) =
        ∑ m ∈ S, (fun φ : ℝ => starRingEnd ℂ (c n) * c m * eC (φ * ((m - n : ℤ) : ℝ))) := by
      ext φ; simp [Finset.sum_apply]
    rw [hsum_fn]
    exact IntervalIntegrable.sum S (fun m _ => hint n m)
  rw [intervalIntegral.integral_finset_sum houter]
  have hterm : ∀ n ∈ S,
      (∫ φ in (0 : ℝ)..1, ∑ m ∈ S, starRingEnd ℂ (c n) * c m * eC (φ * ((m - n : ℤ) : ℝ))) =
        ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    intro n hn
    rw [intervalIntegral.integral_finset_sum (fun m _ => hint n m)]
    have hinner : ∀ m ∈ S,
        (∫ φ in (0 : ℝ)..1, starRingEnd ℂ (c n) * c m * eC (φ * ((m - n : ℤ) : ℝ))) =
          if m = n then ((‖c n‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro m _
      have hpull : (∫ φ in (0 : ℝ)..1, starRingEnd ℂ (c n) * c m * eC (φ * ((m - n : ℤ) : ℝ))) =
          (starRingEnd ℂ (c n) * c m) * ∫ φ in (0 : ℝ)..1, eC (φ * ((m - n : ℤ) : ℝ)) :=
        intervalIntegral.integral_const_mul (starRingEnd ℂ (c n) * c m)
          (fun φ => eC (φ * ((m - n : ℤ) : ℝ)))
      rw [hpull, intervalIntegral_eC_int (m - n)]
      by_cases hmn : m = n
      · subst hmn; rw [if_pos (sub_self _), if_pos rfl, mul_one, mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · rw [if_neg (sub_ne_zero.mpr hmn), if_neg hmn, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' S n, if_pos hn]
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Elementary Bochner Cauchy–Schwarz on any subset `S_set : Set ℝ` (avoids `MemLp` boilerplate). -/
lemma integral_mul_le_sqrt_mul_sqrt {S_set : Set ℝ} {A B : ℝ → ℝ}
    (hAB : IntegrableOn (fun φ => A φ * B φ) S_set volume)
    (hA2 : IntegrableOn (fun φ => (A φ) ^ 2) S_set volume)
    (hB2 : IntegrableOn (fun φ => (B φ) ^ 2) S_set volume) :
    (∫ φ in S_set, A φ * B φ) ≤
      Real.sqrt (∫ φ in S_set, (A φ) ^ 2) * Real.sqrt (∫ φ in S_set, (B φ) ^ 2) := by
  set IA : ℝ := ∫ φ in S_set, (A φ) ^ 2
  set IB : ℝ := ∫ φ in S_set, (B φ) ^ 2
  set IAB : ℝ := ∫ φ in S_set, A φ * B φ
  have hIA_nn : 0 ≤ IA := MeasureTheory.integral_nonneg (fun φ => sq_nonneg _)
  have hIB_nn : 0 ≤ IB := MeasureTheory.integral_nonneg (fun φ => sq_nonneg _)
  have hstep : ∀ t : ℝ, 0 < t → 2 * IAB ≤ t * IA + t⁻¹ * IB := by
    intro t ht
    have hpt : ∀ φ : ℝ, 2 * (A φ * B φ) ≤ t * (A φ) ^ 2 + t⁻¹ * (B φ) ^ 2 := by
      intro φ
      have hsq : 0 ≤ (Real.sqrt t * A φ - Real.sqrt t⁻¹ * B φ) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
        rw [← Real.sqrt_mul (le_of_lt ht), mul_inv_cancel₀ (ne_of_gt ht), Real.sqrt_one]
      have h2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
      have h3 : (Real.sqrt t⁻¹) ^ 2 = t⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (le_of_lt ht))
      have hexp : (Real.sqrt t * A φ - Real.sqrt t⁻¹ * B φ) ^ 2 =
          (Real.sqrt t) ^ 2 * (A φ) ^ 2 - 2 * (Real.sqrt t * Real.sqrt t⁻¹) * (A φ * B φ) +
          (Real.sqrt t⁻¹) ^ 2 * (B φ) ^ 2 := by ring
      rw [hexp, h1, h2, h3] at hsq
      linarith
    have hint := MeasureTheory.integral_mono
      (hAB.const_mul 2) ((hA2.const_mul t).add (hB2.const_mul t⁻¹)) hpt
    rw [MeasureTheory.integral_const_mul] at hint
    have hadd : (∫ φ in S_set, ((fun x => t * (A x) ^ 2) + (fun x => t⁻¹ * (B x) ^ 2)) φ) =
        t * IA + t⁻¹ * IB := by
      change (∫ φ in S_set, (t * (A φ) ^ 2 + t⁻¹ * (B φ) ^ 2)) = t * IA + t⁻¹ * IB
      rw [MeasureTheory.integral_add (hA2.const_mul t) (hB2.const_mul t⁻¹),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [hadd] at hint
    exact hint
  by_cases hA0 : IA = 0
  · have hle : ∀ ε : ℝ, 0 < ε → IAB ≤ ε := by
      intro ε hε
      by_cases hB0 : IB = 0
      · have h1 := hstep 1 zero_lt_one; rw [hA0, hB0] at h1; linarith
      · have hBpos : 0 < IB := lt_of_le_of_ne hIB_nn (Ne.symm hB0)
        have h1 := hstep (IB / (2 * ε)) (by positivity)
        rw [hA0, mul_zero, zero_add, inv_div] at h1
        have : 2 * ε / IB * IB = 2 * ε := div_mul_cancel₀ _ (ne_of_gt hBpos)
        linarith
    have hIAB0 : IAB ≤ 0 := by
      by_contra hpos; push Not at hpos
      linarith [hle (IAB / 2) (by linarith)]
    rw [hA0, Real.sqrt_zero, zero_mul]; exact hIAB0
  · by_cases hB0 : IB = 0
    · have hApos : 0 < IA := lt_of_le_of_ne hIA_nn (Ne.symm hA0)
      have hle : ∀ ε : ℝ, 0 < ε → IAB ≤ ε := by
        intro ε hε
        have h1 := hstep (2 * ε / IA) (by positivity)
        rw [hB0, mul_zero, add_zero] at h1
        have : 2 * ε / IA * IA = 2 * ε := div_mul_cancel₀ _ (ne_of_gt hApos)
        linarith
      have hIAB0 : IAB ≤ 0 := by
        by_contra hpos; push Not at hpos
        linarith [hle (IAB / 2) (by linarith)]
      rw [hB0, Real.sqrt_zero, mul_zero]; exact hIAB0
    · have hApos : 0 < IA := lt_of_le_of_ne hIA_nn (Ne.symm hA0)
      have hBpos : 0 < IB := lt_of_le_of_ne hIB_nn (Ne.symm hB0)
      have ht_pos : 0 < Real.sqrt IB / Real.sqrt IA :=
        div_pos (Real.sqrt_pos.mpr hBpos) (Real.sqrt_pos.mpr hApos)
      have h1 := hstep (Real.sqrt IB / Real.sqrt IA) ht_pos
      have hsA : Real.sqrt IA ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hApos)
      have hsB : Real.sqrt IB ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hBpos)
      have hsimp : Real.sqrt IB / Real.sqrt IA * IA + (Real.sqrt IB / Real.sqrt IA)⁻¹ * IB =
          2 * (Real.sqrt IA * Real.sqrt IB) := by
        rw [inv_div]
        have hsqA : Real.sqrt IA * Real.sqrt IA = IA := Real.mul_self_sqrt hIA_nn
        have hsqB : Real.sqrt IB * Real.sqrt IB = IB := Real.mul_self_sqrt hIB_nn
        field_simp [hsA, hsB]
        nlinarith [hsqA, hsqB]
      linarith

/-- **Unconditional Collision-Term Schur Bound for `O_j^{(0)}` (`paper/main.tex` line 656):**
on any fixed shared prefix `pref`, dropping the collision constraint `∀ i, a_i ≠ b_i` incurs an
`L²`-operator error of norm at most `K * K_geom_row * S_band^(K - 1) * Δ_atom`! -/
theorem K0_collision_schur_le {K_geom_row S_band Δ_atom : ℝ}
    (hKgeom_nn : 0 ≤ K_geom_row) (hSband_nn : 0 ≤ S_band) (hΔ_nn : 0 ≤ Δ_atom)
    (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hΔ : ∀ p : D.PrimeElt, |ν p| ≤ Δ_atom)
    (Z : Finset {z : ℤ × ℤ // z ∈ D.Z_box})
    (K_z : {z : ℤ × ℤ // z ∈ D.Z_box} → BandChoice D → {z : ℤ × ℤ // z ∈ D.Z_box} → BandChoice D → ℂ)
    (hKz_row : ∀ z b a, ∑ z' ∈ Z, ‖K_z z b z' a‖ ≤ K_geom_row)
    (hKz_col : ∀ z' a b, ∑ z ∈ Z, ‖K_z z b z' a‖ ≤ K_geom_row)
    (g : {z // z ∈ Z} × BandChoice D → ℂ) :
    let μa : BandChoice D → ℝ := fun a => ∏ i : Fin K, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩
    let μ_prod : {z // z ∈ Z} × BandChoice D → ℝ := fun x => μa x.2
    let M_coll : ({z // z ∈ Z} × BandChoice D) → ({z // z ∈ Z} × BandChoice D) → ℂ := fun x y =>
      if ∃ i : Fin K, y.2 i = x.2 i then K_z x.1.1 x.2 y.1.1 y.2 * (μa y.2 : ℂ) else 0
    wNorm μ_prod (kernelOp M_coll g) ≤
      ((K : ℝ) * K_geom_row * S_band ^ (K - 1) * Δ_atom) * wNorm μ_prod g := by
  classical
  intro μa μ_prod M_coll
  let A_vec := BandChoice D
  have hμa_pos : ∀ a : A_vec, 0 < μa a := fun a => Finset.prod_pos (fun i _ => hν _)
  have hμ_pos : ∀ x : {z // z ∈ Z} × A_vec, 0 < μ_prod x := fun x => hμa_pos x.2
  have hband_sum : ∀ i : Fin K,
      ∑ q : {q : ℕ // q ∈ D.P_band i},
        ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩ ≤ S_band := by
    intro i
    have heq : (∑ q : {q : ℕ // q ∈ D.P_band i},
        ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩) =
        ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| :=
      Finset.sum_bij
        (fun q _ => ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩)
        (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun p : D.PrimeElt => p.1) h))
        (fun p hp => ⟨⟨p.1, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun q _ => (abs_of_pos (hν _)).symm)
    rw [heq]; exact hSband i
  -- Key collision sum bound: `∑ a with (∃ i, a i = b i), μa a ≤ K * S_band^(K - 1) * Δ_atom`
  have hcoll_sum : ∀ b : A_vec,
      ∑ a : A_vec, (if ∃ i : Fin K, a i = b i then μa a else 0) ≤
        (K : ℝ) * S_band ^ (K - 1) * Δ_atom := by
    intro b
    have hpt : ∀ a : A_vec,
        (if ∃ i : Fin K, a i = b i then μa a else 0) ≤
          ∑ i₀ : Fin K, (if a i₀ = b i₀ then μa a else 0) := by
      intro a
      by_cases h : ∃ i : Fin K, a i = b i
      · rw [if_pos h]
        rcases h with ⟨i₀, hi₀⟩
        calc
          μa a = (if a i₀ = b i₀ then μa a else 0) := (if_pos hi₀).symm
          _ ≤ ∑ i : Fin K, (if a i = b i then μa a else 0) :=
              Finset.single_le_sum (f := fun i : Fin K => if a i = b i then μa a else 0)
                (fun i _ => by dsimp only; split_ifs <;> [exact le_of_lt (hμa_pos a); exact le_rfl])
                (Finset.mem_univ i₀)
      · rw [if_neg h]
        exact Finset.sum_nonneg (fun i _ => by split_ifs <;> [exact le_of_lt (hμa_pos a); exact le_rfl])
    calc
      ∑ a : A_vec, (if ∃ i : Fin K, a i = b i then μa a else 0)
          ≤ ∑ a : A_vec, ∑ i₀ : Fin K, (if a i₀ = b i₀ then μa a else 0) :=
            Finset.sum_le_sum (fun a _ => hpt a)
      _ = ∑ i₀ : Fin K, ∑ a : A_vec, (if a i₀ = b i₀ then μa a else 0) := Finset.sum_comm
      _ ≤ ∑ _i₀ : Fin K, (S_band ^ (K - 1) * Δ_atom) := by
            refine Finset.sum_le_sum (fun i₀ _ => ?_)
            have hfac : ∀ a : A_vec,
                (if a i₀ = b i₀ then μa a else 0) =
                  ∏ i : Fin K, (if i = i₀ then
                      (if a i = b i then ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩ else 0)
                    else ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩) := by
              intro a
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              rw [if_pos rfl]
              have hrest : (∏ i ∈ Finset.univ.erase i₀,
                  if i = i₀ then
                    (if a i = b i then ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩ else 0)
                  else ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩) =
                  ∏ i ∈ Finset.univ.erase i₀, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩ :=
                Finset.prod_congr rfl (fun i hi => if_neg (Finset.mem_erase.mp hi).1)
              rw [hrest]
              by_cases ha : a i₀ = b i₀
              · rw [if_pos ha, if_pos ha]
                exact Finset.mul_prod_erase Finset.univ
                  (fun i => ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩)
                  (Finset.mem_univ i₀) |>.symm
              · rw [if_neg ha, if_neg ha, zero_mul]
            simp_rw [hfac]
            rw [← Fintype.prod_sum (fun (i : Fin K) (q : {q : ℕ // q ∈ D.P_band i}) =>
              if i = i₀ then
                (if q = b i then ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩ else 0)
              else ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩)]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            have h0 : (∑ q : {q : ℕ // q ∈ D.P_band i₀},
                if i₀ = i₀ then
                  (if q = b i₀ then ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, q.2⟩⟩ else 0)
                else ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, q.2⟩⟩) ≤ Δ_atom := by
              simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
              have := hΔ ⟨(b i₀).1, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, (b i₀).2⟩⟩
              rwa [abs_of_pos (hν _)] at this
            have h1 : (∏ i ∈ Finset.univ.erase i₀,
                ∑ q : {q : ℕ // q ∈ D.P_band i},
                  if i = i₀ then
                    (if q = b i then ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩ else 0)
                  else ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩) ≤
                S_band ^ (K - 1) := by
              calc
                _ = ∏ i ∈ Finset.univ.erase i₀,
                      ∑ q : {q : ℕ // q ∈ D.P_band i},
                        ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩ :=
                      Finset.prod_congr rfl (fun i hi =>
                        Finset.sum_congr rfl (fun q _ => if_neg (Finset.mem_erase.mp hi).1))
                _ ≤ ∏ _i ∈ Finset.univ.erase i₀, S_band :=
                      Finset.prod_le_prod
                        (fun i _ => Finset.sum_nonneg (fun _ _ => le_of_lt (hν _)))
                        (fun i _ => hband_sum i)
                _ = S_band ^ (K - 1) := by
                      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                        Finset.card_univ, Fintype.card_fin]
            have hmul := mul_le_mul h0 h1
              (Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> [exact le_of_lt (hν _); exact le_rfl; exact le_of_lt (hν _)])))
              hΔ_nn
            linarith
      _ = (K : ℝ) * S_band ^ (K - 1) * Δ_atom := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let B : ℝ := (K : ℝ) * K_geom_row * S_band ^ (K - 1) * Δ_atom
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hsch := weighted_schur_norm_le μ_prod (fun _ => (1 : ℝ)) hμ_pos (fun _ => zero_lt_one)
    M_coll B B hB_nn hB_nn ?_ ?_ g
  · rwa [Real.sqrt_mul_self hB_nn] at hsch
  · intro ⟨z, b⟩
    simp only [div_one, mul_one]
    rw [Fintype.sum_prod_type_right]
    calc
      ∑ a : A_vec, ∑ z' : {z // z ∈ Z}, ‖M_coll (z, b) (z', a)‖
          = ∑ a : A_vec, (if ∃ i : Fin K, a i = b i then (∑ z' ∈ Z, ‖K_z z.1 b z' a‖) * μa a else 0) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            by_cases h : ∃ i : Fin K, a i = b i
            · rw [if_pos h, ← Finset.sum_attach Z (fun z' => ‖K_z z.1 b z' a‖), Finset.sum_mul]
              refine Finset.sum_congr rfl (fun z' _ => ?_)
              dsimp only [M_coll]
              rw [if_pos h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (hμa_pos a))]
            · rw [if_neg h]
              exact Finset.sum_eq_zero (fun z' _ => by dsimp only [M_coll]; rw [if_neg h, norm_zero])
      _ ≤ ∑ a : A_vec, (if ∃ i : Fin K, a i = b i then K_geom_row * μa a else 0) := by
            refine Finset.sum_le_sum (fun a _ => ?_)
            split_ifs
            · exact mul_le_mul_of_nonneg_right (hKz_row z.1 b a) (le_of_lt (hμa_pos a))
            · exact le_rfl
      _ = K_geom_row * ∑ a : A_vec, (if ∃ i : Fin K, a i = b i then μa a else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => by split_ifs <;> ring)
      _ ≤ K_geom_row * ((K : ℝ) * S_band ^ (K - 1) * Δ_atom) :=
            mul_le_mul_of_nonneg_left (hcoll_sum b) hKgeom_nn
      _ = B := by dsimp [B]; ring
  · intro ⟨z', a⟩
    simp only [div_one, mul_one]
    rw [Fintype.sum_prod_type_right]
    calc
      ∑ b : A_vec, ∑ z : {z // z ∈ Z}, ‖M_coll (z, b) (z', a)‖ * (μ_prod (z, b) / μ_prod (z', a))
          = ∑ b : A_vec, (if ∃ i : Fin K, b i = a i then (∑ z ∈ Z, ‖K_z z b z'.1 a‖) * μa b else 0) := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            have hiff : (∃ i : Fin K, a i = b i) ↔ (∃ i : Fin K, b i = a i) :=
              ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
            by_cases h : ∃ i : Fin K, b i = a i
            · rw [if_pos h, ← Finset.sum_attach Z (fun z => ‖K_z z b z'.1 a‖), Finset.sum_mul]
              refine Finset.sum_congr rfl (fun z _ => ?_)
              dsimp only [M_coll, μ_prod]
              rw [if_pos (hiff.mpr h), norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (le_of_lt (hμa_pos a)), mul_assoc,
                mul_div_cancel₀ _ (ne_of_gt (hμa_pos a))]
            · rw [if_neg h]
              exact Finset.sum_eq_zero (fun z _ => by
                dsimp only [M_coll]; rw [if_neg (mt hiff.mp h), norm_zero, zero_mul])
      _ ≤ ∑ b : A_vec, (if ∃ i : Fin K, b i = a i then K_geom_row * μa b else 0) := by
            refine Finset.sum_le_sum (fun b _ => ?_)
            split_ifs
            · exact mul_le_mul_of_nonneg_right (hKz_col z'.1 a b) (le_of_lt (hμa_pos b))
            · exact le_rfl
      _ = K_geom_row * ∑ b : A_vec, (if ∃ i : Fin K, b i = a i then μa b else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun b _ => by split_ifs <;> ring)
      _ ≤ K_geom_row * ((K : ℝ) * S_band ^ (K - 1) * Δ_atom) :=
            mul_le_mul_of_nonneg_left (hcoll_sum a) hKgeom_nn
      _ = B := by dsimp [B]; ring

/-- **Minor-Arc Determinant-Phase Gram Bound Divided by `Y` (`paper/main.tex` line 656):**
given `A' B' = 10 C_box² Y`, `A' ≤ 5 C_box Y^{4/5}`, `B' ≤ 4 C_box Y^{1/2}`, `D_maj < d ≤ Y / D_maj`,
and `1 ≤ D_maj`, `2 D_maj ≤ Y`, the Gram norm `G_bd` from `det_phase_minor_arc_norm_sq_le` on
`A_nat = ⌈A'⌉₊`, `B_nat = ⌈B'⌉₊` satisfies
`G_bd / Y ≤ C_gram * ((1 + log Y) / D_maj + Y^(-1/5) * (1 + log Y))` explicitly! -/
theorem gram_bound_div_Y_le {Y C_box D_maj : ℝ} {d A_nat B_nat : ℕ}
    (hY : 1 ≤ Y) (hC : 1 ≤ C_box) (hD : 1 ≤ D_maj)
    (hd_gt : D_maj < (d : ℝ)) (hd_le : (d : ℝ) ≤ Y / D_maj)
    (hA_le : (A_nat : ℝ) ≤ 6 * C_box * Y ^ ((4 : ℝ) / 5))
    (hB_le : (B_nat : ℝ) ≤ 5 * C_box * Y ^ ((1 : ℝ) / 2))
    (hAB_le : (A_nat : ℝ) * (B_nat : ℝ) ≤ 15 * C_box ^ 2 * Y) :
    ((4 * (A_nat : ℝ) / (d : ℝ) + 2) *
      (4 * (2 * (B_nat : ℝ) + 1) + (d : ℝ) * (1 + Real.log (d : ℝ)))) / Y ≤
    (480 * C_box ^ 2 + 2) * ((1 + Real.log Y) / D_maj) +
    (208 * C_box) * (Y ^ (-(1 : ℝ) / 5) * (1 + Real.log Y)) := by
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hD_pos : 0 < D_maj := lt_of_lt_of_le zero_lt_one hD
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans hD_pos hd_gt
  have hd_le_Y : (d : ℝ) ≤ Y := hd_le.trans (div_le_self (le_of_lt hY_pos) hD)
  have hlog_d_le : Real.log (d : ℝ) ≤ Real.log Y := Real.log_le_log hd_pos hd_le_Y
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg hY
  have h1log_ge1 : 1 ≤ 1 + Real.log Y := by linarith
  have hY45_div : Y ^ ((4 : ℝ) / 5) / Y = Y ^ (-(1 : ℝ) / 5) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one Y, ← Real.rpow_add hY_pos]
    congr 1; norm_num
  have hY12_le : Y ^ ((1 : ℝ) / 2) / Y ≤ Y ^ (-(1 : ℝ) / 5) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one Y, ← Real.rpow_add hY_pos]
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hYinv_le : (1 : ℝ) / Y ≤ Y ^ (-(1 : ℝ) / 5) := by
    rw [one_div, ← Real.rpow_neg_one Y]
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hA_div_Y : (A_nat : ℝ) / Y ≤ 6 * C_box * Y ^ (-(1 : ℝ) / 5) := by
    calc
      (A_nat : ℝ) / Y ≤ (6 * C_box * Y ^ ((4 : ℝ) / 5)) / Y :=
        div_le_div_of_nonneg_right hA_le (le_of_lt hY_pos)
      _ = 6 * C_box * (Y ^ ((4 : ℝ) / 5) / Y) := by ring
      _ = 6 * C_box * Y ^ (-(1 : ℝ) / 5) := by rw [hY45_div]
  have hB_div_Y : (B_nat : ℝ) / Y ≤ 5 * C_box * Y ^ (-(1 : ℝ) / 5) := by
    calc
      (B_nat : ℝ) / Y ≤ (5 * C_box * Y ^ ((1 : ℝ) / 2)) / Y :=
        div_le_div_of_nonneg_right hB_le (le_of_lt hY_pos)
      _ = 5 * C_box * (Y ^ ((1 : ℝ) / 2) / Y) := by ring
      _ ≤ 5 * C_box * Y ^ (-(1 : ℝ) / 5) := mul_le_mul_of_nonneg_left hY12_le (by positivity)
  have hd_inv : (1 : ℝ) / (d : ℝ) ≤ 1 / D_maj :=
    one_div_le_one_div_of_le hD_pos (le_of_lt hd_gt)
  have hd_inv_le1 : (1 : ℝ) / (d : ℝ) ≤ 1 :=
    hd_inv.trans (div_le_one_of_le₀ hD (le_of_lt hD_pos))
  have hexp :
      ((4 * (A_nat : ℝ) / (d : ℝ) + 2) *
        (4 * (2 * (B_nat : ℝ) + 1) + (d : ℝ) * (1 + Real.log (d : ℝ)))) / Y =
      32 * (((A_nat : ℝ) * (B_nat : ℝ)) / Y) * (1 / (d : ℝ)) +
      16 * ((A_nat : ℝ) / Y) * (1 / (d : ℝ)) +
      4 * ((A_nat : ℝ) / Y) * (1 + Real.log (d : ℝ)) +
      16 * ((B_nat : ℝ) / Y) +
      8 * (1 / Y) +
      2 * ((d : ℝ) / Y) * (1 + Real.log (d : ℝ)) := by
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have hYne : Y ≠ 0 := ne_of_gt hY_pos
    field_simp [hdne, hYne]; ring
  rw [hexp]
  have hY5_nn : 0 ≤ Y ^ (-(1 : ℝ) / 5) := Real.rpow_nonneg (le_of_lt hY_pos) _
  have h1logd_nn : 0 ≤ 1 + Real.log (d : ℝ) := by
    have : 1 ≤ (d : ℝ) := le_trans hD (le_of_lt hd_gt)
    linarith [Real.log_nonneg this]
  have ht1 : 32 * (((A_nat : ℝ) * (B_nat : ℝ)) / Y) * (1 / (d : ℝ)) ≤
      480 * C_box ^ 2 * ((1 + Real.log Y) / D_maj) := by
    have hABY : (A_nat : ℝ) * (B_nat : ℝ) / Y ≤ 15 * C_box ^ 2 := by
      rw [div_le_iff₀ hY_pos]; linarith
    calc
      32 * (((A_nat : ℝ) * (B_nat : ℝ)) / Y) * (1 / (d : ℝ))
          ≤ 32 * (15 * C_box ^ 2) * (1 / D_maj) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hABY (by norm_num)) hd_inv (by positivity) (by positivity)
      _ = 480 * C_box ^ 2 * (1 / D_maj) := by ring
      _ ≤ 480 * C_box ^ 2 * ((1 + Real.log Y) / D_maj) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1log_ge1 (le_of_lt hD_pos)) (by positivity)
  have ht2 : 16 * ((A_nat : ℝ) / Y) * (1 / (d : ℝ)) ≤
      96 * C_box * (Y ^ (-(1 : ℝ) / 5) * (1 + Real.log Y)) := by
    calc
      16 * ((A_nat : ℝ) / Y) * (1 / (d : ℝ))
          ≤ 16 * (6 * C_box * Y ^ (-(1 : ℝ) / 5)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA_div_Y (by norm_num)) hd_inv_le1 (by positivity) (by positivity)
      _ = 96 * C_box * (Y ^ (-(1 : ℝ) / 5) * 1) := by ring
      _ ≤ 96 * C_box * (Y ^ (-(1 : ℝ) / 5) * (1 + Real.log Y)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1log_ge1 hY5_nn) (by positivity)
  have ht3 : 4 * ((A_nat : ℝ) / Y) * (1 + Real.log (d : ℝ)) ≤
      24 * C_box * (Y ^ (-(1 : ℝ) / 5) * (1 + Real.log Y)) := by
    calc
      4 * ((A_nat : ℝ) / Y) * (1 + Real.log (d : ℝ))
          ≤ 4 * (6 * C_box * Y ^ (-(1 : ℝ) / 5)) * (1 + Real.log Y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA_div_Y (by norm_num))
              (by linarith) h1logd_nn (by positivity)
      _ = 24 * C_box * (Y ^ (-(1 : ℝ) / 5) * (1 + Real.log Y)) := by ring
  have ht4 : 16 * ((B_nat : ℝ) / Y) ≤
      80 * C_box * (Y ^ (-(1 : ℝ) / 5) * (1 + Real.log Y)) := by
    calc
      16 * ((B_nat : ℝ) / Y)
          ≤ 16 * (5 * C_box * Y ^ (-(1 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left hB_div_Y (by norm_num)
      _ = 80 * C_box * (Y ^ (-(1 : ℝ) / 5) * 1) := by ring
      _ ≤ 80 * C_box * (Y ^ (-(1 : ℝ) / 5) * (1 + Real.log Y)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1log_ge1 hY5_nn) (by positivity)
  have ht5 : 8 * (1 / Y) ≤ 8 * C_box * (Y ^ (-(1 : ℝ) / 5) * (1 + Real.log Y)) := by
    calc
      8 * (1 / Y) ≤ 8 * Y ^ (-(1 : ℝ) / 5) := mul_le_mul_of_nonneg_left hYinv_le (by norm_num)
      _ ≤ 8 * C_box * Y ^ (-(1 : ℝ) / 5) := by nlinarith
      _ = 8 * C_box * (Y ^ (-(1 : ℝ) / 5) * 1) := by ring
      _ ≤ 8 * C_box * (Y ^ (-(1 : ℝ) / 5) * (1 + Real.log Y)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1log_ge1 hY5_nn) (by positivity)
  have ht6 : 2 * ((d : ℝ) / Y) * (1 + Real.log (d : ℝ)) ≤ 2 * ((1 + Real.log Y) / D_maj) := by
    have hdY : (d : ℝ) / Y ≤ 1 / D_maj := by
      rw [div_le_div_iff₀ hY_pos hD_pos, one_mul]
      have := (le_div_iff₀ hD_pos).mp hd_le
      linarith
    calc
      2 * ((d : ℝ) / Y) * (1 + Real.log (d : ℝ))
          ≤ 2 * (1 / D_maj) * (1 + Real.log Y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdY (by norm_num))
              (by linarith) h1logd_nn (by positivity)
      _ = 2 * ((1 + Real.log Y) / D_maj) := by ring
  linarith

/-- **Pure-Ring Cramer Decomposition for Unimodular Pairs (`det2 z w = 1`):**
every `z' ∈ ℤ²` decomposes uniquely as `z' = (det2 z z') • w + (det2 z' w) • z`. -/
lemma cramer_decomp_of_det_one {z w : ℤ × ℤ} (hdet : det2 z w = 1) (z' : ℤ × ℤ) :
    z'.1 = det2 z z' * w.1 + det2 z' w * z.1 ∧
    z'.2 = det2 z z' * w.2 + det2 z' w * z.2 := by
  have h1 : det2 z w * z'.1 = det2 z z' * w.1 + det2 z' w * z.1 := by
    unfold det2; ring
  have h2 : det2 z w * z'.2 = det2 z z' * w.2 + det2 z' w * z.2 := by
    unfold det2; ring
  rw [hdet, one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- **Exact Determinant Preservation Under Unimodular Lattice-Box Coordinates:**
if `det2 z_* w_* = 1`, `B.det = 1`, `Dval ≠ 0`, and `z, z'` have
`(det2 z_* z / Dval, det2 z w_*) = B (k₁, k₂)` and `(det2 z_* z' / Dval, det2 z' w_*) = B (k'₁, k'₂)`
with `Dval ∣ det2 z_* z` and `Dval ∣ det2 z_* z'`, then
`det2 z z' = Dval * (-(k₁ * k'₂ - k₂ * k'₁))`! -/
lemma det2_eq_neg_D_mul_det_coords {z₀ w₀ : ℤ × ℤ} (hdet : det2 z₀ w₀ = 1)
    (B : Matrix (Fin 2) (Fin 2) ℤ) (hB : B.det = 1) (Dval : ℤ)
    (z z' : ℤ × ℤ) (ℓ₁ h₁ ℓ₂ h₂ k₁ k₂ k'₁ k'₂ : ℤ)
    (hz1 : det2 z₀ z = Dval * ℓ₁) (hz1h : det2 z w₀ = h₁)
    (hz2 : det2 z₀ z' = Dval * ℓ₂) (hz2h : det2 z' w₀ = h₂)
    (hB1 : ℓ₁ = B 0 0 * k₁ + B 0 1 * k₂ ∧ h₁ = B 1 0 * k₁ + B 1 1 * k₂)
    (hB2 : ℓ₂ = B 0 0 * k'₁ + B 0 1 * k'₂ ∧ h₂ = B 1 0 * k'₁ + B 1 1 * k'₂) :
    det2 z z' = Dval * -(k₁ * k'₂ - k₂ * k'₁) := by
  have hcz := cramer_decomp_of_det_one hdet z
  have hcz' := cramer_decomp_of_det_one hdet z'
  rw [hz1, hz1h] at hcz
  rw [hz2, hz2h] at hcz'
  have hdet_lh : det2 z z' = -Dval * (ℓ₁ * h₂ - h₁ * ℓ₂) := by
    have hraw : det2 z z' = det2 z₀ w₀ * (-Dval * (ℓ₁ * h₂ - h₁ * ℓ₂)) := by
      unfold det2; rw [hcz.1, hcz.2, hcz'.1, hcz'.2]; ring
    rwa [hdet, one_mul] at hraw
  have hdet_B : ℓ₁ * h₂ - h₁ * ℓ₂ = B.det * (k₁ * k'₂ - k₂ * k'₁) := by
    rw [Matrix.det_fin_two, hB1.1, hB1.2, hB2.1, hB2.2]; ring
  rw [hdet_lh, hdet_B, hB, one_mul]; ring

/-- **2D Determinant-Phase Operator Norm on Any Finite Embedded Lattice Block (`Z_blk`):**
if `z ↦ (k₁(z), k₂(z))` maps `Z_blk` injectively into `[-A_nat, A_nat] × [-B_nat, B_nat]` with
`det2 z z' = Dval * -(k₁(z) * k₂(z') - k₂(z) * k₁(z'))`:
1. At any minor-arc frequency `ξ` (`|ξ - c/d| ≤ 1/d²`, `1 ≤ d`, `Coprime c.natAbs d`),
   `‖K_det(ξ) u‖₂ ≤ G_bd * ‖u‖₂`;
2. At ANY frequency `ξ : ℝ`, `‖K_det(ξ) u‖₂ ≤ (2 * A_nat + 1) * (2 * B_nat + 1) * ‖u‖₂`. -/
theorem det_phase_embedded_block_norm_le
    {Z_type : Type*} [DecidableEq Z_type] (Z_blk : Finset Z_type)
    (A_nat B_nat : ℕ) (k₁ k₂ : Z_type → ℤ)
    (hinj : Set.InjOn (fun z => (k₁ z, k₂ z)) (Z_blk : Set Z_type))
    (hk₁ : ∀ z ∈ Z_blk, k₁ z ∈ Finset.Icc (-(A_nat : ℤ)) (A_nat : ℤ))
    (hk₂ : ∀ z ∈ Z_blk, k₂ z ∈ Finset.Icc (-(B_nat : ℤ)) (B_nat : ℤ))
    (ξ : ℝ) (u : Z_type → ℂ) :
    (∀ {d : ℕ} {c : ℤ}, 1 ≤ d → Nat.Coprime c.natAbs d →
      |ξ - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) ^ 2) →
      let G_bd := (4 * (A_nat : ℝ) / (d : ℝ) + 2) *
        (4 * (2 * (B_nat : ℝ) + 1) + (d : ℝ) * (1 + Real.log (d : ℝ)))
      ∑ z ∈ Z_blk, ‖∑ z' ∈ Z_blk,
        eC (ξ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * u z'‖ ^ 2 ≤
      G_bd ^ 2 * ∑ z' ∈ Z_blk, ‖u z'‖ ^ 2) ∧
    (∑ z ∈ Z_blk, ‖∑ z' ∈ Z_blk,
      eC (ξ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * u z'‖ ^ 2 ≤
      ((2 * (A_nat : ℝ) + 1) * (2 * (B_nat : ℝ) + 1)) ^ 2 * ∑ z' ∈ Z_blk, ‖u z'‖ ^ 2) := by
  classical
  let I₁ : Finset ℤ := Finset.Icc (-(A_nat : ℤ)) (A_nat : ℤ)
  let I₂ : Finset ℤ := Finset.Icc (-(B_nat : ℤ)) (B_nat : ℤ)
  -- Define zero-extended function `f : ℤ → ℤ → ℂ` on `I₁ × I₂`
  let f : ℤ → ℤ → ℂ := fun a b =>
    if h : ∃ z ∈ Z_blk, k₁ z = a ∧ k₂ z = b then u h.choose else 0
  have hf_at : ∀ z ∈ Z_blk, f (k₁ z) (k₂ z) = u z := by
    intro z hz
    dsimp only [f]
    have hex : ∃ w ∈ Z_blk, k₁ w = k₁ z ∧ k₂ w = k₂ z := ⟨z, hz, rfl, rfl⟩
    rw [dif_pos hex]
    have hspec := hex.choose_spec
    have heq : hex.choose = z := hinj hspec.1 hz (Prod.ext hspec.2.1 hspec.2.2)
    rw [heq]
  have hf_zero : ∀ a b, (¬ ∃ z ∈ Z_blk, k₁ z = a ∧ k₂ z = b) → f a b = 0 := by
    intro a b h; dsimp only [f]; rw [dif_neg h]
  have hsum_f : ∀ g : ℤ → ℤ → ℂ,
      ∑ a ∈ I₁, ∑ b ∈ I₂, g a b * f a b = ∑ z ∈ Z_blk, g (k₁ z) (k₂ z) * u z := by
    intro g
    rw [← Finset.sum_product']
    let img := Z_blk.image (fun z => (k₁ z, k₂ z))
    have hsub : img ⊆ I₁ ×ˢ I₂ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
      exact Finset.mem_product.mpr ⟨hk₁ z hz, hk₂ z hz⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      exact Finset.sum_congr rfl (fun z hz => by rw [hf_at z hz])
    · intro ⟨a, b⟩ _ hnot
      have hno : ¬ ∃ z ∈ Z_blk, k₁ z = a ∧ k₂ z = b := by
        rintro ⟨z, hz, h1, h2⟩
        exact hnot (Finset.mem_image.mpr ⟨z, hz, Prod.ext h1 h2⟩)
      rw [hf_zero a b hno, mul_zero]
  have hsum_norm : ∑ a ∈ I₁, ∑ b ∈ I₂, ‖f a b‖ ^ 2 = ∑ z ∈ Z_blk, ‖u z‖ ^ 2 := by
    rw [← Finset.sum_product']
    let img := Z_blk.image (fun z => (k₁ z, k₂ z))
    have hsub : img ⊆ I₁ ×ˢ I₂ := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
      exact Finset.mem_product.mpr ⟨hk₁ z hz, hk₂ z hz⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      exact Finset.sum_congr rfl (fun z hz => by rw [hf_at z hz])
    · intro ⟨a, b⟩ _ hnot
      have hno : ¬ ∃ z ∈ Z_blk, k₁ z = a ∧ k₂ z = b := by
        rintro ⟨z, hz, h1, h2⟩
        exact hnot (Finset.mem_image.mpr ⟨z, hz, Prod.ext h1 h2⟩)
      rw [hf_zero a b hno, norm_zero, zero_pow (by norm_num)]
  constructor
  · intro d c hd hcop happrox G_bd
    have hcop_neg : Nat.Coprime (-c).natAbs d := by simpa [Int.natAbs_neg] using hcop
    have happrox_neg : |(-ξ) - ((-c : ℤ) : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) ^ 2) := by
      have : (-ξ) - ((-c : ℤ) : ℝ) / (d : ℝ) = -(ξ - (c : ℝ) / (d : ℝ)) := by push_cast; ring
      rw [this, abs_neg]; exact happrox
    have hdet := det_phase_minor_arc_norm_sq_le (ξ := -ξ) A_nat B_nat hd hcop_neg happrox_neg f
    dsimp only at hdet
    change ∑ a ∈ I₁, ∑ b ∈ I₂, ‖∑ a' ∈ I₁, ∑ b' ∈ I₂,
        eC ((-ξ) * ((a * b' - b * a' : ℤ) : ℝ)) * f a' b'‖ ^ 2 ≤
      G_bd ^ 2 * ∑ a' ∈ I₁, ∑ b' ∈ I₂, ‖f a' b'‖ ^ 2 at hdet
    rw [hsum_norm] at hdet
    have hle_full :
        ∑ z ∈ Z_blk, ‖∑ z' ∈ Z_blk, eC (ξ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * u z'‖ ^ 2 ≤
        ∑ a ∈ I₁, ∑ b ∈ I₂, ‖∑ a' ∈ I₁, ∑ b' ∈ I₂,
          eC ((-ξ) * ((a * b' - b * a' : ℤ) : ℝ)) * f a' b'‖ ^ 2 := by
      rw [← Finset.sum_product']
      let img := Z_blk.image (fun z => (k₁ z, k₂ z))
      have hsub : img ⊆ I₁ ×ˢ I₂ := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
        exact Finset.mem_product.mpr ⟨hk₁ z hz, hk₂ z hz⟩
      calc
        ∑ z ∈ Z_blk, ‖∑ z' ∈ Z_blk, eC (ξ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * u z'‖ ^ 2
            = ∑ p ∈ img, ‖∑ a' ∈ I₁, ∑ b' ∈ I₂,
                eC ((-ξ) * ((p.1 * b' - p.2 * a' : ℤ) : ℝ)) * f a' b'‖ ^ 2 := by
              rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
              refine Finset.sum_congr rfl (fun z _ => ?_)
              rw [hsum_f (fun a' b' => eC ((-ξ) * ((k₁ z * b' - k₂ z * a' : ℤ) : ℝ)))]
              have hinner_eq :
                  (∑ z' ∈ Z_blk, eC (ξ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * u z') =
                  ∑ z' ∈ Z_blk, eC ((-ξ) * ((k₁ z * k₂ z' - k₂ z * k₁ z' : ℤ) : ℝ)) * u z' :=
                Finset.sum_congr rfl (fun z' _ => by congr 2; push_cast; ring)
              rw [hinner_eq]
        _ ≤ ∑ p ∈ I₁ ×ˢ I₂, ‖∑ a' ∈ I₁, ∑ b' ∈ I₂,
                eC ((-ξ) * ((p.1 * b' - p.2 * a' : ℤ) : ℝ)) * f a' b'‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    exact hle_full.trans hdet
  · -- Crude Cauchy–Schwarz bound: `|Z_blk| ≤ |I₁ × I₂| = (2 A_nat + 1) * (2 B_nat + 1)`
    have hcard_le : (Z_blk.card : ℝ) ≤ (2 * (A_nat : ℝ) + 1) * (2 * (B_nat : ℝ) + 1) := by
      have hsub : Z_blk.image (fun z => (k₁ z, k₂ z)) ⊆ I₁ ×ˢ I₂ := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
        exact Finset.mem_product.mpr ⟨hk₁ z hz, hk₂ z hz⟩
      have h1 : Z_blk.card ≤ (I₁ ×ˢ I₂).card := by
        rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
      have hI1 : I₁.card = 2 * A_nat + 1 := by dsimp [I₁]; rw [Int.card_Icc]; omega
      have hI2 : I₂.card = 2 * B_nat + 1 := by dsimp [I₂]; rw [Int.card_Icc]; omega
      rw [Finset.card_product, hI1, hI2] at h1
      exact_mod_cast h1
    have hpt : ∀ z ∈ Z_blk,
        ‖∑ z' ∈ Z_blk, eC (ξ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * u z'‖ ^ 2 ≤
          (Z_blk.card : ℝ) * ∑ z' ∈ Z_blk, ‖u z'‖ ^ 2 := by
      intro z _
      have htri : ‖∑ z' ∈ Z_blk, eC (ξ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * u z'‖ ≤
          ∑ z' ∈ Z_blk, 1 * ‖u z'‖ := by
        calc
          _ ≤ ∑ z' ∈ Z_blk, ‖eC (ξ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * u z'‖ :=
              norm_sum_le _ _
          _ = ∑ z' ∈ Z_blk, 1 * ‖u z'‖ :=
              Finset.sum_congr rfl (fun z' _ => by rw [norm_mul, norm_eC])
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Z_blk (fun _ => (1 : ℝ)) (fun z' => ‖u z'‖)
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
    calc
      ∑ z ∈ Z_blk, ‖∑ z' ∈ Z_blk, eC (ξ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * u z'‖ ^ 2
          ≤ ∑ _z ∈ Z_blk, ((Z_blk.card : ℝ) * ∑ z' ∈ Z_blk, ‖u z'‖ ^ 2) := Finset.sum_le_sum hpt
      _ = (Z_blk.card : ℝ) ^ 2 * ∑ z' ∈ Z_blk, ‖u z'‖ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((2 * (A_nat : ℝ) + 1) * (2 * (B_nat : ℝ) + 1)) ^ 2 * ∑ z' ∈ Z_blk, ‖u z'‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2)
              (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Helper: projective-line agreement for all primes in a shared prefix `pref` implies
`(D_of_prefix D pref : ℤ) ∣ det2 z z'`, and conversely when `z, z'` are primitive! -/
lemma projLine_eq_iff_dvd_det2 {p : ℕ} (hp : Nat.Prime p) {z z' : ℤ × ℤ}
    (hz : Int.gcd z.1 z.2 = 1) (hz' : Int.gcd z'.1 z'.2 = 1) :
    projLineOf p z = projLineOf p z' ↔ (p : ℤ) ∣ det2 z z' := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnot_both : ∀ w : ℤ × ℤ, Int.gcd w.1 w.2 = 1 →
      ¬ ((w.1 : ZMod p) = 0 ∧ (w.2 : ZMod p) = 0) := by
    intro w hw ⟨h1, h2⟩
    have hd1 : (p : ℤ) ∣ w.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd w.1 p).mp h1
    have hd2 : (p : ℤ) ∣ w.2 := (ZMod.intCast_zmod_eq_zero_iff_dvd w.2 p).mp h2
    have hdp : p ∣ Int.gcd w.1 w.2 :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2)
    rw [hw] at hdp
    exact hp.ne_one (Nat.dvd_one.mp hdp)
  have hdet_iff : ((p : ℤ) ∣ det2 z z') ↔
      ((z.1 : ZMod p) * (z'.2 : ZMod p) - (z.2 : ZMod p) * (z'.1 : ZMod p) = 0) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [det2]
  rw [hdet_iff]
  unfold projLineOf
  by_cases h1 : (z.2 : ZMod p) = 0
  · by_cases h2 : (z'.2 : ZMod p) = 0
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte, zero_mul, sub_zero, reduceCtorEq, false_iff]
      intro hmul
      rcases mul_eq_zero.mp hmul with hz1 | hz'2
      · exact hnot_both z hz ⟨hz1, h1⟩
      · exact h2 hz'2
  · by_cases h2 : (z'.2 : ZMod p) = 0
    · simp only [h1, h2, ↓reduceIte, mul_zero, zero_sub, neg_eq_zero, reduceCtorEq, false_iff]
      intro hmul
      rcases mul_eq_zero.mp hmul with hz2 | hz'1
      · exact h1 hz2
      · exact hnot_both z' hz' ⟨hz'1, h2⟩
    · simp only [h1, h2, ↓reduceIte, Option.some.injEq]
      rw [sub_eq_zero]
      constructor
      · intro heq
        calc
          (z.1 : ZMod p) * (z'.2 : ZMod p)
              = (z.1 : ZMod p) * ((z.2 : ZMod p)⁻¹ * (z.2 : ZMod p)) * (z'.2 : ZMod p) := by
                rw [inv_mul_cancel₀ h1, mul_one]
          _ = ((z.1 : ZMod p) * (z.2 : ZMod p)⁻¹ * (z.2 : ZMod p)) * (z'.2 : ZMod p) := by ring
          _ = ((z'.1 : ZMod p) * (z'.2 : ZMod p)⁻¹ * (z.2 : ZMod p)) * (z'.2 : ZMod p) := by
                rw [heq]
          _ = (z.2 : ZMod p) * (z'.1 : ZMod p) * ((z'.2 : ZMod p)⁻¹ * (z'.2 : ZMod p)) := by ring
          _ = (z.2 : ZMod p) * (z'.1 : ZMod p) := by rw [inv_mul_cancel₀ h2, mul_one]
      · intro heq
        have hmul := congrArg (fun x => x * (z.2 : ZMod p)⁻¹ * (z'.2 : ZMod p)⁻¹) heq
        dsimp only at hmul
        calc
          (z.1 : ZMod p) * (z.2 : ZMod p)⁻¹
              = (z.1 : ZMod p) * (z'.2 : ZMod p) * (z.2 : ZMod p)⁻¹ * (z'.2 : ZMod p)⁻¹ := by
                rw [mul_assoc (z.1 : ZMod p), mul_comm (z'.2 : ZMod p), ← mul_assoc,
                  mul_assoc ((z.1 : ZMod p) * (z.2 : ZMod p)⁻¹), mul_inv_cancel₀ h2, mul_one]
          _ = (z.2 : ZMod p) * (z'.1 : ZMod p) * (z.2 : ZMod p)⁻¹ * (z'.2 : ZMod p)⁻¹ := by
                rw [hmul]
          _ = (z'.1 : ZMod p) * (z'.2 : ZMod p)⁻¹ * ((z.2 : ZMod p) * (z.2 : ZMod p)⁻¹) := by ring
          _ = (z'.1 : ZMod p) * (z'.2 : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ h1, mul_one]

/-- Helper: `∀ i j, projLineOf (pref i j) z = projLineOf (pref i j) z'` iff `(D_of_prefix pref : ℤ) ∣ det2 z z'`. -/
lemma prefix_projLine_eq_iff_dvd (pref : PrimePrefix D) {z z' : ℤ × ℤ}
    (hz : Int.gcd z.1 z.2 = 1) (hz' : Int.gcd z'.1 z'.2 = 1) :
    (∀ (i : Fin K) (j : Fin J), projLineOf (pref.1 i j).1 z = projLineOf (pref.1 i j).1 z') ↔
      ((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 z z' := by
  have hdistinct : ∀ (i₁ i₂ : Fin K) (j₁ j₂ : Fin J),
      (i₁, j₁) ≠ (i₂, j₂) → Nat.Coprime (pref.1 i₁ j₁).1 (pref.1 i₂ j₂).1 := by
    intro i₁ i₂ j₁ j₂ hne
    have hp1 := D.hP_prime i₁ (pref.1 i₁ j₁).1 (pref.1 i₁ j₁).2
    have hp2 := D.hP_prime i₂ (pref.1 i₂ j₂).1 (pref.1 i₂ j₂).2
    have hval_ne : (pref.1 i₁ j₁).1 ≠ (pref.1 i₂ j₂).1 := by
      intro heq
      by_cases hi : i₁ = i₂
      · subst hi
        have hj : j₁ = j₂ := pref.2 i₁ (Subtype.ext heq)
        exact hne (Prod.ext rfl hj)
      · exact Finset.disjoint_left.mp (D.hP_disj hi) (pref.1 i₁ j₁).2 (heq ▸ (pref.1 i₂ j₂).2)
    exact (Nat.coprime_primes hp1 hp2).mpr hval_ne
  have hD_prod : D_of_prefix D pref = ∏ p : Fin K × Fin J, (pref.1 p.1 p.2).1 := by
    unfold D_of_prefix
    exact (Fintype.prod_prod_type (fun p : Fin K × Fin J => (pref.1 p.1 p.2).1)).symm
  rw [hD_prod]
  have hcop_pair : Set.Pairwise (↑(Finset.univ : Finset (Fin K × Fin J)))
      (fun (a b : Fin K × Fin J) => Nat.Coprime (pref.1 a.1 a.2).1 (pref.1 b.1 b.2).1) :=
    fun a _ b _ hne => hdistinct a.1 b.1 a.2 b.2 hne
  have hdvd_nat : ∀ n : ℤ,
      ((∏ p : Fin K × Fin J, (pref.1 p.1 p.2).1 : ℕ) : ℤ) ∣ n ↔
        ∀ p : Fin K × Fin J, ((pref.1 p.1 p.2).1 : ℤ) ∣ n := by
    intro n
    rw [Nat.cast_prod]
    constructor
    · intro h p
      exact (Finset.dvd_prod_of_mem (fun q : Fin K × Fin J => ((pref.1 q.1 q.2).1 : ℤ)) (Finset.mem_univ p)).trans h
    · intro h
      refine Finset.prod_dvd_of_coprime (fun a ha b hb hne => ?_) (fun p _ => h p)
      exact (Int.isCoprime_iff_gcd_eq_one).mpr (by simpa [Int.gcd] using hcop_pair ha hb hne)
  rw [hdvd_nat]
  constructor
  · intro h ⟨i, j⟩
    exact (projLine_eq_iff_dvd_det2 (D.hP_prime i _ (pref.1 i j).2) hz hz').mp (h i j)
  · intro h i j
    exact (projLine_eq_iff_dvd_det2 (D.hP_prime i _ (pref.1 i j).2) hz hz').mpr (h (i, j))

/-- **Disjoint-Band Parseval Energy Bound on Any Minor-Arc Subset `S_minor ⊆ [0, 1]`:**
by unique prime factorization (`prod_a_vec_injective`) and exact `[0, 1]` Parseval
(`parseval_trig_poly_Icc`), the `L²(S_minor)` energy of `φ ↦ ∑ a, ψ₀(a/Y) μ(a) e(±φ a) c(z, a)`
is bounded by `(C_μ / Y) * M_ψ₀² * ∑ z, ∑ a, ‖c(z, a)‖² μ(a)`. -/
private lemma K0_parseval_band_energy_le
    {Z_type : Type*} [DecidableEq Z_type]
    (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p)
    {M_ψ₀ C_μ : ℝ} (hY : 1 ≤ D.Y) (hCμ : 0 ≤ C_μ)
    (hψ₀_bd : ∀ t, |D.ψ₀ t| ≤ M_ψ₀)
    (hμa_supp : ∀ a : BandChoice D,
      D.ψ₀ (((∏ i : Fin K, (a i).1 : ℕ) : ℝ) / D.Y) ≠ 0 →
      (∏ i : Fin K, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩) ≤ C_μ / D.Y)
    (S_minor : Set ℝ) (hS_sub : S_minor ⊆ Set.Icc (0 : ℝ) 1)
    (Z_sub Z_union : Finset Z_type) (hsub : Z_sub ⊆ Z_union)
    (sign_pos : Bool) (coeff : Z_type → BandChoice D → ℂ) :
    let μa : BandChoice D → ℝ := fun a =>
      ∏ i : Fin K, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩
    let aval : BandChoice D → ℕ := fun a => ∏ i : Fin K, (a i).1
    let sgn_r : ℝ := if sign_pos then 1 else -1
    let H_phi : ℝ → Z_type → ℂ := fun φ z =>
      if z ∈ Z_sub then
        ∑ a : BandChoice D, ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) *
          eC (sgn_r * φ * (aval a : ℝ)) * coeff z a
      else 0
    ∫ φ in S_minor, (∑ z ∈ Z_union, ‖H_phi φ z‖ ^ 2) ≤
      (C_μ / D.Y) * M_ψ₀ ^ 2 * ∑ z ∈ Z_sub, ∑ a : BandChoice D, ‖coeff z a‖ ^ 2 * μa a := by
  classical
  intro μa aval sgn_r H_phi
  have hY_pos : 0 < D.Y := lt_of_lt_of_le zero_lt_one hY
  have hμa_pos : ∀ a : BandChoice D, 0 < μa a := fun a => Finset.prod_pos (fun i _ => hν _)
  have hint_H : ∀ z ∈ Z_union, IntegrableOn (fun φ => ‖H_phi φ z‖ ^ 2) (Set.Icc (0 : ℝ) 1) volume := by
    intro z _
    refine Continuous.integrableOn_Icc ?_
    dsimp only [H_phi]
    split_ifs
    · refine (continuous_norm.comp ?_).pow 2
      refine continuous_finset_sum _ (fun a _ => ?_)
      refine (continuous_const.mul ?_).mul continuous_const
      unfold eC
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)))
    · exact continuous_const
  calc
    ∫ φ in S_minor, (∑ z ∈ Z_union, ‖H_phi φ z‖ ^ 2)
        ≤ ∫ φ in Set.Icc (0 : ℝ) 1, (∑ z ∈ Z_union, ‖H_phi φ z‖ ^ 2) :=
          MeasureTheory.setIntegral_mono_set
            (MeasureTheory.integrable_finset_sum Z_union hint_H)
            (Filter.Eventually.of_forall (fun φ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
            (Filter.Eventually.of_forall hS_sub)
    _ = ∑ z ∈ Z_union, ∫ φ in Set.Icc (0 : ℝ) 1, ‖H_phi φ z‖ ^ 2 :=
          MeasureTheory.integral_finset_sum Z_union hint_H
    _ = ∑ z ∈ Z_sub, ∫ φ in Set.Icc (0 : ℝ) 1, ‖H_phi φ z‖ ^ 2 := by
          symm
          refine Finset.sum_subset hsub (fun z _ hnz => ?_)
          have h0 : ∀ φ, ‖H_phi φ z‖ ^ 2 = 0 := fun φ => by dsimp [H_phi]; rw [if_neg hnz]; simp
          simp [h0]
    _ ≤ ∑ z ∈ Z_sub, ((C_μ / D.Y) * M_ψ₀ ^ 2 * ∑ a : BandChoice D, ‖coeff z a‖ ^ 2 * μa a) := by
          refine Finset.sum_le_sum (fun z hz => ?_)
          let map_a : BandChoice D → ℤ := fun a => if sign_pos then (aval a : ℤ) else -(aval a : ℤ)
          have hmap_inj : Function.Injective map_a := by
            intro a₁ a₂ heq
            dsimp only [map_a] at heq
            cases sign_pos
            · simp only [Bool.false_eq_true, ↓reduceIte, neg_inj] at heq
              exact prod_a_vec_injective D (by exact_mod_cast heq)
            · simp only [↓reduceIte] at heq
              exact prod_a_vec_injective D (by exact_mod_cast heq)
          let S_int : Finset ℤ := Finset.univ.image map_a
          let c_z : ℤ → ℂ := fun n =>
            if h : ∃ a : BandChoice D, map_a a = n then
              ((D.ψ₀ ((aval h.choose : ℝ) / D.Y) * μa h.choose : ℝ) : ℂ) * coeff z h.choose
            else 0
          have hH_eq : ∀ φ : ℝ, H_phi φ z = ∑ n ∈ S_int, c_z n * eC (φ * (n : ℝ)) := by
            intro φ
            dsimp only [H_phi]; rw [if_pos hz]
            symm
            rw [Finset.sum_image (fun a₁ _ a₂ _ h => hmap_inj h)]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            have hex : ∃ a' : BandChoice D, map_a a' = map_a a := ⟨a, rfl⟩
            have hch : hex.choose = a := hmap_inj hex.choose_spec
            dsimp only [c_z]; rw [dif_pos hex, hch]
            have harg : φ * ((map_a a : ℤ) : ℝ) = sgn_r * φ * (aval a : ℝ) := by
              dsimp only [map_a, sgn_r]
              cases sign_pos
              · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast]; ring
              · simp only [↓reduceIte, Int.cast_natCast]; ring
            rw [harg]; ring
          simp_rw [hH_eq]
          rw [parseval_trig_poly_Icc S_int c_z]
          rw [Finset.sum_image (fun a₁ _ a₂ _ h => hmap_inj h), Finset.mul_sum]
          refine Finset.sum_le_sum (fun a _ => ?_)
          have hex : ∃ a' : BandChoice D, map_a a' = map_a a := ⟨a, rfl⟩
          have hch : hex.choose = a := hmap_inj hex.choose_spec
          dsimp only [c_z]; rw [dif_pos hex, hch]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (hμa_pos a), mul_pow, mul_pow]
          by_cases hψ0 : D.ψ₀ ((aval a : ℝ) / D.Y) = 0
          · rw [hψ0, abs_zero, zero_pow (by norm_num), zero_mul, zero_mul]
            exact mul_nonneg (mul_nonneg (div_nonneg hCμ (le_of_lt hY_pos)) (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) (le_of_lt (hμa_pos a)))
          · have hμ_le := hμa_supp a hψ0
            have hψ_le : |D.ψ₀ ((aval a : ℝ) / D.Y)| ^ 2 ≤ M_ψ₀ ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (hψ₀_bd _) 2
            have hμ2_le : μa a ^ 2 ≤ (C_μ / D.Y) * μa a := by
              rw [sq]; exact mul_le_mul_of_nonneg_right hμ_le (le_of_lt (hμa_pos a))
            have hmul := mul_le_mul hψ_le hμ2_le (sq_nonneg _) (sq_nonneg _)
            have hfinal := mul_le_mul_of_nonneg_right hmul (sq_nonneg ‖coeff z a‖)
            linarith
    _ = (C_μ / D.Y) * M_ψ₀ ^ 2 * ∑ z ∈ Z_sub, ∑ a : BandChoice D, ‖coeff z a‖ ^ 2 * μa a := by
          rw [← Finset.mul_sum]

/-- Complex scalar pull-out for Bochner integrals (works over any measure including restrictions). -/
private lemma integral_const_mul_complex {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℂ) (f : α → ℂ) :
    ∫ x, c * f x ∂μ = c * ∫ x, f x ∂μ := by
  simpa only [smul_eq_mul] using MeasureTheory.integral_smul c f

/-- Right complex scalar pull-out for Bochner integrals. -/
private lemma integral_mul_const_complex {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) (c : ℂ) :
    ∫ x, f x * c ∂μ = (∫ x, f x ∂μ) * c := by
  simpa only [mul_comm] using integral_const_mul_complex μ c f

/-- **Core Embedded Block-Pair `L²` Estimate for `O_j^{(0)}`:**
given an embedded union `Z_union = Zm ∪ Zm'` with injective lattice coordinates `(k₁, k₂) ∈ [-A_nat, A_nat] × [-B_nat, B_nat]`
and determinant identity `det2 z z' = Dval * -(k₁ z * k₂ z' - k₂ z * k₁ z')`, proves the squared
`L²` norm bound via Parseval + Dirichlet + 2D Gram + Fourier tail! -/
private lemma K0_uncoupled_block_pair_sq_le
    {Z_type : Type*} [DecidableEq Z_type]
    (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p)
    {M_ψ₀ D_maj C_μ C_hat ε_tail C_box G_div_Y C_tail_box : ℝ}
    (hY : 1 ≤ D.Y) (hDmaj : 1 ≤ D_maj) (hY_Dmaj : 2 * D_maj ≤ D.Y)
    (hCμ : 0 ≤ C_μ)
    (hCbox_ge1 : 1 ≤ C_box) (hGdiv_nn : 0 ≤ G_div_Y) (hCtail_nn : 0 ≤ C_tail_box)
    (hψ₀_bd : ∀ t, |D.ψ₀ t| ≤ M_ψ₀)
    (hμa_supp : ∀ a : BandChoice D,
      D.ψ₀ (((∏ i : Fin K, (a i).1 : ℕ) : ℝ) / D.Y) ≠ 0 →
      (∏ i : Fin K, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩) ≤ C_μ / D.Y)
    (ψ₁_hat : ℝ → ℂ) (hψ₁_int : Integrable ψ₁_hat volume)
    (hψ₁_fourier : ∀ t : ℝ, ((D.ψ₁ t : ℝ) : ℂ) = ∫ v : ℝ, ψ₁_hat v * eC (v * t))
    (hψ₁_main : ∫ v in {v : ℝ | |v| ≤ D_maj / 2}, ‖ψ₁_hat v‖ ≤ C_hat)
    (hψ₁_tail : ∫ v in {v : ℝ | D_maj / 2 < |v|}, ‖ψ₁_hat v‖ ≤ ε_tail)
    (S_minor : Set ℝ) (hS_meas : MeasurableSet S_minor) (hS_sub : S_minor ⊆ Set.Icc (0 : ℝ) 1)
    (hS_minor : ∀ φ ∈ S_minor, ∀ (d : ℕ) (c : ℤ), 1 ≤ d → (d : ℝ) ≤ D_maj →
      2 * D_maj / D.Y < |φ - (c : ℝ) / (d : ℝ)|)
    (hKarc_fourier : ∀ n : ℤ, ((D.K_arc n : ℝ) : ℂ) = ∫ φ in S_minor, eC (φ * (n : ℝ)))
    (Dval : ℕ) (hD_lo : D.d₀ ≤ (Dval : ℝ))
    (dir_fwd : Bool) (Zm Zm' : Finset Z_type)
    (A_nat B_nat : ℕ) (k₁ k₂ : Z_type → ℤ)
    (hk_inj : Set.InjOn (fun z => (k₁ z, k₂ z)) ((Zm ∪ Zm' : Finset Z_type) : Set Z_type))
    (hk₁ : ∀ z ∈ Zm ∪ Zm', k₁ z ∈ Finset.Icc (-(A_nat : ℤ)) (A_nat : ℤ))
    (hk₂ : ∀ z ∈ Zm ∪ Zm', k₂ z ∈ Finset.Icc (-(B_nat : ℤ)) (B_nat : ℤ))
    (hA_nat_le : (A_nat : ℝ) ≤ 6 * C_box * D.Y ^ ((4 : ℝ) / 5))
    (hB_nat_le : (B_nat : ℝ) ≤ 5 * C_box * D.Y ^ ((1 : ℝ) / 2))
    (hAB_nat_le : (A_nat : ℝ) * (B_nat : ℝ) ≤ 15 * C_box ^ 2 * D.Y)
    (h2A2B_le : (2 * (A_nat : ℝ) + 1) * (2 * (B_nat : ℝ) + 1) ≤ C_tail_box * D.Y)
    (hG_eq : G_div_Y = (480 * C_box ^ 2 + 2) * ((1 + Real.log D.Y) / D_maj) +
      (208 * C_box) * (D.Y ^ (-(1 : ℝ) / 5) * (1 + Real.log D.Y)))
    (w_in : Z_type → BandChoice D → ℂ) :
    let μa : BandChoice D → ℝ := fun a =>
      ∏ i : Fin K, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩
    let aval : BandChoice D → ℕ := fun a => ∏ i : Fin K, (a i).1
    let T_out : Z_type → BandChoice D → ℂ := fun z b =>
      ∑ z' ∈ Zm', ∑ a : BandChoice D,
        let t' : ℤ := (if dir_fwd then (1 : ℤ) else -1) * -(k₁ z * k₂ z' - k₂ z * k₁ z')
        let b0 : ℕ := if dir_fwd then aval b else aval a
        let a0 : ℕ := if dir_fwd then aval a else aval b
        (((D.d₀ / (Dval : ℝ)) * D.ψ₀ ((a0 : ℝ) / D.Y) * D.ψ₀ ((b0 : ℝ) / D.Y) *
          D.ψ₁ ((t' : ℝ) / D.Y) * D.K_arc (t' - (b0 : ℤ) + (a0 : ℤ)) * μa a : ℝ) : ℂ) * w_in z' a
    ∑ z ∈ Zm, ∑ b : BandChoice D, ‖T_out z b‖ ^ 2 * μa b ≤
      (C_μ * M_ψ₀ ^ 2 * (C_hat * G_div_Y + ε_tail * C_tail_box)) ^ 2 *
        ∑ z' ∈ Zm', ∑ a : BandChoice D, ‖w_in z' a‖ ^ 2 * μa a := by
  classical
  intro μa aval T_out
  have hY_pos : 0 < D.Y := lt_of_lt_of_le zero_lt_one hY
  have hDval_pos : (0 : ℝ) < (Dval : ℝ) := lt_of_lt_of_le D.hd₀_pos hD_lo
  have hμa_pos : ∀ a : BandChoice D, 0 < μa a := fun a => Finset.prod_pos (fun i _ => hν _)
  let Z_union : Finset Z_type := Zm ∪ Zm'
  let sgn : ℝ := if dir_fwd then 1 else -1
  let F_phi : ℝ → Z_type → ℂ := fun φ z =>
    if z ∈ Zm then
      ∑ b : BandChoice D, ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
        eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) * starRingEnd ℂ (T_out z b)
    else 0
  let G_phi : ℝ → Z_type → ℂ := fun φ z' =>
    if z' ∈ Zm' then
      ∑ a : BandChoice D, ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) *
        eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ)) * w_in z' a
    else 0
  set NT : ℝ := ∑ z ∈ Zm, ∑ b : BandChoice D, ‖T_out z b‖ ^ 2 * μa b
  set NW : ℝ := ∑ z' ∈ Zm', ∑ a : BandChoice D, ‖w_in z' a‖ ^ 2 * μa a
  have hNT_nn : 0 ≤ NT := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (le_of_lt (hμa_pos _))))
  have hNW_nn : 0 ≤ NW := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (le_of_lt (hμa_pos _))))
  -- Step A: Apply `K0_parseval_band_energy_le` to both `F_phi` and `G_phi`!
  have hParseval_F : ∫ φ in S_minor, (∑ z ∈ Z_union, ‖F_phi φ z‖ ^ 2) ≤ (C_μ / D.Y) * M_ψ₀ ^ 2 * NT := by
    have h := K0_parseval_band_energy_le D ν hν hY hCμ hψ₀_bd hμa_supp S_minor hS_sub
      Zm Z_union Finset.subset_union_left (!dir_fwd) (fun z b => starRingEnd ℂ (T_out z b))
    have hNT_conj : ∑ z ∈ Zm, ∑ b : BandChoice D, ‖starRingEnd ℂ (T_out z b)‖ ^ 2 * μa b = NT := by
      refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun b _ => by rw [RCLike.norm_conj]))
    change ∫ φ in S_minor, (∑ z ∈ Z_union, ‖F_phi φ z‖ ^ 2) ≤
      (C_μ / D.Y) * M_ψ₀ ^ 2 * (∑ z ∈ Zm, ∑ b : BandChoice D, ‖starRingEnd ℂ (T_out z b)‖ ^ 2 * μa b) at h
    rwa [hNT_conj] at h
  have hParseval_G : ∫ φ in S_minor, (∑ z' ∈ Z_union, ‖G_phi φ z'‖ ^ 2) ≤ (C_μ / D.Y) * M_ψ₀ ^ 2 * NW :=
    K0_parseval_band_energy_le D ν hν hY hCμ hψ₀_bd hμa_supp S_minor hS_sub
      Zm' Z_union Finset.subset_union_right dir_fwd w_in
  have hF_cont : ∀ z : Z_type, Continuous (fun φ : ℝ => F_phi φ z) := by
    intro z
    by_cases hz : z ∈ Zm
    · have heq : (fun φ : ℝ => F_phi φ z) = fun φ =>
          ∑ b : BandChoice D, ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
            eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) * starRingEnd ℂ (T_out z b) := by
        ext φ; dsimp only [F_phi]; rw [if_pos hz]
      rw [heq]
      refine continuous_finset_sum _ (fun b _ => (continuous_const.mul ?_).mul continuous_const)
      unfold eC
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)))
    · have heq : (fun φ : ℝ => F_phi φ z) = fun _ => 0 := by ext φ; dsimp only [F_phi]; rw [if_neg hz]
      rw [heq]; exact continuous_const
  have hG_cont : ∀ z' : Z_type, Continuous (fun φ : ℝ => G_phi φ z') := by
    intro z'
    by_cases hz' : z' ∈ Zm'
    · have heq : (fun φ : ℝ => G_phi φ z') = fun φ =>
          ∑ a : BandChoice D, ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) *
            eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ)) * w_in z' a := by
        ext φ; dsimp only [G_phi]; rw [if_pos hz']
      rw [heq]
      refine continuous_finset_sum _ (fun a _ => (continuous_const.mul ?_).mul continuous_const)
      unfold eC
      exact Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)))
    · have heq : (fun φ : ℝ => G_phi φ z') = fun _ => 0 := by ext φ; dsimp only [G_phi]; rw [if_neg hz']
      rw [heq]; exact continuous_const
  -- Step B: Exact Fourier representation `NT = (d₀ / Dval) * ∫ v, ψ₁_hat v * Q_v v`!
  let Q_v : ℝ → ℂ := fun v =>
    ∫ φ in S_minor,
      ∑ z ∈ Z_union, F_phi φ z *
        ∑ z' ∈ Z_union,
          eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
            G_phi φ z'
  have hinner_fourier : ((NT : ℝ) : ℂ) = ((D.d₀ / (Dval : ℝ) : ℝ) : ℂ) * ∫ v : ℝ, ψ₁_hat v * Q_v v := by
    have hlhs_quad : ((NT : ℝ) : ℂ) = ((D.d₀ / (Dval : ℝ) : ℝ) : ℂ) *
        ∑ z ∈ Zm, ∑ b : BandChoice D, ∑ z' ∈ Zm', ∑ a : BandChoice D,
          (starRingEnd ℂ (T_out z b) * ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
           ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) * w_in z' a) *
          ((D.ψ₁ ((((if dir_fwd then (1 : ℤ) else -1) * -(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ) / D.Y) : ℝ) : ℂ) *
          ((D.K_arc (((if dir_fwd then (1 : ℤ) else -1) * -(k₁ z * k₂ z' - k₂ z * k₁ z')) -
            ((if dir_fwd then aval b else aval a : ℕ) : ℤ) +
            ((if dir_fwd then aval a else aval b : ℕ) : ℤ)) : ℝ) : ℂ) := by
      dsimp only [NT]
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have hnorm_sq : ((‖T_out z b‖ ^ 2 * μa b : ℝ) : ℂ) =
          starRingEnd ℂ (T_out z b) * T_out z b * (μa b : ℂ) := by
        rw [Complex.ofReal_mul, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hnorm_sq]
      generalize starRingEnd ℂ (T_out z b) = cT
      dsimp only [T_out]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z' _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      cases dir_fwd <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_mul] <;> ring
    rw [hlhs_quad]; congr 1
    have hpair_rew : ∀ z b z' a,
        ((D.ψ₁ ((((if dir_fwd then (1 : ℤ) else -1) * -(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ) / D.Y) : ℝ) : ℂ) *
        ((D.K_arc (((if dir_fwd then (1 : ℤ) else -1) * -(k₁ z * k₂ z' - k₂ z * k₁ z')) -
          ((if dir_fwd then aval b else aval a : ℕ) : ℤ) +
          ((if dir_fwd then aval a else aval b : ℕ) : ℤ)) : ℝ) : ℂ) =
        ∫ v : ℝ, ψ₁_hat v * ∫ φ in S_minor,
          eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) *
          eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
          eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ)) := by
      intro z b z' a
      rw [hψ₁_fourier, hKarc_fourier, ← integral_mul_const_complex]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
      dsimp only
      rw [mul_assoc, ← integral_const_mul_complex]
      congr 1
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun φ => ?_))
      dsimp only
      rw [← eC_add, ← eC_add, ← eC_add]
      congr 1
      dsimp only [sgn]; cases dir_fwd <;> simp <;> ring
    have hint_v_term : ∀ z b z' a,
        Integrable (fun v : ℝ =>
          (starRingEnd ℂ (T_out z b) * ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
           ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) * w_in z' a) *
          (ψ₁_hat v * ∫ φ in S_minor,
            eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) *
            eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
            eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ)))) volume := by
      intro z b z' a
      set C_c : ℂ := starRingEnd ℂ (T_out z b) * ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
        ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) * w_in z' a
      have hvol : (volume S_minor).toReal ≤ 1 := by
        have hle : volume S_minor ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono hS_sub
        rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at hle
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
      have hmeas_int : Continuous (fun v : ℝ => ∫ φ in S_minor,
          eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) *
          eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
          eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ))) := by
        have hfac : (fun v : ℝ => ∫ φ in S_minor,
            eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) *
            eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
            eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ))) =
          fun v : ℝ => eC (sgn * (v / D.Y) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
            ∫ φ in S_minor,
              eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) *
              eC (sgn * φ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
              eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ)) := by
          ext v
          rw [← integral_const_mul_complex]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun φ => ?_))
          dsimp only
          have hsp : eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) =
              eC (sgn * (v / D.Y) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
              eC (sgn * φ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) := by
            rw [← eC_add]; congr 1; ring
          rw [hsp]; ring
        rw [hfac]
        exact (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_id.div_const _)).mul
            continuous_const)))).mul continuous_const
      refine Integrable.const_mul ?_ C_c
      refine Integrable.mono' (hψ₁_int.norm.const_mul 1)
        (hψ₁_int.aestronglyMeasurable.mul hmeas_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun v => ?_))
      rw [norm_mul, one_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      have hfin : volume S_minor < ⊤ :=
        lt_of_le_of_lt (measure_mono hS_sub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      calc
        ‖∫ φ in S_minor, _‖ ≤ (1 : ℝ) * (volume S_minor).toReal :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin (fun φ _ => by
            rw [norm_mul, norm_mul, norm_eC, norm_eC, norm_eC]; norm_num)
        _ ≤ 1 := by linarith
    have hrew : ∀ z b z' a,
        (starRingEnd ℂ (T_out z b) * ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
         ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) * w_in z' a) *
        ((D.ψ₁ ((((if dir_fwd then (1 : ℤ) else -1) * -(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ) / D.Y) : ℝ) : ℂ) *
        ((D.K_arc (((if dir_fwd then (1 : ℤ) else -1) * -(k₁ z * k₂ z' - k₂ z * k₁ z')) -
          ((if dir_fwd then aval b else aval a : ℕ) : ℤ) +
          ((if dir_fwd then aval a else aval b : ℕ) : ℤ)) : ℝ) : ℂ) =
        ∫ v : ℝ,
          (starRingEnd ℂ (T_out z b) * ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
           ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) * w_in z' a) *
          (ψ₁_hat v * ∫ φ in S_minor,
            eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) *
            eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
            eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ))) := by
      intro z b z' a; rw [mul_assoc, hpair_rew, ← integral_const_mul_complex]
    have h1 :
        ∑ z ∈ Zm, ∑ b : BandChoice D, ∑ z' ∈ Zm', ∑ a : BandChoice D,
          (starRingEnd ℂ (T_out z b) * ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
           ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) * w_in z' a) *
          ((D.ψ₁ ((((if dir_fwd then (1 : ℤ) else -1) * -(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ) / D.Y) : ℝ) : ℂ) *
          ((D.K_arc (((if dir_fwd then (1 : ℤ) else -1) * -(k₁ z * k₂ z' - k₂ z * k₁ z')) -
            ((if dir_fwd then aval b else aval a : ℕ) : ℤ) +
            ((if dir_fwd then aval a else aval b : ℕ) : ℤ)) : ℝ) : ℂ) =
        ∫ v : ℝ, ∑ z ∈ Zm, ∑ b : BandChoice D, ∑ z' ∈ Zm', ∑ a : BandChoice D,
          (starRingEnd ℂ (T_out z b) * ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
           ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) * w_in z' a) *
          (ψ₁_hat v * ∫ φ in S_minor,
            eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) *
            eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
            eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ))) := by
      rw [MeasureTheory.integral_finset_sum Zm (fun z _ =>
        MeasureTheory.integrable_finset_sum _ (fun b _ =>
          MeasureTheory.integrable_finset_sum Zm' (fun z' _ =>
            MeasureTheory.integrable_finset_sum _ (fun a _ => hint_v_term z b z' a))))]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [MeasureTheory.integral_finset_sum _ (fun b _ =>
        MeasureTheory.integrable_finset_sum Zm' (fun z' _ =>
          MeasureTheory.integrable_finset_sum _ (fun a _ => hint_v_term z b z' a)))]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [MeasureTheory.integral_finset_sum Zm' (fun z' _ =>
        MeasureTheory.integrable_finset_sum _ (fun a _ => hint_v_term z b z' a))]
      refine Finset.sum_congr rfl (fun z' _ => ?_)
      rw [MeasureTheory.integral_finset_sum _ (fun a _ => hint_v_term z b z' a)]
      exact Finset.sum_congr rfl (fun a _ => hrew z b z' a)
    rw [h1]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    have hint_phi : ∀ z b z' a,
        IntegrableOn (fun φ : ℝ =>
          (starRingEnd ℂ (T_out z b) * ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
           ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) * w_in z' a) *
          (eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) *
           eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
           eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ)))) S_minor volume := by
      intro z b z' a
      refine (Continuous.integrableOn_Icc ?_).mono_set hS_sub
      refine continuous_const.mul (Continuous.mul (Continuous.mul ?_ ?_) ?_) <;>
        · unfold eC; exact Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (by fun_prop)))
    have hpull : ∀ z b z' a,
        (starRingEnd ℂ (T_out z b) * ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
         ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) * w_in z' a) *
        (ψ₁_hat v * ∫ φ in S_minor,
          eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) *
          eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
          eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ))) =
        ψ₁_hat v * ∫ φ in S_minor,
          (starRingEnd ℂ (T_out z b) * ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
           ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) * w_in z' a) *
          (eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) *
           eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
           eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ))) := by
      intro z b z' a; rw [integral_const_mul_complex]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    have hfin : ∑ z ∈ Zm, ∑ b : BandChoice D, ∑ z' ∈ Zm', ∑ a : BandChoice D, ∫ φ in S_minor,
        (starRingEnd ℂ (T_out z b) * ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
         ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) * w_in z' a) *
        (eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) *
         eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
         eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ))) =
      ∫ φ in S_minor, ∑ z ∈ Zm, ∑ b : BandChoice D, ∑ z' ∈ Zm', ∑ a : BandChoice D,
        (starRingEnd ℂ (T_out z b) * ((D.ψ₀ ((aval b : ℝ) / D.Y) * μa b : ℝ) : ℂ) *
         ((D.ψ₀ ((aval a : ℝ) / D.Y) * μa a : ℝ) : ℂ) * w_in z' a) *
        (eC ((if !dir_fwd then (1 : ℝ) else -1) * φ * (aval b : ℝ)) *
         eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
         eC ((if dir_fwd then (1 : ℝ) else -1) * φ * (aval a : ℝ))) := by
      rw [MeasureTheory.integral_finset_sum Zm (fun z _ =>
        MeasureTheory.integrable_finset_sum _ (fun b _ =>
          MeasureTheory.integrable_finset_sum Zm' (fun z' _ =>
            MeasureTheory.integrable_finset_sum _ (fun a _ => hint_phi z b z' a))))]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [MeasureTheory.integral_finset_sum _ (fun b _ =>
        MeasureTheory.integrable_finset_sum Zm' (fun z' _ =>
          MeasureTheory.integrable_finset_sum _ (fun a _ => hint_phi z b z' a)))]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [MeasureTheory.integral_finset_sum Zm' (fun z' _ =>
        MeasureTheory.integrable_finset_sum _ (fun a _ => hint_phi z b z' a))]
      refine Finset.sum_congr rfl (fun z' _ => ?_)
      rw [MeasureTheory.integral_finset_sum _ (fun a _ => hint_phi z b z' a)]
    rw [hfin]
    dsimp only [Q_v]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun φ => ?_))
    dsimp only
    symm
    rw [← Finset.sum_subset Finset.subset_union_left
      (fun z _ hnz => by dsimp only [F_phi]; rw [if_neg hnz, zero_mul])]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    dsimp only [F_phi]; rw [if_pos hz]
    rw [← Finset.sum_subset Finset.subset_union_right
      (fun z' _ hnz' => by dsimp only [G_phi]; rw [if_neg hnz', mul_zero])]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z' hz' => ?_)
    dsimp only [G_phi]; rw [if_pos hz', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  -- Step C: Bound `‖Q_v v‖` on `|v| ≤ D_maj / 2` and `|v| > D_maj / 2`!
  have hQv_bound : ∀ (v M_det : ℝ), 0 ≤ M_det →
      (∀ φ ∈ S_minor,
        ∑ z ∈ Z_union, ‖∑ z' ∈ Z_union,
          eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z'‖ ^ 2 ≤
        M_det ^ 2 * ∑ z' ∈ Z_union, ‖G_phi φ z'‖ ^ 2) →
      ‖Q_v v‖ ≤ M_det * ((C_μ / D.Y) * M_ψ₀ ^ 2 * Real.sqrt NT * Real.sqrt NW) := by
    intro v M_det hM_nn hdet_bd
    let A_fun : ℝ → ℝ := fun φ => Real.sqrt (∑ z ∈ Z_union, ‖F_phi φ z‖ ^ 2)
    let B_fun : ℝ → ℝ := fun φ => Real.sqrt (∑ z' ∈ Z_union, ‖G_phi φ z'‖ ^ 2)
    have hA_cont : Continuous A_fun :=
      Real.continuous_sqrt.comp (continuous_finset_sum _ (fun z _ =>
        (continuous_norm.comp (hF_cont z)).pow 2))
    have hB_cont : Continuous B_fun :=
      Real.continuous_sqrt.comp (continuous_finset_sum _ (fun z' _ =>
        (continuous_norm.comp (hG_cont z')).pow 2))
    have hAB_int : IntegrableOn (fun φ => A_fun φ * B_fun φ) S_minor volume :=
      (hA_cont.mul hB_cont).integrableOn_Icc.mono_set hS_sub
    have hA2_int : IntegrableOn (fun φ => (A_fun φ) ^ 2) S_minor volume :=
      (hA_cont.pow 2).integrableOn_Icc.mono_set hS_sub
    have hB2_int : IntegrableOn (fun φ => (B_fun φ) ^ 2) S_minor volume :=
      (hB_cont.pow 2).integrableOn_Icc.mono_set hS_sub
    have hpt_le : ∀ φ ∈ S_minor,
        ‖∑ z ∈ Z_union, F_phi φ z * ∑ z' ∈ Z_union,
          eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z'‖ ≤
        M_det * (A_fun φ * B_fun φ) := by
      intro φ hφ
      have h1 : ‖∑ z ∈ Z_union, F_phi φ z * ∑ z' ∈ Z_union,
            eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z'‖ ≤
          ∑ z ∈ Z_union, ‖F_phi φ z‖ * ‖∑ z' ∈ Z_union,
            eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z'‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun z _ => by rw [norm_mul]))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Z_union (fun z => ‖F_phi φ z‖)
        (fun z => ‖∑ z' ∈ Z_union, eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z'‖)
      have hsq : ‖∑ z ∈ Z_union, F_phi φ z * ∑ z' ∈ Z_union,
            eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z'‖ ^ 2 ≤
          (M_det * (A_fun φ * B_fun φ)) ^ 2 := by
        calc
          _ ≤ (∑ z ∈ Z_union, ‖F_phi φ z‖ ^ 2) *
              (∑ z ∈ Z_union, ‖∑ z' ∈ Z_union,
                eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z'‖ ^ 2) :=
            (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
          _ ≤ (∑ z ∈ Z_union, ‖F_phi φ z‖ ^ 2) * (M_det ^ 2 * ∑ z' ∈ Z_union, ‖G_phi φ z'‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hdet_bd φ hφ) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          _ = (M_det * (A_fun φ * B_fun φ)) ^ 2 := by
            dsimp only [A_fun, B_fun]
            rw [mul_pow, mul_pow,
              Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
              Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
            ring
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
    have hint_Q : IntegrableOn (fun φ =>
        ‖∑ z ∈ Z_union, F_phi φ z * ∑ z' ∈ Z_union,
          eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z'‖)
        S_minor volume := by
      refine (Continuous.integrableOn_Icc ?_).mono_set hS_sub
      refine continuous_norm.comp (continuous_finset_sum _ (fun z _ => ?_))
      refine Continuous.mul (hF_cont z) (continuous_finset_sum _ (fun z' _ => ?_))
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (by fun_prop)))).mul (hG_cont z')
    have hA2_eq : ∀ φ, (A_fun φ) ^ 2 = ∑ z ∈ Z_union, ‖F_phi φ z‖ ^ 2 :=
      fun φ => Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hB2_eq : ∀ φ, (B_fun φ) ^ 2 = ∑ z' ∈ Z_union, ‖G_phi φ z'‖ ^ 2 :=
      fun φ => Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hCS_int := integral_mul_le_sqrt_mul_sqrt hAB_int hA2_int hB2_int
    simp_rw [hA2_eq, hB2_eq] at hCS_int
    calc
      ‖Q_v v‖ ≤ ∫ φ in S_minor, ‖∑ z ∈ Z_union, F_phi φ z * ∑ z' ∈ Z_union,
            eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z'‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ φ in S_minor, M_det * (A_fun φ * B_fun φ) :=
          MeasureTheory.setIntegral_mono_on hint_Q (hAB_int.const_mul M_det) hS_meas hpt_le
      _ = M_det * ∫ φ in S_minor, A_fun φ * B_fun φ := MeasureTheory.integral_const_mul _ _
      _ ≤ M_det * (Real.sqrt (∫ φ in S_minor, ∑ z ∈ Z_union, ‖F_phi φ z‖ ^ 2) *
            Real.sqrt (∫ φ in S_minor, ∑ z' ∈ Z_union, ‖G_phi φ z'‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS_int hM_nn
      _ ≤ M_det * (Real.sqrt ((C_μ / D.Y) * M_ψ₀ ^ 2 * NT) *
            Real.sqrt ((C_μ / D.Y) * M_ψ₀ ^ 2 * NW)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_sqrt hParseval_F) (Real.sqrt_le_sqrt hParseval_G)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hM_nn
      _ = M_det * ((C_μ / D.Y) * M_ψ₀ ^ 2 * Real.sqrt NT * Real.sqrt NW) := by
          have hconst_nn : 0 ≤ (C_μ / D.Y) * M_ψ₀ ^ 2 := by positivity
          rw [Real.sqrt_mul hconst_nn NT, Real.sqrt_mul hconst_nn NW]
          have hsq_c : Real.sqrt ((C_μ / D.Y) * M_ψ₀ ^ 2) * Real.sqrt ((C_μ / D.Y) * M_ψ₀ ^ 2) =
              (C_μ / D.Y) * M_ψ₀ ^ 2 := Real.mul_self_sqrt hconst_nn
          congr 1
          calc
            Real.sqrt ((C_μ / D.Y) * M_ψ₀ ^ 2) * Real.sqrt NT *
                (Real.sqrt ((C_μ / D.Y) * M_ψ₀ ^ 2) * Real.sqrt NW)
                = (Real.sqrt ((C_μ / D.Y) * M_ψ₀ ^ 2) * Real.sqrt ((C_μ / D.Y) * M_ψ₀ ^ 2)) *
                    Real.sqrt NT * Real.sqrt NW := by ring
            _ = (C_μ / D.Y) * M_ψ₀ ^ 2 * Real.sqrt NT * Real.sqrt NW := by rw [hsq_c]
  have hQv_main : ∀ v : ℝ, |v| ≤ D_maj / 2 →
      ‖Q_v v‖ ≤ C_μ * M_ψ₀ ^ 2 * G_div_Y * (Real.sqrt NT * Real.sqrt NW) := by
    intro v hv
    have h1 := hQv_bound v (G_div_Y * D.Y) (mul_nonneg hGdiv_nn (le_of_lt hY_pos)) (fun φ hφ => ?_)
    · have hYne : D.Y ≠ 0 := ne_of_gt hY_pos
      have hsimp : (G_div_Y * D.Y) * ((C_μ / D.Y) * M_ψ₀ ^ 2 * Real.sqrt NT * Real.sqrt NW) =
          C_μ * M_ψ₀ ^ 2 * G_div_Y * (Real.sqrt NT * Real.sqrt NW) := by
        field_simp [hYne]
      rwa [hsimp] at h1
    · obtain ⟨d, c, hd_gt, hd_leQ, hcop, _, happrox_sq⟩ :=
        dirichlet_minor_arc_denom_gt hDmaj hY_Dmaj hv (hS_minor φ hφ)
      have hd1 : 1 ≤ d := by
        have : (1 : ℝ) < (d : ℝ) := lt_of_le_of_lt hDmaj hd_gt
        exact_mod_cast le_of_lt this
      have hd_le_YD : (d : ℝ) ≤ D.Y / D_maj := by
        have hfl_nn : 0 ≤ ⌊D.Y / D_maj⌋ := Int.floor_nonneg.mpr (by positivity)
        have hQ_le : (⌊D.Y / D_maj⌋.toNat : ℝ) ≤ D.Y / D_maj := by
          have hcast : (⌊D.Y / D_maj⌋.toNat : ℝ) = (⌊D.Y / D_maj⌋ : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hfl_nn
          rw [hcast]; exact Int.floor_le _
        exact (Nat.cast_le.mpr hd_leQ).trans hQ_le
      have hcop_s : Nat.Coprime ((if dir_fwd then c else -c)).natAbs d := by
        cases dir_fwd <;> simpa [Int.natAbs_neg] using hcop
      have happrox_s : |sgn * (φ + v / D.Y) - ((if dir_fwd then c else -c : ℤ) : ℝ) / (d : ℝ)| ≤
          1 / ((d : ℝ) ^ 2) := by
        dsimp only [sgn]
        cases dir_fwd
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg]
          have : -1 * (φ + v / D.Y) - -(c : ℝ) / (d : ℝ) = -((φ + v / D.Y) - (c : ℝ) / (d : ℝ)) := by ring
          rw [this, abs_neg]; exact happrox_sq
        · simpa using happrox_sq
      have hdet := (det_phase_embedded_block_norm_le Z_union A_nat B_nat k₁ k₂ hk_inj hk₁ hk₂
        (sgn * (φ + v / D.Y)) (G_phi φ)).1 hd1 hcop_s happrox_s
      have hG_le : ((4 * (A_nat : ℝ) / (d : ℝ) + 2) *
          (4 * (2 * (B_nat : ℝ) + 1) + (d : ℝ) * (1 + Real.log (d : ℝ)))) ≤ G_div_Y * D.Y := by
        have h := gram_bound_div_Y_le hY hCbox_ge1 hDmaj hd_gt hd_le_YD hA_nat_le hB_nat_le hAB_nat_le
        rw [← hG_eq] at h
        exact (div_le_iff₀ hY_pos).mp h
      have hG_nn_loc : 0 ≤ (4 * (A_nat : ℝ) / (d : ℝ) + 2) *
          (4 * (2 * (B_nat : ℝ) + 1) + (d : ℝ) * (1 + Real.log (d : ℝ))) := by
        have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hd1)
        positivity
      exact hdet.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hG_nn_loc hG_le 2) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hQv_tail : ∀ v : ℝ,
      ‖Q_v v‖ ≤ C_μ * M_ψ₀ ^ 2 * C_tail_box * (Real.sqrt NT * Real.sqrt NW) := by
    intro v
    have h1 := hQv_bound v (C_tail_box * D.Y) (mul_nonneg hCtail_nn (le_of_lt hY_pos)) (fun φ _ => ?_)
    · have hYne : D.Y ≠ 0 := ne_of_gt hY_pos
      have hsimp : (C_tail_box * D.Y) * ((C_μ / D.Y) * M_ψ₀ ^ 2 * Real.sqrt NT * Real.sqrt NW) =
          C_μ * M_ψ₀ ^ 2 * C_tail_box * (Real.sqrt NT * Real.sqrt NW) := by
        field_simp [hYne]
      rwa [hsimp] at h1
    · have hcrude := (det_phase_embedded_block_norm_le Z_union A_nat B_nat k₁ k₂ hk_inj hk₁ hk₂
        (sgn * (φ + v / D.Y)) (G_phi φ)).2
      exact hcrude.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) h2A2B_le 2) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  -- Step D: Integrate `‖ψ₁_hat v * Q_v v‖` over `|v| ≤ D_maj / 2` and `|v| > D_maj / 2`!
  let S_main : Set ℝ := {v : ℝ | |v| ≤ D_maj / 2}
  let S_tail : Set ℝ := {v : ℝ | D_maj / 2 < |v|}
  have hSmain_meas : MeasurableSet S_main :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hStail_eq : S_tail = S_mainᶜ := by ext v; simp [S_main, S_tail]
  have hQv_cont : Continuous Q_v := by
    have hrew : Q_v = fun v : ℝ =>
        ∑ z ∈ Z_union, ∑ z' ∈ Z_union,
          eC (sgn * (v / D.Y) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
          ∫ φ in S_minor, F_phi φ z *
            eC (sgn * φ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z' := by
      ext v
      dsimp only [Q_v]
      have hint_zz' : ∀ z z',
          IntegrableOn (fun φ : ℝ => F_phi φ z *
            (eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z'))
            S_minor volume := by
        intro z z'
        refine (Continuous.integrableOn_Icc ?_).mono_set hS_sub
        exact (hF_cont z).mul ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (by fun_prop)))).mul (hG_cont z'))
      have h1 : (∫ φ in S_minor, ∑ z ∈ Z_union, F_phi φ z * ∑ z' ∈ Z_union,
            eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z') =
          ∑ z ∈ Z_union, ∑ z' ∈ Z_union, ∫ φ in S_minor, F_phi φ z *
            (eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z') := by
        have hmul_in : ∀ φ : ℝ,
            (∑ z ∈ Z_union, F_phi φ z * ∑ z' ∈ Z_union,
              eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z') =
            ∑ z ∈ Z_union, ∑ z' ∈ Z_union, F_phi φ z *
              (eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) * G_phi φ z') :=
          fun φ => Finset.sum_congr rfl (fun z _ => Finset.mul_sum _ _ _)
        simp_rw [hmul_in]
        rw [MeasureTheory.integral_finset_sum Z_union (fun z _ =>
          MeasureTheory.integrable_finset_sum Z_union (fun z' _ => hint_zz' z z'))]
        exact Finset.sum_congr rfl (fun z _ =>
          MeasureTheory.integral_finset_sum Z_union (fun z' _ => hint_zz' z z'))
      rw [h1]
      refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun z' _ => ?_))
      rw [← integral_const_mul_complex]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun φ => ?_))
      dsimp only
      have hsp : eC ((sgn * (φ + v / D.Y)) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) =
          eC (sgn * (v / D.Y) * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) *
          eC (sgn * φ * ((-(k₁ z * k₂ z' - k₂ z * k₁ z') : ℤ) : ℝ)) := by
        rw [← eC_add]; congr 1; ring
      rw [hsp]; ring
    rw [hrew]
    exact continuous_finset_sum _ (fun z _ => continuous_finset_sum _ (fun z' _ =>
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (by fun_prop)))).mul continuous_const))
  have hint_psiQ : Integrable (fun v : ℝ => ‖ψ₁_hat v * Q_v v‖) volume := by
    refine Integrable.mono' (hψ₁_int.norm.const_mul (C_μ * M_ψ₀ ^ 2 * C_tail_box * (Real.sqrt NT * Real.sqrt NW)))
      (hψ₁_int.aestronglyMeasurable.mul hQv_cont.aestronglyMeasurable).norm
      (Filter.Eventually.of_forall (fun v => ?_))
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
    have hq := mul_le_mul_of_nonneg_left (hQv_tail v) (norm_nonneg (ψ₁_hat v))
    linarith
  let Bm_norm : ℝ := C_μ * M_ψ₀ ^ 2 * (C_hat * G_div_Y + ε_tail * C_tail_box)
  have hNT_le : NT ≤ Bm_norm * (Real.sqrt NT * Real.sqrt NW) := by
    have hd0_le : D.d₀ / (Dval : ℝ) ≤ 1 := (div_le_one hDval_pos).mpr hD_lo
    have hNT_norm : NT = ‖((NT : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hNT_nn]
    conv_lhs =>
      rw [hNT_norm, hinner_fourier, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (le_of_lt D.hd₀_pos) (le_of_lt hDval_pos))]
    have hint_bd : ‖∫ v : ℝ, ψ₁_hat v * Q_v v‖ ≤ Bm_norm * (Real.sqrt NT * Real.sqrt NW) := by
      calc
        ‖∫ v : ℝ, ψ₁_hat v * Q_v v‖
            ≤ ∫ v : ℝ, ‖ψ₁_hat v * Q_v v‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ = (∫ v in S_main, ‖ψ₁_hat v * Q_v v‖) + (∫ v in S_mainᶜ, ‖ψ₁_hat v * Q_v v‖) :=
              (MeasureTheory.integral_add_compl hSmain_meas hint_psiQ).symm
        _ ≤ (∫ v in S_main, ‖ψ₁_hat v‖ * (C_μ * M_ψ₀ ^ 2 * G_div_Y * (Real.sqrt NT * Real.sqrt NW))) +
            (∫ v in S_tail, ‖ψ₁_hat v‖ * (C_μ * M_ψ₀ ^ 2 * C_tail_box * (Real.sqrt NT * Real.sqrt NW))) := by
              rw [← hStail_eq]
              refine add_le_add ?_ ?_
              · refine MeasureTheory.setIntegral_mono_on hint_psiQ.integrableOn
                  (hψ₁_int.norm.integrableOn.mul_const _) hSmain_meas (fun v hv => ?_)
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hQv_main v hv) (norm_nonneg _)
              · refine MeasureTheory.setIntegral_mono_on hint_psiQ.integrableOn
                  (hψ₁_int.norm.integrableOn.mul_const _) (hStail_eq ▸ hSmain_meas.compl) (fun v _ => ?_)
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hQv_tail v) (norm_nonneg _)
        _ = (∫ v in S_main, ‖ψ₁_hat v‖) * (C_μ * M_ψ₀ ^ 2 * G_div_Y * (Real.sqrt NT * Real.sqrt NW)) +
            (∫ v in S_tail, ‖ψ₁_hat v‖) * (C_μ * M_ψ₀ ^ 2 * C_tail_box * (Real.sqrt NT * Real.sqrt NW)) := by
              rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
        _ ≤ C_hat * (C_μ * M_ψ₀ ^ 2 * G_div_Y * (Real.sqrt NT * Real.sqrt NW)) +
            ε_tail * (C_μ * M_ψ₀ ^ 2 * C_tail_box * (Real.sqrt NT * Real.sqrt NW)) :=
              add_le_add (mul_le_mul_of_nonneg_right hψ₁_main (by positivity))
                (mul_le_mul_of_nonneg_right hψ₁_tail (by positivity))
        _ = Bm_norm * (Real.sqrt NT * Real.sqrt NW) := by dsimp [Bm_norm]; ring
    calc
      D.d₀ / (Dval : ℝ) * ‖∫ v : ℝ, ψ₁_hat v * Q_v v‖
          ≤ 1 * (Bm_norm * (Real.sqrt NT * Real.sqrt NW)) :=
            mul_le_mul hd0_le hint_bd (norm_nonneg _) zero_le_one
      _ = Bm_norm * (Real.sqrt NT * Real.sqrt NW) := one_mul _
  by_cases hNT0 : NT = 0
  · rw [hNT0]; exact mul_nonneg (sq_nonneg _) hNW_nn
  · have hNT_pos : 0 < NT := lt_of_le_of_ne hNT_nn (Ne.symm hNT0)
    have hs_pos : 0 < Real.sqrt NT := Real.sqrt_pos.mpr hNT_pos
    have hsqT : Real.sqrt NT * Real.sqrt NT = NT := Real.mul_self_sqrt hNT_nn
    have hroot_le : Real.sqrt NT ≤ Bm_norm * Real.sqrt NW :=
      le_of_mul_le_mul_left (by linarith [hsqT, hNT_le]) hs_pos
    have hsq_le := pow_le_pow_left₀ (le_of_lt hs_pos) hroot_le 2
    rw [Real.sq_sqrt hNT_nn, mul_pow, Real.sq_sqrt hNW_nn] at hsq_le
    exact hsq_le

/--- Helper for Minkowski integer-ceil box dimensions. -/
private lemma minkowski_ceil_bounds {Y C_box lam : ℝ}
    (hY : 1 ≤ Y) (hCbox_ge16 : 16 ≤ C_box) (hlam_lo : Y ^ (-(4 : ℝ) / 5) ≤ lam)
    (hAB_eq : 5 * C_box / lam * (2 * C_box * Y * lam) = 10 * C_box ^ 2 * Y)
    (hA_lo : (5 / 2) * C_box * Y ^ ((1 : ℝ) / 2) ≤ 5 * C_box / lam)
    (hA_hi : 5 * C_box / lam ≤ 5 * C_box * Y ^ ((4 : ℝ) / 5))
    (hB_lo : 2 * C_box * Y ^ ((1 : ℝ) / 5) ≤ 2 * C_box * Y * lam)
    (hB_hi : 2 * C_box * Y * lam ≤ 4 * C_box * Y ^ ((1 : ℝ) / 2)) :
    let A_nat : ℕ := Nat.ceil (5 * C_box / lam)
    let B_nat : ℕ := Nat.ceil (2 * C_box * Y * lam)
    (A_nat : ℝ) ≤ 6 * C_box * Y ^ ((4 : ℝ) / 5) ∧
    (B_nat : ℝ) ≤ 5 * C_box * Y ^ ((1 : ℝ) / 2) ∧
    (A_nat : ℝ) * (B_nat : ℝ) ≤ 15 * C_box ^ 2 * Y ∧
    (2 * (A_nat : ℝ) + 1) * (2 * (B_nat : ℝ) + 1) ≤ (135 * C_box ^ 2) * Y := by
  intro A_nat B_nat
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hlam_pos : 0 < lam := lt_of_lt_of_le (Real.rpow_pos_of_pos hY_pos _) hlam_lo
  have hCbox_ge1 : 1 ≤ C_box := by linarith
  have hY12_ge1 : 1 ≤ Y ^ ((1 : ℝ) / 2) := Real.one_le_rpow hY (by norm_num)
  have hY15_ge1 : 1 ≤ Y ^ ((1 : ℝ) / 5) := Real.one_le_rpow hY (by norm_num)
  have hY45_ge1 : 1 ≤ Y ^ ((4 : ℝ) / 5) := Real.one_le_rpow hY (by norm_num)
  set A_real : ℝ := 5 * C_box / lam
  set B_real : ℝ := 2 * C_box * Y * lam
  have hA_ge5 : 5 ≤ A_real := by
    have hm1 : (16 : ℝ) ≤ C_box * Y ^ ((1 : ℝ) / 2) := by
      have := mul_le_mul hCbox_ge16 hY12_ge1 zero_le_one (by linarith); linarith
    linarith [hA_lo]
  have hB_ge4 : 4 ≤ B_real := by
    have hm1 : (16 : ℝ) ≤ C_box * Y ^ ((1 : ℝ) / 5) := by
      have := mul_le_mul hCbox_ge16 hY15_ge1 zero_le_one (by linarith); linarith
    linarith [hB_lo]
  have hA_nat_le : (A_nat : ℝ) ≤ 6 * C_box * Y ^ ((4 : ℝ) / 5) := by
    have h1 : (A_nat : ℝ) ≤ A_real + 1 := le_of_lt (Nat.ceil_lt_add_one (by linarith))
    have h2 : (1 : ℝ) ≤ C_box * Y ^ ((4 : ℝ) / 5) := by
      have := mul_le_mul hCbox_ge1 hY45_ge1 zero_le_one (by linarith); linarith
    linarith [hA_hi]
  have hB_nat_le : (B_nat : ℝ) ≤ 5 * C_box * Y ^ ((1 : ℝ) / 2) := by
    have h1 : (B_nat : ℝ) ≤ B_real + 1 := le_of_lt (Nat.ceil_lt_add_one (by linarith))
    have h2 : (1 : ℝ) ≤ C_box * Y ^ ((1 : ℝ) / 2) := by
      have := mul_le_mul hCbox_ge1 hY12_ge1 zero_le_one (by linarith); linarith
    linarith [hB_hi]
  have hAB_nat_le : (A_nat : ℝ) * (B_nat : ℝ) ≤ 15 * C_box ^ 2 * Y := by
    have h1 : (A_nat : ℝ) ≤ (6 / 5) * A_real := by
      have := Nat.ceil_lt_add_one (show 0 ≤ A_real by linarith); linarith
    have h2 : (B_nat : ℝ) ≤ (5 / 4) * B_real := by
      have := Nat.ceil_lt_add_one (show 0 ≤ B_real by linarith); linarith
    have hmul : (A_nat : ℝ) * (B_nat : ℝ) ≤ ((6 / 5) * A_real) * ((5 / 4) * B_real) :=
      mul_le_mul h1 h2 (Nat.cast_nonneg _) (by linarith)
    have heq : ((6 / 5) * A_real) * ((5 / 4) * B_real) = (3 / 2) * (A_real * B_real) := by ring
    rw [heq, hAB_eq] at hmul; linarith
  have h2A2B_le : (2 * (A_nat : ℝ) + 1) * (2 * (B_nat : ℝ) + 1) ≤ (135 * C_box ^ 2) * Y := by
    have hA_ge1' : 1 ≤ (A_nat : ℝ) := (by linarith : (1 : ℝ) ≤ A_real).trans (Nat.le_ceil A_real)
    have hB_ge1' : 1 ≤ (B_nat : ℝ) := (by linarith : (1 : ℝ) ≤ B_real).trans (Nat.le_ceil B_real)
    have h3 : (2 * (A_nat : ℝ) + 1) * (2 * (B_nat : ℝ) + 1) ≤ (3 * (A_nat : ℝ)) * (3 * (B_nat : ℝ)) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h4 : (3 * (A_nat : ℝ)) * (3 * (B_nat : ℝ)) = 9 * ((A_nat : ℝ) * (B_nat : ℝ)) := by ring
    linarith
  exact ⟨hA_nat_le, hB_nat_le, hAB_nat_le, h2A2B_le⟩

/-- Helper: if `det2 z₀ w₀ = 1`, `Dval ∣ det2 z₀ z`, `|det2 z₀ z| ≤ C_box * Dval * Y`, and
`0 < tau' r' z / tau' r' z₀ ≤ C_box`, then `(det2 z₀ z / Dval, det2 z w₀)` lies in the
Minkowski box `boxNorm (latVec Y (Dval * tau'_ratio z₀ w₀ r') ·) ≤ C_box`. -/
lemma latVec_in_minkowski_box {Y C_box r' : ℝ} {Dval : ℕ}
    (hY_pos : 0 < Y) (hDval_pos : (0 : ℝ) < (Dval : ℝ))
    {z₀ w₀ z : ℤ × ℤ} (hdet1 : det2 z₀ w₀ = 1) (hdvd : (Dval : ℤ) ∣ det2 z₀ z)
    (ht0_pos : 0 < tau' r' z₀)
    (hdet_bd : |((det2 z₀ z : ℤ) : ℝ)| ≤ C_box * (Dval : ℝ) * Y)
    (hrat_pos : 0 < tau' r' z / tau' r' z₀) (hrat_le : tau' r' z / tau' r' z₀ ≤ C_box) :
    boxNorm (latVec Y ((Dval : ℝ) * tau'_ratio z₀ w₀ r') (det2 z₀ z / (Dval : ℤ), det2 z w₀)) ≤ C_box := by
  have hmul := Int.mul_ediv_cancel' hdvd
  have hcast : ((det2 z₀ z : ℤ) : ℝ) = (Dval : ℝ) * ((det2 z₀ z / (Dval : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hmul.symm
  have hcoord1 : |((det2 z₀ z / (Dval : ℤ) : ℤ) : ℝ) / Y| ≤ C_box := by
    rw [hcast, abs_mul, abs_of_pos hDval_pos] at hdet_bd
    rw [abs_div, abs_of_pos hY_pos, div_le_iff₀ hY_pos]
    exact le_of_mul_le_mul_left (by linarith) hDval_pos
  have hcoord2 : |((det2 z w₀ : ℤ) : ℝ) +
      ((det2 z₀ z / (Dval : ℤ) : ℤ) : ℝ) * ((Dval : ℝ) * tau'_ratio z₀ w₀ r')| ≤ C_box := by
    have hcr := cramer_decomp_of_det_one hdet1 z
    have htau_id : tau' r' z =
        ((det2 z₀ z : ℤ) : ℝ) * tau' r' w₀ + ((det2 z w₀ : ℤ) : ℝ) * tau' r' z₀ := by
      unfold tau'
      have h1 : (z.1 : ℝ) = ((det2 z₀ z : ℤ) : ℝ) * (w₀.1 : ℝ) + ((det2 z w₀ : ℤ) : ℝ) * (z₀.1 : ℝ) := by
        exact_mod_cast hcr.1
      have h2 : (z.2 : ℝ) = ((det2 z₀ z : ℤ) : ℝ) * (w₀.2 : ℝ) + ((det2 z w₀ : ℤ) : ℝ) * (z₀.2 : ℝ) := by
        exact_mod_cast hcr.2
      rw [h1, h2]; ring
    have hdiv_id : ((det2 z w₀ : ℤ) : ℝ) +
        ((det2 z₀ z / (Dval : ℤ) : ℤ) : ℝ) * ((Dval : ℝ) * tau'_ratio z₀ w₀ r') =
        tau' r' z / tau' r' z₀ := by
      have htz0_ne : tau' r' z₀ ≠ 0 := ne_of_gt ht0_pos
      unfold tau'_ratio
      rw [htau_id, hcast]
      field_simp [htz0_ne]
      ring
    rw [hdiv_id, abs_of_pos hrat_pos]
    exact hrat_le
  exact max_le hcoord1 hcoord2

/-- Helper: given any finite set `Z_union` with injective `val : Z_type → ℤ × ℤ` satisfying the
Minkowski box representation around unimodular `(z₀, w₀)` with unimodular `B`, extracts opaque
integer coordinate maps `k₁, k₂ : Z_type → ℤ` that are injective, lie in `[-⌈A⌉₊, ⌈A⌉₊] × [-⌈B⌉₊, ⌈B⌉₊]`,
and preserve the determinant `det2 (val z) (val z') = Dval * -(k₁ z * k₂ z' - k₂ z * k₁ z')`. -/
private lemma minkowski_embed_finset {Z_type : Type*} [DecidableEq Z_type]
    (Z_union : Finset Z_type) (val : Z_type → ℤ × ℤ)
    (hval_inj : Set.InjOn val (Z_union : Set Z_type))
    {z₀ w₀ : ℤ × ℤ} (hdet1 : det2 z₀ w₀ = 1)
    (B : Matrix (Fin 2) (Fin 2) ℤ) (hB_det : B.det = 1)
    (Dval : ℕ) (A_real B_real : ℝ)
    (hrep : ∀ z ∈ Z_union,
      ((Dval : ℤ) ∣ det2 z₀ (val z)) ∧
      ∃ k₁ k₂ : ℤ,
        det2 z₀ (val z) / (Dval : ℤ) = B 0 0 * k₁ + B 0 1 * k₂ ∧
        det2 (val z) w₀ = B 1 0 * k₁ + B 1 1 * k₂ ∧
        |(k₁ : ℝ)| ≤ A_real ∧ |(k₂ : ℝ)| ≤ B_real) :
    ∃ (k₁ k₂ : Z_type → ℤ),
      Set.InjOn (fun z => (k₁ z, k₂ z)) (Z_union : Set Z_type) ∧
      (∀ z ∈ Z_union, k₁ z ∈ Finset.Icc (-(Nat.ceil A_real : ℤ)) (Nat.ceil A_real : ℤ)) ∧
      (∀ z ∈ Z_union, k₂ z ∈ Finset.Icc (-(Nat.ceil B_real : ℤ)) (Nat.ceil B_real : ℤ)) ∧
      (∀ z ∈ Z_union, ∀ z' ∈ Z_union,
        det2 (val z) (val z') = (Dval : ℤ) * -(k₁ z * k₂ z' - k₂ z * k₁ z')) := by
  classical
  let k₁ : Z_type → ℤ := fun z => if hz : z ∈ Z_union then (hrep z hz).2.choose else 0
  let k₂ : Z_type → ℤ := fun z => if hz : z ∈ Z_union then (hrep z hz).2.choose_spec.choose else 0
  have hspec : ∀ z (hz : z ∈ Z_union),
      det2 z₀ (val z) / (Dval : ℤ) = B 0 0 * k₁ z + B 0 1 * k₂ z ∧
      det2 (val z) w₀ = B 1 0 * k₁ z + B 1 1 * k₂ z ∧
      |(k₁ z : ℝ)| ≤ A_real ∧ |(k₂ z : ℝ)| ≤ B_real := by
    intro z hz
    have h1 : k₁ z = (hrep z hz).2.choose := dif_pos hz
    have h2 : k₂ z = (hrep z hz).2.choose_spec.choose := dif_pos hz
    rw [h1, h2]
    exact (hrep z hz).2.choose_spec.choose_spec
  refine ⟨k₁, k₂, ?_, ?_, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    have hk1 : k₁ z₁ = k₁ z₂ := congrArg Prod.fst heq
    have hk2 : k₂ z₁ = k₂ z₂ := congrArg Prod.snd heq
    have hs1 := hspec z₁ hz₁
    have hs2 := hspec z₂ hz₂
    have hℓ : det2 z₀ (val z₁) / (Dval : ℤ) = det2 z₀ (val z₂) / (Dval : ℤ) := by
      rw [hs1.1, hs2.1, hk1, hk2]
    have hh : det2 (val z₁) w₀ = det2 (val z₂) w₀ := by
      rw [hs1.2.1, hs2.2.1, hk1, hk2]
    have hd : det2 z₀ (val z₁) = det2 z₀ (val z₂) := by
      rw [← Int.mul_ediv_cancel' (hrep z₁ hz₁).1, ← Int.mul_ediv_cancel' (hrep z₂ hz₂).1, hℓ]
    have hc1 := cramer_decomp_of_det_one hdet1 (val z₁)
    have hc2 := cramer_decomp_of_det_one hdet1 (val z₂)
    exact hval_inj hz₁ hz₂ (Prod.ext (by rw [hc1.1, hc2.1, hd, hh]) (by rw [hc1.2, hc2.2, hd, hh]))
  · intro z hz
    rw [Finset.mem_Icc]
    have h1 : |(k₁ z : ℝ)| ≤ (Nat.ceil A_real : ℝ) := (hspec z hz).2.2.1.trans (Nat.le_ceil A_real)
    have h2 : |k₁ z| ≤ (Nat.ceil A_real : ℤ) := by exact_mod_cast h1
    exact abs_le.mp h2
  · intro z hz
    rw [Finset.mem_Icc]
    have h1 : |(k₂ z : ℝ)| ≤ (Nat.ceil B_real : ℝ) := (hspec z hz).2.2.2.trans (Nat.le_ceil B_real)
    have h2 : |k₂ z| ≤ (Nat.ceil B_real : ℤ) := by exact_mod_cast h1
    exact abs_le.mp h2
  · intro z hz z' hz'
    exact det2_eq_neg_D_mul_det_coords hdet1 B hB_det (Dval : ℤ)
      (val z) (val z') _ _ _ _ (k₁ z) (k₂ z) (k₁ z') (k₂ z')
      (Int.mul_ediv_cancel' (hrep z hz).1).symm rfl
      (Int.mul_ediv_cancel' (hrep z' hz').1).symm rfl
      ⟨(hspec z hz).1, (hspec z hz).2.1⟩
      ⟨(hspec z' hz').1, (hspec z' hz').2.1⟩

/-- **Adjacent Slope-Block Pair `L²` Bound for `O_j^{(0)}`:**
abstracts a single adjacent block pair `(Zm, Zm')` inside a fixed projective-line fiber into a clean
generic `Z_type` (eliminating nested subtype projections), builds the Minkowski embedding around
`z₀ ∈ Zm`, and invokes `K0_uncoupled_block_pair_sq_le`. -/
private lemma K0_uncoupled_adj_blocks_sq_le
    {Z_type : Type*} [DecidableEq Z_type]
    (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p)
    {r' R_ψ₁ M_ψ₀ D_maj C_μ C_hat ε_tail : ℝ}
    (hY : 1 ≤ D.Y) (hRψ₁ : 1 ≤ R_ψ₁) (hDmaj : 1 ≤ D_maj) (hY_Dmaj : 2 * D_maj ≤ D.Y)
    (hCμ : 0 ≤ C_μ)
    (hψ₀_bd : ∀ t, |D.ψ₀ t| ≤ M_ψ₀)
    (hμa_supp : ∀ a : BandChoice D,
      D.ψ₀ (((∏ i : Fin K, (a i).1 : ℕ) : ℝ) / D.Y) ≠ 0 →
      (∏ i : Fin K, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩) ≤ C_μ / D.Y)
    (ψ₁_hat : ℝ → ℂ) (hψ₁_int : Integrable ψ₁_hat volume)
    (hψ₁_fourier : ∀ t : ℝ, ((D.ψ₁ t : ℝ) : ℂ) = ∫ v : ℝ, ψ₁_hat v * eC (v * t))
    (hψ₁_main : ∫ v in {v : ℝ | |v| ≤ D_maj / 2}, ‖ψ₁_hat v‖ ≤ C_hat)
    (hψ₁_tail : ∫ v in {v : ℝ | D_maj / 2 < |v|}, ‖ψ₁_hat v‖ ≤ ε_tail)
    (S_minor : Set ℝ) (hS_meas : MeasurableSet S_minor) (hS_sub : S_minor ⊆ Set.Icc (0 : ℝ) 1)
    (hS_minor : ∀ φ ∈ S_minor, ∀ (d : ℕ) (c : ℤ), 1 ≤ d → (d : ℝ) ≤ D_maj →
      2 * D_maj / D.Y < |φ - (c : ℝ) / (d : ℝ)|)
    (hKarc_fourier : ∀ n : ℤ, ((D.K_arc n : ℝ) : ℂ) = ∫ φ in S_minor, eC (φ * (n : ℝ)))
    (Dval : ℕ) (hD_lo : D.d₀ ≤ (Dval : ℝ)) (dir_fwd : Bool)
    (val : Z_type → ℤ × ℤ) (w_of : Z_type → ℤ × ℤ)
    (Zm Zm' : Finset Z_type)
    (hval_inj : Set.InjOn val ((Zm ∪ Zm' : Finset Z_type) : Set Z_type))
    (hdet1 : ∀ z ∈ Zm ∪ Zm', det2 (val z) (w_of z) = 1)
    (htau_bd : ∀ z ∈ Zm ∪ Zm', (1 : ℝ) / 16 ≤ tau' r' (val z) ∧ tau' r' (val z) ≤ 16)
    (htau_rat : ∀ z₁ ∈ Zm ∪ Zm', ∀ z₂ ∈ Zm ∪ Zm',
      (1 : ℝ) / 16 ≤ tau' r' (val z₂) / tau' r' (val z₁) ∧ tau' r' (val z₂) / tau' r' (val z₁) ≤ 16)
    (h426 : ∀ z ∈ Zm, ∀ ℓ : ℤ, 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
      D.Y ^ (-(4 : ℝ) / 5) ≤ distZ ((ℓ : ℝ) * ((Dval : ℝ) * tau'_ratio (val z) (w_of z) r')))
    (hdvd_pair : ∀ z₁ ∈ Zm ∪ Zm', ∀ z₂ ∈ Zm ∪ Zm', (Dval : ℤ) ∣ det2 (val z₁) (val z₂))
    (hslope_diff : ∀ z₁ ∈ Zm, ∀ z₂ ∈ Zm ∪ Zm',
      |((val z₂).2 : ℝ) / tau' r' (val z₂) - ((val z₁).2 : ℝ) / tau' r' (val z₁)| ≤
        2 * (256 * R_ψ₁ * (Dval : ℝ) * D.Y))
    (w_in : Z_type → BandChoice D → ℂ) :
    let C_box : ℝ := 512 * 256 * R_ψ₁
    let G_div_Y : ℝ := (480 * C_box ^ 2 + 2) * ((1 + Real.log D.Y) / D_maj) +
      (208 * C_box) * (D.Y ^ (-(1 : ℝ) / 5) * (1 + Real.log D.Y))
    let μa : BandChoice D → ℝ := fun a =>
      ∏ i : Fin K, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩
    let aval : BandChoice D → ℕ := fun a => ∏ i : Fin K, (a i).1
    ∑ z ∈ Zm, ∑ b : BandChoice D,
      ‖∑ z' ∈ Zm', ∑ a : BandChoice D,
        let detv : ℤ := if dir_fwd then det2 (val z) (val z') else det2 (val z') (val z)
        let t' : ℤ := detv / (Dval : ℤ)
        let b0 : ℕ := if dir_fwd then aval b else aval a
        let a0 : ℕ := if dir_fwd then aval a else aval b
        (((D.d₀ / (Dval : ℝ)) * D.ψ₀ ((a0 : ℝ) / D.Y) * D.ψ₀ ((b0 : ℝ) / D.Y) *
          D.ψ₁ ((t' : ℝ) / D.Y) * D.K_arc (t' - (b0 : ℤ) + (a0 : ℤ)) * μa a : ℝ) : ℂ) *
        w_in z' a‖ ^ 2 * μa b ≤
      (C_μ * M_ψ₀ ^ 2 * (C_hat * G_div_Y + ε_tail * (150 * C_box ^ 2))) ^ 2 *
        ∑ z' ∈ Zm', ∑ a : BandChoice D, ‖w_in z' a‖ ^ 2 * μa a := by
  classical
  intro C_box G_div_Y μa aval
  have hY_pos : 0 < D.Y := lt_of_lt_of_le zero_lt_one hY
  have hDval_pos : (0 : ℝ) < (Dval : ℝ) := lt_of_lt_of_le D.hd₀_pos hD_lo
  have hDval_ne : (Dval : ℤ) ≠ 0 := by
    have : 0 < Dval := by exact_mod_cast hDval_pos
    exact Int.natCast_ne_zero.mpr (ne_of_gt this)
  have hCbox_ge16 : 16 ≤ C_box := by dsimp [C_box]; linarith
  have hCbox_ge1 : 1 ≤ C_box := by linarith
  have hGdiv_nn : 0 ≤ G_div_Y := by
    have hlog_nn : 0 ≤ Real.log D.Y := Real.log_nonneg hY
    dsimp only [G_div_Y]; positivity
  by_cases hne : Zm.Nonempty
  · rcases hne with ⟨z₀, hz₀⟩
    have hz₀_u : z₀ ∈ Zm ∪ Zm' := Finset.mem_union_left _ hz₀
    let α₀ : ℝ := (Dval : ℝ) * tau'_ratio (val z₀) (w_of z₀) r'
    obtain ⟨lam, B, hlam_lo, _, hB_det, hbox⟩ := minkowski_2d_lattice_box hY α₀ (h426 z₀ hz₀)
    rcases hbox (C_box := C_box) (by linarith) with ⟨hAB_eq, hA_lo, hA_hi, hB_lo, hB_hi, hcoords⟩
    obtain ⟨hA_nat_le, hB_nat_le, hAB_nat_le, h2A2B_le⟩ :=
      minkowski_ceil_bounds hY hCbox_ge16 hlam_lo hAB_eq hA_lo hA_hi hB_lo hB_hi
    let A_real : ℝ := 5 * C_box / lam
    let B_real : ℝ := 2 * C_box * D.Y * lam
    have hrep : ∀ z ∈ Zm ∪ Zm', ((Dval : ℤ) ∣ det2 (val z₀) (val z)) ∧
        ∃ k₁ k₂ : ℤ,
          det2 (val z₀) (val z) / (Dval : ℤ) = B 0 0 * k₁ + B 0 1 * k₂ ∧
          det2 (val z) (w_of z₀) = B 1 0 * k₁ + B 1 1 * k₂ ∧
          |(k₁ : ℝ)| ≤ A_real ∧ |(k₂ : ℝ)| ≤ B_real := by
      intro z hz
      have hdvd := hdvd_pair z₀ hz₀_u z hz
      refine ⟨hdvd, hcoords (det2 (val z₀) (val z) / (Dval : ℤ), det2 (val z) (w_of z₀)) ?_⟩
      have ht0 := htau_bd z₀ hz₀_u
      have htz := htau_bd z hz
      have ht0_pos : 0 < tau' r' (val z₀) := by linarith [ht0.1]
      have htz_pos : 0 < tau' r' (val z) := by linarith [htz.1]
      have hdet_bd : |((det2 (val z₀) (val z) : ℤ) : ℝ)| ≤ C_box * (Dval : ℝ) * D.Y := by
        have hsd := slope_diff_eq_det_div r' (val z₀) (val z) (ne_of_gt ht0_pos) (ne_of_gt htz_pos)
        have heq_det : ((det2 (val z₀) (val z) : ℤ) : ℝ) =
            (((val z).2 : ℝ) / tau' r' (val z) - ((val z₀).2 : ℝ) / tau' r' (val z₀)) *
              (tau' r' (val z₀) * tau' r' (val z)) := by
          rw [hsd, div_mul_cancel₀ _ (ne_of_gt (mul_pos ht0_pos htz_pos))]
        rw [heq_det, abs_mul, abs_of_pos (mul_pos ht0_pos htz_pos)]
        have h256 : tau' r' (val z₀) * tau' r' (val z) ≤ 256 := by
          have hm := mul_le_mul ht0.2 htz.2 (le_of_lt htz_pos) (by norm_num)
          linarith
        calc
          |((val z).2 : ℝ) / tau' r' (val z) - ((val z₀).2 : ℝ) / tau' r' (val z₀)| *
              (tau' r' (val z₀) * tau' r' (val z))
              ≤ (2 * (256 * R_ψ₁ * (Dval : ℝ) * D.Y)) * 256 :=
                mul_le_mul (hslope_diff z₀ hz₀ z hz) h256 (le_of_lt (mul_pos ht0_pos htz_pos)) (by positivity)
          _ = C_box * (Dval : ℝ) * D.Y := by dsimp [C_box]; ring
      have hrat := htau_rat z₀ hz₀_u z hz
      exact latVec_in_minkowski_box hY_pos hDval_pos (hdet1 z₀ hz₀_u) hdvd ht0_pos hdet_bd
        (by linarith [hrat.1]) (le_trans hrat.2 hCbox_ge16)
    obtain ⟨k₁, k₂, hk_inj, hk₁, hk₂, hdet_coord⟩ :=
      minkowski_embed_finset (Zm ∪ Zm') val hval_inj (hdet1 z₀ hz₀_u) B hB_det Dval A_real B_real hrep
    have hmatch : ∀ z ∈ Zm, ∀ z' ∈ Zm',
        ((if dir_fwd then det2 (val z) (val z') else det2 (val z') (val z)) / (Dval : ℤ)) =
          (if dir_fwd then (1 : ℤ) else -1) * -(k₁ z * k₂ z' - k₂ z * k₁ z') := by
      intro z hz z' hz'
      have h1 := hdet_coord z (Finset.mem_union_left _ hz) z' (Finset.mem_union_right _ hz')
      cases dir_fwd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h2 : det2 (val z') (val z) = (Dval : ℤ) * (k₁ z * k₂ z' - k₂ z * k₁ z') := by
          have : det2 (val z') (val z) = -det2 (val z) (val z') := by unfold det2; ring
          rw [this, h1]; ring
        rw [h2, Int.mul_ediv_cancel_left _ hDval_ne]; ring
      · simp only [↓reduceIte, one_mul]
        rw [h1, Int.mul_ediv_cancel_left _ hDval_ne]
    have hcongr :
        ∑ z ∈ Zm, ∑ b : BandChoice D,
          ‖∑ z' ∈ Zm', ∑ a : BandChoice D,
            let detv : ℤ := if dir_fwd then det2 (val z) (val z') else det2 (val z') (val z)
            let t' : ℤ := detv / (Dval : ℤ)
            let b0 : ℕ := if dir_fwd then aval b else aval a
            let a0 : ℕ := if dir_fwd then aval a else aval b
            (((D.d₀ / (Dval : ℝ)) * D.ψ₀ ((a0 : ℝ) / D.Y) * D.ψ₀ ((b0 : ℝ) / D.Y) *
              D.ψ₁ ((t' : ℝ) / D.Y) * D.K_arc (t' - (b0 : ℤ) + (a0 : ℤ)) * μa a : ℝ) : ℂ) *
            w_in z' a‖ ^ 2 * μa b =
        ∑ z ∈ Zm, ∑ b : BandChoice D,
          ‖∑ z' ∈ Zm', ∑ a : BandChoice D,
            let t' : ℤ := (if dir_fwd then (1 : ℤ) else -1) * -(k₁ z * k₂ z' - k₂ z * k₁ z')
            let b0 : ℕ := if dir_fwd then aval b else aval a
            let a0 : ℕ := if dir_fwd then aval a else aval b
            (((D.d₀ / (Dval : ℝ)) * D.ψ₀ ((a0 : ℝ) / D.Y) * D.ψ₀ ((b0 : ℝ) / D.Y) *
              D.ψ₁ ((t' : ℝ) / D.Y) * D.K_arc (t' - (b0 : ℤ) + (a0 : ℤ)) * μa a : ℝ) : ℂ) *
            w_in z' a‖ ^ 2 * μa b := by
      refine Finset.sum_congr rfl (fun z hz => Finset.sum_congr rfl (fun b _ => ?_))
      refine congrArg (fun c => ‖c‖ ^ 2 * μa b) ?_
      refine Finset.sum_congr rfl (fun z' hz' => Finset.sum_congr rfl (fun a _ => ?_))
      dsimp only
      rw [hmatch z hz z' hz']
    rw [hcongr]
    exact K0_uncoupled_block_pair_sq_le D ν hν hY hDmaj hY_Dmaj hCμ
      hCbox_ge1 hGdiv_nn (by positivity) hψ₀_bd hμa_supp ψ₁_hat hψ₁_int
      hψ₁_fourier hψ₁_main hψ₁_tail S_minor hS_meas hS_sub hS_minor hKarc_fourier Dval hD_lo
      dir_fwd Zm Zm' (Nat.ceil A_real) (Nat.ceil B_real) k₁ k₂ hk_inj hk₁ hk₂
      hA_nat_le hB_nat_le hAB_nat_le
      (h2A2B_le.trans (by
        have hnn : 0 ≤ C_box ^ 2 * D.Y := by positivity
        linarith)) rfl w_in
  · have hemp : Zm = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (le_of_lt (Finset.prod_pos (fun _ _ => hν _))))))

/-- **Uncoupled `O_j^{(0)}` Main-Term Operator Norm on a Fixed Prefix `pref` (`paper/main.tex` line 656):**
combines:
1. Projective-line fiber block-diagonality (`wNorm_block_diag_partition_le`),
2. Tridiagonal slope-block reduction (`wNorm_tridiag_le`, factor `3`),
3. 2D Minkowski lattice-box embedding (`GoodStateAndLatticeBox.minkowski_2d_lattice_box`),
4. Minor-arc Dirichlet approximation (`ReturnMomentOperatorBounds.dirichlet_minor_arc_denom_gt`) +
   2D determinant-phase Gram bound (`det_phase_embedded_block_norm_le`, `gram_bound_div_Y_le`),
5. Unique prime factorization (`prod_a_vec_injective`) + exact `[0, 1]` Parseval (`parseval_trig_poly_Icc`),
to bound the uncoupled `O_j^{(0)}` operator norm cleanly! -/
theorem K0_uncoupled_prefix_norm_le
    (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p)
    {p3 : ℝ × ℝ × ℝ} (hp3 : p3 ∈ box3)
    {R_ψ₁ M_ψ₀ D_maj C_μ C_hat ε_tail : ℝ}
    (hY : 1 ≤ D.Y) (hRψ₁ : 1 ≤ R_ψ₁) (hDmaj : 1 ≤ D_maj)
    (hY_Dmaj : 2 * D_maj ≤ D.Y) (hCμ : 0 ≤ C_μ) (hChat : 0 ≤ C_hat) (hεtail : 0 ≤ ε_tail)
    -- Smooth cutoff `ψ₀` bound & `μ(a) ≤ C_μ / Y` on `supp ψ₀`
    (hψ₀_bd : ∀ t, |D.ψ₀ t| ≤ M_ψ₀)
    (hμa_supp : ∀ a : (∀ i : Fin K, {q : ℕ // q ∈ D.P_band i}),
      D.ψ₀ (((∏ i : Fin K, (a i).1 : ℕ) : ℝ) / D.Y) ≠ 0 →
      (∏ i : Fin K, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩) ≤ C_μ / D.Y)
    -- Support and Fourier integral representation of `ψ₁`
    (hψ₁_supp : ∀ t : ℝ, R_ψ₁ < |t| → D.ψ₁ t = 0)
    (ψ₁_hat : ℝ → ℂ) (hψ₁_int : Integrable ψ₁_hat volume)
    (hψ₁_fourier : ∀ t : ℝ, ((D.ψ₁ t : ℝ) : ℂ) = ∫ v : ℝ, ψ₁_hat v * eC (v * t))
    (hψ₁_main : ∫ v in {v : ℝ | |v| ≤ D_maj / 2}, ‖ψ₁_hat v‖ ≤ C_hat)
    (hψ₁_tail : ∫ v in {v : ℝ | D_maj / 2 < |v|}, ‖ψ₁_hat v‖ ≤ ε_tail)
    -- Minor-arc integral representation of `D.K_arc`
    (S_minor : Set ℝ) (hS_meas : MeasurableSet S_minor) (hS_sub : S_minor ⊆ Set.Icc (0 : ℝ) 1)
    (hS_minor : ∀ φ ∈ S_minor, ∀ (d : ℕ) (c : ℤ), 1 ≤ d → (d : ℝ) ≤ D_maj →
      2 * D_maj / D.Y < |φ - (c : ℝ) / (d : ℝ)|)
    (hKarc_fourier : ∀ n : ℤ, ((D.K_arc n : ℝ) : ℂ) = ∫ φ in S_minor, eC (φ * (n : ℝ)))
    -- Fixed prefix `pref` with `d₀ ≤ Dval < 2 d₀` and `z`-set `Z_good` satisfying `refPositionOK` + `(4.26)`
    (pref : PrimePrefix D) (hD_lo : D.d₀ ≤ (D_of_prefix D pref : ℝ))
    (Z_good : Finset {z : ℤ × ℤ // z ∈ D.Z_box})
    (hZ_pos : ∀ z ∈ Z_good, refPositionOK (D.N : ℝ) D.U D.V z.1 p3)
    (hZ_426 : ∀ z ∈ Z_good, ∀ ℓ : ℤ, 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
      D.Y ^ (-(4 : ℝ) / 5) ≤ distZ ((ℓ : ℝ) * ((D_of_prefix D pref : ℝ) * tau'_ratio z.1 (D.w_comp z.1) p3.2.2)))
    (dir_fwd : Bool)
    (g : {z // z ∈ Z_good} × BandChoice D → ℂ) :
    let Dval : ℕ := D_of_prefix D pref
    let C_box : ℝ := 512 * 256 * R_ψ₁
    let μa : BandChoice D → ℝ := fun a => ∏ i : Fin K, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩
    let μ_prod : {z // z ∈ Z_good} × BandChoice D → ℝ := fun x => μa x.2
    let aval : BandChoice D → ℕ := fun a => ∏ i : Fin K, (a i).1
    let M_unc : ({z // z ∈ Z_good} × BandChoice D) → ({z // z ∈ Z_good} × BandChoice D) → ℂ := fun x y =>
      let detv : ℤ := if dir_fwd then det2 x.1.1.1 y.1.1.1 else det2 y.1.1.1 x.1.1.1
      let t' : ℤ := detv / (Dval : ℤ)
      let b0 : ℕ := if dir_fwd then aval x.2 else aval y.2
      let a0 : ℕ := if dir_fwd then aval y.2 else aval x.2
      if (Dval : ℤ) ∣ detv then
        (((D.d₀ / (Dval : ℝ)) * D.ψ₀ ((a0 : ℝ) / D.Y) * D.ψ₀ ((b0 : ℝ) / D.Y) *
          D.ψ₁ ((t' : ℝ) / D.Y) * D.K_arc (t' - (b0 : ℤ) + (a0 : ℤ)) * μa y.2 : ℝ) : ℂ)
      else 0
    let G_div_Y : ℝ := (480 * C_box ^ 2 + 2) * ((1 + Real.log D.Y) / D_maj) +
      (208 * C_box) * (D.Y ^ (-(1 : ℝ) / 5) * (1 + Real.log D.Y))
    let C_tail_box : ℝ := 150 * C_box ^ 2
    wNorm μ_prod (kernelOp M_unc g) ≤
      (3 * C_μ * M_ψ₀ ^ 2 * (C_hat * G_div_Y + ε_tail * C_tail_box)) * wNorm μ_prod g := by
  classical
  intro Dval C_box μa μ_prod aval M_unc G_div_Y C_tail_box
  let A_vec := BandChoice D
  have hY_pos : 0 < D.Y := lt_of_lt_of_le zero_lt_one hY
  have hDval_pos : (0 : ℝ) < (Dval : ℝ) := lt_of_lt_of_le D.hd₀_pos hD_lo
  have hDval_nat_pos : 0 < Dval := by
    by_contra h0; have : Dval = 0 := by omega
    rw [this, Nat.cast_zero] at hDval_pos; linarith
  have hCbox_ge1 : 1 ≤ C_box := by dsimp [C_box]; linarith
  have hCbox_ge16 : 16 ≤ C_box := by dsimp [C_box]; linarith
  have hμa_pos : ∀ a : A_vec, 0 < μa a := fun a => Finset.prod_pos (fun i _ => hν _)
  have hμ_nn : ∀ x : {z // z ∈ Z_good} × A_vec, 0 ≤ μ_prod x := fun x => le_of_lt (hμa_pos x.2)
  have hGdiv_nn : 0 ≤ G_div_Y := by
    dsimp only [G_div_Y]
    have hlog_nn : 0 ≤ Real.log D.Y := Real.log_nonneg hY
    have hD_pos : 0 < D_maj := lt_of_lt_of_le zero_lt_one hDmaj
    have hY5_nn : 0 ≤ D.Y ^ (-(1 : ℝ) / 5) := Real.rpow_nonneg (le_of_lt hY_pos) _
    positivity
  have hB_blk_nn : 0 ≤ C_μ * M_ψ₀ ^ 2 * (C_hat * G_div_Y + ε_tail * C_tail_box) := by
    dsimp [C_tail_box]; positivity
  -- Step 1: Projective-line fiber partition `π_line`
  haveI : ∀ p : Fin K × Fin J, NeZero (pref.1 p.1 p.2).1 :=
    fun p => ⟨(D.hP_prime p.1 _ (pref.1 p.1 p.2).2).ne_zero⟩
  let π_line : ({z // z ∈ Z_good} × A_vec) → (∀ p : Fin K × Fin J, Option (ZMod (pref.1 p.1 p.2).1)) :=
    fun x p => projLineOf (pref.1 p.1 p.2).1 x.1.1.1
  -- Step 2: Slope block index `π_blk : ({z // z ∈ Z_good} × A_vec) → ℤ`
  let W_blk : ℝ := 256 * R_ψ₁ * (Dval : ℝ) * D.Y
  have hW_pos : 0 < W_blk := by dsimp [W_blk]; positivity
  let slopeOf : ℤ × ℤ → ℝ := fun z => (z.2 : ℝ) / tau' p3.2.2 z
  let blkOf : ℤ × ℤ → ℤ := fun z => ⌊slopeOf z / W_blk⌋
  -- Coordinate bounds for every `z ∈ Z_good`: `1/16 ≤ tau' p3.2.2 z.1 ≤ 16`
  have htau_bd : ∀ z ∈ Z_good, 1 / 16 ≤ tau' p3.2.2 z.1 ∧ tau' p3.2.2 z.1 ≤ 16 := by
    intro z hz
    have hok := hZ_pos z hz
    have hN_pos : (0 : ℝ) < (D.N : ℝ) := Nat.cast_pos.mpr D.hN_pos
    exact (cG_N_coord_bounds hN_pos D.hU_pos D.hV_pos
      ⟨by nlinarith [hp3.1.1, D.hU_pos], by nlinarith [hp3.1.2, D.hU_pos]⟩
      ⟨by nlinarith [hp3.2.1.1, D.hV_pos], by nlinarith [hp3.2.1.2, D.hV_pos]⟩
      ⟨hp3.2.2.1, le_of_lt hp3.2.2.2⟩ hok.1 hok.2).1
  have htau_ratio_bd : ∀ z ∈ Z_good, ∀ z' ∈ Z_good,
      1 / 16 ≤ tau' p3.2.2 z'.1 / tau' p3.2.2 z.1 ∧ tau' p3.2.2 z'.1 / tau' p3.2.2 z.1 ≤ 16 := by
    intro z hz z' hz'
    have hok1 := (hZ_pos z hz).1
    have hok2 := (hZ_pos z' hz').1
    have hU : 0 < D.U := D.hU_pos
    have hs : 0 < p3.1 := by linarith [hp3.1.1]
    have ht1 : 1 ≤ p3.1 * tau' p3.2.2 z.1 ∧ p3.1 * tau' p3.2.2 z.1 ≤ 16 :=
      ⟨by nlinarith [hok1.1], by nlinarith [hok1.2]⟩
    have ht2 : 1 ≤ p3.1 * tau' p3.2.2 z'.1 ∧ p3.1 * tau' p3.2.2 z'.1 ≤ 16 :=
      ⟨by nlinarith [hok2.1], by nlinarith [hok2.2]⟩
    have ht1_pos : 0 < tau' p3.2.2 z.1 := by linarith [(htau_bd z hz).1]
    have heq : tau' p3.2.2 z'.1 / tau' p3.2.2 z.1 = (p3.1 * tau' p3.2.2 z'.1) / (p3.1 * tau' p3.2.2 z.1) := by
      field_simp [ne_of_gt hs, ne_of_gt ht1_pos]
    rw [heq]
    constructor
    · rw [le_div_iff₀ (by linarith : 0 < p3.1 * tau' p3.2.2 z.1)]; linarith
    · rw [div_le_iff₀ (by linarith : 0 < p3.1 * tau' p3.2.2 z.1)]; linarith
  -- Apply projective-line fiber block-diagonality first!
  have h3B_nn : 0 ≤ 3 * (C_μ * M_ψ₀ ^ 2 * (C_hat * G_div_Y + ε_tail * C_tail_box)) :=
    mul_nonneg (by norm_num) hB_blk_nn
  have hblock_main := wNorm_block_diag_partition_le (μ := μ_prod) π_line M_unc
    (B := 3 * (C_μ * M_ψ₀ ^ 2 * (C_hat * G_div_Y + ε_tail * C_tail_box))) h3B_nn ?_ ?_ g
  · simpa [mul_assoc] using hblock_main
  · -- Off-diagonal projective line fibers vanish!
    intro x y hne
    dsimp only [M_unc]
    cases dir_fwd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hdvd
      · exfalso
        apply hne
        funext p
        have hdvd' : ((Dval : ℕ) : ℤ) ∣ det2 x.1.1.1 y.1.1.1 := by
          have : det2 x.1.1.1 y.1.1.1 = -det2 y.1.1.1 x.1.1.1 := by unfold det2; ring
          rw [this]; exact dvd_neg.mpr hdvd
        have hall := (prefix_projLine_eq_iff_dvd D pref (D.hZ_prim _ x.1.1.2) (D.hZ_prim _ y.1.1.2)).mpr hdvd'
        exact hall p.1 p.2
      · rfl
    · simp only [↓reduceIte]
      split_ifs with hdvd
      · exfalso
        apply hne
        funext p
        have hall := (prefix_projLine_eq_iff_dvd D pref (D.hZ_prim _ x.1.1.2) (D.hZ_prim _ y.1.1.2)).mpr hdvd
        exact hall p.1 p.2
      · rfl
  · -- Fix a projective-line fiber `ℓ_fib`; apply tridiagonal slope-block reduction inside it!
    intro ℓ_fib u
    -- Restrict to `Z_fib := Z_good.filter (fun z => ∀ p, projLineOf (pref.1 p.1 p.2).1 z.1 = ℓ_fib p)`
    let Z_fib : Finset {z // z ∈ Z_good} :=
      Finset.univ.filter (fun z => (fun p : Fin K × Fin J => projLineOf (pref.1 p.1 p.2).1 z.1.1) = ℓ_fib)
    -- Notice `Finset.univ.filter (fun x => π_line x = ℓ_fib)` is bijectively `{z // z ∈ Z_fib} × A_vec`!
    let M_fib : ({z // z ∈ Z_fib} × A_vec) → ({z // z ∈ Z_fib} × A_vec) → ℂ :=
      fun x y => M_unc (x.1.1, x.2) (y.1.1, y.2)
    let μ_fib : ({z // z ∈ Z_fib} × A_vec) → ℝ := fun x => μa x.2
    let u_fib : ({z // z ∈ Z_fib} × A_vec) → ℂ := fun x => u (x.1.1, x.2)
    have hμ_fib_nn : ∀ x, 0 ≤ μ_fib x := fun x => le_of_lt (hμa_pos x.2)
    -- Apply `wNorm_tridiag_le` to `M_fib` with `π x := blkOf x.1.1.1.1`!
    have htri_fib := wNorm_tridiag_le hμ_fib_nn (fun x => blkOf x.1.1.1.1) M_fib hB_blk_nn ?_ ?_ u_fib
    · -- Convert `wNormSq` back to filtered sums on `{z // z ∈ Z_good} × A_vec`
      have hsq := pow_le_pow_left₀ (wNorm_nonneg _ _) htri_fib 2
      rw [mul_pow, wNorm, wNorm, Real.sq_sqrt (wNormSq_nonneg hμ_fib_nn _),
        Real.sq_sqrt (wNormSq_nonneg hμ_fib_nn _)] at hsq
      -- Identify LHS and RHS sums via bijection `({z // z ∈ Z_fib} × A_vec) ↔ filter (π_line = ℓ_fib)`
      have hlhs_eq :
          ∑ x ∈ Finset.univ.filter (fun x : {z // z ∈ Z_good} × A_vec => π_line x = ℓ_fib),
            ‖∑ y ∈ Finset.univ.filter (fun y : {z // z ∈ Z_good} × A_vec => π_line y = ℓ_fib),
              M_unc x y * u y‖ ^ 2 * μ_prod x =
          wNormSq μ_fib (kernelOp M_fib u_fib) := by
        unfold wNormSq kernelOp
        symm
        refine Finset.sum_bij (fun x _ => (x.1.1, x.2)) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.1.2).2⟩
        · intro ⟨⟨z₁, hz₁⟩, a₁⟩ _ ⟨⟨z₂, hz₂⟩, a₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Subtype.ext h.1) h.2
        · intro x hx
          exact ⟨(⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩, x.2),
            Finset.mem_univ _, rfl⟩
        · intro x _
          refine congrArg (fun c => ‖c‖ ^ 2 * μ_fib x) ?_
          refine Finset.sum_bij (fun y _ => (y.1.1, y.2)) ?_ ?_ ?_ ?_
          · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp y.1.2).2⟩
          · intro ⟨⟨z₁, hz₁⟩, a₁⟩ _ ⟨⟨z₂, hz₂⟩, a₂⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext (Subtype.ext h.1) h.2
          · intro y hy
            exact ⟨(⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩⟩, y.2),
              Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
      have hrhs_eq :
          ∑ y ∈ Finset.univ.filter (fun y : {z // z ∈ Z_good} × A_vec => π_line y = ℓ_fib),
            ‖u y‖ ^ 2 * μ_prod y =
          wNormSq μ_fib u_fib := by
        unfold wNormSq
        symm
        refine Finset.sum_bij (fun y _ => (y.1.1, y.2)) ?_ ?_ ?_ ?_
        · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp y.1.2).2⟩
        · intro ⟨⟨z₁, hz₁⟩, a₁⟩ _ ⟨⟨z₂, hz₂⟩, a₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Subtype.ext h.1) h.2
        · intro y hy
          exact ⟨(⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩⟩, y.2),
            Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hlhs_eq, hrhs_eq]
      exact hsq
    · -- Prove tridiagonality: if `|blkOf z - blkOf z'| > 1`, then `ψ₁(t'/Y) = 0`, so `M_fib = 0`!
      intro x y hnot
      dsimp only [M_fib, M_unc]
      by_cases hdvd : (Dval : ℤ) ∣ (if dir_fwd = true then det2 x.1.1.1.1 y.1.1.1.1 else det2 y.1.1.1.1 x.1.1.1.1)
      · rw [if_pos hdvd]
        have hzero : D.ψ₁ ((((if dir_fwd = true then det2 x.1.1.1.1 y.1.1.1.1 else det2 y.1.1.1.1 x.1.1.1.1) / (Dval : ℤ) : ℤ) : ℝ) / D.Y) = 0 := by
          apply hψ₁_supp
          by_contra hle
          push Not at hle
          apply hnot
          have hdet_eq : |((det2 x.1.1.1.1 y.1.1.1.1 : ℤ) : ℝ)| ≤ R_ψ₁ * (Dval : ℝ) * D.Y := by
            have hmul := Int.mul_ediv_cancel' hdvd
            have hdet_abs : |(if dir_fwd = true then det2 x.1.1.1.1 y.1.1.1.1 else det2 y.1.1.1.1 x.1.1.1.1)| =
                |det2 x.1.1.1.1 y.1.1.1.1| := by
              cases dir_fwd
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have : det2 y.1.1.1.1 x.1.1.1.1 = -det2 x.1.1.1.1 y.1.1.1.1 := by unfold det2; ring
                rw [this, abs_neg]
              · simp
            have h1 : |(((if dir_fwd = true then det2 x.1.1.1.1 y.1.1.1.1 else det2 y.1.1.1.1 x.1.1.1.1) / (Dval : ℤ) : ℤ) : ℝ)| ≤
                R_ψ₁ * D.Y := by
              rw [abs_div, abs_of_pos hY_pos, div_le_iff₀ hY_pos] at hle
              exact hle
            have h2 : ((if dir_fwd = true then det2 x.1.1.1.1 y.1.1.1.1 else det2 y.1.1.1.1 x.1.1.1.1 : ℤ) : ℝ) =
                (Dval : ℝ) * (((if dir_fwd = true then det2 x.1.1.1.1 y.1.1.1.1 else det2 y.1.1.1.1 x.1.1.1.1) / (Dval : ℤ) : ℤ) : ℝ) := by
              exact_mod_cast hmul.symm
            have h3 : |((det2 x.1.1.1.1 y.1.1.1.1 : ℤ) : ℝ)| =
                (Dval : ℝ) * |(((if dir_fwd = true then det2 x.1.1.1.1 y.1.1.1.1 else det2 y.1.1.1.1 x.1.1.1.1) / (Dval : ℤ) : ℤ) : ℝ)| := by
              have hcast : |((if dir_fwd = true then det2 x.1.1.1.1 y.1.1.1.1 else det2 y.1.1.1.1 x.1.1.1.1 : ℤ) : ℝ)| =
                  |((det2 x.1.1.1.1 y.1.1.1.1 : ℤ) : ℝ)| := by exact_mod_cast hdet_abs
              rw [← hcast, h2, abs_mul, abs_of_pos hDval_pos]
            rw [h3]
            have h4 := mul_le_mul_of_nonneg_left h1 (le_of_lt hDval_pos)
            linarith
          have ht1 := htau_bd x.1.1.1 x.1.1.2
          have ht2 := htau_bd y.1.1.1 y.1.1.2
          have ht1_pos : 0 < tau' p3.2.2 x.1.1.1.1 := by linarith [ht1.1]
          have ht2_pos : 0 < tau' p3.2.2 y.1.1.1.1 := by linarith [ht2.1]
          have hslope := slope_diff_eq_det_div p3.2.2 x.1.1.1.1 y.1.1.1.1
            (ne_of_gt ht1_pos) (ne_of_gt ht2_pos)
          have hdiff : |slopeOf y.1.1.1.1 - slopeOf x.1.1.1.1| ≤ W_blk := by
            dsimp only [slopeOf]
            rw [hslope, abs_div, abs_mul, abs_of_pos ht1_pos, abs_of_pos ht2_pos]
            have hden : (1 : ℝ) / 256 ≤ tau' p3.2.2 x.1.1.1.1 * tau' p3.2.2 y.1.1.1.1 := by
              have hm := mul_le_mul ht1.1 ht2.1 (by norm_num) (le_of_lt ht1_pos)
              linarith
            rw [div_le_iff₀ (mul_pos ht1_pos ht2_pos)]
            calc
              |((det2 x.1.1.1.1 y.1.1.1.1 : ℤ) : ℝ)|
                  ≤ R_ψ₁ * (Dval : ℝ) * D.Y := hdet_eq
              _ = W_blk * ((1 : ℝ) / 256) := by dsimp [W_blk]; ring
              _ ≤ W_blk * (tau' p3.2.2 x.1.1.1.1 * tau' p3.2.2 y.1.1.1.1) :=
                  mul_le_mul_of_nonneg_left hden (le_of_lt hW_pos)
          have huv : |slopeOf y.1.1.1.1 / W_blk - slopeOf x.1.1.1.1 / W_blk| ≤ 1 := by
            rw [← sub_div, abs_div, abs_of_pos hW_pos, div_le_one hW_pos]; exact hdiff
          rw [abs_le] at huv
          have h1 := Int.floor_le (slopeOf x.1.1.1.1 / W_blk)
          have h2 := Int.lt_floor_add_one (slopeOf x.1.1.1.1 / W_blk)
          have h3 := Int.floor_le (slopeOf y.1.1.1.1 / W_blk)
          have h4 := Int.lt_floor_add_one (slopeOf y.1.1.1.1 / W_blk)
          dsimp only [blkOf]
          have hlo : (⌊slopeOf x.1.1.1.1 / W_blk⌋ : ℝ) - 2 < (⌊slopeOf y.1.1.1.1 / W_blk⌋ : ℝ) := by linarith
          have hhi : (⌊slopeOf y.1.1.1.1 / W_blk⌋ : ℝ) < (⌊slopeOf x.1.1.1.1 / W_blk⌋ : ℝ) + 2 := by linarith
          have hlo' : ⌊slopeOf x.1.1.1.1 / W_blk⌋ - 2 < ⌊slopeOf y.1.1.1.1 / W_blk⌋ := by exact_mod_cast hlo
          have hhi' : ⌊slopeOf y.1.1.1.1 / W_blk⌋ < ⌊slopeOf x.1.1.1.1 / W_blk⌋ + 2 := by exact_mod_cast hhi
          rw [abs_le]; constructor <;> omega
        rw [hzero]; simp
      · rw [if_neg hdvd]
    · -- **THE CORE BLOCK ESTIMATE:** Fix adjacent slope blocks `(m, m')` (`|m - m'| ≤ 1`) in fiber `ℓ_fib`!
      intro m m' hmm' w_in
      let Zm : Finset {z // z ∈ Z_fib} := Finset.univ.filter (fun z => blkOf z.1.1.1 = m)
      let Zm' : Finset {z // z ∈ Z_fib} := Finset.univ.filter (fun z => blkOf z.1.1.1 = m')
      have hdvd_fib : ∀ z₁ ∈ Zm ∪ Zm', ∀ z₂ ∈ Zm ∪ Zm', ((Dval : ℕ) : ℤ) ∣ det2 z₁.1.1.1 z₂.1.1.1 := by
        intro z₁ _ z₂ _
        rw [← prefix_projLine_eq_iff_dvd D pref (D.hZ_prim _ z₁.1.1.2) (D.hZ_prim _ z₂.1.1.2)]
        intro i j
        exact (congrFun (Finset.mem_filter.mp z₁.2).2 (i, j)).trans
          (congrFun (Finset.mem_filter.mp z₂.2).2 (i, j)).symm
      have hslope_fib : ∀ z₁ ∈ Zm, ∀ z₂ ∈ Zm ∪ Zm',
          |slopeOf z₂.1.1.1 - slopeOf z₁.1.1.1| ≤ 2 * W_blk := by
        intro z₁ hz₁ z₂ hz₂
        have hb1 : blkOf z₁.1.1.1 = m := (Finset.mem_filter.mp hz₁).2
        have hblk_diff : |blkOf z₂.1.1.1 - blkOf z₁.1.1.1| ≤ 1 := by
          rw [hb1]
          rcases Finset.mem_union.mp hz₂ with h1 | h2
          · rw [(Finset.mem_filter.mp h1).2, sub_self, abs_zero]; norm_num
          · rw [(Finset.mem_filter.mp h2).2, abs_sub_comm]; exact hmm'
        rw [abs_le] at hblk_diff
        have h1 := Int.floor_le (slopeOf z₁.1.1.1 / W_blk)
        have h2 := Int.lt_floor_add_one (slopeOf z₁.1.1.1 / W_blk)
        have h3 := Int.floor_le (slopeOf z₂.1.1.1 / W_blk)
        have h4 := Int.lt_floor_add_one (slopeOf z₂.1.1.1 / W_blk)
        have hdiff_r : |slopeOf z₂.1.1.1 / W_blk - slopeOf z₁.1.1.1 / W_blk| ≤ 2 := by
          rw [abs_le]
          have hlo : (-1 : ℝ) ≤ (blkOf z₂.1.1.1 : ℝ) - (blkOf z₁.1.1.1 : ℝ) := by exact_mod_cast hblk_diff.1
          have hhi : (blkOf z₂.1.1.1 : ℝ) - (blkOf z₁.1.1.1 : ℝ) ≤ 1 := by exact_mod_cast hblk_diff.2
          dsimp only [blkOf] at hlo hhi
          constructor <;> linarith
        rw [← sub_div, abs_div, abs_of_pos hW_pos, div_le_iff₀ hW_pos] at hdiff_r
        linarith
      have hLHS_eq :
          ∑ x ∈ Finset.univ.filter (fun x : {z // z ∈ Z_fib} × A_vec => blkOf x.1.1.1.1 = m),
            ‖∑ y ∈ Finset.univ.filter (fun y : {z // z ∈ Z_fib} × A_vec => blkOf y.1.1.1.1 = m'),
              M_fib x y * w_in y‖ ^ 2 * μ_fib x =
          ∑ z ∈ Zm, ∑ b : BandChoice D,
            ‖∑ z' ∈ Zm', ∑ a : BandChoice D,
              let detv : ℤ := if dir_fwd then det2 z.1.1.1 z'.1.1.1 else det2 z'.1.1.1 z.1.1.1
              let t' : ℤ := detv / (Dval : ℤ)
              let b0 : ℕ := if dir_fwd then aval b else aval a
              let a0 : ℕ := if dir_fwd then aval a else aval b
              (((D.d₀ / (Dval : ℝ)) * D.ψ₀ ((a0 : ℝ) / D.Y) * D.ψ₀ ((b0 : ℝ) / D.Y) *
                D.ψ₁ ((t' : ℝ) / D.Y) * D.K_arc (t' - (b0 : ℤ) + (a0 : ℤ)) * μa a : ℝ) : ℂ) *
              w_in (z', a)‖ ^ 2 * μa b := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun x _ => x)
          (fun x hx => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => h)
          (fun x hx => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).2⟩, rfl⟩)
          (fun ⟨z, b⟩ hx => ?_)
        have hz : z ∈ Zm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        refine congrArg (fun c => ‖c‖ ^ 2 * μa b) ?_
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun y _ => y)
          (fun y hy => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => h)
          (fun y hy => ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2⟩, rfl⟩)
          (fun ⟨z', a⟩ hy => ?_)
        have hz' : z' ∈ Zm' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
        have hdvd1 := hdvd_fib z (Finset.mem_union_left _ hz) z' (Finset.mem_union_right _ hz')
        have hdvd2 := hdvd_fib z' (Finset.mem_union_right _ hz') z (Finset.mem_union_left _ hz)
        dsimp only [M_fib, M_unc]
        cases dir_fwd
        · simp only [Bool.false_eq_true, ↓reduceIte, hdvd2]
        · simp only [↓reduceIte, hdvd1]
      have hRHS_eq :
          ∑ y ∈ Finset.univ.filter (fun y : {z // z ∈ Z_fib} × A_vec => blkOf y.1.1.1.1 = m'),
            ‖w_in y‖ ^ 2 * μ_fib y =
          ∑ z' ∈ Zm', ∑ a : BandChoice D, ‖w_in (z', a)‖ ^ 2 * μa a := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun y _ => y)
          (fun y hy => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => h)
          (fun y hy => ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hLHS_eq, hRHS_eq]
      exact K0_uncoupled_adj_blocks_sq_le D ν hν hY hRψ₁ hDmaj hY_Dmaj hCμ hψ₀_bd hμa_supp
        ψ₁_hat hψ₁_int hψ₁_fourier hψ₁_main hψ₁_tail S_minor hS_meas hS_sub hS_minor hKarc_fourier
        Dval hD_lo dir_fwd (fun z : {z // z ∈ Z_fib} => z.1.1.1) (fun z => D.w_comp z.1.1.1) Zm Zm'
        (fun _ _ _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
        (fun z _ => D.hw_det z.1.1.1 z.1.1.2)
        (fun z _ => htau_bd z.1.1 z.1.2)
        (fun z₁ _ z₂ _ => htau_ratio_bd z₁.1.1 z₁.1.2 z₂.1.1 z₂.1.2)
        (fun z _ => hZ_426 z.1.1 z.1.2)
        hdvd_fib hslope_fib (fun z' a => w_in (z', a))

/-- **Complete `O_j^{(0)}` Spectral Norm Bound on `L²(SymState D cap, muSym D ν)` (`paper/main.tex` line 656):**
combines memory-fiber block-diagonality, `S_stateOp` contraction, prefix block-diagonality,
the uncoupled minor-arc Parseval/Dirichlet/Gram estimate (`K0_uncoupled_prefix_norm_le`),
and the unconditional collision Schur bound (`K0_collision_schur_le`)! -/
theorem symO_zero_norm_le {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3)
    (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) (ϑ : ℝˣ) (hϑ : |(ϑ : ℝ)| ≤ 1)
    {R_ψ₁ M_ψ₀ D_maj C_μ C_hat ε_tail S_band Δ_atom K_geom_row : ℝ}
    (hY : 1 ≤ D.Y) (hRψ₁ : 1 ≤ R_ψ₁) (hDmaj : 1 ≤ D_maj)
    (hY_Dmaj : 2 * D_maj ≤ D.Y) (hCμ : 0 ≤ C_μ) (hChat : 0 ≤ C_hat) (hεtail : 0 ≤ ε_tail)
    (hSband_nn : 0 ≤ S_band) (hΔ_nn : 0 ≤ Δ_atom) (hKgeom_nn : 0 ≤ K_geom_row)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hΔ : ∀ p : D.PrimeElt, |ν p| ≤ Δ_atom)
    (hψ₀_bd : ∀ t, |D.ψ₀ t| ≤ M_ψ₀)
    (hμa_supp : ∀ a : (∀ i : Fin K, {q : ℕ // q ∈ D.P_band i}),
      D.ψ₀ (((∏ i : Fin K, (a i).1 : ℕ) : ℝ) / D.Y) ≠ 0 →
      (∏ i : Fin K, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩) ≤ C_μ / D.Y)
    (hψ₁_supp : ∀ t : ℝ, R_ψ₁ < |t| → D.ψ₁ t = 0)
    (ψ₁_hat : ℝ → ℂ) (hψ₁_int : Integrable ψ₁_hat volume)
    (hψ₁_fourier : ∀ t : ℝ, ((D.ψ₁ t : ℝ) : ℂ) = ∫ v : ℝ, ψ₁_hat v * eC (v * t))
    (hψ₁_main : ∫ v in {v : ℝ | |v| ≤ D_maj / 2}, ‖ψ₁_hat v‖ ≤ C_hat)
    (hψ₁_tail : ∫ v in {v : ℝ | D_maj / 2 < |v|}, ‖ψ₁_hat v‖ ≤ ε_tail)
    (S_minor : Set ℝ) (hS_meas : MeasurableSet S_minor) (hS_sub : S_minor ⊆ Set.Icc (0 : ℝ) 1)
    (hS_minor : ∀ φ ∈ S_minor, ∀ (d : ℕ) (c : ℤ), 1 ≤ d → (d : ℝ) ≤ D_maj →
      2 * D_maj / D.Y < |φ - (c : ℝ) / (d : ℝ)|)
    (hKarc_fourier : ∀ n : ℤ, ((D.K_arc n : ℝ) : ℂ) = ∫ φ in S_minor, eC (φ * (n : ℝ)))
    -- Good-state `(4.26)` consequence of `vertexOK`: every `s` with `vertexOK s` satisfies `(4.26)` for `D_of_list s.2`
    (h426 : ∀ s : D.State, vertexOK D p3 s → ∀ ℓ : ℤ, 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
      D.Y ^ (-(4 : ℝ) / 5) ≤ distZ ((ℓ : ℝ) * ((D.D_of_list s.2 : ℝ) * tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2)))
    -- Uncoupled geometric row/column bound for the collision term
    (hKz_row : ∀ (pref : PrimePrefix D), D.d₀ ≤ (D_of_prefix D pref : ℝ) →
      ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (b a : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i}),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        (if ((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 z.1 z'.1 then
          |(D.d₀ / (D_of_prefix D pref : ℝ)) * D.ψ₀ (((∏ i : Fin K, (a i).1 : ℕ) : ℝ) / D.Y) *
            D.ψ₀ (((∏ i : Fin K, (b i).1 : ℕ) : ℝ) / D.Y) *
            D.ψ₁ (((det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) : ℤ) : ℝ) / D.Y) *
            D.K_arc (det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) - (∏ i : Fin K, (b i).1 : ℕ) + (∏ i : Fin K, (a i).1 : ℕ))|
        else 0) ≤ K_geom_row)
    (hKz_col : ∀ (pref : PrimePrefix D), D.d₀ ≤ (D_of_prefix D pref : ℝ) →
      ∀ (z' : {z : ℤ × ℤ // z ∈ D.Z_box}) (b a : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i}),
      ∑ z : {z : ℤ × ℤ // z ∈ D.Z_box},
        (if ((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 z.1 z'.1 then
          |(D.d₀ / (D_of_prefix D pref : ℝ)) * D.ψ₀ (((∏ i : Fin K, (a i).1 : ℕ) : ℝ) / D.Y) *
            D.ψ₀ (((∏ i : Fin K, (b i).1 : ℕ) : ℝ) / D.Y) *
            D.ψ₁ (((det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) : ℤ) : ℝ) / D.Y) *
            D.K_arc (det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) - (∏ i : Fin K, (b i).1 : ℕ) + (∏ i : Fin K, (a i).1 : ℕ))|
        else 0) ≤ K_geom_row)
    (k : Fin (2 * R)) (v : SymState D cap → ℂ) :
    let C_box : ℝ := 512 * 256 * R_ψ₁
    let G_div_Y : ℝ := (480 * C_box ^ 2 + 2) * ((1 + Real.log D.Y) / D_maj) +
      (208 * C_box) * (D.Y ^ (-(1 : ℝ) / 5) * (1 + Real.log D.Y))
    let C_tail_box : ℝ := 150 * C_box ^ 2
    let B₀ : ℝ := 3 * C_μ * M_ψ₀ ^ 2 * (C_hat * G_div_Y + ε_tail * C_tail_box) +
      (K : ℝ) * K_geom_row * S_band ^ (K - 1) * Δ_atom
    wNorm (muSym D ν)
      (kernelOp (symOKernelSector D ν ϑ (edgeKernelGood D p3 k) ∅ ∅) v) ≤
      B₀ * wNorm (muSym D ν) v := by
  classical
  intro C_box G_div_Y C_tail_box B₀
  have hY_pos : 0 < D.Y := lt_of_lt_of_le zero_lt_one hY
  have hGdiv_nn : 0 ≤ G_div_Y := by
    dsimp only [G_div_Y]
    have hlog_nn : 0 ≤ Real.log D.Y := Real.log_nonneg hY
    have hD_pos : 0 < D_maj := lt_of_lt_of_le zero_lt_one hDmaj
    have hY5_nn : 0 ≤ D.Y ^ (-(1 : ℝ) / 5) := Real.rpow_nonneg (le_of_lt hY_pos) _
    positivity
  have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀, C_tail_box]; positivity
  refine symO_zero_norm_le_of_state_norm D p3 ν hν ϑ hϑ k hB₀_nn ?_ v
  refine K0State_norm_le_of_raw D p3 ν hν k hB₀_nn ?_
  intro u
  have hμ_nn : ∀ s : D.State, 0 ≤ muState D ν s := fun s => le_of_lt (muState_pos D ν hν s)
  -- Block-diagonalize `K0RawKernel` by shared prefix `prefixOf D s.2`!
  refine wNorm_block_diag_partition_le (fun s : D.State => prefixOf D s.2)
    (K0RawKernel D p3 ν k) hB₀_nn ?_ ?_ u
  · intro s t hne
    unfold K0RawKernel
    dsimp only
    by_cases h : (∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
        vertexOK D p3 s ∧ vertexOK D p3 t
    · rw [if_pos h]
      have h0 : (if k.1 % 2 = 0 then D.pureGeomKernel s t else D.pureGeomKernel t s) = 0 := by
        split_ifs
        · unfold DyadOperatorData.pureGeomKernel
          rw [if_neg (fun hc => hne (EdgeCompat_prefixOf_eq D hc.1))]
        · unfold DyadOperatorData.pureGeomKernel
          rw [if_neg (fun hc => hne (EdgeCompat_prefixOf_eq D hc.1).symm)]
      rw [h0, zero_mul, Complex.ofReal_zero]
    · rw [if_neg h]
  · -- Fix a shared prefix `pref`!
    intro pref g_in
    by_cases hD_range : D.d₀ ≤ (D_of_prefix D pref : ℝ) ∧ (D_of_prefix D pref : ℝ) < 2 * D.d₀
    · let A_vec := BandChoice D
      let μa : A_vec → ℝ := fun a =>
        ∏ i : Fin K, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩
      have hμa_pos : ∀ a : A_vec, 0 < μa a := fun a => Finset.prod_pos (fun i _ => hν _)
      let prefSet : Finset D.PrimeElt :=
        Finset.univ.filter (fun r => ∃ (i : Fin K) (j : Fin J), r.1 = (pref.1 i j).1)
      let μpref : ℝ := ∏ r ∈ prefSet, ν r
      have hμpref_pos : 0 < μpref := Finset.prod_pos (fun r _ => hν r)
      let Z_good : Finset {z : ℤ × ℤ // z ∈ D.Z_box} :=
        Finset.univ.filter (fun z => ∃ p : D.PrimeList, prefixOf D p = pref ∧ vertexOK D p3 (z, p))
      have hZ_pos : ∀ z ∈ Z_good, refPositionOK (D.N : ℝ) D.U D.V z.1 p3 := by
        intro z hz; rcases (Finset.mem_filter.mp hz).2 with ⟨p, _, hok⟩; exact hok.1
      have hZ_426 : ∀ z ∈ Z_good, ∀ ℓ : ℤ, 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
          D.Y ^ (-(4 : ℝ) / 5) ≤ distZ ((ℓ : ℝ) * ((D_of_prefix D pref : ℝ) * tau'_ratio z.1 (D.w_comp z.1) p3.2.2)) := by
        intro z hz ℓ hℓ1 hℓ2
        rcases (Finset.mem_filter.mp hz).2 with ⟨p, hpref, hok⟩
        have hD_eq : D.D_of_list p = D_of_prefix D pref := by rw [D_of_list_eq_prefix, hpref]
        simpa [hD_eq] using h426 (z, p) hok ℓ hℓ1 hℓ2
      -- Map every `s` with `prefixOf D s.2 = pref` and `vertexOK s` into `{z // z ∈ Z_good} × A_vec`!
      let lastOf : D.PrimeList → A_vec := fun p i => p.1 i (Fin.last J)
      let Dval : ℕ := D_of_prefix D pref
      let dir_fwd : Bool := decide (k.1 % 2 = 0)
      let aval : A_vec → ℕ := fun a => ∏ i : Fin K, (a i).1
      let K_z_fun : {z : ℤ × ℤ // z ∈ D.Z_box} → A_vec → {z : ℤ × ℤ // z ∈ D.Z_box} → A_vec → ℂ :=
        fun z b z' a =>
          let detv : ℤ := if dir_fwd then det2 z.1 z'.1 else det2 z'.1 z.1
          let t' : ℤ := detv / (Dval : ℤ)
          let b0 : ℕ := if dir_fwd then aval b else aval a
          let a0 : ℕ := if dir_fwd then aval a else aval b
          if (Dval : ℤ) ∣ detv then
            (((D.d₀ / (Dval : ℝ)) * D.ψ₀ ((a0 : ℝ) / D.Y) * D.ψ₀ ((b0 : ℝ) / D.Y) *
              D.ψ₁ ((t' : ℝ) / D.Y) * D.K_arc (t' - (b0 : ℤ) + (a0 : ℤ)) : ℝ) : ℂ)
          else 0
      let M_unc : ({z // z ∈ Z_good} × A_vec) → ({z // z ∈ Z_good} × A_vec) → ℂ :=
        fun x y => K_z_fun x.1.1 x.2 y.1.1 y.2 * (μa y.2 : ℂ)
      let M_coll : ({z // z ∈ Z_good} × A_vec) → ({z // z ∈ Z_good} × A_vec) → ℂ :=
        fun x y => if ∃ i : Fin K, y.2 i = x.2 i then K_z_fun x.1.1 x.2 y.1.1 y.2 * (μa y.2 : ℂ) else 0
      let μ_prod : ({z // z ∈ Z_good} × A_vec) → ℝ := fun x => μa x.2
      have hμ_prod_nn : ∀ x, 0 ≤ μ_prod x := fun x => le_of_lt (hμa_pos x.2)
      -- Embed `g_in` restricted to `prefixOf = pref ∧ vertexOK` into `{z // z ∈ Z_good} × A_vec`!
      let g_emb : {z // z ∈ Z_good} × A_vec → ℂ := fun x =>
        if h : ∃ p : D.PrimeList, prefixOf D p = pref ∧ lastOf p = x.2 ∧ vertexOK D p3 (x.1.1, p) then
          g_in (x.1.1, h.choose)
        else 0
      -- Uniqueness of `p` given `prefixOf D p = pref` and `lastOf p = a`:
      have hp_uniq : ∀ p₁ p₂ : D.PrimeList, prefixOf D p₁ = pref → prefixOf D p₂ = pref →
          lastOf p₁ = lastOf p₂ → p₁ = p₂ := by
        intro p₁ p₂ h1 h2 hl
        apply Subtype.ext; funext i j
        by_cases hlast : j = Fin.last J
        · rw [hlast]; exact congrFun hl i
        · have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun h => hlast (Fin.ext h); omega
          let j' : Fin J := ⟨j.1, hlt⟩
          have hc : j'.castSucc = j := Fin.ext rfl
          rw [← hc]
          have e1 : p₁.1 i j'.castSucc = pref.1 i j' := congrFun (congrFun (congrArg Subtype.val h1) i) j'
          have e2 : p₂.1 i j'.castSucc = pref.1 i j' := congrFun (congrFun (congrArg Subtype.val h2) i) j'
          rw [e1, e2]
      -- Factorization of `muState D ν (z, p) = μpref * μa (lastOf p)` when `prefixOf D p = pref`!
      have hmu_fac : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p : D.PrimeList),
          prefixOf D p = pref → muState D ν (z, p) = μpref * μa (lastOf p) := by
        intro z p hpref
        rw [muState_eq_prod_nu D ν hν]
        let lastSet : Finset D.PrimeElt :=
          Finset.univ.image (fun i : Fin K =>
            (⟨(p.1 i (Fin.last J)).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (p.1 i (Fin.last J)).2⟩⟩ : D.PrimeElt))
        have hdisj_pl : Disjoint prefSet lastSet := by
          rw [Finset.disjoint_left]
          intro r hr1 hr2
          rcases (Finset.mem_filter.mp hr1).2 with ⟨i₁, j₁, hr_eq⟩
          rcases Finset.mem_image.mp hr2 with ⟨i₂, _, hr_eq2⟩
          have heq_val : (p.1 i₂ (Fin.last J)).1 = (pref.1 i₁ j₁).1 := by
            have := congrArg Subtype.val hr_eq2; linarith [hr_eq]
          have hi : i₁ = i₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (D.hP_disj hne) (pref.1 i₁ j₁).2 (heq_val ▸ (p.1 i₂ (Fin.last J)).2)
          subst hi
          have heq_p : p.1 i₁ j₁.castSucc = pref.1 i₁ j₁ :=
            congrFun (congrFun (congrArg Subtype.val hpref) i₁) j₁
          have hlast_eq : p.1 i₁ (Fin.last J) = p.1 i₁ j₁.castSucc :=
            Subtype.ext (heq_val.trans (congrArg Subtype.val heq_p).symm)
          exact Fin.castSucc_ne_last j₁ (p.2 i₁ hlast_eq).symm
        have hunion_eq : stateList D (z, p) = prefSet ∪ lastSet := by
          ext r
          simp only [stateList, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            prefSet, lastSet, Finset.mem_image, DyadOperatorData.primesOf, Finset.mem_biUnion]
          constructor
          · rintro ⟨i, j, hj⟩
            by_cases hlast : j = Fin.last J
            · right; exact ⟨i, Subtype.ext (by rw [← hlast, hj])⟩
            · left
              have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun h => hlast (Fin.ext h); omega
              let j' : Fin J := ⟨j.1, hlt⟩
              have hc : j'.castSucc = j := Fin.ext rfl
              have heq_p : p.1 i j'.castSucc = pref.1 i j' :=
                congrFun (congrFun (congrArg Subtype.val hpref) i) j'
              exact ⟨i, j', by rw [← hj, ← hc, heq_p]⟩
          · rintro (⟨i, j, hr⟩ | ⟨i, hr⟩)
            · have heq_p : p.1 i j.castSucc = pref.1 i j :=
                congrFun (congrFun (congrArg Subtype.val hpref) i) j
              exact ⟨i, j.castSucc, by rw [heq_p, hr]⟩
            · exact ⟨i, Fin.last J, congrArg Subtype.val hr⟩
        rw [hunion_eq, Finset.prod_union hdisj_pl]
        congr 1
        dsimp only [lastSet, μa, lastOf]
        rw [Finset.prod_image]
        intro i₁ _ i₂ _ heq
        have hv : (p.1 i₁ (Fin.last J)).1 = (p.1 i₂ (Fin.last J)).1 := congrArg Subtype.val heq
        by_contra hne
        exact Finset.disjoint_left.mp (D.hP_disj hne) (p.1 i₁ (Fin.last J)).2 (hv ▸ (p.1 i₂ (Fin.last J)).2)
      -- Bound `wNorm μ_prod (kernelOp (M_unc - M_coll) g_emb) ≤ B₀ * wNorm μ_prod g_emb`!
      have hunc := K0_uncoupled_prefix_norm_le D ν hν hp3 hY hRψ₁ hDmaj hY_Dmaj
        hCμ hChat hεtail hψ₀_bd hμa_supp hψ₁_supp ψ₁_hat hψ₁_int hψ₁_fourier hψ₁_main hψ₁_tail
        S_minor hS_meas hS_sub hS_minor hKarc_fourier pref hD_range.1 Z_good hZ_pos hZ_426 dir_fwd g_emb
      have hcoll := K0_collision_schur_le D hKgeom_nn hSband_nn hΔ_nn ν hν hSband hΔ Z_good K_z_fun
        (fun z b a => by
          by_cases hdir : dir_fwd = true
          · have hsub : ∑ z' ∈ Z_good, ‖K_z_fun z b z' a‖ ≤ ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box}, ‖K_z_fun z b z' a‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)
            refine hsub.trans ((Finset.sum_le_sum (fun z' _ => ?_)).trans (hKz_row pref hD_range.1 z b a))
            dsimp only [K_z_fun, Dval, aval]; rw [if_pos hdir, if_pos hdir, if_pos hdir]
            split_ifs <;> [exact le_of_eq (by rw [Complex.norm_real, Real.norm_eq_abs]); exact by simp]
          · have hsub : ∑ z' ∈ Z_good, ‖K_z_fun z b z' a‖ ≤ ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box}, ‖K_z_fun z b z' a‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)
            refine hsub.trans ((Finset.sum_le_sum (fun z' _ => ?_)).trans (hKz_col pref hD_range.1 z a b))
            dsimp only [K_z_fun, Dval, aval]; rw [if_neg hdir, if_neg hdir, if_neg hdir]
            split_ifs <;> [exact le_of_eq (by rw [Complex.norm_real, Real.norm_eq_abs]); exact by simp])
        (fun z' a b => by
          by_cases hdir : dir_fwd = true
          · have hsub : ∑ z ∈ Z_good, ‖K_z_fun z b z' a‖ ≤ ∑ z : {z : ℤ × ℤ // z ∈ D.Z_box}, ‖K_z_fun z b z' a‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)
            refine hsub.trans ((Finset.sum_le_sum (fun z _ => ?_)).trans (hKz_col pref hD_range.1 z' b a))
            dsimp only [K_z_fun, Dval, aval]; rw [if_pos hdir, if_pos hdir, if_pos hdir]
            split_ifs <;> [exact le_of_eq (by rw [Complex.norm_real, Real.norm_eq_abs]); exact by simp]
          · have hsub : ∑ z ∈ Z_good, ‖K_z_fun z b z' a‖ ≤ ∑ z : {z : ℤ × ℤ // z ∈ D.Z_box}, ‖K_z_fun z b z' a‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)
            refine hsub.trans ((Finset.sum_le_sum (fun z _ => ?_)).trans (hKz_row pref hD_range.1 z' a b))
            dsimp only [K_z_fun, Dval, aval]; rw [if_neg hdir, if_neg hdir, if_neg hdir]
            split_ifs <;> [exact le_of_eq (by rw [Complex.norm_real, Real.norm_eq_abs]); exact by simp])
        g_emb
      have hdiff_norm : wNorm μ_prod (kernelOp (fun x y => M_unc x y - M_coll x y) g_emb) ≤
          B₀ * wNorm μ_prod g_emb := by
        rw [kernelOp_sub]
        have htri := wNorm_sub_le hμ_prod_nn (kernelOp M_unc g_emb) (kernelOp M_coll g_emb)
        -- Match `M_unc` with `hunc`'s kernel!
        have hM_eq : M_unc = fun x y =>
            let detv : ℤ := if dir_fwd then det2 x.1.1.1 y.1.1.1 else det2 y.1.1.1 x.1.1.1
            let t' : ℤ := detv / (Dval : ℤ)
            let b0 : ℕ := if dir_fwd then aval x.2 else aval y.2
            let a0 : ℕ := if dir_fwd then aval y.2 else aval x.2
            if (Dval : ℤ) ∣ detv then
              (((D.d₀ / (Dval : ℝ)) * D.ψ₀ ((a0 : ℝ) / D.Y) * D.ψ₀ ((b0 : ℝ) / D.Y) *
                D.ψ₁ ((t' : ℝ) / D.Y) * D.K_arc (t' - (b0 : ℤ) + (a0 : ℤ)) * μa y.2 : ℝ) : ℂ)
            else 0 := by
          ext x y
          dsimp only [M_unc, K_z_fun]
          cases dir_fwd
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hd : (Dval : ℤ) ∣ det2 y.1.1.1 x.1.1.1
            · rw [if_pos hd, if_pos hd]; push_cast; ring
            · rw [if_neg hd, if_neg hd, zero_mul]
          · simp only [↓reduceIte]
            by_cases hd : (Dval : ℤ) ∣ det2 x.1.1.1 y.1.1.1
            · rw [if_pos hd, if_pos hd]; push_cast; ring
            · rw [if_neg hd, if_neg hd, zero_mul]
        have hunc' : wNorm μ_prod (kernelOp M_unc g_emb) ≤
            (3 * C_μ * M_ψ₀ ^ 2 * (C_hat * G_div_Y + ε_tail * C_tail_box)) * wNorm μ_prod g_emb := by
          rw [hM_eq]; exact hunc
        dsimp only [B₀]
        linarith
      have hdiff_sq : wNormSq μ_prod (kernelOp (fun x y => M_unc x y - M_coll x y) g_emb) ≤
          B₀ ^ 2 * wNormSq μ_prod g_emb := by
        have h1 := pow_le_pow_left₀ (wNorm_nonneg _ _) hdiff_norm 2
        rw [mul_pow, wNorm, wNorm, Real.sq_sqrt (wNormSq_nonneg hμ_prod_nn _),
          Real.sq_sqrt (wNormSq_nonneg hμ_prod_nn _)] at h1
        exact h1
      -- Compare the `pref`-fiber sum with `μpref * wNormSq μ_prod (...)`!
      have hrhs_le : μpref * wNormSq μ_prod g_emb ≤
          ∑ s ∈ Finset.univ.filter (fun s : D.State => prefixOf D s.2 = pref),
            ‖g_in s‖ ^ 2 * muState D ν s := by
        unfold wNormSq
        rw [Finset.mul_sum]
        let validX := (Finset.univ : Finset ({z // z ∈ Z_good} × A_vec)).filter
          (fun x => ∃ p : D.PrimeList, prefixOf D p = pref ∧ lastOf p = x.2 ∧ vertexOK D p3 (x.1.1, p))
        have hsub_sum :
            ∑ x : {z // z ∈ Z_good} × A_vec, μpref * (‖g_emb x‖ ^ 2 * μ_prod x) =
              ∑ x ∈ validX, μpref * (‖g_emb x‖ ^ 2 * μ_prod x) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hnx => ?_)
          have hno : ¬ ∃ p : D.PrimeList, prefixOf D p = pref ∧ lastOf p = x.2 ∧ vertexOK D p3 (x.1.1, p) :=
            fun h => hnx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only [g_emb]; rw [dif_neg hno]; simp
        rw [hsub_sum]
        let f_inj : {z // z ∈ Z_good} × A_vec → D.State := fun x =>
          if h : ∃ p : D.PrimeList, prefixOf D p = pref ∧ lastOf p = x.2 ∧ vertexOK D p3 (x.1.1, p) then
            (x.1.1, h.choose)
          else (x.1.1, (Finset.mem_filter.mp x.1.2).2.choose)
        have hf_img_sub : validX.image f_inj ⊆ Finset.univ.filter (fun s : D.State => prefixOf D s.2 = pref) := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
          have hex := (Finset.mem_filter.mp hx).2
          dsimp only [f_inj]; rw [dif_pos hex]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec.1⟩
        have hf_injOn : Set.InjOn f_inj (validX : Set ({z // z ∈ Z_good} × A_vec)) := by
          intro x₁ hx₁ x₂ hx₂ heq
          have hex1 := (Finset.mem_filter.mp hx₁).2
          have hex2 := (Finset.mem_filter.mp hx₂).2
          dsimp only [f_inj] at heq
          rw [dif_pos hex1, dif_pos hex2] at heq
          have hz : x₁.1 = x₂.1 := Subtype.ext (congrArg Prod.fst heq)
          have hp : hex1.choose = hex2.choose := congrArg Prod.snd heq
          have ha : x₁.2 = x₂.2 := by
            rw [← hex1.choose_spec.2.1, ← hex2.choose_spec.2.1, hp]
          exact Prod.ext hz ha
        calc
          ∑ x ∈ validX, μpref * (‖g_emb x‖ ^ 2 * μ_prod x)
              = ∑ s ∈ validX.image f_inj, ‖g_in s‖ ^ 2 * muState D ν s := by
                rw [Finset.sum_image hf_injOn]
                refine Finset.sum_congr rfl (fun x hx => ?_)
                have hex := (Finset.mem_filter.mp hx).2
                dsimp only [g_emb, f_inj, μ_prod]
                rw [dif_pos hex, dif_pos hex, hmu_fac x.1.1 hex.choose hex.choose_spec.1,
                  hex.choose_spec.2.1]
                ring
          _ ≤ ∑ s ∈ Finset.univ.filter (fun s : D.State => prefixOf D s.2 = pref),
                ‖g_in s‖ ^ 2 * muState D ν s :=
                Finset.sum_le_sum_of_subset_of_nonneg hf_img_sub
                  (fun s _ _ => mul_nonneg (sq_nonneg _) (hμ_nn s))
      have hlhs_le :
          ∑ s ∈ Finset.univ.filter (fun s : D.State => prefixOf D s.2 = pref),
            ‖∑ t ∈ Finset.univ.filter (fun t : D.State => prefixOf D t.2 = pref),
              K0RawKernel D p3 ν k s t * g_in t‖ ^ 2 * muState D ν s ≤
          μpref * wNormSq μ_prod (kernelOp (fun x y => M_unc x y - M_coll x y) g_emb) := by
        unfold wNormSq
        rw [Finset.mul_sum]
        let okS := (Finset.univ.filter (fun s : D.State => prefixOf D s.2 = pref)).filter
          (fun s => vertexOK D p3 s)
        have hdrop :
            ∑ s ∈ Finset.univ.filter (fun s : D.State => prefixOf D s.2 = pref),
              ‖∑ t ∈ Finset.univ.filter (fun t : D.State => prefixOf D t.2 = pref),
                K0RawKernel D p3 ν k s t * g_in t‖ ^ 2 * muState D ν s =
            ∑ s ∈ okS,
              ‖∑ t ∈ Finset.univ.filter (fun t : D.State => prefixOf D t.2 = pref),
                K0RawKernel D p3 ν k s t * g_in t‖ ^ 2 * muState D ν s := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) (fun s hs hnot => ?_)
          have hnok : ¬ vertexOK D p3 s := fun h => hnot (Finset.mem_filter.mpr ⟨hs, h⟩)
          have hsum0 : ∑ t ∈ Finset.univ.filter (fun t : D.State => prefixOf D t.2 = pref),
              K0RawKernel D p3 ν k s t * g_in t = 0 :=
            Finset.sum_eq_zero (fun t _ => by unfold K0RawKernel; simp [hnok])
          rw [hsum0]; simp
        rw [hdrop]
        -- Map `s ∈ okS` injectively to `x(s) = (⟨s.1, ...⟩, lastOf s.2)` in `{z // z ∈ Z_good} × A_vec`!
        let toX : ∀ s : D.State, s ∈ okS → {z // z ∈ Z_good} × A_vec := fun s hs =>
          let hpref : prefixOf D s.2 = pref := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
          let hok : vertexOK D p3 s := (Finset.mem_filter.mp hs).2
          (⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, hpref, hok⟩⟩, lastOf s.2)
        have hval_eq : ∀ s (hs : s ∈ okS),
            ∑ t ∈ Finset.univ.filter (fun t : D.State => prefixOf D t.2 = pref),
              K0RawKernel D p3 ν k s t * g_in t =
            kernelOp (fun x y => M_unc x y - M_coll x y) g_emb (toX s hs) := by
          intro s hs
          have hpref_s : prefixOf D s.2 = pref := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
          have hok_s : vertexOK D p3 s := (Finset.mem_filter.mp hs).2
          -- Restrict both sides to `t ∈ okS` (nonzero `K0RawKernel` requires `vertexOK t`, and nonzero `g_emb y` requires `y` from `okS`)
          have hlhs_ok :
              ∑ t ∈ Finset.univ.filter (fun t : D.State => prefixOf D t.2 = pref),
                K0RawKernel D p3 ν k s t * g_in t =
              ∑ t ∈ okS, K0RawKernel D p3 ν k s t * g_in t := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) (fun t ht hnot => ?_)
            have hnok : ¬ vertexOK D p3 t := fun h => hnot (Finset.mem_filter.mpr ⟨ht, h⟩)
            unfold K0RawKernel; simp [hnok]
          rw [hlhs_ok]
          unfold kernelOp
          let validY := (Finset.univ : Finset ({z // z ∈ Z_good} × A_vec)).filter
            (fun y => ∃ p : D.PrimeList, prefixOf D p = pref ∧ lastOf p = y.2 ∧ vertexOK D p3 (y.1.1, p))
          have hrhs_ok :
              ∑ y : {z // z ∈ Z_good} × A_vec, (M_unc (toX s hs) y - M_coll (toX s hs) y) * g_emb y =
              ∑ y ∈ validY, (M_unc (toX s hs) y - M_coll (toX s hs) y) * g_emb y := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) (fun y _ hny => ?_)
            have hno : ¬ ∃ p : D.PrimeList, prefixOf D p = pref ∧ lastOf p = y.2 ∧ vertexOK D p3 (y.1.1, p) :=
              fun h => hny (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            dsimp only [g_emb]; rw [dif_neg hno, mul_zero]
          rw [hrhs_ok]
          refine Finset.sum_bij (fun t ht => toX t ht) ?_ ?_ ?_ ?_
          · intro t ht
            have hpt : prefixOf D t.2 = pref := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
            have hokt : vertexOK D p3 t := (Finset.mem_filter.mp ht).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2, hpt, rfl, hokt⟩
          · intro t₁ ht₁ t₂ ht₂ heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
            have hz : t₁.1 = t₂.1 := congrArg (fun x => x.1.1) heq
            have ha : lastOf t₁.2 = lastOf t₂.2 := congrArg Prod.snd heq
            exact Prod.ext hz (hp_uniq t₁.2 t₂.2 h1 h2 ha)
          · intro y hy
            have hex := (Finset.mem_filter.mp hy).2
            let t : D.State := (y.1.1, hex.choose)
            have ht : t ∈ okS :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec.1⟩,
                hex.choose_spec.2.2⟩
            refine ⟨t, ht, ?_⟩
            exact Prod.ext (Subtype.ext rfl) hex.choose_spec.2.1
          · intro t ht
            have hpt : prefixOf D t.2 = pref := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
            have hokt : vertexOK D p3 t := (Finset.mem_filter.mp ht).2
            have hex : ∃ p : D.PrimeList, prefixOf D p = pref ∧ lastOf p = lastOf t.2 ∧ vertexOK D p3 (t.1, p) :=
              ⟨t.2, hpt, rfl, hokt⟩
            have hch : hex.choose = t.2 :=
              hp_uniq hex.choose t.2 hex.choose_spec.1 hpt hex.choose_spec.2.1
            have hg_eq : g_emb (toX t ht) = g_in t := by
              dsimp only [g_emb, toX]; rw [dif_pos hex, hch]
            rw [hg_eq]
            congr 1
            -- Show `K0RawKernel D p3 ν k s t = M_unc (toX s hs) (toX t ht) - M_coll (toX s hs) (toX t ht)`!
            by_cases hcoll_st : ∃ i : Fin K, lastOf t.2 i = lastOf s.2 i
            · -- Collision: `EdgeCompat s.2 t.2` and `EdgeCompat t.2 s.2` both fail, and `M_unc - M_coll = 0`!
              have hne_ec1 : ¬ D.EdgeCompat s.2 t.2 := by
                rintro hec; rcases hcoll_st with ⟨i, hi⟩; exact (hec i).2 hi
              have hne_ec2 : ¬ D.EdgeCompat t.2 s.2 := fun hec => hne_ec1 (EdgeCompat_symm D hec)
              have hraw0 : K0RawKernel D p3 ν k s t = 0 := by
                unfold K0RawKernel; dsimp only
                by_cases hcond : (∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
                    vertexOK D p3 s ∧ vertexOK D p3 t
                · rw [if_pos hcond]
                  have hpk : (if k.1 % 2 = 0 then D.pureGeomKernel s t else D.pureGeomKernel t s) = 0 := by
                    by_cases heven : k.1 % 2 = 0
                    · rw [if_pos heven]; unfold DyadOperatorData.pureGeomKernel; rw [if_neg (fun h => hne_ec1 h.1)]
                    · rw [if_neg heven]; unfold DyadOperatorData.pureGeomKernel; rw [if_neg (fun h => hne_ec2 h.1)]
                  rw [hpk, zero_mul, Complex.ofReal_zero]
                · rw [if_neg hcond]
              rw [hraw0]
              dsimp only [M_unc, M_coll, toX]
              rw [if_pos hcoll_st, sub_self]
            · -- No collision: `EdgeCompat s.2 t.2` holds, `stateList t \ stateList s = {lastOf t.2 i}`, and line condition ↔ `Dval ∣ detv`!
              have hec : D.EdgeCompat s.2 t.2 := by
                intro i
                refine ⟨fun j => ?_, fun h => hcoll_st ⟨i, h⟩⟩
                have e1 : s.2.1 i j.castSucc = pref.1 i j := congrFun (congrFun (congrArg Subtype.val hpref_s) i) j
                have e2 : t.2.1 i j.castSucc = pref.1 i j := congrFun (congrFun (congrArg Subtype.val hpt) i) j
                rw [e1, e2]
              have hec_rev : D.EdgeCompat t.2 s.2 := EdgeCompat_symm D hec
              have hprod_nu : (∏ p ∈ stateList D t \ stateList D s, ν p) = μa (lastOf t.2) := by
                have hdiff : stateList D t \ stateList D s =
                    (Finset.univ : Finset (Fin K)).image (fun i =>
                      (⟨(t.2.1 i (Fin.last J)).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (t.2.1 i (Fin.last J)).2⟩⟩ : D.PrimeElt)) := by
                  ext r
                  simp only [Finset.mem_sdiff, stateList, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_image]
                  constructor
                  · rintro ⟨ht_m, hns⟩
                    rcases Finset.mem_biUnion.mp ht_m with ⟨i, _, hi⟩
                    rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
                    refine ⟨i, Subtype.ext ?_⟩
                    by_cases hlast : j = Fin.last J
                    · rw [← hlast, hj]
                    · exfalso
                      have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun h => hlast (Fin.ext h); omega
                      let j' : Fin J := ⟨j.1, hlt⟩
                      have hc : j'.castSucc = j := Fin.ext rfl
                      apply hns
                      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j'.castSucc, Finset.mem_univ _, ?_⟩⟩
                      rw [(hec i).1 j', hc, hj]
                  · rintro ⟨i, rfl⟩
                    refine ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                      Finset.mem_image.mpr ⟨Fin.last J, Finset.mem_univ _, rfl⟩⟩, ?_⟩
                    intro hms
                    rcases Finset.mem_biUnion.mp hms with ⟨i', _, hi'⟩
                    rcases Finset.mem_image.mp hi' with ⟨j, _, hj⟩
                    have hi_eq : i' = i := by
                      by_contra hne
                      exact Finset.disjoint_left.mp (D.hP_disj hne) (s.2.1 i' j).2 (hj ▸ (t.2.1 i (Fin.last J)).2)
                    subst hi_eq
                    by_cases hlast : j = Fin.last J
                    · rw [hlast] at hj; exact (hec i').2 (Subtype.ext hj.symm)
                    · have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun h => hlast (Fin.ext h); omega
                      let j' : Fin J := ⟨j.1, hlt⟩
                      have hc : j'.castSucc = j := Fin.ext rfl
                      have heq_t : t.2.1 i' j'.castSucc = t.2.1 i' (Fin.last J) :=
                        Subtype.ext (by rw [← (hec i').1 j', hc, hj])
                      exact Fin.castSucc_ne_last j' (t.2.2 i' heq_t)
                rw [hdiff, Finset.prod_image]
                · intro i₁ _ i₂ _ h
                  have hv : (t.2.1 i₁ (Fin.last J)).1 = (t.2.1 i₂ (Fin.last J)).1 := congrArg Subtype.val h
                  by_contra hne
                  exact Finset.disjoint_left.mp (D.hP_disj hne) (t.2.1 i₁ (Fin.last J)).2 (hv ▸ (t.2.1 i₂ (Fin.last J)).2)
              have hline_iff : (∀ r ∈ stateList D s ∩ stateList D t, stateLine D s r = stateLine D t r) ↔
                  ((Dval : ℕ) : ℤ) ∣ det2 s.1.1 t.1.1 := by
                rw [← prefix_projLine_eq_iff_dvd D pref (D.hZ_prim _ s.1.2) (D.hZ_prim _ t.1.2)]
                constructor
                · intro h i j
                  have heq_s : s.2.1 i j.castSucc = pref.1 i j := congrFun (congrFun (congrArg Subtype.val hpref_s) i) j
                  have heq_t : t.2.1 i j.castSucc = pref.1 i j := congrFun (congrFun (congrArg Subtype.val hpt) i) j
                  let r : D.PrimeElt := ⟨(pref.1 i j).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (pref.1 i j).2⟩⟩
                  have hr : r ∈ stateList D s ∩ stateList D t := by
                    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                        Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, congrArg Subtype.val heq_s⟩⟩
                    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                        Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, congrArg Subtype.val heq_t⟩⟩
                  exact h r hr
                · intro h r hr
                  rcases Finset.mem_inter.mp hr with ⟨hrs, hrt⟩
                  rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hrs).2 with ⟨i, _, hi⟩
                  rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
                  have hne_last : j ≠ Fin.last J := by
                    intro hlast; subst hlast
                    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hrt).2 with ⟨i', _, hi'⟩
                    rcases Finset.mem_image.mp hi' with ⟨j', _, hj'⟩
                    have hi_eq : i' = i := by
                      by_contra hne
                      exact Finset.disjoint_left.mp (D.hP_disj hne) (t.2.1 i' j').2 (hj'.trans hj.symm ▸ (s.2.1 i (Fin.last J)).2)
                    subst hi_eq
                    by_cases hlast' : j' = Fin.last J
                    · subst hlast'; exact (hec i').2 (Subtype.ext (hj'.trans hj.symm))
                    · have hlt : j'.1 < J := by have := j'.2; have : j'.1 ≠ J := fun h => hlast' (Fin.ext h); omega
                      let j'' : Fin J := ⟨j'.1, hlt⟩
                      have hc : j''.castSucc = j' := Fin.ext rfl
                      have heq_s : s.2.1 i' j''.castSucc = s.2.1 i' (Fin.last J) :=
                        Subtype.ext (by rw [(hec i').1 j'', hc, hj', hj])
                      exact Fin.castSucc_ne_last j'' (s.2.2 i' heq_s)
                  have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun h => hne_last (Fin.ext h); omega
                  let j' : Fin J := ⟨j.1, hlt⟩
                  have hc : j'.castSucc = j := Fin.ext rfl
                  have heq_s : s.2.1 i j'.castSucc = pref.1 i j' := congrFun (congrFun (congrArg Subtype.val hpref_s) i) j'
                  have hr_val : r.1 = (pref.1 i j').1 := by rw [← hj, ← hc, heq_s]
                  have hlin := h i j'
                  dsimp only [stateLine]
                  rw [hr_val]
                  exact hlin
              dsimp only [M_unc, M_coll, K_z_fun, toX]
              rw [if_neg hcoll_st, sub_zero]
              unfold K0RawKernel DyadOperatorData.pureGeomKernel
              dsimp only [dir_fwd, aval, lastOf, Dval]
              have hDs : D.D_of_list s.2 = D_of_prefix D pref := by rw [D_of_list_eq_prefix, hpref_s]
              have hDt : D.D_of_list t.2 = D_of_prefix D pref := by rw [D_of_list_eq_prefix, hpt]
              have hbs : D.b_of_list s.2 = ∏ i : Fin K, (s.2.1 i (Fin.last J)).1 := rfl
              have has : D.a_of_list s.2 = ∏ i : Fin K, (s.2.1 i (Fin.last J)).1 := rfl
              have hbt : D.b_of_list t.2 = ∏ i : Fin K, (t.2.1 i (Fin.last J)).1 := rfl
              have hat : D.a_of_list t.2 = ∏ i : Fin K, (t.2.1 i (Fin.last J)).1 := rfl
              by_cases heven : k.1 % 2 = 0
              · simp only [heven, decide_true, ↓reduceIte, hok_s, hokt, and_self, and_true, hDs,
                  hD_range.1, hD_range.2, hec, true_and, hprod_nu, hbs, hat]
                by_cases hdvd : ((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 s.1.1 t.1.1
                · rw [if_pos (hline_iff.mpr hdvd), if_pos hdvd, if_pos hdvd]; push_cast; ring
                · rw [if_neg (mt hline_iff.mp hdvd), if_neg hdvd, zero_mul]
              · have hdvd_iff : (((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 t.1.1 s.1.1) ↔
                    (((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 s.1.1 t.1.1) := by
                  have : det2 t.1.1 s.1.1 = -det2 s.1.1 t.1.1 := by unfold det2; ring
                  rw [this, dvd_neg]
                simp only [heven, decide_false, Bool.false_eq_true, ↓reduceIte, hok_s, hokt,
                  and_self, and_true, hDt, hD_range.1, hD_range.2, hec_rev, true_and, hprod_nu, hbt, has]
                by_cases hdvd : ((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 t.1.1 s.1.1
                · rw [if_pos (hline_iff.mpr (hdvd_iff.mp hdvd)), if_pos hdvd, if_pos hdvd]; push_cast; ring
                · rw [if_neg (mt (hdvd_iff.mpr ∘ hline_iff.mp) hdvd), if_neg hdvd, zero_mul]
        -- Map `okS` injectively into `Finset.univ : Finset ({z // z ∈ Z_good} × A_vec)` via `okS.attach`!
        let imgX : Finset ({z // z ∈ Z_good} × A_vec) := okS.attach.image (fun s => toX s.1 s.2)
        have hinj_att : Set.InjOn (fun s : {s // s ∈ okS} => toX s.1 s.2) (okS.attach : Set {s // s ∈ okS}) := by
          intro s₁ _ s₂ _ heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp s₁.2).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp s₂.2).1).2
          apply Subtype.ext
          exact Prod.ext (congrArg (fun x => x.1.1) heq) (hp_uniq s₁.1.2 s₂.1.2 h1 h2 (congrArg Prod.snd heq))
        calc
          ∑ s ∈ okS, ‖∑ t ∈ Finset.univ.filter (fun t : D.State => prefixOf D t.2 = pref),
                K0RawKernel D p3 ν k s t * g_in t‖ ^ 2 * muState D ν s
              = ∑ s ∈ okS.attach, ‖∑ t ∈ Finset.univ.filter (fun t : D.State => prefixOf D t.2 = pref),
                  K0RawKernel D p3 ν k s.1 t * g_in t‖ ^ 2 * muState D ν s.1 :=
                (Finset.sum_attach okS _).symm
          _ = ∑ x ∈ imgX, μpref * (‖kernelOp (fun x y => M_unc x y - M_coll x y) g_emb x‖ ^ 2 * μ_prod x) := by
                rw [Finset.sum_image hinj_att]
                refine Finset.sum_congr rfl (fun s _ => ?_)
                have hps := (Finset.mem_filter.mp (Finset.mem_filter.mp s.2).1).2
                rw [hval_eq s.1 s.2, hmu_fac s.1.1 s.1.2 hps]
                dsimp only [μ_prod, toX]; ring
          _ ≤ ∑ x : {z // z ∈ Z_good} × A_vec,
                μpref * (‖kernelOp (fun x y => M_unc x y - M_coll x y) g_emb x‖ ^ 2 * μ_prod x) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun x _ _ => mul_nonneg (le_of_lt hμpref_pos) (mul_nonneg (sq_nonneg _) (hμ_prod_nn x)))
      calc
        ∑ s ∈ Finset.univ.filter (fun s : D.State => prefixOf D s.2 = pref),
            ‖∑ t ∈ Finset.univ.filter (fun t : D.State => prefixOf D t.2 = pref),
              K0RawKernel D p3 ν k s t * g_in t‖ ^ 2 * muState D ν s
            ≤ μpref * wNormSq μ_prod (kernelOp (fun x y => M_unc x y - M_coll x y) g_emb) := hlhs_le
        _ ≤ μpref * (B₀ ^ 2 * wNormSq μ_prod g_emb) :=
            mul_le_mul_of_nonneg_left hdiff_sq (le_of_lt hμpref_pos)
        _ = B₀ ^ 2 * (μpref * wNormSq μ_prod g_emb) := by ring
        _ ≤ B₀ ^ 2 * ∑ s ∈ Finset.univ.filter (fun s : D.State => prefixOf D s.2 = pref),
              ‖g_in s‖ ^ 2 * muState D ν s :=
            mul_le_mul_of_nonneg_left hrhs_le (sq_nonneg B₀)
    · -- `D_of_prefix pref` outside `[d₀, 2 d₀)`: `K0RawKernel = 0` on this fiber!
      have h0 : ∀ s ∈ Finset.univ.filter (fun s : D.State => prefixOf D s.2 = pref),
          ∀ t ∈ Finset.univ.filter (fun t : D.State => prefixOf D t.2 = pref),
            K0RawKernel D p3 ν k s t = 0 := by
        intro s hs t ht
        have hps := (Finset.mem_filter.mp hs).2
        have hpt := (Finset.mem_filter.mp ht).2
        unfold K0RawKernel; dsimp only
        by_cases hcond : (∀ p ∈ stateList D s ∩ stateList D t, stateLine D s p = stateLine D t p) ∧
            vertexOK D p3 s ∧ vertexOK D p3 t
        · rw [if_pos hcond]
          have hDs : D.D_of_list s.2 = D_of_prefix D pref := by rw [D_of_list_eq_prefix, hps]
          have hDt : D.D_of_list t.2 = D_of_prefix D pref := by rw [D_of_list_eq_prefix, hpt]
          have hk0 : (if k.1 % 2 = 0 then D.pureGeomKernel s t else D.pureGeomKernel t s) = 0 := by
            by_cases heven : k.1 % 2 = 0
            · rw [if_pos heven]; unfold DyadOperatorData.pureGeomKernel
              rw [if_neg (fun h => hD_range ⟨hDs ▸ h.2.2.1, hDs ▸ h.2.2.2⟩)]
            · rw [if_neg heven]; unfold DyadOperatorData.pureGeomKernel
              rw [if_neg (fun h => hD_range ⟨hDt ▸ h.2.2.1, hDt ▸ h.2.2.2⟩)]
          rw [hk0, zero_mul, Complex.ofReal_zero]
        · rw [if_neg hcond]
      have hlhs0 :
          ∑ s ∈ Finset.univ.filter (fun s : D.State => prefixOf D s.2 = pref),
            ‖∑ t ∈ Finset.univ.filter (fun t : D.State => prefixOf D t.2 = pref),
              K0RawKernel D p3 ν k s t * g_in t‖ ^ 2 * muState D ν s = 0 := by
        refine Finset.sum_eq_zero (fun s hs => ?_)
        have hi0 : ∑ t ∈ Finset.univ.filter (fun t : D.State => prefixOf D t.2 = pref),
            K0RawKernel D p3 ν k s t * g_in t = 0 :=
          Finset.sum_eq_zero (fun t ht => by rw [h0 s hs t ht, zero_mul])
        rw [hi0]; simp
      rw [hlhs0]
      exact mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg (fun s _ => mul_nonneg (sq_nonneg _) (hμ_nn s)))

end ZeroTransferOperator

/-! ## Section 3: Shared Transfer Reduction & Indicator Transfer Operators `O_{j,S,I}^{(ind)}` -/

section IndicatorTransferOperator

variable {K J : ℕ} (D : DyadOperatorData K J)

/-- Coordinate bound `1 / 16 ≤ tau' p3.2.2 z ≤ 16` for any `p3 ∈ box3` and `refPositionOK` point `z`. -/
lemma tau'_bounds_of_refPositionOK {p3 : ℝ × ℝ × ℝ} (hp3 : p3 ∈ box3) {z : ℤ × ℤ}
    (hz : refPositionOK (D.N : ℝ) D.U D.V z p3) :
    (1 : ℝ) / 16 ≤ tau' p3.2.2 z ∧ tau' p3.2.2 z ≤ 16 := by
  have hN_pos : (0 : ℝ) < (D.N : ℝ) := Nat.cast_pos.mpr D.hN_pos
  exact (cG_N_coord_bounds hN_pos D.hU_pos D.hV_pos
    ⟨by nlinarith [hp3.1.1, D.hU_pos], by nlinarith [hp3.1.2, D.hU_pos]⟩
    ⟨by nlinarith [hp3.2.1.1, D.hV_pos], by nlinarith [hp3.2.1.2, D.hV_pos]⟩
    ⟨hp3.2.2.1, le_of_lt hp3.2.2.2⟩ hz.1 hz.2).1

/-- Ratio bound `1 / 16 ≤ tau' p3.2.2 z' / tau' p3.2.2 z ≤ 16` for any two `refPositionOK` points. -/
lemma tau'_ratio_bounds_of_refPositionOK {p3 : ℝ × ℝ × ℝ} (hp3 : p3 ∈ box3) {z z' : ℤ × ℤ}
    (hz : refPositionOK (D.N : ℝ) D.U D.V z p3) (hz' : refPositionOK (D.N : ℝ) D.U D.V z' p3) :
    (1 : ℝ) / 16 ≤ tau' p3.2.2 z' / tau' p3.2.2 z ∧ tau' p3.2.2 z' / tau' p3.2.2 z ≤ 16 := by
  have hU : 0 < D.U := D.hU_pos
  have hs : 0 < p3.1 := by linarith [hp3.1.1]
  have ht1 : 1 ≤ p3.1 * tau' p3.2.2 z ∧ p3.1 * tau' p3.2.2 z ≤ 16 :=
    ⟨by nlinarith [hz.1.1], by nlinarith [hz.1.2]⟩
  have ht2 : 1 ≤ p3.1 * tau' p3.2.2 z' ∧ p3.1 * tau' p3.2.2 z' ≤ 16 :=
    ⟨by nlinarith [hz'.1.1], by nlinarith [hz'.1.2]⟩
  have htz_pos : 0 < tau' p3.2.2 z := by linarith [(tau'_bounds_of_refPositionOK D hp3 hz).1]
  have heq : tau' p3.2.2 z' / tau' p3.2.2 z = (p3.1 * tau' p3.2.2 z') / (p3.1 * tau' p3.2.2 z) := by
    field_simp [ne_of_gt hs, ne_of_gt htz_pos]
  rw [heq]
  exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

/-- Exact `tau'` ratio expansion via Cramer's rule: if `det2 z w = 1`, then
`tau' r' z' / tau' r' z = det2 z' w + det2 z z' * tau'_ratio z w r'`. -/
lemma tau'_div_eq_cramer {z w z' : ℤ × ℤ} (hdet1 : det2 z w = 1) (r' : ℝ)
    (htz_ne : tau' r' z ≠ 0) :
    tau' r' z' / tau' r' z =
      ((det2 z' w : ℤ) : ℝ) + ((det2 z z' : ℤ) : ℝ) * tau'_ratio z w r' := by
  have hcr := cramer_decomp_of_det_one hdet1 z'
  have htau : tau' r' z' = ((det2 z z' : ℤ) : ℝ) * tau' r' w + ((det2 z' w : ℤ) : ℝ) * tau' r' z := by
    unfold tau'
    have h1 : (z'.1 : ℝ) = ((det2 z z' : ℤ) : ℝ) * (w.1 : ℝ) + ((det2 z' w : ℤ) : ℝ) * (z.1 : ℝ) := by
      exact_mod_cast hcr.1
    have h2 : (z'.2 : ℝ) = ((det2 z z' : ℤ) : ℝ) * (w.2 : ℝ) + ((det2 z' w : ℤ) : ℝ) * (z.2 : ℝ) := by
      exact_mod_cast hcr.2
    rw [h1, h2]; ring
  unfold tau'_ratio
  rw [htau]
  field_simp [htz_ne]
  ring

open Classical in
/-- **At Most 16 Successors per Fixed Determinant (`paper/main.tex` line 654):**
for any `p3 ∈ box3`, `z ∈ D.Z_box` with `refPositionOK`, and any `m : ℤ`,
there are at most `16` points `z' ∈ D.Z_box` with `refPositionOK z'` and `det2 z z' = m`. -/
theorem card_det2_eq_of_refPositionOK_le_16 {p3 : ℝ × ℝ × ℝ} (hp3 : p3 ∈ box3)
    {z : ℤ × ℤ} (hz_box : z ∈ D.Z_box) (hz : refPositionOK (D.N : ℝ) D.U D.V z p3) (m : ℤ) :
    ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧ det2 z z' = m)).card : ℝ) ≤ 16 := by
  let S := D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧ det2 z z' = m)
  let w := D.w_comp z
  have hdet1 : det2 z w = 1 := D.hw_det z hz_box
  have htz_pos : 0 < tau' p3.2.2 z := by linarith [(tau'_bounds_of_refPositionOK D hp3 hz).1]
  have hinj : Set.InjOn (fun z' : ℤ × ℤ => det2 z' w) (S : Set (ℤ × ℤ)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    have hm1 : det2 z z₁ = m := (Finset.mem_filter.mp hz₁).2.2
    have hm2 : det2 z z₂ = m := (Finset.mem_filter.mp hz₂).2.2
    have hc1 := cramer_decomp_of_det_one hdet1 z₁
    have hc2 := cramer_decomp_of_det_one hdet1 z₂
    exact Prod.ext (by rw [hc1.1, hc2.1, hm1, hm2, heq]) (by rw [hc1.2, hc2.2, hm1, hm2, heq])
  let H : Finset ℤ := S.image (fun z' => det2 z' w)
  have hcard_eq : S.card = H.card := (Finset.card_image_of_injOn hinj).symm
  have hH_le : H.card ≤ 16 := by
    by_cases hne : H.Nonempty
    · let h₀ := H.min' hne
      have hh₀_mem : h₀ ∈ H := Finset.min'_mem H hne
      rcases Finset.mem_image.mp hh₀_mem with ⟨z₀, hz₀_S, hz₀_h⟩
      have hrat₀ := tau'_ratio_bounds_of_refPositionOK D hp3 hz (Finset.mem_filter.mp hz₀_S).2.1
      have hcr₀ := tau'_div_eq_cramer hdet1 p3.2.2 (ne_of_gt htz_pos) (z' := z₀)
      rw [(Finset.mem_filter.mp hz₀_S).2.2, hz₀_h] at hcr₀
      have hsub : H ⊆ Finset.Icc h₀ (h₀ + 15) := by
        intro h hh
        rw [Finset.mem_Icc]
        refine ⟨Finset.min'_le H h hh, ?_⟩
        rcases Finset.mem_image.mp hh with ⟨z₁, hz₁_S, hz₁_h⟩
        have hrat₁ := tau'_ratio_bounds_of_refPositionOK D hp3 hz (Finset.mem_filter.mp hz₁_S).2.1
        have hcr₁ := tau'_div_eq_cramer hdet1 p3.2.2 (ne_of_gt htz_pos) (z' := z₁)
        rw [(Finset.mem_filter.mp hz₁_S).2.2, hz₁_h] at hcr₁
        have hdiff_r : (h : ℝ) - (h₀ : ℝ) < 16 := by linarith
        have hdiff_z : h - h₀ < 16 := by exact_mod_cast hdiff_r
        omega
      calc
        H.card ≤ (Finset.Icc h₀ (h₀ + 15)).card := Finset.card_le_card hsub
        _ = 16 := by rw [Int.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  exact_mod_cast hcard_eq ▸ hH_le

/-- Concrete integer vector representing a projective line `ℓ ∈ Option (ZMod p)`. -/
def lineVecOf (p : ℕ) (ℓ : Option (ZMod p)) : ℤ × ℤ :=
  match ℓ with
  | none => (1, 0)
  | some r => ((r.val : ℤ), 1)

lemma lineVecOf_spec {p : ℕ} (hp : Nat.Prime p) (ℓ : Option (ZMod p)) :
    ¬ ((p : ℤ) ∣ (lineVecOf p ℓ).1 ∧ (p : ℤ) ∣ (lineVecOf p ℓ).2) ∧
    ∀ z' : ℤ × ℤ, Int.gcd z'.1 z'.2 = 1 →
      (projLineOf p z' = ℓ ↔ (p : ℤ) ∣ det2 z' (lineVecOf p ℓ)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp_gt1 : 1 < p := hp.one_lt
  have h1_not_dvd : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    intro h; have := Int.le_of_dvd zero_lt_one h; omega
  have hprim_v : ((lineVecOf p ℓ).1 : ZMod p) ≠ 0 ∨ ((lineVecOf p ℓ).2 : ZMod p) ≠ 0 := by
    cases ℓ with
    | none => left; simp [lineVecOf]
    | some r => right; simp [lineVecOf]
  have hproj_v : projLineOf p (lineVecOf p ℓ) = ℓ := by
    cases ℓ with
    | none => simp [lineVecOf, projLineOf]
    | some r =>
        unfold lineVecOf projLineOf
        simp only [Int.cast_one, one_ne_zero, ↓reduceIte, Int.cast_natCast, ZMod.natCast_zmod_val,
          inv_one, mul_one]
  refine ⟨?_, ?_⟩
  · cases ℓ with
    | none => intro ⟨h1, _⟩; exact h1_not_dvd h1
    | some r => intro ⟨_, h2⟩; exact h1_not_dvd h2
  · intro z' hprim
    have hz'_mod : (z'.1 : ZMod p) ≠ 0 ∨ (z'.2 : ZMod p) ≠ 0 := by
      by_contra h; push Not at h
      have h1 : (p : ℤ) ∣ z'.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1
      have h2 : (p : ℤ) ∣ z'.2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2
      have hg : p ∣ Int.gcd z'.1 z'.2 := Int.dvd_gcd h1 h2
      rw [hprim] at hg
      exact hp.not_dvd_one hg
    conv_lhs => rw [← hproj_v]
    exact (dvd_det2_iff_projLineOf_eq hp hz'_mod hprim_v).symm

/-- Product of all `K * (J + 1)` primes in an ordered list `p : D.PrimeList`. -/
def prodAllPrimes (p : D.PrimeList) : ℕ :=
  ∏ i : Fin K, ∏ j : Fin (J + 1), (p.1 i j).1

/-- Product of the `K` omitted primes `p_{i, idx i}` selected by `idx : Fin K → Fin (J + 1)`. -/
def b_of_idx (p : D.PrimeList) (idx : Fin K → Fin (J + 1)) : ℕ :=
  ∏ i : Fin K, (p.1 i (idx i)).1

/-- Shared product `D(idx) = ∏_{i=1}^K ∏_{j ≠ idx i} p_{i, j}`. -/
def D_of_idx (p : D.PrimeList) (idx : Fin K → Fin (J + 1)) : ℕ :=
  ∏ i : Fin K, ∏ j ∈ Finset.univ.erase (idx i), (p.1 i j).1

lemma D_of_idx_mul_b_eq_prodAllPrimes (p : D.PrimeList) (idx : Fin K → Fin (J + 1)) :
    D_of_idx D p idx * b_of_idx D p idx = prodAllPrimes D p := by
  unfold D_of_idx b_of_idx prodAllPrimes
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (p.1 i j).1) (Finset.mem_univ (idx i))]

lemma D_of_list_permAct_eq_D_of_idx (σ : DyadOperatorData.PermK K J) (p : D.PrimeList) :
    D.D_of_list (D.permAct σ p) = D_of_idx D p (fun i => σ i (Fin.last J)) := by
  unfold DyadOperatorData.D_of_list DyadOperatorData.permAct D_of_idx
  refine Finset.prod_congr rfl (fun i _ => ?_)
  refine Finset.prod_bij (fun j _ => σ i j.castSucc) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    exact Finset.mem_erase.mpr ⟨fun h => Fin.castSucc_ne_last j ((σ i).injective h), Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective J ((σ i).injective h)
  · intro k hk
    have hne : (σ i).symm k ≠ Fin.last J := by
      intro h
      have hne' : k ≠ σ i (Fin.last J) := (Finset.mem_erase.mp hk).1
      exact hne' (by rw [← h, Equiv.apply_symm_apply])
    have hlt : ((σ i).symm k).1 < J := by
      have h1 := ((σ i).symm k).2
      have h2 : ((σ i).symm k).1 ≠ J := fun h => hne (Fin.ext h)
      omega
    refine ⟨⟨((σ i).symm k).1, hlt⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    have hc : (⟨((σ i).symm k).1, hlt⟩ : Fin J).castSucc = (σ i).symm k := Fin.ext rfl
    rw [hc, Equiv.apply_symm_apply]

lemma b_of_list_permAct_eq_b_of_idx (σ : DyadOperatorData.PermK K J) (p : D.PrimeList) :
    D.b_of_list (D.permAct σ p) = b_of_idx D p (fun i => σ i (Fin.last J)) := rfl

lemma not_dvd_prodAllPrimes_of_not_mem (p : D.PrimeList) {q : ℕ} (hq : Nat.Prime q)
    (hnot : q ∉ D.primesOf p) : ¬ q ∣ prodAllPrimes D p := by
  intro hdvd
  unfold prodAllPrimes at hdvd
  rcases (hq.prime.dvd_finset_prod_iff _).mp hdvd with ⟨i, _, hi⟩
  rcases (hq.prime.dvd_finset_prod_iff _).mp hi with ⟨j, _, hj⟩
  have hq_eq : q = (p.1 i j).1 := (Nat.prime_dvd_prime_iff_eq hq (D.hP_prime i _ (p.1 i j).2)).mp hj
  apply hnot
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hq_eq.symm⟩⟩

lemma not_dvd_D_of_idx_of_not_mem (p : D.PrimeList) (idx : Fin K → Fin (J + 1))
    {q : ℕ} (hq : Nat.Prime q) (hnot : q ∉ D.primesOf p) : ¬ q ∣ D_of_idx D p idx := by
  intro hdvd
  exact not_dvd_prodAllPrimes_of_not_mem D p hq hnot
    (D_of_idx_mul_b_eq_prodAllPrimes D p idx ▸ dvd_mul_of_dvd_left hdvd _)

/-- Disjoint-band unique factorization on any subset `S ⊆ Fin K`:
the product `∏ i ∈ S, (a i).1` determines `a i` uniquely for every `i ∈ S`. -/
lemma prod_subband_injective (S : Finset (Fin K))
    (a₁ a₂ : ∀ i : {i : Fin K // i ∈ S}, {q : ℕ // q ∈ D.P_band i.1})
    (heq : (∏ i : {i : Fin K // i ∈ S}, (a₁ i).1) = ∏ i : {i : Fin K // i ∈ S}, (a₂ i).1) :
    a₁ = a₂ := by
  funext i
  have hp1 : Nat.Prime (a₁ i).1 := D.hP_prime i.1 _ (a₁ i).2
  have hdvd : (a₁ i).1 ∣ ∏ j : {j : Fin K // j ∈ S}, (a₂ j).1 :=
    heq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rcases (hp1.prime.dvd_finset_prod_iff _).mp hdvd with ⟨j, _, hj⟩
  have hval : (a₁ i).1 = (a₂ j).1 :=
    (Nat.prime_dvd_prime_iff_eq hp1 (D.hP_prime j.1 _ (a₂ j).2)).mp hj
  have hij : i = j := by
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (D.hP_disj hne) (a₁ i).2 (hval ▸ (a₂ j).2)
  subst hij
  exact Subtype.ext hval

/-- **Unique Factorization of `D(idx) * Z_{I \ {i_*}}` (`paper/main.tex` line 658):**
since all `q_i` (`i ∈ R`) lie outside `D.primesOf p` and in pairwise-disjoint bands,
the integer product `D_of_idx D p idx * ∏ i ∈ R, (q i).1` uniquely determines BOTH `idx` AND `q`! -/
lemma D_of_idx_mul_prod_injective (p : D.PrimeList) (R : Finset (Fin K))
    (idx₁ idx₂ : Fin K → Fin (J + 1))
    (q₁ q₂ : ∀ i : {i : Fin K // i ∈ R}, {q : ℕ // q ∈ D.P_band i.1})
    (hnot₁ : ∀ i, (q₁ i).1 ∉ D.primesOf p)
    (heq : D_of_idx D p idx₁ * (∏ i : {i : Fin K // i ∈ R}, (q₁ i).1) =
           D_of_idx D p idx₂ * (∏ i : {i : Fin K // i ∈ R}, (q₂ i).1)) :
    idx₁ = idx₂ ∧ q₁ = q₂ := by
  have hidx : idx₁ = idx₂ := by
    funext i
    by_contra hne
    have hp_i : Nat.Prime (p.1 i (idx₁ i)).1 := D.hP_prime i _ (p.1 i (idx₁ i)).2
    have hmem_er : idx₁ i ∈ Finset.univ.erase (idx₂ i) :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hdvd_rhs : (p.1 i (idx₁ i)).1 ∣ D_of_idx D p idx₂ * (∏ r : {r : Fin K // r ∈ R}, (q₂ r).1) := by
      refine dvd_mul_of_dvd_left ?_ _
      unfold D_of_idx
      exact dvd_trans (Finset.dvd_prod_of_mem (fun j => (p.1 i j).1) hmem_er)
        (Finset.dvd_prod_of_mem (fun i' => ∏ j ∈ Finset.univ.erase (idx₂ i'), (p.1 i' j).1) (Finset.mem_univ i))
    rw [← heq] at hdvd_rhs
    rcases hp_i.dvd_mul.mp hdvd_rhs with hD | hQ
    · unfold D_of_idx at hD
      rcases (hp_i.prime.dvd_finset_prod_iff _).mp hD with ⟨i', _, hi'⟩
      rcases (hp_i.prime.dvd_finset_prod_iff _).mp hi' with ⟨j', hj'_er, hj'⟩
      have hval : (p.1 i (idx₁ i)).1 = (p.1 i' j').1 :=
        (Nat.prime_dvd_prime_iff_eq hp_i (D.hP_prime i' _ (p.1 i' j').2)).mp hj'
      have hii' : i = i' := by
        by_contra hne'
        exact Finset.disjoint_left.mp (D.hP_disj hne') (p.1 i (idx₁ i)).2 (hval ▸ (p.1 i' j').2)
      subst hii'
      exact (Finset.mem_erase.mp hj'_er).1 ((p.2 i (Subtype.ext hval)).symm)
    · rcases (hp_i.prime.dvd_finset_prod_iff _).mp hQ with ⟨r, _, hr⟩
      have hval : (p.1 i (idx₁ i)).1 = (q₁ r).1 :=
        (Nat.prime_dvd_prime_iff_eq hp_i (D.hP_prime r.1 _ (q₁ r).2)).mp hr
      exact hnot₁ r (hval ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨idx₁ i, Finset.mem_univ _, rfl⟩⟩)
  subst hidx
  have hD_pos : 0 < D_of_idx D p idx₁ :=
    Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => (D.hP_prime i _ (p.1 i j).2).pos))
  have hQ_eq : (∏ i : {i : Fin K // i ∈ R}, (q₁ i).1) = ∏ i : {i : Fin K // i ∈ R}, (q₂ i).1 :=
    Nat.eq_of_mul_eq_mul_left hD_pos heq
  exact ⟨rfl, prod_subband_injective D R q₁ q₂ hQ_eq⟩

/-- Generic raw edge kernel parameterized by `f_ker detv Dval bval aval` (covers BOTH `pureGeomKernelInd`
and `pureGeomKernelArc` uniformly). -/
def rawEdgeOf (f_ker : ℤ → ℕ → ℕ → ℕ → ℝ) (s t : D.State) : ℝ := by
  classical
  let Dval := D.D_of_list s.2
  let bval := D.b_of_list s.2
  let aval := D.a_of_list t.2
  let detv := det2 s.1.1 t.1.1
  exact if D.EdgeCompat s.2 t.2 ∧ (Dval : ℤ) ∣ detv ∧
      D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
    f_ker detv Dval bval aval
  else 0

/-- Permutation-averaged `rawEdgeOf`. -/
def symRawEdgeOf (f_ker : ℤ → ℕ → ℕ → ℕ → ℝ) (s t : D.State) : ℝ :=
  ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
    ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
      rawEdgeOf D f_ker (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)

/-- Good-state projected directional edge kernel (`fwd = true` for forward, `false` for adjoint). -/
def edgeKernelGoodOf (f_ker : ℤ → ℕ → ℕ → ℕ → ℝ) (p3 : ℝ × ℝ × ℝ) (fwd : Bool) (s t : D.State) : ℝ := by
  classical
  exact if vertexOK D p3 s ∧ vertexOK D p3 t then
    (if fwd then symRawEdgeOf D f_ker s t else symRawEdgeOf D f_ker t s)
  else 0

/-- Exact `L \ L'` and `L' \ L` characterization when `EdgeCompat (permAct σ₁ p) (permAct σ₂ q)` holds:
each set has exactly one prime per band `i : Fin K`, namely the `(J+1)`-st entry of `permAct σ₁ p`
and `permAct σ₂ q` respectively! -/
lemma sdiff_stateList_of_EdgeCompat_perm (s t : D.State)
    (σ₁ σ₂ : DyadOperatorData.PermK K J)
    (hec : D.EdgeCompat (D.permAct σ₁ s.2) (D.permAct σ₂ t.2)) :
    (stateList D s \ stateList D t =
      (Finset.univ : Finset (Fin K)).image (fun i =>
        (⟨((D.permAct σ₁ s.2).1 i (Fin.last J)).1,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ((D.permAct σ₁ s.2).1 i (Fin.last J)).2⟩⟩ : D.PrimeElt))) ∧
    (stateList D t \ stateList D s =
      (Finset.univ : Finset (Fin K)).image (fun i =>
        (⟨((D.permAct σ₂ t.2).1 i (Fin.last J)).1,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ((D.permAct σ₂ t.2).1 i (Fin.last J)).2⟩⟩ : D.PrimeElt))) := by
  have hL_eq : ∀ (x : D.State) (σ : DyadOperatorData.PermK K J) (r : D.PrimeElt),
      r ∈ stateList D x ↔ r.1 ∈ D.primesOf (D.permAct σ x.2) := by
    intro x σ r
    rw [D.primesOf_permAct σ x.2]
    simp [stateList]
  have h1 : ∀ (a b : D.State) (τ₁ τ₂ : DyadOperatorData.PermK K J),
      D.EdgeCompat (D.permAct τ₁ a.2) (D.permAct τ₂ b.2) →
      stateList D a \ stateList D b =
        (Finset.univ : Finset (Fin K)).image (fun i =>
          (⟨((D.permAct τ₁ a.2).1 i (Fin.last J)).1,
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ((D.permAct τ₁ a.2).1 i (Fin.last J)).2⟩⟩ : D.PrimeElt)) := by
    intro a b τ₁ τ₂ hcompat
    ext r
    simp only [Finset.mem_sdiff, hL_eq a τ₁, hL_eq b τ₂, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hnb⟩
      rcases Finset.mem_biUnion.mp ha with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
      refine ⟨i, Subtype.ext ?_⟩
      by_cases hlast : j = Fin.last J
      · rw [← hlast, hj]
      · exfalso
        have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun h => hlast (Fin.ext h); omega
        let j' : Fin J := ⟨j.1, hlt⟩
        have hc : j'.castSucc = j := Fin.ext rfl
        apply hnb
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j'.castSucc, Finset.mem_univ _, ?_⟩⟩
        rw [← (hcompat i).1 j', hc, hj]
    · rintro ⟨i, rfl⟩
      refine ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨Fin.last J, Finset.mem_univ _, rfl⟩⟩, ?_⟩
      intro hmb
      rcases Finset.mem_biUnion.mp hmb with ⟨i', _, hi'⟩
      rcases Finset.mem_image.mp hi' with ⟨j, _, hj⟩
      have hii' : i' = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (D.hP_disj hne) ((D.permAct τ₂ b.2).1 i' j).2
          (hj ▸ ((D.permAct τ₁ a.2).1 i (Fin.last J)).2)
      subst hii'
      by_cases hlast : j = Fin.last J
      · subst hlast; exact (hcompat i').2 (Subtype.ext hj)
      · have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun h => hlast (Fin.ext h); omega
        let j' : Fin J := ⟨j.1, hlt⟩
        have hc : j'.castSucc = j := Fin.ext rfl
        have heq_a : (D.permAct τ₁ a.2).1 i' j'.castSucc = (D.permAct τ₁ a.2).1 i' (Fin.last J) :=
          Subtype.ext (by rw [(hcompat i').1 j', hc, hj])
        exact Fin.castSucc_ne_last j' ((D.permAct τ₁ a.2).2 i' heq_a)
  exact ⟨h1 s t σ₁ σ₂ hec, h1 t s σ₂ σ₁ (EdgeCompat_symm D hec)⟩

/-- Helper: given `S_sub : Finset D.PrimeElt` obtained by selecting one prime `f i ∈ P_band i`
for each `i : Fin K`, there is a UNIQUE subset `sub ⊆ S_sub` with `sub.image D.bandOf = B`,
namely `B.image f`! -/
private lemma filter_powerset_bandOf_eq_singleton (f : Fin K → D.PrimeElt)
    (hf : ∀ i : Fin K, (f i).1 ∈ D.P_band i) (B : Finset (Fin K)) :
    ((Finset.univ : Finset (Fin K)).image f).powerset.filter (fun sub => sub.image D.bandOf = B) =
      {B.image f} := by
  have hband : ∀ i : Fin K, D.bandOf (f i) = i := fun i => D.bandOf_eq_of_mem (hf i)
  ext sub
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, himg⟩
    ext r
    simp only [Finset.mem_image]
    constructor
    · intro hr
      rcases Finset.mem_image.mp (hsub hr) with ⟨i, _, rfl⟩
      exact ⟨i, himg ▸ Finset.mem_image.mpr ⟨f i, hr, hband i⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have him : i ∈ sub.image D.bandOf := himg.symm ▸ hi
      rcases Finset.mem_image.mp him with ⟨r', hr', hbr'⟩
      rcases Finset.mem_image.mp (hsub hr') with ⟨i', _, rfl⟩
      rw [hband i'] at hbr'
      subst hbr'
      exact hr'
  · rintro rfl
    refine ⟨Finset.image_subset_image (Finset.subset_univ B), ?_⟩
    rw [Finset.image_image]
    ext i
    simp [hband]

open Classical in
/-- Helper for `symOKernelAbsSector_row_sum_le_avg_idx`: evaluates the fixed-permutation state sum
over `t : D.State` by reindexing `t.2` along `replaceLastList` to fresh band choices `a`. -/
private lemma symOKernelAbsSector_fixed_perms_eq {cap : ℕ} (p3 : ℝ × ℝ × ℝ)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) {v₀ V_min : ℝ}
    (f_ker : ℤ → ℕ → ℕ → ℕ → ℝ) (fwd : Bool) (S I : Finset (Fin K))
    (x : SymState D cap) (σ₁ σ₂ : DyadOperatorData.PermK K J) :
    let s := x.1
    let M := x.2.1
    let coeff_st (t : D.State) : ℝ :=
      ∑ dep ∈ (stateList D s \ stateList D t).powerset.filter (fun dep => dep.image D.bandOf = S),
        ∑ ret ∈ (stateList D t \ stateList D s).powerset.filter (fun ret => ret.image D.bandOf = I),
          if ∀ p ∈ ret, 1 ≤ M.count ⟨p, stateLine D t p⟩ then
            v₀ ^ dep.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ ret.card *
              (∏ p ∈ (stateList D t \ stateList D s) \ ret, |ν p|)
          else 0
    ∑ t : D.State,
      (if refPositionOK (D.N : ℝ) D.U D.V t.1.1 p3 then
        |if fwd then
          rawEdgeOf D f_ker (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)
         else
          rawEdgeOf D f_ker (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)| * coeff_st t
       else 0) =
    v₀ ^ S.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ I.card *
      ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
        ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
          let idx : Fin K → Fin (J + 1) := fun i => σ₁ i (Fin.last J)
          let Dval := D_of_idx D s.2 idx
          let bval := b_of_idx D s.2 idx
          let aval := ∏ i : Fin K, (a i).1
          let detv := if fwd then det2 s.1.1 z' else det2 z' s.1.1
          let b0 := if fwd then bval else aval
          let a0 := if fwd then aval else bval
          if (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
              projLineOf (a i).1 z'⟩) ∧
             (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
            (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
              |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
              |f_ker detv Dval b0 a0|
          else 0 := by
  intro s M coeff_st
  let idx : Fin K → Fin (J + 1) := fun i => σ₁ i (Fin.last J)
  let p1 : D.PrimeList := D.permAct σ₁ s.2
  let A_valid := (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2)
  let mkQ : ∀ a ∈ A_valid, D.PrimeList := fun a ha =>
    D.permAct (fun i => (σ₂ i).symm)
      (replaceLastList D p1 a (fun i j heq => by
        have hnot := (Finset.mem_filter.mp ha).2 i
        apply hnot
        rw [← D.primesOf_permAct σ₁ s.2]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, congrArg Subtype.val heq.symm⟩⟩))
  have hmkQ_perm : ∀ (a : BandChoice D) (ha : a ∈ A_valid),
      D.permAct σ₂ (mkQ a ha) =
        replaceLastList D p1 a (fun i j heq => by
          have hnot := (Finset.mem_filter.mp ha).2 i
          apply hnot
          rw [← D.primesOf_permAct σ₁ s.2]
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, congrArg Subtype.val heq.symm⟩⟩) := by
    intro a ha
    have ha_ne : ∀ i (j : Fin J), a i ≠ p1.1 i j.castSucc := fun i j heq => by
      have hnot := (Finset.mem_filter.mp ha).2 i
      apply hnot
      rw [← D.primesOf_permAct σ₁ s.2]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, congrArg Subtype.val heq.symm⟩⟩
    apply Subtype.ext; funext i j
    change (replaceLastList D p1 a ha_ne).1 i ((σ₂ i).symm (σ₂ i j)) = (replaceLastList D p1 a ha_ne).1 i j
    rw [Equiv.symm_apply_apply]
  have hmkQ_compat : ∀ (a : BandChoice D) (ha : a ∈ A_valid),
      D.EdgeCompat p1 (D.permAct σ₂ (mkQ a ha)) := by
    intro a ha i
    rw [hmkQ_perm a ha]
    refine ⟨fun j => ?_, ?_⟩
    · unfold replaceLastList; simp
    · intro heq
      have hnot := (Finset.mem_filter.mp ha).2 i
      unfold replaceLastList at heq
      simp only [↓reduceDIte] at heq
      apply hnot
      rw [← D.primesOf_permAct σ₁ s.2]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨Fin.last J, Finset.mem_univ _, congrArg Subtype.val heq.symm⟩⟩
  rw [Fintype.sum_prod_type_right, Finset.mul_sum]
  have hfilt_q :
      ∑ q : D.PrimeList, ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        (if refPositionOK (D.N : ℝ) D.U D.V z'.1 p3 then
          |if fwd then rawEdgeOf D f_ker (s.1, p1) (z', D.permAct σ₂ q)
           else rawEdgeOf D f_ker (z', D.permAct σ₂ q) (s.1, p1)| * coeff_st (z', q)
         else 0) =
      ∑ q ∈ (Finset.univ : Finset D.PrimeList).filter (fun q => D.EdgeCompat p1 (D.permAct σ₂ q)),
        ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
          (if refPositionOK (D.N : ℝ) D.U D.V z'.1 p3 then
            |if fwd then rawEdgeOf D f_ker (s.1, p1) (z', D.permAct σ₂ q)
             else rawEdgeOf D f_ker (z', D.permAct σ₂ q) (s.1, p1)| * coeff_st (z', q)
           else 0) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun q _ hnq => ?_)
    have hnc : ¬ D.EdgeCompat p1 (D.permAct σ₂ q) := fun h => hnq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    refine Finset.sum_eq_zero (fun z' _ => ?_)
    by_cases hok : refPositionOK (D.N : ℝ) D.U D.V z'.1 p3
    · rw [if_pos hok]
      have h0 : (if fwd then rawEdgeOf D f_ker (s.1, p1) (z', D.permAct σ₂ q)
          else rawEdgeOf D f_ker (z', D.permAct σ₂ q) (s.1, p1)) = 0 := by
        cases fwd
        · simp only [Bool.false_eq_true, ↓reduceIte]; unfold rawEdgeOf
          rw [if_neg (fun h => hnc (EdgeCompat_symm D h.1))]
        · simp only [↓reduceIte]; unfold rawEdgeOf
          rw [if_neg (fun h => hnc h.1)]
      rw [h0, abs_zero, zero_mul]
    · rw [if_neg hok]
  rw [hfilt_q]
  symm
  refine Finset.sum_bij (fun a ha => mkQ a ha) ?_ ?_ ?_ ?_
  · intro a ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkQ_compat a ha⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    funext i
    have h1 := congrArg (fun q : D.PrimeList => (D.permAct σ₂ q).1 i (Fin.last J)) heq
    dsimp only at h1
    rw [hmkQ_perm a₁ ha₁, hmkQ_perm a₂ ha₂] at h1
    simpa [replaceLastList] using h1
  · intro q hq
    have hec : D.EdgeCompat p1 (D.permAct σ₂ q) := (Finset.mem_filter.mp hq).2
    let a : BandChoice D := fun i => (D.permAct σ₂ q).1 i (Fin.last J)
    have ha : a ∈ A_valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hmem => ?_⟩
      rw [← D.primesOf_permAct σ₁ s.2] at hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨i', _, hi'⟩
      rcases Finset.mem_image.mp hi' with ⟨j, _, hj⟩
      have hii' : i' = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (D.hP_disj hne) (p1.1 i' j).2 (hj ▸ (a i).2)
      subst hii'
      by_cases hlast : j = Fin.last J
      · subst hlast; exact (hec i').2 (Subtype.ext hj.symm)
      · have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun h => hlast (Fin.ext h); omega
        let j' : Fin J := ⟨j.1, hlt⟩
        have hc : j'.castSucc = j := Fin.ext rfl
        have heq_q : (D.permAct σ₂ q).1 i' j'.castSucc = (D.permAct σ₂ q).1 i' (Fin.last J) :=
          Subtype.ext (by rw [← (hec i').1 j', hc, hj])
        exact Fin.castSucc_ne_last j' ((D.permAct σ₂ q).2 i' heq_q)
    refine ⟨a, ha, ?_⟩
    have ha_ne : ∀ i (j : Fin J), a i ≠ p1.1 i j.castSucc := fun i j heq => by
      have hnot := (Finset.mem_filter.mp ha).2 i
      apply hnot
      rw [← D.primesOf_permAct σ₁ s.2]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, congrArg Subtype.val heq.symm⟩⟩
    apply Subtype.ext; funext i j
    change (replaceLastList D p1 a ha_ne).1 i ((σ₂ i).symm j) = q.1 i j
    unfold replaceLastList
    dsimp only
    by_cases hlast : (σ₂ i).symm j = Fin.last J
    · rw [dif_pos hlast]
      have hσj : σ₂ i (Fin.last J) = j := by rw [← hlast, Equiv.apply_symm_apply]
      change q.1 i (σ₂ i (Fin.last J)) = q.1 i j; rw [hσj]
    · rw [dif_neg hlast]
      have hlt : ((σ₂ i).symm j).1 < J := by
        have := ((σ₂ i).symm j).2
        have hne : ((σ₂ i).symm j).1 ≠ J := fun h => hlast (Fin.ext h)
        omega
      have hc : (⟨((σ₂ i).symm j).1, hlt⟩ : Fin J).castSucc = (σ₂ i).symm j := Fin.ext rfl
      have heq1 := (hec i).1 ⟨((σ₂ i).symm j).1, hlt⟩
      rw [hc] at heq1
      change p1.1 i ((σ₂ i).symm j) = q.1 i j
      rw [heq1]; change q.1 i (σ₂ i ((σ₂ i).symm j)) = q.1 i j; rw [Equiv.apply_symm_apply]
  · intro a ha
    let q := mkQ a ha
    have hec : D.EdgeCompat p1 (D.permAct σ₂ q) := hmkQ_compat a ha
    have hlast_q : ∀ i : Fin K, (D.permAct σ₂ q).1 i (Fin.last J) = a i := by
      intro i; rw [hmkQ_perm a ha]; simp [replaceLastList]
    have hDq : D.D_of_list (D.permAct σ₂ q) = D_of_idx D s.2 idx := by
      rw [← D_of_list_permAct_eq_D_of_idx D σ₁ s.2]
      unfold DyadOperatorData.D_of_list
      exact Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ =>
        congrArg Subtype.val ((hec i).1 j).symm))
    have hDp : D.D_of_list p1 = D_of_idx D s.2 idx := D_of_list_permAct_eq_D_of_idx D σ₁ s.2
    have hbp : D.b_of_list p1 = b_of_idx D s.2 idx := rfl
    have hap : D.a_of_list p1 = b_of_idx D s.2 idx := rfl
    have haq : D.a_of_list (D.permAct σ₂ q) = ∏ i : Fin K, (a i).1 :=
      Finset.prod_congr rfl (fun i _ => congrArg Subtype.val (hlast_q i))
    have hbq : D.b_of_list (D.permAct σ₂ q) = ∏ i : Fin K, (a i).1 := haq
    have hz_sum :
        ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
          (if refPositionOK (D.N : ℝ) D.U D.V z'.1 p3 then
            |if fwd then rawEdgeOf D f_ker (s.1, p1) (z', D.permAct σ₂ q)
             else rawEdgeOf D f_ker (z', D.permAct σ₂ q) (s.1, p1)| * coeff_st (z', q)
           else 0) =
        ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
          v₀ ^ S.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ I.card *
            (let Dval := D_of_idx D s.2 idx
             let bval := b_of_idx D s.2 idx
             let aval := ∏ i : Fin K, (a i).1
             let detv := if fwd then det2 s.1.1 z' else det2 z' s.1.1
             let b0 := if fwd then bval else aval
             let a0 := if fwd then aval else bval
             if (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
                 projLineOf (a i).1 z'⟩) ∧
                (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
               (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
                 |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                 |f_ker detv Dval b0 a0|
             else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun z' _ => z'.1)
        (fun z' hz' => Finset.mem_filter.mpr ⟨z'.2, (Finset.mem_filter.mp hz').2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun z' hz' => ⟨⟨z', (Finset.mem_filter.mp hz').1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz').2⟩, rfl⟩)
        (fun z' _ => ?_)
      let f_dep : Fin K → D.PrimeElt := fun i =>
        ⟨(p1.1 i (Fin.last J)).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (p1.1 i (Fin.last J)).2⟩⟩
      let f_ret : Fin K → D.PrimeElt := fun i =>
        ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩
      have hf_ret_inj : Function.Injective f_ret := by
        intro i₁ i₂ heq
        by_contra hne
        exact Finset.disjoint_left.mp (D.hP_disj hne) (a i₁).2 ((congrArg Subtype.val heq) ▸ (a i₂).2)
      have hf_dep_inj : Function.Injective f_dep := by
        intro i₁ i₂ heq
        by_contra hne
        exact Finset.disjoint_left.mp (D.hP_disj hne) (p1.1 i₁ (Fin.last J)).2
          ((congrArg Subtype.val heq) ▸ (p1.1 i₂ (Fin.last J)).2)
      have hsdiff := sdiff_stateList_of_EdgeCompat_perm D s (z', q) σ₁ σ₂ hec
      have hsdiff_ret : stateList D (z', q) \ stateList D s = (Finset.univ : Finset (Fin K)).image f_ret := by
        rw [hsdiff.2]
        refine Finset.image_congr (fun i _ => ?_)
        exact Subtype.ext (congrArg (fun u : {q : ℕ // q ∈ D.P_band i} => u.1) (hlast_q i))
      have hcoeff_eq :
          coeff_st (z', q) =
            if ∀ i ∈ I, 1 ≤ M.count ⟨f_ret i, projLineOf (a i).1 z'.1⟩ then
              v₀ ^ S.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ I.card *
                (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I, |ν (f_ret i)|)
            else 0 := by
        dsimp only [coeff_st]
        rw [hsdiff.1, hsdiff_ret,
          filter_powerset_bandOf_eq_singleton D f_dep (fun i => (p1.1 i (Fin.last J)).2) S,
          filter_powerset_bandOf_eq_singleton D f_ret (fun i => (a i).2) I,
          Finset.sum_singleton, Finset.sum_singleton,
          Finset.card_image_of_injective S hf_dep_inj,
          Finset.card_image_of_injective I hf_ret_inj]
        have hall_iff : (∀ p ∈ I.image f_ret, 1 ≤ M.count ⟨p, stateLine D (z', q) p⟩) ↔
            (∀ i ∈ I, 1 ≤ M.count ⟨f_ret i, projLineOf (a i).1 z'.1⟩) := by
          constructor
          · intro h i hi; exact h (f_ret i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
          · intro h p hp; rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩; exact h i hi
        have hsdiff_img : (Finset.univ.image f_ret) \ (I.image f_ret) =
            ((Finset.univ : Finset (Fin K)) \ I).image f_ret := by
          ext r
          simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, rfl⟩, hni⟩
            exact ⟨i, fun hi => hni ⟨i, hi, rfl⟩, rfl⟩
          · rintro ⟨i, hni, rfl⟩
            exact ⟨⟨i, rfl⟩, fun ⟨i', hi', heq⟩ => hni (hf_ret_inj heq ▸ hi')⟩
        rw [hsdiff_img, Finset.prod_image (fun i₁ _ i₂ _ h => hf_ret_inj h)]
        by_cases hI_ok : ∀ i ∈ I, 1 ≤ M.count ⟨f_ret i, projLineOf (a i).1 z'.1⟩
        · rw [if_pos (hall_iff.mpr hI_ok), if_pos hI_ok]
        · rw [if_neg (mt hall_iff.mp hI_ok), if_neg hI_ok]
      rw [hcoeff_eq]
      have hker_eq :
          |if fwd then rawEdgeOf D f_ker (s.1, p1) (z', D.permAct σ₂ q)
           else rawEdgeOf D f_ker (z', D.permAct σ₂ q) (s.1, p1)| =
          let Dval := D_of_idx D s.2 idx
          let bval := b_of_idx D s.2 idx
          let aval := ∏ i : Fin K, (a i).1
          let detv := if fwd then det2 s.1.1 z'.1 else det2 z'.1 s.1.1
          let b0 := if fwd then bval else aval
          let a0 := if fwd then aval else bval
          if (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
            |f_ker detv Dval b0 a0|
          else 0 := by
        unfold rawEdgeOf
        cases fwd
        · simp only [Bool.false_eq_true, ↓reduceIte, hDq, hbq, hap, EdgeCompat_symm D hec, true_and]
          split_ifs <;> simp
        · simp only [↓reduceIte, hDp, hbp, haq, hec, true_and]
          split_ifs <;> simp
      rw [hker_eq]
      dsimp only
      by_cases hI_ok : ∀ i ∈ I, 1 ≤ M.count ⟨f_ret i, projLineOf (a i).1 z'.1⟩
      · by_cases hD_ok : (D_of_idx D s.2 idx : ℤ) ∣ (if fwd then det2 s.1.1 z'.1 else det2 z'.1 s.1.1) ∧
            D.d₀ ≤ (D_of_idx D s.2 idx : ℝ) ∧ (D_of_idx D s.2 idx : ℝ) < 2 * D.d₀
        · conv_lhs => rw [if_pos hD_ok, if_pos hI_ok]
          conv_rhs => rw [if_pos ⟨hI_ok, hD_ok⟩]
          ring
        · conv_lhs => rw [if_neg hD_ok, if_pos hI_ok]
          conv_rhs => rw [if_neg (fun h => hD_ok h.2)]
          rw [zero_mul, mul_zero]
      · conv_lhs => rw [if_neg hI_ok]
        conv_rhs => rw [if_neg (fun h => hI_ok h.1)]
        rw [mul_zero, mul_zero]
    rw [hz_sum, Finset.mul_sum]

open Classical in
/-- **Unified Sector Weighted Row-Sum Reduction (Shared by `O_j^{(ind)}` and `O_j^{(arc)}`):**
reduces the `v₀^{|M|}`-weighted row sum of `symOKernelAbsSector` for `edgeKernelGoodOf D f_ker p3 fwd`
(at any `x = (s, M) : SymState D cap` with `vertexOK D p3 s`) to the clean average over
`idx : Fin K → Fin (J + 1)`, fresh band choices `a : BandChoice D` disjoint from `primesOf s.2`,
and `refPositionOK` successor positions `z' ∈ D.Z_box`! -/
theorem symOKernelAbsSector_row_sum_le_avg_idx {cap : ℕ} (p3 : ℝ × ℝ × ℝ)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) (hϑ : |(ϑ : ℝ)| < 1)
    {v₀ V_min : ℝ} (hv₀ : 1 ≤ v₀) (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (f_ker : ℤ → ℕ → ℕ → ℕ → ℝ) (fwd : Bool) (S I : Finset (Fin K))
    (x : SymState D cap) :
    let s := x.1
    let M := x.2.1
    ∑ y : SymState D cap,
      symOKernelAbsSector D ν ϑ (edgeKernelGoodOf D f_ker p3 fwd) S I x y *
        (v₀ ^ y.2.1.card / v₀ ^ M.card) ≤
    if vertexOK D p3 s then
      v₀ ^ S.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ I.card *
        (((J + 1 : ℝ) ^ K)⁻¹ *
          ∑ idx : Fin K → Fin (J + 1),
            ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
              ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                let Dval := D_of_idx D s.2 idx
                let bval := b_of_idx D s.2 idx
                let aval := ∏ i : Fin K, (a i).1
                let detv := if fwd then det2 s.1.1 z' else det2 z' s.1.1
                let b0 := if fwd then bval else aval
                let a0 := if fwd then aval else bval
                if (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
                    projLineOf (a i).1 z'⟩) ∧
                   (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
                  (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
                    |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                    |f_ker detv Dval b0 a0|
                else 0)
    else 0 := by
  classical
  intro s M
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le zero_lt_one hv₀
  have h1mϑ_pos : 0 < 1 - |(ϑ : ℝ)| := by linarith
  by_cases hok_s : vertexOK D p3 s
  · rw [if_pos hok_s]
    have hstep1 :
        ∑ y : SymState D cap,
          symOKernelAbsSector D ν ϑ (edgeKernelGoodOf D f_ker p3 fwd) S I x y *
            (v₀ ^ y.2.1.card / v₀ ^ M.card) ≤
        ∑ t : D.State,
          |edgeKernelGoodOf D f_ker p3 fwd s t| *
            ∑ dep ∈ (stateList D s \ stateList D t).powerset.filter (fun dep => dep.image D.bandOf = S),
              ∑ ret ∈ (stateList D t \ stateList D s).powerset.filter (fun ret => ret.image D.bandOf = I),
                if ∀ p ∈ ret, 1 ≤ M.count ⟨p, stateLine D t p⟩ then
                  v₀ ^ dep.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ ret.card *
                    (∏ p ∈ (stateList D t \ stateList D s) \ ret, |ν p|)
                else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum (fun t _ => ?_)
      have hterm_le : ∀ M' : SymMem D cap,
          symOKernelAbsSector D ν ϑ (edgeKernelGoodOf D f_ker p3 fwd) S I x (t, M') *
            (v₀ ^ M'.1.card / v₀ ^ M.card) ≤
          |edgeKernelGoodOf D f_ker p3 fwd s t| *
            ∑ dep ∈ (stateList D s \ stateList D t).powerset.filter (fun dep => dep.image D.bandOf = S),
              ∑ ret ∈ (stateList D t \ stateList D s).powerset.filter (fun ret => ret.image D.bandOf = I),
                if (∀ p ∈ ret, 1 ≤ M.count ⟨p, stateLine D t p⟩) ∧
                   (M + tokMultiset D (stateLine D s) dep) - tokMultiset D (stateLine D t) ret = M'.1 then
                  v₀ ^ dep.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ ret.card *
                    (∏ p ∈ (stateList D t \ stateList D s) \ ret, |ν p|)
                else 0 := by
        intro M'
        unfold symOKernelAbsSector
        dsimp only
        split_ifs with hline
        · rw [mul_assoc, Finset.sum_mul]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun dep hdep => ?_)) (abs_nonneg _)
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun ret hret => ?_)
          split_ifs with hc
          · have hdep_sub : dep ⊆ stateList D s \ stateList D t := Finset.mem_powerset.mp (Finset.mem_filter.mp hdep).1
            have hret_sub : ret ⊆ stateList D t \ stateList D s := Finset.mem_powerset.mp (Finset.mem_filter.mp hret).1
            have hdisj : Disjoint dep ret := by
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              exact (Finset.mem_sdiff.mp (hdep_sub hp1)).2 (Finset.mem_sdiff.mp (hret_sub hp2)).1
            have hϑ_bd := prod_count_mul_theta_pow_le D hϑ (stateLine D s) (stateLine D t)
              M M'.1 dep ret hdisj hc.2
            have hV_bd : (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) ≤ V_min⁻¹ ^ ret.card := by
              calc
                (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|)
                    ≤ ∏ _p ∈ ret, V_min⁻¹ := by
                      refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p _ => ?_)
                      have hVp_pos : 0 < (D.V_primeUnit p : ℝ) := D.hV_band_pos (D.bandOf p)
                      have hVp_ge : V_min ≤ (D.V_primeUnit p : ℝ) := hVmin (D.bandOf p)
                      change |((D.V_primeUnit p : ℝ))⁻¹| ≤ V_min⁻¹
                      rw [abs_of_pos (inv_pos.mpr hVp_pos)]
                      exact inv_anti₀ hVmin_pos hVp_ge
                _ = V_min⁻¹ ^ ret.card := Finset.prod_const _
            have hv_ratio : v₀ ^ M'.1.card / v₀ ^ M.card ≤ v₀ ^ dep.card := by
              have hcard_le : M'.1.card ≤ M.card + dep.card := by
                rw [← hc.2]
                exact (Multiset.card_le_card (Multiset.sub_le_self _ _)).trans
                  (by rw [Multiset.card_add, card_tokMultiset])
              rw [div_le_iff₀ (pow_pos hv₀_pos _), ← pow_add]
              exact pow_le_pow_right₀ hv₀ (add_comm M.card dep.card ▸ hcard_le)
            have h12 :
                (∏ p ∈ ret, (M.count ⟨p, stateLine D t p⟩ : ℝ)) *
                  |(ϑ : ℝ)| ^ ((M.filter (fun u => u.2 = stateLine D s u.1)).card +
                    (M'.1.filter (fun u => u.2 = stateLine D t u.1)).card) *
                  (∏ p ∈ ret, |(((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)|) ≤
                (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ ret.card := by
              have hmul := mul_le_mul hϑ_bd hV_bd
                (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
              have hrhs : (1 / (1 - |(ϑ : ℝ)|)) ^ ret.card * V_min⁻¹ ^ ret.card =
                  (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ ret.card := by
                rw [← mul_pow]; congr 1; field_simp [ne_of_gt h1mϑ_pos, ne_of_gt hVmin_pos]
              rwa [hrhs] at hmul
            have hprod_nn : 0 ≤ ∏ p ∈ (stateList D t \ stateList D s) \ ret, |ν p| :=
              Finset.prod_nonneg (fun _ _ => abs_nonneg _)
            have h3 := mul_le_mul_of_nonneg_right h12 hprod_nn
            have h4 := mul_le_mul h3 hv_ratio (by positivity) (mul_nonneg (by positivity) hprod_nn)
            linarith
          · rw [zero_mul]
        · rw [zero_mul]
          refine mul_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ?_)))
          split_ifs
          · exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
              (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
          · exact le_rfl
      calc
        ∑ M' : SymMem D cap,
            symOKernelAbsSector D ν ϑ (edgeKernelGoodOf D f_ker p3 fwd) S I x (t, M') *
              (v₀ ^ M'.1.card / v₀ ^ M.card)
            ≤ ∑ M' : SymMem D cap, |edgeKernelGoodOf D f_ker p3 fwd s t| *
                ∑ dep ∈ (stateList D s \ stateList D t).powerset.filter (fun dep => dep.image D.bandOf = S),
                  ∑ ret ∈ (stateList D t \ stateList D s).powerset.filter (fun ret => ret.image D.bandOf = I),
                    if (∀ p ∈ ret, 1 ≤ M.count ⟨p, stateLine D t p⟩) ∧
                       (M + tokMultiset D (stateLine D s) dep) - tokMultiset D (stateLine D t) ret = M'.1 then
                      v₀ ^ dep.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ ret.card *
                        (∏ p ∈ (stateList D t \ stateList D s) \ ret, |ν p|)
                    else 0 := Finset.sum_le_sum (fun M' _ => hterm_le M')
        _ = |edgeKernelGoodOf D f_ker p3 fwd s t| *
              ∑ dep ∈ (stateList D s \ stateList D t).powerset.filter (fun dep => dep.image D.bandOf = S),
                ∑ ret ∈ (stateList D t \ stateList D s).powerset.filter (fun ret => ret.image D.bandOf = I),
                  ∑ M' : SymMem D cap,
                    if (∀ p ∈ ret, 1 ≤ M.count ⟨p, stateLine D t p⟩) ∧
                       (M + tokMultiset D (stateLine D s) dep) - tokMultiset D (stateLine D t) ret = M'.1 then
                      v₀ ^ dep.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ ret.card *
                        (∏ p ∈ (stateList D t \ stateList D s) \ ret, |ν p|)
                    else 0 := by
              rw [← Finset.mul_sum]; congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun dep _ => Finset.sum_comm)
        _ ≤ |edgeKernelGoodOf D f_ker p3 fwd s t| *
              ∑ dep ∈ (stateList D s \ stateList D t).powerset.filter (fun dep => dep.image D.bandOf = S),
                ∑ ret ∈ (stateList D t \ stateList D s).powerset.filter (fun ret => ret.image D.bandOf = I),
                  if ∀ p ∈ ret, 1 ≤ M.count ⟨p, stateLine D t p⟩ then
                    v₀ ^ dep.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ ret.card *
                      (∏ p ∈ (stateList D t \ stateList D s) \ ret, |ν p|)
                  else 0 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun dep _ => Finset.sum_le_sum (fun ret _ => ?_))) (abs_nonneg _)
              by_cases hall : ∀ p ∈ ret, 1 ≤ M.count ⟨p, stateLine D t p⟩
              · rw [if_pos hall]
                let M_tgt := (M + tokMultiset D (stateLine D s) dep) - tokMultiset D (stateLine D t) ret
                by_cases hcap : M_tgt.card ≤ cap
                · have hsingle :
                      (∑ M' : SymMem D cap,
                        if (∀ p ∈ ret, 1 ≤ M.count ⟨p, stateLine D t p⟩) ∧ M_tgt = M'.1 then
                          v₀ ^ dep.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ ret.card *
                            (∏ p ∈ (stateList D t \ stateList D s) \ ret, |ν p|)
                        else 0) =
                      v₀ ^ dep.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ ret.card *
                        (∏ p ∈ (stateList D t \ stateList D s) \ ret, |ν p|) := by
                    rw [Finset.sum_eq_single (⟨M_tgt, hcap⟩ : SymMem D cap)]
                    · rw [if_pos ⟨hall, rfl⟩]
                    · intro M' _ hne; rw [if_neg (fun h => hne (Subtype.ext h.2.symm))]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  exact le_of_eq hsingle
                · have h0 : ∀ M' : SymMem D cap, M_tgt ≠ M'.1 := fun M' heq => hcap (heq ▸ M'.2)
                  rw [Finset.sum_eq_zero (fun M' _ => if_neg (fun h => h0 M' h.2))]
                  exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
                    (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
              · rw [if_neg hall, Finset.sum_eq_zero (fun _ _ => if_neg (fun h => hall h.1))]
    let coeff_st (t : D.State) : ℝ :=
      ∑ dep ∈ (stateList D s \ stateList D t).powerset.filter (fun dep => dep.image D.bandOf = S),
        ∑ ret ∈ (stateList D t \ stateList D s).powerset.filter (fun ret => ret.image D.bandOf = I),
          if ∀ p ∈ ret, 1 ≤ M.count ⟨p, stateLine D t p⟩ then
            v₀ ^ dep.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ ret.card *
              (∏ p ∈ (stateList D t \ stateList D s) \ ret, |ν p|)
          else 0
    have hcoeff_nn : ∀ t : D.State, 0 ≤ coeff_st t := fun t =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by
        split_ifs
        · exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
        · exact le_rfl))
    have hK_tri : ∀ t : D.State,
        |edgeKernelGoodOf D f_ker p3 fwd s t| ≤
          if refPositionOK (D.N : ℝ) D.U D.V t.1.1 p3 then
            ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
              ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
                |if fwd then
                  rawEdgeOf D f_ker (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)
                 else
                  rawEdgeOf D f_ker (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)|
          else 0 := by
      intro t
      unfold edgeKernelGoodOf
      by_cases hok_t : vertexOK D p3 t
      · rw [if_pos ⟨hok_s, hok_t⟩, if_pos hok_t.1]
        unfold symRawEdgeOf
        have hfac_nn : 0 ≤ (((((J + 1).factorial : ℝ) ^ K)⁻¹) ^ 2) := sq_nonneg _
        cases fwd
        · simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_nonneg hfac_nn]
          rw [Finset.sum_comm]
          exact mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)))
            hfac_nn
        · simp only [↓reduceIte, abs_mul, abs_of_nonneg hfac_nn]
          exact mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)))
            hfac_nn
      · rw [if_neg (fun h => hok_t h.2), abs_zero]
        by_cases hr : refPositionOK (D.N : ℝ) D.U D.V t.1.1 p3
        · rw [if_pos hr]
          exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
        · rw [if_neg hr]
    have hfixed_perms := symOKernelAbsSector_fixed_perms_eq D p3 ν ϑ (v₀ := v₀) (V_min := V_min) f_ker fwd S I x
    calc
      ∑ y : SymState D cap,
          symOKernelAbsSector D ν ϑ (edgeKernelGoodOf D f_ker p3 fwd) S I x y *
            (v₀ ^ y.2.1.card / v₀ ^ M.card)
          ≤ ∑ t : D.State, |edgeKernelGoodOf D f_ker p3 fwd s t| * coeff_st t := hstep1
      _ ≤ ∑ t : D.State,
            (if refPositionOK (D.N : ℝ) D.U D.V t.1.1 p3 then
              ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
                ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
                  |if fwd then
                    rawEdgeOf D f_ker (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)
                   else
                    rawEdgeOf D f_ker (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)|
             else 0) * coeff_st t :=
            Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_right (hK_tri t) (hcoeff_nn t))
      _ = ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
            ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
              ∑ t : D.State,
                if refPositionOK (D.N : ℝ) D.U D.V t.1.1 p3 then
                  |if fwd then
                    rawEdgeOf D f_ker (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)
                   else
                    rawEdgeOf D f_ker (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)| * coeff_st t
                else 0 := by
            have hpull : ∀ t : D.State,
                (if refPositionOK (D.N : ℝ) D.U D.V t.1.1 p3 then
                  ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
                    ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
                      |if fwd then
                        rawEdgeOf D f_ker (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)
                       else
                        rawEdgeOf D f_ker (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)|
                 else 0) * coeff_st t =
                ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
                  ∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
                    if refPositionOK (D.N : ℝ) D.U D.V t.1.1 p3 then
                      |if fwd then
                        rawEdgeOf D f_ker (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)
                       else
                        rawEdgeOf D f_ker (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)| * coeff_st t
                    else 0 := by
              intro t
              by_cases hr : refPositionOK (D.N : ℝ) D.U D.V t.1.1 p3
              · conv_lhs => rw [if_pos hr]
                conv_rhs => simp only [if_pos hr]
                rw [mul_assoc, Finset.sum_mul]
                congr 1; refine Finset.sum_congr rfl (fun _ _ => Finset.sum_mul _ _ _)
              · conv_lhs => rw [if_neg hr]
                conv_rhs => simp only [if_neg hr]
                simp
            simp_rw [hpull, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun σ₁ _ => Finset.sum_comm)
      _ = v₀ ^ S.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ I.card *
            (((((J + 1).factorial : ℝ) ^ K)⁻¹) *
              ∑ σ₁ : DyadOperatorData.PermK K J,
                ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
                  ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                    let idx := fun i => σ₁ i (Fin.last J)
                    let Dval := D_of_idx D s.2 idx
                    let bval := b_of_idx D s.2 idx
                    let aval := ∏ i : Fin K, (a i).1
                    let detv := if fwd then det2 s.1.1 z' else det2 z' s.1.1
                    let b0 := if fwd then bval else aval
                    let a0 := if fwd then aval else bval
                    if (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
                        projLineOf (a i).1 z'⟩) ∧
                       (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
                      (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
                        |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                        |f_ker detv Dval b0 a0|
                    else 0) := by
            have hrew_all :
                (∑ σ₁ : DyadOperatorData.PermK K J, ∑ σ₂ : DyadOperatorData.PermK K J,
                  ∑ t : D.State,
                    if refPositionOK (D.N : ℝ) D.U D.V t.1.1 p3 then
                      |if fwd then
                        rawEdgeOf D f_ker (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)
                       else
                        rawEdgeOf D f_ker (t.1, D.permAct σ₂ t.2) (s.1, D.permAct σ₁ s.2)| * coeff_st t
                    else 0) =
                ∑ σ₁ : DyadOperatorData.PermK K J, ∑ _σ₂ : DyadOperatorData.PermK K J,
                  v₀ ^ S.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ I.card *
                    ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
                      ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                        let idx := fun i => σ₁ i (Fin.last J)
                        let Dval := D_of_idx D s.2 idx
                        let bval := b_of_idx D s.2 idx
                        let aval := ∏ i : Fin K, (a i).1
                        let detv := if fwd then det2 s.1.1 z' else det2 z' s.1.1
                        let b0 := if fwd then bval else aval
                        let a0 := if fwd then aval else bval
                        if (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
                            projLineOf (a i).1 z'⟩) ∧
                           (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
                          (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
                            |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                            |f_ker detv Dval b0 a0|
                        else 0 :=
              Finset.sum_congr rfl (fun σ₁ _ => Finset.sum_congr rfl (fun σ₂ _ => hfixed_perms σ₁ σ₂))
            rw [hrew_all]
            have hcard_perm : (Fintype.card (DyadOperatorData.PermK K J) : ℝ) = ((J + 1).factorial : ℝ) ^ K := by
              simp [DyadOperatorData.PermK, Fintype.card_perm, Fintype.card_fin]
            have hne_fac : (((J + 1).factorial : ℝ) ^ K) ≠ 0 :=
              pow_ne_zero K (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
            simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_perm, ← Finset.mul_sum]
            field_simp [hne_fac]
      _ = _ := by
            congr 1
            exact avg_permK_eq_avg_lastIdx (K := K) (J := J)
              (fun idx =>
                ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
                  ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                    let Dval := D_of_idx D s.2 idx
                    let bval := b_of_idx D s.2 idx
                    let aval := ∏ i : Fin K, (a i).1
                    let detv := if fwd then det2 s.1.1 z' else det2 z' s.1.1
                    let b0 := if fwd then bval else aval
                    let a0 := if fwd then aval else bval
                    if (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
                        projLineOf (a i).1 z'⟩) ∧
                       (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
                      (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
                        |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                        |f_ker detv Dval b0 a0|
                    else 0)
  · rw [if_neg hok_s]
    have h0 : ∀ y : SymState D cap,
        symOKernelAbsSector D ν ϑ (edgeKernelGoodOf D f_ker p3 fwd) S I x y = 0 := by
      intro y
      unfold symOKernelAbsSector edgeKernelGoodOf
      dsimp only
      have hnv : ¬ (vertexOK D p3 x.1 ∧ vertexOK D p3 y.1) := fun h => hok_s h.1
      rw [if_neg hnv]
      by_cases hl : ∀ p ∈ stateList D x.1 ∩ stateList D y.1, stateLine D x.1 p = stateLine D y.1 p
      · rw [if_pos hl, abs_zero, zero_mul]
      · rw [if_neg hl]
    rw [Finset.sum_eq_zero (fun y _ => by rw [h0 y, zero_mul])]

/-- Indicator raw kernel function `f_ind`. -/
def f_ker_ind (D : DyadOperatorData K J) : ℤ → ℕ → ℕ → ℕ → ℝ :=
  fun detv Dval bval aval =>
    let t' := detv / (Dval : ℤ)
    (D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
      D.ψ₁ ((t' : ℝ) / D.Y) * (if t' - (bval : ℤ) + (aval : ℤ) = 0 then (1 : ℝ) else 0)

lemma edgeKernelGoodInd_eq_of {R : ℕ} (p3 : ℝ × ℝ × ℝ) (k : Fin (2 * R)) (s t : D.State) :
    edgeKernelGoodInd D p3 k s t = edgeKernelGoodOf D (f_ker_ind D) p3 (k.1 % 2 == 0) s t := by
  classical
  unfold edgeKernelGoodInd edgeKernelGoodOf symPureGeomKernelInd symRawEdgeOf pureGeomKernelInd rawEdgeOf f_ker_ind
  by_cases he : k.1 % 2 = 0 <;> simp [he]

lemma flip_edgeKernelGoodInd_eq_of {R : ℕ} (p3 : ℝ × ℝ × ℝ) (k : Fin (2 * R)) (s t : D.State) :
    edgeKernelGoodInd D p3 k t s = edgeKernelGoodOf D (f_ker_ind D) p3 (!(k.1 % 2 == 0)) s t := by
  classical
  unfold edgeKernelGoodInd edgeKernelGoodOf symPureGeomKernelInd symRawEdgeOf pureGeomKernelInd rawEdgeOf f_ker_ind
  by_cases he : k.1 % 2 = 0 <;> simp [he, and_comm]

/-- Key algebraic identity for `f_ker_ind` in BOTH `fwd = true` and `fwd = false`:
whenever `Dval ∣ detv`, `d₀ ≤ Dval`, and `f_ker_ind detv Dval b0 a0 ≠ 0`, we have:
1. `det2 z z' = (prodAllPrimes p : ℤ) - (Dval : ℤ) * (aval : ℤ)`, and
2. `|f_ker_ind detv Dval b0 a0| ≤ M_ψ₀ ^ 2 * M_ψ₁`! -/
private lemma f_ker_ind_det_and_bound
    {M_ψ₀ M_ψ₁ : ℝ} (hψ₀ : ∀ t, |D.ψ₀ t| ≤ M_ψ₀) (hψ₁ : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (p : D.PrimeList) (idx : Fin K → Fin (J + 1)) (aval : ℕ) (z z' : ℤ × ℤ) (fwd : Bool)
    (hdvd : (D_of_idx D p idx : ℤ) ∣ (if fwd then det2 z z' else det2 z' z))
    (hD_lo : D.d₀ ≤ (D_of_idx D p idx : ℝ)) :
    let Dval := D_of_idx D p idx
    let bval := b_of_idx D p idx
    let detv := if fwd then det2 z z' else det2 z' z
    let b0 := if fwd then bval else aval
    let a0 := if fwd then aval else bval
    |f_ker_ind D detv Dval b0 a0| ≤
      if det2 z z' = (prodAllPrimes D p : ℤ) - (Dval : ℤ) * (aval : ℤ) then M_ψ₀ ^ 2 * M_ψ₁ else 0 := by
  intro Dval bval detv b0 a0
  have hD_pos : (0 : ℝ) < (Dval : ℝ) := lt_of_lt_of_le D.hd₀_pos hD_lo
  have hmul_Db : (Dval : ℤ) * (bval : ℤ) = (prodAllPrimes D p : ℤ) := by
    exact_mod_cast D_of_idx_mul_b_eq_prodAllPrimes D p idx
  have hdet_iff : detv / (Dval : ℤ) - (b0 : ℤ) + (a0 : ℤ) = 0 ↔
      det2 z z' = (prodAllPrimes D p : ℤ) - (Dval : ℤ) * (aval : ℤ) := by
    have hmul := Int.mul_ediv_cancel' hdvd
    have hD_ne : (Dval : ℤ) ≠ 0 := by
      have : 0 < Dval := by exact_mod_cast hD_pos
      exact Int.natCast_ne_zero.mpr (ne_of_gt this)
    cases fwd
    · simp only [detv, b0, a0, Bool.false_eq_true, ↓reduceIte] at hmul ⊢
      have hneg : det2 z' z = -det2 z z' := by unfold det2; ring
      rw [hneg] at hmul
      constructor
      · intro h0
        have h1 : (Dval : ℤ) * (det2 z' z / (Dval : ℤ) - (aval : ℤ) + (bval : ℤ)) = 0 := by
          rw [h0, mul_zero]
        rw [mul_add, mul_sub, hneg, hmul, hmul_Db] at h1
        linarith
      · intro heq
        apply mul_left_cancel₀ hD_ne
        rw [mul_zero, mul_add, mul_sub, hneg, hmul, hmul_Db, heq]; ring
    · simp only [detv, b0, a0, ↓reduceIte] at hmul ⊢
      constructor
      · intro h0
        have h1 : (Dval : ℤ) * (det2 z z' / (Dval : ℤ) - (bval : ℤ) + (aval : ℤ)) = 0 := by
          rw [h0, mul_zero]
        rw [mul_add, mul_sub, hmul, hmul_Db] at h1
        linarith
      · intro heq
        apply mul_left_cancel₀ hD_ne
        rw [mul_zero, mul_add, mul_sub, hmul, hmul_Db, heq]; ring
  unfold f_ker_ind
  dsimp only
  by_cases h0 : detv / (Dval : ℤ) - (b0 : ℤ) + (a0 : ℤ) = 0
  · rw [if_pos h0, if_pos (hdet_iff.mp h0), mul_one,
      abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos D.hd₀_pos hD_pos)]
    have hd0_le : D.d₀ / (Dval : ℝ) ≤ 1 := (div_le_one hD_pos).mpr hD_lo
    have hM0_nn : 0 ≤ M_ψ₀ := (abs_nonneg _).trans (hψ₀ 0)
    have hM1_nn : 0 ≤ M_ψ₁ := (abs_nonneg _).trans (hψ₁ 0)
    have h1 : D.d₀ / (Dval : ℝ) * |D.ψ₀ ((a0 : ℝ) / D.Y)| ≤ 1 * M_ψ₀ :=
      mul_le_mul hd0_le (hψ₀ ((a0 : ℝ) / D.Y)) (abs_nonneg _) zero_le_one
    have h2 : (D.d₀ / (Dval : ℝ) * |D.ψ₀ ((a0 : ℝ) / D.Y)|) * |D.ψ₀ ((b0 : ℝ) / D.Y)| ≤ M_ψ₀ * M_ψ₀ :=
      mul_le_mul (by linarith) (hψ₀ ((b0 : ℝ) / D.Y)) (abs_nonneg _) hM0_nn
    have h3 : ((D.d₀ / (Dval : ℝ) * |D.ψ₀ ((a0 : ℝ) / D.Y)|) * |D.ψ₀ ((b0 : ℝ) / D.Y)|) *
        |D.ψ₁ (((detv / (Dval : ℤ) : ℤ) : ℝ) / D.Y)| ≤ (M_ψ₀ * M_ψ₀) * M_ψ₁ :=
      mul_le_mul h2 (hψ₁ (((detv / (Dval : ℤ) : ℤ) : ℝ) / D.Y)) (abs_nonneg _) (mul_nonneg hM0_nn hM0_nn)
    nlinarith
  · rw [if_neg h0, if_neg (mt hdet_iff.mpr h0), mul_zero, abs_zero]

/-- **Indicator Sector Row-Sum Bound for `I = ∅` (`paper/main.tex` line 658):**
gives the `O_{K, ρ}(1)` bound `16 * M_ψ₀^2 * M_ψ₁ * v₀^K * S_band^K` uniformly in `S` and `fwd`! -/
theorem ind_row_sum_empty_le {cap : ℕ} (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) (hϑ : |(ϑ : ℝ)| < 1)
    {v₀ V_min M_ψ₀ M_ψ₁ S_band : ℝ}
    (hv₀ : 1 ≤ v₀) (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hψ₀ : ∀ t, |D.ψ₀ t| ≤ M_ψ₀) (hψ₁ : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band) (fwd : Bool) (S : Finset (Fin K)) (x : SymState D cap) :
    ∑ y : SymState D cap,
      symOKernelAbsSector D ν ϑ (edgeKernelGoodOf D (f_ker_ind D) p3 fwd) S ∅ x y *
        (v₀ ^ y.2.1.card / v₀ ^ x.2.1.card) ≤
      16 * M_ψ₀ ^ 2 * M_ψ₁ * v₀ ^ K * S_band ^ K := by
  classical
  have hM0_nn : 0 ≤ M_ψ₀ := (abs_nonneg _).trans (hψ₀ 0)
  have hM1_nn : 0 ≤ M_ψ₁ := (abs_nonneg _).trans (hψ₁ 0)
  have hred := symOKernelAbsSector_row_sum_le_avg_idx D p3 ν ϑ hϑ hv₀ hVmin_pos hVmin
    (f_ker_ind D) fwd S ∅ x
  refine hred.trans ?_
  by_cases hok_s : vertexOK D p3 x.1
  · rw [if_pos hok_s, Finset.card_empty, pow_zero, mul_one]
    have hvS : v₀ ^ S.card ≤ v₀ ^ K :=
      pow_le_pow_right₀ hv₀ ((Finset.card_le_univ S).trans (by simp))
    have hsum_a_le :
        ∑ a : BandChoice D, ∏ i : Fin K,
          |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩| ≤ S_band ^ K := by
      rw [← Fintype.prod_sum (fun (i : Fin K) (q : {q : ℕ // q ∈ D.P_band i}) =>
        |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|)]
      calc
        ∏ i : Fin K, ∑ q : {q : ℕ // q ∈ D.P_band i},
            |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|
            = ∏ i : Fin K, ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| := by
              refine Finset.prod_congr rfl (fun i _ => ?_)
              refine Finset.sum_bij
                (fun q _ => (⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩ : D.PrimeElt))
                (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
                (fun _ _ _ _ h => by dsimp only at h; exact Subtype.ext (congrArg (fun p : D.PrimeElt => p.1) h))
                (fun p hp => ⟨⟨p.1, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
                (fun _ _ => rfl)
        _ ≤ ∏ _i : Fin K, S_band := Finset.prod_le_prod
              (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (fun i _ => hSband i)
        _ = S_band ^ K := by simp
    let termIdx (idx : Fin K → Fin (J + 1)) : ℝ :=
      ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf x.1.2),
        ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
          let Dval := D_of_idx D x.1.2 idx
          let bval := b_of_idx D x.1.2 idx
          let aval := ∏ i : Fin K, (a i).1
          let detv := if fwd then det2 x.1.1.1 z' else det2 z' x.1.1.1
          let b0 := if fwd then bval else aval
          let a0 := if fwd then aval else bval
          if (∀ i ∈ (∅ : Finset (Fin K)), 1 ≤ x.2.1.count
              ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩, projLineOf (a i).1 z'⟩) ∧
             (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
            (∏ i ∈ (Finset.univ : Finset (Fin K)) \ ∅,
              |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
              |f_ker_ind D detv Dval b0 a0|
          else 0
    have hidx_le : ∀ idx : Fin K → Fin (J + 1), termIdx idx ≤ 16 * M_ψ₀ ^ 2 * M_ψ₁ * S_band ^ K := by
      intro idx
      dsimp only [termIdx]
      calc
        _ ≤ ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf x.1.2),
              (∏ i : Fin K, |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
              (16 * M_ψ₀ ^ 2 * M_ψ₁) := by
              refine Finset.sum_le_sum (fun a _ => ?_)
              let m : ℤ := (prodAllPrimes D x.1.2 : ℤ) - (D_of_idx D x.1.2 idx : ℤ) * ((∏ i : Fin K, (a i).1 : ℕ) : ℤ)
              calc
                ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3), _
                    ≤ ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                        if det2 x.1.1.1 z' = m then
                          (∏ i : Fin K, |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                            (M_ψ₀ ^ 2 * M_ψ₁)
                        else 0 := by
                      refine Finset.sum_le_sum (fun z' _ => ?_)
                      dsimp only
                      by_cases hc : (∀ i ∈ (∅ : Finset (Fin K)), 1 ≤ x.2.1.count
                          ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩, projLineOf (a i).1 z'⟩) ∧
                          (D_of_idx D x.1.2 idx : ℤ) ∣ (if fwd then det2 x.1.1.1 z' else det2 z' x.1.1.1) ∧
                          D.d₀ ≤ (D_of_idx D x.1.2 idx : ℝ) ∧ (D_of_idx D x.1.2 idx : ℝ) < 2 * D.d₀
                      · rw [if_pos hc, Finset.sdiff_empty]
                        have hfb := f_ker_ind_det_and_bound D hψ₀ hψ₁ x.1.2 idx (∏ i : Fin K, (a i).1)
                          x.1.1.1 z' fwd hc.2.1 hc.2.2.1
                        dsimp only at hfb
                        by_cases hm : det2 x.1.1.1 z' = m
                        · conv_rhs => rw [if_pos hm]
                          rw [if_pos hm] at hfb
                          exact mul_le_mul_of_nonneg_left hfb (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
                        · conv_rhs => rw [if_neg hm]
                          rw [if_neg hm] at hfb
                          have h0 : |f_ker_ind D (if fwd then det2 x.1.1.1 z' else det2 z' x.1.1.1)
                              (D_of_idx D x.1.2 idx) (if fwd then b_of_idx D x.1.2 idx else ∏ i, (a i).1)
                              (if fwd then ∏ i, (a i).1 else b_of_idx D x.1.2 idx)| = 0 :=
                            le_antisymm hfb (abs_nonneg _)
                          rw [h0, mul_zero]
                      · rw [if_neg hc]
                        by_cases hm : det2 x.1.1.1 z' = m
                        · rw [if_pos hm]
                          exact mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
                        · rw [if_neg hm]
                _ = ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧ det2 x.1.1.1 z' = m)).card : ℝ) *
                      ((∏ i : Fin K, |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                        (M_ψ₀ ^ 2 * M_ψ₁)) := by
                      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
                _ ≤ 16 * ((∏ i : Fin K, |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                      (M_ψ₀ ^ 2 * M_ψ₁)) :=
                      mul_le_mul_of_nonneg_right (card_det2_eq_of_refPositionOK_le_16 D hp3 x.1.1.2 hok_s.1 m)
                        (mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity))
                _ = (∏ i : Fin K, |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                      (16 * M_ψ₀ ^ 2 * M_ψ₁) := by ring
        _ ≤ ∑ a : BandChoice D,
              (∏ i : Fin K, |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
              (16 * M_ψ₀ ^ 2 * M_ψ₁) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity))
        _ = (∑ a : BandChoice D, ∏ i : Fin K,
              |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) * (16 * M_ψ₀ ^ 2 * M_ψ₁) :=
              (Finset.sum_mul ..).symm
        _ ≤ S_band ^ K * (16 * M_ψ₀ ^ 2 * M_ψ₁) := mul_le_mul_of_nonneg_right hsum_a_le (by positivity)
        _ = 16 * M_ψ₀ ^ 2 * M_ψ₁ * S_band ^ K := by ring
    have havg_le :
        (((J + 1 : ℝ) ^ K)⁻¹ * ∑ idx : Fin K → Fin (J + 1), termIdx idx) ≤
          16 * M_ψ₀ ^ 2 * M_ψ₁ * S_band ^ K := by
      have hsum_le := Finset.sum_le_sum (fun idx (_ : idx ∈ Finset.univ) => hidx_le idx)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow] at hsum_le
      have hpos : (0 : ℝ) < ((J + 1 : ℝ) ^ K) := by positivity
      calc
        (((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1), termIdx idx
            ≤ (((J + 1 : ℝ) ^ K)⁻¹) * (((J + 1 : ℝ) ^ K) * (16 * M_ψ₀ ^ 2 * M_ψ₁ * S_band ^ K)) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le) (by positivity)
        _ = 16 * M_ψ₀ ^ 2 * M_ψ₁ * S_band ^ K := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
    calc
      v₀ ^ S.card * ((((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1), termIdx idx)
          ≤ v₀ ^ K * (16 * M_ψ₀ ^ 2 * M_ψ₁ * S_band ^ K) :=
            mul_le_mul hvS havg_le
              (mul_nonneg (by positivity) (Finset.sum_nonneg (fun idx _ =>
                Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun z' _ => by
                  dsimp only
                  by_cases hc : (∀ i ∈ (∅ : Finset (Fin K)), 1 ≤ x.2.1.count
                      ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩, projLineOf (a i).1 z'⟩) ∧
                      (D_of_idx D x.1.2 idx : ℤ) ∣ (if fwd then det2 x.1.1.1 z' else det2 z' x.1.1.1) ∧
                      D.d₀ ≤ (D_of_idx D x.1.2 idx : ℝ) ∧ (D_of_idx D x.1.2 idx : ℝ) < 2 * D.d₀
                  · rw [if_pos hc]; exact mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (abs_nonneg _)
                  · rw [if_neg hc])))))
              (by positivity)
      _ = 16 * M_ψ₀ ^ 2 * M_ψ₁ * v₀ ^ K * S_band ^ K := by ring
  · rw [if_neg hok_s]; positivity

/-- Helper: `distZ ((m : ℝ) * Int.fract r) = distZ ((m : ℝ) * r)` for any integer `m` and real `r`. -/
private lemma distZ_mul_fract (m : ℤ) (r : ℝ) :
    distZ ((m : ℝ) * Int.fract r) = distZ ((m : ℝ) * r) := by
  have hdiff : (m : ℝ) * r - (m : ℝ) * Int.fract r = (m : ℝ) * (⌊r⌋ : ℝ) := by
    unfold Int.fract; ring
  apply le_antisymm
  · calc
      distZ ((m : ℝ) * Int.fract r)
          ≤ |(m : ℝ) * Int.fract r - ((round ((m : ℝ) * r) - m * ⌊r⌋ : ℤ) : ℝ)| :=
            distZ_le_abs_sub_int _ _
      _ = |(m : ℝ) * r - (round ((m : ℝ) * r) : ℝ)| := by
            congr 1; push_cast; linarith
      _ = distZ ((m : ℝ) * r) := rfl
  · calc
      distZ ((m : ℝ) * r)
          ≤ |(m : ℝ) * r - ((round ((m : ℝ) * Int.fract r) + m * ⌊r⌋ : ℤ) : ℝ)| :=
            distZ_le_abs_sub_int _ _
      _ = |(m : ℝ) * Int.fract r - (round ((m : ℝ) * Int.fract r) : ℝ)| := by
            congr 1; push_cast; linarith
      _ = distZ ((m : ℝ) * Int.fract r) := rfl

/-- **Good-State Unique-Product Separation for `O_j^{(ind)}` (`paper/main.tex` line 658):**
for a fixed state `s = (z, p)` (`refPositionOK`), distinguished returning token `u_* = ⟨p_*, ℓ_*⟩`
(`p_* ∉ D.primesOf p`), and non-exceptional fresh product `T_f` (`Int.fract r̃ ∉ badPairSet gd_DZ T_f δ`),
AT MOST ONE pair `(idx, q_rest)` (`q_rest` in `I.erase i_*` disjoint from `primesOf p`) can admit ANY
`refPositionOK` successor `z' ∈ D.Z_box` with `det2 z z' = prodAllPrimes p - D(idx) * p_* * (∏ q_rest) * T_f`
and `projLineOf p_* z' = ℓ_*`! -/
private lemma ind_good_at_most_one_pair {p3 : ℝ × ℝ × ℝ} (hp3 : p3 ∈ box3)
    (s : D.State) (hok_z : refPositionOK (D.N : ℝ) D.U D.V s.1.1 p3)
    (I : Finset (Fin K)) (hI : I.Nonempty)
    (u_star : Tok D) (hu_not : u_star.1.1 ∉ D.primesOf s.2)
    (T_f : ℕ) (gd_DZ : Finset ℤ) (δ : ℝ)
    (hδ_ge : 16 / (u_star.1.1 : ℝ) ≤ δ)
    (hDZ_mem : ∀ (idx : Fin K → Fin (J + 1))
        (q_rest : ∀ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, {q : ℕ // q ∈ D.P_band i.1}),
      ((D_of_idx D s.2 idx * ∏ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, (q_rest i).1 : ℕ) : ℤ) ∈ gd_DZ)
    (hgood_Tf : Int.fract (tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2) ∉
      badPairSet gd_DZ (T_f : ℤ) δ)
    (idx₁ idx₂ : Fin K → Fin (J + 1))
    (q₁ q₂ : ∀ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, {q : ℕ // q ∈ D.P_band i.1})
    (hnot₁ : ∀ i, (q₁ i).1 ∉ D.primesOf s.2)
    (z'₁ z'₂ : ℤ × ℤ)
    (hz'₁_box : z'₁ ∈ D.Z_box) (hz'₂_box : z'₂ ∈ D.Z_box)
    (hz'₁_ok : refPositionOK (D.N : ℝ) D.U D.V z'₁ p3)
    (hz'₂_ok : refPositionOK (D.N : ℝ) D.U D.V z'₂ p3)
    (hdet₁ : det2 s.1.1 z'₁ = (prodAllPrimes D s.2 : ℤ) -
      (D_of_idx D s.2 idx₁ : ℤ) * (u_star.1.1 : ℤ) *
      ((∏ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, (q₁ i).1 : ℕ) : ℤ) * (T_f : ℤ))
    (hdet₂ : det2 s.1.1 z'₂ = (prodAllPrimes D s.2 : ℤ) -
      (D_of_idx D s.2 idx₂ : ℤ) * (u_star.1.1 : ℤ) *
      ((∏ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, (q₂ i).1 : ℕ) : ℤ) * (T_f : ℤ))
    (hline₁ : projLineOf u_star.1.1 z'₁ = u_star.2)
    (hline₂ : projLineOf u_star.1.1 z'₂ = u_star.2) :
    idx₁ = idx₂ ∧ q₁ = q₂ := by
  let p_s : ℕ := u_star.1.1
  have hp_s : Nat.Prime p_s := D.mem_P_all_prime u_star.1.2
  let v_s : ℤ × ℤ := lineVecOf p_s u_star.2
  have hv_spec := lineVecOf_spec hp_s u_star.2
  let z := s.1.1
  let w := D.w_comp z
  have hdet1 : det2 z w = 1 := D.hw_det z s.1.2
  let DZ₁_n : ℕ := D_of_idx D s.2 idx₁ * ∏ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, (q₁ i).1
  let DZ₂_n : ℕ := D_of_idx D s.2 idx₂ * ∏ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, (q₂ i).1
  let j₁ : ℤ := (prodAllPrimes D s.2 : ℤ) - (p_s : ℤ) * (DZ₁_n : ℤ) * (T_f : ℤ)
  let j₂ : ℤ := (prodAllPrimes D s.2 : ℤ) - (p_s : ℤ) * (DZ₂_n : ℤ) * (T_f : ℤ)
  have hj₁_eq : det2 z z'₁ = j₁ := by
    dsimp only [j₁, DZ₁_n, p_s, z]; rw [hdet₁]; push_cast; ring
  have hj₂_eq : det2 z z'₂ = j₂ := by
    dsimp only [j₂, DZ₂_n, p_s, z]; rw [hdet₂]; push_cast; ring
  have hndvd_j₁ : ¬ (p_s : ℤ) ∣ j₁ := by
    intro hdvd
    have hprod_dvd : (p_s : ℤ) ∣ (prodAllPrimes D s.2 : ℤ) := by
      have hid : (prodAllPrimes D s.2 : ℤ) = j₁ + (p_s : ℤ) * ((DZ₁_n : ℤ) * (T_f : ℤ)) := by
        dsimp [j₁]; ring
      rw [hid]; exact dvd_add hdvd (dvd_mul_right _ _)
    exact not_dvd_prodAllPrimes_of_not_mem D s.2 hp_s hu_not (Int.natCast_dvd_natCast.mp hprod_dvd)
  let h₁ : ℤ := det2 z'₁ w
  let h₂ : ℤ := det2 z'₂ w
  have hc₁ := cramer_decomp_of_det_one hdet1 z'₁
  have hc₂ := cramer_decomp_of_det_one hdet1 z'₂
  have hz₁_eq : z'₁ = (j₁ * w.1 + h₁ * z.1, j₁ * w.2 + h₁ * z.2) :=
    Prod.ext (by rw [← hj₁_eq]; exact hc₁.1) (by rw [← hj₁_eq]; exact hc₁.2)
  have hz₂_eq : z'₂ = (j₂ * w.1 + h₂ * z.1, j₂ * w.2 + h₂ * z.2) :=
    Prod.ext (by rw [← hj₂_eq]; exact hc₂.1) (by rw [← hj₂_eq]; exact hc₂.2)
  have hdvd_v₁ : (p_s : ℤ) ∣ det2 z'₁ v_s := (hv_spec.2 z'₁ (D.hZ_prim z'₁ hz'₁_box)).mp hline₁
  have hdvd_v₂ : (p_s : ℤ) ∣ det2 z'₂ v_s := (hv_spec.2 z'₂ (D.hZ_prim z'₂ hz'₂_box)).mp hline₂
  have haff := affine_line_unique_residue hp_s z w v_s hdet1 hv_spec.1 j₁ hndvd_j₁
  have hndvd_zv : ¬ (p_s : ℤ) ∣ det2 z v_s := by
    intro hdvd_zv
    exact haff.1 hdvd_zv h₁ (by dsimp only; rw [← hz₁_eq]; exact hdvd_v₁)
  have hdvd_v₂_shift : (p_s : ℤ) ∣ det2 (j₁ * w.1 + h₂ * z.1, j₁ * w.2 + h₂ * z.2) v_s := by
    have hdiff : det2 (j₁ * w.1 + h₂ * z.1, j₁ * w.2 + h₂ * z.2) v_s - det2 z'₂ v_s =
        (p_s : ℤ) * (((DZ₂_n : ℤ) - (DZ₁_n : ℤ)) * (T_f : ℤ) * det2 w v_s) := by
      rw [hz₂_eq]; dsimp only [det2, j₁, j₂]; ring
    have hsum : det2 (j₁ * w.1 + h₂ * z.1, j₁ * w.2 + h₂ * z.2) v_s =
        det2 z'₂ v_s + (p_s : ℤ) * (((DZ₂_n : ℤ) - (DZ₁_n : ℤ)) * (T_f : ℤ) * det2 w v_s) := by
      linarith
    rw [hsum]
    exact dvd_add hdvd_v₂ (dvd_mul_right _ _)
  have hdvd_h : (p_s : ℤ) ∣ (h₁ - h₂) :=
    haff.2 hndvd_zv h₁ h₂ (by dsimp only; rw [← hz₁_eq]; exact hdvd_v₁) hdvd_v₂_shift
  rcases hdvd_h with ⟨n_diff, hn_diff⟩
  have htz_pos : 0 < tau' p3.2.2 z := by linarith [(tau'_bounds_of_refPositionOK D hp3 hok_z).1]
  have hrat₁ := tau'_ratio_bounds_of_refPositionOK D hp3 hok_z hz'₁_ok
  have hrat₂ := tau'_ratio_bounds_of_refPositionOK D hp3 hok_z hz'₂_ok
  have hcr₁' := tau'_div_eq_cramer hdet1 p3.2.2 (ne_of_gt htz_pos) (z' := z'₁)
  have hcr₂' := tau'_div_eq_cramer hdet1 p3.2.2 (ne_of_gt htz_pos) (z' := z'₂)
  rw [hj₁_eq] at hcr₁'; rw [hj₂_eq] at hcr₂'
  have hh₁_eq : h₁ = h₂ + (p_s : ℤ) * n_diff := by linarith
  have hh₂_eq : h₂ = h₂ + (p_s : ℤ) * 0 := by ring
  have hwin₁ : 1 / 16 ≤ ((h₂ + (p_s : ℤ) * n_diff : ℤ) : ℝ) +
      (((prodAllPrimes D s.2 : ℤ) - (p_s : ℤ) * (DZ₁_n : ℤ) * (T_f : ℤ) : ℤ) : ℝ) *
        tau'_ratio z w p3.2.2 ∧
      ((h₂ + (p_s : ℤ) * n_diff : ℤ) : ℝ) +
      (((prodAllPrimes D s.2 : ℤ) - (p_s : ℤ) * (DZ₁_n : ℤ) * (T_f : ℤ) : ℤ) : ℝ) *
        tau'_ratio z w p3.2.2 ≤ 16 := by
    rw [← hh₁_eq]; change 1 / 16 ≤ (h₁ : ℝ) + (j₁ : ℝ) * tau'_ratio z w p3.2.2 ∧ _; rw [← hcr₁']; exact hrat₁
  have hwin₂ : 1 / 16 ≤ ((h₂ + (p_s : ℤ) * 0 : ℤ) : ℝ) +
      (((prodAllPrimes D s.2 : ℤ) - (p_s : ℤ) * (DZ₂_n : ℤ) * (T_f : ℤ) : ℤ) : ℝ) *
        tau'_ratio z w p3.2.2 ∧
      ((h₂ + (p_s : ℤ) * 0 : ℤ) : ℝ) +
      (((prodAllPrimes D s.2 : ℤ) - (p_s : ℤ) * (DZ₂_n : ℤ) * (T_f : ℤ) : ℤ) : ℝ) *
        tau'_ratio z w p3.2.2 ≤ 16 := by
    rw [← hh₂_eq]; change 1 / 16 ≤ (h₂ : ℝ) + (j₂ : ℝ) * tau'_ratio z w p3.2.2 ∧ _; rw [← hcr₂']; exact hrat₂
  have hsep := (window_separation_lt_16_div_p hp_s.pos (prodAllPrimes D s.2 : ℤ) (T_f : ℤ)
    h₂ (DZ₁_n : ℤ) (DZ₂_n : ℤ) n_diff 0 (tau'_ratio z w p3.2.2) hwin₁ hwin₂).2
  have hDZ_eq : DZ₁_n = DZ₂_n := by
    by_contra hne
    apply hgood_Tf
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (DZ₁_n : ℤ), hDZ_mem idx₁ q₁,
      (DZ₂_n : ℤ), hDZ_mem idx₂ q₂, by exact_mod_cast hne, ?_⟩
    rw [distZ_mul_fract]
    have hrew : ((((DZ₁_n : ℤ) - (DZ₂_n : ℤ)) * (T_f : ℤ) : ℤ) : ℝ) * tau'_ratio z w p3.2.2 =
        (((DZ₁_n : ℤ) - (DZ₂_n : ℤ) : ℤ) : ℝ) * ((T_f : ℤ) : ℝ) * tau'_ratio z w p3.2.2 := by
      push_cast; ring
    rw [hrew]
    exact (le_of_lt hsep).trans hδ_ge
  exact D_of_idx_mul_prod_injective D s.2 (I.erase (I.max' hI)) idx₁ idx₂ q₁ q₂ hnot₁ hDZ_eq

open Classical in
/-- Shared inner indicator count for `ind_row_sum_nonempty_le`. -/
private noncomputable def indInnerCnt {cap : ℕ} (p3 : ℝ × ℝ × ℝ)
    (I : Finset (Fin K)) (hI : I.Nonempty) (x : SymState D cap) (T_f : ℕ)
    (idx : Fin K → Fin (J + 1)) (qs : {q : ℕ // q ∈ D.P_band (I.max' hI)})
    (qr : ∀ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, {q : ℕ // q ∈ D.P_band i.1}) : ℝ :=
  if qs.1 ∉ D.primesOf x.1.2 ∧ (∀ i, (qr i).1 ∉ D.primesOf x.1.2) then
    ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
      if (1 ≤ x.2.1.count ⟨⟨qs.1, Finset.mem_biUnion.mpr ⟨I.max' hI, Finset.mem_univ _, qs.2⟩⟩, projLineOf qs.1 z'⟩) ∧
         (∀ i : {i : Fin K // i ∈ I.erase (I.max' hI)},
           1 ≤ x.2.1.count ⟨⟨(qr i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (qr i).2⟩⟩,
             projLineOf (qr i).1 z'⟩) ∧
         det2 x.1.1.1 z' = (prodAllPrimes D x.1.2 : ℤ) - (D_of_idx D x.1.2 idx : ℤ) *
           ((qs.1 * (∏ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, (qr i).1) * T_f : ℕ) : ℤ) then
        (1 : ℝ)
      else 0
  else 0

open Classical in
/-- Helper 1 for `ind_good_innerCnt_le`: for a fixed returning token `u_s`, at most one `(idx, qr)`
contributes, giving `≤ 16` solutions `z'`. -/
private lemma ind_good_u_le {p3 : ℝ × ℝ × ℝ} (hp3 : p3 ∈ box3)
    (I : Finset (Fin K)) (hI : I.Nonempty) (s : D.State)
    (hok_z : refPositionOK (D.N : ℝ) D.U D.V s.1.1 p3)
    (hgd_DZ : ∀ (idx : Fin K → Fin (J + 1))
        (q_rest : ∀ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, {q : ℕ // q ∈ D.P_band i.1}),
      ((D_of_idx D s.2 idx * ∏ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, (q_rest i).1 : ℕ) : ℤ) ∈
        (D.gd_at (D.primesOf s.2)).DZ I)
    (hgd_δI : ∀ (q : ℕ), q ∈ D.P_band (I.max' hI) →
      16 / (q : ℝ) ≤ (D.gd_at (D.primesOf s.2)).δI I)
    (T_f : ℕ)
    (hgood_Tf : Int.fract (tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2) ∉
      badPairSet ((D.gd_at (D.primesOf s.2)).DZ I) (T_f : ℤ) ((D.gd_at (D.primesOf s.2)).δI I))
    (u_s : Tok D) (hu_band : u_s.1.1 ∈ D.P_band (I.max' hI)) (hu_not : u_s.1.1 ∉ D.primesOf s.2) :
    let R_I : Finset (Fin K) := I.erase (I.max' hI)
    let T_rest := ∀ i : {i : Fin K // i ∈ R_I}, {q : ℕ // q ∈ D.P_band i.1}
    (∑ p_iq : (Fin K → Fin (J + 1)) × T_rest,
      if ∀ i, (p_iq.2 i).1 ∉ D.primesOf s.2 then
        ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
          projLineOf u_s.1.1 z' = u_s.2 ∧
          det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
            (D_of_idx D s.2 p_iq.1 : ℤ) * (u_s.1.1 : ℤ) *
            ((∏ i : {i : Fin K // i ∈ R_I}, (p_iq.2 i).1 : ℕ) : ℤ) * (T_f : ℤ))).card : ℝ)
      else 0) ≤ 16 := by
  classical
  intro R_I T_rest
  let gd := D.gd_at (D.primesOf s.2)
  let term (p_iq : (Fin K → Fin (J + 1)) × T_rest) : ℝ :=
    if ∀ i, (p_iq.2 i).1 ∉ D.primesOf s.2 then
      ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
        projLineOf u_s.1.1 z' = u_s.2 ∧
        det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
          (D_of_idx D s.2 p_iq.1 : ℤ) * (u_s.1.1 : ℤ) *
          ((∏ i : {i : Fin K // i ∈ R_I}, (p_iq.2 i).1 : ℕ) : ℤ) * (T_f : ℤ))).card : ℝ)
    else 0
  change (∑ p_iq : (Fin K → Fin (J + 1)) × T_rest, term p_iq) ≤ 16
  by_cases hex : ∃ p₀ : (Fin K → Fin (J + 1)) × T_rest, term p₀ ≠ 0
  · rcases hex with ⟨p₀, hp₀⟩
    have h0_not : ∀ i, (p₀.2 i).1 ∉ D.primesOf s.2 := by
      by_contra h; exact hp₀ (by dsimp only [term]; rw [if_neg h])
    have h0_ne : (D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
        projLineOf u_s.1.1 z' = u_s.2 ∧
        det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
          (D_of_idx D s.2 p₀.1 : ℤ) * (u_s.1.1 : ℤ) *
          ((∏ i : {i : Fin K // i ∈ R_I}, (p₀.2 i).1 : ℕ) : ℤ) * (T_f : ℤ))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp; apply hp₀; dsimp only [term]; rw [if_pos h0_not, hemp]; simp
    rcases h0_ne with ⟨z'₀, hz'₀⟩
    have hz'₀_f := Finset.mem_filter.mp hz'₀
    have hsum_single : ∑ p_iq : (Fin K → Fin (J + 1)) × T_rest, term p_iq = term p₀ := by
      refine Finset.sum_eq_single p₀ (fun p₁ _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_contra hp₁
      have h1_not : ∀ i, (p₁.2 i).1 ∉ D.primesOf s.2 := by
        by_contra h; exact hp₁ (by dsimp only [term]; rw [if_neg h])
      have h1_ne : (D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
          projLineOf u_s.1.1 z' = u_s.2 ∧
          det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
            (D_of_idx D s.2 p₁.1 : ℤ) * (u_s.1.1 : ℤ) *
            ((∏ i : {i : Fin K // i ∈ R_I}, (p₁.2 i).1 : ℕ) : ℤ) * (T_f : ℤ))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp; apply hp₁; dsimp only [term]; rw [if_pos h1_not, hemp]; simp
      rcases h1_ne with ⟨z'₁, hz'₁⟩
      have hz'₁_f := Finset.mem_filter.mp hz'₁
      have heq_p := ind_good_at_most_one_pair D hp3 s hok_z I hI u_s hu_not
        T_f (gd.DZ I) (gd.δI I) (hgd_δI u_s.1.1 hu_band) hgd_DZ hgood_Tf
        p₀.1 p₁.1 p₀.2 p₁.2 h0_not z'₀ z'₁ hz'₀_f.1 hz'₁_f.1
        hz'₀_f.2.1 hz'₁_f.2.1 hz'₀_f.2.2.2 hz'₁_f.2.2.2 hz'₀_f.2.2.1 hz'₁_f.2.2.1
      exact hne (Prod.ext heq_p.1.symm heq_p.2.symm)
    rw [hsum_single]
    dsimp only [term]; rw [if_pos h0_not]
    have hsub : D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
          projLineOf u_s.1.1 z' = u_s.2 ∧
          det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
            (D_of_idx D s.2 p₀.1 : ℤ) * (u_s.1.1 : ℤ) *
            ((∏ i : {i : Fin K // i ∈ R_I}, (p₀.2 i).1 : ℕ) : ℤ) * (T_f : ℤ)) ⊆
        D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
          det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
            (D_of_idx D s.2 p₀.1 : ℤ) * (u_s.1.1 : ℤ) *
            ((∏ i : {i : Fin K // i ∈ R_I}, (p₀.2 i).1 : ℕ) : ℤ) * (T_f : ℤ)) :=
      fun z' hz' => by
        have h := Finset.mem_filter.mp hz'
        exact Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.2⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_det2_eq_of_refPositionOK_le_16 D hp3 s.1.2 hok_z _)
  · push Not at hex
    rw [Finset.sum_eq_zero (fun p _ => hex p)]; norm_num

/-- Helper 2 for `ind_row_sum_nonempty_le`: on a non-exceptional fresh choice `T_f`,
collapses the `(idx, qs, qr)` sum of `indInnerCnt` to `≤ 16 * cap / (J + 1)^K`! -/
private lemma ind_good_innerCnt_le {cap : ℕ} {p3 : ℝ × ℝ × ℝ} (hp3 : p3 ∈ box3)
    (I : Finset (Fin K)) (hI : I.Nonempty) (x : SymState D cap)
    (hok_z : refPositionOK (D.N : ℝ) D.U D.V x.1.1.1 p3)
    (hgd_DZ : ∀ (idx : Fin K → Fin (J + 1))
        (q_rest : ∀ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, {q : ℕ // q ∈ D.P_band i.1}),
      ((D_of_idx D x.1.2 idx * ∏ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, (q_rest i).1 : ℕ) : ℤ) ∈
        (D.gd_at (D.primesOf x.1.2)).DZ I)
    (hgd_δI : ∀ (q : ℕ), q ∈ D.P_band (I.max' hI) →
      16 / (q : ℝ) ≤ (D.gd_at (D.primesOf x.1.2)).δI I)
    (T_f : ℕ)
    (hgood_Tf : Int.fract (tau'_ratio x.1.1.1 (D.w_comp x.1.1.1) p3.2.2) ∉
      badPairSet ((D.gd_at (D.primesOf x.1.2)).DZ I) (T_f : ℤ) ((D.gd_at (D.primesOf x.1.2)).δI I)) :
    (((J + 1 : ℝ) ^ K)⁻¹) *
      ∑ idx : Fin K → Fin (J + 1),
        ∑ qs : {q : ℕ // q ∈ D.P_band (I.max' hI)},
          ∑ qr : ∀ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, {q : ℕ // q ∈ D.P_band i.1},
            indInnerCnt D p3 I hI x T_f idx qs qr ≤
    16 * ((cap : ℝ) / ((J + 1 : ℝ) ^ K)) := by
  classical
  let s := x.1
  let M := x.2.1
  let i_s : Fin K := I.max' hI
  let R_I : Finset (Fin K) := I.erase i_s
  let T_star := {q : ℕ // q ∈ D.P_band i_s}
  let T_rest := ∀ i : {i : Fin K // i ∈ R_I}, {q : ℕ // q ∈ D.P_band i.1}
  let M_tok_star : Finset (Tok D) := M.toFinset.filter (fun u => u.1.1 ∈ D.P_band i_s ∧ u.1.1 ∉ D.primesOf s.2)
  have hM_star_card : (M_tok_star.card : ℝ) ≤ (cap : ℝ) :=
    Nat.cast_le.mpr (((Finset.card_le_card (Finset.filter_subset _ _)).trans (Multiset.toFinset_card_le M)).trans x.2.2)
  let g_cnt (idx : Fin K → Fin (J + 1)) (qr : T_rest) (u_s : Tok D) : ℝ :=
    if ∀ i, (qr i).1 ∉ D.primesOf s.2 then
      ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
        projLineOf u_s.1.1 z' = u_s.2 ∧
        det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
          (D_of_idx D s.2 idx : ℤ) * (u_s.1.1 : ℤ) *
          ((∏ i : {i : Fin K // i ∈ R_I}, (qr i).1 : ℕ) : ℤ) * (T_f : ℤ))).card : ℝ)
    else 0
  have hstep_qs : ∀ idx : Fin K → Fin (J + 1), ∀ qr : T_rest,
      ∑ qs : T_star, indInnerCnt D p3 I hI x T_f idx qs qr ≤ ∑ u_s ∈ M_tok_star, g_cnt idx qr u_s := by
    intro idx qr
    dsimp only [g_cnt]
    by_cases hqr_not : ∀ i, (qr i).1 ∉ D.primesOf s.2
    · rw [show (∑ u_s ∈ M_tok_star, if ∀ i, (qr i).1 ∉ D.primesOf s.2 then _ else 0) =
          ∑ u_s ∈ M_tok_star,
            ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
              if projLineOf u_s.1.1 z' = u_s.2 ∧
                 det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
                   (D_of_idx D s.2 idx : ℤ) * (u_s.1.1 : ℤ) *
                   ((∏ i : {i : Fin K // i ∈ R_I}, (qr i).1 : ℕ) : ℤ) * (T_f : ℤ) then (1 : ℝ) else 0 from by
        refine Finset.sum_congr rfl (fun u_s _ => ?_)
        rw [if_pos hqr_not, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]]
      rw [Finset.sum_comm]
      have hlhs_rew :
          ∑ qs : T_star, indInnerCnt D p3 I hI x T_f idx qs qr =
            ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
              ∑ qs : T_star,
                if qs.1 ∉ D.primesOf s.2 ∧
                   (1 ≤ M.count ⟨⟨qs.1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, qs.2⟩⟩, projLineOf qs.1 z'⟩) ∧
                   (∀ i : {i : Fin K // i ∈ R_I},
                     1 ≤ M.count ⟨⟨(qr i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (qr i).2⟩⟩,
                       projLineOf (qr i).1 z'⟩) ∧
                   det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
                     (D_of_idx D s.2 idx : ℤ) *
                     ((qs.1 * (∏ i : {i : Fin K // i ∈ R_I}, (qr i).1) * T_f : ℕ) : ℤ) then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun qs _ => ?_)
        unfold indInnerCnt
        by_cases hqs : qs.1 ∉ D.primesOf s.2
        · rw [if_pos ⟨hqs, hqr_not⟩]
          refine Finset.sum_congr rfl (fun z' _ => by simp only [hqs, not_false_eq_true, true_and]; rfl)
        · rw [if_neg (fun h => hqs h.1)]
          symm; exact Finset.sum_eq_zero (fun z' _ => by simp only [hqs, false_and, ↓reduceIte])
      rw [hlhs_rew]
      refine Finset.sum_le_sum (fun z' _ => ?_)
      let f_tok : T_star → Tok D := fun qs =>
        ⟨⟨qs.1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, qs.2⟩⟩, projLineOf qs.1 z'⟩
      have hf_inj : Function.Injective f_tok := fun q₁ q₂ h => Subtype.ext (congrArg (fun u => u.1.1) h)
      let S_qs := (Finset.univ : Finset T_star).filter (fun qs =>
        qs.1 ∉ D.primesOf s.2 ∧
        (1 ≤ M.count (f_tok qs)) ∧
        (∀ i : {i : Fin K // i ∈ R_I},
          1 ≤ M.count ⟨⟨(qr i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (qr i).2⟩⟩,
            projLineOf (qr i).1 z'⟩) ∧
        det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
          (D_of_idx D s.2 idx : ℤ) *
          ((qs.1 * (∏ i : {i : Fin K // i ∈ R_I}, (qr i).1) * T_f : ℕ) : ℤ))
      rw [← Finset.sum_filter]
      change (∑ _qs ∈ S_qs, (1 : ℝ)) ≤ _
      rw [← Finset.sum_image (f := fun _ : Tok D => (1 : ℝ)) (g := f_tok) (fun _ _ _ _ h => hf_inj h)]
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le_one)
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨qs, hqs, rfl⟩
      have hq := (Finset.mem_filter.mp hqs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        (Multiset.count_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hq.2.1)), qs.2, hq.1⟩, rfl, ?_⟩
      rw [hq.2.2.2]; push_cast; ring
    · have h0 : ∀ qs : T_star, indInnerCnt D p3 I hI x T_f idx qs qr = 0 := fun qs => by
        unfold indInnerCnt; rw [if_neg (fun h => hqr_not h.2)]
      rw [Finset.sum_eq_zero (fun qs _ => h0 qs), Finset.sum_eq_zero (fun _ _ => if_neg hqr_not)]
  have hsplit_u :
      ∑ idx : Fin K → Fin (J + 1), ∑ qs : T_star, ∑ qr : T_rest, indInnerCnt D p3 I hI x T_f idx qs qr ≤
      ∑ u_s ∈ M_tok_star, ∑ p_iq : (Fin K → Fin (J + 1)) × T_rest, g_cnt p_iq.1 p_iq.2 u_s := by
    calc
      ∑ idx : Fin K → Fin (J + 1), ∑ qs : T_star, ∑ qr : T_rest, indInnerCnt D p3 I hI x T_f idx qs qr
          = ∑ idx : Fin K → Fin (J + 1), ∑ qr : T_rest, ∑ qs : T_star, indInnerCnt D p3 I hI x T_f idx qs qr :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ ≤ ∑ idx : Fin K → Fin (J + 1), ∑ qr : T_rest, ∑ u_s ∈ M_tok_star, g_cnt idx qr u_s :=
            Finset.sum_le_sum (fun idx _ => Finset.sum_le_sum (fun qr _ => hstep_qs idx qr))
      _ = ∑ idx : Fin K → Fin (J + 1), ∑ u_s ∈ M_tok_star, ∑ qr : T_rest, g_cnt idx qr u_s :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ u_s ∈ M_tok_star, ∑ idx : Fin K → Fin (J + 1), ∑ qr : T_rest, g_cnt idx qr u_s :=
            Finset.sum_comm
      _ = ∑ u_s ∈ M_tok_star, ∑ p_iq : (Fin K → Fin (J + 1)) × T_rest, g_cnt p_iq.1 p_iq.2 u_s := by
            simp_rw [Fintype.sum_prod_type]
  have htot :
      ∑ idx : Fin K → Fin (J + 1), ∑ qs : T_star, ∑ qr : T_rest, indInnerCnt D p3 I hI x T_f idx qs qr ≤
        16 * (cap : ℝ) := by
    calc
      _ ≤ ∑ _u_s ∈ M_tok_star, (16 : ℝ) := hsplit_u.trans (Finset.sum_le_sum (fun u_s hu_s =>
            ind_good_u_le D hp3 I hI s hok_z hgd_DZ hgd_δI T_f hgood_Tf u_s
              (Finset.mem_filter.mp hu_s).2.1 (Finset.mem_filter.mp hu_s).2.2))
      _ = (M_tok_star.card : ℝ) * 16 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (cap : ℝ) * 16 := mul_le_mul_of_nonneg_right hM_star_card (by norm_num)
      _ = 16 * (cap : ℝ) := by ring
  calc
    (((J + 1 : ℝ) ^ K)⁻¹) *
        ∑ idx : Fin K → Fin (J + 1), ∑ qs : T_star, ∑ qr : T_rest, indInnerCnt D p3 I hI x T_f idx qs qr
        ≤ (((J + 1 : ℝ) ^ K)⁻¹) * (16 * (cap : ℝ)) := mul_le_mul_of_nonneg_left htot (by positivity)
    _ = 16 * ((cap : ℝ) / ((J + 1 : ℝ) ^ K)) := by ring

/-- **Indicator Sector Row-Sum Bound for `I.Nonempty` (`paper/main.tex` line 658):**
proves the exact LWW `(4.131)–(4.132)` saving
`C_ind * (cap / (J + 1)^K + cap^K * C_wI * ε_exc)` uniformly in `S`, `I.Nonempty`, and `fwd`! -/
theorem ind_row_sum_nonempty_le {cap : ℕ} (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) (hϑ : |(ϑ : ℝ)| < 1)
    {v₀ V_min M_ψ₀ M_ψ₁ S_band C_wI ε_exc : ℝ}
    (hv₀ : 1 ≤ v₀) (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hψ₀ : ∀ t, |D.ψ₀ t| ≤ M_ψ₀) (hψ₁ : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band) (hCwI : 0 ≤ C_wI) (hε_nn : 0 ≤ ε_exc)
    (I : Finset (Fin K)) (hI : I.Nonempty)
    (hgd_DZ : ∀ (p : D.PrimeList) (idx : Fin K → Fin (J + 1))
        (q_rest : ∀ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, {q : ℕ // q ∈ D.P_band i.1}),
      ((D_of_idx D p idx * ∏ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, (q_rest i).1 : ℕ) : ℤ) ∈
        (D.gd_at (D.primesOf p)).DZ I)
    (hgd_Tf : ∀ (p : D.PrimeList)
        (a_free : ∀ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K)) \ I}, {q : ℕ // q ∈ D.P_band i.1}),
      ((∏ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K)) \ I}, (a_free i).1 : ℕ) : ℤ) ∈
        (D.gd_at (D.primesOf p)).Tf I ∧
      (∏ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K)) \ I},
        |ν ⟨(a_free i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (a_free i).2⟩⟩|) ≤
        C_wI * (D.gd_at (D.primesOf p)).wI I
          ((∏ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K)) \ I}, (a_free i).1 : ℕ) : ℤ))
    (hgd_δI : ∀ (p : D.PrimeList) (q : ℕ), q ∈ D.P_band (I.max' hI) →
      16 / (q : ℝ) ≤ (D.gd_at (D.primesOf p)).δI I)
    (hgd_ηI : ∀ (p : D.PrimeList), (D.gd_at (D.primesOf p)).ηI I ≤ ε_exc)
    (fwd : Bool) (S : Finset (Fin K)) (x : SymState D cap) :
    ∑ y : SymState D cap,
      symOKernelAbsSector D ν ϑ (edgeKernelGoodOf D (f_ker_ind D) p3 fwd) S I x y *
        (v₀ ^ y.2.1.card / v₀ ^ x.2.1.card) ≤
      16 * M_ψ₀ ^ 2 * M_ψ₁ * v₀ ^ K * (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K *
        (((cap : ℝ) / ((J + 1 : ℝ) ^ K)) * (max 1 S_band) ^ K +
          (max 1 (cap : ℝ)) ^ K * C_wI * ε_exc) := by
  classical
  have hM0_nn : 0 ≤ M_ψ₀ := (abs_nonneg _).trans (hψ₀ 0)
  have hM1_nn : 0 ≤ M_ψ₁ := (abs_nonneg _).trans (hψ₁ 0)
  have h1mϑ_pos : 0 < 1 - |(ϑ : ℝ)| := by linarith
  have hred := symOKernelAbsSector_row_sum_le_avg_idx D p3 ν ϑ hϑ hv₀ hVmin_pos hVmin
    (f_ker_ind D) fwd S I x
  refine hred.trans ?_
  by_cases hok_s : vertexOK D p3 x.1
  · rw [if_pos hok_s]
    let s := x.1
    let M := x.2.1
    let i_s : Fin K := I.max' hI
    have hi_s_mem : i_s ∈ I := Finset.max'_mem I hI
    let R_I : Finset (Fin K) := I.erase i_s
    let F_I : Finset (Fin K) := (Finset.univ : Finset (Fin K)) \ I
    let gd := D.gd_at (D.primesOf s.2)
    let r_f : ℝ := Int.fract (tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2)
    let T_star := {q : ℕ // q ∈ D.P_band i_s}
    let T_rest := ∀ i : {i : Fin K // i ∈ R_I}, {q : ℕ // q ∈ D.P_band i.1}
    let T_free := ∀ i : {i : Fin K // i ∈ F_I}, {q : ℕ // q ∈ D.P_band i.1}
    let equivA : BandChoice D ≃ T_star × T_rest × T_free :=
      { toFun := fun a => (a i_s, fun i => a i.1, fun i => a i.1)
        invFun := fun ⟨qs, qr, af⟩ i =>
          if h1 : i = i_s then h1 ▸ qs
          else if h2 : i ∈ I then qr ⟨i, Finset.mem_erase.mpr ⟨h1, h2⟩⟩
          else af ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩
        left_inv := fun a => by
          funext i
          by_cases h1 : i = i_s
          · subst h1; simp
          · by_cases h2 : i ∈ I
            · simp [h1, h2]
            · simp [h1, h2]
        right_inv := fun ⟨qs, qr, af⟩ => by
          refine Prod.ext (by simp) (Prod.ext ?_ ?_)
          · funext ⟨i, hi⟩
            have hne : i ≠ i_s := (Finset.mem_erase.mp hi).1
            have hm : i ∈ I := (Finset.mem_erase.mp hi).2
            simp [hne, hm]
          · funext ⟨i, hi⟩
            have hnm : i ∉ I := (Finset.mem_sdiff.mp hi).2
            have hne : i ≠ i_s := fun h => hnm (h ▸ hi_s_mem)
            simp [hne, hnm] }
    have hprod_split : ∀ a : BandChoice D,
        (∏ i : Fin K, (a i).1) =
          (a i_s).1 * (∏ i : {i : Fin K // i ∈ R_I}, (a i.1).1) *
            (∏ i : {i : Fin K // i ∈ F_I}, (a i.1).1) := by
      intro a
      have hU : (Finset.univ : Finset (Fin K)) = I ∪ F_I := (Finset.union_sdiff_of_subset (Finset.subset_univ I)).symm
      have hd1 : Disjoint I F_I := Finset.disjoint_sdiff
      conv_lhs => rw [hU, Finset.prod_union hd1, ← Finset.mul_prod_erase I (fun i => (a i).1) hi_s_mem]
      rw [Finset.prod_coe_sort R_I (fun i => (a i).1), Finset.prod_coe_sort F_I (fun i => (a i).1)]
    let wFree : T_free → ℝ := fun af =>
      ∏ i : {i : Fin K // i ∈ F_I}, |ν ⟨(af i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (af i).2⟩⟩|
    have hwFree_nn : ∀ af : T_free, 0 ≤ wFree af :=
      fun _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    have hsum_wFree_le : ∑ af : T_free, wFree af ≤ (max 1 S_band) ^ K := by
      rw [← Fintype.prod_sum (fun (i : {i : Fin K // i ∈ F_I}) (q : {q : ℕ // q ∈ D.P_band i.1}) =>
        |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, q.2⟩⟩|)]
      have h1 : (∏ i : {i : Fin K // i ∈ F_I}, ∑ q : {q : ℕ // q ∈ D.P_band i.1},
          |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, q.2⟩⟩|) ≤ S_band ^ F_I.card := by
        calc
          _ = ∏ i : {i : Fin K // i ∈ F_I},
                ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i.1), |ν p| := by
                refine Finset.prod_congr rfl (fun i _ => Finset.sum_bij
                  (fun q _ => (⟨q.1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, q.2⟩⟩ : D.PrimeElt))
                  (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
                  (fun _ _ _ _ h => by dsimp only at h; exact Subtype.ext (congrArg (fun p : D.PrimeElt => p.1) h))
                  (fun p hp => ⟨⟨p.1, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
                  (fun _ _ => rfl))
          _ ≤ ∏ _i : {i : Fin K // i ∈ F_I}, S_band :=
                Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (fun i _ => hSband i.1)
          _ = S_band ^ F_I.card := by simp
      calc
        _ ≤ S_band ^ F_I.card := h1
        _ ≤ (max 1 S_band) ^ F_I.card := pow_le_pow_left₀ hSband_nn (le_max_right _ _) _
        _ ≤ (max 1 S_band) ^ K := pow_le_pow_right₀ (le_max_left 1 S_band)
              ((Finset.card_le_univ F_I).trans (by simp))
    let BadFree : Finset T_free := Finset.univ.filter (fun af =>
      r_f ∈ badPairSet (gd.DZ I) ((∏ i : {i : Fin K // i ∈ F_I}, (af i).1 : ℕ) : ℤ) (gd.δI I))
    have hBadFree_le : ∑ af ∈ BadFree, wFree af ≤ C_wI * ε_exc := by
      have hnot_bad : r_f ∉ gd.badSet := hok_s.2
      have hFI_lt : FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) r_f < ENNReal.ofReal (gd.ηI I) := by
        by_contra hge; push Not at hge
        apply hnot_bad
        right
        exact Set.mem_iUnion₂.mpr ⟨I, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hI, Finset.mem_univ _⟩,
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hge⟩
      have hreal_sum_le :
          ∑ t ∈ (gd.Tf I).filter (fun t => r_f ∈ badPairSet (gd.DZ I) t (gd.δI I)), gd.wI I t ≤ gd.ηI I := by
        have henn :
            ENNReal.ofReal (∑ t ∈ (gd.Tf I).filter (fun t => r_f ∈ badPairSet (gd.DZ I) t (gd.δI I)), gd.wI I t) ≤
            FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) r_f := by
          unfold FI_ennreal
          rw [ENNReal.ofReal_sum_of_nonneg (fun t ht => gd.hw_nn I t (Finset.mem_filter.mp ht).1)]
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum (fun t _ => ?_)
          by_cases hmem : r_f ∈ badPairSet (gd.DZ I) t (gd.δI I)
          · rw [if_pos hmem, Set.indicator_of_mem hmem]
          · rw [if_neg hmem, Set.indicator_of_notMem hmem]
        have hlt := lt_of_le_of_lt henn hFI_lt
        exact le_of_lt ((ENNReal.ofReal_lt_ofReal_iff (gd.hηI I)).mp hlt)
      let prodOf : T_free → ℤ := fun af => ((∏ i : {i : Fin K // i ∈ F_I}, (af i).1 : ℕ) : ℤ)
      have hprod_inj : Function.Injective prodOf :=
        fun af₁ af₂ h => prod_subband_injective D F_I af₁ af₂ (by dsimp only [prodOf] at h; exact_mod_cast h)
      calc
        ∑ af ∈ BadFree, wFree af
            ≤ ∑ af ∈ BadFree, C_wI * gd.wI I (prodOf af) :=
              Finset.sum_le_sum (fun af _ => (hgd_Tf s.2 af).2)
        _ = C_wI * ∑ af ∈ BadFree, gd.wI I (prodOf af) := (Finset.mul_sum ..).symm
        _ = C_wI * ∑ t ∈ BadFree.image prodOf, gd.wI I t := by
              rw [Finset.sum_image (fun _ _ _ _ h => hprod_inj h)]
        _ ≤ C_wI * ∑ t ∈ (gd.Tf I).filter (fun t => r_f ∈ badPairSet (gd.DZ I) t (gd.δI I)), gd.wI I t := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hCwI
              · intro t ht
                rcases Finset.mem_image.mp ht with ⟨af, haf, rfl⟩
                exact Finset.mem_filter.mpr ⟨(hgd_Tf s.2 af).1, (Finset.mem_filter.mp haf).2⟩
              · intro t ht _; exact gd.hw_nn I t (Finset.mem_filter.mp ht).1
        _ ≤ C_wI * gd.ηI I := mul_le_mul_of_nonneg_left hreal_sum_le hCwI
        _ ≤ C_wI * ε_exc := mul_le_mul_of_nonneg_left (hgd_ηI s.2) hCwI
    let innerCnt (af : T_free) (idx : Fin K → Fin (J + 1)) (qs : T_star) (qr : T_rest) : ℝ :=
      indInnerCnt D p3 I hI x (∏ i : {i : Fin K // i ∈ F_I}, (af i).1) idx qs qr
    let termAz (idx : Fin K → Fin (J + 1)) (a : BandChoice D) (z' : ℤ × ℤ) : ℝ :=
      let Dval := D_of_idx D s.2 idx
      let bval := b_of_idx D s.2 idx
      let aval := ∏ i : Fin K, (a i).1
      let detv := if fwd then det2 s.1.1 z' else det2 z' s.1.1
      let b0 := if fwd then bval else aval
      let a0 := if fwd then aval else bval
      if (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
          projLineOf (a i).1 z'⟩) ∧
         (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
        (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
          |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
          |f_ker_ind D detv Dval b0 a0|
      else 0
    have hmain_le :
        (((J + 1 : ℝ) ^ K)⁻¹ *
          ∑ idx : Fin K → Fin (J + 1),
            ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
              ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3), termAz idx a z') ≤
        M_ψ₀ ^ 2 * M_ψ₁ *
          ∑ af : T_free, wFree af *
            ((((J + 1 : ℝ) ^ K)⁻¹) *
              ∑ idx : Fin K → Fin (J + 1), ∑ qs : T_star, ∑ qr : T_rest, innerCnt af idx qs qr) := by
      have hterm_idx : ∀ idx : Fin K → Fin (J + 1),
          (∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
            ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3), termAz idx a z') ≤
          M_ψ₀ ^ 2 * M_ψ₁ * ∑ af : T_free, wFree af * ∑ qs : T_star, ∑ qr : T_rest, innerCnt af idx qs qr := by
        intro idx
        have h1 :
            (∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
              ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3), termAz idx a z') ≤
            ∑ a : BandChoice D,
              M_ψ₀ ^ 2 * M_ψ₁ * wFree (equivA a).2.2 * innerCnt (equivA a).2.2 idx (equivA a).1 (equivA a).2.1 := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum (fun a _ => ?_)
          by_cases hnot : ∀ i : Fin K, (a i).1 ∉ D.primesOf s.2
          · rw [if_pos hnot]
            have heqA : equivA a =
                (a i_s, (fun i : {i : Fin K // i ∈ R_I} => a i.1), (fun i : {i : Fin K // i ∈ F_I} => a i.1)) := rfl
            have hnot_s : (a i_s).1 ∉ D.primesOf s.2 ∧ ∀ i : {i : Fin K // i ∈ R_I}, (a i.1).1 ∉ D.primesOf s.2 :=
              ⟨hnot i_s, fun i => hnot i.1⟩
            rw [heqA]
            dsimp only [innerCnt]; unfold indInnerCnt; rw [if_pos hnot_s, Finset.mul_sum]
            refine Finset.sum_le_sum (fun z' _ => ?_)
            dsimp only [termAz]
            have hprod_eq := hprod_split a
            have hw_eq : (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
                |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) = wFree (fun i => a i.1) := by
              dsimp only [wFree, F_I]
              exact (Finset.prod_coe_sort F_I (fun i =>
                |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|)).symm
            by_cases hc : (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
                projLineOf (a i).1 z'⟩) ∧
                (D_of_idx D s.2 idx : ℤ) ∣ (if fwd then det2 s.1.1 z' else det2 z' s.1.1) ∧
                D.d₀ ≤ (D_of_idx D s.2 idx : ℝ) ∧ (D_of_idx D s.2 idx : ℝ) < 2 * D.d₀
            · rw [if_pos hc, hw_eq]
              have hfb := f_ker_ind_det_and_bound D hψ₀ hψ₁ s.2 idx (∏ i : Fin K, (a i).1)
                s.1.1 z' fwd hc.2.1 hc.2.2.1
              dsimp only at hfb
              by_cases hdet : det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
                  (D_of_idx D s.2 idx : ℤ) * ((∏ i : Fin K, (a i).1 : ℕ) : ℤ)
              · rw [if_pos hdet] at hfb
                have hcond2 : (1 ≤ M.count ⟨⟨(a i_s).1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, (a i_s).2⟩⟩,
                      projLineOf (a i_s).1 z'⟩) ∧
                    (∀ i : {i : Fin K // i ∈ R_I},
                      1 ≤ M.count ⟨⟨(a i.1).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (a i.1).2⟩⟩,
                        projLineOf (a i.1).1 z'⟩) ∧
                    det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
                      (D_of_idx D s.2 idx : ℤ) * (((a i_s).1 * (∏ i : {i : Fin K // i ∈ R_I}, (a i.1).1) *
                        (∏ i : {i : Fin K // i ∈ F_I}, (a i.1).1) : ℕ) : ℤ) :=
                  ⟨hc.1 i_s hi_s_mem, fun i => hc.1 i.1 (Finset.mem_erase.mp i.2).2, hprod_eq ▸ hdet⟩
                conv_rhs => rw [if_pos hcond2, mul_one]
                have hmul := mul_le_mul_of_nonneg_left hfb (hwFree_nn (fun i => a i.1))
                linarith
              · rw [if_neg hdet] at hfb
                have h0 : |f_ker_ind D (if fwd then det2 s.1.1 z' else det2 z' s.1.1)
                    (D_of_idx D s.2 idx) (if fwd then b_of_idx D s.2 idx else ∏ i, (a i).1)
                    (if fwd then ∏ i, (a i).1 else b_of_idx D s.2 idx)| = 0 := le_antisymm hfb (abs_nonneg _)
                rw [h0, mul_zero]
                by_cases hcond2 : (1 ≤ M.count ⟨⟨(a i_s).1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, (a i_s).2⟩⟩,
                      projLineOf (a i_s).1 z'⟩) ∧
                    (∀ i : {i : Fin K // i ∈ R_I},
                      1 ≤ M.count ⟨⟨(a i.1).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (a i.1).2⟩⟩,
                        projLineOf (a i.1).1 z'⟩) ∧
                    det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
                      (D_of_idx D s.2 idx : ℤ) * (((a i_s).1 * (∏ i : {i : Fin K // i ∈ R_I}, (a i.1).1) *
                        (∏ i : {i : Fin K // i ∈ F_I}, (a i.1).1) : ℕ) : ℤ)
                · rw [if_pos hcond2]
                  exact mul_nonneg (mul_nonneg (by positivity) (hwFree_nn _)) zero_le_one
                · rw [if_neg hcond2, mul_zero]
            · rw [if_neg hc]
              by_cases hcond2 : (1 ≤ M.count ⟨⟨(a i_s).1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, (a i_s).2⟩⟩,
                    projLineOf (a i_s).1 z'⟩) ∧
                  (∀ i : {i : Fin K // i ∈ R_I},
                    1 ≤ M.count ⟨⟨(a i.1).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (a i.1).2⟩⟩,
                      projLineOf (a i.1).1 z'⟩) ∧
                  det2 s.1.1 z' = (prodAllPrimes D s.2 : ℤ) -
                    (D_of_idx D s.2 idx : ℤ) * (((a i_s).1 * (∏ i : {i : Fin K // i ∈ R_I}, (a i.1).1) *
                      (∏ i : {i : Fin K // i ∈ F_I}, (a i.1).1) : ℕ) : ℤ)
              · rw [if_pos hcond2]
                exact mul_nonneg (mul_nonneg (by positivity) (hwFree_nn _)) zero_le_one
              · rw [if_neg hcond2, mul_zero]
          · rw [if_neg hnot]
            exact mul_nonneg (mul_nonneg (by positivity) (hwFree_nn _))
              (by dsimp only [innerCnt]; unfold indInnerCnt; split_ifs
                  · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
                  · exact le_rfl)
        refine h1.trans (le_of_eq ?_)
        rw [Fintype.sum_equiv equivA _ (fun p => M_ψ₀ ^ 2 * M_ψ₁ * wFree p.2.2 * innerCnt p.2.2 idx p.1 p.2.1)
          (fun _ => rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun af _ => ?_)
        rw [Finset.sum_comm]
        simp_rw [mul_assoc, ← Finset.mul_sum]
      calc
        (((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1), _
            ≤ (((J + 1 : ℝ) ^ K)⁻¹) *
                ∑ idx : Fin K → Fin (J + 1),
                  M_ψ₀ ^ 2 * M_ψ₁ * ∑ af : T_free, wFree af * ∑ qs : T_star, ∑ qr : T_rest, innerCnt af idx qs qr :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun idx _ => hterm_idx idx)) (by positivity)
        _ = M_ψ₀ ^ 2 * M_ψ₁ *
              ∑ af : T_free, wFree af *
                ((((J + 1 : ℝ) ^ K)⁻¹) *
                  ∑ idx : Fin K → Fin (J + 1), ∑ qs : T_star, ∑ qr : T_rest, innerCnt af idx qs qr) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              rw [← mul_assoc, mul_comm (((J + 1 : ℝ) ^ K)⁻¹), mul_assoc, Finset.mul_sum]
              refine congrArg (M_ψ₀ ^ 2 * M_ψ₁ * ·) (Finset.sum_congr rfl (fun af _ => ?_))
              rw [← Finset.mul_sum]; ring
    have hgood_bound : ∀ af : T_free, af ∉ BadFree →
        (((J + 1 : ℝ) ^ K)⁻¹) *
          ∑ idx : Fin K → Fin (J + 1), ∑ qs : T_star, ∑ qr : T_rest, innerCnt af idx qs qr ≤
        16 * ((cap : ℝ) / ((J + 1 : ℝ) ^ K)) := by
      intro af haf
      have hgood_af : Int.fract (tau'_ratio x.1.1.1 (D.w_comp x.1.1.1) p3.2.2) ∉
          badPairSet ((D.gd_at (D.primesOf x.1.2)).DZ I)
            (((∏ i : {i : Fin K // i ∈ F_I}, (af i).1 : ℕ) : ℤ))
            ((D.gd_at (D.primesOf x.1.2)).δI I) :=
        fun h => haf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact ind_good_innerCnt_le D hp3 I hI x hok_s.1 (hgd_DZ x.1.2) (hgd_δI x.1.2)
        (∏ i : {i : Fin K // i ∈ F_I}, (af i).1) hgood_af
    have hbad_bound : ∀ af : T_free,
        (((J + 1 : ℝ) ^ K)⁻¹) *
          ∑ idx : Fin K → Fin (J + 1), ∑ qs : T_star, ∑ qr : T_rest, innerCnt af idx qs qr ≤
        16 * (max 1 (cap : ℝ)) ^ K := by
      intro af
      let M_primes : Finset ℕ := M.toFinset.image (fun u => u.1.1)
      have hMp_card : M_primes.card ≤ cap :=
        (Finset.card_image_le.trans (Multiset.toFinset_card_le M)).trans x.2.2
      have hidx_crude : ∀ idx : Fin K → Fin (J + 1),
          ∑ qs : T_star, ∑ qr : T_rest, innerCnt af idx qs qr ≤ 16 * (cap : ℝ) ^ I.card := by
        intro idx
        let S_star : Finset T_star := Finset.univ.filter (fun qs => qs.1 ∈ M_primes)
        let S_rest : Finset T_rest := Finset.univ.filter (fun qr => ∀ i, (qr i).1 ∈ M_primes)
        have hS_star_le : S_star.card ≤ cap := by
          have hinj : Set.InjOn (fun qs : T_star => qs.1) (S_star : Set T_star) :=
            fun _ _ _ _ h => Subtype.ext h
          have hsub : S_star.image (fun qs : T_star => qs.1) ⊆ M_primes := by
            intro q hq; rcases Finset.mem_image.mp hq with ⟨qs, hqs, rfl⟩
            exact (Finset.mem_filter.mp hqs).2
          exact (Finset.card_image_of_injOn hinj ▸ Finset.card_le_card hsub).trans hMp_card
        have hS_rest_le : S_rest.card ≤ cap ^ R_I.card := by
          have heq : S_rest = Fintype.piFinset (fun i : {i : Fin K // i ∈ R_I} =>
              (Finset.univ : Finset {q : ℕ // q ∈ D.P_band i.1}).filter (fun q => q.1 ∈ M_primes)) := by
            ext qr; rw [Fintype.mem_piFinset]; simp [S_rest]
          rw [heq, Fintype.card_piFinset]
          calc
            ∏ i : {i : Fin K // i ∈ R_I},
                ((Finset.univ : Finset {q : ℕ // q ∈ D.P_band i.1}).filter (fun q => q.1 ∈ M_primes)).card
                ≤ ∏ _i : {i : Fin K // i ∈ R_I}, cap := by
                  refine Finset.prod_le_prod' (fun i _ => ?_)
                  let Fi := (Finset.univ : Finset {q : ℕ // q ∈ D.P_band i.1}).filter (fun q => q.1 ∈ M_primes)
                  have hinj : Set.InjOn (fun q : {q : ℕ // q ∈ D.P_band i.1} => q.1) (Fi : Set _) :=
                    fun _ _ _ _ h => Subtype.ext h
                  have hsub : Fi.image (fun q => q.1) ⊆ M_primes := by
                    intro q hq; rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
                    exact (Finset.mem_filter.mp hq').2
                  exact (Finset.card_image_of_injOn hinj ▸ Finset.card_le_card hsub).trans hMp_card
            _ = cap ^ R_I.card := by simp
        have hzero_out : ∀ (qs : T_star) (qr : T_rest), (qs ∉ S_star ∨ qr ∉ S_rest) →
            innerCnt af idx qs qr = 0 := by
          intro qs qr hor
          dsimp only [innerCnt]; unfold indInnerCnt
          split_ifs with hnot
          · refine Finset.sum_eq_zero (fun z' _ => ?_)
            rw [if_neg]; intro hc
            rcases hor with hns | hnr
            · apply hns; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ?_⟩
              exact ⟨⟨⟨qs.1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, qs.2⟩⟩, projLineOf qs.1 z'⟩,
                Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hc.1)), rfl⟩
            · apply hnr; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Finset.mem_image.mpr ?_⟩
              exact ⟨⟨⟨(qr i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (qr i).2⟩⟩, projLineOf (qr i).1 z'⟩,
                Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hc.2.1 i))), rfl⟩
          · rfl
        have hinner_16 : ∀ (qs : T_star) (qr : T_rest), innerCnt af idx qs qr ≤ 16 := by
          intro qs qr
          dsimp only [innerCnt]; unfold indInnerCnt
          split_ifs
          · let m : ℤ := (prodAllPrimes D s.2 : ℤ) - (D_of_idx D s.2 idx : ℤ) *
              ((qs.1 * (∏ i : {i : Fin K // i ∈ R_I}, (qr i).1) * (∏ i : {i : Fin K // i ∈ F_I}, (af i).1) : ℕ) : ℤ)
            calc
              _ ≤ ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                    if det2 s.1.1 z' = m then (1 : ℝ) else 0 :=
                  Finset.sum_le_sum (fun z' _ => by
                    by_cases h1 : (1 ≤ M.count ⟨⟨qs.1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, qs.2⟩⟩, projLineOf qs.1 z'⟩) ∧
                        (∀ i : {i : Fin K // i ∈ R_I},
                          1 ≤ M.count ⟨⟨(qr i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (qr i).2⟩⟩,
                            projLineOf (qr i).1 z'⟩) ∧ det2 s.1.1 z' = m
                    · rw [if_pos h1, if_pos h1.2.2]
                    · rw [if_neg h1]
                      by_cases h2 : det2 s.1.1 z' = m
                      · rw [if_pos h2]; exact zero_le_one
                      · rw [if_neg h2])
              _ = ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧ det2 s.1.1 z' = m)).card : ℝ) := by
                  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              _ ≤ 16 := card_det2_eq_of_refPositionOK_le_16 D hp3 s.1.2 hok_s.1 m
          · norm_num
        have hcard_I : I.card = 1 + R_I.card := by
          have := Finset.card_erase_add_one hi_s_mem; dsimp [R_I]; omega
        calc
          ∑ qs : T_star, ∑ qr : T_rest, innerCnt af idx qs qr
              = ∑ qs ∈ S_star, ∑ qr ∈ S_rest, innerCnt af idx qs qr := by
                rw [← Finset.sum_subset (Finset.subset_univ S_star) (fun qs _ hns =>
                  Finset.sum_eq_zero (fun qr _ => hzero_out qs qr (Or.inl hns)))]
                refine Finset.sum_congr rfl (fun qs _ => ?_)
                exact (Finset.sum_subset (Finset.subset_univ S_rest)
                  (fun qr _ hnr => hzero_out qs qr (Or.inr hnr))).symm
          _ ≤ ∑ _qs ∈ S_star, ∑ _qr ∈ S_rest, (16 : ℝ) :=
                Finset.sum_le_sum (fun qs _ => Finset.sum_le_sum (fun qr _ => hinner_16 qs qr))
          _ = 16 * ((S_star.card : ℝ) * (S_rest.card : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 16 * ((cap : ℝ) * (cap : ℝ) ^ R_I.card) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast hS_star_le)
                  (by exact_mod_cast hS_rest_le) (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
          _ = 16 * (cap : ℝ) ^ I.card := by rw [hcard_I, pow_add, pow_one]
      have havg_crude :
          (((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1), ∑ qs : T_star, ∑ qr : T_rest, innerCnt af idx qs qr ≤
            16 * (cap : ℝ) ^ I.card := by
        have hsum_le := Finset.sum_le_sum (fun idx (_ : idx ∈ Finset.univ) => hidx_crude idx)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow] at hsum_le
        have hpos : (0 : ℝ) < ((J + 1 : ℝ) ^ K) := by positivity
        calc
          (((J + 1 : ℝ) ^ K)⁻¹) * _ ≤ (((J + 1 : ℝ) ^ K)⁻¹) * (((J + 1 : ℝ) ^ K) * (16 * (cap : ℝ) ^ I.card)) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le) (by positivity)
          _ = 16 * (cap : ℝ) ^ I.card := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
      calc
        _ ≤ 16 * (cap : ℝ) ^ I.card := havg_crude
        _ ≤ 16 * (max 1 (cap : ℝ)) ^ I.card :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _) (by norm_num)
        _ ≤ 16 * (max 1 (cap : ℝ)) ^ K :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left 1 (cap : ℝ))
              ((Finset.card_le_univ I).trans (by simp))) (by norm_num)
    have hsum_af :
        ∑ af : T_free, wFree af *
          ((((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1), ∑ qs : T_star, ∑ qr : T_rest, innerCnt af idx qs qr) ≤
        16 * (((cap : ℝ) / ((J + 1 : ℝ) ^ K)) * (max 1 S_band) ^ K + (max 1 (cap : ℝ)) ^ K * C_wI * ε_exc) := by
      have hpart : (Finset.univ : Finset T_free) = BadFree ∪ (Finset.univ \ BadFree) :=
        (Finset.union_sdiff_of_subset (Finset.subset_univ BadFree)).symm
      rw [hpart, Finset.sum_union Finset.disjoint_sdiff]
      have h1 :
          ∑ af ∈ BadFree, wFree af *
              ((((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1), ∑ qs : T_star, ∑ qr : T_rest, innerCnt af idx qs qr) ≤
            16 * ((max 1 (cap : ℝ)) ^ K * C_wI * ε_exc) := by
        calc
          _ ≤ ∑ af ∈ BadFree, wFree af * (16 * (max 1 (cap : ℝ)) ^ K) :=
              Finset.sum_le_sum (fun af _ => mul_le_mul_of_nonneg_left (hbad_bound af) (hwFree_nn af))
          _ = (∑ af ∈ BadFree, wFree af) * (16 * (max 1 (cap : ℝ)) ^ K) := (Finset.sum_mul ..).symm
          _ ≤ (C_wI * ε_exc) * (16 * (max 1 (cap : ℝ)) ^ K) :=
              mul_le_mul_of_nonneg_right hBadFree_le (by positivity)
          _ = 16 * ((max 1 (cap : ℝ)) ^ K * C_wI * ε_exc) := by ring
      have h2 :
          ∑ af ∈ Finset.univ \ BadFree, wFree af *
              ((((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1), ∑ qs : T_star, ∑ qr : T_rest, innerCnt af idx qs qr) ≤
            16 * (((cap : ℝ) / ((J + 1 : ℝ) ^ K)) * (max 1 S_band) ^ K) := by
        calc
          _ ≤ ∑ af ∈ Finset.univ \ BadFree, wFree af * (16 * ((cap : ℝ) / ((J + 1 : ℝ) ^ K))) :=
              Finset.sum_le_sum (fun af haf =>
                mul_le_mul_of_nonneg_left (hgood_bound af (Finset.mem_sdiff.mp haf).2) (hwFree_nn af))
          _ = (∑ af ∈ Finset.univ \ BadFree, wFree af) * (16 * ((cap : ℝ) / ((J + 1 : ℝ) ^ K))) :=
              (Finset.sum_mul ..).symm
          _ ≤ (∑ af : T_free, wFree af) * (16 * ((cap : ℝ) / ((J + 1 : ℝ) ^ K))) :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun af _ _ => hwFree_nn af))
                (by positivity)
          _ ≤ (max 1 S_band) ^ K * (16 * ((cap : ℝ) / ((J + 1 : ℝ) ^ K))) :=
              mul_le_mul_of_nonneg_right hsum_wFree_le (by positivity)
          _ = 16 * (((cap : ℝ) / ((J + 1 : ℝ) ^ K)) * (max 1 S_band) ^ K) := by ring
      linarith
    have hvS : v₀ ^ S.card ≤ v₀ ^ K :=
      pow_le_pow_right₀ hv₀ ((Finset.card_le_univ S).trans (by simp))
    have hVI : (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ I.card ≤ (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left 1 _) ((Finset.card_le_univ I).trans (by simp)))
    have hpref_le : v₀ ^ S.card * (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ I.card ≤
        v₀ ^ K * (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K :=
      mul_le_mul hvS hVI (by positivity) (by positivity)
    have hbody_le := hmain_le.trans (mul_le_mul_of_nonneg_left hsum_af (by positivity))
    have hbody_nn : 0 ≤ (((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1),
        ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
          ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
            let Dval := D_of_idx D s.2 idx
            let bval := b_of_idx D s.2 idx
            let aval := ∏ i : Fin K, (a i).1
            let detv := if fwd then det2 s.1.1 z' else det2 z' s.1.1
            let b0 := if fwd then bval else aval
            let a0 := if fwd then aval else bval
            if (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
                projLineOf (a i).1 z'⟩) ∧
               (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
              (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
                |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                |f_ker_ind D detv Dval b0 a0|
            else 0 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun idx _ => Finset.sum_nonneg (fun a _ =>
        Finset.sum_nonneg (fun z' _ => by
          dsimp only
          by_cases hc : (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
              projLineOf (a i).1 z'⟩) ∧
              (D_of_idx D s.2 idx : ℤ) ∣ (if fwd then det2 s.1.1 z' else det2 z' s.1.1) ∧
              D.d₀ ≤ (D_of_idx D s.2 idx : ℝ) ∧ (D_of_idx D s.2 idx : ℝ) < 2 * D.d₀
          · rw [if_pos hc]; exact mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (abs_nonneg _)
          · rw [if_neg hc]))))
    have hfin := mul_le_mul hpref_le hbody_le hbody_nn (by positivity)
    linarith
  · rw [if_neg hok_s]; positivity

/-- **Complete `O_j^{(ind)}` Summed Sector Contraction (`paper/main.tex` lines 658–660):**
sums all `4^K - 1` nonempty transfer sectors `(S, I) ≠ (∅, ∅)` using `symOKernelSector_norm_le`
and `ReturnMomentOperatorBounds.ind_operator_sum_norm_le`! -/
theorem symO_ind_sum_norm_le {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3)
    (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) (ϑ : ℝˣ) (hϑ : |(ϑ : ℝ)| < 1)
    {v₀ V_min M_ψ₀ M_ψ₁ S_band C_wI ε_exc : ℝ}
    (hv₀ : 1 ≤ v₀) (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hψ₀ : ∀ t, |D.ψ₀ t| ≤ M_ψ₀) (hψ₁ : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band) (hCwI : 0 ≤ C_wI) (hε_nn : 0 ≤ ε_exc)
    (hgd_DZ : ∀ (I : Finset (Fin K)) (hI : I.Nonempty) (p : D.PrimeList)
        (idx : Fin K → Fin (J + 1))
        (q_rest : ∀ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, {q : ℕ // q ∈ D.P_band i.1}),
      ((D_of_idx D p idx * ∏ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, (q_rest i).1 : ℕ) : ℤ) ∈
        (D.gd_at (D.primesOf p)).DZ I)
    (hgd_Tf : ∀ (I : Finset (Fin K)) (_hI : I.Nonempty) (p : D.PrimeList)
        (a_free : ∀ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K)) \ I}, {q : ℕ // q ∈ D.P_band i.1}),
      ((∏ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K)) \ I}, (a_free i).1 : ℕ) : ℤ) ∈
        (D.gd_at (D.primesOf p)).Tf I ∧
      (∏ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K)) \ I},
        |ν ⟨(a_free i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (a_free i).2⟩⟩|) ≤
        C_wI * (D.gd_at (D.primesOf p)).wI I
          ((∏ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K)) \ I}, (a_free i).1 : ℕ) : ℤ))
    (hgd_δI : ∀ (I : Finset (Fin K)) (hI : I.Nonempty) (p : D.PrimeList) (q : ℕ),
      q ∈ D.P_band (I.max' hI) → 16 / (q : ℝ) ≤ (D.gd_at (D.primesOf p)).δI I)
    (hgd_ηI : ∀ (I : Finset (Fin K)) (_hI : I.Nonempty) (p : D.PrimeList),
      (D.gd_at (D.primesOf p)).ηI I ≤ ε_exc)
    (k : Fin (2 * R)) (v : SymState D cap → ℂ) :
    let pairs := ((Finset.univ : Finset (Fin K)).powerset ×ˢ
      (Finset.univ : Finset (Fin K)).powerset).filter (fun p => p.1.Nonempty ∨ p.2.Nonempty)
    let C_0 : ℝ := 16 * M_ψ₀ ^ 2 * M_ψ₁ * v₀ ^ K * (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K *
      (max 1 S_band) ^ K
    let ε_K : ℝ := 16 * M_ψ₀ ^ 2 * M_ψ₁ * v₀ ^ K * (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K *
      (((cap : ℝ) / ((J + 1 : ℝ) ^ K)) * (max 1 S_band) ^ K + (max 1 (cap : ℝ)) ^ K * C_wI * ε_exc)
    ∑ p ∈ pairs, wNorm (muSym D ν)
        (kernelOp (symOKernelSector D ν ϑ (edgeKernelGoodInd D p3 k) p.1 p.2) v) ≤
      (4 : ℝ) ^ K * Real.sqrt (max C_0 ε_K * ε_K) * wNorm (muSym D ν) v := by
  classical
  intro pairs C_0 ε_K
  have hM0_nn : 0 ≤ M_ψ₀ := (abs_nonneg _).trans (hψ₀ 0)
  have hM1_nn : 0 ≤ M_ψ₁ := (abs_nonneg _).trans (hψ₁ 0)
  have h1mϑ_pos : 0 < 1 - |(ϑ : ℝ)| := by linarith
  have hC0_nn : 0 ≤ C_0 := by dsimp [C_0]; positivity
  have hεK_nn : 0 ≤ ε_K := by dsimp [ε_K]; positivity
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le zero_lt_one hv₀
  let R_bd : Finset (Fin K) → Finset (Fin K) → ℝ := fun _ I => if I.Nonempty then ε_K else max C_0 ε_K
  let C_bd : Finset (Fin K) → Finset (Fin K) → ℝ := fun S _ => if S.Nonempty then ε_K else max C_0 ε_K
  have hS_le_C0 : 16 * M_ψ₀ ^ 2 * M_ψ₁ * v₀ ^ K * S_band ^ K ≤ C_0 := by
    dsimp only [C_0]
    have h1 : (1 : ℝ) ≤ (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K :=
      one_le_pow₀ (le_max_left 1 _)
    have h2 : S_band ^ K ≤ (max 1 S_band) ^ K := pow_le_pow_left₀ hSband_nn (le_max_right _ _) K
    have h3 : (1 : ℝ) * S_band ^ K ≤ (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K * (max 1 S_band) ^ K :=
      mul_le_mul h1 h2 (pow_nonneg hSband_nn K) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 16 * M_ψ₀ ^ 2 * M_ψ₁ * v₀ ^ K by positivity)
    linarith
  have hsector : ∀ p ∈ pairs,
      wNorm (muSym D ν) (kernelOp (symOKernelSector D ν ϑ (edgeKernelGoodInd D p3 k) p.1 p.2) v) ≤
        Real.sqrt (R_bd p.1 p.2 * C_bd p.1 p.2) * wNorm (muSym D ν) v := by
    intro ⟨S, I⟩ _
    have hrow : ∀ x : SymState D cap,
        ∑ y : SymState D cap,
          symOKernelAbsSector D ν ϑ (edgeKernelGoodInd D p3 k) S I x y *
            (v₀ ^ y.2.1.card / v₀ ^ x.2.1.card) ≤ R_bd S I := by
      intro x
      have heq_k : edgeKernelGoodInd D p3 k = edgeKernelGoodOf D (f_ker_ind D) p3 (k.1 % 2 == 0) := by
        ext s t; exact edgeKernelGoodInd_eq_of D p3 k s t
      rw [heq_k]
      dsimp only [R_bd]
      by_cases hI : I.Nonempty
      · rw [if_pos hI]
        exact ind_row_sum_nonempty_le D p3 hp3 ν ϑ hϑ hv₀ hVmin_pos hVmin hψ₀ hψ₁
          hSband hSband_nn hCwI hε_nn I hI (hgd_DZ I hI) (hgd_Tf I hI) (hgd_δI I hI) (hgd_ηI I hI)
          (k.1 % 2 == 0) S x
      · rw [if_neg hI, Finset.not_nonempty_iff_eq_empty.mp hI]
        exact (ind_row_sum_empty_le D p3 hp3 ν ϑ hϑ hv₀ hVmin_pos hVmin hψ₀ hψ₁
          hSband hSband_nn (k.1 % 2 == 0) S x).trans (hS_le_C0.trans (le_max_left _ _))
    have hcol : ∀ y : SymState D cap,
        ∑ x : SymState D cap,
          symOKernelAbsSector D ν ϑ (fun t s => edgeKernelGoodInd D p3 k s t) I S y x *
            (v₀ ^ x.2.1.card / v₀ ^ y.2.1.card) ≤ C_bd S I := by
      intro y
      have heq_k : (fun t s => edgeKernelGoodInd D p3 k s t) =
          edgeKernelGoodOf D (f_ker_ind D) p3 (!(k.1 % 2 == 0)) := by
        ext t s; exact flip_edgeKernelGoodInd_eq_of D p3 k t s
      rw [heq_k]
      dsimp only [C_bd]
      by_cases hS : S.Nonempty
      · rw [if_pos hS]
        exact ind_row_sum_nonempty_le D p3 hp3 ν ϑ hϑ hv₀ hVmin_pos hVmin hψ₀ hψ₁
          hSband hSband_nn hCwI hε_nn S hS (hgd_DZ S hS) (hgd_Tf S hS) (hgd_δI S hS) (hgd_ηI S hS)
          (!(k.1 % 2 == 0)) I y
      · rw [if_neg hS, Finset.not_nonempty_iff_eq_empty.mp hS]
        exact (ind_row_sum_empty_le D p3 hp3 ν ϑ hϑ hv₀ hVmin_pos hVmin hψ₀ hψ₁
          hSband hSband_nn (!(k.1 % 2 == 0)) I y).trans (hS_le_C0.trans (le_max_left _ _))
    exact symOKernelSector_norm_le D ν hν ϑ (edgeKernelGoodInd D p3 k) S I hv₀_pos
      (by dsimp [R_bd]; split_ifs <;> [exact hεK_nn; exact le_trans hC0_nn (le_max_left _ _)])
      (by dsimp [C_bd]; split_ifs <;> [exact hεK_nn; exact le_trans hC0_nn (le_max_left _ _)])
      hrow hcol v
  have hsum := ind_operator_sum_norm_le K ε_K (max C_0 ε_K) hεK_nn (le_max_right _ _) R_bd C_bd
    (fun S I => by dsimp [C_bd]; split_ifs <;> [exact hεK_nn; exact le_trans hC0_nn (le_max_left _ _)])
    (fun S I hI => by dsimp [R_bd]; rw [if_pos hI])
    (fun S => by dsimp [R_bd]; exact le_rfl)
    (fun S I hS => by dsimp [C_bd]; rw [if_pos hS])
    (fun I => by dsimp [C_bd]; exact le_rfl)
  calc
    ∑ p ∈ pairs, wNorm (muSym D ν)
        (kernelOp (symOKernelSector D ν ϑ (edgeKernelGoodInd D p3 k) p.1 p.2) v)
        ≤ ∑ p ∈ pairs, Real.sqrt (R_bd p.1 p.2 * C_bd p.1 p.2) * wNorm (muSym D ν) v :=
          Finset.sum_le_sum hsector
    _ = (∑ p ∈ pairs, Real.sqrt (R_bd p.1 p.2 * C_bd p.1 p.2)) * wNorm (muSym D ν) v :=
          (Finset.sum_mul ..).symm
    _ ≤ (4 : ℝ) ^ K * Real.sqrt (max C_0 ε_K * ε_K) * wNorm (muSym D ν) v :=
          mul_le_mul_of_nonneg_right hsum (wNorm_nonneg _ _)

end IndicatorTransferOperator

/-! ## Section 4: Major-Arc Transfer Operators `O_{j,S,I}^{(arc)}` (`paper/main.tex` line 662) -/

section ArcTransferOperator

variable {K J : ℕ} (D : DyadOperatorData K J)

/-- Major-arc raw kernel function `f_arc`. -/
def f_ker_arc (D : DyadOperatorData K J) (K_maj : ℤ → ℝ) : ℤ → ℕ → ℕ → ℕ → ℝ :=
  fun detv Dval bval aval =>
    let t' := detv / (Dval : ℤ)
    (D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
      D.ψ₁ ((t' : ℝ) / D.Y) * K_maj (t' - (bval : ℤ) + (aval : ℤ))

lemma edgeKernelGoodArc_eq_of {R : ℕ} (K_maj : ℤ → ℝ) (p3 : ℝ × ℝ × ℝ) (k : Fin (2 * R)) (s t : D.State) :
    edgeKernelGoodArc D K_maj p3 k s t = edgeKernelGoodOf D (f_ker_arc D K_maj) p3 (k.1 % 2 == 0) s t := by
  classical
  unfold edgeKernelGoodArc edgeKernelGoodOf symPureGeomKernelArc symRawEdgeOf pureGeomKernelArc rawEdgeOf f_ker_arc
  by_cases he : k.1 % 2 = 0 <;> simp [he]

lemma flip_edgeKernelGoodArc_eq_of {R : ℕ} (K_maj : ℤ → ℝ) (p3 : ℝ × ℝ × ℝ) (k : Fin (2 * R)) (s t : D.State) :
    edgeKernelGoodArc D K_maj p3 k t s = edgeKernelGoodOf D (f_ker_arc D K_maj) p3 (!(k.1 % 2 == 0)) s t := by
  classical
  unfold edgeKernelGoodArc edgeKernelGoodOf symPureGeomKernelArc symRawEdgeOf pureGeomKernelArc rawEdgeOf f_ker_arc
  by_cases he : k.1 % 2 = 0 <;> simp [he, and_comm]

open Classical in
/-- **Crude Bounded-Determinant Point Count (`≤ 80 * R_ψ₁ * Y`):**
for `p3 ∈ box3`, `z ∈ D.Z_box` (`refPositionOK`), `Dval ≥ 1`, `1 ≤ R_ψ₁`, `1 ≤ Y`,
the number of `z' ∈ D.Z_box` with `refPositionOK z'`, `Dval ∣ det2 z z'`, and
`|det2 z z' / Dval| ≤ R_ψ₁ * Y` is at most `80 * R_ψ₁ * Y`! -/
theorem card_arc_bounded_det_le {p3 : ℝ × ℝ × ℝ} (hp3 : p3 ∈ box3)
    {z : ℤ × ℤ} (hz_box : z ∈ D.Z_box) (hz : refPositionOK (D.N : ℝ) D.U D.V z p3)
    {R_ψ₁ : ℝ} (hY : 1 ≤ D.Y) (hRψ₁ : 1 ≤ R_ψ₁) (Dval : ℕ) :
    ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
      (Dval : ℤ) ∣ det2 z z' ∧ |((det2 z z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y)).card : ℝ) ≤
      80 * R_ψ₁ * D.Y := by
  let S := D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
    (Dval : ℤ) ∣ det2 z z' ∧ |((det2 z z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y)
  let N_t : ℕ := Nat.ceil (R_ψ₁ * D.Y)
  let I_t : Finset ℤ := Finset.Icc (-(N_t : ℤ)) (N_t : ℤ)
  have hmap : ∀ z' ∈ S, det2 z z' / (Dval : ℤ) ∈ I_t := by
    intro z' hz'
    have hle := (Finset.mem_filter.mp hz').2.2.2
    have h1 : |((det2 z z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ (N_t : ℝ) := hle.trans (Nat.le_ceil _)
    have h2 : |det2 z z' / (Dval : ℤ)| ≤ (N_t : ℤ) := by exact_mod_cast h1
    exact Finset.mem_Icc.mpr (abs_le.mp h2)
  have hcard_eq : (S.card : ℝ) = ∑ t' ∈ I_t, ((S.filter (fun z' => det2 z z' / (Dval : ℤ) = t')).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun z' => det2 z z' / (Dval : ℤ)) hmap]
    refine Finset.sum_congr rfl (fun t' _ => ?_)
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  have hfib_le : ∀ t' ∈ I_t, ((S.filter (fun z' => det2 z z' / (Dval : ℤ) = t')).card : ℝ) ≤ 16 := by
    intro t' _
    have hsub : S.filter (fun z' => det2 z z' / (Dval : ℤ) = t') ⊆
        D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧ det2 z z' = (Dval : ℤ) * t') := by
      intro z' hz'
      have h1 := Finset.mem_filter.mp hz'
      have h2 := Finset.mem_filter.mp h1.1
      refine Finset.mem_filter.mpr ⟨h2.1, h2.2.1, ?_⟩
      rw [← h1.2, Int.mul_ediv_cancel' h2.2.2.1]
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (card_det2_eq_of_refPositionOK_le_16 D hp3 hz_box hz ((Dval : ℤ) * t'))
  have hRY_ge1 : 1 ≤ R_ψ₁ * D.Y := by
    have := mul_le_mul hRψ₁ hY zero_le_one (by linarith); linarith
  have hIt_card : (I_t.card : ℝ) ≤ 5 * R_ψ₁ * D.Y := by
    have hcard : I_t.card = 2 * N_t + 1 := by
      dsimp only [I_t]; rw [Int.card_Icc]; omega
    have hNt_le : (N_t : ℝ) ≤ R_ψ₁ * D.Y + 1 := le_of_lt (Nat.ceil_lt_add_one (by linarith))
    rw [hcard]; push_cast; linarith
  calc
    (S.card : ℝ) = ∑ t' ∈ I_t, ((S.filter (fun z' => det2 z z' / (Dval : ℤ) = t')).card : ℝ) := hcard_eq
    _ ≤ ∑ _t' ∈ I_t, (16 : ℝ) := Finset.sum_le_sum hfib_le
    _ = (I_t.card : ℝ) * 16 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * R_ψ₁ * D.Y) * 16 := mul_le_mul_of_nonneg_right hIt_card (by norm_num)
    _ = 80 * R_ψ₁ * D.Y := by ring

open Classical in
/-- **Lattice-Box Linear Congruence Point Count for `O_j^{(arc)}` (`paper/main.tex` line 662 / LWW (4.133)):**
for `p3 ∈ box3`, `z ∈ D.Z_box` (`refPositionOK`), `Dval ≥ 1` satisfying `(4.26)` at `z`,
prime `p_s` with `¬ p_s ∣ Dval`, and line `ℓ_s ∈ Option (ZMod p_s)`:
`#{z' ∈ D.Z_box | refPositionOK z' ∧ Dval ∣ det2 z z' ∧ |det2 z z' / Dval| ≤ R_ψ₁ Y ∧ [z']_{p_s} = ℓ_s}`
`≤ 135 * (max 16 R_ψ₁)^2 * Y * (p_s⁻¹ + Y^(-1/5))`! -/
theorem card_arc_congruence_le {p3 : ℝ × ℝ × ℝ} (hp3 : p3 ∈ box3)
    {z : ℤ × ℤ} (hz_box : z ∈ D.Z_box) (hz : refPositionOK (D.N : ℝ) D.U D.V z p3)
    {R_ψ₁ : ℝ} (hY : 1 ≤ D.Y)
    {Dval : ℕ} (hDval_pos : 0 < Dval)
    (h426 : ∀ ℓ : ℤ, 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
      D.Y ^ (-(4 : ℝ) / 5) ≤ distZ ((ℓ : ℝ) * ((Dval : ℝ) * tau'_ratio z (D.w_comp z) p3.2.2)))
    {p_s : ℕ} (hp_s : Nat.Prime p_s) (hndvd : ¬ p_s ∣ Dval) (ℓ_s : Option (ZMod p_s)) :
    let C_arc_box : ℝ := max 16 R_ψ₁
    ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
      (Dval : ℤ) ∣ det2 z z' ∧ |((det2 z z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y ∧
      projLineOf p_s z' = ℓ_s)).card : ℝ) ≤
      135 * C_arc_box ^ 2 * D.Y * ((p_s : ℝ)⁻¹ + D.Y ^ (-(1 : ℝ) / 5)) := by
  intro C_arc_box
  have hY_pos : 0 < D.Y := lt_of_lt_of_le zero_lt_one hY
  have hDval_r : (0 : ℝ) < (Dval : ℝ) := Nat.cast_pos.mpr hDval_pos
  have hC16 : 16 ≤ C_arc_box := le_max_left 16 R_ψ₁
  have hCR : R_ψ₁ ≤ C_arc_box := le_max_right 16 R_ψ₁
  have hC_pos : 0 < C_arc_box := by linarith
  let S := D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
    (Dval : ℤ) ∣ det2 z z' ∧ |((det2 z z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y ∧
    projLineOf p_s z' = ℓ_s)
  let w := D.w_comp z
  have hdet1 : det2 z w = 1 := D.hw_det z hz_box
  have htz_pos : 0 < tau' p3.2.2 z := by linarith [(tau'_bounds_of_refPositionOK D hp3 hz).1]
  let α₀ : ℝ := (Dval : ℝ) * tau'_ratio z w p3.2.2
  obtain ⟨lam, B, hlam_lo, _, hB_det, hbox⟩ := minkowski_2d_lattice_box hY α₀ h426
  rcases hbox hC_pos with ⟨hAB_eq, hA_lo, hA_hi, hB_lo, hB_hi, hcoords⟩
  obtain ⟨hA_nat_le, hB_nat_le, _, h2A2B_le⟩ :=
    minkowski_ceil_bounds hY hC16 hlam_lo hAB_eq hA_lo hA_hi hB_lo hB_hi
  let A_real : ℝ := 5 * C_arc_box / lam
  let B_real : ℝ := 2 * C_arc_box * D.Y * lam
  let A_nat : ℕ := Nat.ceil A_real
  let B_nat : ℕ := Nat.ceil B_real
  -- Every `z' ∈ S` lies in the Minkowski box `boxNorm ≤ C_arc_box`!
  have hrep : ∀ z' ∈ S, ((Dval : ℤ) ∣ det2 z z') ∧
      ∃ k₁ k₂ : ℤ,
        det2 z z' / (Dval : ℤ) = B 0 0 * k₁ + B 0 1 * k₂ ∧
        det2 z' w = B 1 0 * k₁ + B 1 1 * k₂ ∧
        |(k₁ : ℝ)| ≤ A_real ∧ |(k₂ : ℝ)| ≤ B_real := by
    intro z' hz'
    have hf := Finset.mem_filter.mp hz'
    have hdvd := hf.2.2.1
    refine ⟨hdvd, hcoords (det2 z z' / (Dval : ℤ), det2 z' w) ?_⟩
    have hdet_bd : |((det2 z z' : ℤ) : ℝ)| ≤ C_arc_box * (Dval : ℝ) * D.Y := by
      have hcast : ((det2 z z' : ℤ) : ℝ) = (Dval : ℝ) * ((det2 z z' / (Dval : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (Int.mul_ediv_cancel' hdvd).symm
      rw [hcast, abs_mul, abs_of_pos hDval_r]
      have h1 : |((det2 z z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ C_arc_box * D.Y :=
        hf.2.2.2.1.trans (mul_le_mul_of_nonneg_right hCR (le_of_lt hY_pos))
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hDval_r)
      linarith
    have hrat := tau'_ratio_bounds_of_refPositionOK D hp3 hz hf.2.1
    exact latVec_in_minkowski_box hY_pos hDval_r hdet1 hdvd htz_pos hdet_bd
      (by linarith [hrat.1]) (hrat.2.trans hC16)
  -- Build the lattice matrix `B_D = !![Dval * w.1, z.1; Dval * w.2, z.2] * B` with `det B_D = -Dval`!
  let M_zw : Matrix (Fin 2) (Fin 2) ℤ := !![(Dval : ℤ) * w.1, z.1; (Dval : ℤ) * w.2, z.2]
  let B_D : Matrix (Fin 2) (Fin 2) ℤ := M_zw * B
  have hBD_det : B_D.det = -(Dval : ℤ) := by
    rw [Matrix.det_mul, hB_det, mul_one]
    simp only [M_zw, Matrix.det_fin_two_of]
    calc
      (Dval : ℤ) * w.1 * z.2 - z.1 * ((Dval : ℤ) * w.2)
          = -(Dval : ℤ) * det2 z w := by unfold det2; ring
      _ = -(Dval : ℤ) := by rw [hdet1, mul_one]
  have hBD_ndvd : ¬ (p_s : ℤ) ∣ B_D.det := by
    rw [hBD_det, dvd_neg]
    exact fun h => hndvd (Int.natCast_dvd_natCast.mp h)
  -- Extract injective coordinates `(k₁, k₂)` into `Ico (-A_nat) (-A_nat + (2*A_nat+1)) × Ico (-B_nat) (-B_nat + (2*B_nat+1))`
  let k₁ : ℤ × ℤ → ℤ := fun z' => if hz' : z' ∈ S then (hrep z' hz').2.choose else 0
  let k₂ : ℤ × ℤ → ℤ := fun z' => if hz' : z' ∈ S then (hrep z' hz').2.choose_spec.choose else 0
  have hk_spec : ∀ z' (hz' : z' ∈ S),
      det2 z z' / (Dval : ℤ) = B 0 0 * k₁ z' + B 0 1 * k₂ z' ∧
      det2 z' w = B 1 0 * k₁ z' + B 1 1 * k₂ z' ∧
      |(k₁ z' : ℝ)| ≤ A_real ∧ |(k₂ z' : ℝ)| ≤ B_real := by
    intro z' hz'
    have h1 : k₁ z' = (hrep z' hz').2.choose := dif_pos hz'
    have h2 : k₂ z' = (hrep z' hz').2.choose_spec.choose := dif_pos hz'
    rw [h1, h2]
    exact (hrep z' hz').2.choose_spec.choose_spec
  have hrec_BD : ∀ z' ∈ S,
      z' = (B_D 0 0 * k₁ z' + B_D 0 1 * k₂ z', B_D 1 0 * k₁ z' + B_D 1 1 * k₂ z') := by
    intro z' hz'
    have hs := hk_spec z' hz'
    have hdvd := (hrep z' hz').1
    have hcr := cramer_decomp_of_det_one hdet1 z'
    have hmul : det2 z z' = (Dval : ℤ) * (det2 z z' / (Dval : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
    have hBD00 : B_D 0 0 = (Dval : ℤ) * w.1 * B 0 0 + z.1 * B 1 0 := by
      simp [B_D, M_zw, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hBD01 : B_D 0 1 = (Dval : ℤ) * w.1 * B 0 1 + z.1 * B 1 1 := by
      simp [B_D, M_zw, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hBD10 : B_D 1 0 = (Dval : ℤ) * w.2 * B 0 0 + z.2 * B 1 0 := by
      simp [B_D, M_zw, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hBD11 : B_D 1 1 = (Dval : ℤ) * w.2 * B 0 1 + z.2 * B 1 1 := by
      simp [B_D, M_zw, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    refine Prod.ext ?_ ?_
    · rw [hcr.1, hmul, hs.1, hs.2.1, hBD00, hBD01]; ring
    · rw [hcr.2, hmul, hs.1, hs.2.1, hBD10, hBD11]; ring
  have hk_inj : Set.InjOn (fun z' => (k₁ z', k₂ z')) (S : Set (ℤ × ℤ)) := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    have h1 : k₁ z₁ = k₁ z₂ := (Prod.mk.inj heq).1
    have h2 : k₂ z₁ = k₂ z₂ := (Prod.mk.inj heq).2
    rw [hrec_BD z₁ hz₁, hrec_BD z₂ hz₂, h1, h2]
  let v_s := lineVecOf p_s ℓ_s
  have hv_spec := lineVecOf_spec hp_s ℓ_s
  let box := Finset.Ico (-(A_nat : ℤ)) (-(A_nat : ℤ) + ((2 * A_nat + 1 : ℕ) : ℤ)) ×ˢ
    Finset.Ico (-(B_nat : ℤ)) (-(B_nat : ℤ) + ((2 * B_nat + 1 : ℕ) : ℤ))
  let cong := box.filter (fun k =>
    (p_s : ℤ) ∣ det2 (B_D 0 0 * k.1 + B_D 0 1 * k.2, B_D 1 0 * k.1 + B_D 1 1 * k.2) v_s)
  have himg_sub : S.image (fun z' => (k₁ z', k₂ z')) ⊆ cong := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨z', hz', rfl⟩
    have hs := hk_spec z' hz'
    have hf := Finset.mem_filter.mp hz'
    have hk1_le : |k₁ z'| ≤ (A_nat : ℤ) := by
      have : |(k₁ z' : ℝ)| ≤ (A_nat : ℝ) := hs.2.2.1.trans (Nat.le_ceil A_real)
      exact_mod_cast this
    have hk2_le : |k₂ z'| ≤ (B_nat : ℤ) := by
      have : |(k₂ z' : ℝ)| ≤ (B_nat : ℝ) := hs.2.2.2.trans (Nat.le_ceil B_real)
      exact_mod_cast this
    have hk1_b := abs_le.mp hk1_le
    have hk2_b := abs_le.mp hk2_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    rw [← hrec_BD z' hz']
    exact (hv_spec.2 z' (D.hZ_prim z' hf.1)).mp hf.2.2.2.2
  have hcong_le := lattice_box_congruence_card_le hp_s B_D hBD_ndvd v_s hv_spec.1
    (-(A_nat : ℤ)) (-(B_nat : ℤ)) (2 * A_nat + 1) (2 * B_nat + 1)
  have hY45_ge1 : 1 ≤ D.Y ^ ((4 : ℝ) / 5) := Real.one_le_rpow hY (by norm_num)
  have hY12_le45 : D.Y ^ ((1 : ℝ) / 2) ≤ D.Y ^ ((4 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hCY45 : 1 ≤ C_arc_box * D.Y ^ ((4 : ℝ) / 5) := by
    have := mul_le_mul hC16 hY45_ge1 zero_le_one (by linarith); linarith
  have hC_le_C2 : C_arc_box ≤ C_arc_box ^ 2 := by nlinarith
  have h2A1_le : ((2 * A_nat + 1 : ℕ) : ℝ) ≤ 135 * C_arc_box ^ 2 * D.Y ^ ((4 : ℝ) / 5) := by
    push_cast
    have h1 : 2 * (A_nat : ℝ) + 1 ≤ 13 * C_arc_box * D.Y ^ ((4 : ℝ) / 5) := by linarith [hA_nat_le, hCY45]
    have h2 : 13 * C_arc_box * D.Y ^ ((4 : ℝ) / 5) ≤ 135 * C_arc_box ^ 2 * D.Y ^ ((4 : ℝ) / 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h2B1_le : ((2 * B_nat + 1 : ℕ) : ℝ) ≤ 135 * C_arc_box ^ 2 * D.Y ^ ((4 : ℝ) / 5) := by
    push_cast
    have hB45 : (B_nat : ℝ) ≤ 5 * C_arc_box * D.Y ^ ((4 : ℝ) / 5) :=
      hB_nat_le.trans (mul_le_mul_of_nonneg_left hY12_le45 (by positivity))
    have h1 : 2 * (B_nat : ℝ) + 1 ≤ 11 * C_arc_box * D.Y ^ ((4 : ℝ) / 5) := by linarith [hB45, hCY45]
    have h2 : 11 * C_arc_box * D.Y ^ ((4 : ℝ) / 5) ≤ 135 * C_arc_box ^ 2 * D.Y ^ ((4 : ℝ) / 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hY_pow_id : D.Y ^ ((4 : ℝ) / 5) = D.Y * D.Y ^ (-(1 : ℝ) / 5) := by
    conv_rhs => arg 1; rw [← Real.rpow_one D.Y]
    rw [← Real.rpow_add hY_pos]; congr 1; norm_num
  calc
    (S.card : ℝ) = ((S.image (fun z' => (k₁ z', k₂ z'))).card : ℝ) := by
          rw [Finset.card_image_of_injOn hk_inj]
    _ ≤ (cong.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card himg_sub)
    _ ≤ ((2 * A_nat + 1 : ℕ) : ℝ) * ((2 * B_nat + 1 : ℕ) : ℝ) / (p_s : ℝ) +
          max ((2 * A_nat + 1 : ℕ) : ℝ) ((2 * B_nat + 1 : ℕ) : ℝ) := hcong_le
    _ ≤ (135 * C_arc_box ^ 2 * D.Y) / (p_s : ℝ) + 135 * C_arc_box ^ 2 * D.Y ^ ((4 : ℝ) / 5) := by
          refine add_le_add ?_ (max_le h2A1_le h2B1_le)
          have hprod : ((2 * A_nat + 1 : ℕ) : ℝ) * ((2 * B_nat + 1 : ℕ) : ℝ) ≤ 135 * C_arc_box ^ 2 * D.Y := by
            push_cast; exact h2A2B_le
          exact div_le_div_of_nonneg_right hprod (Nat.cast_nonneg _)
    _ = 135 * C_arc_box ^ 2 * D.Y * ((p_s : ℝ)⁻¹ + D.Y ^ (-(1 : ℝ) / 5)) := by
          rw [hY_pow_id, div_eq_mul_inv]; ring

/-- **Arc Sector Row-Sum Bound for `I = ∅` (`paper/main.tex` line 662):**
`≤ 80 * R_ψ₁ * M_ψ₀^2 * M_ψ₁ * (D.Y * M_arc) * v₀^K * S_band^K`! -/
theorem arc_row_sum_empty_le {cap : ℕ} (K_maj : ℤ → ℝ) (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) (hϑ : |(ϑ : ℝ)| < 1)
    {v₀ V_min R_ψ₁ M_ψ₀ M_ψ₁ M_arc S_band : ℝ}
    (hY : 1 ≤ D.Y) (hRψ₁ : 1 ≤ R_ψ₁) (hv₀ : 1 ≤ v₀)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hψ₀ : ∀ t, |D.ψ₀ t| ≤ M_ψ₀) (hψ₁ : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (hψ₁_supp : ∀ t : ℝ, R_ψ₁ < |t| → D.ψ₁ t = 0)
    (hKmaj : ∀ n : ℤ, |K_maj n| ≤ M_arc)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band) (fwd : Bool) (S : Finset (Fin K)) (x : SymState D cap) :
    ∑ y : SymState D cap,
      symOKernelAbsSector D ν ϑ (edgeKernelGoodOf D (f_ker_arc D K_maj) p3 fwd) S ∅ x y *
        (v₀ ^ y.2.1.card / v₀ ^ x.2.1.card) ≤
      80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * v₀ ^ K * S_band ^ K := by
  classical
  have hY_pos : 0 < D.Y := lt_of_lt_of_le zero_lt_one hY
  have hM0_nn : 0 ≤ M_ψ₀ := (abs_nonneg _).trans (hψ₀ 0)
  have hM1_nn : 0 ≤ M_ψ₁ := (abs_nonneg _).trans (hψ₁ 0)
  have hMarc_nn : 0 ≤ M_arc := (abs_nonneg _).trans (hKmaj 0)
  have hred := symOKernelAbsSector_row_sum_le_avg_idx D p3 ν ϑ hϑ hv₀ hVmin_pos hVmin
    (f_ker_arc D K_maj) fwd S ∅ x
  refine hred.trans ?_
  by_cases hok_s : vertexOK D p3 x.1
  · rw [if_pos hok_s, Finset.card_empty, pow_zero, mul_one]
    have hvS : v₀ ^ S.card ≤ v₀ ^ K := pow_le_pow_right₀ hv₀ ((Finset.card_le_univ S).trans (by simp))
    have hsum_a_le :
        ∑ a : BandChoice D, ∏ i : Fin K,
          |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩| ≤ S_band ^ K := by
      rw [← Fintype.prod_sum (fun (i : Fin K) (q : {q : ℕ // q ∈ D.P_band i}) =>
        |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩|)]
      calc
        _ = ∏ i : Fin K, ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| :=
              Finset.prod_congr rfl (fun i _ => Finset.sum_bij
                (fun q _ => (⟨q.1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, q.2⟩⟩ : D.PrimeElt))
                (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
                (fun _ _ _ _ h => by dsimp only at h; exact Subtype.ext (congrArg (fun p : D.PrimeElt => p.1) h))
                (fun p hp => ⟨⟨p.1, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
                (fun _ _ => rfl))
        _ ≤ ∏ _i : Fin K, S_band := Finset.prod_le_prod
              (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (fun i _ => hSband i)
        _ = S_band ^ K := by simp
    let termIdx (idx : Fin K → Fin (J + 1)) : ℝ :=
      ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf x.1.2),
        ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
          let Dval := D_of_idx D x.1.2 idx
          let bval := b_of_idx D x.1.2 idx
          let aval := ∏ i : Fin K, (a i).1
          let detv := if fwd then det2 x.1.1.1 z' else det2 z' x.1.1.1
          let b0 := if fwd then bval else aval
          let a0 := if fwd then aval else bval
          if (∀ i ∈ (∅ : Finset (Fin K)), 1 ≤ x.2.1.count
              ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩, projLineOf (a i).1 z'⟩) ∧
             (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
            (∏ i ∈ (Finset.univ : Finset (Fin K)) \ ∅,
              |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
              |f_ker_arc D K_maj detv Dval b0 a0|
          else 0
    have hidx_le : ∀ idx : Fin K → Fin (J + 1),
        termIdx idx ≤ 80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * S_band ^ K := by
      intro idx
      dsimp only [termIdx]
      let Dval := D_of_idx D x.1.2 idx
      let S_z := D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
        (Dval : ℤ) ∣ det2 x.1.1.1 z' ∧ |((det2 x.1.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y)
      have hz_cnt := card_arc_bounded_det_le D hp3 x.1.1.2 hok_s.1 hY hRψ₁ Dval
      calc
        _ ≤ ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf x.1.2),
              (∏ i : Fin K, |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
              (80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc)) := by
              refine Finset.sum_le_sum (fun a _ => ?_)
              calc
                ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3), _
                    ≤ ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                        if (Dval : ℤ) ∣ det2 x.1.1.1 z' ∧ |((det2 x.1.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y then
                          (∏ i : Fin K, |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                            (M_ψ₀ ^ 2 * M_ψ₁ * M_arc)
                        else 0 := by
                      refine Finset.sum_le_sum (fun z' _ => ?_)
                      dsimp only
                      by_cases hc : (∀ i ∈ (∅ : Finset (Fin K)), 1 ≤ x.2.1.count
                          ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩, projLineOf (a i).1 z'⟩) ∧
                          (Dval : ℤ) ∣ (if fwd then det2 x.1.1.1 z' else det2 z' x.1.1.1) ∧
                          D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀
                      · rw [if_pos hc, Finset.sdiff_empty]
                        have hD_pos : (0 : ℝ) < (Dval : ℝ) := lt_of_lt_of_le D.hd₀_pos hc.2.2.1
                        have hdvd_z : (Dval : ℤ) ∣ det2 x.1.1.1 z' := by
                          have h := hc.2.1; cases fwd
                          · simp only [Bool.false_eq_true, ↓reduceIte] at h
                            have hneg : det2 z' x.1.1.1 = -det2 x.1.1.1 z' := by unfold det2; ring
                            rw [hneg, dvd_neg] at h; exact h
                          · simpa using h
                        have hdiv_abs : |(((if fwd then det2 x.1.1.1 z' else det2 z' x.1.1.1) / (Dval : ℤ) : ℤ) : ℝ)| =
                            |((det2 x.1.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| := by
                          cases fwd
                          · simp only [Bool.false_eq_true, ↓reduceIte]
                            have hneg : det2 z' x.1.1.1 = -det2 x.1.1.1 z' := by unfold det2; ring
                            rw [hneg, Int.neg_ediv_of_dvd hdvd_z, Int.cast_neg, abs_neg]
                          · simp
                        by_cases hbd : |((det2 x.1.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y
                        · conv_rhs => rw [if_pos ⟨hdvd_z, hbd⟩]
                          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
                          unfold f_ker_arc; dsimp only
                          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos D.hd₀_pos hD_pos)]
                          have hd0_le : D.d₀ / (Dval : ℝ) ≤ 1 := (div_le_one hD_pos).mpr hc.2.2.1
                          calc
                            D.d₀ / (Dval : ℝ) * |D.ψ₀ _| * |D.ψ₀ _| * |D.ψ₁ _| * |K_maj _|
                                ≤ 1 * M_ψ₀ * M_ψ₀ * M_ψ₁ * M_arc :=
                                  mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hd0_le (hψ₀ _) (abs_nonneg _) zero_le_one)
                                    (hψ₀ _) (abs_nonneg _) (by linarith)) (hψ₁ _) (abs_nonneg _) (by positivity))
                                    (hKmaj _) (abs_nonneg _) (by positivity)
                            _ = M_ψ₀ ^ 2 * M_ψ₁ * M_arc := by ring
                        · conv_rhs => rw [if_neg (fun h => hbd h.2)]
                          push Not at hbd
                          have hgt : R_ψ₁ < |(((if fwd then det2 x.1.1.1 z' else det2 z' x.1.1.1) / (Dval : ℤ) : ℤ) : ℝ) / D.Y| := by
                            rw [abs_div, abs_of_pos hY_pos, hdiv_abs, lt_div_iff₀ hY_pos]; exact hbd
                          have hψ0 := hψ₁_supp _ hgt
                          unfold f_ker_arc; dsimp only; rw [hψ0]; simp
                      · rw [if_neg hc]
                        by_cases hcond : (Dval : ℤ) ∣ det2 x.1.1.1 z' ∧ |((det2 x.1.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y
                        · rw [if_pos hcond]
                          exact mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
                        · rw [if_neg hcond]
                _ = (S_z.card : ℝ) * ((∏ i : Fin K, |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                      (M_ψ₀ ^ 2 * M_ψ₁ * M_arc)) := by
                      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
                _ ≤ (80 * R_ψ₁ * D.Y) * ((∏ i : Fin K, |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                      (M_ψ₀ ^ 2 * M_ψ₁ * M_arc)) :=
                      mul_le_mul_of_nonneg_right hz_cnt (mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity))
                _ = (∏ i : Fin K, |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                      (80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc)) := by ring
        _ ≤ ∑ a : BandChoice D,
              (∏ i : Fin K, |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
              (80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity))
        _ = (∑ a : BandChoice D, ∏ i : Fin K,
              |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
              (80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc)) := (Finset.sum_mul ..).symm
        _ ≤ S_band ^ K * (80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc)) :=
              mul_le_mul_of_nonneg_right hsum_a_le (by positivity)
        _ = 80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * S_band ^ K := by ring
    have havg_le :
        (((J + 1 : ℝ) ^ K)⁻¹ * ∑ idx : Fin K → Fin (J + 1), termIdx idx) ≤
          80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * S_band ^ K := by
      have hsum_le := Finset.sum_le_sum (fun idx (_ : idx ∈ Finset.univ) => hidx_le idx)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow] at hsum_le
      have hpos : (0 : ℝ) < ((J + 1 : ℝ) ^ K) := by positivity
      calc
        (((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1), termIdx idx
            ≤ (((J + 1 : ℝ) ^ K)⁻¹) * (((J + 1 : ℝ) ^ K) * (80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * S_band ^ K)) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le) (by positivity)
        _ = 80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * S_band ^ K := by
              rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
    calc
      v₀ ^ S.card * ((((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1), termIdx idx)
          ≤ v₀ ^ K * (80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * S_band ^ K) :=
            mul_le_mul hvS havg_le
              (mul_nonneg (by positivity) (Finset.sum_nonneg (fun idx _ =>
                Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun z' _ => by
                  dsimp only
                  by_cases hc : (∀ i ∈ (∅ : Finset (Fin K)), 1 ≤ x.2.1.count
                      ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩, projLineOf (a i).1 z'⟩) ∧
                      (D_of_idx D x.1.2 idx : ℤ) ∣ (if fwd then det2 x.1.1.1 z' else det2 z' x.1.1.1) ∧
                      D.d₀ ≤ (D_of_idx D x.1.2 idx : ℝ) ∧ (D_of_idx D x.1.2 idx : ℝ) < 2 * D.d₀
                  · rw [if_pos hc]; exact mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (abs_nonneg _)
                  · rw [if_neg hc])))))
              (by positivity)
      _ = 80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * v₀ ^ K * S_band ^ K := by ring
  · rw [if_neg hok_s]; positivity

/-- **Arc Sector Row-Sum Bound for `I.Nonempty` (`paper/main.tex` line 662 / LWW (4.133)):**
uses `card_arc_congruence_le` on the distinguished returning token `u_* ∈ M` in band `i_* = I.min' hI`! -/
theorem arc_row_sum_nonempty_le {cap : ℕ} (K_maj : ℤ → ℝ) (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3)
    (ν : D.PrimeElt → ℝ) (ϑ : ℝˣ) (hϑ : |(ϑ : ℝ)| < 1)
    {v₀ V_min R_ψ₁ M_ψ₀ M_ψ₁ M_arc S_band p_min : ℝ}
    (hY : 1 ≤ D.Y) (hv₀ : 1 ≤ v₀)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hpmin_pos : 0 < p_min) (hpmin : ∀ p ∈ D.P_all, p_min ≤ (p : ℝ))
    (hψ₀ : ∀ t, |D.ψ₀ t| ≤ M_ψ₀) (hψ₁ : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (hψ₁_supp : ∀ t : ℝ, R_ψ₁ < |t| → D.ψ₁ t = 0)
    (hKmaj : ∀ n : ℤ, |K_maj n| ≤ M_arc)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band)
    -- Good-state `(4.26)` property on `D_of_idx D s.2 idx`
    (h426_good : ∀ (s : D.State), D.goodStateOK p3.2.2 s →
      ∀ (idx : Fin K → Fin (J + 1)) (ℓ : ℤ), 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
        D.Y ^ (-(4 : ℝ) / 5) ≤ distZ ((ℓ : ℝ) * ((D_of_idx D s.2 idx : ℝ) * tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2)))
    (fwd : Bool) (S I : Finset (Fin K)) (hI : I.Nonempty) (x : SymState D cap) :
    let C_arc_box : ℝ := max 16 R_ψ₁
    ∑ y : SymState D cap,
      symOKernelAbsSector D ν ϑ (edgeKernelGoodOf D (f_ker_arc D K_maj) p3 fwd) S I x y *
        (v₀ ^ y.2.1.card / v₀ ^ x.2.1.card) ≤
      135 * C_arc_box ^ 2 * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * v₀ ^ K *
        (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K *
        (max 1 (cap : ℝ)) ^ K * (max 1 S_band) ^ K * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5)) := by
  classical
  intro C_arc_box
  have hY_pos : 0 < D.Y := lt_of_lt_of_le zero_lt_one hY
  have hM0_nn : 0 ≤ M_ψ₀ := (abs_nonneg _).trans (hψ₀ 0)
  have hM1_nn : 0 ≤ M_ψ₁ := (abs_nonneg _).trans (hψ₁ 0)
  have hMarc_nn : 0 ≤ M_arc := (abs_nonneg _).trans (hKmaj 0)
  have h1mϑ_pos : 0 < 1 - |(ϑ : ℝ)| := by linarith
  have hred := symOKernelAbsSector_row_sum_le_avg_idx D p3 ν ϑ hϑ hv₀ hVmin_pos hVmin
    (f_ker_arc D K_maj) fwd S I x
  refine hred.trans ?_
  by_cases hok_s : vertexOK D p3 x.1
  · rw [if_pos hok_s]
    let s := x.1
    let M := x.2.1
    let i_s : Fin K := I.min' hI
    have hi_s_mem : i_s ∈ I := Finset.min'_mem I hI
    let R_I : Finset (Fin K) := I.erase i_s
    let F_I : Finset (Fin K) := (Finset.univ : Finset (Fin K)) \ I
    let T_star := {q : ℕ // q ∈ D.P_band i_s}
    let T_rest := ∀ i : {i : Fin K // i ∈ R_I}, {q : ℕ // q ∈ D.P_band i.1}
    let T_free := ∀ i : {i : Fin K // i ∈ F_I}, {q : ℕ // q ∈ D.P_band i.1}
    let equivA : BandChoice D ≃ T_star × T_rest × T_free :=
      { toFun := fun a => (a i_s, fun i => a i.1, fun i => a i.1)
        invFun := fun ⟨qs, qr, af⟩ i =>
          if h1 : i = i_s then h1 ▸ qs
          else if h2 : i ∈ I then qr ⟨i, Finset.mem_erase.mpr ⟨h1, h2⟩⟩
          else af ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩
        left_inv := fun a => by
          funext i; by_cases h1 : i = i_s
          · subst h1; simp
          · by_cases h2 : i ∈ I <;> simp [h1, h2]
        right_inv := fun ⟨qs, qr, af⟩ => by
          refine Prod.ext (by simp) (Prod.ext ?_ ?_)
          · funext ⟨i, hi⟩; simp [(Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp hi).2]
          · funext ⟨i, hi⟩
            have hnm : i ∉ I := (Finset.mem_sdiff.mp hi).2
            simp [show i ≠ i_s from fun h => hnm (h ▸ hi_s_mem), hnm] }
    let wFree : T_free → ℝ := fun af =>
      ∏ i : {i : Fin K // i ∈ F_I}, |ν ⟨(af i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (af i).2⟩⟩|
    have hsum_wFree_le : ∑ af : T_free, wFree af ≤ (max 1 S_band) ^ K := by
      rw [← Fintype.prod_sum (fun (i : {i : Fin K // i ∈ F_I}) (q : {q : ℕ // q ∈ D.P_band i.1}) =>
        |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, q.2⟩⟩|)]
      have h1 : (∏ i : {i : Fin K // i ∈ F_I}, ∑ q : {q : ℕ // q ∈ D.P_band i.1},
          |ν ⟨q.1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, q.2⟩⟩|) ≤ S_band ^ F_I.card := by
        calc
          _ = ∏ i : {i : Fin K // i ∈ F_I},
                ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i.1), |ν p| :=
                Finset.prod_congr rfl (fun i _ => Finset.sum_bij
                  (fun q _ => (⟨q.1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, q.2⟩⟩ : D.PrimeElt))
                  (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩)
                  (fun _ _ _ _ h => by dsimp only at h; exact Subtype.ext (congrArg (fun p : D.PrimeElt => p.1) h))
                  (fun p hp => ⟨⟨p.1, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
                  (fun _ _ => rfl))
          _ ≤ ∏ _i : {i : Fin K // i ∈ F_I}, S_band :=
                Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (fun i _ => hSband i.1)
          _ = S_band ^ F_I.card := by simp
      exact h1.trans ((pow_le_pow_left₀ hSband_nn (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left 1 S_band) ((Finset.card_le_univ F_I).trans (by simp))))
    let M_tok_star : Finset (Tok D) := M.toFinset.filter (fun u => u.1.1 ∈ D.P_band i_s ∧ u.1.1 ∉ D.primesOf s.2)
    have hM_star_card : (M_tok_star.card : ℝ) ≤ (cap : ℝ) := by
      exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ _)).trans (Multiset.toFinset_card_le M)).trans x.2.2
    let M_primes : Finset ℕ := M.toFinset.image (fun u => u.1.1)
    have hMp_card : M_primes.card ≤ cap :=
      (Finset.card_image_le.trans (Multiset.toFinset_card_le M)).trans x.2.2
    let S_rest : Finset T_rest := Finset.univ.filter (fun qr => ∀ i, (qr i).1 ∈ M_primes)
    have hS_rest_le : S_rest.card ≤ cap ^ R_I.card := by
      have heq : S_rest = Fintype.piFinset (fun i : {i : Fin K // i ∈ R_I} =>
          (Finset.univ : Finset {q : ℕ // q ∈ D.P_band i.1}).filter (fun q => q.1 ∈ M_primes)) := by
        ext qr; rw [Fintype.mem_piFinset]; simp [S_rest]
      rw [heq, Fintype.card_piFinset]
      calc
        ∏ i : {i : Fin K // i ∈ R_I},
            ((Finset.univ : Finset {q : ℕ // q ∈ D.P_band i.1}).filter (fun q => q.1 ∈ M_primes)).card
            ≤ ∏ _i : {i : Fin K // i ∈ R_I}, cap := by
              refine Finset.prod_le_prod' (fun i _ => ?_)
              let Fi := (Finset.univ : Finset {q : ℕ // q ∈ D.P_band i.1}).filter (fun q => q.1 ∈ M_primes)
              have hinj : Set.InjOn (fun q : {q : ℕ // q ∈ D.P_band i.1} => q.1) (Fi : Set _) :=
                fun _ _ _ _ h => Subtype.ext h
              have hsub : Fi.image (fun q => q.1) ⊆ M_primes := by
                intro q hq; rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
                exact (Finset.mem_filter.mp hq').2
              exact (Finset.card_image_of_injOn hinj ▸ Finset.card_le_card hsub).trans hMp_card
        _ = cap ^ R_I.card := by simp
    -- Bound each fixed `idx` sum!
    have hidx_le : ∀ idx : Fin K → Fin (J + 1),
        (∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
          ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
            let Dval := D_of_idx D s.2 idx
            let bval := b_of_idx D s.2 idx
            let aval := ∏ i : Fin K, (a i).1
            let detv := if fwd then det2 s.1.1 z' else det2 z' s.1.1
            let b0 := if fwd then bval else aval
            let a0 := if fwd then aval else bval
            if (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
                projLineOf (a i).1 z'⟩) ∧
               (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
              (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
                |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                |f_ker_arc D K_maj detv Dval b0 a0|
            else 0) ≤
        135 * C_arc_box ^ 2 * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) *
          (max 1 (cap : ℝ)) ^ K * (max 1 S_band) ^ K * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5)) := by
      intro idx
      let Dval := D_of_idx D s.2 idx
      have hDval_pos : 0 < Dval :=
        Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => (D.hP_prime i _ (s.2.1 i j).2).pos))
      let termAz (a : BandChoice D) (z' : ℤ × ℤ) : ℝ :=
        let bval := b_of_idx D s.2 idx
        let aval := ∏ i : Fin K, (a i).1
        let detv := if fwd then det2 s.1.1 z' else det2 z' s.1.1
        let b0 := if fwd then bval else aval
        let a0 := if fwd then aval else bval
        if (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
            projLineOf (a i).1 z'⟩) ∧
           (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
          (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
            |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
            |f_ker_arc D K_maj detv Dval b0 a0|
        else 0
      -- Bound each `(a, z')` term by `M_ψ₀^2 * M_ψ₁ * M_arc * wFree af * 1_{qr ∈ S_rest} * 1_{u_* ∈ M_tok_star} * 1_{cong}`
      have h1 :
          (∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
            ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3), termAz a z') ≤
          (M_ψ₀ ^ 2 * M_ψ₁ * M_arc) *
            (∑ af : T_free, wFree af) *
            (∑ _qr ∈ S_rest,
              ∑ u_s ∈ M_tok_star,
                ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
                  (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y ∧
                  projLineOf u_s.1.1 z' = u_s.2)).card : ℝ)) := by
        -- First bound each `a` term by `M_ψ₀^2 * M_ψ₁ * M_arc * wFree af * (if qr ∈ S_rest then ... else 0)`
        have hstep_a :
            (∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
              ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3), termAz a z') ≤
            ∑ a : BandChoice D,
              (M_ψ₀ ^ 2 * M_ψ₁ * M_arc) * wFree (equivA a).2.2 *
                if (equivA a).2.1 ∈ S_rest ∧ (equivA a).1.1 ∉ D.primesOf s.2 then
                  ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                    if (1 ≤ M.count ⟨⟨(equivA a).1.1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, (equivA a).1.2⟩⟩,
                        projLineOf (equivA a).1.1 z'⟩) ∧
                       (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y then
                      (1 : ℝ)
                    else 0
                else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum (fun a _ => ?_)
          by_cases hnot : ∀ i : Fin K, (a i).1 ∉ D.primesOf s.2
          · rw [if_pos hnot]
            have hw_eq : (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
                |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) = wFree (equivA a).2.2 := by
              dsimp only [wFree, equivA, F_I]
              exact (Finset.prod_coe_sort F_I (fun i =>
                |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|)).symm
            by_cases hqr : (equivA a).2.1 ∈ S_rest
            · rw [if_pos ⟨hqr, hnot i_s⟩, Finset.mul_sum]
              refine Finset.sum_le_sum (fun z' _ => ?_)
              dsimp only [termAz]
              by_cases hc : (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
                  projLineOf (a i).1 z'⟩) ∧
                  (Dval : ℤ) ∣ (if fwd then det2 s.1.1 z' else det2 z' s.1.1) ∧
                  D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀
              · rw [if_pos hc, hw_eq]
                have hD_pos : (0 : ℝ) < (Dval : ℝ) := lt_of_lt_of_le D.hd₀_pos hc.2.2.1
                have hdvd_z : (Dval : ℤ) ∣ det2 s.1.1 z' := by
                  have h := hc.2.1; cases fwd
                  · simp only [Bool.false_eq_true, ↓reduceIte] at h
                    have hneg : det2 z' s.1.1 = -det2 s.1.1 z' := by unfold det2; ring
                    rw [hneg, dvd_neg] at h; exact h
                  · simpa using h
                have hdiv_abs : |(((if fwd then det2 s.1.1 z' else det2 z' s.1.1) / (Dval : ℤ) : ℤ) : ℝ)| =
                    |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| := by
                  cases fwd
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have hneg : det2 z' s.1.1 = -det2 s.1.1 z' := by unfold det2; ring
                    rw [hneg, Int.neg_ediv_of_dvd hdvd_z, Int.cast_neg, abs_neg]
                  · simp
                by_cases hbd : |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y
                · conv_rhs => rw [if_pos ⟨hc.1 i_s hi_s_mem, hdvd_z, hbd⟩, mul_one]
                  have hf_le : |f_ker_arc D K_maj (if fwd then det2 s.1.1 z' else det2 z' s.1.1) Dval
                      (if fwd then b_of_idx D s.2 idx else ∏ i, (a i).1)
                      (if fwd then ∏ i, (a i).1 else b_of_idx D s.2 idx)| ≤ M_ψ₀ ^ 2 * M_ψ₁ * M_arc := by
                    unfold f_ker_arc; dsimp only
                    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos D.hd₀_pos hD_pos)]
                    have hd0_le : D.d₀ / (Dval : ℝ) ≤ 1 := (div_le_one hD_pos).mpr hc.2.2.1
                    calc
                      D.d₀ / (Dval : ℝ) * |D.ψ₀ _| * |D.ψ₀ _| * |D.ψ₁ _| * |K_maj _|
                          ≤ 1 * M_ψ₀ * M_ψ₀ * M_ψ₁ * M_arc :=
                            mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hd0_le (hψ₀ _) (abs_nonneg _) zero_le_one)
                              (hψ₀ _) (abs_nonneg _) (by linarith)) (hψ₁ _) (abs_nonneg _) (by positivity))
                              (hKmaj _) (abs_nonneg _) (by positivity)
                      _ = M_ψ₀ ^ 2 * M_ψ₁ * M_arc := by ring
                  have hw_nn : 0 ≤ wFree (fun i => a i.1) := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
                  have hm := mul_le_mul_of_nonneg_left hf_le hw_nn
                  have hw_eq2 : wFree (equivA a).2.2 = wFree (fun i => a i.1) := rfl
                  rw [hw_eq2]
                  linarith
                · conv_rhs => rw [if_neg (fun h => hbd h.2.2), mul_zero]
                  push Not at hbd
                  have hgt : R_ψ₁ < |(((if fwd then det2 s.1.1 z' else det2 z' s.1.1) / (Dval : ℤ) : ℤ) : ℝ) / D.Y| := by
                    rw [abs_div, abs_of_pos hY_pos, hdiv_abs, lt_div_iff₀ hY_pos]; exact hbd
                  have hψ0 := hψ₁_supp _ hgt
                  unfold f_ker_arc; dsimp only; rw [hψ0]; simp
              · rw [if_neg hc]
                by_cases hcond : (1 ≤ M.count ⟨⟨((equivA a).1).1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, ((equivA a).1).2⟩⟩,
                    projLineOf ((equivA a).1).1 z'⟩) ∧ (Dval : ℤ) ∣ det2 s.1.1 z' ∧
                    |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y
                · rw [if_pos hcond]
                  exact mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => abs_nonneg _))) zero_le_one
                · rw [if_neg hcond, mul_zero]
            · -- `qr ∉ S_rest`, so every `z'` term vanishes!
              rw [if_neg (fun h => hqr h.1), mul_zero]
              refine le_of_eq (Finset.sum_eq_zero (fun z' _ => ?_))
              dsimp only [termAz]
              rw [if_neg]; intro hc
              apply hqr
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Finset.mem_image.mpr ?_⟩
              exact ⟨⟨⟨(a i.1).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (a i.1).2⟩⟩, projLineOf (a i.1).1 z'⟩,
                Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
                  (Nat.pos_of_ne_zero (by have := hc.1 i.1 (Finset.mem_erase.mp i.2).2; omega))), rfl⟩
          · rw [if_neg hnot]
            refine mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => abs_nonneg _))) ?_
            split_ifs
            · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
            · exact le_rfl
        refine hstep_a.trans ?_
        rw [Fintype.sum_equiv equivA _ (fun p => (M_ψ₀ ^ 2 * M_ψ₁ * M_arc) * wFree p.2.2 *
          if p.2.1 ∈ S_rest ∧ p.1.1 ∉ D.primesOf s.2 then
            ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
              if (1 ≤ M.count ⟨⟨p.1.1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, p.1.2⟩⟩,
                  projLineOf p.1.1 z'⟩) ∧
                 (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y then (1 : ℝ) else 0
          else 0) (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        -- Factor out `(M_ψ₀^2 * M_ψ₁ * M_arc) * ∑ af, wFree af` and collapse `qs` into `u_s ∈ M_tok_star`!
        have hqs_le : ∀ qr : T_rest,
            (∑ qs : T_star, if qr ∈ S_rest ∧ qs.1 ∉ D.primesOf s.2 then
              ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                if (1 ≤ M.count ⟨⟨qs.1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, qs.2⟩⟩,
                    projLineOf qs.1 z'⟩) ∧
                   (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y then (1 : ℝ) else 0
             else 0) ≤
            if qr ∈ S_rest then
              ∑ u_s ∈ M_tok_star,
                ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
                  (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y ∧
                  projLineOf u_s.1.1 z' = u_s.2)).card : ℝ)
            else 0 := by
          intro qr
          by_cases hqr : qr ∈ S_rest
          · rw [if_pos hqr]
            have hrhs_eq :
                ∑ u_s ∈ M_tok_star,
                  ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
                    (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y ∧
                    projLineOf u_s.1.1 z' = u_s.2)).card : ℝ) =
                ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                  ∑ u_s ∈ M_tok_star,
                    if (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y ∧
                       projLineOf u_s.1.1 z' = u_s.2 then (1 : ℝ) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun u_s _ => ?_)
              rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hrhs_eq]
            have hlhs_eq :
                ∑ qs : T_star, (if qr ∈ S_rest ∧ qs.1 ∉ D.primesOf s.2 then
                  ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                    if (1 ≤ M.count ⟨⟨qs.1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, qs.2⟩⟩,
                        projLineOf qs.1 z'⟩) ∧
                       (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y then (1 : ℝ) else 0
                  else 0) =
                ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                  ∑ qs : T_star,
                    if qs.1 ∉ D.primesOf s.2 ∧
                       (1 ≤ M.count ⟨⟨qs.1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, qs.2⟩⟩,
                         projLineOf qs.1 z'⟩) ∧
                       (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y then (1 : ℝ) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun qs _ => ?_)
              by_cases hqs : qs.1 ∉ D.primesOf s.2
              · rw [if_pos ⟨hqr, hqs⟩]; exact Finset.sum_congr rfl (fun z' _ => by simp [hqs])
              · rw [if_neg (fun h => hqs h.2)]; symm; exact Finset.sum_eq_zero (fun z' _ => by simp [hqs])
            rw [hlhs_eq]
            refine Finset.sum_le_sum (fun z' _ => ?_)
            let f_tok : T_star → Tok D := fun qs =>
              ⟨⟨qs.1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, qs.2⟩⟩, projLineOf qs.1 z'⟩
            have hf_inj : Function.Injective f_tok := fun q₁ q₂ h => Subtype.ext (congrArg (fun u => u.1.1) h)
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            rw [← Finset.sum_image (f := fun _ : Tok D => (1 : ℝ)) (g := f_tok) (fun _ _ _ _ h => hf_inj h)]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le_one)
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨qs, hqs, rfl⟩
            have hq := (Finset.mem_filter.mp hqs).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
              (Multiset.count_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hq.2.1)), qs.2, hq.1⟩,
              hq.2.2.1, hq.2.2.2, rfl⟩
          · rw [if_neg hqr]
            exact le_of_eq (Finset.sum_eq_zero (fun _ _ => if_neg (fun h => hqr h.1)))
        have hfact :
            ∑ qs : T_star, ∑ qr : T_rest, ∑ af : T_free,
              (M_ψ₀ ^ 2 * M_ψ₁ * M_arc) * wFree af *
                (if qr ∈ S_rest ∧ qs.1 ∉ D.primesOf s.2 then
                  ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                    if (1 ≤ M.count ⟨⟨qs.1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, qs.2⟩⟩,
                        projLineOf qs.1 z'⟩) ∧
                       (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y then (1 : ℝ) else 0
                 else 0) =
            (M_ψ₀ ^ 2 * M_ψ₁ * M_arc) * (∑ af : T_free, wFree af) *
              ∑ qr : T_rest, ∑ qs : T_star,
                if qr ∈ S_rest ∧ qs.1 ∉ D.primesOf s.2 then
                  ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
                    if (1 ≤ M.count ⟨⟨qs.1, Finset.mem_biUnion.mpr ⟨i_s, Finset.mem_univ _, qs.2⟩⟩,
                        projLineOf qs.1 z'⟩) ∧
                       (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y then (1 : ℝ) else 0
                else 0 := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [hfact]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity)
          (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))))
        calc
          ∑ qr : T_rest, ∑ qs : T_star, _ ≤ ∑ qr : T_rest, if qr ∈ S_rest then
              ∑ u_s ∈ M_tok_star,
                ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
                  (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y ∧
                  projLineOf u_s.1.1 z' = u_s.2)).card : ℝ) else 0 := Finset.sum_le_sum (fun qr _ => hqs_le qr)
          _ = ∑ _qr ∈ S_rest, ∑ u_s ∈ M_tok_star, _ := by rw [← Finset.sum_filter]; simp
      -- Apply `card_arc_congruence_le` to every `u_s ∈ M_tok_star`!
      have hu_cong : ∀ u_s ∈ M_tok_star,
          ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
            (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y ∧
            projLineOf u_s.1.1 z' = u_s.2)).card : ℝ) ≤
          135 * C_arc_box ^ 2 * D.Y * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5)) := by
        intro u_s hu_s
        have hu_not : u_s.1.1 ∉ D.primesOf s.2 := (Finset.mem_filter.mp hu_s).2.2
        have hp_u : Nat.Prime u_s.1.1 := D.mem_P_all_prime u_s.1.2
        have hndvd_u : ¬ u_s.1.1 ∣ Dval := not_dvd_D_of_idx_of_not_mem D s.2 idx hp_u hu_not
        have hcard := card_arc_congruence_le D hp3 s.1.2 hok_s.1 (R_ψ₁ := R_ψ₁) hY hDval_pos
          (h426_good s hok_s.2 idx) hp_u hndvd_u u_s.2
        have hinv : (u_s.1.1 : ℝ)⁻¹ ≤ p_min⁻¹ := inv_anti₀ hpmin_pos (hpmin u_s.1.1 u_s.1.2)
        exact hcard.trans (mul_le_mul_of_nonneg_left (add_le_add hinv le_rfl) (by positivity))
      have hcard_I : I.card = 1 + R_I.card := by
        have := Finset.card_erase_add_one hi_s_mem; dsimp [R_I]; omega
      have hcap_prod : (S_rest.card : ℝ) * (M_tok_star.card : ℝ) ≤ (max 1 (cap : ℝ)) ^ K := by
        calc
          (S_rest.card : ℝ) * (M_tok_star.card : ℝ)
              ≤ (cap : ℝ) ^ R_I.card * (cap : ℝ) :=
                mul_le_mul (by exact_mod_cast hS_rest_le) hM_star_card (Nat.cast_nonneg _) (by positivity)
          _ = (cap : ℝ) ^ I.card := by rw [hcard_I, pow_add, pow_one, mul_comm]
          _ ≤ (max 1 (cap : ℝ)) ^ I.card := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _
          _ ≤ (max 1 (cap : ℝ)) ^ K := pow_le_pow_right₀ (le_max_left 1 _)
                ((Finset.card_le_univ I).trans (by simp))
      have hdouble_le :
          (∑ _qr ∈ S_rest, ∑ u_s ∈ M_tok_star,
            ((D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧
              (Dval : ℤ) ∣ det2 s.1.1 z' ∧ |((det2 s.1.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y ∧
              projLineOf u_s.1.1 z' = u_s.2)).card : ℝ)) ≤
          (max 1 (cap : ℝ)) ^ K * (135 * C_arc_box ^ 2 * D.Y * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5))) := by
        calc
          _ ≤ ∑ _qr ∈ S_rest, ∑ _u_s ∈ M_tok_star,
                (135 * C_arc_box ^ 2 * D.Y * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5))) :=
                Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum hu_cong)
          _ = ((S_rest.card : ℝ) * (M_tok_star.card : ℝ)) *
                (135 * C_arc_box ^ 2 * D.Y * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5))) := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (max 1 (cap : ℝ)) ^ K * (135 * C_arc_box ^ 2 * D.Y * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5))) :=
                mul_le_mul_of_nonneg_right hcap_prod (by positivity)
      calc
        _ ≤ (M_ψ₀ ^ 2 * M_ψ₁ * M_arc) * (∑ af : T_free, wFree af) *
              ((max 1 (cap : ℝ)) ^ K * (135 * C_arc_box ^ 2 * D.Y * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5)))) :=
            h1.trans (mul_le_mul_of_nonneg_left hdouble_le (mul_nonneg (by positivity)
              (Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _)))))
        _ ≤ (M_ψ₀ ^ 2 * M_ψ₁ * M_arc) * (max 1 S_band) ^ K *
              ((max 1 (cap : ℝ)) ^ K * (135 * C_arc_box ^ 2 * D.Y * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5)))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_wFree_le (by positivity)) (by positivity)
        _ = 135 * C_arc_box ^ 2 * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) *
              (max 1 (cap : ℝ)) ^ K * (max 1 S_band) ^ K * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5)) := by ring
    -- Average over `idx` and multiply by `v₀^|S| * ((1 - |ϑ|) V_min)^{-|I|}`!
    let termIdx (idx : Fin K → Fin (J + 1)) : ℝ :=
      ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
        ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
          let Dval := D_of_idx D s.2 idx
          let bval := b_of_idx D s.2 idx
          let aval := ∏ i : Fin K, (a i).1
          let detv := if fwd then det2 s.1.1 z' else det2 z' s.1.1
          let b0 := if fwd then bval else aval
          let a0 := if fwd then aval else bval
          if (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
              projLineOf (a i).1 z'⟩) ∧
             (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
            (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
              |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
              |f_ker_arc D K_maj detv Dval b0 a0|
          else 0
    have havg_le :
        (((J + 1 : ℝ) ^ K)⁻¹ * ∑ idx : Fin K → Fin (J + 1), termIdx idx) ≤
          135 * C_arc_box ^ 2 * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) *
            (max 1 (cap : ℝ)) ^ K * (max 1 S_band) ^ K * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5)) := by
      have hsum_le := Finset.sum_le_sum (fun idx (_ : idx ∈ Finset.univ) => hidx_le idx)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow] at hsum_le
      have hpos : (0 : ℝ) < ((J + 1 : ℝ) ^ K) := by positivity
      calc
        (((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1), termIdx idx
            ≤ (((J + 1 : ℝ) ^ K)⁻¹) * (((J + 1 : ℝ) ^ K) *
                (135 * C_arc_box ^ 2 * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) *
                  (max 1 (cap : ℝ)) ^ K * (max 1 S_band) ^ K * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5)))) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le) (by positivity)
        _ = 135 * C_arc_box ^ 2 * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) *
              (max 1 (cap : ℝ)) ^ K * (max 1 S_band) ^ K * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
    have hvS : v₀ ^ S.card ≤ v₀ ^ K := pow_le_pow_right₀ hv₀ ((Finset.card_le_univ S).trans (by simp))
    have hVI : (1 / ((1 - |(ϑ : ℝ)|) * V_min)) ^ I.card ≤ (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left 1 _) ((Finset.card_le_univ I).trans (by simp)))
    have hpref_le := mul_le_mul hvS hVI (by positivity) (by positivity)
    have hbody_nn : 0 ≤ (((J + 1 : ℝ) ^ K)⁻¹) * ∑ idx : Fin K → Fin (J + 1),
        ∑ a ∈ (Finset.univ : Finset (BandChoice D)).filter (fun a => ∀ i, (a i).1 ∉ D.primesOf s.2),
          ∑ z' ∈ D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3),
            let Dval := D_of_idx D s.2 idx
            let bval := b_of_idx D s.2 idx
            let aval := ∏ i : Fin K, (a i).1
            let detv := if fwd then det2 s.1.1 z' else det2 z' s.1.1
            let b0 := if fwd then bval else aval
            let a0 := if fwd then aval else bval
            if (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
                projLineOf (a i).1 z'⟩) ∧
               (Dval : ℤ) ∣ detv ∧ D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
              (∏ i ∈ (Finset.univ : Finset (Fin K)) \ I,
                |ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩|) *
                |f_ker_arc D K_maj detv Dval b0 a0|
            else 0 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun idx _ => Finset.sum_nonneg (fun a _ =>
        Finset.sum_nonneg (fun z' _ => by
          dsimp only
          by_cases hc : (∀ i ∈ I, 1 ≤ M.count ⟨⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩,
              projLineOf (a i).1 z'⟩) ∧
              (D_of_idx D s.2 idx : ℤ) ∣ (if fwd then det2 s.1.1 z' else det2 z' s.1.1) ∧
              D.d₀ ≤ (D_of_idx D s.2 idx : ℝ) ∧ (D_of_idx D s.2 idx : ℝ) < 2 * D.d₀
          · rw [if_pos hc]; exact mul_nonneg (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (abs_nonneg _)
          · rw [if_neg hc]))))
    have hfin := mul_le_mul hpref_le havg_le hbody_nn (by positivity)
    linarith
  · rw [if_neg hok_s]; positivity

/-- **Complete `O_j^{(arc)}` Summed Sector Contraction (`paper/main.tex` line 662 / LWW (4.134)):**
sums all `4^K - 1` nonempty transfer sectors `(S, I) ≠ (∅, ∅)` using `symOKernelSector_norm_le`
and `ReturnMomentOperatorBounds.ind_operator_sum_norm_le`! -/
theorem symO_arc_sum_norm_le {R cap : ℕ} (K_maj : ℤ → ℝ) (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3)
    (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) (ϑ : ℝˣ) (hϑ : |(ϑ : ℝ)| < 1)
    {v₀ V_min R_ψ₁ M_ψ₀ M_ψ₁ M_arc S_band p_min : ℝ}
    (hY : 1 ≤ D.Y) (hRψ₁ : 1 ≤ R_ψ₁) (hv₀ : 1 ≤ v₀)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hpmin_pos : 0 < p_min) (hpmin : ∀ p ∈ D.P_all, p_min ≤ (p : ℝ))
    (hψ₀ : ∀ t, |D.ψ₀ t| ≤ M_ψ₀) (hψ₁ : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (hψ₁_supp : ∀ t : ℝ, R_ψ₁ < |t| → D.ψ₁ t = 0)
    (hKmaj : ∀ n : ℤ, |K_maj n| ≤ M_arc)
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hSband_nn : 0 ≤ S_band)
    (h426_good : ∀ (s : D.State), D.goodStateOK p3.2.2 s →
      ∀ (idx : Fin K → Fin (J + 1)) (ℓ : ℤ), 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
        D.Y ^ (-(4 : ℝ) / 5) ≤ distZ ((ℓ : ℝ) * ((D_of_idx D s.2 idx : ℝ) * tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2)))
    (k : Fin (2 * R)) (v : SymState D cap → ℂ) :
    let pairs := ((Finset.univ : Finset (Fin K)).powerset ×ˢ
      (Finset.univ : Finset (Fin K)).powerset).filter (fun p => p.1.Nonempty ∨ p.2.Nonempty)
    let C_arc_box : ℝ := max 16 R_ψ₁
    let C_arc_0 : ℝ := 80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * v₀ ^ K * (max 1 S_band) ^ K
    let ε_arc : ℝ := 135 * C_arc_box ^ 2 * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * v₀ ^ K *
      (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K *
      (max 1 (cap : ℝ)) ^ K * (max 1 S_band) ^ K * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5))
    ∑ p ∈ pairs, wNorm (muSym D ν)
        (kernelOp (symOKernelSector D ν ϑ (edgeKernelGoodArc D K_maj p3 k) p.1 p.2) v) ≤
      (4 : ℝ) ^ K * Real.sqrt (max C_arc_0 ε_arc * ε_arc) * wNorm (muSym D ν) v := by
  classical
  intro pairs C_arc_box C_arc_0 ε_arc
  have hY_pos : 0 < D.Y := lt_of_lt_of_le zero_lt_one hY
  have hM0_nn : 0 ≤ M_ψ₀ := (abs_nonneg _).trans (hψ₀ 0)
  have hM1_nn : 0 ≤ M_ψ₁ := (abs_nonneg _).trans (hψ₁ 0)
  have hMarc_nn : 0 ≤ M_arc := (abs_nonneg _).trans (hKmaj 0)
  have h1mϑ_pos : 0 < 1 - |(ϑ : ℝ)| := by linarith
  have hC0_nn : 0 ≤ C_arc_0 := by dsimp [C_arc_0]; positivity
  have hε_nn : 0 ≤ ε_arc := by dsimp [ε_arc, C_arc_box]; positivity
  have hv₀_pos : 0 < v₀ := lt_of_lt_of_le zero_lt_one hv₀
  let R_bd : Finset (Fin K) → Finset (Fin K) → ℝ := fun _ I => if I.Nonempty then ε_arc else max C_arc_0 ε_arc
  let C_bd : Finset (Fin K) → Finset (Fin K) → ℝ := fun S _ => if S.Nonempty then ε_arc else max C_arc_0 ε_arc
  have hS_le_C0 : 80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * v₀ ^ K * S_band ^ K ≤ C_arc_0 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSband_nn (le_max_right _ _) K) (by positivity)
  have hsector : ∀ p ∈ pairs,
      wNorm (muSym D ν) (kernelOp (symOKernelSector D ν ϑ (edgeKernelGoodArc D K_maj p3 k) p.1 p.2) v) ≤
        Real.sqrt (R_bd p.1 p.2 * C_bd p.1 p.2) * wNorm (muSym D ν) v := by
    intro ⟨S, I⟩ _
    have hrow : ∀ x : SymState D cap,
        ∑ y : SymState D cap,
          symOKernelAbsSector D ν ϑ (edgeKernelGoodArc D K_maj p3 k) S I x y *
            (v₀ ^ y.2.1.card / v₀ ^ x.2.1.card) ≤ R_bd S I := by
      intro x
      have heq_k : edgeKernelGoodArc D K_maj p3 k = edgeKernelGoodOf D (f_ker_arc D K_maj) p3 (k.1 % 2 == 0) := by
        ext s t; exact edgeKernelGoodArc_eq_of D K_maj p3 k s t
      rw [heq_k]; dsimp only [R_bd]
      by_cases hI : I.Nonempty
      · rw [if_pos hI]
        exact arc_row_sum_nonempty_le D K_maj p3 hp3 ν ϑ hϑ hY hv₀ hVmin_pos hVmin
          hpmin_pos hpmin hψ₀ hψ₁ hψ₁_supp hKmaj hSband hSband_nn h426_good (k.1 % 2 == 0) S I hI x
      · rw [if_neg hI, Finset.not_nonempty_iff_eq_empty.mp hI]
        exact (arc_row_sum_empty_le D K_maj p3 hp3 ν ϑ hϑ hY hRψ₁ hv₀ hVmin_pos hVmin
          hψ₀ hψ₁ hψ₁_supp hKmaj hSband hSband_nn (k.1 % 2 == 0) S x).trans
          (hS_le_C0.trans (le_max_left _ _))
    have hcol : ∀ y : SymState D cap,
        ∑ x : SymState D cap,
          symOKernelAbsSector D ν ϑ (fun t s => edgeKernelGoodArc D K_maj p3 k s t) I S y x *
            (v₀ ^ x.2.1.card / v₀ ^ y.2.1.card) ≤ C_bd S I := by
      intro y
      have heq_k : (fun t s => edgeKernelGoodArc D K_maj p3 k s t) =
          edgeKernelGoodOf D (f_ker_arc D K_maj) p3 (!(k.1 % 2 == 0)) := by
        ext t s; exact flip_edgeKernelGoodArc_eq_of D K_maj p3 k t s
      rw [heq_k]; dsimp only [C_bd]
      by_cases hS : S.Nonempty
      · rw [if_pos hS]
        exact arc_row_sum_nonempty_le D K_maj p3 hp3 ν ϑ hϑ hY hv₀ hVmin_pos hVmin
          hpmin_pos hpmin hψ₀ hψ₁ hψ₁_supp hKmaj hSband hSband_nn h426_good (!(k.1 % 2 == 0)) I S hS y
      · rw [if_neg hS, Finset.not_nonempty_iff_eq_empty.mp hS]
        exact (arc_row_sum_empty_le D K_maj p3 hp3 ν ϑ hϑ hY hRψ₁ hv₀ hVmin_pos hVmin
          hψ₀ hψ₁ hψ₁_supp hKmaj hSband hSband_nn (!(k.1 % 2 == 0)) I y).trans
          (hS_le_C0.trans (le_max_left _ _))
    exact symOKernelSector_norm_le D ν hν ϑ (edgeKernelGoodArc D K_maj p3 k) S I hv₀_pos
      (by dsimp [R_bd]; split_ifs <;> [exact hε_nn; exact le_trans hC0_nn (le_max_left _ _)])
      (by dsimp [C_bd]; split_ifs <;> [exact hε_nn; exact le_trans hC0_nn (le_max_left _ _)])
      hrow hcol v
  have hsum := ind_operator_sum_norm_le K ε_arc (max C_arc_0 ε_arc) hε_nn (le_max_right _ _) R_bd C_bd
    (fun S I => by dsimp [C_bd]; split_ifs <;> [exact hε_nn; exact le_trans hC0_nn (le_max_left _ _)])
    (fun S I hI => by dsimp [R_bd]; rw [if_pos hI])
    (fun S => by dsimp [R_bd]; exact le_rfl)
    (fun S I hS => by dsimp [C_bd]; rw [if_pos hS])
    (fun I => by dsimp [C_bd]; exact le_rfl)
  calc
    ∑ p ∈ pairs, wNorm (muSym D ν)
        (kernelOp (symOKernelSector D ν ϑ (edgeKernelGoodArc D K_maj p3 k) p.1 p.2) v)
        ≤ ∑ p ∈ pairs, Real.sqrt (R_bd p.1 p.2 * C_bd p.1 p.2) * wNorm (muSym D ν) v :=
          Finset.sum_le_sum hsector
    _ = (∑ p ∈ pairs, Real.sqrt (R_bd p.1 p.2 * C_bd p.1 p.2)) * wNorm (muSym D ν) v :=
          (Finset.sum_mul ..).symm
    _ ≤ (4 : ℝ) ^ K * Real.sqrt (max C_arc_0 ε_arc * ε_arc) * wNorm (muSym D ν) v :=
          mul_le_mul_of_nonneg_right hsum (wNorm_nonneg _ _)

end ArcTransferOperator

/-! ## Section 5: Combined Unmodified Edge Contraction (`hUnmod`) & Axiom Audit -/

section UnmodifiedEdgeAssembly

variable {K J : ℕ} (D : DyadOperatorData K J)

/-- **Complete Unmodified Edge Spectral Contraction (`hUnmod` for Proposition 4.4 / `paper/main.tex` lines 656–663):**
combines `symO_norm_le_three_parts`, `symO_zero_norm_le`, `symO_ind_sum_norm_le`, and
`symO_arc_sum_norm_le` to derive
`∀ (k : Fin (2 * R)) (v : SymState D cap → ℂ), wNorm (muSym D ν) (symO D p3 ν ϑ k v) ≤ B_unmod * wNorm (muSym D ν) v`
(taking `B_unmod = L ^ (-G)` with `G = 5.8` at `K = 26`, `Ω = 27`). -/
theorem symO_unmodified_contraction {R cap : ℕ} (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3)
    (ν : D.PrimeElt → ℝ) (hν : ∀ p, 0 < ν p) (ϑ : ℝˣ) (hϑ : |(ϑ : ℝ)| < 1)
    (K_maj : ℤ → ℝ) (hKarc_split : ∀ n : ℤ, D.K_arc n = (if n = 0 then (1 : ℝ) else 0) - K_maj n)
    {v₀ V_min R_ψ₁ M_ψ₀ M_ψ₁ M_arc D_maj C_μ C_hat ε_tail S_band Δ_atom K_geom_row C_wI ε_exc p_min B_unmod : ℝ}
    (hY : 1 ≤ D.Y) (hRψ₁ : 1 ≤ R_ψ₁) (hv₀ : 1 ≤ v₀)
    (hVmin_pos : 0 < V_min) (hVmin : ∀ i : Fin K, V_min ≤ D.V_band i)
    (hpmin_pos : 0 < p_min) (hpmin : ∀ p ∈ D.P_all, p_min ≤ (p : ℝ))
    (hDmaj : 1 ≤ D_maj) (hY_Dmaj : 2 * D_maj ≤ D.Y)
    (hCμ : 0 ≤ C_μ) (hChat : 0 ≤ C_hat) (hεtail : 0 ≤ ε_tail)
    (hSband_nn : 0 ≤ S_band) (hΔ_nn : 0 ≤ Δ_atom) (hKgeom_nn : 0 ≤ K_geom_row)
    (hCwI : 0 ≤ C_wI) (hε_nn : 0 ≤ ε_exc)
    -- Smooth cutoffs `ψ₀, ψ₁` & `K_maj` bounds
    (hψ₀_bd : ∀ t, |D.ψ₀ t| ≤ M_ψ₀)
    (hψ₁_bd : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (hψ₁_supp : ∀ t : ℝ, R_ψ₁ < |t| → D.ψ₁ t = 0)
    (hKmaj_bd : ∀ n : ℤ, |K_maj n| ≤ M_arc)
    (hμa_supp : ∀ a : BandChoice D,
      D.ψ₀ (((∏ i : Fin K, (a i).1 : ℕ) : ℝ) / D.Y) ≠ 0 →
      (∏ i : Fin K, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩) ≤ C_μ / D.Y)
    -- Fourier representation of `ψ₁` and minor-arc representation of `D.K_arc`
    (ψ₁_hat : ℝ → ℂ) (hψ₁_int : Integrable ψ₁_hat volume)
    (hψ₁_fourier : ∀ t : ℝ, ((D.ψ₁ t : ℝ) : ℂ) = ∫ v : ℝ, ψ₁_hat v * eC (v * t))
    (hψ₁_main : ∫ v in {v : ℝ | |v| ≤ D_maj / 2}, ‖ψ₁_hat v‖ ≤ C_hat)
    (hψ₁_tail : ∫ v in {v : ℝ | D_maj / 2 < |v|}, ‖ψ₁_hat v‖ ≤ ε_tail)
    (S_minor : Set ℝ) (hS_meas : MeasurableSet S_minor) (hS_sub : S_minor ⊆ Set.Icc (0 : ℝ) 1)
    (hS_minor : ∀ φ ∈ S_minor, ∀ (d : ℕ) (c : ℤ), 1 ≤ d → (d : ℝ) ≤ D_maj →
      2 * D_maj / D.Y < |φ - (c : ℝ) / (d : ℝ)|)
    (hKarc_fourier : ∀ n : ℤ, ((D.K_arc n : ℝ) : ℂ) = ∫ φ in S_minor, eC (φ * (n : ℝ)))
    -- Prime-band mass and geometric kernel collision bounds
    (hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band)
    (hΔ : ∀ p : D.PrimeElt, |ν p| ≤ Δ_atom)
    (hKz_row : ∀ (pref : PrimePrefix D), D.d₀ ≤ (D_of_prefix D pref : ℝ) →
      ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (b a : BandChoice D),
        ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
          (if ((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 z.1 z'.1 then
            |(D.d₀ / (D_of_prefix D pref : ℝ)) * D.ψ₀ (((∏ i, (a i).1 : ℕ) : ℝ) / D.Y) *
              D.ψ₀ (((∏ i, (b i).1 : ℕ) : ℝ) / D.Y) *
              D.ψ₁ (((det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) : ℤ) : ℝ) / D.Y) *
              D.K_arc (det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) - ((∏ i, (b i).1 : ℕ) : ℤ) +
                ((∏ i, (a i).1 : ℕ) : ℤ))|
           else 0) ≤ K_geom_row)
    (hKz_col : ∀ (pref : PrimePrefix D), D.d₀ ≤ (D_of_prefix D pref : ℝ) →
      ∀ (z' : {z : ℤ × ℤ // z ∈ D.Z_box}) (b a : BandChoice D),
        ∑ z : {z : ℤ × ℤ // z ∈ D.Z_box},
          (if ((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 z.1 z'.1 then
            |(D.d₀ / (D_of_prefix D pref : ℝ)) * D.ψ₀ (((∏ i, (a i).1 : ℕ) : ℝ) / D.Y) *
              D.ψ₀ (((∏ i, (b i).1 : ℕ) : ℝ) / D.Y) *
              D.ψ₁ (((det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) : ℤ) : ℝ) / D.Y) *
              D.K_arc (det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) - ((∏ i, (b i).1 : ℕ) : ℤ) +
                ((∏ i, (a i).1 : ℕ) : ℤ))|
           else 0) ≤ K_geom_row)
    -- Good-state `(4.26)` and `(4.27)` structural matching
    (hgood_426_pref : ∀ (s : D.State), D.goodStateOK p3.2.2 s →
      ∀ ℓ : ℤ, 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
        D.Y ^ (-(4 : ℝ) / 5) ≤ distZ ((ℓ : ℝ) * ((D.D_of_list s.2 : ℝ) * tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2)))
    (hgood_426_idx : ∀ (s : D.State), D.goodStateOK p3.2.2 s →
      ∀ (idx : Fin K → Fin (J + 1)) (ℓ : ℤ), 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
        D.Y ^ (-(4 : ℝ) / 5) ≤ distZ ((ℓ : ℝ) * ((D_of_idx D s.2 idx : ℝ) * tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2)))
    (hgd_DZ : ∀ (I : Finset (Fin K)) (hI : I.Nonempty) (p : D.PrimeList)
        (idx : Fin K → Fin (J + 1))
        (q_rest : ∀ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, {q : ℕ // q ∈ D.P_band i.1}),
      ((D_of_idx D p idx * ∏ i : {i : Fin K // i ∈ I.erase (I.max' hI)}, (q_rest i).1 : ℕ) : ℤ) ∈
        (D.gd_at (D.primesOf p)).DZ I)
    (hgd_Tf : ∀ (I : Finset (Fin K)) (_hI : I.Nonempty) (p : D.PrimeList)
        (a_free : ∀ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K)) \ I}, {q : ℕ // q ∈ D.P_band i.1}),
      ((∏ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K)) \ I}, (a_free i).1 : ℕ) : ℤ) ∈
        (D.gd_at (D.primesOf p)).Tf I ∧
      (∏ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K)) \ I},
        |ν ⟨(a_free i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (a_free i).2⟩⟩|) ≤
        C_wI * (D.gd_at (D.primesOf p)).wI I
          ((∏ i : {i : Fin K // i ∈ (Finset.univ : Finset (Fin K)) \ I}, (a_free i).1 : ℕ) : ℤ))
    (hgd_δI : ∀ (I : Finset (Fin K)) (hI : I.Nonempty) (p : D.PrimeList) (q : ℕ),
      q ∈ D.P_band (I.max' hI) → 16 / (q : ℝ) ≤ (D.gd_at (D.primesOf p)).δI I)
    (hgd_ηI : ∀ (I : Finset (Fin K)) (_hI : I.Nonempty) (p : D.PrimeList),
      (D.gd_at (D.primesOf p)).ηI I ≤ ε_exc)
    -- Three-part numerical budget `B₀ + B_ind + B_arc ≤ B_unmod`
    (hbudget :
      let C_box : ℝ := 512 * 256 * R_ψ₁
      let G_div_Y : ℝ := (480 * C_box ^ 2 + 2) * ((1 + Real.log D.Y) / D_maj) +
        (208 * C_box) * (D.Y ^ (-(1 : ℝ) / 5) * (1 + Real.log D.Y))
      let B₀ : ℝ := 3 * C_μ * M_ψ₀ ^ 2 * (C_hat * G_div_Y + ε_tail * (150 * C_box ^ 2)) +
        (K : ℝ) * K_geom_row * S_band ^ (K - 1) * Δ_atom
      let C_ind_0 : ℝ := 16 * M_ψ₀ ^ 2 * M_ψ₁ * v₀ ^ K * (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K *
        (max 1 S_band) ^ K
      let ε_ind : ℝ := 16 * M_ψ₀ ^ 2 * M_ψ₁ * v₀ ^ K * (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K *
        (((cap : ℝ) / ((J + 1 : ℝ) ^ K)) * (max 1 S_band) ^ K + (max 1 (cap : ℝ)) ^ K * C_wI * ε_exc)
      let B_ind : ℝ := (4 : ℝ) ^ K * Real.sqrt (max C_ind_0 ε_ind * ε_ind)
      let C_arc_box : ℝ := max 16 R_ψ₁
      let C_arc_0 : ℝ := 80 * R_ψ₁ * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * v₀ ^ K * (max 1 S_band) ^ K
      let ε_arc : ℝ := 135 * C_arc_box ^ 2 * M_ψ₀ ^ 2 * M_ψ₁ * (D.Y * M_arc) * v₀ ^ K *
        (max 1 (1 / ((1 - |(ϑ : ℝ)|) * V_min))) ^ K *
        (max 1 (cap : ℝ)) ^ K * (max 1 S_band) ^ K * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5))
      let B_arc : ℝ := (4 : ℝ) ^ K * Real.sqrt (max C_arc_0 ε_arc * ε_arc)
      B₀ + B_ind + B_arc ≤ B_unmod)
    (k : Fin (2 * R)) (v : SymState D cap → ℂ) :
    wNorm (muSym D ν) (symO D p3 ν ϑ k v) ≤ B_unmod * wNorm (muSym D ν) v := by
  have h3 := symO_norm_le_three_parts D p3 ν hν ϑ K_maj hKarc_split k v
  have h0 := symO_zero_norm_le D p3 hp3 ν hν ϑ (le_of_lt hϑ) hY hRψ₁ hDmaj hY_Dmaj hCμ hChat hεtail
    hSband_nn hΔ_nn hKgeom_nn hSband hΔ hψ₀_bd hμa_supp hψ₁_supp ψ₁_hat hψ₁_int hψ₁_fourier hψ₁_main hψ₁_tail
    S_minor hS_meas hS_sub hS_minor hKarc_fourier (fun s hs => hgood_426_pref s hs.2) hKz_row hKz_col k v
  have hind := symO_ind_sum_norm_le D p3 hp3 ν hν ϑ hϑ hv₀ hVmin_pos hVmin hψ₀_bd hψ₁_bd
    hSband hSband_nn hCwI hε_nn hgd_DZ hgd_Tf hgd_δI hgd_ηI k v
  have harc := symO_arc_sum_norm_le D K_maj p3 hp3 ν hν ϑ hϑ hY hRψ₁ hv₀ hVmin_pos hVmin
    hpmin_pos hpmin hψ₀_bd hψ₁_bd hψ₁_supp hKmaj_bd hSband hSband_nn hgood_426_idx k v
  have hsum := h3.trans (add_le_add (add_le_add h0 hind) harc)
  have hmul : (_ + _ + _) * wNorm (muSym D ν) v ≤ B_unmod * wNorm (muSym D ν) v :=
    mul_le_mul_of_nonneg_right hbudget (wNorm_nonneg _ _)
  linarith

end UnmodifiedEdgeAssembly

/-! ## Axiom Audit -/

#print axioms symOKernel_eq_sum_sectors
#print axioms symO_norm_le_three_parts
#print axioms symOKernelAbsSector_mul_mu_symm
#print axioms symOKernelSector_norm_le
#print axioms prod_count_mul_theta_pow_le
#print axioms avg_permK_eq_avg_lastIdx
#print axioms parseval_trig_poly_Icc
#print axioms K0_collision_schur_le
#print axioms K0_uncoupled_prefix_norm_le
#print axioms symO_zero_norm_le
#print axioms card_det2_eq_of_refPositionOK_le_16
#print axioms symOKernelAbsSector_row_sum_le_avg_idx
#print axioms ind_row_sum_empty_le
#print axioms ind_row_sum_nonempty_le
#print axioms symO_ind_sum_norm_le
#print axioms card_arc_bounded_det_le
#print axioms card_arc_congruence_le
#print axioms arc_row_sum_empty_le
#print axioms arc_row_sum_nonempty_le
#print axioms symO_arc_sum_norm_le
#print axioms symO_unmodified_contraction

end
end Goldbach.ReturnMomentHistory.UnmodifiedEdge
