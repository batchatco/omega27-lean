import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Proposition 4.4: Signed Return-Moment Operator-Norm Bounds

This file formalizes the core analytic cancellation inequalities of Proposition 4.4
(Lü–Wang–Wu v2 `(4.124)–(4.147)` transferred to determinant `N` at `K = 26`):

1. **Weighted Schur Test & Operator-Chain Norm Product** (`weighted_schur_inner_le`,
   `weighted_schur_norm_le`, `operator_chain_inner_le`):
   general measure-weighted Schur test on finite state spaces `(X, μ)` with positive weight `w`,
   and inductive norm product bound across an operator chain `A_0 ∘ ⋯ ∘ A_{m-1}`.
2. **`O_j^{(0)}` Minor-Arc Cancellation Chain (`(4.129)–(4.130)`)**:
   - Dirichlet pigeonhole approximation (`dirichlet_approximation`) and minor-arc denominator
     lower bound `D_maj < d ≤ Q` (`dirichlet_minor_arc_denom_gt`);
   - Exact determinant-phase tensor factorization and norm-square bound
     `‖K_det f‖₂ ≤ M_T² ‖f‖₂` (`det_phase_tensor_factor`, `tensor_det_kernel_norm_le`);
   - Exact Fejér geometric-series exponential sum bound `‖∑_{n=-B}^B e(θ n)‖ ≤ fejerCap (2B+1) θ`
     (`norm_e_sub_one_ge`, `geom_exp_sum_le`);
   - Gram-matrix operator norm bound and explicit Diophantine block-of-`d` reciprocal sum
     `≤ (4 A' / d + 2) * (4 (2 B' + 1) + d (1 + log d))`
     (`sum_fejerCap_block_le`, `sum_fejerCap_Icc_le`, `det_phase_minor_arc_norm_le`).
3. **`O_j^{(ind)}` Indicator Transfer Bounds (`(4.131)–(4.132)`)**:
   - Repeated-coordinate damping `h * ϑ^(h - 1) ≤ 1 / (1 - ϑ)` (`nat_mul_theta_pow_le`);
   - Affine-line unique residue class mod `p_*` (`affine_line_unique_residue`);
   - Exact one-sided window separation `distZ ((D Z_I - D' Z'_I) T_f r̃) ≤ 255 / (16 p_*) < 16 / p_*`
     (`window_separation_lt_16_div_p`);
   - Complete `(S, I)` Schur table and `4^K` sum (`ind_operator_sum_norm_le`).
4. **`O_j^{(arc)}` Lattice-Box Congruence Count (`(4.133)–(4.134)`)**:
   - Exact bound `#{(k₁, k₂) ∈ [a₁, a₁+A) × [a₂, a₂+B) : p ∣ det(B_D k, ℓ)} ≤ A B / p + max(A, B)`
     for invertible `B_D mod p` and nonzero `ℓ mod p` (`lattice_box_congruence_card_le`).
5. **Proposition 4.4 Return-Moment Assembly & `K = 26` (`Ω = 27`) Parameter Verification**:
   - Low-rank + high-rank + `E_mem` assembly bound (`prop44_return_moment_assembly`);
   - Exact verification of all Table 1 conservative margins at `K = 26` and failure of `K = 25`
     (`omega27_prop44_exponents_check`).
-/

namespace Goldbach.ReturnMomentOperatorBounds

open scoped BigOperators

/-! ### Section 1: Weighted Schur Test & Operator-Chain Norm Product -/

/-- Weighted `L²(X, μ)` inner product `∑ x, conj(f x) * g x * μ x`. -/
noncomputable def wInner {X : Type*} [Fintype X] (μ : X → ℝ) (f g : X → ℂ) : ℂ :=
  ∑ x, starRingEnd ℂ (f x) * g x * (μ x : ℂ)

/-- Weighted `L²(X, μ)` squared norm `∑ x, ‖f x‖² * μ x`. -/
noncomputable def wNormSq {X : Type*} [Fintype X] (μ : X → ℝ) (f : X → ℂ) : ℝ :=
  ∑ x, ‖f x‖ ^ 2 * μ x

/-- Weighted `L²(X, μ)` norm `√(∑ x, ‖f x‖² * μ x)`. -/
noncomputable def wNorm {X : Type*} [Fintype X] (μ : X → ℝ) (f : X → ℂ) : ℝ :=
  Real.sqrt (wNormSq μ f)

/-- Matrix-kernel operator `(kernelOp M g)(x) = ∑ y, M x y * g y`. -/
noncomputable def kernelOp {X : Type*} [Fintype X] (M : X → X → ℂ) (g : X → ℂ) : X → ℂ :=
  fun x => ∑ y, M x y * g y

lemma wNormSq_nonneg {X : Type*} [Fintype X] {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : X → ℂ) :
    0 ≤ wNormSq μ f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hμ x)

lemma wNorm_nonneg {X : Type*} [Fintype X] (μ : X → ℝ) (f : X → ℂ) : 0 ≤ wNorm μ f :=
  Real.sqrt_nonneg _

lemma wInner_self_eq_wNormSq {X : Type*} [Fintype X] (μ : X → ℝ) (f : X → ℂ) :
    wInner μ f f = (wNormSq μ f : ℂ) := by
  unfold wInner wNormSq
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  have h : starRingEnd ℂ (f x) * f x = (‖f x‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [h]

/-- Weighted Cauchy–Schwarz `‖wInner μ f g‖ ≤ wNorm μ f * wNorm μ g`. -/
theorem wInner_le_wNorm_mul_wNorm {X : Type*} [Fintype X] {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (f g : X → ℂ) :
    ‖wInner μ f g‖ ≤ wNorm μ f * wNorm μ g := by
  have h1 : ‖wInner μ f g‖ ≤ ∑ x, (‖f x‖ * Real.sqrt (μ x)) * (‖g x‖ * Real.sqrt (μ x)) := by
    calc
      ‖wInner μ f g‖
          ≤ ∑ x, ‖starRingEnd ℂ (f x) * g x * (μ x : ℂ)‖ := norm_sum_le _ _
      _ = ∑ x, (‖f x‖ * Real.sqrt (μ x)) * (‖g x‖ * Real.sqrt (μ x)) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
              Real.norm_of_nonneg (hμ x)]
            have hsq : Real.sqrt (μ x) * Real.sqrt (μ x) = μ x := Real.mul_self_sqrt (hμ x)
            calc
              ‖f x‖ * ‖g x‖ * μ x = ‖f x‖ * ‖g x‖ * (Real.sqrt (μ x) * Real.sqrt (μ x)) := by
                rw [hsq]
              _ = (‖f x‖ * Real.sqrt (μ x)) * (‖g x‖ * Real.sqrt (μ x)) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => ‖f x‖ * Real.sqrt (μ x)) (fun x => ‖g x‖ * Real.sqrt (μ x))
  have hsqf : ∑ x, (‖f x‖ * Real.sqrt (μ x)) ^ 2 = wNormSq μ f := by
    unfold wNormSq
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_pow, Real.sq_sqrt (hμ x)]
  have hsqg : ∑ x, (‖g x‖ * Real.sqrt (μ x)) ^ 2 = wNormSq μ g := by
    unfold wNormSq
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_pow, Real.sq_sqrt (hμ x)]
  rw [hsqf, hsqg] at hcs
  have hsq : ‖wInner μ f g‖ ^ 2 ≤ wNormSq μ f * wNormSq μ g :=
    (sq_le_sq' (by linarith [norm_nonneg (wInner μ f g)]) h1).trans hcs
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (wNormSq_nonneg hμ f)] at hsqrt
  exact hsqrt

/-- **Weighted Schur test (bilinear form):**
if `∑ y, ‖M x y‖ * (w y / w x) ≤ R_bd` for every `x`, and
`∑ x, ‖M x y‖ * (μ x / μ y) * (w x / w y) ≤ C_bd` for every `y`, then
`‖wInner μ f (kernelOp M g)‖ ≤ √(R_bd * C_bd) * wNorm μ f * wNorm μ g`. -/
theorem weighted_schur_inner_le {X : Type*} [Fintype X]
    (μ w : X → ℝ) (hμ : ∀ x, 0 < μ x) (hw : ∀ x, 0 < w x)
    (M : X → X → ℂ) (R_bd C_bd : ℝ) (hR : 0 ≤ R_bd) (hC : 0 ≤ C_bd)
    (hrow : ∀ x, ∑ y, ‖M x y‖ * (w y / w x) ≤ R_bd)
    (hcol : ∀ y, ∑ x, ‖M x y‖ * (μ x / μ y) * (w x / w y) ≤ C_bd)
    (f g : X → ℂ) :
    ‖wInner μ f (kernelOp M g)‖ ≤ Real.sqrt (R_bd * C_bd) * wNorm μ f * wNorm μ g := by
  let a : X × X → ℝ := fun p => ‖f p.1‖ * Real.sqrt (μ p.1) * Real.sqrt (‖M p.1 p.2‖ * (w p.2 / w p.1))
  let b : X × X → ℝ := fun p => ‖g p.2‖ * Real.sqrt (μ p.2) * Real.sqrt (‖M p.1 p.2‖ * (μ p.1 / μ p.2) * (w p.1 / w p.2))
  have htri : ‖wInner μ f (kernelOp M g)‖ ≤ ∑ p : X × X, a p * b p := by
    have hexp : wInner μ f (kernelOp M g) =
        ∑ p : X × X, starRingEnd ℂ (f p.1) * M p.1 p.2 * g p.2 * (μ p.1 : ℂ) := by
      unfold wInner kernelOp
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hexp]
    calc
      ‖∑ p : X × X, starRingEnd ℂ (f p.1) * M p.1 p.2 * g p.2 * (μ p.1 : ℂ)‖
          ≤ ∑ p : X × X, ‖starRingEnd ℂ (f p.1) * M p.1 p.2 * g p.2 * (μ p.1 : ℂ)‖ := norm_sum_le _ _
      _ = ∑ p : X × X, a p * b p := by
            apply Finset.sum_congr rfl
            intro ⟨x, y⟩ _
            have hμx := hμ x
            have hμy := hμ y
            have hwx := hw x
            have hwy := hw y
            rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hμx)]
            dsimp only [a, b]
            have h1 : 0 ≤ ‖M x y‖ * (w y / w x) := by positivity
            have h2 : 0 ≤ ‖M x y‖ * (μ x / μ y) * (w x / w y) := by positivity
            have hprod_sqrt :
                Real.sqrt (μ x) * Real.sqrt (μ y) *
                  (Real.sqrt (‖M x y‖ * (w y / w x)) *
                    Real.sqrt (‖M x y‖ * (μ x / μ y) * (w x / w y))) =
                ‖M x y‖ * μ x := by
              rw [← Real.sqrt_mul h1, ← Real.sqrt_mul (le_of_lt hμx),
                ← Real.sqrt_mul (mul_nonneg (le_of_lt hμx) (le_of_lt hμy))]
              have hinner :
                  μ x * μ y * (‖M x y‖ * (w y / w x) * (‖M x y‖ * (μ x / μ y) * (w x / w y))) =
                    (‖M x y‖ * μ x) ^ 2 := by
                field_simp
              rw [hinner, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (le_of_lt hμx))]
            calc
              ‖f x‖ * ‖M x y‖ * ‖g y‖ * μ x = ‖f x‖ * ‖g y‖ * (‖M x y‖ * μ x) := by ring
              _ = ‖f x‖ * ‖g y‖ * (Real.sqrt (μ x) * Real.sqrt (μ y) *
                    (Real.sqrt (‖M x y‖ * (w y / w x)) *
                      Real.sqrt (‖M x y‖ * (μ x / μ y) * (w x / w y)))) := by rw [hprod_sqrt]
              _ = _ := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have ha_sq : ∑ p : X × X, a p ^ 2 ≤ R_bd * wNormSq μ f := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ x, ∑ y, a (x, y) ^ 2
          = ∑ x, (‖f x‖ ^ 2 * μ x) * ∑ y, ‖M x y‖ * (w y / w x) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro y _
              dsimp only [a]
              have h1 : 0 ≤ ‖M x y‖ * (w y / w x) := by have := hw x; have := hw y; positivity
              rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt (hμ x)), Real.sq_sqrt h1]
      _ ≤ ∑ x, (‖f x‖ ^ 2 * μ x) * R_bd := by
              apply Finset.sum_le_sum
              intro x _
              exact mul_le_mul_of_nonneg_left (hrow x) (mul_nonneg (sq_nonneg _) (le_of_lt (hμ x)))
      _ = R_bd * wNormSq μ f := by rw [← Finset.sum_mul, mul_comm]; rfl
  have hb_sq : ∑ p : X × X, b p ^ 2 ≤ C_bd * wNormSq μ g := by
    rw [Fintype.sum_prod_type_right]
    calc
      ∑ y, ∑ x, b (x, y) ^ 2
          = ∑ y, (‖g y‖ ^ 2 * μ y) * ∑ x, ‖M x y‖ * (μ x / μ y) * (w x / w y) := by
              apply Finset.sum_congr rfl
              intro y _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              dsimp only [b]
              have h2 : 0 ≤ ‖M x y‖ * (μ x / μ y) * (w x / w y) := by
                have := hμ x; have := hμ y; have := hw x; have := hw y; positivity
              rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt (hμ y)), Real.sq_sqrt h2]
      _ ≤ ∑ y, (‖g y‖ ^ 2 * μ y) * C_bd := by
              apply Finset.sum_le_sum
              intro y _
              exact mul_le_mul_of_nonneg_left (hcol y) (mul_nonneg (sq_nonneg _) (le_of_lt (hμ y)))
      _ = C_bd * wNormSq μ g := by rw [← Finset.sum_mul, mul_comm]; rfl
  have hsq : ‖wInner μ f (kernelOp M g)‖ ^ 2 ≤ (R_bd * C_bd) * wNormSq μ f * wNormSq μ g := by
    have h1 : ‖wInner μ f (kernelOp M g)‖ ^ 2 ≤ (∑ p : X × X, a p ^ 2) * (∑ p : X × X, b p ^ 2) :=
      (sq_le_sq' (by linarith [norm_nonneg (wInner μ f (kernelOp M g))]) htri).trans hcs
    have h2 : (∑ p : X × X, a p ^ 2) * (∑ p : X × X, b p ^ 2) ≤
        (R_bd * wNormSq μ f) * (C_bd * wNormSq μ g) :=
      mul_le_mul ha_sq hb_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg hR (wNormSq_nonneg (fun x => le_of_lt (hμ x)) f))
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (mul_nonneg (mul_nonneg hR hC) (wNormSq_nonneg (fun x => le_of_lt (hμ x)) f)),
    Real.sqrt_mul (mul_nonneg hR hC)] at hsqrt
  exact hsqrt

/-- **Weighted Schur test (operator norm):**
under the same row/column bounds, `wNorm μ (kernelOp M g) ≤ √(R_bd * C_bd) * wNorm μ g`. -/
theorem weighted_schur_norm_le {X : Type*} [Fintype X]
    (μ w : X → ℝ) (hμ : ∀ x, 0 < μ x) (hw : ∀ x, 0 < w x)
    (M : X → X → ℂ) (R_bd C_bd : ℝ) (hR : 0 ≤ R_bd) (hC : 0 ≤ C_bd)
    (hrow : ∀ x, ∑ y, ‖M x y‖ * (w y / w x) ≤ R_bd)
    (hcol : ∀ y, ∑ x, ‖M x y‖ * (μ x / μ y) * (w x / w y) ≤ C_bd)
    (g : X → ℂ) :
    wNorm μ (kernelOp M g) ≤ Real.sqrt (R_bd * C_bd) * wNorm μ g := by
  by_cases h0 : wNorm μ (kernelOp M g) = 0
  · rw [h0]; exact mul_nonneg (Real.sqrt_nonneg _) (wNorm_nonneg _ _)
  · have hpos : 0 < wNorm μ (kernelOp M g) := lt_of_le_of_ne (wNorm_nonneg _ _) (Ne.symm h0)
    have hbil := weighted_schur_inner_le μ w hμ hw M R_bd C_bd hR hC hrow hcol (kernelOp M g) g
    have hself : ‖wInner μ (kernelOp M g) (kernelOp M g)‖ = wNorm μ (kernelOp M g) ^ 2 := by
      rw [wInner_self_eq_wNormSq, Complex.norm_real,
        Real.norm_of_nonneg (wNormSq_nonneg (fun x => le_of_lt (hμ x)) _)]
      exact (Real.sq_sqrt (wNormSq_nonneg (fun x => le_of_lt (hμ x)) _)).symm
    rw [hself] at hbil
    nlinarith

/-- **Operator-chain matrix-element bound:**
for any sequence of operators `A_0, ..., A_{m-1}` with `wNorm μ (A_j v) ≤ C_j * wNorm μ v`,
`‖wInner μ b (A_0 ∘ ⋯ ∘ A_{m-1} b)‖ ≤ (∏ j, C_j) * wNormSq μ b`. -/
theorem operator_chain_inner_le {X : Type*} [Fintype X]
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (ops : List ((X → ℂ) → (X → ℂ))) (bounds : List ℝ)
    (hlen : ops.length = bounds.length)
    (hbd_nonneg : ∀ c ∈ bounds, 0 ≤ c)
    (hop : ∀ (i : ℕ) (hi : i < ops.length) (v : X → ℂ),
      wNorm μ (ops[i] v) ≤ bounds[i]'(hlen ▸ hi) * wNorm μ v)
    (b : X → ℂ) :
    ‖wInner μ b (ops.foldr (fun f acc => f acc) b)‖ ≤ bounds.prod * wNormSq μ b := by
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
    ‖wInner μ b (ops.foldr (fun f acc => f acc) b)‖
        ≤ wNorm μ b * wNorm μ (ops.foldr (fun f acc => f acc) b) := wInner_le_wNorm_mul_wNorm hμ _ _
    _ ≤ wNorm μ b * (bounds.prod * wNorm μ b) :=
        mul_le_mul_of_nonneg_left (hnorm_chain ops bounds hlen hbd_nonneg hop b) (wNorm_nonneg _ _)
    _ = bounds.prod * (wNorm μ b * wNorm μ b) := by ring
    _ = bounds.prod * wNormSq μ b := by rw [wNorm, Real.mul_self_sqrt (wNormSq_nonneg hμ b)]

/-! ### Section 2: `O_j^{(0)}` Minor-Arc Cancellation Chain (`(4.129)–(4.130)`) -/

/-- Complex exponential `e(x) = exp(2 π i x)`. -/
noncomputable def eC (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-- Distance to the nearest integer `‖x‖_ℤ = |x - round x|`. -/
noncomputable def distZ (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

/-- Safe Fejér cap `min(M, 1 / (2 ‖θ‖_ℤ))` (returning `M` when `‖θ‖_ℤ = 0`). -/
noncomputable def fejerCap (M θ : ℝ) : ℝ :=
  if distZ θ = 0 then M else min M (1 / (2 * distZ θ))

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  rw [Complex.ofReal_intCast]
  have h : (2 * Real.pi * Complex.I * (k : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma distZ_nonneg (x : ℝ) : 0 ≤ distZ x := abs_nonneg _

lemma distZ_le_half (x : ℝ) : distZ x ≤ 1 / 2 := abs_sub_round x

lemma distZ_le_abs_sub (x : ℝ) (k : ℤ) : distZ x ≤ |x - (k : ℝ)| := by
  unfold distZ
  by_cases hk : k = round x
  · rw [hk]
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have hne : round x - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
      have hz : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs hne
      exact_mod_cast hz
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have hid : (round x : ℝ) - (k : ℝ) = (x - (k : ℝ)) - (x - (round x : ℝ)) := by ring
      rw [hid]
      linarith [abs_sub (x - (k : ℝ)) (x - (round x : ℝ))]
    linarith [abs_sub_round x]

lemma distZ_add_int (x : ℝ) (k : ℤ) : distZ (x + (k : ℝ)) = distZ x := by
  apply le_antisymm
  · have h := distZ_le_abs_sub (x + (k : ℝ)) (round x + k)
    push_cast at h
    have hid : x + (k : ℝ) - ((round x : ℝ) + (k : ℝ)) = x - (round x : ℝ) := by ring
    rw [hid] at h
    exact h
  · have h := distZ_le_abs_sub x (round (x + (k : ℝ)) - k)
    push_cast at h
    have hid : x - ((round (x + (k : ℝ)) : ℝ) - (k : ℝ)) = (x + (k : ℝ)) - (round (x + (k : ℝ)) : ℝ) := by
      ring
    rw [hid] at h
    exact h

lemma distZ_add_le (x y : ℝ) : distZ (x + y) ≤ distZ x + distZ y := by
  calc
    distZ (x + y) ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| := distZ_le_abs_sub _ _
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _
    _ = distZ x + distZ y := rfl

lemma distZ_le_abs (x : ℝ) : distZ x ≤ |x| := by
  have h := distZ_le_abs_sub x 0
  simp only [Int.cast_zero, sub_zero] at h
  exact h

lemma distZ_sub_ge (x y : ℝ) : distZ x - |y| ≤ distZ (x + y) := by
  have h : distZ x = distZ ((x + y) + (-y)) := by ring_nf
  rw [h]
  have hle := distZ_add_le (x + y) (-y)
  have hy : distZ (-y) ≤ |y| := by
    have := distZ_le_abs (-y)
    rwa [abs_neg] at this
  linarith

lemma fejerCap_le_left {M : ℝ} (θ : ℝ) : fejerCap M θ ≤ M := by
  unfold fejerCap
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma fejerCap_le_inv {M : ℝ} {θ : ℝ} (hθ : 0 < distZ θ) :
    fejerCap M θ ≤ 1 / (2 * distZ θ) := by
  unfold fejerCap
  rw [if_neg (ne_of_gt hθ)]
  exact min_le_right _ _

/-- **Dirichlet's pigeonhole approximation theorem (coprime form):**
for any `ξ : ℝ` and `Q : ℕ` (`1 ≤ Q`), there exist `1 ≤ d ≤ Q` and `c : ℤ` with
`Nat.Coprime c.natAbs d` and `|d * ξ - c| ≤ 1 / Q` (hence `|ξ - c / d| ≤ 1 / (d * Q)`). -/
theorem dirichlet_approximation (ξ : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (d : ℕ) (c : ℤ), 1 ≤ d ∧ d ≤ Q ∧ Nat.Coprime c.natAbs d ∧
      |(d : ℝ) * ξ - (c : ℝ)| ≤ 1 / (Q : ℝ) := by
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  -- Map k ∈ Fin (Q + 1) to bucket ⌊Q * fract(k * ξ)⌋ ∈ Fin Q
  let bucket : Fin (Q + 1) → Fin Q := fun k =>
    ⟨⌊(Q : ℝ) * Int.fract ((k.val : ℝ) * ξ)⌋.toNat, by
      have h0 : 0 ≤ (Q : ℝ) * Int.fract ((k.val : ℝ) * ξ) :=
        mul_nonneg (le_of_lt hQr) (Int.fract_nonneg _)
      have h1 : (Q : ℝ) * Int.fract ((k.val : ℝ) * ξ) < (Q : ℝ) := by
        have hlt := Int.fract_lt_one ((k.val : ℝ) * ξ)
        nlinarith
      have hfl_nn : 0 ≤ ⌊(Q : ℝ) * Int.fract ((k.val : ℝ) * ξ)⌋ := Int.floor_nonneg.mpr h0
      have hfl_lt : ⌊(Q : ℝ) * Int.fract ((k.val : ℝ) * ξ)⌋ < (Q : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast h1)
      omega⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨i, j, hij, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hpair : ∃ a b : Fin (Q + 1), a.val < b.val ∧ bucket a = bucket b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hbeq⟩
    · exact ⟨j, i, hgt, hbeq.symm⟩
  obtain ⟨a, b, hab, hbab⟩ := hpair
  let d₀ : ℕ := b.val - a.val
  let c₀ : ℤ := ⌊(b.val : ℝ) * ξ⌋ - ⌊(a.val : ℝ) * ξ⌋
  have hd₀_ge : 1 ≤ d₀ := by omega
  have hd₀_le : d₀ ≤ Q := by omega
  have hdiff_lt : |(d₀ : ℝ) * ξ - (c₀ : ℝ)| ≤ 1 / (Q : ℝ) := by
    have hfeq : (d₀ : ℝ) * ξ - (c₀ : ℝ) =
        Int.fract ((b.val : ℝ) * ξ) - Int.fract ((a.val : ℝ) * ξ) := by
      dsimp only [d₀, c₀]
      rw [Nat.cast_sub (le_of_lt hab)]
      simp only [Int.fract, Int.cast_sub]
      ring
    rw [hfeq]
    have hfl_eq : ⌊(Q : ℝ) * Int.fract ((a.val : ℝ) * ξ)⌋ =
        ⌊(Q : ℝ) * Int.fract ((b.val : ℝ) * ξ)⌋ := by
      have hval := congrArg Fin.val hbab
      dsimp only [bucket] at hval
      have ha_nn : 0 ≤ ⌊(Q : ℝ) * Int.fract ((a.val : ℝ) * ξ)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hQr) (Int.fract_nonneg _))
      have hb_nn : 0 ≤ ⌊(Q : ℝ) * Int.fract ((b.val : ℝ) * ξ)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hQr) (Int.fract_nonneg _))
      omega
    have ha_lo := Int.floor_le ((Q : ℝ) * Int.fract ((a.val : ℝ) * ξ))
    have ha_hi := Int.lt_floor_add_one ((Q : ℝ) * Int.fract ((a.val : ℝ) * ξ))
    have hb_lo := Int.floor_le ((Q : ℝ) * Int.fract ((b.val : ℝ) * ξ))
    have hb_hi := Int.lt_floor_add_one ((Q : ℝ) * Int.fract ((b.val : ℝ) * ξ))
    rw [← hfl_eq] at hb_lo hb_hi
    have habs_Q : |(Q : ℝ) * (Int.fract ((b.val : ℝ) * ξ) - Int.fract ((a.val : ℝ) * ξ))| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hQr] at habs_Q
    rw [le_div_iff₀' hQr]
    exact habs_Q
  -- Reduce (c₀, d₀) by g = gcd(c₀.natAbs, d₀) ≥ 1
  let g : ℕ := Nat.gcd c₀.natAbs d₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd₀_ge
  have hg_dvd_d : g ∣ d₀ := Nat.gcd_dvd_right _ _
  have hg_dvd_c : (g : ℤ) ∣ c₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  let d : ℕ := d₀ / g
  let c : ℤ := c₀ / (g : ℤ)
  have hd_mul : g * d = d₀ := Nat.mul_div_cancel' hg_dvd_d
  have hc_mul : (g : ℤ) * c = c₀ := Int.mul_ediv_cancel' hg_dvd_c
  have hd_ge : 1 ≤ d := by
    apply Nat.pos_of_ne_zero
    intro hd0
    have hd0' : d₀ = 0 := by rw [← hd_mul, hd0, mul_zero]
    omega
  have hd_le : d ≤ Q := le_trans (Nat.div_le_self d₀ g) hd₀_le
  have hcop : Nat.Coprime c.natAbs d := by
    have hcn : c.natAbs = c₀.natAbs / g := by
      have h1 := congrArg Int.natAbs hc_mul
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact Nat.eq_div_of_mul_eq_right (ne_of_gt hg_pos) h1
    rw [hcn]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hbound : |(d : ℝ) * ξ - (c : ℝ)| ≤ 1 / (Q : ℝ) := by
    have hgr : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hscale : (g : ℝ) * ((d : ℝ) * ξ - (c : ℝ)) = (d₀ : ℝ) * ξ - (c₀ : ℝ) := by
      have h1 : (g : ℝ) * (d : ℝ) = (d₀ : ℝ) := by exact_mod_cast hd_mul
      have h2 : (g : ℝ) * (c : ℝ) = (c₀ : ℝ) := by exact_mod_cast hc_mul
      calc
        (g : ℝ) * ((d : ℝ) * ξ - (c : ℝ)) = ((g : ℝ) * (d : ℝ)) * ξ - (g : ℝ) * (c : ℝ) := by ring
        _ = (d₀ : ℝ) * ξ - (c₀ : ℝ) := by rw [h1, h2]
    have hmul : (g : ℝ) * |(d : ℝ) * ξ - (c : ℝ)| ≤ 1 / (Q : ℝ) := by
      rw [← abs_of_pos (lt_of_lt_of_le zero_lt_one hgr), ← abs_mul, hscale]
      exact hdiff_lt
    nlinarith [abs_nonneg ((d : ℝ) * ξ - (c : ℝ))]
  exact ⟨d, c, hd_ge, hd_le, hcop, hbound⟩

/-- **Minor-arc Dirichlet denominator lower bound (Proposition 4.4 / LWW (4.130)):**
if `ϕ` avoids the major arcs `‖ϕ - c/d‖ ≤ 2 D_maj / Y` for all `1 ≤ d ≤ D_maj`, and `|v| ≤ D_maj / 2`,
then with `Q = ⌊Y / D_maj⌋` (`Y ≥ 2 D_maj`), any Dirichlet approximant to `ξ = ϕ + v / Y` satisfies
`D_maj < d ≤ Q` and `|ξ - c/d| ≤ 1 / d²`. -/
theorem dirichlet_minor_arc_denom_gt {ϕ v Y D_maj : ℝ}
    (hD : 1 ≤ D_maj) (hY : 2 * D_maj ≤ Y)
    (hv : |v| ≤ D_maj / 2)
    (hminor : ∀ (d : ℕ) (c : ℤ), 1 ≤ d → (d : ℝ) ≤ D_maj → 2 * D_maj / Y < |ϕ - (c : ℝ) / (d : ℝ)|) :
    let Q : ℕ := ⌊Y / D_maj⌋.toNat
    ∃ (d : ℕ) (c : ℤ), D_maj < (d : ℝ) ∧ d ≤ Q ∧ Nat.Coprime c.natAbs d ∧
      |(ϕ + v / Y) - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) * (Q : ℝ)) ∧
      |(ϕ + v / Y) - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) ^ 2) := by
  intro Q
  have hYpos : 0 < Y := by linarith
  have hDpos : 0 < D_maj := by linarith
  have hYD_ge2 : 2 ≤ Y / D_maj := (le_div_iff₀ hDpos).mpr hY
  have hQ_ge2 : 2 ≤ Q := by
    dsimp only [Q]
    have hfl : (2 : ℤ) ≤ ⌊Y / D_maj⌋ := Int.le_floor.mpr (by exact_mod_cast hYD_ge2)
    omega
  have hQ_ge1 : 1 ≤ Q := by omega
  obtain ⟨d, c, hd1, hdQ, hcop, happrox⟩ := dirichlet_approximation (ϕ + v / Y) hQ_ge1
  have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_ge1
  have happrox_div : |(ϕ + v / Y) - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) * (Q : ℝ)) := by
    have h1 : |(d : ℝ) * ((ϕ + v / Y) - (c : ℝ) / (d : ℝ))| = |(d : ℝ) * (ϕ + v / Y) - (c : ℝ)| := by
      congr 1; field_simp
    rw [abs_mul, abs_of_pos hdr] at h1
    rw [le_div_iff₀' (mul_pos hdr hQr)]
    calc
      (d : ℝ) * (Q : ℝ) * |(ϕ + v / Y) - (c : ℝ) / (d : ℝ)|
          = (Q : ℝ) * ((d : ℝ) * |(ϕ + v / Y) - (c : ℝ) / (d : ℝ)|) := by ring
      _ = (Q : ℝ) * |(d : ℝ) * (ϕ + v / Y) - (c : ℝ)| := by rw [h1]
      _ ≤ (Q : ℝ) * (1 / (Q : ℝ)) := mul_le_mul_of_nonneg_left happrox (le_of_lt hQr)
      _ = 1 := mul_one_div_cancel (ne_of_gt hQr)
  have happrox_sq : |(ϕ + v / Y) - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) ^ 2) := by
    have hdQ_r : (d : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hdQ
    calc
      |(ϕ + v / Y) - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) * (Q : ℝ)) := happrox_div
      _ ≤ 1 / ((d : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (mul_pos hdr hQr) (sq_pos_of_pos hdr)]
          nlinarith
  have hd_gt : D_maj < (d : ℝ) := by
    by_contra hle
    push Not at hle
    have hmin := hminor d c hd1 hle
    have htri : |ϕ - (c : ℝ) / (d : ℝ)| ≤ |(ϕ + v / Y) - (c : ℝ) / (d : ℝ)| + |v| / Y := by
      have hid : ϕ - (c : ℝ) / (d : ℝ) = ((ϕ + v / Y) - (c : ℝ) / (d : ℝ)) - v / Y := by ring
      rw [hid]
      calc
        |((ϕ + v / Y) - (c : ℝ) / (d : ℝ)) - v / Y|
            ≤ |(ϕ + v / Y) - (c : ℝ) / (d : ℝ)| + |v / Y| := abs_sub _ _
        _ = |(ϕ + v / Y) - (c : ℝ) / (d : ℝ)| + |v| / Y := by rw [abs_div, abs_of_pos hYpos]
    have hQ_lb3 : 2 * Y / (3 * D_maj) ≤ (Q : ℝ) := by
      have hfl_nn : 0 ≤ ⌊Y / D_maj⌋ := Int.floor_nonneg.mpr (by positivity)
      have hQ_eq : (Q : ℝ) = (⌊Y / D_maj⌋ : ℝ) := by
        dsimp only [Q]
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      rw [hQ_eq]
      by_cases h3 : Y / D_maj < 3
      · have h2 : (2 : ℝ) ≤ (⌊Y / D_maj⌋ : ℝ) := by exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast hYD_ge2))
        have h3' : 2 * Y / (3 * D_maj) < 2 := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * D_maj)]
          rw [div_lt_iff₀ hDpos] at h3
          linarith
        linarith
      · push Not at h3
        have hlt := Int.sub_one_lt_floor (Y / D_maj)
        have h1 : 1 ≤ Y / (3 * D_maj) := by
          rw [one_le_div (by positivity : (0 : ℝ) < 3 * D_maj)]
          rw [le_div_iff₀ hDpos] at h3
          linarith
        have h2 : Y / D_maj - 1 ≥ 2 * Y / (3 * D_maj) := by
          have : Y / D_maj - 2 * Y / (3 * D_maj) = Y / (3 * D_maj) := by field_simp; ring
          linarith
        linarith
    have h1Q3 : 1 / ((d : ℝ) * (Q : ℝ)) ≤ 3 * D_maj / (2 * Y) := by
      rw [div_le_div_iff₀ (mul_pos hdr hQr) (by positivity : (0 : ℝ) < 2 * Y)]
      have hmul : 2 * Y ≤ 3 * D_maj * (Q : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * D_maj)] at hQ_lb3
        linarith
      have hd1_r : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
      nlinarith
    have hvY : |v| / Y ≤ D_maj / (2 * Y) := by
      rw [div_le_div_iff₀ hYpos (by positivity : (0 : ℝ) < 2 * Y)]
      nlinarith
    have hsum : 3 * D_maj / (2 * Y) + D_maj / (2 * Y) = 2 * D_maj / Y := by field_simp; ring
    linarith
  exact ⟨d, c, hd_gt, hdQ, hcop, happrox_div, happrox_sq⟩

/-- **Exact determinant-phase tensor factorization:**
`e(ξ (k₁ k'₂ - k₂ k'₁)) = e(ξ k₁ k'₂) * conj(e(ξ k'₁ k₂))`. -/
theorem det_phase_tensor_factor (ξ : ℝ) (k₁ k₂ k'₁ k'₂ : ℤ) :
    eC (ξ * ((k₁ * k'₂ - k₂ * k'₁ : ℤ) : ℝ)) =
      eC (ξ * (k₁ : ℝ) * (k'₂ : ℝ)) * starRingEnd ℂ (eC (ξ * (k'₁ : ℝ) * (k₂ : ℝ))) := by
  unfold eC
  have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((ξ * (k'₁ : ℝ) * (k₂ : ℝ) : ℝ) : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((ξ * (k'₁ : ℝ) * (k₂ : ℝ) : ℝ) : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [map_ofNat, Complex.conj_ofReal]
  rw [hconj, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Tensor determinant-kernel operator norm bound:**
if the 1D Fourier kernel `T(a, b) = e(ξ a b)` on `I₁ × I₂` has `‖T u‖₂ ≤ M_T ‖u‖₂` and
`‖T* v‖₂ ≤ M_T ‖v‖₂`, then the 2D determinant kernel `(K_det f)(k₁, k₂) = ∑_{k'₁, k'₂} e(ξ (k₁ k'₂ - k₂ k'₁)) f(k'₁, k'₂)`
satisfies `‖K_det f‖₂² ≤ M_T⁴ ‖f‖₂²`. -/
theorem tensor_det_kernel_norm_sq_le (ξ : ℝ) (I₁ I₂ : Finset ℤ) (M_T : ℝ)
    (hT : ∀ u : ℤ → ℂ,
      ∑ a ∈ I₁, ‖∑ b ∈ I₂, eC (ξ * (a : ℝ) * (b : ℝ)) * u b‖ ^ 2 ≤ M_T ^ 2 * ∑ b ∈ I₂, ‖u b‖ ^ 2)
    (hTstar : ∀ v : ℤ → ℂ,
      ∑ b ∈ I₂, ‖∑ a ∈ I₁, starRingEnd ℂ (eC (ξ * (a : ℝ) * (b : ℝ))) * v a‖ ^ 2 ≤
        M_T ^ 2 * ∑ a ∈ I₁, ‖v a‖ ^ 2)
    (f : ℤ → ℤ → ℂ) :
    ∑ k₁ ∈ I₁, ∑ k₂ ∈ I₂,
      ‖∑ k'₁ ∈ I₁, ∑ k'₂ ∈ I₂, eC (ξ * ((k₁ * k'₂ - k₂ * k'₁ : ℤ) : ℝ)) * f k'₁ k'₂‖ ^ 2 ≤
    M_T ^ 4 * ∑ k'₁ ∈ I₁, ∑ k'₂ ∈ I₂, ‖f k'₁ k'₂‖ ^ 2 := by
  let G : ℤ → ℤ → ℂ := fun k₂ k'₂ =>
    ∑ k'₁ ∈ I₁, starRingEnd ℂ (eC (ξ * (k'₁ : ℝ) * (k₂ : ℝ))) * f k'₁ k'₂
  have hrewrite : ∀ k₁ k₂,
      ∑ k'₁ ∈ I₁, ∑ k'₂ ∈ I₂, eC (ξ * ((k₁ * k'₂ - k₂ * k'₁ : ℤ) : ℝ)) * f k'₁ k'₂ =
        ∑ k'₂ ∈ I₂, eC (ξ * (k₁ : ℝ) * (k'₂ : ℝ)) * G k₂ k'₂ := by
    intro k₁ k₂
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k'₂ _
    dsimp only [G]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k'₁ _
    rw [det_phase_tensor_factor]
    ring
  calc
    ∑ k₁ ∈ I₁, ∑ k₂ ∈ I₂,
        ‖∑ k'₁ ∈ I₁, ∑ k'₂ ∈ I₂, eC (ξ * ((k₁ * k'₂ - k₂ * k'₁ : ℤ) : ℝ)) * f k'₁ k'₂‖ ^ 2
        = ∑ k₂ ∈ I₂, ∑ k₁ ∈ I₁, ‖∑ k'₂ ∈ I₂, eC (ξ * (k₁ : ℝ) * (k'₂ : ℝ)) * G k₂ k'₂‖ ^ 2 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro k₂ _
            apply Finset.sum_congr rfl
            intro k₁ _
            rw [hrewrite k₁ k₂]
    _ ≤ ∑ k₂ ∈ I₂, M_T ^ 2 * ∑ k'₂ ∈ I₂, ‖G k₂ k'₂‖ ^ 2 :=
            Finset.sum_le_sum fun k₂ _ => hT (G k₂)
    _ = M_T ^ 2 * ∑ k'₂ ∈ I₂, ∑ k₂ ∈ I₂, ‖G k₂ k'₂‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ M_T ^ 2 * ∑ k'₂ ∈ I₂, M_T ^ 2 * ∑ k'₁ ∈ I₁, ‖f k'₁ k'₂‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k'₂ _ => hTstar (fun k'₁ => f k'₁ k'₂))
              (sq_nonneg M_T)
    _ = M_T ^ 4 * ∑ k'₁ ∈ I₁, ∑ k'₂ ∈ I₂, ‖f k'₁ k'₂‖ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            ring

/-- Lower bound `4 * distZ θ ≤ ‖e(θ) - 1‖` via Jordan's sine inequality on `[0, π/2]`. -/
theorem norm_eC_sub_one_ge (θ : ℝ) : 4 * distZ θ ≤ ‖eC θ - 1‖ := by
  let u : ℝ := θ - (round θ : ℝ)
  have hu_abs : |u| = distZ θ := rfl
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round θ
  have heq : eC θ = eC u := by
    have h : θ = u + (round θ : ℝ) := by dsimp only [u]; ring
    rw [h, eC_add, eC_int, mul_one]
  rw [heq]
  have hfac : eC u - 1 = eC (u / 2) * (2 * Complex.I * (Real.sin (Real.pi * u) : ℂ)) := by
    unfold eC
    have hsin : (Real.sin (Real.pi * u) : ℂ) =
        (Complex.exp (Real.pi * u * Complex.I) - Complex.exp (-(Real.pi * u * Complex.I))) /
          (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      have harg1 : -↑(Real.pi * u) * Complex.I = -(↑Real.pi * ↑u * Complex.I) := by push_cast; ring
      have harg2 : ↑(Real.pi * u) * Complex.I = ↑Real.pi * ↑u * Complex.I := by push_cast; ring
      rw [harg1, harg2]
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hsin]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    rw [mul_div_cancel₀ _ h2I, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have h0 : 2 * Real.pi * Complex.I * ((u / 2 : ℝ) : ℂ) + -(Real.pi * (u : ℂ) * Complex.I) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
  rw [hfac, norm_mul, norm_eC, one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    by_cases h0 : 0 ≤ u
    · rw [abs_of_nonneg h0]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, abs_of_nonneg h0 ▸ hu_le]))
    · push Not at h0
      rw [abs_of_neg h0]
      have hpos : 0 ≤ Real.pi * (-u) := by nlinarith [Real.pi_pos]
      have hle : Real.pi * (-u) ≤ Real.pi := by nlinarith [Real.pi_pos, abs_of_neg h0 ▸ hu_le]
      have hnn : 0 ≤ Real.sin (Real.pi * (-u)) := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle
      have hneg_sin : Real.sin (Real.pi * u) = -Real.sin (Real.pi * (-u)) := by
        have : Real.pi * u = -(Real.pi * (-u)) := by ring
        rw [this, Real.sin_neg]
      rw [hneg_sin, abs_neg, abs_of_nonneg hnn]
  rw [hsin_abs]
  have hjordan : 2 / Real.pi * (Real.pi * |u|) ≤ Real.sin (Real.pi * |u|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
  rw [hsimp, hu_abs] at hjordan
  rw [hu_abs]
  linarith

/-- **Fejér geometric-series exponential sum bound:**
for every `B : ℕ` and every `θ : ℝ`, `‖∑ n ∈ Icc (-B : ℤ) B, e(θ n)‖ ≤ fejerCap (2B + 1) θ`. -/
theorem geom_exp_sum_le (B : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), eC (θ * (n : ℝ))‖ ≤ fejerCap (2 * (B : ℝ) + 1) θ := by
  have htriv : ‖∑ n ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), eC (θ * (n : ℝ))‖ ≤ 2 * (B : ℝ) + 1 := by
    calc
      ‖∑ n ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), eC (θ * (n : ℝ))‖
          ≤ ∑ n ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), ‖eC (θ * (n : ℝ))‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (1 : ℝ) :=
          Finset.sum_congr rfl fun n _ => norm_eC _
      _ = 2 * (B : ℝ) + 1 := by
          simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
          have hcard : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
          rw [hcard]
          push_cast
          ring
  unfold fejerCap
  by_cases h0 : distZ θ = 0
  · rw [if_pos h0]; exact htriv
  · rw [if_neg h0]
    apply le_min htriv
    have hdist_pos : 0 < distZ θ := lt_of_le_of_ne (distZ_nonneg θ) (Ne.symm h0)
    have htele : (eC θ - 1) * (∑ n ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), eC (θ * (n : ℝ))) =
        eC (θ * ((B : ℤ) + 1 : ℝ)) - eC (θ * (-(B : ℤ) : ℝ)) := by
      rw [Finset.mul_sum]
      have hterm : ∀ n : ℤ, (eC θ - 1) * eC (θ * (n : ℝ)) =
          eC (θ * ((n + 1 : ℤ) : ℝ)) - eC (θ * (n : ℝ)) := by
        intro n
        rw [sub_mul, one_mul, ← eC_add]
        congr 2
        push_cast
        ring
      simp_rw [hterm]
      -- Reindex `Icc (-B) B` via `range (2 * B + 1)` and apply `Finset.sum_range_sub`
      let g : ℕ → ℂ := fun k => eC (θ * ((-(B : ℤ) + (k : ℤ) : ℤ) : ℝ))
      have hsum_eq :
          (∑ n ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
            (eC (θ * ((n + 1 : ℤ) : ℝ)) - eC (θ * (n : ℝ)))) =
          ∑ k ∈ Finset.range (2 * B + 1), (g (k + 1) - g k) := by
        symm
        apply Finset.sum_bij (fun (k : ℕ) _ => -(B : ℤ) + (k : ℤ))
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Icc]
          omega
        · intro k₁ _ k₂ _ heq
          omega
        · intro n hn
          rw [Finset.mem_Icc] at hn
          refine ⟨(n + (B : ℤ)).toNat, ?_, ?_⟩
          · rw [Finset.mem_range]; omega
          · omega
        · intro k _
          dsimp only [g]
          congr 2
          push_cast
          ring
      rw [hsum_eq, Finset.sum_range_sub]
      dsimp only [g]
      congr 2 <;> push_cast <;> ring
    have hnorm_prod : ‖eC θ - 1‖ * ‖∑ n ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), eC (θ * (n : ℝ))‖ ≤ 2 := by
      rw [← norm_mul, htele]
      calc
        ‖eC (θ * ((B : ℤ) + 1 : ℝ)) - eC (θ * (-(B : ℤ) : ℝ))‖
            ≤ ‖eC (θ * ((B : ℤ) + 1 : ℝ))‖ + ‖eC (θ * (-(B : ℤ) : ℝ))‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_eC, norm_eC]; norm_num
    have h4 : 4 * distZ θ * ‖∑ n ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), eC (θ * (n : ℝ))‖ ≤ 2 :=
      le_trans (mul_le_mul_of_nonneg_right (norm_eC_sub_one_ge θ) (norm_nonneg _)) hnorm_prod
    rw [le_div_iff₀ (by positivity : 0 < 2 * distZ θ)]
    linarith

/-- Harmonic-number bound `∑ k ∈ range d, 1 / (k + 1) ≤ 1 + log d` for `1 ≤ d`. -/
lemma harmonic_le_one_add_log {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range d, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log (d : ℝ) := by
  induction d with
  | zero => omega
  | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        rw [Finset.sum_range_succ]
        have hstep : (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
          have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
          have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
          have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hmpos)
          rw [Real.log_div (ne_of_gt hm1pos) (ne_of_gt hmpos)] at hlog
          have hsimp : 1 - (((m : ℝ) + 1) / (m : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by field_simp; ring
          linarith
        have hih := ih hm1
        push_cast
        linarith

/-- **Diophantine reciprocal sum on a block of `d` consecutive integers:**
for `Nat.Coprime c.natAbs d` (`1 ≤ d`), `|ξ - c / d| ≤ 1 / d²`, `M ≥ 0`, and any starting `h₀ : ℤ`,
`∑ r ∈ range d, fejerCap M ((h₀ + r) * ξ) ≤ 4 * M + d * (1 + log d)`. -/
theorem sum_fejerCap_block_le {ξ M : ℝ} {d : ℕ} {c : ℤ}
    (hd : 1 ≤ d) (hM : 0 ≤ M) (hcop : Nat.Coprime c.natAbs d)
    (happrox : |ξ - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) ^ 2)) (h₀ : ℤ) :
    ∑ r ∈ Finset.range d, fejerCap M (((h₀ + (r : ℤ) : ℤ) : ℝ) * ξ) ≤
      4 * M + (d : ℝ) * (1 + Real.log (d : ℝ)) := by
  have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let α₀ : ℝ := (h₀ : ℝ) * ξ
  let fl₀ : ℤ := ⌊(d : ℝ) * α₀⌋
  let u₀ : ℝ := Int.fract ((d : ℝ) * α₀)
  have hu₀_nn : 0 ≤ u₀ := Int.fract_nonneg _
  have hu₀_lt : u₀ < 1 := Int.fract_lt_one _
  -- Bijection r ↦ (fl₀ + r * c) mod d on Fin d
  let jMap : Fin d → Fin d := fun r =>
    ⟨((fl₀ + (r.val : ℤ) * c) % (d : ℤ)).toNat, by
      have h1 : 0 ≤ (fl₀ + (r.val : ℤ) * c) % (d : ℤ) := Int.emod_nonneg _ (by positivity)
      have h2 : (fl₀ + (r.val : ℤ) * c) % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ (by positivity)
      omega⟩
  have hjMap_inj : Function.Injective jMap := by
    intro r₁ r₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [jMap] at hval
    have h1 := Int.emod_nonneg (fl₀ + (r₁.val : ℤ) * c) (show (d : ℤ) ≠ 0 by positivity)
    have h2 := Int.emod_nonneg (fl₀ + (r₂.val : ℤ) * c) (show (d : ℤ) ≠ 0 by positivity)
    have hmod : (fl₀ + (r₁.val : ℤ) * c) % (d : ℤ) = (fl₀ + (r₂.val : ℤ) * c) % (d : ℤ) := by
      omega
    have hdvd : (d : ℤ) ∣ ((r₁.val : ℤ) - (r₂.val : ℤ)) * c := by
      have : ((r₁.val : ℤ) - (r₂.val : ℤ)) * c =
          (fl₀ + (r₁.val : ℤ) * c) - (fl₀ + (r₂.val : ℤ) * c) := by ring
      rw [this]
      exact Int.modEq_iff_dvd.mp hmod.symm
    have hcop_z : IsCoprime (d : ℤ) c := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact hcop
    have hdvd_r : (d : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) := hcop_z.dvd_of_dvd_mul_right hdvd
    have hlt1 := r₁.isLt
    have hlt2 := r₂.isLt
    have hdiff0 : (r₁.val : ℤ) - (r₂.val : ℤ) = 0 := by
      rcases hdvd_r with ⟨k, hk⟩
      by_cases hk0 : k = 0
      · simp [hk0] at hk; exact hk
      · have h1 : (d : ℤ) ≤ |(d : ℤ) * k| := by
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < d)]
          nlinarith
        rw [← hk] at h1
        have h2 : |(r₁.val : ℤ) - (r₂.val : ℤ)| < (d : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        omega
    exact Fin.ext (by omega)
  have hjMap_bij : Function.Bijective jMap := Finite.injective_iff_bijective.mp hjMap_inj
  -- Bound each term by a function of j = jMap r
  let boundOf : Fin d → ℝ := fun j =>
    if 2 ≤ j.val ∧ j.val + 2 < d then
      ((d : ℝ) / 2) * (1 / ((j.val - 1 : ℕ) : ℝ) + 1 / ((d - 2 - j.val : ℕ) : ℝ))
    else M
  have hterm_le : ∀ r : Fin d,
      fejerCap M (((h₀ + (r.val : ℤ) : ℤ) : ℝ) * ξ) ≤ boundOf (jMap r) := by
    intro r
    dsimp only [boundOf]
    split_ifs with hmid
    · rcases hmid with ⟨hj2, hjd⟩
      -- Lower bound distZ ((h₀ + r) * ξ) via jMap r
      let q : ℤ := (fl₀ + (r.val : ℤ) * c) / (d : ℤ)
      let jv : ℕ := (jMap r).val
      have hdivmod : (d : ℤ) * q + (jv : ℤ) = fl₀ + (r.val : ℤ) * c := by
        dsimp only [q, jv, jMap]
        have hnn := Int.emod_nonneg (fl₀ + (r.val : ℤ) * c) (show (d : ℤ) ≠ 0 by positivity)
        have hto : (((fl₀ + (r.val : ℤ) * c) % (d : ℤ)).toNat : ℤ) =
            (fl₀ + (r.val : ℤ) * c) % (d : ℤ) := Int.toNat_of_nonneg hnn
        rw [hto]
        exact Int.mul_ediv_add_emod _ _
      let β : ℝ := α₀ + (r.val : ℝ) * ((c : ℝ) / (d : ℝ))
      have hβ_eq : β = (q : ℝ) + ((jv : ℝ) + u₀) / (d : ℝ) := by
        have hα : (d : ℝ) * α₀ = (fl₀ : ℝ) + u₀ := by
          dsimp only [fl₀, u₀]; linarith [Int.floor_add_fract ((d : ℝ) * α₀)]
        have hcast : (d : ℝ) * (q : ℝ) + (jv : ℝ) = (fl₀ : ℝ) + (r.val : ℝ) * (c : ℝ) := by
          exact_mod_cast hdivmod
        dsimp only [β]
        field_simp
        linarith
      have hdist_β : min (((jv : ℝ) + u₀) / (d : ℝ)) (1 - ((jv : ℝ) + u₀) / (d : ℝ)) ≤ distZ β := by
        rw [hβ_eq, add_comm (q : ℝ), distZ_add_int]
        have hy_nn : 0 ≤ ((jv : ℝ) + u₀) / (d : ℝ) := by positivity
        have hy_lt : ((jv : ℝ) + u₀) / (d : ℝ) < 1 := by
          rw [div_lt_one hdr]
          have h1 : (jv : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show jv + 1 ≤ d by omega)
          linarith
        unfold distZ
        set y : ℝ := ((jv : ℝ) + u₀) / (d : ℝ)
        have hr_bound : round y = 0 ∨ round y = 1 := by
          have h1 := abs_sub_round y
          rw [abs_le] at h1
          have hlo : (-1 : ℤ) < round y := by
            have : (-1 : ℝ) < (round y : ℝ) := by linarith
            exact_mod_cast this
          have hhi : round y < (2 : ℤ) := by
            have : (round y : ℝ) < (2 : ℝ) := by linarith
            exact_mod_cast this
          omega
        rcases hr_bound with hr0 | hr1
        · rw [hr0, Int.cast_zero, sub_zero, abs_of_nonneg hy_nn]
          exact min_le_left _ _
        · rw [hr1, Int.cast_one, abs_of_neg (by linarith), show -(y - 1) = 1 - y by ring]
          exact min_le_right y (1 - y)
      have hdrift : |(r.val : ℝ) * (ξ - (c : ℝ) / (d : ℝ))| ≤ 1 / (d : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hr_le : (r.val : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (le_of_lt r.isLt)
        calc
          (r.val : ℝ) * |ξ - (c : ℝ) / (d : ℝ)|
              ≤ (d : ℝ) * (1 / ((d : ℝ) ^ 2)) := mul_le_mul hr_le happrox (abs_nonneg _) (le_of_lt hdr)
          _ = 1 / (d : ℝ) := by field_simp
      have harg : (((h₀ + (r.val : ℤ) : ℤ) : ℝ) * ξ) = β + (r.val : ℝ) * (ξ - (c : ℝ) / (d : ℝ)) := by
        dsimp only [β, α₀]; push_cast; ring
      have hdist_lo : min (((jv - 1 : ℕ) : ℝ) / (d : ℝ)) (((d - 2 - jv : ℕ) : ℝ) / (d : ℝ)) ≤
          distZ (((h₀ + (r.val : ℤ) : ℤ) : ℝ) * ξ) := by
        rw [harg]
        have hsub := distZ_sub_ge β ((r.val : ℝ) * (ξ - (c : ℝ) / (d : ℝ)))
        have h1 : (((jv - 1 : ℕ) : ℝ) / (d : ℝ)) ≤ ((jv : ℝ) + u₀) / (d : ℝ) - 1 / (d : ℝ) := by
          have hj1 : ((jv - 1 : ℕ) : ℝ) = (jv : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hj1, ← sub_div]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hdr)
        have h2 : (((d - 2 - jv : ℕ) : ℝ) / (d : ℝ)) ≤ 1 - ((jv : ℝ) + u₀) / (d : ℝ) - 1 / (d : ℝ) := by
          have hj2' : ((d - 2 - jv : ℕ) : ℝ) = (d : ℝ) - 2 - (jv : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat]
          rw [hj2']
          have h1d : (1 : ℝ) = (d : ℝ) / (d : ℝ) := (div_self (ne_of_gt hdr)).symm
          rw [h1d, ← sub_div, ← sub_div]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hdr)
        have hmin_sub : min (((jv - 1 : ℕ) : ℝ) / (d : ℝ)) (((d - 2 - jv : ℕ) : ℝ) / (d : ℝ)) ≤
            min (((jv : ℝ) + u₀) / (d : ℝ)) (1 - ((jv : ℝ) + u₀) / (d : ℝ)) - 1 / (d : ℝ) := by
          rw [le_sub_iff_add_le, le_min_iff]
          constructor <;>
            linarith [min_le_left (((jv - 1 : ℕ) : ℝ) / (d : ℝ)) (((d - 2 - jv : ℕ) : ℝ) / (d : ℝ)),
              min_le_right (((jv - 1 : ℕ) : ℝ) / (d : ℝ)) (((d - 2 - jv : ℕ) : ℝ) / (d : ℝ))]
        linarith
      have ha_pos : (0 : ℝ) < ((jv - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb_pos : (0 : ℝ) < ((d - 2 - jv : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmin_pos : 0 < min (((jv - 1 : ℕ) : ℝ) / (d : ℝ)) (((d - 2 - jv : ℕ) : ℝ) / (d : ℝ)) :=
        lt_min (div_pos ha_pos hdr) (div_pos hb_pos hdr)
      have hdist_pos : 0 < distZ (((h₀ + (r.val : ℤ) : ℤ) : ℝ) * ξ) := lt_of_lt_of_le hmin_pos hdist_lo
      calc
        fejerCap M (((h₀ + (r.val : ℤ) : ℤ) : ℝ) * ξ)
            ≤ 1 / (2 * distZ (((h₀ + (r.val : ℤ) : ℤ) : ℝ) * ξ)) := fejerCap_le_inv hdist_pos
        _ ≤ 1 / (2 * min (((jv - 1 : ℕ) : ℝ) / (d : ℝ)) (((d - 2 - jv : ℕ) : ℝ) / (d : ℝ))) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hdist_lo (by norm_num))
        _ ≤ ((d : ℝ) / 2) * (1 / ((jv - 1 : ℕ) : ℝ) + 1 / ((d - 2 - jv : ℕ) : ℝ)) := by
            rcases le_total (((jv - 1 : ℕ) : ℝ) / (d : ℝ)) (((d - 2 - jv : ℕ) : ℝ) / (d : ℝ)) with hle | hle
            · rw [min_eq_left hle]
              have heq : 1 / (2 * (((jv - 1 : ℕ) : ℝ) / (d : ℝ))) = ((d : ℝ) / 2) * (1 / ((jv - 1 : ℕ) : ℝ)) := by
                field_simp
              rw [heq]
              have : (0 : ℝ) ≤ ((d : ℝ) / 2) * (1 / ((d - 2 - jv : ℕ) : ℝ)) := by positivity
              linarith
            · rw [min_eq_right hle]
              have heq : 1 / (2 * (((d - 2 - jv : ℕ) : ℝ) / (d : ℝ))) = ((d : ℝ) / 2) * (1 / ((d - 2 - jv : ℕ) : ℝ)) := by
                field_simp
              rw [heq]
              have : (0 : ℝ) ≤ ((d : ℝ) / 2) * (1 / ((jv - 1 : ℕ) : ℝ)) := by positivity
              linarith
    · exact fejerCap_le_left _
  -- Reindex sum over Fin d using bijection jMap
  have hsum_reindex :
      (∑ r ∈ Finset.range d, fejerCap M (((h₀ + (r : ℤ) : ℤ) : ℝ) * ξ)) ≤ ∑ j : Fin d, boundOf j := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => fejerCap M (((h₀ + (r : ℤ) : ℤ) : ℝ) * ξ))]
    calc
      ∑ r : Fin d, fejerCap M (((h₀ + (r.val : ℤ) : ℤ) : ℝ) * ξ)
          ≤ ∑ r : Fin d, boundOf (jMap r) := Finset.sum_le_sum fun r _ => hterm_le r
      _ = ∑ j : Fin d, boundOf j := Fintype.sum_bijective jMap hjMap_bij _ _ fun _ => rfl
  -- Bound ∑ j : Fin d, boundOf j ≤ 4 * M + d * (1 + log d)
  let midSet : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => 2 ≤ j.val ∧ j.val + 2 < d)
  let edgeSet : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => ¬ (2 ≤ j.val ∧ j.val + 2 < d))
  have hedge_card : edgeSet.card ≤ 4 := by
    have hsub : edgeSet.image Fin.val ⊆ ({0, 1, d - 2, d - 1} : Finset ℕ) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hcond := (Finset.mem_filter.mp hj).2
      have hlt := j.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    calc
      edgeSet.card = (edgeSet.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ ({0, 1, d - 2, d - 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 4 := by
          calc
            ({0, 1, d - 2, d - 1} : Finset ℕ).card ≤ ({1, d - 2, d - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({d - 2, d - 1} : Finset ℕ).card + 1 + 1 := by linarith [Finset.card_insert_le 1 {d - 2, d - 1}]
            _ ≤ ({d - 1} : Finset ℕ).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le (d - 2) {d - 1}]
            _ = 4 := by simp
  have hmid_sum1 : ∑ j ∈ midSet, (1 : ℝ) / ((j.val - 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.range d, (1 : ℝ) / ((k : ℝ) + 1) := by
    have h1 : ∑ j ∈ midSet, (1 : ℝ) / ((j.val - 1 : ℕ) : ℝ) =
        ∑ k ∈ midSet.image (fun j : Fin d => j.val - 2), (1 : ℝ) / ((k : ℝ) + 1) := by
      symm
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        have hcond := (Finset.mem_filter.mp hj).2
        congr 1
        have : j.val - 1 = (j.val - 2) + 1 := by omega
        rw [this]; push_cast; ring
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
    rw [h1]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range]
      have := j.isLt
      omega
    · intro k _ _; positivity
  have hmid_sum2 : ∑ j ∈ midSet, (1 : ℝ) / ((d - 2 - j.val : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.range d, (1 : ℝ) / ((k : ℝ) + 1) := by
    have h2 : ∑ j ∈ midSet, (1 : ℝ) / ((d - 2 - j.val : ℕ) : ℝ) =
        ∑ k ∈ midSet.image (fun j : Fin d => d - 3 - j.val), (1 : ℝ) / ((k : ℝ) + 1) := by
      symm
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        have hcond := (Finset.mem_filter.mp hj).2
        congr 1
        have : d - 2 - j.val = (d - 3 - j.val) + 1 := by omega
        rw [this]; push_cast; ring
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        exact Fin.ext (by omega)
    rw [h2]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range]
      omega
    · intro k _ _; positivity
  have hsplit : ∑ j : Fin d, boundOf j = (∑ j ∈ midSet, boundOf j) + (∑ j ∈ edgeSet, boundOf j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => 2 ≤ j.val ∧ j.val + 2 < d)]
  have hmid_le : ∑ j ∈ midSet, boundOf j ≤ (d : ℝ) * (1 + Real.log (d : ℝ)) := by
    have heq : ∑ j ∈ midSet, boundOf j =
        ((d : ℝ) / 2) * (∑ j ∈ midSet, (1 : ℝ) / ((j.val - 1 : ℕ) : ℝ) +
          ∑ j ∈ midSet, (1 : ℝ) / ((d - 2 - j.val : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [boundOf]
      rw [if_pos (Finset.mem_filter.mp hj).2]
    rw [heq]
    have hharm := harmonic_le_one_add_log hd
    nlinarith
  have hedge_le : ∑ j ∈ edgeSet, boundOf j ≤ 4 * M := by
    have heq : ∑ j ∈ edgeSet, boundOf j = (edgeSet.card : ℝ) * M := by
      have : ∑ j ∈ edgeSet, boundOf j = ∑ _j ∈ edgeSet, M := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp only [boundOf]
        rw [if_neg (Finset.mem_filter.mp hj).2]
      rw [this, Finset.sum_const, nsmul_eq_mul]
    rw [heq]
    have h4 : (edgeSet.card : ℝ) ≤ 4 := by exact_mod_cast hedge_card
    nlinarith
  linarith

/-- **Full interval Diophantine reciprocal sum (LWW (4.130) Gram bound):**
for `1 ≤ d`, `Nat.Coprime c.natAbs d`, `|ξ - c / d| ≤ 1 / d²`, and any `A' B' : ℕ`,
`∑ h ∈ Icc (-2 A') (2 A'), fejerCap (2 B' + 1) (h * ξ) ≤ (4 A' / d + 2) * (4 (2 B' + 1) + d (1 + log d))`. -/
theorem sum_fejerCap_Icc_le {ξ : ℝ} {d : ℕ} {c : ℤ} (A' B' : ℕ)
    (hd : 1 ≤ d) (hcop : Nat.Coprime c.natAbs d)
    (happrox : |ξ - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) ^ 2)) :
    ∑ h ∈ Finset.Icc (-(2 * (A' : ℤ))) (2 * (A' : ℤ)),
      fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ) ≤
    (4 * (A' : ℝ) / (d : ℝ) + 2) * (4 * (2 * (B' : ℝ) + 1) + (d : ℝ) * (1 + Real.log (d : ℝ))) := by
  let N_blk : ℕ := (4 * A' + 1) / d + 1
  have hcover : Finset.Icc (-(2 * (A' : ℤ))) (2 * (A' : ℤ)) ⊆
      (Finset.range N_blk).biUnion (fun m =>
        (Finset.range d).image (fun r => -(2 * (A' : ℤ)) + (m * d + r : ℕ))) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    rw [Finset.mem_biUnion]
    let t : ℕ := (h + 2 * (A' : ℤ)).toNat
    have ht_lt : t < 4 * A' + 1 := by omega
    refine ⟨t / d, ?_, ?_⟩
    · rw [Finset.mem_range]
      have : t / d ≤ (4 * A' + 1) / d := Nat.div_le_div_right (le_of_lt ht_lt)
      omega
    · rw [Finset.mem_image]
      refine ⟨t % d, Finset.mem_range.mpr (Nat.mod_lt t hd), ?_⟩
      have hdm : t / d * d + t % d = t := Nat.div_add_mod' t d
      rw [hdm]
      omega
  have hfejer_nn : ∀ h : ℤ, 0 ≤ fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ) := by
    intro h
    unfold fejerCap
    split_ifs with h0
    · positivity
    · exact le_min (by positivity) (by have := distZ_nonneg ((h : ℝ) * ξ); positivity)
  have hbiUnion_le :
      ∑ h ∈ (Finset.range N_blk).biUnion (fun m =>
          (Finset.range d).image (fun r => -(2 * (A' : ℤ)) + (m * d + r : ℕ))),
          fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ) ≤
      ∑ m ∈ Finset.range N_blk,
        ∑ h ∈ (Finset.range d).image (fun r => -(2 * (A' : ℤ)) + (m * d + r : ℕ)),
          fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ) := by
    have hgen : ∀ s : Finset ℕ,
        ∑ h ∈ s.biUnion (fun m => (Finset.range d).image (fun r => -(2 * (A' : ℤ)) + (m * d + r : ℕ))),
          fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ) ≤
        ∑ m ∈ s, ∑ h ∈ (Finset.range d).image (fun r => -(2 * (A' : ℤ)) + (m * d + r : ℕ)),
          fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hun := Finset.sum_union_inter
            (s₁ := (Finset.range d).image (fun r => -(2 * (A' : ℤ)) + (a * d + r : ℕ)))
            (s₂ := s.biUnion (fun m => (Finset.range d).image (fun r => -(2 * (A' : ℤ)) + (m * d + r : ℕ))))
            (f := fun h => fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ))
          have hinter_nn : 0 ≤ ∑ h ∈
              ((Finset.range d).image (fun r => -(2 * (A' : ℤ)) + (a * d + r : ℕ))) ∩
              (s.biUnion (fun m => (Finset.range d).image (fun r => -(2 * (A' : ℤ)) + (m * d + r : ℕ)))),
              fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ) :=
            Finset.sum_nonneg fun h _ => hfejer_nn h
          linarith
    exact hgen (Finset.range N_blk)
  calc
    ∑ h ∈ Finset.Icc (-(2 * (A' : ℤ))) (2 * (A' : ℤ)),
        fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ)
        ≤ ∑ h ∈ (Finset.range N_blk).biUnion (fun m =>
            (Finset.range d).image (fun r => -(2 * (A' : ℤ)) + (m * d + r : ℕ))),
            fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun h _ _ => hfejer_nn h
    _ ≤ ∑ m ∈ Finset.range N_blk,
          ∑ h ∈ (Finset.range d).image (fun r => -(2 * (A' : ℤ)) + (m * d + r : ℕ)),
            fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ) := hbiUnion_le
    _ = ∑ m ∈ Finset.range N_blk,
          ∑ r ∈ Finset.range d,
            fejerCap (2 * (B' : ℝ) + 1) (((-(2 * (A' : ℤ)) + (m * d : ℕ) + (r : ℤ) : ℤ) : ℝ) * ξ) := by
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro r _
            congr 2; push_cast; ring
          · intro r₁ _ r₂ _ heq; dsimp only at heq; omega
    _ ≤ ∑ _m ∈ Finset.range N_blk,
          (4 * (2 * (B' : ℝ) + 1) + (d : ℝ) * (1 + Real.log (d : ℝ))) :=
          Finset.sum_le_sum fun m _ =>
            sum_fejerCap_block_le hd (by positivity) hcop happrox (-(2 * (A' : ℤ)) + (m * d : ℕ))
    _ = (N_blk : ℝ) * (4 * (2 * (B' : ℝ) + 1) + (d : ℝ) * (1 + Real.log (d : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (4 * (A' : ℝ) / (d : ℝ) + 2) *
          (4 * (2 * (B' : ℝ) + 1) + (d : ℝ) * (1 + Real.log (d : ℝ))) := by
          have hN_le : (N_blk : ℝ) ≤ 4 * (A' : ℝ) / (d : ℝ) + 2 := by
            have h1 : (((4 * A' + 1) / d : ℕ) : ℝ) ≤ ((4 * A' + 1 : ℕ) : ℝ) / (d : ℝ) :=
              Nat.cast_div_le
            have h2 : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hd) (Nat.cast_nonneg _)
            dsimp only [N_blk]
            push_cast at h1 ⊢
            have hsplit : (4 * (A' : ℝ) + 1) / (d : ℝ) = 4 * (A' : ℝ) / (d : ℝ) + 1 / (d : ℝ) := by
              ring
            linarith
          have hfac_nn : 0 ≤ 4 * (2 * (B' : ℝ) + 1) + (d : ℝ) * (1 + Real.log (d : ℝ)) := by
            have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hd)
            positivity
          exact mul_le_mul_of_nonneg_right hN_le hfac_nn

/-- **Full 2D determinant-phase minor-arc operator norm bound (Proposition 4.4 / LWW (4.130)):**
combining tensor factorization, Fejér geometric-series sums, and the Diophantine Gram bound:
on the box `[-A', A'] × [-B', B']` with `|ξ - c/d| ≤ 1/d²`, `gcd(c, d) = 1`, `d ≥ 1`,
the determinant-phase operator `K_det` satisfies
`‖K_det f‖₂ ≤ (4 A' / d + 2) * (4 (2 B' + 1) + d (1 + log d)) * ‖f‖₂`. -/
theorem det_phase_minor_arc_norm_sq_le {ξ : ℝ} {d : ℕ} {c : ℤ} (A' B' : ℕ)
    (hd : 1 ≤ d) (hcop : Nat.Coprime c.natAbs d)
    (happrox : |ξ - (c : ℝ) / (d : ℝ)| ≤ 1 / ((d : ℝ) ^ 2))
    (f : ℤ → ℤ → ℂ) :
    let I₁ := Finset.Icc (-(A' : ℤ)) (A' : ℤ)
    let I₂ := Finset.Icc (-(B' : ℤ)) (B' : ℤ)
    let G_bd := (4 * (A' : ℝ) / (d : ℝ) + 2) * (4 * (2 * (B' : ℝ) + 1) + (d : ℝ) * (1 + Real.log (d : ℝ)))
    ∑ k₁ ∈ I₁, ∑ k₂ ∈ I₂,
      ‖∑ k'₁ ∈ I₁, ∑ k'₂ ∈ I₂, eC (ξ * ((k₁ * k'₂ - k₂ * k'₁ : ℤ) : ℝ)) * f k'₁ k'₂‖ ^ 2 ≤
    G_bd ^ 2 * ∑ k'₁ ∈ I₁, ∑ k'₂ ∈ I₂, ‖f k'₁ k'₂‖ ^ 2 := by
  intro I₁ I₂ G_bd
  have hG_nn : 0 ≤ G_bd := by
    dsimp only [G_bd]
    have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hd)
    positivity
  -- Bound the 1D adjoint `T*` via Gram matrix `T T*` and Schur on `I₁`
  have hTstar_bound : ∀ v : ℤ → ℂ,
      ∑ b ∈ I₂, ‖∑ a ∈ I₁, starRingEnd ℂ (eC (ξ * (a : ℝ) * (b : ℝ))) * v a‖ ^ 2 ≤
        G_bd * ∑ a ∈ I₁, ‖v a‖ ^ 2 := by
    intro v
    -- Expand ‖∑_a conj(e(ξ a b)) v_a‖² = ∑_{a₁, a₂} e(ξ (a₁ - a₂) b) conj(v a₁) v a₂
    have hexp :
        ((∑ b ∈ I₂, ‖∑ a ∈ I₁, starRingEnd ℂ (eC (ξ * (a : ℝ) * (b : ℝ))) * v a‖ ^ 2 : ℝ) : ℂ) =
        ∑ a₁ ∈ I₁, ∑ a₂ ∈ I₁,
          starRingEnd ℂ (v a₁) * v a₂ * (∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))) := by
      rw [Complex.ofReal_sum]
      have hsq : ∀ b : ℤ,
          ((‖∑ a ∈ I₁, starRingEnd ℂ (eC (ξ * (a : ℝ) * (b : ℝ))) * v a‖ ^ 2 : ℝ) : ℂ) =
          ∑ a₁ ∈ I₁, ∑ a₂ ∈ I₁,
            starRingEnd ℂ (v a₁) * v a₂ * eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ)) := by
        intro b
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
          map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a₂ _
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have hphase : eC (ξ * (a₂ : ℝ) * (b : ℝ)) *
            starRingEnd ℂ (eC (ξ * (a₁ : ℝ) * (b : ℝ))) =
            eC (ξ * ((a₂ - a₁ : ℤ) : ℝ) * (b : ℝ)) := by
          unfold eC
          have hc : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((ξ * (a₁ : ℝ) * (b : ℝ) : ℝ) : ℂ))) =
              Complex.exp (-(2 * Real.pi * Complex.I * ((ξ * (a₁ : ℝ) * (b : ℝ) : ℝ) : ℂ))) := by
            rw [← Complex.exp_conj]; congr 1; simp [map_ofNat, Complex.conj_ofReal]
          rw [hc, ← Complex.exp_add]
          congr 1; push_cast; ring
        calc
          starRingEnd ℂ (eC (ξ * (a₁ : ℝ) * (b : ℝ))) * v a₁ *
              (eC (ξ * (a₂ : ℝ) * (b : ℝ)) * starRingEnd ℂ (v a₂))
              = starRingEnd ℂ (v a₂) * v a₁ *
                  (eC (ξ * (a₂ : ℝ) * (b : ℝ)) * starRingEnd ℂ (eC (ξ * (a₁ : ℝ) * (b : ℝ)))) := by
                ring
          _ = starRingEnd ℂ (v a₂) * v a₁ * eC (ξ * ((a₂ - a₁ : ℤ) : ℝ) * (b : ℝ)) := by
                rw [hphase]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a₂ _
      rw [Finset.mul_sum]
    have hrow_gram : ∀ a₁ ∈ I₁,
        ∑ a₂ ∈ I₁, ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ ≤ G_bd := by
      intro a₁ ha₁
      calc
        ∑ a₂ ∈ I₁, ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖
            ≤ ∑ a₂ ∈ I₁, fejerCap (2 * (B' : ℝ) + 1) (((a₁ - a₂ : ℤ) : ℝ) * ξ) := by
                apply Finset.sum_le_sum
                intro a₂ _
                have hmul : ∀ b : ℤ, ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ) =
                    (((a₁ - a₂ : ℤ) : ℝ) * ξ) * (b : ℝ) := fun b => by ring
                simp_rw [hmul]
                exact geom_exp_sum_le B' _
        _ = ∑ h ∈ I₁.image (fun a₂ => a₁ - a₂), fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ) := by
                symm
                rw [Finset.sum_image]
                intro x _ y _ heq; dsimp only at heq; omega
        _ ≤ ∑ h ∈ Finset.Icc (-(2 * (A' : ℤ))) (2 * (A' : ℤ)),
              fejerCap (2 * (B' : ℝ) + 1) ((h : ℝ) * ξ) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro h hh
                  obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hh
                  rw [Finset.mem_Icc] at ha₁ ha₂ ⊢
                  omega
                · intro h _ _
                  unfold fejerCap
                  split_ifs
                  · positivity
                  · exact le_min (by positivity) (by have := distZ_nonneg ((h : ℝ) * ξ); positivity)
        _ ≤ G_bd := sum_fejerCap_Icc_le A' B' hd hcop happrox
    -- Apply Schur (2 |v a₁| |v a₂| ≤ |v a₁|² + |v a₂|²) to the Gram sum
    have hnorm_eq :
        ∑ b ∈ I₂, ‖∑ a ∈ I₁, starRingEnd ℂ (eC (ξ * (a : ℝ) * (b : ℝ))) * v a‖ ^ 2 =
        ‖∑ a₁ ∈ I₁, ∑ a₂ ∈ I₁,
          starRingEnd ℂ (v a₁) * v a₂ * (∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ)))‖ := by
      rw [← hexp, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hnorm_eq]
    have htri :
        ‖∑ a₁ ∈ I₁, ∑ a₂ ∈ I₁,
          starRingEnd ℂ (v a₁) * v a₂ * (∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ)))‖ ≤
        ∑ a₁ ∈ I₁, ∑ a₂ ∈ I₁,
          ‖v a₁‖ * ‖v a₂‖ * ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ := by
      calc
        _ ≤ ∑ a₁ ∈ I₁, ‖∑ a₂ ∈ I₁, starRingEnd ℂ (v a₁) * v a₂ *
              (∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ)))‖ := norm_sum_le _ _
        _ ≤ ∑ a₁ ∈ I₁, ∑ a₂ ∈ I₁, ‖starRingEnd ℂ (v a₁) * v a₂ *
              (∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ)))‖ :=
            Finset.sum_le_sum fun _ _ => norm_sum_le _ _
        _ = _ := by
            apply Finset.sum_congr rfl; intro a₁ _
            apply Finset.sum_congr rfl; intro a₂ _
            rw [norm_mul, norm_mul, RCLike.norm_conj]
    have hsym : ∀ a₁ a₂,
        ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ =
        ‖∑ b ∈ I₂, eC (ξ * ((a₂ - a₁ : ℤ) : ℝ) * (b : ℝ))‖ := by
      intro a₁ a₂
      have hc : starRingEnd ℂ (∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))) =
          ∑ b ∈ I₂, eC (ξ * ((a₂ - a₁ : ℤ) : ℝ) * (b : ℝ)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro b _
        unfold eC
        rw [← Complex.exp_conj]
        congr 1; simp [map_ofNat, Complex.conj_ofReal]; ring
      rw [← hc, RCLike.norm_conj]
    have hamgm :
        ∑ a₁ ∈ I₁, ∑ a₂ ∈ I₁,
          ‖v a₁‖ * ‖v a₂‖ * ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ ≤
        (1 / 2) * ∑ a₁ ∈ I₁, ∑ a₂ ∈ I₁,
          (‖v a₁‖ ^ 2 + ‖v a₂‖ ^ 2) * ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro a₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro a₂ _
      have hsq : 0 ≤ (‖v a₁‖ - ‖v a₂‖) ^ 2 := sq_nonneg _
      have hnn : 0 ≤ ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ := norm_nonneg _
      nlinarith
    have hsplit :
        ∑ a₁ ∈ I₁, ∑ a₂ ∈ I₁,
          (‖v a₁‖ ^ 2 + ‖v a₂‖ ^ 2) * ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ =
        2 * ∑ a₁ ∈ I₁, ‖v a₁‖ ^ 2 * ∑ a₂ ∈ I₁, ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ := by
      have h1 : ∀ a₁ a₂,
          (‖v a₁‖ ^ 2 + ‖v a₂‖ ^ 2) * ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ =
          ‖v a₁‖ ^ 2 * ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ +
          ‖v a₂‖ ^ 2 * ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ := fun _ _ => add_mul _ _ _
      simp_rw [h1, Finset.sum_add_distrib]
      have h2 : ∑ a₁ ∈ I₁, ∑ a₂ ∈ I₁, ‖v a₂‖ ^ 2 * ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ =
          ∑ a₁ ∈ I₁, ∑ a₂ ∈ I₁, ‖v a₁‖ ^ 2 * ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a₂ _
        apply Finset.sum_congr rfl; intro a₁ _
        rw [hsym]
      rw [h2, ← two_mul]
      congr 1
      apply Finset.sum_congr rfl; intro a₁ _
      rw [← Finset.mul_sum]
    calc
      _ ≤ (1 / 2) * (2 * ∑ a₁ ∈ I₁, ‖v a₁‖ ^ 2 *
            ∑ a₂ ∈ I₁, ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖) := by
          linarith [htri, hamgm, hsplit]
      _ = ∑ a₁ ∈ I₁, ‖v a₁‖ ^ 2 *
            ∑ a₂ ∈ I₁, ‖∑ b ∈ I₂, eC (ξ * ((a₁ - a₂ : ℤ) : ℝ) * (b : ℝ))‖ := by ring
      _ ≤ ∑ a₁ ∈ I₁, ‖v a₁‖ ^ 2 * G_bd :=
          Finset.sum_le_sum fun a₁ ha₁ => mul_le_mul_of_nonneg_left (hrow_gram a₁ ha₁) (sq_nonneg _)
      _ = G_bd * ∑ a₁ ∈ I₁, ‖v a₁‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]
  -- Deduce `‖T u‖₂² ≤ G_bd ‖u‖₂²` by duality from `hTstar_bound`
  have hT_bound : ∀ u : ℤ → ℂ,
      ∑ a ∈ I₁, ‖∑ b ∈ I₂, eC (ξ * (a : ℝ) * (b : ℝ)) * u b‖ ^ 2 ≤
        G_bd * ∑ b ∈ I₂, ‖u b‖ ^ 2 := by
    intro u
    let w : ℤ → ℂ := fun a => ∑ b ∈ I₂, eC (ξ * (a : ℝ) * (b : ℝ)) * u b
    by_cases hw0 : ∑ a ∈ I₁, ‖w a‖ ^ 2 = 0
    · rw [hw0]; exact mul_nonneg hG_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hw_pos : 0 < ∑ a ∈ I₁, ‖w a‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hw0)
      have hdual : ((∑ a ∈ I₁, ‖w a‖ ^ 2 : ℝ) : ℂ) =
          ∑ b ∈ I₂, starRingEnd ℂ (∑ a ∈ I₁, starRingEnd ℂ (eC (ξ * (a : ℝ) * (b : ℝ))) * w a) * u b := by
        rw [Complex.ofReal_sum]
        have h1 : ∀ a, ((‖w a‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (w a) * w a := fun a => by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h1]
        have h2 : ∑ a ∈ I₁, starRingEnd ℂ (w a) * w a =
            ∑ a ∈ I₁, ∑ b ∈ I₂, starRingEnd ℂ (w a) * eC (ξ * (a : ℝ) * (b : ℝ)) * u b := by
          apply Finset.sum_congr rfl; intro a _
          dsimp only [w]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _; ring
        rw [h2, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      have hnorm : ∑ a ∈ I₁, ‖w a‖ ^ 2 ≤
          ∑ b ∈ I₂, ‖∑ a ∈ I₁, starRingEnd ℂ (eC (ξ * (a : ℝ) * (b : ℝ))) * w a‖ * ‖u b‖ := by
        have h0 : ∑ a ∈ I₁, ‖w a‖ ^ 2 =
            ‖∑ b ∈ I₂, starRingEnd ℂ (∑ a ∈ I₁, starRingEnd ℂ (eC (ξ * (a : ℝ) * (b : ℝ))) * w a) * u b‖ := by
          rw [← hdual, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hw_pos)]
        rw [h0]
        calc
          _ ≤ ∑ b ∈ I₂, ‖starRingEnd ℂ (∑ a ∈ I₁, starRingEnd ℂ (eC (ξ * (a : ℝ) * (b : ℝ))) * w a) * u b‖ :=
              norm_sum_le _ _
          _ = _ := by
              apply Finset.sum_congr rfl; intro b _
              rw [norm_mul, RCLike.norm_conj]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I₂
        (fun b => ‖∑ a ∈ I₁, starRingEnd ℂ (eC (ξ * (a : ℝ) * (b : ℝ))) * w a‖) (fun b => ‖u b‖)
      have hsq : (∑ a ∈ I₁, ‖w a‖ ^ 2) ^ 2 ≤
          (G_bd * ∑ a ∈ I₁, ‖w a‖ ^ 2) * (∑ b ∈ I₂, ‖u b‖ ^ 2) := by
        calc
          (∑ a ∈ I₁, ‖w a‖ ^ 2) ^ 2
              ≤ (∑ b ∈ I₂, ‖∑ a ∈ I₁, starRingEnd ℂ (eC (ξ * (a : ℝ) * (b : ℝ))) * w a‖ * ‖u b‖) ^ 2 :=
                pow_le_pow_left₀ (le_of_lt hw_pos) hnorm 2
          _ ≤ (∑ b ∈ I₂, ‖∑ a ∈ I₁, starRingEnd ℂ (eC (ξ * (a : ℝ) * (b : ℝ))) * w a‖ ^ 2) *
                (∑ b ∈ I₂, ‖u b‖ ^ 2) := hcs
          _ ≤ (G_bd * ∑ a ∈ I₁, ‖w a‖ ^ 2) * (∑ b ∈ I₂, ‖u b‖ ^ 2) :=
                mul_le_mul_of_nonneg_right (hTstar_bound w) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      nlinarith
  have hten := tensor_det_kernel_norm_sq_le ξ I₁ I₂ (Real.sqrt G_bd)
    (by simpa only [Real.sq_sqrt hG_nn] using hT_bound)
    (by simpa only [Real.sq_sqrt hG_nn] using hTstar_bound) f
  have hpow4 : Real.sqrt G_bd ^ 4 = G_bd ^ 2 := by
    have : Real.sqrt G_bd ^ 4 = (Real.sqrt G_bd ^ 2) ^ 2 := by ring
    rw [this, Real.sq_sqrt hG_nn]
  rwa [hpow4] at hten

/-! ### Section 3: `O_j^{(ind)}` Indicator Transfer Bounds (`(4.131)–(4.132)`) -/

/-- **Repeated-coordinate geometric damping:**
for every `0 ≤ ϑ < 1` and every `h : ℕ`, `h * ϑ^(h - 1) ≤ 1 / (1 - ϑ)`. -/
theorem nat_mul_theta_pow_le {ϑ : ℝ} (h0 : 0 ≤ ϑ) (h1 : ϑ < 1) (h : ℕ) :
    (h : ℝ) * ϑ ^ (h - 1) ≤ 1 / (1 - ϑ) := by
  have h1m : 0 < 1 - ϑ := by linarith
  rcases h with _ | m
  · simp; linarith
  · simp only [Nat.add_sub_cancel]
    have hsum : ((m + 1 : ℕ) : ℝ) * ϑ ^ m ≤ ∑ k ∈ Finset.range (m + 1), ϑ ^ k := by
      calc
        ((m + 1 : ℕ) : ℝ) * ϑ ^ m = ∑ _k ∈ Finset.range (m + 1), ϑ ^ m := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range (m + 1), ϑ ^ k := by
          apply Finset.sum_le_sum
          intro k hk
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          exact pow_le_pow_of_le_one h0 (le_of_lt h1) hkm
    have hgeom : (∑ k ∈ Finset.range (m + 1), ϑ ^ k) * (1 - ϑ) = 1 - ϑ ^ (m + 1) := by
      have := geom_sum_mul ϑ (m + 1)
      linarith
    have hpow_nn : 0 ≤ ϑ ^ (m + 1) := pow_nonneg h0 _
    rw [le_div_iff₀ h1m]
    nlinarith

/-- 2×2 integer determinant helper. -/
def det2 (p q : ℤ × ℤ) : ℤ := p.1 * q.2 - p.2 * q.1

/-- **Affine-line unique residue class mod `p` (Proposition 4.4 / LWW (4.131)):**
for prime `p`, unimodular `(z, w)` (`det(z, w) = 1`), `p ∤ j₁`, and `ℓ` not `(0, 0) mod p`,
consider the affine line `z'(h) = j₁ w + h z`:
1. If `ℓ` matches `[z]_p` (`p ∣ det(z, ℓ)`), NO integer `h` satisfies `p ∣ det(z'(h), ℓ)`;
2. If `ℓ` differs from `[z]_p` (`p ∤ det(z, ℓ)`), any two solutions `h₁, h₂` satisfy `p ∣ (h₁ - h₂)`. -/
theorem affine_line_unique_residue {p : ℕ} (hp : Nat.Prime p)
    (z w ℓ : ℤ × ℤ) (hdet : det2 z w = 1)
    (hℓ : ¬ ((p : ℤ) ∣ ℓ.1 ∧ (p : ℤ) ∣ ℓ.2))
    (j₁ : ℤ) (hj₁ : ¬ (p : ℤ) ∣ j₁) :
    let z' : ℤ → ℤ × ℤ := fun h => (j₁ * w.1 + h * z.1, j₁ * w.2 + h * z.2)
    ((p : ℤ) ∣ det2 z ℓ → ∀ h : ℤ, ¬ (p : ℤ) ∣ det2 (z' h) ℓ) ∧
    (¬ (p : ℤ) ∣ det2 z ℓ → ∀ h₁ h₂ : ℤ,
      (p : ℤ) ∣ det2 (z' h₁) ℓ → (p : ℤ) ∣ det2 (z' h₂) ℓ → (p : ℤ) ∣ (h₁ - h₂)) := by
  intro z'
  have hprime_z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hlin : ∀ h : ℤ, det2 (z' h) ℓ = j₁ * det2 w ℓ + h * det2 z ℓ := by
    intro h; dsimp only [det2, z']; ring
  constructor
  · intro hzℓ h hdvd
    rw [hlin] at hdvd
    have hjw : (p : ℤ) ∣ j₁ * det2 w ℓ := by
      have : j₁ * det2 w ℓ = (j₁ * det2 w ℓ + h * det2 z ℓ) - h * det2 z ℓ := by ring
      rw [this]
      exact dvd_sub hdvd (dvd_mul_of_dvd_right hzℓ h)
    have hwℓ : (p : ℤ) ∣ det2 w ℓ := (hprime_z.dvd_or_dvd hjw).resolve_left hj₁
    -- Cramer's rule: det(z, w) * ℓ.1 = z.1 * det(w, ℓ) - w.1 * det(z, ℓ) (up to sign)
    have h1 : ℓ.1 = w.1 * det2 z ℓ - z.1 * det2 w ℓ := by
      have hid : det2 z w * ℓ.1 = w.1 * det2 z ℓ - z.1 * det2 w ℓ := by unfold det2; ring
      rwa [hdet, one_mul] at hid
    have h2 : ℓ.2 = w.2 * det2 z ℓ - z.2 * det2 w ℓ := by
      have hid : det2 z w * ℓ.2 = w.2 * det2 z ℓ - z.2 * det2 w ℓ := by unfold det2; ring
      rwa [hdet, one_mul] at hid
    exact hℓ ⟨by rw [h1]; exact dvd_sub (dvd_mul_of_dvd_right hzℓ _) (dvd_mul_of_dvd_right hwℓ _),
              by rw [h2]; exact dvd_sub (dvd_mul_of_dvd_right hzℓ _) (dvd_mul_of_dvd_right hwℓ _)⟩
  · intro hnz h₁ h₂ hd₁ hd₂
    rw [hlin] at hd₁ hd₂
    have hsub : (p : ℤ) ∣ (h₁ - h₂) * det2 z ℓ := by
      have : (h₁ - h₂) * det2 z ℓ = (j₁ * det2 w ℓ + h₁ * det2 z ℓ) - (j₁ * det2 w ℓ + h₂ * det2 z ℓ) := by
        ring
      rw [this]
      exact dvd_sub hd₁ hd₂
    exact (hprime_z.dvd_or_dvd hsub).resolve_right hnz

/-- **Exact one-sided window separation (Proposition 4.4, item 4 / Claude §D.2):**
if two products `DZ₁, DZ₂` sharing `(b, T_f, h_*, r̃)` both land in `[1/16, 16]` via
`h = h_* + p n` and `j₁ = D b - D p Z_I T_f`, then
`distZ ((DZ₁ - DZ₂) * T_f * r̃) ≤ 255 / (16 * p) < 16 / p`. -/
theorem window_separation_lt_16_div_p {p : ℕ} (hp : 0 < p)
    (b_prod T_f h_star DZ₁ DZ₂ n₁ n₂ : ℤ) (r_tilde : ℝ)
    (hwin₁ : 1 / 16 ≤ ((h_star + (p : ℤ) * n₁ : ℤ) : ℝ) + ((b_prod - (p : ℤ) * DZ₁ * T_f : ℤ) : ℝ) * r_tilde ∧
             ((h_star + (p : ℤ) * n₁ : ℤ) : ℝ) + ((b_prod - (p : ℤ) * DZ₁ * T_f : ℤ) : ℝ) * r_tilde ≤ 16)
    (hwin₂ : 1 / 16 ≤ ((h_star + (p : ℤ) * n₂ : ℤ) : ℝ) + ((b_prod - (p : ℤ) * DZ₂ * T_f : ℤ) : ℝ) * r_tilde ∧
             ((h_star + (p : ℤ) * n₂ : ℤ) : ℝ) + ((b_prod - (p : ℤ) * DZ₂ * T_f : ℤ) : ℝ) * r_tilde ≤ 16) :
    distZ (((DZ₁ - DZ₂ : ℤ) : ℝ) * (T_f : ℝ) * r_tilde) ≤ 255 / (16 * (p : ℝ)) ∧
    distZ (((DZ₁ - DZ₂ : ℤ) : ℝ) * (T_f : ℝ) * r_tilde) < 16 / (p : ℝ) := by
  have hpr : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hdiff :
      |((p : ℝ) * (n₁ - n₂ : ℤ) - (p : ℝ) * (((DZ₁ - DZ₂ : ℤ) : ℝ) * (T_f : ℝ) * r_tilde))| ≤ 255 / 16 := by
    rw [abs_le]
    push_cast at hwin₁ hwin₂ ⊢
    constructor <;> linarith
  have hdiv : |((DZ₁ - DZ₂ : ℤ) : ℝ) * (T_f : ℝ) * r_tilde - ((n₁ - n₂ : ℤ) : ℝ)| ≤ 255 / (16 * (p : ℝ)) := by
    have hfac : |(p : ℝ) * (((DZ₁ - DZ₂ : ℤ) : ℝ) * (T_f : ℝ) * r_tilde - ((n₁ - n₂ : ℤ) : ℝ))| =
        |((p : ℝ) * (n₁ - n₂ : ℤ) - (p : ℝ) * (((DZ₁ - DZ₂ : ℤ) : ℝ) * (T_f : ℝ) * r_tilde))| := by
      rw [← abs_neg]; congr 1; ring
    rw [abs_mul, abs_of_pos hpr] at hfac
    rw [le_div_iff₀' (by positivity : 0 < 16 * (p : ℝ))]
    linarith
  have hle : distZ (((DZ₁ - DZ₂ : ℤ) : ℝ) * (T_f : ℝ) * r_tilde) ≤ 255 / (16 * (p : ℝ)) :=
    le_trans (distZ_le_abs_sub _ (n₁ - n₂)) hdiv
  refine ⟨hle, lt_of_le_of_lt hle ?_⟩
  rw [div_lt_div_iff₀ (by positivity) hpr]
  linarith

/-- **The `(S, I)` Schur table and `4^K` sum (LWW (4.131)–(4.132)):**
summing `√(R(S, I) * C(S, I))` over all nonempty transfer pairs `(S, I)` of `K` bands where
`R ≤ ε_K` when `I ≠ ∅` (else `≤ C_0`) and `C ≤ ε_K` when `S ≠ ∅` (else `≤ C_0`),
with `0 ≤ ε_K ≤ C_0`, gives total bound `≤ 4^K * √(C_0 * ε_K)`. -/
theorem ind_operator_sum_norm_le (K : ℕ) (ε_K C_0 : ℝ) (hε : 0 ≤ ε_K) (hεC : ε_K ≤ C_0)
    (R_bd C_bd : Finset (Fin K) → Finset (Fin K) → ℝ)
    (hC_nn : ∀ S I, 0 ≤ C_bd S I)
    (hR_ne : ∀ S I, I.Nonempty → R_bd S I ≤ ε_K)
    (hR_em : ∀ S, R_bd S ∅ ≤ C_0)
    (hC_ne : ∀ S I, S.Nonempty → C_bd S I ≤ ε_K)
    (hC_em : ∀ I, C_bd ∅ I ≤ C_0) :
    ∑ p ∈ (Finset.univ : Finset (Fin K)).powerset ×ˢ (Finset.univ : Finset (Fin K)).powerset with
      p.1.Nonempty ∨ p.2.Nonempty, Real.sqrt (R_bd p.1 p.2 * C_bd p.1 p.2) ≤
    (4 : ℝ) ^ K * Real.sqrt (C_0 * ε_K) := by
  have hC0 : 0 ≤ C_0 := le_trans hε hεC
  have hterm : ∀ S I, S.Nonempty ∨ I.Nonempty →
      Real.sqrt (R_bd S I * C_bd S I) ≤ Real.sqrt (C_0 * ε_K) := by
    intro S I hne
    apply Real.sqrt_le_sqrt
    by_cases hS : S.Nonempty
    · by_cases hI : I.Nonempty
      · calc
          R_bd S I * C_bd S I ≤ ε_K * ε_K := mul_le_mul (hR_ne S I hI) (hC_ne S I hS) (hC_nn S I) hε
          _ ≤ C_0 * ε_K := mul_le_mul_of_nonneg_right hεC hε
      · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
        rw [hI0]
        exact mul_le_mul (hR_em S) (hC_ne S ∅ hS) (hC_nn S ∅) hC0
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have hI : I.Nonempty := hne.resolve_left hS
      rw [hS0]
      calc
        R_bd ∅ I * C_bd ∅ I ≤ ε_K * C_0 := mul_le_mul (hR_ne ∅ I hI) (hC_em I) (hC_nn ∅ I) hε
        _ = C_0 * ε_K := mul_comm _ _
  calc
    ∑ p ∈ (Finset.univ : Finset (Fin K)).powerset ×ˢ (Finset.univ : Finset (Fin K)).powerset with
        p.1.Nonempty ∨ p.2.Nonempty, Real.sqrt (R_bd p.1 p.2 * C_bd p.1 p.2)
        ≤ ∑ p ∈ (Finset.univ : Finset (Fin K)).powerset ×ˢ (Finset.univ : Finset (Fin K)).powerset with
            p.1.Nonempty ∨ p.2.Nonempty, Real.sqrt (C_0 * ε_K) :=
          Finset.sum_le_sum fun p hp => hterm p.1 p.2 (Finset.mem_filter.mp hp).2
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin K)).powerset ×ˢ (Finset.univ : Finset (Fin K)).powerset,
          Real.sqrt (C_0 * ε_K) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Real.sqrt_nonneg _
    _ = (4 : ℝ) ^ K * Real.sqrt (C_0 * ε_K) := by
          simp only [Finset.sum_const, Finset.card_product, Finset.card_powerset, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [← mul_pow]
          norm_num

/-! ### Section 4: `O_j^{(arc)}` Lattice-Box Linear Congruence Count (`(4.133)–(4.134)`) -/

/-- Number of integers in an interval `[a, a + L)` lying in a single residue class `r mod p`
is at most `L / p + 1` (in `ℝ`: `≤ L / p + 1`). -/
private lemma card_interval_congruence_le {p : ℕ} (hp : 0 < p) (a r : ℤ) (L : ℕ) :
    (((Finset.Ico a (a + (L : ℤ))).filter (fun x => (p : ℤ) ∣ (x - r))).card : ℝ) ≤
      (L : ℝ) / (p : ℝ) + 1 := by
  let s := (Finset.Ico a (a + (L : ℤ))).filter (fun x => (p : ℤ) ∣ (x - r))
  have hcard_nat : s.card ≤ L / p + 1 := by
    by_cases hne : s.Nonempty
    · let x₀ := s.min' hne
      have hx₀_mem : x₀ ∈ s := Finset.min'_mem s hne
      have hx₀_ge : a ≤ x₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₀_mem).1).1
      have hx₀_dvd : (p : ℤ) ∣ (x₀ - r) := (Finset.mem_filter.mp hx₀_mem).2
      have hinj : s.image (fun x => ((x - x₀) / (p : ℤ)).toNat) ⊆ Finset.range (L / p + 1) := by
        intro q hq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
        rw [Finset.mem_range]
        have hx_le : x₀ ≤ x := Finset.min'_le s x hx
        have hx_lt : x < a + (L : ℤ) := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
        have hdiff_lt : x - x₀ < (L : ℤ) := by omega
        have hdiff_nn : 0 ≤ x - x₀ := by omega
        have hdiv_le : ((x - x₀) / (p : ℤ)).toNat ≤ L / p := by
          have h1 : (x - x₀).toNat < L := by omega
          have h2 : ((x - x₀) / (p : ℤ)).toNat = (x - x₀).toNat / p := by
            have hcast : (x - x₀) = ((x - x₀).toNat : ℤ) := (Int.toNat_of_nonneg hdiff_nn).symm
            conv_lhs => rw [hcast]
            rw [← Int.natCast_ediv, Int.toNat_natCast]
          rw [h2]
          exact Nat.div_le_div_right (le_of_lt h1)
        omega
      have hcard_eq : (s.image (fun x => ((x - x₀) / (p : ℤ)).toNat)).card = s.card := by
        apply Finset.card_image_of_injOn
        intro x₁ hx₁ x₂ hx₂ heq
        have h1_ge : x₀ ≤ x₁ := Finset.min'_le s x₁ hx₁
        have h2_ge : x₀ ≤ x₂ := Finset.min'_le s x₂ hx₂
        have hd1 : (p : ℤ) ∣ (x₁ - x₀) := by
          have : x₁ - x₀ = (x₁ - r) - (x₀ - r) := by ring
          rw [this]; exact dvd_sub (Finset.mem_filter.mp hx₁).2 hx₀_dvd
        have hd2 : (p : ℤ) ∣ (x₂ - x₀) := by
          have : x₂ - x₀ = (x₂ - r) - (x₀ - r) := by ring
          rw [this]; exact dvd_sub (Finset.mem_filter.mp hx₂).2 hx₀_dvd
        have hq1_nn : 0 ≤ (x₁ - x₀) / (p : ℤ) := Int.ediv_nonneg (by omega) (by positivity)
        have hq2_nn : 0 ≤ (x₂ - x₀) / (p : ℤ) := Int.ediv_nonneg (by omega) (by positivity)
        have hq_eq : (x₁ - x₀) / (p : ℤ) = (x₂ - x₀) / (p : ℤ) := by
          dsimp only at heq; omega
        have hm1 := Int.mul_ediv_cancel' hd1
        have hm2 := Int.mul_ediv_cancel' hd2
        rw [hq_eq] at hm1
        omega
      calc
        s.card = (s.image (fun x => ((x - x₀) / (p : ℤ)).toNat)).card := hcard_eq.symm
        _ ≤ (Finset.range (L / p + 1)).card := Finset.card_le_card hinj
        _ = L / p + 1 := Finset.card_range _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc
    (s.card : ℝ) ≤ ((L / p + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
    _ = ((L / p : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ (L : ℝ) / (p : ℝ) + 1 := by linarith [Nat.cast_div_le (m := L) (n := p) (α := ℝ)]

/-- **Lattice-box linear congruence count (Proposition 4.4 / LWW (4.133)):**
for prime `p`, `B_D ∈ M₂(ℤ)` invertible mod `p` (`p ∤ det B_D`), and nonzero `ℓ mod p`,
the number of `(k₁, k₂) ∈ [a₁, a₁ + A) × [a₂, a₂ + B)` with `p ∣ det(B_D k, ℓ)` is at most
`A * B / p + max(A, B)`. -/
theorem lattice_box_congruence_card_le {p : ℕ} (hp : Nat.Prime p)
    (B_D : Matrix (Fin 2) (Fin 2) ℤ) (hdet : ¬ (p : ℤ) ∣ B_D.det)
    (ℓ : ℤ × ℤ) (hℓ : ¬ ((p : ℤ) ∣ ℓ.1 ∧ (p : ℤ) ∣ ℓ.2))
    (a₁ a₂ : ℤ) (A B : ℕ) :
    let box := Finset.Ico a₁ (a₁ + (A : ℤ)) ×ˢ Finset.Ico a₂ (a₂ + (B : ℤ))
    let cong := box.filter fun k =>
      (p : ℤ) ∣ det2 (B_D 0 0 * k.1 + B_D 0 1 * k.2, B_D 1 0 * k.1 + B_D 1 1 * k.2) ℓ
    (cong.card : ℝ) ≤ (A : ℝ) * (B : ℝ) / (p : ℝ) + max (A : ℝ) (B : ℝ) := by
  intro box cong
  have hp_pos : 0 < p := hp.pos
  have hprime_z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let c₁ : ℤ := B_D 0 0 * ℓ.2 - B_D 1 0 * ℓ.1
  let c₂ : ℤ := B_D 0 1 * ℓ.2 - B_D 1 1 * ℓ.1
  have hdet_eq : ∀ k : ℤ × ℤ,
      det2 (B_D 0 0 * k.1 + B_D 0 1 * k.2, B_D 1 0 * k.1 + B_D 1 1 * k.2) ℓ =
        c₁ * k.1 + c₂ * k.2 := by
    intro k; dsimp only [det2, c₁, c₂]; ring
  have hnot_both : ¬ ((p : ℤ) ∣ c₁ ∧ (p : ℤ) ∣ c₂) := by
    rintro ⟨hc1, hc2⟩
    have hD1 : B_D.det * ℓ.1 = B_D 0 1 * c₁ - B_D 0 0 * c₂ := by
      rw [Matrix.det_fin_two]; dsimp only [c₁, c₂]; ring
    have hD2 : B_D.det * ℓ.2 = B_D 1 1 * c₁ - B_D 1 0 * c₂ := by
      rw [Matrix.det_fin_two]; dsimp only [c₁, c₂]; ring
    have hd1 : (p : ℤ) ∣ B_D.det * ℓ.1 := by
      rw [hD1]; exact dvd_sub (dvd_mul_of_dvd_right hc1 _) (dvd_mul_of_dvd_right hc2 _)
    have hd2 : (p : ℤ) ∣ B_D.det * ℓ.2 := by
      rw [hD2]; exact dvd_sub (dvd_mul_of_dvd_right hc1 _) (dvd_mul_of_dvd_right hc2 _)
    exact hℓ ⟨(hprime_z.dvd_or_dvd hd1).resolve_left hdet,
              (hprime_z.dvd_or_dvd hd2).resolve_left hdet⟩
  have hcase : ¬ (p : ℤ) ∣ c₂ ∨ ¬ (p : ℤ) ∣ c₁ := by
    by_cases h2 : (p : ℤ) ∣ c₂
    · exact Or.inr fun h1 => hnot_both ⟨h1, h2⟩
    · exact Or.inl h2
  rcases hcase with hnc2 | hnc1
  · -- For each k₁, k₂ is fixed mod p uniquely
    have hcop2 : IsCoprime (p : ℤ) c₂ := hprime_z.coprime_iff_not_dvd.mpr hnc2
    obtain ⟨u, v, huv⟩ := hcop2
    have hcard_le : (cong.card : ℝ) ≤ (A : ℝ) * ((B : ℝ) / (p : ℝ) + 1) := by
      have hfiber : cong.card =
          ∑ k₁ ∈ Finset.Ico a₁ (a₁ + (A : ℤ)),
            ((Finset.Ico a₂ (a₂ + (B : ℤ))).filter fun k₂ => (p : ℤ) ∣ (c₁ * k₁ + c₂ * k₂)).card := by
        dsimp only [cong, box]
        rw [Finset.card_eq_sum_ones]
        simp_rw [Finset.card_eq_sum_ones]
        rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro k₁ _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k₂ _
        rw [hdet_eq (k₁, k₂)]
      rw [hfiber, Nat.cast_sum]
      calc
        ∑ k₁ ∈ Finset.Ico a₁ (a₁ + (A : ℤ)),
            (((Finset.Ico a₂ (a₂ + (B : ℤ))).filter fun k₂ => (p : ℤ) ∣ (c₁ * k₁ + c₂ * k₂)).card : ℝ)
            ≤ ∑ _k₁ ∈ Finset.Ico a₁ (a₁ + (A : ℤ)), ((B : ℝ) / (p : ℝ) + 1) := by
                apply Finset.sum_le_sum
                intro k₁ _
                have hsub : ((Finset.Ico a₂ (a₂ + (B : ℤ))).filter fun k₂ => (p : ℤ) ∣ (c₁ * k₁ + c₂ * k₂)) ⊆
                    (Finset.Ico a₂ (a₂ + (B : ℤ))).filter fun k₂ => (p : ℤ) ∣ (k₂ - (-v * c₁ * k₁)) := by
                  intro k₂ hk₂
                  obtain ⟨hk₂_mem, hd⟩ := Finset.mem_filter.mp hk₂
                  refine Finset.mem_filter.mpr ⟨hk₂_mem, ?_⟩
                  have hid : k₂ - (-v * c₁ * k₁) = u * (p : ℤ) * k₂ + v * (c₁ * k₁ + c₂ * k₂) := by
                    have := congrArg (fun t => t * k₂) huv
                    dsimp only at this
                    linarith
                  rw [hid]
                  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left (p : ℤ) u) k₂)
                    (dvd_mul_of_dvd_right hd v)
                exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
                  (card_interval_congruence_le hp_pos a₂ (-v * c₁ * k₁) B)
        _ = (A : ℝ) * ((B : ℝ) / (p : ℝ) + 1) := by
                simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
                have hcardA : (a₁ + (A : ℤ) - a₁).toNat = A := by omega
                rw [hcardA]
    calc
      (cong.card : ℝ) ≤ (A : ℝ) * ((B : ℝ) / (p : ℝ) + 1) := hcard_le
      _ = (A : ℝ) * (B : ℝ) / (p : ℝ) + (A : ℝ) := by ring
      _ ≤ (A : ℝ) * (B : ℝ) / (p : ℝ) + max (A : ℝ) (B : ℝ) := by
          linarith [le_max_left (A : ℝ) (B : ℝ)]
  · -- Symmetric: for each k₂, k₁ is fixed mod p uniquely
    have hcop1 : IsCoprime (p : ℤ) c₁ := hprime_z.coprime_iff_not_dvd.mpr hnc1
    obtain ⟨u, v, huv⟩ := hcop1
    have hcard_le : (cong.card : ℝ) ≤ (B : ℝ) * ((A : ℝ) / (p : ℝ) + 1) := by
      have hfiber : cong.card =
          ∑ k₂ ∈ Finset.Ico a₂ (a₂ + (B : ℤ)),
            ((Finset.Ico a₁ (a₁ + (A : ℤ))).filter fun k₁ => (p : ℤ) ∣ (c₁ * k₁ + c₂ * k₂)).card := by
        dsimp only [cong, box]
        rw [Finset.card_eq_sum_ones]
        simp_rw [Finset.card_eq_sum_ones]
        rw [Finset.sum_filter, Finset.sum_product_right]
        apply Finset.sum_congr rfl
        intro k₂ _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k₁ _
        rw [hdet_eq (k₁, k₂)]
      rw [hfiber, Nat.cast_sum]
      calc
        ∑ k₂ ∈ Finset.Ico a₂ (a₂ + (B : ℤ)),
            (((Finset.Ico a₁ (a₁ + (A : ℤ))).filter fun k₁ => (p : ℤ) ∣ (c₁ * k₁ + c₂ * k₂)).card : ℝ)
            ≤ ∑ _k₂ ∈ Finset.Ico a₂ (a₂ + (B : ℤ)), ((A : ℝ) / (p : ℝ) + 1) := by
                apply Finset.sum_le_sum
                intro k₂ _
                have hsub : ((Finset.Ico a₁ (a₁ + (A : ℤ))).filter fun k₁ => (p : ℤ) ∣ (c₁ * k₁ + c₂ * k₂)) ⊆
                    (Finset.Ico a₁ (a₁ + (A : ℤ))).filter fun k₁ => (p : ℤ) ∣ (k₁ - (-v * c₂ * k₂)) := by
                  intro k₁ hk₁
                  obtain ⟨hk₁_mem, hd⟩ := Finset.mem_filter.mp hk₁
                  refine Finset.mem_filter.mpr ⟨hk₁_mem, ?_⟩
                  have hid : k₁ - (-v * c₂ * k₂) = u * (p : ℤ) * k₁ + v * (c₁ * k₁ + c₂ * k₂) := by
                    have := congrArg (fun t => t * k₁) huv
                    dsimp only at this
                    linarith
                  rw [hid]
                  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left (p : ℤ) u) k₁)
                    (dvd_mul_of_dvd_right hd v)
                exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
                  (card_interval_congruence_le hp_pos a₁ (-v * c₂ * k₂) A)
        _ = (B : ℝ) * ((A : ℝ) / (p : ℝ) + 1) := by
                simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
                have hcardB : (a₂ + (B : ℤ) - a₂).toNat = B := by omega
                rw [hcardB]
    calc
      (cong.card : ℝ) ≤ (B : ℝ) * ((A : ℝ) / (p : ℝ) + 1) := hcard_le
      _ = (A : ℝ) * (B : ℝ) / (p : ℝ) + (B : ℝ) := by ring
      _ ≤ (A : ℝ) * (B : ℝ) / (p : ℝ) + max (A : ℝ) (B : ℝ) := by
          linarith [le_max_right (A : ℝ) (B : ℝ)]

/-! ### Section 5: Proposition 4.4 Return-Moment Assembly & `K = 26` (`Ω = 27`) Parameters -/

/-- **Proposition 4.4 return-moment assembly (low-rank + high-rank + `E_mem`):**
given:
- `E_mem ≤ L^(-2 R E_mom)`,
- high-rank tail bounded by `∑_{κ=κ₀}^{κ_max} L^{C_*(2R+1)} q^κ` with `0 ≤ q ≤ 1/2` and
  `L^{C_*(2R+1)} q^{κ₀} ≤ L^(-2 R E_mom)`,
- low-rank sum (`κ < κ₀`) where rank `κ` has combinatorial factor `B_card^{2κ}`, `2R + 1` memory
  factors `≤ C_G`, at most `2κ` modified edges `≤ L^{C_*}`, and the remaining `2R - 2κ` edges
  `≤ L^{-G}`, with budget `C_G^{2R+1} * κ₀ * (B_card² * L^{2(G + C_*)})^{κ₀} ≤ L^{2 R (G - E_mom)}`,
the full reflected return moment satisfies `M_abs ≤ (3 + b_norm_sq) * L^(-2 R E_mom)`. -/
theorem prop44_return_moment_assembly
    (R κ₀ κ_max : ℕ) (L G E_mom C_star C_G B_card b_norm_sq q E_mem M_low M_high : ℝ)
    (hL : 1 ≤ L) (hG : 0 ≤ G) (hCs : 0 ≤ C_star) (hCG : 0 ≤ C_G) (hB : 1 ≤ B_card)
    (hb : 0 ≤ b_norm_sq) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    (hEmem : E_mem ≤ L ^ (-(2 * (R : ℝ) * E_mom)))
    (hHigh_sum : M_high ≤ ∑ κ ∈ Finset.Ico κ₀ κ_max,
      L ^ (C_star * (2 * (R : ℝ) + 1)) * q ^ κ)
    (hHigh_budget : L ^ (C_star * (2 * (R : ℝ) + 1)) * q ^ κ₀ ≤ L ^ (-(2 * (R : ℝ) * E_mom)))
    (hLow_sum : M_low ≤ C_G ^ (2 * R + 1) * b_norm_sq *
      ∑ κ ∈ Finset.range κ₀, B_card ^ (2 * κ) *
        L ^ (-(G * (2 * (R : ℝ) - 2 * (κ : ℝ))) + 2 * C_star * (κ : ℝ)))
    (hLow_budget : C_G ^ (2 * R + 1) * (κ₀ : ℝ) *
        (B_card ^ 2 * L ^ (2 * (G + C_star))) ^ κ₀ ≤ L ^ (2 * (R : ℝ) * (G - E_mom))) :
    M_low + M_high + E_mem ≤ (3 + b_norm_sq) * L ^ (-(2 * (R : ℝ) * E_mom)) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  -- 1. High-rank geometric tail: ≤ 2 * L^{C_*(2R+1)} * q^{κ₀} ≤ 2 * L^{-2 R E_mom}
  have hHigh_le : M_high ≤ 2 * L ^ (-(2 * (R : ℝ) * E_mom)) := by
    have hgeom : ∑ κ ∈ Finset.Ico κ₀ κ_max, q ^ κ ≤ 2 * q ^ κ₀ := by
      by_cases hlt : κ₀ < κ_max
      · let m := κ_max - κ₀
        have hreindex : ∑ κ ∈ Finset.Ico κ₀ κ_max, q ^ κ = q ^ κ₀ * ∑ j ∈ Finset.range m, q ^ j := by
          rw [Finset.mul_sum]
          symm
          apply Finset.sum_bij (fun j _ => κ₀ + j)
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
          · intro j₁ _ j₂ _ heq; omega
          · intro κ hκ; rw [Finset.mem_Ico] at hκ; exact ⟨κ - κ₀, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j _; rw [pow_add]
        rw [hreindex]
        have hsum_le : ∑ j ∈ Finset.range m, q ^ j ≤ 2 := by
          have hg := geom_sum_mul q m
          have h1q : (1 / 2 : ℝ) ≤ 1 - q := by linarith
          have hqm : 0 ≤ q ^ m := pow_nonneg hq0 m
          nlinarith
        have := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hq0 κ₀)
        linarith
      · have hemp : Finset.Ico κ₀ κ_max = ∅ := Finset.Ico_eq_empty hlt
        rw [hemp, Finset.sum_empty]
        exact mul_nonneg (by norm_num) (pow_nonneg hq0 κ₀)
    calc
      M_high ≤ ∑ κ ∈ Finset.Ico κ₀ κ_max, L ^ (C_star * (2 * (R : ℝ) + 1)) * q ^ κ := hHigh_sum
      _ = L ^ (C_star * (2 * (R : ℝ) + 1)) * ∑ κ ∈ Finset.Ico κ₀ κ_max, q ^ κ :=
          (Finset.mul_sum ..).symm
      _ ≤ L ^ (C_star * (2 * (R : ℝ) + 1)) * (2 * q ^ κ₀) :=
          mul_le_mul_of_nonneg_left hgeom (Real.rpow_nonneg (le_of_lt hL_pos) _)
      _ = 2 * (L ^ (C_star * (2 * (R : ℝ) + 1)) * q ^ κ₀) := by ring
      _ ≤ 2 * L ^ (-(2 * (R : ℝ) * E_mom)) := mul_le_mul_of_nonneg_left hHigh_budget (by norm_num)
  -- 2. Low-rank sum: ≤ b_norm_sq * L^{-2 R E_mom}
  have hLow_le : M_low ≤ b_norm_sq * L ^ (-(2 * (R : ℝ) * E_mom)) := by
    let base : ℝ := B_card ^ 2 * L ^ (2 * (G + C_star))
    have hbase_ge1 : 1 ≤ base := by
      dsimp only [base]
      have h1 : (1 : ℝ) ≤ B_card ^ 2 := by nlinarith
      have h2 : (1 : ℝ) ≤ L ^ (2 * (G + C_star)) := Real.one_le_rpow hL (by linarith)
      nlinarith
    have hsum_low :
        ∑ κ ∈ Finset.range κ₀, B_card ^ (2 * κ) *
          L ^ (-(G * (2 * (R : ℝ) - 2 * (κ : ℝ))) + 2 * C_star * (κ : ℝ)) ≤
        L ^ (-(2 * (R : ℝ) * G)) * ((κ₀ : ℝ) * base ^ κ₀) := by
      have hterm : ∀ κ ∈ Finset.range κ₀,
          B_card ^ (2 * κ) * L ^ (-(G * (2 * (R : ℝ) - 2 * (κ : ℝ))) + 2 * C_star * (κ : ℝ)) =
            L ^ (-(2 * (R : ℝ) * G)) * base ^ κ := by
        intro κ _
        have hexp : -(G * (2 * (R : ℝ) - 2 * (κ : ℝ))) + 2 * C_star * (κ : ℝ) =
            -(2 * (R : ℝ) * G) + 2 * (G + C_star) * (κ : ℝ) := by ring
        rw [hexp, Real.rpow_add hL_pos, Real.rpow_mul (le_of_lt hL_pos), Real.rpow_natCast]
        dsimp only [base]
        rw [mul_pow, pow_mul]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (le_of_lt hL_pos) _)
      calc
        ∑ κ ∈ Finset.range κ₀, base ^ κ ≤ ∑ _κ ∈ Finset.range κ₀, base ^ κ₀ :=
          Finset.sum_le_sum fun κ hκ =>
            pow_le_pow_right₀ hbase_ge1 (le_of_lt (Finset.mem_range.mp hκ))
        _ = (κ₀ : ℝ) * base ^ κ₀ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hL_split : L ^ (-(2 * (R : ℝ) * G)) * L ^ (2 * (R : ℝ) * (G - E_mom)) =
        L ^ (-(2 * (R : ℝ) * E_mom)) := by
      rw [← Real.rpow_add hL_pos]
      congr 1; ring
    calc
      M_low ≤ C_G ^ (2 * R + 1) * b_norm_sq * (L ^ (-(2 * (R : ℝ) * G)) * ((κ₀ : ℝ) * base ^ κ₀)) :=
        le_trans hLow_sum (mul_le_mul_of_nonneg_left hsum_low (mul_nonneg (pow_nonneg hCG _) hb))
      _ = b_norm_sq * (L ^ (-(2 * (R : ℝ) * G)) * (C_G ^ (2 * R + 1) * (κ₀ : ℝ) * base ^ κ₀)) := by ring
      _ ≤ b_norm_sq * (L ^ (-(2 * (R : ℝ) * G)) * L ^ (2 * (R : ℝ) * (G - E_mom))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hLow_budget (Real.rpow_nonneg (le_of_lt hL_pos) _)) hb
      _ = b_norm_sq * L ^ (-(2 * (R : ℝ) * E_mom)) := by rw [hL_split]
  linarith

/-- **Exact verification of Table 1 conservative margins at `K = 26` (`Ω = 27`) and minimality:**
checks all eight conservative admissibility margins for `(η, b, γ_B, γ_M, a_max, A, E_mom, G, A_0, K) =
(0.495, 0.498, 0.996, 0.996, 53/27000, 5.2, 5.75, 5.8, 7, 26)` and verifies `K = 25` fails
`η K > 2 G + γ_M` by `221 / 1000`. -/
theorem omega27_prop44_exponents_check :
    let η : ℚ := 495 / 1000
    let b : ℚ := 498 / 1000
    let γ_B : ℚ := 996 / 1000
    let γ_M : ℚ := 996 / 1000
    let a_max : ℚ := 53 / 27000
    let A : ℚ := 52 / 10
    let E_mom : ℚ := 575 / 100
    let G : ℚ := 58 / 10
    let A_0 : ℚ := 7
    b - (η + a_max) = 7 / 6750 ∧
    γ_B - (b + η + a_max) = 7 / 6750 ∧
    γ_M - (b + η + a_max) = 7 / 6750 ∧
    1 - (γ_B + a_max) = 11 / 5400 ∧
    E_mom - (A + η + a_max) = 179 / 3375 ∧
    G - E_mom = 1 / 20 ∧
    A_0 - (G + a_max) = 32347 / 27000 ∧
    η * 26 - (2 * G + γ_M) = 137 / 500 ∧
    η * 25 - (2 * G + γ_M) = -(221 / 1000) ∧
    (A - 5 - 2 * a_max) / 2 = 2647 / 27000 := by
  norm_num

#print axioms wInner_le_wNorm_mul_wNorm
#print axioms weighted_schur_inner_le
#print axioms weighted_schur_norm_le
#print axioms operator_chain_inner_le
#print axioms dirichlet_approximation
#print axioms dirichlet_minor_arc_denom_gt
#print axioms det_phase_tensor_factor
#print axioms tensor_det_kernel_norm_sq_le
#print axioms norm_eC_sub_one_ge
#print axioms geom_exp_sum_le
#print axioms sum_fejerCap_block_le
#print axioms sum_fejerCap_Icc_le
#print axioms det_phase_minor_arc_norm_sq_le
#print axioms nat_mul_theta_pow_le
#print axioms affine_line_unique_residue
#print axioms window_separation_lt_16_div_p
#print axioms ind_operator_sum_norm_le
#print axioms lattice_box_congruence_card_le
#print axioms prop44_return_moment_assembly
#print axioms omega27_prop44_exponents_check

end Goldbach.ReturnMomentOperatorBounds
