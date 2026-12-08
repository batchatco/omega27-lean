import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

/-!
The position vector in Proposition 4.2 is the indicator of the entire fiber
of marked states at a position. We expand its Gram moment as a sum indexed
by ordered pairs of successive states for arbitrary complex matrix entries.
-/

noncomputable section

open scoped BigOperators InnerProductSpace
open WithLp

namespace RootFiberWalk

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two entries at each index are the state after an operator edge and
the state after the following adjoint edge. -/
def traceWeight (A : Matrix ι ι ℂ) :
    (r : ℕ) → ι → ι → (Fin r → ι × ι) → ℂ
  | 0, i, j, _ => if i = j then 1 else 0
  | r + 1, i, j, path =>
      A i (path 0).1 * star (A (path 0).2 (path 0).1) *
        traceWeight A r (path 0).2 j (Fin.tail path)

theorem gramEntry_eq_walks (A : Matrix ι ι ℂ) (r : ℕ) (i j : ι) :
    ((A * A.conjTranspose) ^ r) i j = ∑ path, traceWeight A r i j path := by
  classical
  induction r generalizing i j with
  | zero => simp [traceWeight, Matrix.one_apply]
  | succ r ih =>
    let e := Fin.consEquiv (fun _ : Fin (r + 1) => ι × ι)
    have hstep (a : ι × ι) (rest : Fin r → ι × ι) :
        traceWeight A (r + 1) i j (e (a, rest)) =
        A i a.1 * star (A a.2 a.1) * traceWeight A r a.2 j rest := by
      have hzero : e (a, rest) 0 = a :=
        Fin.cons_zero (α := fun _ : Fin (r + 1) => ι × ι) a rest
      have htail : Fin.tail (e (a, rest)) = rest :=
        Fin.tail_cons (α := fun _ : Fin (r + 1) => ι × ι) a rest
      simp only [traceWeight, hzero, htail]
    rw [← e.sum_comp (traceWeight A (r + 1) i j), Fintype.sum_prod_type]
    simp only [hstep, ← Finset.mul_sum, ← ih]
    rw [Fintype.sum_prod_type, pow_succ', Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    exact Finset.sum_comm

/-- All lists at the root position, with coefficient one on each. -/
def rootVector (fiber : Finset ι) : EuclideanSpace ℂ ι :=
  ∑ s ∈ fiber, EuclideanSpace.single s (1 : ℂ)

omit [Fintype ι] in
theorem rootVector_apply (fiber : Finset ι) (i : ι) :
    rootVector fiber i = if i ∈ fiber then 1 else 0 := by
  classical
  simp [rootVector]

private theorem fiber_inner_matrix (fiber : Finset ι) (M : Matrix ι ι ℂ) :
    ⟪rootVector fiber, M.toEuclideanLin (rootVector fiber)⟫_ℂ =
      ∑ i ∈ fiber, ∑ j ∈ fiber, M i j := by
  simp only [rootVector, map_sum, sum_inner, inner_sum, EuclideanSpace.inner_single_left,
    map_one, one_mul]
  simp [Matrix.toLpLin_apply, PiLp.ofLp_single, Matrix.col_apply]
  exact Finset.sum_comm

/-- The same complex Gram pairing used in the spectral estimate, with one
copy of the constant state measure. The two endpoint lists are independent. -/
theorem weighted_fiber_moment_eq_walks (σ : ℝ) (fiber : Finset ι)
    (A : Matrix ι ι ℂ) (r : ℕ) :
    (σ : ℂ) * ⟪rootVector fiber,
      ((A.toEuclideanLin ∘ₗ A.toEuclideanLin.adjoint) ^ r) (rootVector fiber)⟫_ℂ =
    (σ : ℂ) * ∑ i ∈ fiber, ∑ j ∈ fiber, ∑ path, traceWeight A r i j path := by
  have hgram : ((A * A.conjTranspose) ^ r).toEuclideanLin =
      (A.toEuclideanLin ∘ₗ A.toEuclideanLin.adjoint) ^ r := by
    rw [Matrix.toLpLin_pow, Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [← hgram, fiber_inner_matrix]
  simp_rw [gramEntry_eq_walks]

/-- Averaging the two permutations of two endpoint lists gives moment two.
The sum of the two diagonal entries of the Gram matrix gives one. -/
theorem two_lists_at_one_position :
    let A : Matrix (Fin 2) (Fin 2) ℂ := fun _ _ => 1 / 2
    let u := rootVector (Finset.univ : Finset (Fin 2))
    ⟪u, (A.toEuclideanLin ∘ₗ A.toEuclideanLin.adjoint) u⟫_ℂ = 2 ∧
      (∑ i, (A * A.conjTranspose) i i) = 1 := by
  intro A u
  have hgram : (A * A.conjTranspose).toEuclideanLin =
      A.toEuclideanLin ∘ₗ A.toEuclideanLin.adjoint := by
    rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  dsimp only [u]
  rw [← hgram, fiber_inner_matrix]
  norm_num [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

#print axioms gramEntry_eq_walks
#print axioms rootVector_apply
#print axioms weighted_fiber_moment_eq_walks
#print axioms two_lists_at_one_position

end RootFiberWalk
