import RootFiberWalk
import RootToIntegral2R
import ReturnMomentHistoryIdentity
import ReturnMomentOperatorBounds

/-!
# Determinant-`N` Operator Walk Identities (`F_R(P)`, `M_R^{ref}`) and `hM_bd` for Proposition 4.4

Working on one active dyad `(d₀, Y)` at `K` punctured prime bands (specializing to `K = 26`,
`Ω(N - p) = 27`, `E_mom = 5.75, G = 5.8`), this file connects the concrete reflected operator
`Â = Π_N O_ref P_ℓ S T̂ S P_ℓ O_ref Π_N` (`paper/main.tex` lines 521–534) via
`RootFiberWalk.weighted_fiber_moment_eq_walks` to:

1. **Section 1 — Projective Lines `ℙ¹(𝔽_p)` & Marked States:**
   - Concrete model `ProjLine p := Option (ZMod p)` (exact cardinality `p + 1`), exact line map
     `projLineOf p z` and completion first-row line `rowLineOf p u c'`, proving
     `hitsLine p u c' z ↔ rowLineOf p u c' = projLineOf p z` and
     `(p : ℤ) ∣ det2 z z' ↔ projLineOf p z = projLineOf p z'`.
   - Concrete `DyadOperatorData K J` carrying bands `P_band`, band masses `V_band`, state measure
     `σ = ∏_i (V_i^N)^{-(J+1)}`, ordered prime lists `PrimeList` (distinct in each band),
     bandwise permutation projection `S_mat` (`S^2 = S = S^*`, weight `((J+1)!)^{-K}`),
     good-state projection `PiN_mat` (`Π_N S = S Π_N`), reflected position mask `Oref_mat`,
     line mask `Pline_mat`, raw kernel `T_hat_mat` (`paper/main.tex` `(eq:T-def)`–`(eq:KN-def)`),
     and full reflected operator `A_op = P_ℓ O_ref Π_N S T̂ S Π_N O_ref P_ℓ`.

2. **Section 2 — Closed-Walk Reduction of `RootFiberWalk.weighted_fiber_moment_eq_walks`:**
   - `weighted_fiber_moment_eq_closedWalks`: collapses the endpoint Kronecker delta in
     `RootFiberWalk.weighted_fiber_moment_eq_walks` for arbitrary `R : ℕ` into closed-position
     walks `γ : Fin (2 * R + 1) → ι` with independent endpoint lists `γ 0 ∈ fiber`,
     `γ (Fin.last (2 * R)) ∈ fiber`.

3. **Section 3 — Exact `F_R(P)` and `M_R^{ref}` Identities (`paper/main.tex` lines 614–615):**
   - `operator_FR_eq_walk_sum`: for arbitrary `R ≥ 1` and every primitive root `P = (u, v)`,
     `σ * ⟨u_{(1,0)}, (A_{1, ℓ(G_N(P))}^{(P, c'/u)} (A_{1, ℓ(G_N(P))}^{(P, c'/u)})^*)^R u_{(1,0)}⟩`
     equals the exact walk sum `F_R(P)` of `RootToIntegral2R.root_to_integral_2R_concrete`.
   - `operator_MR_ref_eq_walk_sum`: for arbitrary `R ≥ 1` and every `(s, t₀, r')`, averaging the
     same operator moment uniformly over `ℓ ∈ ∏_p ℙ¹(𝔽_p)` equals the exact integrand
     `M_R^{ref}(U s, V t₀, r')` of `RootToIntegral2R.root_to_integral_2R_concrete`, with `σ`
     and both `S` list-permutation weights included.

4. **Section 4 — Exact Memory-History Bridge & Deriving `hM_bd` at `K = 26`:**
   - `operator_MR_ref_eq_distinctMatrixElement`: equates this exact `M_R^{ref}` integrand directly
     to `(∏_p b'_p) * ∑_γ pureGeomWeight γ * globalDistinctMatrixElement ...` via
     `ReturnMomentHistory.reflectedReturnMoment_eq_distinctMatrixElement`, matching every
     `V_i^{-1}` entering-prime run factor and `η'_j = 1 - ρ^{c_j}`.
   - `derive_hM_bd_for_rootToIntegral2R`: derives `hM_bd` (`∀ p3 ∈ box3, |M_ref p3| ≤ C_M L^{-2 R * 5.75}`)
     for that exact integrand from `ReturnMomentOperatorBounds.prop44_return_moment_assembly` at
     `K = 26, E_mom = 5.75, G = 5.8`, explicitly exposing the remaining memory-tail (`E_mem`),
     high-rank (`M_high`), and low-rank (`M_low`) bounds.
   - `operator_discharge_hroot_le_omega27`: plugs `operator_FR_eq_walk_sum`,
     `operator_MR_ref_eq_walk_sum`, and `derive_hM_bd_for_rootToIntegral2R` directly into
     `RootToIntegral2R.root_to_integral_2R_concrete` and `discharge_hroot_le_omega27`, proving
     `hroot_le` for the actual operator root sum.
-/

noncomputable section

open scoped BigOperators InnerProductSpace
open Real MeasureTheory
open RootCountAndLineEquidist Lemma31AndCor32Concrete OneEdgeLineCount
open GoodStateAndLatticeBox Goldbach.ReflectedBlockConjugacy ConservativeMinorArcAssembly
open Proposition45OneEdge RootToIntegral2R RootFiberWalk
open Goldbach.ReturnMomentHistory

namespace ReflectedOperatorWalkMoment

/-!
## Section 1: Concrete `ℙ¹(𝔽_p)` Line Model and Determinant-`N` Marked-State Operator
-/

/-- Projective line `[z]_p ∈ ℙ¹(𝔽_p)` represented concretely as `Option (ZMod p)`:
`none` represents the vertical line `[1 : 0]` (`z₂ ≡ 0 mod p`), and `some (z₁ * z₂⁻¹)`
represents `[z₁ : z₂]` when `z₂ ≢ 0 mod p`. -/
def projLineOf (p : ℕ) (z : ℤ × ℤ) : Option (ZMod p) :=
  if (z.2 : ZMod p) = 0 then none else some ((z.1 : ZMod p) * (z.2 : ZMod p)⁻¹)

/-- Projective line `ℓ_p(u, c') ∈ ℙ¹(𝔽_p)` of the first row `(u, c')` of `G_N(u, v)`,
defined so that `rowLineOf p u c' = projLineOf p z ↔ u z₁ + c' z₂ ≡ 0 (mod p)`. -/
def rowLineOf (p u : ℕ) (c' : ℤ) : Option (ZMod p) :=
  if (u : ZMod p) = 0 then none else some (-(c' : ZMod p) * (u : ZMod p)⁻¹)

/-- Exact equivalence `hitsLine p u c' z ↔ rowLineOf p u c' = projLineOf p z` for any prime `p`,
nonzero row `(u, c') mod p`, and primitive vector `z`. -/
lemma hitsLine_iff_rowLineOf_eq_projLineOf {p u : ℕ} {c' : ℤ} {z : ℤ × ℤ}
    (hp : Nat.Prime p)
    (huc : (u : ZMod p) ≠ 0 ∨ (c' : ZMod p) ≠ 0)
    (hz : (z.1 : ZMod p) ≠ 0 ∨ (z.2 : ZMod p) ≠ 0) :
    hitsLine p u c' z ↔ rowLineOf p u c' = projLineOf p z := by
  letI : Fact p.Prime := ⟨hp⟩
  unfold hitsLine rowLineOf projLineOf
  by_cases hu : (u : ZMod p) = 0 <;> by_cases hz2 : (z.2 : ZMod p) = 0
  · simp [hu, hz2]
  · have hc : (c' : ZMod p) ≠ 0 := huc.resolve_left (not_not.mpr hu)
    simp only [hu, hz2, ↓reduceIte, zero_mul, zero_add, reduceCtorEq, iff_false]
    exact mul_ne_zero hc hz2
  · have hz1 : (z.1 : ZMod p) ≠ 0 := hz.resolve_right (not_not.mpr hz2)
    simp only [hu, hz2, ↓reduceIte, mul_zero, add_zero, reduceCtorEq, iff_false]
    exact mul_ne_zero hu hz1
  · simp only [hu, hz2, ↓reduceIte, Option.some.injEq]
    constructor
    · intro h
      have h1 : (u : ZMod p) * (z.1 : ZMod p) = -(c' : ZMod p) * (z.2 : ZMod p) := by
        linear_combination h
      calc
        -(c' : ZMod p) * (u : ZMod p)⁻¹
            = (-(c' : ZMod p) * (z.2 : ZMod p)) * (z.2 : ZMod p)⁻¹ * (u : ZMod p)⁻¹ := by
              rw [mul_assoc (-(c' : ZMod p)), mul_inv_cancel₀ hz2, mul_one]
        _ = ((u : ZMod p) * (z.1 : ZMod p)) * (z.2 : ZMod p)⁻¹ * (u : ZMod p)⁻¹ := by rw [← h1]
        _ = (z.1 : ZMod p) * (z.2 : ZMod p)⁻¹ * ((u : ZMod p) * (u : ZMod p)⁻¹) := by ring
        _ = (z.1 : ZMod p) * (z.2 : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ hu, mul_one]
    · intro h
      have hmul := congrArg (fun x : ZMod p => (u : ZMod p) * (z.2 : ZMod p) * x) h
      dsimp only at hmul
      have hL : (u : ZMod p) * (z.2 : ZMod p) * (-(c' : ZMod p) * (u : ZMod p)⁻¹) =
          -(c' : ZMod p) * (z.2 : ZMod p) := by
        calc
          (u : ZMod p) * (z.2 : ZMod p) * (-(c' : ZMod p) * (u : ZMod p)⁻¹)
              = -(c' : ZMod p) * (z.2 : ZMod p) * ((u : ZMod p) * (u : ZMod p)⁻¹) := by ring
          _ = -(c' : ZMod p) * (z.2 : ZMod p) := by rw [mul_inv_cancel₀ hu, mul_one]
      have hR : (u : ZMod p) * (z.2 : ZMod p) * ((z.1 : ZMod p) * (z.2 : ZMod p)⁻¹) =
          (u : ZMod p) * (z.1 : ZMod p) := by
        calc
          (u : ZMod p) * (z.2 : ZMod p) * ((z.1 : ZMod p) * (z.2 : ZMod p)⁻¹)
              = (u : ZMod p) * (z.1 : ZMod p) * ((z.2 : ZMod p) * (z.2 : ZMod p)⁻¹) := by ring
          _ = (u : ZMod p) * (z.1 : ZMod p) := by rw [mul_inv_cancel₀ hz2, mul_one]
      rw [hL, hR] at hmul
      linear_combination -hmul

/-- Exact equivalence `(p : ℤ) ∣ det2 z z' ↔ projLineOf p z = projLineOf p z'` for any prime `p`
and primitive integer vectors `z, z'`. -/
lemma dvd_det2_iff_projLineOf_eq {p : ℕ} {z z' : ℤ × ℤ}
    (hp : Nat.Prime p)
    (hz : (z.1 : ZMod p) ≠ 0 ∨ (z.2 : ZMod p) ≠ 0)
    (hz' : (z'.1 : ZMod p) ≠ 0 ∨ (z'.2 : ZMod p) ≠ 0) :
    (p : ℤ) ∣ det2 z z' ↔ projLineOf p z = projLineOf p z' := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold det2 projLineOf
  push_cast
  by_cases hz2 : (z.2 : ZMod p) = 0 <;> by_cases hz'2 : (z'.2 : ZMod p) = 0
  · simp [hz2, hz'2]
  · have hz1 : (z.1 : ZMod p) ≠ 0 := hz.resolve_right (not_not.mpr hz2)
    simp only [hz2, hz'2, ↓reduceIte, zero_mul, sub_zero, reduceCtorEq, iff_false]
    exact mul_ne_zero hz1 hz'2
  · have hz'1 : (z'.1 : ZMod p) ≠ 0 := hz'.resolve_right (not_not.mpr hz'2)
    simp only [hz2, hz'2, ↓reduceIte, mul_zero, zero_sub, neg_eq_zero, reduceCtorEq, iff_false]
    exact mul_ne_zero hz2 hz'1
  · simp only [hz2, hz'2, ↓reduceIte, Option.some.injEq]
    constructor
    · intro h
      have h1 : (z.1 : ZMod p) * (z'.2 : ZMod p) = (z.2 : ZMod p) * (z'.1 : ZMod p) := sub_eq_zero.mp h
      calc
        (z.1 : ZMod p) * (z.2 : ZMod p)⁻¹
            = ((z.1 : ZMod p) * (z'.2 : ZMod p)) * (z'.2 : ZMod p)⁻¹ * (z.2 : ZMod p)⁻¹ := by
              rw [mul_assoc (z.1 : ZMod p), mul_inv_cancel₀ hz'2, mul_one]
        _ = ((z.2 : ZMod p) * (z'.1 : ZMod p)) * (z'.2 : ZMod p)⁻¹ * (z.2 : ZMod p)⁻¹ := by rw [h1]
        _ = (z'.1 : ZMod p) * (z'.2 : ZMod p)⁻¹ * ((z.2 : ZMod p) * (z.2 : ZMod p)⁻¹) := by ring
        _ = (z'.1 : ZMod p) * (z'.2 : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ hz2, mul_one]
    · intro h
      have hmul := congrArg (fun x : ZMod p => (z.2 : ZMod p) * (z'.2 : ZMod p) * x) h
      dsimp only at hmul
      have hL : (z.2 : ZMod p) * (z'.2 : ZMod p) * ((z.1 : ZMod p) * (z.2 : ZMod p)⁻¹) =
          (z.1 : ZMod p) * (z'.2 : ZMod p) := by
        calc
          (z.2 : ZMod p) * (z'.2 : ZMod p) * ((z.1 : ZMod p) * (z.2 : ZMod p)⁻¹)
              = (z.1 : ZMod p) * (z'.2 : ZMod p) * ((z.2 : ZMod p) * (z.2 : ZMod p)⁻¹) := by ring
          _ = (z.1 : ZMod p) * (z'.2 : ZMod p) := by rw [mul_inv_cancel₀ hz2, mul_one]
      have hR : (z.2 : ZMod p) * (z'.2 : ZMod p) * ((z'.1 : ZMod p) * (z'.2 : ZMod p)⁻¹) =
          (z.2 : ZMod p) * (z'.1 : ZMod p) := by
        calc
          (z.2 : ZMod p) * (z'.2 : ZMod p) * ((z'.1 : ZMod p) * (z'.2 : ZMod p)⁻¹)
              = (z.2 : ZMod p) * (z'.1 : ZMod p) * ((z'.2 : ZMod p) * (z'.2 : ZMod p)⁻¹) := by ring
          _ = (z.2 : ZMod p) * (z'.1 : ZMod p) := by rw [mul_inv_cancel₀ hz'2, mul_one]
      rw [hL, hR] at hmul
      exact sub_eq_zero.mpr hmul

/-- Exact vertex multiplicity `c_j` for a `2R`-step walk (`paper/main.tex` line 771):
`c_0 = c_{2R} = 1/2`, `c_j = 1` for `0 < j < 2R` (and `0` when `R = 0`). -/
def vertexMult (R : ℕ) (j : Fin (2 * R + 1)) : ℝ :=
  (if 0 < j.1 then (1 / 2 : ℝ) else 0) + (if j.1 < 2 * R then (1 / 2 : ℝ) else 0)

lemma vertexMult_nonneg (R : ℕ) (j : Fin (2 * R + 1)) : 0 ≤ vertexMult R j := by
  unfold vertexMult; split_ifs <;> norm_num

lemma vertexMult_values {R : ℕ} (hR : 1 ≤ R) (j : Fin (2 * R + 1)) :
    (j.1 = 0 → vertexMult R j = 1 / 2) ∧
    (j.1 = 2 * R → vertexMult R j = 1 / 2) ∧
    (0 < j.1 ∧ j.1 < 2 * R → vertexMult R j = 1) := by
  unfold vertexMult
  refine ⟨fun h => ?_, fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rw [h, if_neg (lt_irrefl 0), if_pos (by omega), zero_add]
  · rw [h, if_pos (by omega), if_neg (lt_irrefl (2 * R)), add_zero]
  · rw [if_pos h1, if_pos h2]; norm_num

/-- Exact sum-of-half-endpoints identity across `R` forward/adjoint pairs (`2R` edges):
`∑_{m=0}^{R-1} ((f(2m) + f(2m+1))/2 + (f(2m+2) + f(2m+1))/2) = ∑_{j=0}^{2R} vertexMult R j * f j`. -/
lemma sum_edge_half_eq_vertexMult :
    ∀ (R : ℕ) (f : Fin (2 * R + 1) → ℝ),
      ∑ m : Fin R,
          ((f ⟨2 * m.1, by omega⟩ + f ⟨2 * m.1 + 1, by omega⟩) / 2 +
           (f ⟨2 * m.1 + 2, by omega⟩ + f ⟨2 * m.1 + 1, by omega⟩) / 2) =
        ∑ j : Fin (2 * R + 1), vertexMult R j * f j := by
  intro R
  induction R with
  | zero =>
    intro f
    simp [vertexMult]
  | succ R ih =>
    intro f
    let f' : Fin (2 * R + 1) → ℝ := fun j => f ⟨j.1, by omega⟩
    rw [Fin.sum_univ_castSucc]
    have hprev :
        ∑ m : Fin R,
            ((f ⟨2 * m.1, by omega⟩ + f ⟨2 * m.1 + 1, by omega⟩) / 2 +
             (f ⟨2 * m.1 + 2, by omega⟩ + f ⟨2 * m.1 + 1, by omega⟩) / 2) =
          ∑ j : Fin (2 * R + 1), vertexMult R j * f' j := ih f'
    have hcast :
        ∑ m : Fin R,
            ((f ⟨2 * (m.castSucc : Fin (R + 1)).1, by omega⟩ +
              f ⟨2 * (m.castSucc : Fin (R + 1)).1 + 1, by omega⟩) / 2 +
             (f ⟨2 * (m.castSucc : Fin (R + 1)).1 + 2, by omega⟩ +
              f ⟨2 * (m.castSucc : Fin (R + 1)).1 + 1, by omega⟩) / 2) =
          ∑ j : Fin (2 * R + 1), vertexMult R j * f' j := by
      simpa using hprev
    rw [hcast]
    -- Cast `Fin (2 * (R + 1) + 1)` to `Fin (2 * R + 3)` so `Fin.sum_univ_castSucc` peels three terms cleanly!
    have hL_split :
        ∑ j : Fin (2 * R + 1), vertexMult R j * f' j =
          (∑ j : Fin (2 * R), vertexMult R ⟨j.1, by omega⟩ * f ⟨j.1, by omega⟩) +
          vertexMult R (Fin.last (2 * R)) * f ⟨2 * R, by omega⟩ := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hR_split :
        ∑ j : Fin (2 * (R + 1) + 1), vertexMult (R + 1) j * f j =
          (∑ j : Fin (2 * R), vertexMult (R + 1) ⟨j.1, by omega⟩ * f ⟨j.1, by omega⟩) +
          vertexMult (R + 1) ⟨2 * R, by omega⟩ * f ⟨2 * R, by omega⟩ +
          vertexMult (R + 1) ⟨2 * R + 1, by omega⟩ * f ⟨2 * R + 1, by omega⟩ +
          vertexMult (R + 1) ⟨2 * R + 2, by omega⟩ * f ⟨2 * R + 2, by omega⟩ := by
      let e : Fin (2 * R + 3) ≃ Fin (2 * (R + 1) + 1) := finCongr (by omega)
      rw [← Fintype.sum_equiv e (fun j : Fin (2 * R + 3) => vertexMult (R + 1) (e j) * f (e j))
        (fun j : Fin (2 * (R + 1) + 1) => vertexMult (R + 1) j * f j) (fun _ => rfl)]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    rw [hL_split, hR_split]
    have hfront :
        ∑ j : Fin (2 * R), vertexMult R ⟨j.1, by omega⟩ * f ⟨j.1, by omega⟩ =
          ∑ j : Fin (2 * R), vertexMult (R + 1) ⟨j.1, by omega⟩ * f ⟨j.1, by omega⟩ := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hk1 : j.1 < 2 * R := j.2
      have hk2 : j.1 < 2 * (R + 1) := by omega
      simp only [vertexMult, hk1, hk2, ↓reduceIte]
    rw [hfront]
    have hlast_R : vertexMult R (Fin.last (2 * R)) + 1 / 2 =
        vertexMult (R + 1) ⟨2 * R, by omega⟩ := by
      unfold vertexMult
      simp only [Fin.val_last]
      by_cases hR0 : 0 < 2 * R
      · rw [if_pos hR0, if_neg (lt_irrefl _), if_pos hR0, if_pos (by omega)]; norm_num
      · have hR0' : R = 0 := by omega
        subst hR0'; norm_num
    have h2R1 : vertexMult (R + 1) ⟨2 * R + 1, by omega⟩ = 1 := by
      unfold vertexMult; rw [if_pos (by dsimp; omega), if_pos (by dsimp; omega)]; norm_num
    have h2R2 : vertexMult (R + 1) ⟨2 * R + 2, by omega⟩ = 1 / 2 := by
      unfold vertexMult; rw [if_pos (by dsimp; omega), if_neg (by dsimp; omega), add_zero]
    have hml : (Fin.last R : Fin (R + 1)).1 = R := rfl
    simp only [hml]
    rw [← hlast_R, h2R1, h2R2]
    ring

/-- **Active-dyad operator data (`paper/main.tex` lines 521–534 & 612–616):**
packages one active dyad `(d₀, Y)` with `K` pairwise-disjoint punctured prime bands `P_band i`,
band masses `V_band i`, relative primitive box `Z_box` (containing `(1, 0)` with unimodular
complements `w_comp`), cutoffs `ψ₀, ψ₁`, real signed arc kernel `K_arc`, and permutation-invariant
LWW `(4.26)–(4.27)` good-state data `gd_at`. -/
structure DyadOperatorData (K J : ℕ) where
  N : ℕ
  hN_pos : 1 ≤ N
  U : ℝ
  V : ℝ
  d₀ : ℝ
  Y : ℝ
  ρ : ℝ
  hU_pos : 0 < U
  hV_pos : 0 < V
  hd₀_pos : 0 < d₀
  hY_pos : 0 < Y
  hρ0 : 0 < ρ
  hρ1 : ρ ≤ 1
  P_band : Fin K → Finset ℕ
  hP_prime : ∀ i, ∀ p ∈ P_band i, Nat.Prime p
  hP_copN : ∀ i, ∀ p ∈ P_band i, Nat.Coprime p N
  hP_disj : Pairwise (fun i₁ i₂ => Disjoint (P_band i₁) (P_band i₂))
  V_band : Fin K → ℝ
  hV_band_pos : ∀ i, 0 < V_band i
  Z_box : Finset (ℤ × ℤ)
  hZ_root : (1, 0) ∈ Z_box
  hZ_prim : ∀ z ∈ Z_box, Int.gcd z.1 z.2 = 1
  w_comp : ℤ × ℤ → ℤ × ℤ
  hw_det : ∀ z ∈ Z_box, det2 z (w_comp z) = 1
  ψ₀ : ℝ → ℝ
  ψ₁ : ℝ → ℝ
  K_arc : ℤ → ℝ
  gd_at : Finset ℕ → GoodStateData K

namespace DyadOperatorData

variable {K J : ℕ} (D : DyadOperatorData K J)

/-- Union of all `K` punctured prime bands `⋃_i P_i^N`. -/
def P_all : Finset ℕ := Finset.univ.biUnion D.P_band

lemma mem_P_all_prime {p : ℕ} (hp : p ∈ D.P_all) : Nat.Prime p := by
  rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
  exact D.hP_prime i p hpi

lemma mem_P_all_copN {p : ℕ} (hp : p ∈ D.P_all) : Nat.Coprime p D.N := by
  rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
  exact D.hP_copN i p hpi

/-- Subtype of band primes `p ∈ ⋃_i P_i^N`. -/
abbrev PrimeElt := {p : ℕ // p ∈ D.P_all}

instance instPrimeEltFactPrime (p : D.PrimeElt) : Fact p.1.Prime :=
  ⟨D.mem_P_all_prime p.2⟩

instance instPrimeEltNeZero (p : D.PrimeElt) : NeZero p.1 :=
  ⟨(D.mem_P_all_prime p.2).ne_zero⟩

/-- Unique band index `i : Fin K` of a prime `p ∈ ⋃_i P_i^N`. -/
def bandOf (p : D.PrimeElt) : Fin K :=
  Classical.choose (Finset.mem_biUnion.mp p.2)

lemma mem_bandOf (p : D.PrimeElt) : p.1 ∈ D.P_band (D.bandOf p) :=
  (Classical.choose_spec (Finset.mem_biUnion.mp p.2)).2

lemma bandOf_eq_of_mem {p : D.PrimeElt} {i : Fin K} (hi : p.1 ∈ D.P_band i) :
    D.bandOf p = i := by
  by_contra hne
  exact Finset.disjoint_left.mp (D.hP_disj hne) (D.mem_bandOf p) hi

/-- Product space of projective lines `∏_{p ∈ ⋃_i P_i^N} ℙ¹(𝔽_p)`. -/
abbrev LineTuple := ∀ p : D.PrimeElt, Option (ZMod p.1)

/-- Ordered `(J + 1)`-tuples of distinct primes in each band `P_i^N` (`paper/main.tex` line 521). -/
abbrev PrimeList :=
  {p : ∀ i : Fin K, Fin (J + 1) → {q : ℕ // q ∈ D.P_band i} // ∀ i, Function.Injective (p i)}

/-- Unordered `Finset ℕ` of all `K(J + 1)` primes in an ordered list `p`. -/
def primesOf (p : D.PrimeList) : Finset ℕ :=
  Finset.univ.biUnion (fun i : Fin K => Finset.univ.image (fun j : Fin (J + 1) => (p.1 i j).1))

lemma primesOf_subset (p : D.PrimeList) : D.primesOf p ⊆ D.P_all := by
  intro q hq
  rcases Finset.mem_biUnion.mp hq with ⟨i, _, hqi⟩
  rcases Finset.mem_image.mp hqi with ⟨j, _, rfl⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (p.1 i j).2⟩

lemma primesOf_card (p : D.PrimeList) : (D.primesOf p).card = K * (J + 1) := by
  unfold primesOf
  rw [Finset.card_biUnion]
  · have hband : ∀ i : Fin K, (Finset.univ.image (fun j : Fin (J + 1) => (p.1 i j).1)).card = J + 1 := by
      intro i
      rw [Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ heq
        exact p.2 i (Subtype.ext heq)
    simp [hband]
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_image.mp hq1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨j₂, _, h2⟩
    exact Finset.disjoint_left.mp (D.hP_disj hne) (p.1 i₁ j₁).2 (h2 ▸ (p.1 i₂ j₂).2)

/-- Bandwise permutation group `(S_{J+1})^K`. -/
abbrev PermK (K J : ℕ) := Fin K → Equiv.Perm (Fin (J + 1))

/-- Action of a bandwise permutation `σp ∈ (S_{J+1})^K` on an ordered prime list `p`. -/
def permAct (σp : PermK K J) (p : D.PrimeList) : D.PrimeList :=
  ⟨fun i j => p.1 i (σp i j), fun i => (p.2 i).comp (σp i).injective⟩

lemma primesOf_permAct (σp : PermK K J) (p : D.PrimeList) :
    D.primesOf (D.permAct σp p) = D.primesOf p := by
  ext q
  simp only [primesOf, permAct, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, j, h⟩; exact ⟨i, σp i j, h⟩
  · rintro ⟨i, j, h⟩; exact ⟨i, (σp i).symm j, by simpa using h⟩

lemma permAct_injective (p : D.PrimeList) : Function.Injective (fun σp : PermK K J => D.permAct σp p) := by
  intro σ₁ σ₂ h
  funext i
  refine Equiv.ext (fun j => ?_)
  have h1 := congrArg (fun x : D.PrimeList => x.1 i j) h
  exact p.2 i h1

lemma same_primesOf_iff_exists_perm (p q : D.PrimeList) :
    D.primesOf p = D.primesOf q ↔ ∃ σp : PermK K J, D.permAct σp p = q := by
  constructor
  · intro heq
    have hband : ∀ i : Fin K, ∀ j : Fin (J + 1), ∃ j' : Fin (J + 1), p.1 i j' = q.1 i j := by
      intro i j
      have hmem : (q.1 i j).1 ∈ D.primesOf p := by
        rw [heq]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
      rcases Finset.mem_biUnion.mp hmem with ⟨i', _, hmem'⟩
      rcases Finset.mem_image.mp hmem' with ⟨j', _, hj'⟩
      have hii' : i' = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (D.hP_disj hne) (p.1 i' j').2 (hj'.symm ▸ (q.1 i j).2)
      subst hii'
      exact ⟨j', Subtype.ext hj'⟩
    let f : Fin K → Fin (J + 1) → Fin (J + 1) := fun i j => Classical.choose (hband i j)
    have hf_spec : ∀ i j, p.1 i (f i j) = q.1 i j := fun i j => Classical.choose_spec (hband i j)
    have hf_inj : ∀ i, Function.Injective (f i) := by
      intro i j₁ j₂ h12
      apply q.2 i
      rw [← hf_spec i j₁, ← hf_spec i j₂, h12]
    let σp : PermK K J := fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (hf_inj i))
    refine ⟨σp, Subtype.ext ?_⟩
    funext i j
    exact hf_spec i j
  · rintro ⟨σp, rfl⟩
    exact (D.primesOf_permAct σp p).symm

/-- Relative marked state `(z, p)` with `z ∈ Z_box` and ordered prime list `p`. -/
abbrev State := {z : ℤ × ℤ // z ∈ D.Z_box} × D.PrimeList

/-- Root fiber: all ordered prime lists at the root position `z = (1, 0)`. -/
def rootFiber : Finset D.State :=
  Finset.univ.filter (fun s : D.State => s.1.1 = (1, 0))

/-- Constant state measure `σ = ∏_{i=1}^K (V_i^N)^{-(J + 1)}` (`paper/main.tex` line 521). -/
def σ : ℝ := ∏ i : Fin K, (D.V_band i)⁻¹ ^ (J + 1)

lemma σ_pos : 0 < D.σ :=
  Finset.prod_pos (fun i _ => pow_pos (inv_pos.mpr (D.hV_band_pos i)) (J + 1))

/-- List-permutation averaging projection `S` on `State` (`paper/main.tex` line 533):
`S_{(z, p), (z', p')} = ((J + 1)!)^{-K}` iff `z = z'` and `primesOf p = primesOf p'`. -/
def S_mat : Matrix D.State D.State ℂ :=
  fun s t =>
    if s.1 = t.1 ∧ D.primesOf s.2 = D.primesOf t.2 then
      ((((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℝ)) : ℂ)
    else 0

lemma S_mat_conjTranspose : D.S_mat.conjTranspose = D.S_mat := by
  ext s t
  simp only [Matrix.conjTranspose_apply, S_mat]
  by_cases h : s.1 = t.1 ∧ D.primesOf s.2 = D.primesOf t.2
  · have h' : t.1 = s.1 ∧ D.primesOf t.2 = D.primesOf s.2 := ⟨h.1.symm, h.2.symm⟩
    rw [if_pos h', if_pos h, RCLike.star_def, Complex.conj_ofReal]
  · have h' : ¬ (t.1 = s.1 ∧ D.primesOf t.2 = D.primesOf s.2) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
    rw [if_neg h', if_neg h, star_zero]

lemma card_same_primesOf (p : D.PrimeList) :
    ((Finset.univ : Finset D.PrimeList).filter (fun q => D.primesOf p = D.primesOf q)).card =
      ((J + 1).factorial) ^ K := by
  have heq : (Finset.univ : Finset D.PrimeList).filter (fun q => D.primesOf p = D.primesOf q) =
      (Finset.univ : Finset (PermK K J)).image (fun σp => D.permAct σp p) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact D.same_primesOf_iff_exists_perm p q
  rw [heq, Finset.card_image_of_injective _ (D.permAct_injective p), Finset.card_univ,
    Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

lemma S_mat_mul_self : D.S_mat * D.S_mat = D.S_mat := by
  ext s t
  rw [Matrix.mul_apply]
  by_cases hst : s.1 = t.1 ∧ D.primesOf s.2 = D.primesOf t.2
  · rw [S_mat, if_pos hst]
    have hsum' : ∑ u : D.State, D.S_mat s u * D.S_mat u t =
        (((((J + 1).factorial) ^ K : ℕ) : ℂ)) *
          ((((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℝ) : ℂ) *
           (((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℝ) : ℂ)) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s.1]
      · calc
          ∑ q : D.PrimeList, D.S_mat s (s.1, q) * D.S_mat (s.1, q) t
              = ∑ q ∈ (Finset.univ : Finset D.PrimeList).filter (fun q => D.primesOf s.2 = D.primesOf q),
                  D.S_mat s (s.1, q) * D.S_mat (s.1, q) t := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl (fun q _ => ?_)
                by_cases hsq : D.primesOf s.2 = D.primesOf q
                · rw [if_pos hsq]
                · rw [if_neg hsq]; simp [S_mat, hsq]
          _ = ∑ _q ∈ (Finset.univ : Finset D.PrimeList).filter (fun q => D.primesOf s.2 = D.primesOf q),
                ((((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℝ) : ℂ) *
                 (((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℝ) : ℂ)) := by
                refine Finset.sum_congr rfl (fun q hq => ?_)
                have hsq : D.primesOf s.2 = D.primesOf q := (Finset.mem_filter.mp hq).2
                have hqt : D.primesOf q = D.primesOf t.2 := hsq.symm.trans hst.2
                simp [S_mat, hsq, hst.1, hqt]
          _ = _ := by rw [Finset.sum_const, D.card_same_primesOf s.2, nsmul_eq_mul]
      · intro z _ hz
        refine Finset.sum_eq_zero (fun q _ => ?_)
        simp [S_mat, Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ s.1) h
    rw [hsum']
    have hfac_ne : (((J + 1).factorial : ℂ) ^ K) ≠ 0 := by
      exact pow_ne_zero K (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    push_cast
    field_simp [hfac_ne]
  · rw [S_mat, if_neg hst]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    by_cases h1 : s.1 = u.1 ∧ D.primesOf s.2 = D.primesOf u.2
    · have h2 : ¬ (u.1 = t.1 ∧ D.primesOf u.2 = D.primesOf t.2) :=
        fun ⟨a, b⟩ => hst ⟨h1.1.trans a, h1.2.trans b⟩
      simp [S_mat, h2]
    · simp [S_mat, h1]

/-- Exact permutation-averaging formula for `S * M * S`. -/
lemma S_mat_mul_mul_S_mat (M : Matrix D.State D.State ℂ) (s t : D.State) :
    (D.S_mat * M * D.S_mat) s t =
      ((((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2 : ℝ)) : ℂ) *
        ∑ σ₁ : PermK K J, ∑ σ₂ : PermK K J,
          M (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2) := by
  rw [Matrix.mul_apply]
  have h1 : ∀ u : D.State,
      (D.S_mat * M) s u =
        ((((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℝ)) : ℂ) *
          ∑ σ₁ : PermK K J, M (s.1, D.permAct σ₁ s.2) u := by
    intro u
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single s.1]
    · have hfilt : (Finset.univ : Finset D.PrimeList).filter (fun q => D.primesOf s.2 = D.primesOf q) =
          (Finset.univ : Finset (PermK K J)).image (fun σp => D.permAct σp s.2) := by
        ext q; simp [D.same_primesOf_iff_exists_perm]
      calc
        ∑ q : D.PrimeList, D.S_mat s (s.1, q) * M (s.1, q) u
            = ∑ q ∈ (Finset.univ : Finset D.PrimeList).filter (fun q => D.primesOf s.2 = D.primesOf q),
                ((((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℝ)) : ℂ) * M (s.1, q) u := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun q _ => ?_)
              by_cases hq : D.primesOf s.2 = D.primesOf q
              · simp [S_mat, hq]
              · simp [S_mat, hq]
        _ = ((((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℝ)) : ℂ) *
              ∑ q ∈ (Finset.univ : Finset (PermK K J)).image (fun σp => D.permAct σp s.2),
                M (s.1, q) u := by rw [← Finset.mul_sum, hfilt]
        _ = _ := by rw [Finset.sum_image (fun σ₁ _ σ₂ _ h => D.permAct_injective s.2 h)]
    · intro z _ hz
      refine Finset.sum_eq_zero (fun q _ => ?_); simp [S_mat, Ne.symm hz]
    · intro h; exact absurd (Finset.mem_univ s.1) h
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t.1]
  · have hfilt : (Finset.univ : Finset D.PrimeList).filter (fun q => D.primesOf q = D.primesOf t.2) =
        (Finset.univ : Finset (PermK K J)).image (fun σp => D.permAct σp t.2) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [eq_comm]; exact D.same_primesOf_iff_exists_perm t.2 q
    calc
      ∑ q : D.PrimeList, (D.S_mat * M) s (t.1, q) * D.S_mat (t.1, q) t
          = ∑ q ∈ (Finset.univ : Finset D.PrimeList).filter (fun q => D.primesOf q = D.primesOf t.2),
              (D.S_mat * M) s (t.1, q) * ((((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℝ)) : ℂ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun q _ => ?_)
            by_cases hq : D.primesOf q = D.primesOf t.2
            · simp [S_mat, hq]
            · simp [S_mat, hq]
      _ = ∑ q ∈ (Finset.univ : Finset (PermK K J)).image (fun σp => D.permAct σp t.2),
            ((((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℝ)) : ℂ) *
              (∑ σ₁ : PermK K J, M (s.1, D.permAct σ₁ s.2) (t.1, q)) *
              ((((((J + 1).factorial : ℝ) ^ K)⁻¹ : ℝ)) : ℂ) := by
            rw [hfilt]; refine Finset.sum_congr rfl (fun q _ => by rw [h1 (t.1, q)])
      _ = ∑ σ₂ : PermK K J,
            ((((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2 : ℝ)) : ℂ) *
              ∑ σ₁ : PermK K J, M (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2) := by
            rw [Finset.sum_image (fun σ₁ _ σ₂ _ h => D.permAct_injective t.2 h)]
            refine Finset.sum_congr rfl (fun σ₂ _ => ?_)
            push_cast; ring
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  · intro z _ hz
    refine Finset.sum_eq_zero (fun q _ => ?_); simp [S_mat, hz]
  · intro h; exact absurd (Finset.mem_univ t.1) h

/-- Diagonal projection matrix on `State` from a predicate `P : D.State → Prop`. -/
def diagProj (P : D.State → Prop) [DecidablePred P] : Matrix D.State D.State ℂ :=
  fun s t => if s = t ∧ P s then 1 else 0

/-- Good-state predicate `Π_N` at `(z, p)` and `r'` (`paper/main.tex` line 533). -/
def goodStateOK (r' : ℝ) (s : D.State) : Prop :=
  Int.fract (tau'_ratio s.1.1 (D.w_comp s.1.1) r') ∉ (D.gd_at (D.primesOf s.2)).badSet

/-- Line-incidence predicate `P_ℓ` at `(z, p)` (`∀ p ∈ primesOf s.2, ℓ p = [z]_p`). -/
def lineOK (ℓ : D.LineTuple) (s : D.State) : Prop :=
  ∀ p : D.PrimeElt, p.1 ∈ D.primesOf s.2 → ℓ p = projLineOf p.1 s.1.1

/-- Combined vertex admissibility at `p3 = (s, t₀, r')` and line tuple `ℓ`:
reflected position cutoff `O_ref`, good-state test `Π_N`, and line incidence `P_ℓ`. -/
def stateOK (p3 : ℝ × ℝ × ℝ) (ℓ : D.LineTuple) (s : D.State) : Prop :=
  refPositionOK (D.N : ℝ) D.U D.V s.1.1 p3 ∧ D.goodStateOK p3.2.2 s ∧ D.lineOK ℓ s

/-- Good-state projection matrix `Π_N` (`paper/main.tex` line 533). -/
def PiN_mat (r' : ℝ) : Matrix D.State D.State ℂ := by
  classical
  exact D.diagProj (D.goodStateOK r')

/-- Reflected position mask `O_ref` (`paper/main.tex` line 612). -/
def Oref_mat (p3 : ℝ × ℝ × ℝ) : Matrix D.State D.State ℂ := by
  classical
  exact D.diagProj (fun s => refPositionOK (D.N : ℝ) D.U D.V s.1.1 p3)

/-- Line-incidence projection `P_ℓ` onto states with `ℓ_p = [z]_p` for all listed `p`. -/
def Pline_mat (ℓ : D.LineTuple) : Matrix D.State D.State ℂ := by
  classical
  exact D.diagProj (D.lineOK ℓ)

lemma diagProj_comm_S_mat (P : D.State → Prop) [DecidablePred P]
    (hinv : ∀ s t : D.State, s.1 = t.1 → D.primesOf s.2 = D.primesOf t.2 → (P s ↔ P t)) :
    D.diagProj P * D.S_mat = D.S_mat * D.diagProj P := by
  ext s t
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single s, Finset.sum_eq_single t]
  · simp only [diagProj, S_mat, true_and]
    by_cases hst : s.1 = t.1 ∧ D.primesOf s.2 = D.primesOf t.2
    · rw [if_pos hst]
      by_cases hPt : P t
      · have hPs := (hinv s t hst.1 hst.2).mpr hPt; simp [hPs, hPt]
      · have hPs := mt (hinv s t hst.1 hst.2).mp hPt; simp [hPs, hPt]
    · simp [hst]
  · intro u _ hut; simp [diagProj, hut]
  · intro h; exact absurd (Finset.mem_univ t) h
  · intro u _ hus; simp [diagProj, Ne.symm hus]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- Exact commutation `Π_N S = S Π_N` (`paper/main.tex` line 533). -/
lemma PiN_mat_comm_S_mat (r' : ℝ) : D.PiN_mat r' * D.S_mat = D.S_mat * D.PiN_mat r' := by
  classical
  exact D.diagProj_comm_S_mat (D.goodStateOK r') (fun s t h1 h2 => by simp [goodStateOK, h1, h2])

/-- Edge compatibility of ordered prime lists (`paper/main.tex` lines 526–528):
the first `J` entries agree in every band and the `(J+1)`-st entry is replaced by a fresh prime. -/
def EdgeCompat (p q : D.PrimeList) : Prop :=
  ∀ i : Fin K,
    (∀ j : Fin J, p.1 i j.castSucc = q.1 i j.castSucc) ∧
    q.1 i (Fin.last J) ≠ p.1 i (Fin.last J)

/-- Shared divisor `D = ∏_{i=1}^K ∏_{j=1}^J p_{i, j}` (`paper/main.tex` line 528). -/
def D_of_list (p : D.PrimeList) : ℕ :=
  ∏ i : Fin K, ∏ j : Fin J, (p.1 i j.castSucc).1

/-- Departing product `b = ∏_{i=1}^K p_{i, J+1}` (`paper/main.tex` line 528). -/
def b_of_list (p : D.PrimeList) : ℕ :=
  ∏ i : Fin K, (p.1 i (Fin.last J)).1

/-- Entering product `a = ∏_{i=1}^K p'_i` (`paper/main.tex` line 528). -/
def a_of_list (q : D.PrimeList) : ℕ :=
  ∏ i : Fin K, (q.1 i (Fin.last J)).1

/-- Punctured-band prime count `ω_ℓ(z) = #{p ∈ ⋃_i P_i^N : ℓ_p = [z]_p}` (`paper/main.tex` line 523). -/
def omegaAt (ℓ : D.LineTuple) (z : ℤ × ℤ) : ℕ :=
  ((Finset.univ : Finset D.PrimeElt).filter (fun p => ℓ p = projLineOf p.1 z)).card

/-- Pure geometric edge kernel without `∏_i (V_i^N)^{-1}` and without damping (`paper/main.tex` lines 525–531). -/
def pureGeomKernel (s t : D.State) : ℝ := by
  classical
  let Dval := D.D_of_list s.2
  let bval := D.b_of_list s.2
  let aval := D.a_of_list t.2
  let detv := det2 s.1.1 t.1.1
  let t' := detv / (Dval : ℤ)
  exact if D.EdgeCompat s.2 t.2 ∧ (Dval : ℤ) ∣ detv ∧
      D.d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * D.d₀ then
    (D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
      D.ψ₁ ((t' : ℝ) / D.Y) * D.K_arc (t' - (bval : ℤ) + (aval : ℤ))
  else 0

/-- Full undamped edge kernel `(∏_i (V_i^N)^{-1}) * pureGeomKernel s t`. -/
def geomKernel (s t : D.State) : ℝ :=
  (∏ i : Fin K, (D.V_band i)⁻¹) * D.pureGeomKernel s t

/-- Permutation-averaged geometric kernel (from both `S` factors in `S T̂ S`). -/
def symPureGeomKernel (s t : D.State) : ℝ :=
  ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
    ∑ σ₁ : PermK K J, ∑ σ₂ : PermK K J,
      D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)

/-- Permutation-averaged undamped kernel `(∏_i (V_i^N)^{-1}) * symPureGeomKernel s t`. -/
def symGeomKernel (s t : D.State) : ℝ :=
  (∏ i : Fin K, (D.V_band i)⁻¹) * D.symPureGeomKernel s t

/-- Edge damping factor `ρ^{(ω_ℓ(z₁) + ω_ℓ(z₂) - 2 K (J + 1)) / 2}` (`paper/main.tex` line 531). -/
def dampFactor (ℓ : D.LineTuple) (z₁ z₂ : ℤ × ℤ) : ℝ :=
  D.ρ ^ ((((D.omegaAt ℓ z₁ : ℝ) + (D.omegaAt ℓ z₂ : ℝ) - 2 * (K : ℝ) * ((J + 1 : ℕ) : ℝ)) / 2))

/-- Raw block operator `T̂` (`paper/main.tex` `(eq:T-def)`–`(eq:KN-def)`, lines 524–531). -/
def T_hat_mat (ℓ : D.LineTuple) : Matrix D.State D.State ℂ :=
  fun s t => ((D.geomKernel s t * D.dampFactor ℓ s.1.1 t.1.1 : ℝ) : ℂ)

/-- **The concrete reflected operator `A_{1, ℓ}^{(u, v, r')}` (`paper/main.tex` lines 533 & 612):**
`A_op p3 ℓ = P_ℓ O_ref Π_N S T̂ S Π_N O_ref P_ℓ` on `State`. -/
def A_op (p3 : ℝ × ℝ × ℝ) (ℓ : D.LineTuple) : Matrix D.State D.State ℂ :=
  D.Pline_mat ℓ * D.Oref_mat p3 * D.PiN_mat p3.2.2 * D.S_mat *
    D.T_hat_mat ℓ * D.S_mat * D.PiN_mat p3.2.2 * D.Oref_mat p3 * D.Pline_mat ℓ

/-- Exact matrix-entry formula for `A_op p3 ℓ`, factoring out `stateOK` and the `S`-averaged
geometric kernel from the damping factor. -/
theorem A_op_apply (p3 : ℝ × ℝ × ℝ) (ℓ : D.LineTuple) (s t : D.State) :
    D.A_op p3 ℓ s t =
      by
        classical
        exact if D.stateOK p3 ℓ s ∧ D.stateOK p3 ℓ t then
          ((D.symGeomKernel s t * D.dampFactor ℓ s.1.1 t.1.1 : ℝ) : ℂ)
        else 0 := by
  classical
  -- Helper: multiplying on the left or right by a diagonal projection multiplies entry `(s, t)` by its indicator.
  have hdiagL : ∀ (P : D.State → Prop) [DecidablePred P] (M : Matrix D.State D.State ℂ) (a b : D.State),
      (D.diagProj P * M) a b = if P a then M a b else 0 := by
    intro P _ M a b
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · by_cases hP : P a <;> simp [diagProj, hP]
    · intro u _ hua; simp [diagProj, Ne.symm hua]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hdiagR : ∀ (P : D.State → Prop) [DecidablePred P] (M : Matrix D.State D.State ℂ) (a b : D.State),
      (M * D.diagProj P) a b = if P b then M a b else 0 := by
    intro P _ M a b
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · by_cases hP : P b <;> simp [diagProj, hP]
    · intro u _ hub; simp [diagProj, hub]
    · intro h; exact absurd (Finset.mem_univ b) h
  -- Unfold `A_op` using associativity of matrix multiplication.
  unfold A_op Pline_mat Oref_mat PiN_mat
  have hassoc :
      D.diagProj (D.lineOK ℓ) * D.diagProj (fun x => refPositionOK (D.N : ℝ) D.U D.V x.1.1 p3) *
        D.diagProj (D.goodStateOK p3.2.2) * D.S_mat * D.T_hat_mat ℓ * D.S_mat *
        D.diagProj (D.goodStateOK p3.2.2) * D.diagProj (fun x => refPositionOK (D.N : ℝ) D.U D.V x.1.1 p3) *
        D.diagProj (D.lineOK ℓ) =
      D.diagProj (D.lineOK ℓ) *
        (D.diagProj (fun x => refPositionOK (D.N : ℝ) D.U D.V x.1.1 p3) *
          (D.diagProj (D.goodStateOK p3.2.2) *
            (((D.S_mat * D.T_hat_mat ℓ * D.S_mat) *
              D.diagProj (D.goodStateOK p3.2.2)) *
              D.diagProj (fun x => refPositionOK (D.N : ℝ) D.U D.V x.1.1 p3)) *
            D.diagProj (D.lineOK ℓ))) := by
    simp only [Matrix.mul_assoc]
  -- Evaluate left-to-right via `hdiagL` and `hdiagR`!
  rw [hdiagR, hdiagR, hdiagR]
  have hL : (D.diagProj (D.lineOK ℓ) * D.diagProj (fun x => refPositionOK (D.N : ℝ) D.U D.V x.1.1 p3) *
        D.diagProj (D.goodStateOK p3.2.2) * D.S_mat * D.T_hat_mat ℓ * D.S_mat) s t =
      if D.lineOK ℓ s ∧ refPositionOK (D.N : ℝ) D.U D.V s.1.1 p3 ∧ D.goodStateOK p3.2.2 s then
        (D.S_mat * D.T_hat_mat ℓ * D.S_mat) s t
      else 0 := by
    have hrw : D.diagProj (D.lineOK ℓ) * D.diagProj (fun x => refPositionOK (D.N : ℝ) D.U D.V x.1.1 p3) *
        D.diagProj (D.goodStateOK p3.2.2) * D.S_mat * D.T_hat_mat ℓ * D.S_mat =
        D.diagProj (D.lineOK ℓ) *
          (D.diagProj (fun x => refPositionOK (D.N : ℝ) D.U D.V x.1.1 p3) *
            (D.diagProj (D.goodStateOK p3.2.2) * (D.S_mat * D.T_hat_mat ℓ * D.S_mat))) := by
      simp only [Matrix.mul_assoc]
    rw [hrw, hdiagL, hdiagL, hdiagL]
    by_cases h1 : D.lineOK ℓ s <;> by_cases h2 : refPositionOK (D.N : ℝ) D.U D.V s.1.1 p3 <;>
      by_cases h3 : D.goodStateOK p3.2.2 s <;> simp [h1, h2, h3]
  rw [hL, D.S_mat_mul_mul_S_mat]
  have hSTS :
      ((((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2 : ℝ)) : ℂ) *
        ∑ σ₁ : PermK K J, ∑ σ₂ : PermK K J,
          D.T_hat_mat ℓ (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2) =
      ((D.symGeomKernel s t * D.dampFactor ℓ s.1.1 t.1.1 : ℝ) : ℂ) := by
    unfold T_hat_mat symGeomKernel symPureGeomKernel geomKernel
    have hreal :
        ((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
          ∑ σ₁ : PermK K J, ∑ σ₂ : PermK K J,
            (((∏ i : Fin K, (D.V_band i)⁻¹) *
                D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2)) *
              D.dampFactor ℓ s.1.1 t.1.1) =
        ((∏ i : Fin K, (D.V_band i)⁻¹) *
          (((((J + 1).factorial : ℝ) ^ K)⁻¹ ^ 2) *
            ∑ σ₁ : PermK K J, ∑ σ₂ : PermK K J,
              D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2))) *
          D.dampFactor ℓ s.1.1 t.1.1 := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    exact_mod_cast hreal
  rw [hSTS]
  have _ := hassoc
  unfold stateOK
  by_cases h1 : D.lineOK ℓ s <;> by_cases h2 : refPositionOK (D.N : ℝ) D.U D.V s.1.1 p3 <;>
    by_cases h3 : D.goodStateOK p3.2.2 s <;>
    by_cases h4 : D.lineOK ℓ t <;> by_cases h5 : refPositionOK (D.N : ℝ) D.U D.V t.1.1 p3 <;>
    by_cases h6 : D.goodStateOK p3.2.2 t <;>
    simp [h1, h2, h3, h4, h5, h6]

end DyadOperatorData

/-!
## Section 2: Closed-Walk Reduction of `RootFiberWalk.weighted_fiber_moment_eq_walks`
-/

/-- Exact bijection between `traceWeight A r i j path` summed over `path : Fin r → ι × ι`
and length-`2r` walks `γ : Fin (2 * r + 1) → ι` starting at `i` and ending at `j`. -/
theorem sum_traceWeight_eq_fixedEndWalks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ∀ (r : ℕ) (i j : ι),
      (∑ path : Fin r → ι × ι, traceWeight A r i j path) =
        ∑ γ ∈ (Finset.univ : Finset (Fin (2 * r + 1) → ι)).filter
            (fun γ => γ 0 = i ∧ γ (Fin.last (2 * r)) = j),
          ∏ m : Fin r,
            A (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
              star (A (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)) := by
  intro r
  induction r with
  | zero =>
    intro i j
    simp only [traceWeight, Finset.univ_unique, Finset.sum_singleton]
    by_cases hij : i = j
    · subst hij
      have hfilt : (Finset.univ : Finset (Fin 1 → ι)).filter
          (fun γ => γ 0 = i ∧ γ (Fin.last 0) = i) = {fun _ => i} := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h0, _⟩; funext x; rw [Fin.eq_zero x]; exact h0
        · rintro rfl; exact ⟨rfl, rfl⟩
      rw [if_pos rfl, hfilt, Finset.sum_singleton]
      simp
    · have hfilt : (Finset.univ : Finset (Fin 1 → ι)).filter
          (fun γ => γ 0 = i ∧ γ (Fin.last 0) = j) = ∅ := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h0, h1⟩
        exact hij (h0.symm.trans h1)
      rw [if_neg hij, hfilt, Finset.sum_empty]
  | succ r ih =>
    intro i j
    -- Expand LHS via `Fin.consEquiv` just as in `RootFiberWalk.gramEntry_eq_walks`.
    let e := Fin.consEquiv (fun _ : Fin (r + 1) => ι × ι)
    have hlhs :
        (∑ path : Fin (r + 1) → ι × ι, traceWeight A (r + 1) i j path) =
          ∑ a : ι × ι, A i a.1 * star (A a.2 a.1) *
            ∑ rest : Fin r → ι × ι, traceWeight A r a.2 j rest := by
      rw [← e.sum_comp (traceWeight A (r + 1) i j), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun rest _ => ?_)
      have h0 : e (a, rest) 0 = a := Fin.cons_zero (α := fun _ : Fin (r + 1) => ι × ι) a rest
      have ht : Fin.tail (e (a, rest)) = rest := Fin.tail_cons (α := fun _ : Fin (r + 1) => ι × ι) a rest
      simp only [traceWeight, h0, ht]
    rw [hlhs]
    simp_rw [ih]
    -- Re-index RHS walks `γ : Fin (2*(r+1)+1) → ι` by `a = (γ 1, γ 2)` and `rest k = γ (k + 2)`!
    let W_full := (Finset.univ : Finset (Fin (2 * (r + 1) + 1) → ι)).filter
      (fun γ => γ 0 = i ∧ γ (Fin.last (2 * (r + 1))) = j)
    let W_tail (a : ι × ι) := (Finset.univ : Finset (Fin (2 * r + 1) → ι)).filter
      (fun δ => δ 0 = a.2 ∧ δ (Fin.last (2 * r)) = j)
    let glue (a : ι × ι) (δ : Fin (2 * r + 1) → ι) : Fin (2 * (r + 1) + 1) → ι :=
      fun k =>
        if h0 : k.1 = 0 then i
        else if h1 : k.1 = 1 then a.1
        else δ ⟨k.1 - 2, by omega⟩
    have hpush :
        (∑ a : ι × ι, A i a.1 * star (A a.2 a.1) *
          ∑ δ ∈ W_tail a,
            ∏ m : Fin r, A (δ ⟨2 * m.1, by omega⟩) (δ ⟨2 * m.1 + 1, by omega⟩) *
              star (A (δ ⟨2 * m.1 + 2, by omega⟩) (δ ⟨2 * m.1 + 1, by omega⟩))) =
        ∑ p ∈ (Finset.univ : Finset (ι × ι)).sigma W_tail,
          A i p.1.1 * star (A p.1.2 p.1.1) *
            ∏ m : Fin r, A (p.2 ⟨2 * m.1, by omega⟩) (p.2 ⟨2 * m.1 + 1, by omega⟩) *
              star (A (p.2 ⟨2 * m.1 + 2, by omega⟩) (p.2 ⟨2 * m.1 + 1, by omega⟩)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_sigma' (Finset.univ : Finset (ι × ι)) W_tail
        (fun a δ => A i a.1 * star (A a.2 a.1) *
          ∏ m : Fin r, A (δ ⟨2 * m.1, by omega⟩) (δ ⟨2 * m.1 + 1, by omega⟩) *
            star (A (δ ⟨2 * m.1 + 2, by omega⟩) (δ ⟨2 * m.1 + 1, by omega⟩)))
    change (∑ a : ι × ι, A i a.1 * star (A a.2 a.1) *
        ∑ δ ∈ W_tail a,
          ∏ m : Fin r, A (δ ⟨2 * m.1, by omega⟩) (δ ⟨2 * m.1 + 1, by omega⟩) *
            star (A (δ ⟨2 * m.1 + 2, by omega⟩) (δ ⟨2 * m.1 + 1, by omega⟩))) = _
    rw [hpush]
    symm
    refine Finset.sum_bij (fun γ _ => ⟨(γ ⟨1, by omega⟩, γ ⟨2, by omega⟩),
        fun k => γ ⟨k.1 + 2, by omega⟩⟩) ?_ ?_ ?_ ?_
    · intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨_, h0, hlast⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩⟩
      simpa [Fin.last] using hlast
    · intro γ₁ hγ₁ γ₂ hγ₂ heq
      rcases Finset.mem_filter.mp hγ₁ with ⟨_, h0₁, _⟩
      rcases Finset.mem_filter.mp hγ₂ with ⟨_, h0₂, _⟩
      have ha : (γ₁ ⟨1, by omega⟩, γ₁ ⟨2, by omega⟩) = (γ₂ ⟨1, by omega⟩, γ₂ ⟨2, by omega⟩) :=
        congrArg Sigma.fst heq
      have htail : (fun k : Fin (2 * r + 1) => γ₁ ⟨k.1 + 2, by omega⟩) =
          (fun k : Fin (2 * r + 1) => γ₂ ⟨k.1 + 2, by omega⟩) := by
        have := (Sigma.mk.inj_iff.mp heq).2
        exact eq_of_heq this
      funext k
      by_cases hk0 : k.1 = 0
      · have hk : k = 0 := Fin.ext hk0; rw [hk, h0₁, h0₂]
      · by_cases hk1 : k.1 = 1
        · have hk : k = ⟨1, by omega⟩ := Fin.ext hk1; rw [hk]; exact congrArg Prod.fst ha
        · have hk_lt : k.1 < 2 * (r + 1) + 1 := k.2
          have hk : k = ⟨(k.1 - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hk]
          exact congrFun htail ⟨k.1 - 2, by omega⟩
    · intro ⟨a, δ⟩ hmem
      rcases Finset.mem_sigma.mp hmem with ⟨_, hδ⟩
      rcases Finset.mem_filter.mp hδ with ⟨_, hδ0, hδlast⟩
      refine ⟨glue a δ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [glue], ?_⟩, ?_⟩
      · simp only [glue, Fin.val_last]
        have hne0 : 2 * (r + 1) ≠ 0 := by omega
        have hne1 : 2 * (r + 1) ≠ 1 := by omega
        rw [dif_neg hne0, dif_neg hne1]
        simpa [Fin.last] using hδlast
      · refine Sigma.ext ?_ (heq_of_eq ?_)
        · ext
          · simp [glue]
          · simp only [glue]; exact hδ0
        · funext k
          simp only [glue]
          have hne0 : k.1 + 2 ≠ 0 := by omega
          have hne1 : k.1 + 2 ≠ 1 := by omega
          rw [dif_neg hne0, dif_neg hne1]
          congr 1
    · intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨_, h0, _⟩
      rw [Fin.prod_univ_succ]
      congr 1
      have h0' : (⟨0, by omega⟩ : Fin (2 * (r + 1) + 1)) = 0 := rfl
      simp only [Fin.val_zero, mul_zero, zero_add]
      rw [h0', h0]

/-- **Closed-walk form of `RootFiberWalk.weighted_fiber_moment_eq_walks` (arbitrary `R : ℕ`):**
summing independently over `i ∈ fiber` and `j ∈ fiber` equals summing over all length-`2R` walks
`γ : Fin (2 * R + 1) → ι` with `γ 0 ∈ fiber` and `γ (Fin.last (2 * R)) ∈ fiber`. -/
theorem weighted_fiber_moment_eq_closedWalks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (fiber : Finset ι) (A : Matrix ι ι ℂ) (R : ℕ) :
    (σ : ℂ) * ⟪rootVector fiber,
        ((A.toEuclideanLin ∘ₗ A.toEuclideanLin.adjoint) ^ R) (rootVector fiber)⟫_ℂ =
      (σ : ℂ) * ∑ γ ∈ (Finset.univ : Finset (Fin (2 * R + 1) → ι)).filter
          (fun γ => γ 0 ∈ fiber ∧ γ (Fin.last (2 * R)) ∈ fiber),
        ∏ m : Fin R,
          A (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
            star (A (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)) := by
  rw [weighted_fiber_moment_eq_walks σ fiber A R]
  congr 1
  simp_rw [sum_traceWeight_eq_fixedEndWalks A R]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (2 * R + 1) → ι)).filter (fun γ => γ 0 ∈ fiber ∧ γ (Fin.last (2 * R)) ∈ fiber))
    (g := fun γ : Fin (2 * R + 1) → ι => (γ 0, γ (Fin.last (2 * R))))
    (t := fiber ×ˢ fiber)
    (fun γ hγ => Finset.mem_product.mpr (Finset.mem_filter.mp hγ).2)]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
  congr 1
  ext γ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hi, h2 ▸ hj⟩, h1, h2⟩

/-!
## Section 3: Exact `F_R(P)` and `M_R^{ref}` Walk Identities (`paper/main.tex` lines 614–615)
-/

namespace DyadOperatorData

variable {K J : ℕ} (D : DyadOperatorData K J)

open Classical in
/-- All closed-position walks `γ : Fin (2 * R + 1) → D.State` with `z_0 = z_{2R} = (1, 0)`
and independent ordered prime lists at the two endpoints. -/
def allClosedWalks (R : ℕ) : Finset (Fin (2 * R + 1) → D.State) :=
  (Finset.univ : Finset (Fin (2 * R + 1) → D.State)).filter
    (fun γ => γ 0 ∈ D.rootFiber ∧ γ (Fin.last (2 * R)) ∈ D.rootFiber)

/-- Line-consistency predicate for a walk `γ`: for every band prime `p`, all vertices `j`
where `p` appears in the list `(γ j).2` induce the same projective line `[z_j]_p`. -/
def isLineConsistent {R : ℕ} (γ : Fin (2 * R + 1) → D.State) : Prop :=
  ∀ p : D.PrimeElt, ∀ j₁ j₂ : Fin (2 * R + 1),
    p.1 ∈ D.primesOf (γ j₁).2 → p.1 ∈ D.primesOf (γ j₂).2 →
      projLineOf p.1 (γ j₁).1.1 = projLineOf p.1 (γ j₂).1.1

/-- Finset of line-consistent closed-position walks (`Walks` in `RootToIntegral2R`). -/
def consistentWalks (R : ℕ) : Finset (Fin (2 * R + 1) → D.State) := by
  classical
  exact (D.allClosedWalks R).filter D.isLineConsistent

/-- Distinct listed primes appearing at any vertex of the walk `γ`. -/
def walkListedPrimes {R : ℕ} (γ : Fin (2 * R + 1) → D.State) : Finset ℕ :=
  Finset.univ.biUnion (fun j : Fin (2 * R + 1) => D.primesOf (γ j).2)

/-- Squarefree listed modulus `S₀(γ) = ∏_{p ∈ listed} p` (`paper/main.tex` line 767). -/
def walkS0 {R : ℕ} (γ : Fin (2 * R + 1) → D.State) : ℕ :=
  ∏ p ∈ D.walkListedPrimes γ, p

/-- Unlisted band primes `U_p(γ) = (⋃_i P_i^N) \ listed(γ)`. -/
def walkUp {R : ℕ} (γ : Fin (2 * R + 1) → D.State) : Finset ℕ :=
  D.P_all \ D.walkListedPrimes γ

/-- Relative integer vertex sequence `z_0, ..., z_{2R}` of a walk `γ`. -/
def walkZ {R : ℕ} (γ : Fin (2 * R + 1) → D.State) (j : Fin (2 * R + 1)) : ℤ × ℤ :=
  (γ j).1.1

/-- Prescribed line vector `line₀(γ, p)` at each listed prime `p`: picks a vertex `z_j`
where `p` is listed (independent of the choice when `γ` is line-consistent!). -/
def walkLine0 {R : ℕ} (γ : Fin (2 * R + 1) → D.State) (p : ℕ) : ℤ × ℤ := by
  classical
  exact if h : ∃ j : Fin (2 * R + 1), p ∈ D.primesOf (γ j).2 then
    (γ (Classical.choose h)).1.1
  else (1, 0)

/-- Concrete `2R + 1`-vertex geometric & good-state region `G(γ)` from `RootToIntegral2R.walkRegion`. -/
def walkG {R : ℕ} (γ : Fin (2 * R + 1) → D.State) : ℝ × ℝ × ℝ → Prop :=
  walkRegion (D.N : ℝ) D.U D.V (D.walkZ γ) (fun j => D.w_comp (D.walkZ γ j))
    (fun j => D.gd_at (D.primesOf (γ j).2))

/-- Deterministic listed-prime damping constant `d_listed(γ) ∈ (0, 1]`, canceling the `-K(J+1)`
offset at every listed vertex and retaining `ρ^{c_j}` at unlisted visits to the same line. -/
def walkDListed {R : ℕ} (γ : Fin (2 * R + 1) → D.State) : ℝ := by
  classical
  exact ∏ p ∈ D.walkListedPrimes γ,
    D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter (fun j => p ∉ D.primesOf (γ j).2),
      if (p : ℤ) ∣ det2 (D.walkLine0 γ p) (D.walkZ γ j) then vertexMult R j else 0)

/-- Full scalar walk weight `w_walk(γ)` including state measure `σ`, the `2R` edge factors
`∏_i (V_i^N)^{-1}`, and both `S` list-permutation averaging weights at every edge. -/
def walkWeight {R : ℕ} (γ : Fin (2 * R + 1) → D.State) : ℝ :=
  D.σ * ∏ m : Fin R,
    (D.symGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
     D.symGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩))

/-- Arithmetic properties of `walkS0 γ` and `walkUp γ` (ready for `RootToIntegral2R.root_to_integral_2R_concrete`). -/
lemma walkS0_props {R : ℕ} (γ : Fin (2 * R + 1) → D.State) :
    D.walkListedPrimes γ ⊆ D.P_all ∧
    Squarefree (D.walkS0 γ) ∧
    NeZero (D.walkS0 γ) ∧
    Nat.Coprime (D.walkS0 γ) D.N ∧
    (D.walkS0 γ).primeFactors = D.walkListedPrimes γ ∧
    Disjoint (D.walkUp γ) (D.walkS0 γ).primeFactors ∧
    (∀ p ∈ (D.walkS0 γ).primeFactors,
      ((D.walkLine0 γ p).1 : ZMod p) ≠ 0 ∨ ((D.walkLine0 γ p).2 : ZMod p) ≠ 0) ∧
    (0 ≤ D.walkDListed γ ∧ D.walkDListed γ ≤ 1) := by
  classical
  have hsub : D.walkListedPrimes γ ⊆ D.P_all := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
    exact D.primesOf_subset (γ j).2 hpj
  have hpr : ∀ p ∈ D.walkListedPrimes γ, Nat.Prime p := fun p hp => D.mem_P_all_prime (hsub hp)
  have hcop : ∀ p ∈ D.walkListedPrimes γ, Nat.Coprime p (D.N : ℤ).natAbs := by
    intro p hp; simpa [Int.natAbs_natCast] using D.mem_P_all_copN (hsub hp)
  have h1 := squarefree_mul_prod_primes (S₀ := 1) (Q := D.walkListedPrimes γ) (H := (D.N : ℤ))
    squarefree_one hpr (by simp) (by simp) hcop
  have hS0_eq : 1 * ∏ p ∈ D.walkListedPrimes γ, p = D.walkS0 γ := one_mul _
  dsimp only at h1
  rw [hS0_eq] at h1
  have hpf : (D.walkS0 γ).primeFactors = D.walkListedPrimes γ := by simpa using h1.2.2.2.1
  have hdisj : Disjoint (D.walkUp γ) (D.walkS0 γ).primeFactors := by
    rw [hpf]; exact Finset.sdiff_disjoint
  have hline_nz : ∀ p ∈ (D.walkS0 γ).primeFactors,
      ((D.walkLine0 γ p).1 : ZMod p) ≠ 0 ∨ ((D.walkLine0 γ p).2 : ZMod p) ≠ 0 := by
    intro p hp
    rw [hpf] at hp
    have hex : ∃ j : Fin (2 * R + 1), p ∈ D.primesOf (γ j).2 := by
      rcases Finset.mem_biUnion.mp hp with ⟨j, _, hj⟩; exact ⟨j, hj⟩
    unfold walkLine0
    rw [dif_pos hex]
    exact primitive_nonzero_mod_prime (hpr p hp) (D.hZ_prim _ (γ (Classical.choose hex)).1.2)
  have hd_bd : 0 ≤ D.walkDListed γ ∧ D.walkDListed γ ≤ 1 := by
    unfold walkDListed
    constructor
    · exact Finset.prod_nonneg (fun p _ => Real.rpow_nonneg (le_of_lt D.hρ0) _)
    · refine Finset.prod_le_one (fun p _ => Real.rpow_nonneg (le_of_lt D.hρ0) _) (fun p _ => ?_)
      refine Real.rpow_le_one (le_of_lt D.hρ0) D.hρ1 ?_
      exact Finset.sum_nonneg (fun j _ => by split_ifs; exact vertexMult_nonneg R j; exact le_rfl)
  exact ⟨hsub, h1.1, h1.2.1, by simpa [Int.natAbs_natCast] using h1.2.2.1, hpf, hdisj, hline_nz, hd_bd⟩

/-- Exact per-walk evaluation of the `2R`-step product of `A_op p3 ℓ` entries (valid for all `R ≥ 1`):
splits cleanly into `walkWeight γ`, the `walkG γ p3` indicator, the listed line-incidence
condition `∀ j, lineOK ℓ (γ j)`, and the per-prime damping product. -/
lemma walk_A_op_prod_eq {R : ℕ} (hR : 1 ≤ R) (p3 : ℝ × ℝ × ℝ) (ℓ : D.LineTuple)
    (γ : Fin (2 * R + 1) → D.State) :
    ((D.σ : ℂ) * ∏ m : Fin R,
        D.A_op p3 ℓ (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
          star (D.A_op p3 ℓ (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩))) =
      by
        classical
        exact if D.walkG γ p3 ∧ (∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j)) then
          ((D.walkWeight γ *
              ∏ p : D.PrimeElt,
                D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                    (fun j => p.1 ∉ D.primesOf (γ j).2),
                  if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) : ℝ) : ℂ)
        else 0 := by
  classical
  -- Note: for `R ≥ 1`, every index `j : Fin (2 * R + 1)` appears in at least one pair `m : Fin R`!
  have hOK_all :
      (∀ m : Fin R,
          (D.stateOK p3 ℓ (γ ⟨2 * m.1, by omega⟩) ∧ D.stateOK p3 ℓ (γ ⟨2 * m.1 + 1, by omega⟩)) ∧
          (D.stateOK p3 ℓ (γ ⟨2 * m.1 + 2, by omega⟩) ∧ D.stateOK p3 ℓ (γ ⟨2 * m.1 + 1, by omega⟩))) ↔
      (D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j)) := by
    have hall_j :
        (∀ m : Fin R,
            (D.stateOK p3 ℓ (γ ⟨2 * m.1, by omega⟩) ∧ D.stateOK p3 ℓ (γ ⟨2 * m.1 + 1, by omega⟩)) ∧
            (D.stateOK p3 ℓ (γ ⟨2 * m.1 + 2, by omega⟩) ∧ D.stateOK p3 ℓ (γ ⟨2 * m.1 + 1, by omega⟩))) ↔
        (∀ j : Fin (2 * R + 1), D.stateOK p3 ℓ (γ j)) := by
      constructor
      · intro h j
        by_cases hlast : j.1 = 2 * R
        · have hj : j = ⟨2 * (R - 1) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj]; exact (h ⟨R - 1, by omega⟩).2.1
        · by_cases heven : j.1 % 2 = 0
          · have hj : j = ⟨2 * (j.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hj]; exact (h ⟨j.1 / 2, by omega⟩).1.1
          · have hj : j = ⟨2 * (j.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hj]; exact (h ⟨j.1 / 2, by omega⟩).1.2
      · intro h m
        exact ⟨⟨h _, h _⟩, ⟨h _, h _⟩⟩
    rw [hall_j]
    unfold stateOK walkG walkRegion goodStateOK walkZ
    constructor
    · intro h; exact ⟨⟨fun j => (h j).1, fun j => (h j).2.1⟩, fun j => (h j).2.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ j; exact ⟨h1 j, h2 j, h3 j⟩
  by_cases hcond : D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j)
  · rw [if_pos hcond]
    have hstep_ok := hOK_all.mpr hcond
    -- Substitute `A_op_apply` on every edge; every entry is real, so `star` is the identity!
    have hprod_entry :
        ∏ m : Fin R,
            D.A_op p3 ℓ (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
              star (D.A_op p3 ℓ (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)) =
          ((∏ m : Fin R,
              (D.symGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
               D.symGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)) *
              (D.dampFactor ℓ (D.walkZ γ ⟨2 * m.1, by omega⟩) (D.walkZ γ ⟨2 * m.1 + 1, by omega⟩) *
               D.dampFactor ℓ (D.walkZ γ ⟨2 * m.1 + 2, by omega⟩) (D.walkZ γ ⟨2 * m.1 + 1, by omega⟩)) : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl (fun m _ => ?_)
      rw [D.A_op_apply, D.A_op_apply, if_pos (hstep_ok m).1, if_pos (hstep_ok m).2,
        RCLike.star_def, Complex.conj_ofReal]
      dsimp only [walkZ]
      push_cast; ring
    rw [hprod_entry, Finset.prod_mul_distrib]
    push_cast
    rw [← mul_assoc]
    -- Simplify the product of `2R` damping factors into the per-prime product!
    have hdamp_eq :
        (∏ m : Fin R,
            D.dampFactor ℓ (D.walkZ γ ⟨2 * m.1, by omega⟩) (D.walkZ γ ⟨2 * m.1 + 1, by omega⟩) *
            D.dampFactor ℓ (D.walkZ γ ⟨2 * m.1 + 2, by omega⟩) (D.walkZ γ ⟨2 * m.1 + 1, by omega⟩)) =
          ∏ p : D.PrimeElt,
            D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                (fun j => p.1 ∉ D.primesOf (γ j).2),
              if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) := by
      -- Combine all `D.ρ ^ (...)` factors via `Real.rpow_sum_of_pos`!
      have hlhs :
          (∏ m : Fin R,
              D.dampFactor ℓ (D.walkZ γ ⟨2 * m.1, by omega⟩) (D.walkZ γ ⟨2 * m.1 + 1, by omega⟩) *
              D.dampFactor ℓ (D.walkZ γ ⟨2 * m.1 + 2, by omega⟩) (D.walkZ γ ⟨2 * m.1 + 1, by omega⟩)) =
            D.ρ ^ (∑ m : Fin R,
              ((((D.omegaAt ℓ (D.walkZ γ ⟨2 * m.1, by omega⟩) : ℝ) - (K : ℝ) * ((J + 1 : ℕ) : ℝ)) +
                ((D.omegaAt ℓ (D.walkZ γ ⟨2 * m.1 + 1, by omega⟩) : ℝ) - (K : ℝ) * ((J + 1 : ℕ) : ℝ))) / 2 +
               (((D.omegaAt ℓ (D.walkZ γ ⟨2 * m.1 + 2, by omega⟩) : ℝ) - (K : ℝ) * ((J + 1 : ℕ) : ℝ)) +
                ((D.omegaAt ℓ (D.walkZ γ ⟨2 * m.1 + 1, by omega⟩) : ℝ) - (K : ℝ) * ((J + 1 : ℕ) : ℝ))) / 2)) := by
        rw [Real.rpow_sum_of_pos D.hρ0]
        refine Finset.prod_congr rfl (fun m _ => ?_)
        unfold dampFactor
        rw [← Real.rpow_add D.hρ0]
        congr 1; ring
      have hrhs :
          (∏ p : D.PrimeElt,
              D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                  (fun j => p.1 ∉ D.primesOf (γ j).2),
                if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0)) =
            D.ρ ^ (∑ p : D.PrimeElt,
              ∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                  (fun j => p.1 ∉ D.primesOf (γ j).2),
                if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) :=
        (Real.rpow_sum_of_pos D.hρ0 _ _).symm
      rw [hlhs, hrhs]
      congr 1
      rw [sum_edge_half_eq_vertexMult R
        (fun j => (D.omegaAt ℓ (D.walkZ γ j) : ℝ) - (K : ℝ) * ((J + 1 : ℕ) : ℝ))]
      -- Rewrite each vertex's `omegaAt - K(J+1)` as a sum over `p : D.PrimeElt`!
      have hvertex : ∀ j : Fin (2 * R + 1),
          vertexMult R j * ((D.omegaAt ℓ (D.walkZ γ j) : ℝ) - (K : ℝ) * ((J + 1 : ℕ) : ℝ)) =
            ∑ p : D.PrimeElt,
              if p.1 ∉ D.primesOf (γ j).2 then
                if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0
              else 0 := by
        intro j
        have hom : (D.omegaAt ℓ (D.walkZ γ j) : ℝ) =
            ∑ p : D.PrimeElt, if ℓ p = projLineOf p.1 (D.walkZ γ j) then (1 : ℝ) else 0 := by
          unfold omegaAt
          rw [Finset.sum_boole]
        have hKJ : (K : ℝ) * ((J + 1 : ℕ) : ℝ) =
            ∑ p : D.PrimeElt, if p.1 ∈ D.primesOf (γ j).2 then (1 : ℝ) else 0 := by
          rw [Finset.sum_boole]
          have hcard_eq : ((Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.primesOf (γ j).2)).card =
              (D.primesOf (γ j).2).card := by
            refine Finset.card_bij (fun p _ => p.1) (fun p hp => (Finset.mem_filter.mp hp).2)
              (fun p₁ _ p₂ _ h => Subtype.ext h) (fun q hq => ⟨⟨q, D.primesOf_subset (γ j).2 hq⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
          rw [hcard_eq, D.primesOf_card (γ j).2]
          push_cast; rfl
        rw [hom, hKJ, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hmem : p.1 ∈ D.primesOf (γ j).2
        · have hhit : ℓ p = projLineOf p.1 (D.walkZ γ j) := hcond.2 j p hmem
          simp [hmem, hhit]
        · simp only [hmem, not_false_eq_true, ↓reduceIte, sub_zero]
          by_cases hhit : ℓ p = projLineOf p.1 (D.walkZ γ j) <;> simp [hhit]
      calc
        ∑ j : Fin (2 * R + 1),
            vertexMult R j * ((D.omegaAt ℓ (D.walkZ γ j) : ℝ) - (K : ℝ) * ((J + 1 : ℕ) : ℝ))
            = ∑ j : Fin (2 * R + 1), ∑ p : D.PrimeElt,
                if p.1 ∉ D.primesOf (γ j).2 then
                  if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0
                else 0 := Finset.sum_congr rfl (fun j _ => hvertex j)
        _ = ∑ p : D.PrimeElt, ∑ j : Fin (2 * R + 1),
              if p.1 ∉ D.primesOf (γ j).2 then
                if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0
              else 0 := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl (fun p _ => ?_)
              rw [Finset.sum_filter]
    congr 1
    · unfold walkWeight; push_cast; rfl
    · exact_mod_cast hdamp_eq
  · rw [if_neg hcond]
    have hnot_all := mt hOK_all.mp hcond
    push Not at hnot_all
    rcases hnot_all with ⟨m₀, hm₀⟩
    have hzero_m :
        D.A_op p3 ℓ (γ ⟨2 * m₀.1, by omega⟩) (γ ⟨2 * m₀.1 + 1, by omega⟩) *
          star (D.A_op p3 ℓ (γ ⟨2 * m₀.1 + 2, by omega⟩) (γ ⟨2 * m₀.1 + 1, by omega⟩)) = 0 := by
      rw [D.A_op_apply, D.A_op_apply]
      by_cases h1 : D.stateOK p3 ℓ (γ ⟨2 * m₀.1, by omega⟩) ∧ D.stateOK p3 ℓ (γ ⟨2 * m₀.1 + 1, by omega⟩)
      · have h2 : ¬ (D.stateOK p3 ℓ (γ ⟨2 * m₀.1 + 2, by omega⟩) ∧ D.stateOK p3 ℓ (γ ⟨2 * m₀.1 + 1, by omega⟩)) :=
          fun h => hm₀ h1 h.1 h.2
        rw [if_pos h1, if_neg h2, star_zero, mul_zero]
      · rw [if_neg h1, zero_mul]
    rw [Finset.prod_eq_zero (Finset.mem_univ m₀) hzero_m, mul_zero]

/-- **IDENTITY 1 (`paper/main.tex` line 614 — `F_R(P)`):**
For arbitrary `R ≥ 1` and every primitive root `uv = (u, v) ∈ primRoots` (`u ∈ [U, 16 U]`,
`v ∈ [V, 2 V]`, `gcd(u, v) = 1`, `c'/u ∈ [0, 1)`), the exact determinant-`N` reflected operator
moment `σ * ⟨u_{(1, 0)}, (A_{1, ℓ(G_N(u, v))}^{(u, v, c'/u)} (A_{1, ℓ(G_N(u, v))}^{(u, v, c'/u)})^*)^R u_{(1, 0)}⟩`
equals the exact walk sum `F_R(uv)` of `RootToIntegral2R.root_to_integral_2R_concrete`! -/
theorem operator_FR_eq_walk_sum {R : ℕ} (hR : 1 ≤ R)
    {uv : ℕ × ℕ}
    (hprim : uv ∈ cor32RootSet D.U D.V (D.N : ℤ) 1 (fun _ => (1, 0))
      (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)) :
    let huc := (Finset.mem_filter.mp hprim).2.2.2
    let hu : 1 ≤ uv.1 := Classical.choose huc
    let hcop : Nat.Coprime uv.1 uv.2 := Classical.choose (Classical.choose_spec huc)
    let p3 : ℝ × ℝ × ℝ := ((uv.1 : ℝ) / D.U, (uv.2 : ℝ) / D.V, (detH_c (D.N : ℤ) hu hcop : ℝ) / (uv.1 : ℝ))
    let ℓ_P : D.LineTuple := fun p : D.PrimeElt => rowLineOf p.1 uv.1 (detH_c (D.N : ℤ) hu hcop)
    (D.σ : ℂ) * ⟪rootVector D.rootFiber,
        (((D.A_op p3 ℓ_P).toEuclideanLin ∘ₗ (D.A_op p3 ℓ_P).toEuclideanLin.adjoint) ^ R)
          (rootVector D.rootFiber)⟫_ℂ =
      by
        classical
        exact ((∑ γ ∈ D.consistentWalks R,
            D.walkWeight γ * D.walkDListed γ *
              (if uv ∈ cor32RegionRoots D.U D.V (D.N : ℤ) (D.walkS0 γ) (D.walkLine0 γ) (D.walkG γ) then (1 : ℝ) else 0) *
              ∏ q ∈ D.walkUp γ, (1 - walkHAt (D.walkZ γ) (vertexMult R) D.ρ (D.N : ℤ) q uv) : ℝ) : ℂ) := by
  classical
  intro huc hu hcop p3 ℓ_P
  rw [weighted_fiber_moment_eq_closedWalks D.σ D.rootFiber (D.A_op p3 ℓ_P) R, Finset.mul_sum]
  trans (∑ γ ∈ D.allClosedWalks R,
    if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ_P (γ j) then
      ((D.walkWeight γ *
          ∏ p : D.PrimeElt,
            D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                (fun j => p.1 ∉ D.primesOf (γ j).2),
              if ℓ_P p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) : ℝ) : ℂ)
    else 0)
  · refine Finset.sum_congr
      (by ext γ; simp only [allClosedWalks, Finset.mem_filter, Finset.mem_univ, true_and])
      (fun γ _ => D.walk_A_op_prod_eq hR p3 ℓ_P γ)
  -- Drop line-inconsistent walks: they fail `∀ j, D.lineOK ℓ_P (γ j)` so contribute `0`!
  have hdrop :
      (∑ γ ∈ D.allClosedWalks R,
          if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ_P (γ j) then
            ((D.walkWeight γ *
                ∏ p : D.PrimeElt,
                  D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                      (fun j => p.1 ∉ D.primesOf (γ j).2),
                    if ℓ_P p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) : ℝ) : ℂ)
          else 0) =
      ∑ γ ∈ D.consistentWalks R,
          if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ_P (γ j) then
            ((D.walkWeight γ *
                ∏ p : D.PrimeElt,
                  D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                      (fun j => p.1 ∉ D.primesOf (γ j).2),
                    if ℓ_P p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) : ℝ) : ℂ)
          else 0 := by
    unfold consistentWalks
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    by_cases hc : D.isLineConsistent γ
    · rw [if_pos hc]
    · rw [if_neg hc]
      have hnot : ¬ (D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ_P (γ j)) := by
        rintro ⟨_, hok⟩
        apply hc
        intro p j₁ j₂ h1 h2
        rw [← hok j₁ p h1, ← hok j₂ p h2]
      rw [if_neg hnot]
  rw [hdrop]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun γ hγ => ?_)
  have hcons : D.isLineConsistent γ := (Finset.mem_filter.mp hγ).2
  have hS0 := D.walkS0_props γ
  -- Match `D.walkG γ p3 ∧ ∀ j, D.lineOK ℓ_P (γ j)` with `uv ∈ cor32RegionRoots ... (walkS0 γ) (walkLine0 γ) (walkG γ)`!
  have hmem_iff :
      (D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ_P (γ j)) ↔
        uv ∈ cor32RegionRoots D.U D.V (D.N : ℤ) (D.walkS0 γ) (D.walkLine0 γ) (D.walkG γ) := by
    rcases Finset.mem_filter.mp hprim with ⟨hprod, h1, h2, hu', hcop', h3, _⟩
    have hdet_eq : detH_c (D.N : ℤ) hu hcop = detH_c (D.N : ℤ) hu' hcop' := rfl
    constructor
    · rintro ⟨hG, hline⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hprod, h1, h2, hu, hcop, by simpa [hdet_eq] using h3, ?_⟩,
        hu, hcop, hG⟩
      intro p hp
      rw [hS0.2.2.2.2.1] at hp
      have hex : ∃ j : Fin (2 * R + 1), p ∈ D.primesOf (γ j).2 := by
        rcases Finset.mem_biUnion.mp hp with ⟨j, _, hj⟩; exact ⟨j, hj⟩
      let j₀ := Classical.choose hex
      have hj₀ : p ∈ D.primesOf (γ j₀).2 := Classical.choose_spec hex
      have hline0_eq : D.walkLine0 γ p = (γ j₀).1.1 := by unfold walkLine0; rw [dif_pos hex]
      rw [hline0_eq]
      have hp_all : p ∈ D.P_all := hS0.1 hp
      have hp_pr := D.mem_P_all_prime hp_all
      have hpN : Nat.Coprime p (D.N : ℤ).natAbs := by simpa [Int.natAbs_natCast] using D.mem_P_all_copN hp_all
      have hhit := (hitsLine_iff_rowLineOf_eq_projLineOf hp_pr
        (completion_first_row_nonzero_mod_prime hp_pr hpN hu hcop)
        (primitive_nonzero_mod_prime hp_pr (D.hZ_prim _ (γ j₀).1.2))).mpr
        (hline j₀ ⟨p, hp_all⟩ hj₀)
      exact hhit
    · intro hmem
      rcases Finset.mem_filter.mp hmem with ⟨hR, _, _, hG⟩
      rcases Finset.mem_filter.mp hR with ⟨_, _, _, _, _, _, hlines⟩
      refine ⟨hG, fun j p hpj => ?_⟩
      have hp_listed : p.1 ∈ D.walkListedPrimes γ :=
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hpj⟩
      have hp_pf : p.1 ∈ (D.walkS0 γ).primeFactors := by rwa [hS0.2.2.2.2.1]
      have hhit0 : hitsLine p.1 uv.1 (detH_c (D.N : ℤ) hu hcop) (D.walkLine0 γ p.1) := hlines p.1 hp_pf
      have hex : ∃ j' : Fin (2 * R + 1), p.1 ∈ D.primesOf (γ j').2 := ⟨j, hpj⟩
      let j₀ := Classical.choose hex
      have hj₀ : p.1 ∈ D.primesOf (γ j₀).2 := Classical.choose_spec hex
      have hline0_eq : D.walkLine0 γ p.1 = (γ j₀).1.1 := by unfold walkLine0; rw [dif_pos hex]
      rw [hline0_eq] at hhit0
      have hp_pr := D.mem_P_all_prime p.2
      have hpN : Nat.Coprime p.1 (D.N : ℤ).natAbs := by simpa [Int.natAbs_natCast] using D.mem_P_all_copN p.2
      have hrow_eq := (hitsLine_iff_rowLineOf_eq_projLineOf hp_pr
        (completion_first_row_nonzero_mod_prime hp_pr hpN hu hcop)
        (primitive_nonzero_mod_prime hp_pr (D.hZ_prim _ (γ j₀).1.2))).mp hhit0
      exact hrow_eq.trans (hcons p j₀ j hj₀ hpj)
  by_cases hcond : D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ_P (γ j)
  · rw [if_pos hcond, if_pos (hmem_iff.mp hcond)]
    norm_cast
    rw [mul_one, mul_assoc]
    congr 1
    -- Split `∏ p : D.PrimeElt` into `p ∈ walkListedPrimes γ` (= `walkDListed γ`) and `p ∈ walkUp γ`!
    have hsplit :
        (∏ p : D.PrimeElt,
            D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                (fun j => p.1 ∉ D.primesOf (γ j).2),
              if ℓ_P p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0)) =
          D.walkDListed γ *
            ∏ q ∈ D.walkUp γ, (1 - walkHAt (D.walkZ γ) (vertexMult R) D.ρ (D.N : ℤ) q uv) := by
      have hunion : (Finset.univ : Finset D.PrimeElt) =
          (Finset.univ.filter (fun p : D.PrimeElt => p.1 ∈ D.walkListedPrimes γ)) ∪
          (Finset.univ.filter (fun p : D.PrimeElt => p.1 ∉ D.walkListedPrimes γ)) := by
        ext p; simp [em]
      have hdisj_u : Disjoint
          (Finset.univ.filter (fun p : D.PrimeElt => p.1 ∈ D.walkListedPrimes γ))
          (Finset.univ.filter (fun p : D.PrimeElt => p.1 ∉ D.walkListedPrimes γ)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hunion, Finset.prod_union hdisj_u]
      congr 1
      · -- Listed primes match `walkDListed γ`!
        unfold walkDListed
        refine Finset.prod_bij (fun p _ => p.1) (fun p hp => (Finset.mem_filter.mp hp).2)
          (fun p₁ _ p₂ _ h => Subtype.ext h)
          (fun q hq => ⟨⟨q, hS0.1 hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩) ?_
        intro p hp
        have hpl : p.1 ∈ D.walkListedPrimes γ := (Finset.mem_filter.mp hp).2
        have hex : ∃ j : Fin (2 * R + 1), p.1 ∈ D.primesOf (γ j).2 := by
          rcases Finset.mem_biUnion.mp hpl with ⟨j, _, hj⟩; exact ⟨j, hj⟩
        let j₀ := Classical.choose hex
        have hj₀ : p.1 ∈ D.primesOf (γ j₀).2 := Classical.choose_spec hex
        have hline0_eq : D.walkLine0 γ p.1 = (γ j₀).1.1 := by unfold walkLine0; rw [dif_pos hex]
        have hℓ_eq : ℓ_P p = projLineOf p.1 (D.walkLine0 γ p.1) := by
          rw [hline0_eq]; exact hcond.2 j₀ p hj₀
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hp_pr := D.mem_P_all_prime p.2
        have hiff : ℓ_P p = projLineOf p.1 (D.walkZ γ j) ↔
            (p.1 : ℤ) ∣ det2 (D.walkLine0 γ p.1) (D.walkZ γ j) := by
          rw [hℓ_eq]
          exact (dvd_det2_iff_projLineOf_eq hp_pr
            (primitive_nonzero_mod_prime hp_pr (by rw [hline0_eq]; exact D.hZ_prim _ (γ j₀).1.2))
            (primitive_nonzero_mod_prime hp_pr (D.hZ_prim _ (γ j).1.2))).symm
        by_cases h : ℓ_P p = projLineOf p.1 (D.walkZ γ j)
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (mt hiff.mpr h)]
      · -- Unlisted primes match `∏ q ∈ walkUp γ, (1 - walkHAt ... q uv)`!
        refine Finset.prod_bij (fun p _ => p.1)
          (fun p hp => Finset.mem_sdiff.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩)
          (fun p₁ _ p₂ _ h => Subtype.ext h)
          (fun q hq => ⟨⟨q, (Finset.mem_sdiff.mp hq).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hq).2⟩, rfl⟩) ?_
        intro p hp
        have hnotl : p.1 ∉ D.walkListedPrimes γ := (Finset.mem_filter.mp hp).2
        have hfilt_univ : (Finset.univ : Finset (Fin (2 * R + 1))).filter
            (fun j => p.1 ∉ D.primesOf (γ j).2) = Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          intro hmem; exact hnotl (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem⟩)
        rw [hfilt_univ]
        unfold walkHAt walkH
        rw [dif_pos ⟨hu, hcop⟩, sub_sub_cancel]
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hp_pr := D.mem_P_all_prime p.2
        have hpN : Nat.Coprime p.1 (D.N : ℤ).natAbs := by simpa [Int.natAbs_natCast] using D.mem_P_all_copN p.2
        have hiff := hitsLine_iff_rowLineOf_eq_projLineOf hp_pr
          (completion_first_row_nonzero_mod_prime hp_pr hpN hu hcop)
          (primitive_nonzero_mod_prime hp_pr (D.hZ_prim _ (γ j).1.2))
        dsimp only [walkZ] at hiff ⊢
        by_cases h : ℓ_P p = projLineOf p.1 (γ j).1.1
        · rw [if_pos h, if_pos (hiff.mpr h)]
        · rw [if_neg h, if_neg (mt hiff.mp h)]
    rw [hsplit]
  · rw [if_neg hcond, if_neg (mt hmem_iff.mpr hcond)]
    simp

/-- Exact uniform expectation over `ℓ_p : Option (ZMod p)` of the unlisted damping factor
equals `1 - walkExpH z c ρ p`. -/
lemma avg_unlisted_damping_eq_one_sub_walkExpH {R p : ℕ} (hp : Nat.Prime p)
    (z : Fin (2 * R + 1) → ℤ × ℤ) (c : Fin (2 * R + 1) → ℝ)
    (hz_prim : ∀ j, Int.gcd (z j).1 (z j).2 = 1) (ρ : ℝ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    ((p : ℝ) + 1)⁻¹ *
      ∑ ℓ_p : Option (ZMod p),
        ρ ^ (∑ j : Fin (2 * R + 1), if ℓ_p = projLineOf p (z j) then c j else 0) =
      1 - walkExpH z c ρ p := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hcard : (Fintype.card (Option (ZMod p)) : ℝ) = (p : ℝ) + 1 := by
    rw [Fintype.card_option, ZMod.card]; push_cast; ring
  -- Rewrite `ρ ^ (...) = 1 - (1 - ρ ^ (...))` and sum `(1 - ρ ^ (...))` over `ℓ_p`!
  have hsum_diff :
      ∑ ℓ_p : Option (ZMod p),
          (1 - ρ ^ (∑ j : Fin (2 * R + 1), if ℓ_p = projLineOf p (z j) then c j else 0)) =
        ∑ r ∈ walkReps z p, walkRepWeight z c ρ p r := by
    -- Image of `walkReps z p` under `r ↦ projLineOf p (z r)` is injective and captures all nonzero terms!
    have hinj : Set.InjOn (fun r : Fin (2 * R + 1) => projLineOf p (z r)) (walkReps z p : Set (Fin (2 * R + 1))) := by
      intro r₁ hr₁ r₂ hr₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdvd := (dvd_det2_iff_projLineOf_eq hp
          (primitive_nonzero_mod_prime hp (hz_prim r₁))
          (primitive_nonzero_mod_prime hp (hz_prim r₂))).mpr heq
        exact (Finset.mem_filter.mp hr₂).2 r₁ hlt hdvd
      · have hdvd := (dvd_det2_iff_projLineOf_eq hp
          (primitive_nonzero_mod_prime hp (hz_prim r₂))
          (primitive_nonzero_mod_prime hp (hz_prim r₁))).mpr heq.symm
        exact (Finset.mem_filter.mp hr₁).2 r₂ hgt hdvd
    have hzero_out : ∀ ℓ_p : Option (ZMod p),
        ℓ_p ∉ (walkReps z p).image (fun r => projLineOf p (z r)) →
        (1 - ρ ^ (∑ j : Fin (2 * R + 1), if ℓ_p = projLineOf p (z j) then c j else 0)) = 0 := by
      intro ℓ_p hnot
      have hnone : ∀ j : Fin (2 * R + 1), ℓ_p ≠ projLineOf p (z j) := by
        intro j hj
        let S_j := (Finset.univ : Finset (Fin (2 * R + 1))).filter (fun i => projLineOf p (z i) = ℓ_p)
        have hne : S_j.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩⟩
        let r₀ := S_j.min' hne
        have hr₀_eq : projLineOf p (z r₀) = ℓ_p := (Finset.mem_filter.mp (Finset.min'_mem S_j hne)).2
        have hr₀_rep : r₀ ∈ walkReps z p := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hilt hdvd => ?_⟩
          have hi_eq : projLineOf p (z i) = projLineOf p (z r₀) :=
            (dvd_det2_iff_projLineOf_eq hp
              (primitive_nonzero_mod_prime hp (hz_prim i))
              (primitive_nonzero_mod_prime hp (hz_prim r₀))).mp hdvd
          have hi_mem : i ∈ S_j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq.trans hr₀_eq⟩
          exact not_le_of_gt hilt (Finset.min'_le S_j i hi_mem)
        exact hnot (Finset.mem_image.mpr ⟨r₀, hr₀_rep, hr₀_eq⟩)
      have hsum0 : (∑ j : Fin (2 * R + 1), if ℓ_p = projLineOf p (z j) then c j else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => if_neg (hnone j))
      rw [hsum0, Real.rpow_zero, sub_self]
    calc
      ∑ ℓ_p : Option (ZMod p),
          (1 - ρ ^ (∑ j : Fin (2 * R + 1), if ℓ_p = projLineOf p (z j) then c j else 0))
          = ∑ ℓ_p ∈ (walkReps z p).image (fun r => projLineOf p (z r)),
              (1 - ρ ^ (∑ j : Fin (2 * R + 1), if ℓ_p = projLineOf p (z j) then c j else 0)) := by
            symm
            exact Finset.sum_subset (Finset.subset_univ _) (fun ℓ_p _ hnot => hzero_out ℓ_p hnot)
      _ = ∑ r ∈ walkReps z p,
            (1 - ρ ^ (∑ j : Fin (2 * R + 1), if projLineOf p (z r) = projLineOf p (z j) then c j else 0)) :=
            Finset.sum_image hinj
      _ = ∑ r ∈ walkReps z p, walkRepWeight z c ρ p r := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            unfold walkRepWeight
            congr 2
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have hiff := dvd_det2_iff_projLineOf_eq hp
              (primitive_nonzero_mod_prime hp (hz_prim r))
              (primitive_nonzero_mod_prime hp (hz_prim j))
            by_cases h : projLineOf p (z r) = projLineOf p (z j)
            · rw [if_pos h, if_pos (hiff.mpr h)]
            · rw [if_neg h, if_neg (mt hiff.mp h)]
  have hsum_eq :
      ∑ ℓ_p : Option (ZMod p),
          ρ ^ (∑ j : Fin (2 * R + 1), if ℓ_p = projLineOf p (z j) then c j else 0) =
        ((p : ℝ) + 1) - ∑ r ∈ walkReps z p, walkRepWeight z c ρ p r := by
    have h1 : (∑ _ℓ_p : Option (ZMod p), (1 : ℝ)) = (p : ℝ) + 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    have hsub := Finset.sum_sub_distrib (s := (Finset.univ : Finset (Option (ZMod p))))
      (f := fun _ => (1 : ℝ))
      (g := fun ℓ_p => ρ ^ (∑ j : Fin (2 * R + 1), if ℓ_p = projLineOf p (z j) then c j else 0))
    linarith [hsum_diff, h1, hsub]
  rw [hsum_eq]
  unfold walkExpH
  field_simp [ne_of_gt hp1_pos]

/-- **IDENTITY 2 (`paper/main.tex` line 615 — `M_R^{ref}`):**
For arbitrary `R ≥ 1` and every `p3 = (s, t₀, r')`, averaging the determinant-`N` reflected
operator moment `σ * ⟨u_{(1, 0)}, (A_{1, ℓ}^{(U s, V t₀, r')} (A_{1, ℓ}^{(U s, V t₀, r')})^*)^R u_{(1, 0)}⟩`
uniformly over `ℓ ∈ ∏_{p ∈ ⋃_i P_i^N} ℙ¹(𝔽_p)` equals the exact walk-sum integrand `M_ref p3`
of `RootToIntegral2R.root_to_integral_2R_concrete`, with `σ` and both `S` permutation weights included! -/
theorem operator_MR_ref_eq_walk_sum {R : ℕ} (hR : 1 ≤ R) (p3 : ℝ × ℝ × ℝ) :
    (((∏ p ∈ D.P_all, ((p : ℝ) + 1)⁻¹) : ℝ) : ℂ) *
      ∑ ℓ : D.LineTuple,
        (D.σ : ℂ) * ⟪rootVector D.rootFiber,
          (((D.A_op p3 ℓ).toEuclideanLin ∘ₗ (D.A_op p3 ℓ).toEuclideanLin.adjoint) ^ R)
            (rootVector D.rootFiber)⟫_ℂ =
      by
        classical
        exact ((∑ γ ∈ D.consistentWalks R,
            D.walkWeight γ * D.walkDListed γ *
              (1 / ∏ p' ∈ (D.walkS0 γ).primeFactors, ((p' : ℝ) + 1)) *
              (∏ q ∈ D.walkUp γ, (1 - walkExpH (D.walkZ γ) (vertexMult R) D.ρ q)) *
              (if D.walkG γ p3 then (1 : ℝ) else 0) : ℝ) : ℂ) := by
  classical
  -- Expand each `ℓ` via `weighted_fiber_moment_eq_closedWalks`, swap `∑_ℓ` and `∑_γ`!
  have hexp_ℓ : ∀ ℓ : D.LineTuple,
      (D.σ : ℂ) * ⟪rootVector D.rootFiber,
          (((D.A_op p3 ℓ).toEuclideanLin ∘ₗ (D.A_op p3 ℓ).toEuclideanLin.adjoint) ^ R)
            (rootVector D.rootFiber)⟫_ℂ =
        ∑ γ ∈ D.allClosedWalks R,
          if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j) then
            ((D.walkWeight γ *
                ∏ p : D.PrimeElt,
                  D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                      (fun j => p.1 ∉ D.primesOf (γ j).2),
                    if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) : ℝ) : ℂ)
          else 0 := by
    intro ℓ
    rw [weighted_fiber_moment_eq_closedWalks D.σ D.rootFiber (D.A_op p3 ℓ) R, Finset.mul_sum]
    refine Finset.sum_congr
      (by ext γ; simp only [allClosedWalks, Finset.mem_filter, Finset.mem_univ, true_and])
      (fun γ _ => D.walk_A_op_prod_eq hR p3 ℓ γ)
  simp_rw [hexp_ℓ]
  rw [Finset.sum_comm, Finset.mul_sum]
  -- Drop line-inconsistent walks: they fail `∀ j, D.lineOK ℓ (γ j)` for every `ℓ`!
  have hdrop :
      (∑ γ ∈ D.allClosedWalks R,
          (((∏ p ∈ D.P_all, ((p : ℝ) + 1)⁻¹) : ℝ) : ℂ) *
            ∑ ℓ : D.LineTuple,
              if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j) then
                ((D.walkWeight γ *
                    ∏ p : D.PrimeElt,
                      D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                          (fun j => p.1 ∉ D.primesOf (γ j).2),
                        if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) : ℝ) : ℂ)
              else 0) =
      ∑ γ ∈ D.consistentWalks R,
          (((∏ p ∈ D.P_all, ((p : ℝ) + 1)⁻¹) : ℝ) : ℂ) *
            ∑ ℓ : D.LineTuple,
              if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j) then
                ((D.walkWeight γ *
                    ∏ p : D.PrimeElt,
                      D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                          (fun j => p.1 ∉ D.primesOf (γ j).2),
                        if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) : ℝ) : ℂ)
              else 0 := by
    unfold consistentWalks
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    by_cases hc : D.isLineConsistent γ
    · rw [if_pos hc]
    · rw [if_neg hc]
      have hzero : ∀ ℓ : D.LineTuple,
          ¬ (D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j)) := by
        rintro ℓ ⟨_, hok⟩
        apply hc
        intro p j₁ j₂ h1 h2
        rw [← hok j₁ p h1, ← hok j₂ p h2]
      simp [hzero]
  rw [hdrop]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun γ hγ => ?_)
  have hcons : D.isLineConsistent γ := (Finset.mem_filter.mp hγ).2
  have hS0 := D.walkS0_props γ
  by_cases hG : D.walkG γ p3
  · rw [if_pos hG]
    -- Factor `∑_ℓ` across `p : D.PrimeElt` using `Fintype.prod_sum`!
    let f_p (p : D.PrimeElt) (ℓ_p : Option (ZMod p.1)) : ℝ :=
      ((p.1 : ℝ) + 1)⁻¹ *
        (if (∀ j : Fin (2 * R + 1), p.1 ∈ D.primesOf (γ j).2 → ℓ_p = projLineOf p.1 (D.walkZ γ j)) then
          D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
              (fun j => p.1 ∉ D.primesOf (γ j).2),
            if ℓ_p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0)
        else 0)
    have hprod_Pall : (∏ p ∈ D.P_all, ((p : ℝ) + 1)⁻¹) = ∏ p : D.PrimeElt, ((p.1 : ℝ) + 1)⁻¹ :=
      (Finset.prod_attach D.P_all (fun p => ((p : ℝ) + 1)⁻¹)).symm
    have hlhs_real :
        (((∏ p ∈ D.P_all, ((p : ℝ) + 1)⁻¹) : ℝ) : ℂ) *
          (∑ ℓ : D.LineTuple,
            if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j) then
              ((D.walkWeight γ *
                  ∏ p : D.PrimeElt,
                    D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                        (fun j => p.1 ∉ D.primesOf (γ j).2),
                      if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) : ℝ) : ℂ)
            else 0) =
        ((D.walkWeight γ * ∏ p : D.PrimeElt, ∑ ℓ_p : Option (ZMod p.1), f_p p ℓ_p : ℝ) : ℂ) := by
      have hinner :
          (∏ p ∈ D.P_all, ((p : ℝ) + 1)⁻¹) *
            (∑ ℓ : D.LineTuple,
              if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j) then
                D.walkWeight γ *
                  ∏ p : D.PrimeElt,
                    D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                        (fun j => p.1 ∉ D.primesOf (γ j).2),
                      if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0)
              else 0) =
          D.walkWeight γ * ∏ p : D.PrimeElt, ∑ ℓ_p : Option (ZMod p.1), f_p p ℓ_p := by
        rw [Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun ℓ _ => ?_)
        rw [hprod_Pall]
        have hcond_iff : (D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j)) ↔
            ∀ p : D.PrimeElt, ∀ j : Fin (2 * R + 1),
              p.1 ∈ D.primesOf (γ j).2 → ℓ p = projLineOf p.1 (D.walkZ γ j) := by
          simp only [hG, true_and, lineOK, walkZ]
          exact ⟨fun h p j hpj => h j p hpj, fun h j p hpj => h p j hpj⟩
        by_cases hall : ∀ p : D.PrimeElt, ∀ j : Fin (2 * R + 1),
            p.1 ∈ D.primesOf (γ j).2 → ℓ p = projLineOf p.1 (D.walkZ γ j)
        · rw [if_pos (hcond_iff.mpr hall)]
          have hfp_eq : ∏ p : D.PrimeElt, f_p p (ℓ p) =
              (∏ p : D.PrimeElt, ((p.1 : ℝ) + 1)⁻¹) *
                ∏ p : D.PrimeElt,
                  D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                      (fun j => p.1 ∉ D.primesOf (γ j).2),
                    if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl (fun p _ => ?_)
            dsimp only [f_p]; rw [if_pos (hall p)]
          rw [hfp_eq]; ring
        · rw [if_neg (mt hcond_iff.mp hall), mul_zero]
          push Not at hall
          rcases hall with ⟨p₀, hp₀⟩
          have hf0 : f_p p₀ (ℓ p₀) = 0 := by
            dsimp only [f_p]
            rw [if_neg (fun h => by rcases hp₀ with ⟨j, hj, hne⟩; exact hne (h j hj)), mul_zero]
          rw [Finset.prod_eq_zero (Finset.mem_univ p₀) hf0, mul_zero]
      have hcast :
          (∑ ℓ : D.LineTuple,
              if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j) then
                ((D.walkWeight γ *
                    ∏ p : D.PrimeElt,
                      D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                          (fun j => p.1 ∉ D.primesOf (γ j).2),
                        if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) : ℝ) : ℂ)
              else 0) =
            ((∑ ℓ : D.LineTuple,
              if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j) then
                D.walkWeight γ *
                  ∏ p : D.PrimeElt,
                    D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                        (fun j => p.1 ∉ D.primesOf (γ j).2),
                      if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0)
              else 0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun ℓ _ => by split_ifs <;> simp)
      rw [hcast, ← Complex.ofReal_mul, hinner]
    rw [hlhs_real]
    congr 1
    rw [mul_one]
    -- Split `∏ p : D.PrimeElt, ∑ ℓ_p, f_p p ℓ_p` into listed (`walkListedPrimes γ`) and unlisted (`walkUp γ`)!
    have hunion : (Finset.univ : Finset D.PrimeElt) =
        (Finset.univ.filter (fun p : D.PrimeElt => p.1 ∈ D.walkListedPrimes γ)) ∪
        (Finset.univ.filter (fun p : D.PrimeElt => p.1 ∉ D.walkListedPrimes γ)) := by
      ext p; simp [em]
    have hdisj_u : Disjoint
        (Finset.univ.filter (fun p : D.PrimeElt => p.1 ∈ D.walkListedPrimes γ))
        (Finset.univ.filter (fun p : D.PrimeElt => p.1 ∉ D.walkListedPrimes γ)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hunion, Finset.prod_union hdisj_u]
    have hlisted_prod :
        (∏ p ∈ Finset.univ.filter (fun p : D.PrimeElt => p.1 ∈ D.walkListedPrimes γ),
            ∑ ℓ_p : Option (ZMod p.1), f_p p ℓ_p) =
          D.walkDListed γ * (1 / ∏ p' ∈ (D.walkS0 γ).primeFactors, ((p' : ℝ) + 1)) := by
      rw [hS0.2.2.2.2.1, one_div, ← Finset.prod_inv_distrib]
      unfold walkDListed
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_bij (fun p _ => p.1) (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p₁ _ p₂ _ h => Subtype.ext h)
        (fun q hq => ⟨⟨q, hS0.1 hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩) ?_
      intro p hp
      have hpl : p.1 ∈ D.walkListedPrimes γ := (Finset.mem_filter.mp hp).2
      have hex : ∃ j : Fin (2 * R + 1), p.1 ∈ D.primesOf (γ j).2 := by
        rcases Finset.mem_biUnion.mp hpl with ⟨j, _, hj⟩; exact ⟨j, hj⟩
      let j₀ := Classical.choose hex
      have hj₀ : p.1 ∈ D.primesOf (γ j₀).2 := Classical.choose_spec hex
      have hline0_eq : D.walkLine0 γ p.1 = (γ j₀).1.1 := by unfold walkLine0; rw [dif_pos hex]
      let ℓ₀ : Option (ZMod p.1) := projLineOf p.1 (D.walkLine0 γ p.1)
      rw [Finset.sum_eq_single ℓ₀]
      · dsimp only [f_p]
        have hall0 : ∀ j : Fin (2 * R + 1), p.1 ∈ D.primesOf (γ j).2 → ℓ₀ = projLineOf p.1 (D.walkZ γ j) := by
          intro j hj; dsimp only [ℓ₀]; rw [hline0_eq]; exact hcons p j₀ j hj₀ hj
        rw [if_pos hall0, mul_comm]
        congr 2
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hp_pr := D.mem_P_all_prime p.2
        have hiff : ℓ₀ = projLineOf p.1 (D.walkZ γ j) ↔
            (p.1 : ℤ) ∣ det2 (D.walkLine0 γ p.1) (D.walkZ γ j) :=
          (dvd_det2_iff_projLineOf_eq hp_pr
            (primitive_nonzero_mod_prime hp_pr (by rw [hline0_eq]; exact D.hZ_prim _ (γ j₀).1.2))
            (primitive_nonzero_mod_prime hp_pr (D.hZ_prim _ (γ j).1.2))).symm
        by_cases h : ℓ₀ = projLineOf p.1 (D.walkZ γ j)
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (mt hiff.mpr h)]
      · intro ℓ_p _ hne
        dsimp only [f_p]
        have hnot : ¬ ∀ j : Fin (2 * R + 1), p.1 ∈ D.primesOf (γ j).2 → ℓ_p = projLineOf p.1 (D.walkZ γ j) := by
          intro hall
          have h1 := hall j₀ hj₀
          exact hne (h1.trans (by dsimp only [ℓ₀]; rw [hline0_eq]; rfl))
        rw [if_neg hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ ℓ₀) h
    have hunlisted_prod :
        (∏ p ∈ Finset.univ.filter (fun p : D.PrimeElt => p.1 ∉ D.walkListedPrimes γ),
            ∑ ℓ_p : Option (ZMod p.1), f_p p ℓ_p) =
          ∏ q ∈ D.walkUp γ, (1 - walkExpH (D.walkZ γ) (vertexMult R) D.ρ q) := by
      refine Finset.prod_bij (fun p _ => p.1)
        (fun p hp => Finset.mem_sdiff.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩)
        (fun p₁ _ p₂ _ h => Subtype.ext h)
        (fun q hq => ⟨⟨q, (Finset.mem_sdiff.mp hq).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hq).2⟩, rfl⟩) ?_
      intro p hp
      have hnotl : p.1 ∉ D.walkListedPrimes γ := (Finset.mem_filter.mp hp).2
      have hfilt_univ : (Finset.univ : Finset (Fin (2 * R + 1))).filter
          (fun j => p.1 ∉ D.primesOf (γ j).2) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro hmem; exact hnotl (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem⟩)
      have hfp_simp : ∀ ℓ_p : Option (ZMod p.1),
          f_p p ℓ_p = ((p.1 : ℝ) + 1)⁻¹ *
            D.ρ ^ (∑ j : Fin (2 * R + 1), if ℓ_p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) := by
        intro ℓ_p
        dsimp only [f_p]
        have hvac : ∀ j : Fin (2 * R + 1), p.1 ∈ D.primesOf (γ j).2 → ℓ_p = projLineOf p.1 (D.walkZ γ j) :=
          fun j hmem => absurd (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem⟩) hnotl
        rw [if_pos hvac, hfilt_univ]
      simp_rw [hfp_simp]
      rw [← Finset.mul_sum]
      exact avg_unlisted_damping_eq_one_sub_walkExpH (D.mem_P_all_prime p.2)
        (D.walkZ γ) (vertexMult R) (fun j => D.hZ_prim _ (γ j).1.2) D.ρ
    rw [hlisted_prod, hunlisted_prod]; ring
  · rw [if_neg hG]
    have hzero : ∀ ℓ : D.LineTuple,
        ¬ (D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j)) := fun _ h => hG h.1
    simp [hzero]

/-!
## Section 4: Exact Memory-History Bridge & Deriving `hM_bd` for `RootToIntegral2R` at `K = 26`
-/

/-- The real-valued walk integrand `M_ref_walk R p3` appearing in both `operator_MR_ref_eq_walk_sum`
and `RootToIntegral2R.root_to_integral_2R_concrete`. -/
def M_ref_walk (R : ℕ) (p3 : ℝ × ℝ × ℝ) : ℝ := by
  classical
  exact ∑ γ ∈ D.consistentWalks R,
    D.walkWeight γ * D.walkDListed γ *
      (1 / ∏ p' ∈ (D.walkS0 γ).primeFactors, ((p' : ℝ) + 1)) *
      (∏ q ∈ D.walkUp γ, (1 - walkExpH (D.walkZ γ) (vertexMult R) D.ρ q)) *
      (if D.walkG γ p3 then (1 : ℝ) else 0)

/-- The real-valued arithmetic root sum `F_R_walk R uv` appearing in both `operator_FR_eq_walk_sum`
and `RootToIntegral2R.root_to_integral_2R_concrete`. -/
def F_R_walk (R : ℕ) (uv : ℕ × ℕ) : ℝ := by
  classical
  exact ∑ γ ∈ D.consistentWalks R,
    D.walkWeight γ * D.walkDListed γ *
      (if uv ∈ cor32RegionRoots D.U D.V (D.N : ℤ) (D.walkS0 γ) (D.walkLine0 γ) (D.walkG γ) then (1 : ℝ) else 0) *
      ∏ q ∈ D.walkUp γ, (1 - walkHAt (D.walkZ γ) (vertexMult R) D.ρ (D.N : ℤ) q uv)

/-- Listed prime `Finset D.PrimeElt` at each vertex `j` of a walk `γ`. -/
def walkLists {R : ℕ} (γ : Fin (2 * R + 1) → D.State) (j : Fin (2 * R + 1)) : Finset D.PrimeElt :=
  (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.primesOf (γ j).2)

/-- Punctured-band vertex damping decrement `η'_j = 1 - ρ^{c_j}` (`paper/main.tex` line 647). -/
def eta' (R : ℕ) (j : Fin (2 * R + 1)) : ℝ :=
  1 - D.ρ ^ (vertexMult R j)

/-- Unit band mass `V_p ∈ ℝˣ` for each band prime `p ∈ ⋃_i P_i^N`. -/
def V_primeUnit (p : D.PrimeElt) : ℝˣ :=
  Units.mk0 (D.V_band (D.bandOf p)) (ne_of_gt (D.hV_band_pos (D.bandOf p)))

/-- Pure geometric walk weight (excluding `σ` and the `2R` factors of `∏_i (V_i^N)^{-1}`),
including the `walkG γ p3` cutoff and all `S` permutation weights. -/
def pureGeomWalkWeight (R : ℕ) (p3 : ℝ × ℝ × ℝ) (γ : Fin (2 * R + 1) → D.State) : ℝ := by
  classical
  exact (∏ m : Fin R,
      (D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
       D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩))) *
    (if D.walkG γ p3 then (1 : ℝ) else 0)

/-- If `symPureGeomKernel s t ≠ 0`, then `primesOf t.2 \ primesOf s.2` contains exactly one prime
in each band `i : Fin K`, and symmetrically `primesOf s.2 \ primesOf t.2` contains exactly one
prime in each band `i : Fin K`. -/
lemma entering_band_product_of_edgeCompat {p q : D.PrimeList} (h : D.EdgeCompat p q) :
    (∏ r ∈ (Finset.univ : Finset D.PrimeElt).filter (fun r => r.1 ∈ D.primesOf q ∧ r.1 ∉ D.primesOf p),
        (((D.V_primeUnit r)⁻¹ : ℝˣ) : ℝ)) = (∏ i : Fin K, (D.V_band i)⁻¹) ∧
    (∏ r ∈ (Finset.univ : Finset D.PrimeElt).filter (fun r => r.1 ∈ D.primesOf p ∧ r.1 ∉ D.primesOf q),
        (((D.V_primeUnit r)⁻¹ : ℝˣ) : ℝ)) = (∏ i : Fin K, (D.V_band i)⁻¹) := by
  -- Helper: show the filtered `PrimeElt` set is the image of `i ↦ last entry in band i`!
  have hdiff_q : (Finset.univ : Finset D.PrimeElt).filter
      (fun r => r.1 ∈ D.primesOf q ∧ r.1 ∉ D.primesOf p) =
      (Finset.univ : Finset (Fin K)).image (fun i => ⟨(q.1 i (Fin.last J)).1,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (q.1 i (Fin.last J)).2⟩⟩) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hq, hnp⟩
      rcases Finset.mem_biUnion.mp hq with ⟨i, _, hqi⟩
      rcases Finset.mem_image.mp hqi with ⟨j, _, hj⟩
      refine ⟨i, Subtype.ext ?_⟩
      by_cases hlast : j = Fin.last J
      · rw [← hlast, hj]
      · exfalso
        have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun heq => hlast (Fin.ext heq); omega
        let j' : Fin J := ⟨j.1, hlt⟩
        have hcast : j'.castSucc = j := Fin.ext rfl
        have heq_p := (h i).1 j'
        rw [hcast] at heq_p
        apply hnp
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩
        rw [heq_p, hj]
    · rintro ⟨i, rfl⟩
      refine ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨Fin.last J, Finset.mem_univ _, rfl⟩⟩, ?_⟩
      intro hp_mem
      rcases Finset.mem_biUnion.mp hp_mem with ⟨i', _, hpi'⟩
      rcases Finset.mem_image.mp hpi' with ⟨j, _, hj⟩
      have hii' : i' = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (D.hP_disj hne) (p.1 i' j).2 (hj.symm ▸ (q.1 i (Fin.last J)).2)
      subst i'
      by_cases hlast : j = Fin.last J
      · rw [hlast] at hj
        exact (h i).2 (Subtype.ext hj.symm)
      · have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun heq => hlast (Fin.ext heq); omega
        let j' : Fin J := ⟨j.1, hlt⟩
        have hcast : j'.castSucc = j := Fin.ext rfl
        have heq_q := (h i).1 j'
        rw [hcast] at heq_q
        have hqlast : q.1 i j = q.1 i (Fin.last J) := by rw [← heq_q]; exact Subtype.ext hj
        exact hlast (q.2 i hqlast)
  have hdiff_p : (Finset.univ : Finset D.PrimeElt).filter
      (fun r => r.1 ∈ D.primesOf p ∧ r.1 ∉ D.primesOf q) =
      (Finset.univ : Finset (Fin K)).image (fun i => ⟨(p.1 i (Fin.last J)).1,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (p.1 i (Fin.last J)).2⟩⟩) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hp, hnq⟩
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
      rcases Finset.mem_image.mp hpi with ⟨j, _, hj⟩
      refine ⟨i, Subtype.ext ?_⟩
      by_cases hlast : j = Fin.last J
      · rw [← hlast, hj]
      · exfalso
        have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun heq => hlast (Fin.ext heq); omega
        let j' : Fin J := ⟨j.1, hlt⟩
        have hcast : j'.castSucc = j := Fin.ext rfl
        have heq_q := (h i).1 j'
        rw [hcast] at heq_q
        apply hnq
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩
        rw [← heq_q, hj]
    · rintro ⟨i, rfl⟩
      refine ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨Fin.last J, Finset.mem_univ _, rfl⟩⟩, ?_⟩
      intro hq_mem
      rcases Finset.mem_biUnion.mp hq_mem with ⟨i', _, hqi'⟩
      rcases Finset.mem_image.mp hqi' with ⟨j, _, hj⟩
      have hii' : i' = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (D.hP_disj hne) (q.1 i' j).2 (hj.symm ▸ (p.1 i (Fin.last J)).2)
      subst i'
      by_cases hlast : j = Fin.last J
      · rw [hlast] at hj
        exact (h i).2 (Subtype.ext hj)
      · have hlt : j.1 < J := by have := j.2; have : j.1 ≠ J := fun heq => hlast (Fin.ext heq); omega
        let j' : Fin J := ⟨j.1, hlt⟩
        have hcast : j'.castSucc = j := Fin.ext rfl
        have heq_p := (h i).1 j'
        rw [hcast] at heq_p
        have hplast : p.1 i j = p.1 i (Fin.last J) := by rw [heq_p]; exact Subtype.ext hj
        exact hlast (p.2 i hplast)
  constructor
  · rw [hdiff_q, Finset.prod_image]
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      have hbi : D.bandOf ⟨(q.1 i (Fin.last J)).1,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (q.1 i (Fin.last J)).2⟩⟩ = i :=
        D.bandOf_eq_of_mem (q.1 i (Fin.last J)).2
      simp [V_primeUnit, hbi]
    · intro i₁ _ i₂ _ heq
      by_contra hne
      have hval : (q.1 i₁ (Fin.last J)).1 = (q.1 i₂ (Fin.last J)).1 := congrArg Subtype.val heq
      exact Finset.disjoint_left.mp (D.hP_disj hne) (q.1 i₁ (Fin.last J)).2 (hval ▸ (q.1 i₂ (Fin.last J)).2)
  · rw [hdiff_p, Finset.prod_image]
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      have hbi : D.bandOf ⟨(p.1 i (Fin.last J)).1,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (p.1 i (Fin.last J)).2⟩⟩ = i :=
        D.bandOf_eq_of_mem (p.1 i (Fin.last J)).2
      simp [V_primeUnit, hbi]
    · intro i₁ _ i₂ _ heq
      by_contra hne
      have hval : (p.1 i₁ (Fin.last J)).1 = (p.1 i₂ (Fin.last J)).1 := congrArg Subtype.val heq
      exact Finset.disjoint_left.mp (D.hP_disj hne) (p.1 i₁ (Fin.last J)).2 (hval ▸ (p.1 i₂ (Fin.last J)).2)

open Classical in
/-- Exact entering-prime normalization identity along any surviving walk (`paper/main.tex` §4.4–4.5):
`σ * (∏_i (V_i^N)^{-1})^{2R} = ∏_{j=0}^{2R} ∏_{p ∈ enteringPrimes (walkLists γ) j} (V_p)^{-1}`. -/
lemma walkWeight_eq_enteringPrimes_mul_pure {R : ℕ} (p3 : ℝ × ℝ × ℝ)
    (γ : Fin (2 * R + 1) → D.State) :
    D.walkWeight γ * (if D.walkG γ p3 then (1 : ℝ) else 0) =
      D.pureGeomWalkWeight R p3 γ *
        ∏ j : Fin (2 * R + 1), ∏ p ∈ enteringPrimes (D.walkLists γ) j,
          (((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ) := by
  classical
  by_cases hnz : D.pureGeomWalkWeight R p3 γ = 0
  · unfold pureGeomWalkWeight at hnz
    unfold walkWeight symGeomKernel pureGeomWalkWeight
    have h0 : (∏ m : Fin R,
        (D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
         D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩))) *
        (if D.walkG γ p3 then (1 : ℝ) else 0) = 0 := hnz
    have hfactor :
        (D.σ * ∏ m : Fin R,
            ((∏ i : Fin K, (D.V_band i)⁻¹) * D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
             ((∏ i : Fin K, (D.V_band i)⁻¹) * D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)))) *
          (if D.walkG γ p3 then (1 : ℝ) else 0) =
        D.σ * (∏ i : Fin K, (D.V_band i)⁻¹) ^ (2 * R) *
          ((∏ m : Fin R,
            (D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
             D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩))) *
            (if D.walkG γ p3 then (1 : ℝ) else 0)) := by
      have hprod :
          (∏ m : Fin R,
            ((∏ i : Fin K, (D.V_band i)⁻¹) * D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
             ((∏ i : Fin K, (D.V_band i)⁻¹) * D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)))) =
          (∏ i : Fin K, (D.V_band i)⁻¹) ^ (2 * R) *
            ∏ m : Fin R,
              (D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
               D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)) := by
        have hstep : ∀ m : Fin R,
            (∏ i : Fin K, (D.V_band i)⁻¹) * D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
              ((∏ i : Fin K, (D.V_band i)⁻¹) * D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)) =
            (∏ i : Fin K, (D.V_band i)⁻¹) ^ 2 *
              (D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
               D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)) := fun _ => by ring
        simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      rw [hprod]; ring
    rw [hfactor, h0, mul_zero, zero_mul]
  · -- Nonzero `pureGeomWalkWeight`: every edge `(2m, 2m+1)` and `(2m+2, 2m+1)` has a compatible permutation pair!
    have hfactor :
        D.walkWeight γ * (if D.walkG γ p3 then (1 : ℝ) else 0) =
          D.pureGeomWalkWeight R p3 γ * (D.σ * (∏ i : Fin K, (D.V_band i)⁻¹) ^ (2 * R)) := by
      unfold walkWeight symGeomKernel pureGeomWalkWeight
      have hstep : ∀ m : Fin R,
          (∏ i : Fin K, (D.V_band i)⁻¹) * D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
            ((∏ i : Fin K, (D.V_band i)⁻¹) * D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)) =
          (∏ i : Fin K, (D.V_band i)⁻¹) ^ 2 *
            (D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
             D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩)) := fun _ => by ring
      simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      ring
    rw [hfactor]
    congr 1
    -- Split `∏ j : Fin (2 * R + 1)` into `j = 0` (`= D.σ`) and `j = k.succ` (`= ∏_i V_i⁻¹` each)!
    rw [Fin.prod_univ_succ]
    have h0_eq : (∏ p ∈ enteringPrimes (D.walkLists γ) 0, (((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)) = D.σ := by
      have hent0 : enteringPrimes (D.walkLists γ) 0 = D.walkLists γ 0 := by
        ext p; simp [enteringPrimes]
      rw [hent0]
      unfold walkLists σ
      have hbi : (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.primesOf (γ 0).2) =
          ((Finset.univ : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin (J + 1)))).image
            (fun ij => ⟨((γ 0).2.1 ij.1 ij.2).1,
              Finset.mem_biUnion.mpr ⟨ij.1, Finset.mem_univ _, ((γ 0).2.1 ij.1 ij.2).2⟩⟩) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_product, Prod.exists, primesOf, Finset.mem_biUnion]
        constructor
        · rintro ⟨i, j, hj⟩; exact ⟨i, j, Subtype.ext hj⟩
        · rintro ⟨i, j, rfl⟩; exact ⟨i, j, rfl⟩
      rw [hbi, Finset.prod_image]
      · rw [Finset.prod_product]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have hconst : ∀ j : Fin (J + 1),
            (((D.V_primeUnit ⟨((γ 0).2.1 i j).1,
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ((γ 0).2.1 i j).2⟩⟩)⁻¹ : ℝˣ) : ℝ) =
            (D.V_band i)⁻¹ := by
          intro j
          have hbi' : D.bandOf ⟨((γ 0).2.1 i j).1,
              Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ((γ 0).2.1 i j).2⟩⟩ = i :=
            D.bandOf_eq_of_mem ((γ 0).2.1 i j).2
          simp [V_primeUnit, hbi']
        simp [hconst]
      · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
        have hval : ((γ 0).2.1 i₁ j₁).1 = ((γ 0).2.1 i₂ j₂).1 := congrArg Subtype.val heq
        have hii : i₁ = i₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (D.hP_disj hne) ((γ 0).2.1 i₁ j₁).2 (hval ▸ ((γ 0).2.1 i₂ j₂).2)
        subst hii
        exact Prod.ext rfl ((γ 0).2.2 i₁ (Subtype.ext hval))
    have hsucc_eq : ∀ k : Fin (2 * R),
        (∏ p ∈ enteringPrimes (D.walkLists γ) k.succ, (((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)) =
          ∏ i : Fin K, (D.V_band i)⁻¹ := by
      intro k
      have hent : enteringPrimes (D.walkLists γ) k.succ =
          (Finset.univ : Finset D.PrimeElt).filter
            (fun r => r.1 ∈ D.primesOf (γ k.succ).2 ∧ r.1 ∉ D.primesOf (γ k.castSucc).2) := by
        ext r
        simp only [enteringPrimes, walkLists, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hr, hall⟩
          exact ⟨hr, fun hprev => hall k.castSucc hprev (by simp)⟩
        · rintro ⟨hr, hnp⟩
          refine ⟨hr, fun i hi heq => ?_⟩
          have hik : i = k.castSucc := Fin.ext (by simp at heq ⊢; omega)
          exact hnp (hik ▸ hi)
      rw [hent]
      -- Extract a compatible permutation pair from `pureGeomWalkWeight ≠ 0`!
      have hprod_nz : (∏ m : Fin R,
          (D.symPureGeomKernel (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
           D.symPureGeomKernel (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩))) ≠ 0 := by
        intro h0; apply hnz; unfold pureGeomWalkWeight; rw [h0, zero_mul]
      have hstep_nz := fun m : Fin R => Finset.prod_ne_zero_iff.mp hprod_nz m (Finset.mem_univ m)
      have hex_compat : ∀ s t : D.State, D.symPureGeomKernel s t ≠ 0 →
          ∃ σ₁ σ₂ : PermK K J, D.EdgeCompat (D.permAct σ₁ s.2) (D.permAct σ₂ t.2) := by
        intro s t hst
        by_contra hall
        push Not at hall
        apply hst
        unfold symPureGeomKernel
        have h0 : ∀ σ₁ σ₂ : PermK K J, D.pureGeomKernel (s.1, D.permAct σ₁ s.2) (t.1, D.permAct σ₂ t.2) = 0 := by
          intro σ₁ σ₂; unfold pureGeomKernel; rw [if_neg (fun h => hall σ₁ σ₂ h.1)]
        simp [h0]
      let m : Fin R := ⟨k.1 / 2, by omega⟩
      by_cases heven : k.1 % 2 = 0
      · have h1 : k.castSucc = ⟨2 * m.1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
        have h2 : k.succ = ⟨2 * m.1 + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
        rw [h1, h2]
        obtain ⟨σ₁, σ₂, hcompat⟩ := hex_compat _ _ (left_ne_zero_of_mul (hstep_nz m))
        have hres := (D.entering_band_product_of_edgeCompat hcompat).1
        simpa [D.primesOf_permAct] using hres
      · have h1 : k.castSucc = ⟨2 * m.1 + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
        have h2 : k.succ = ⟨2 * m.1 + 2, by omega⟩ := Fin.ext (by dsimp [m]; omega)
        rw [h1, h2]
        obtain ⟨σ₁, σ₂, hcompat⟩ := hex_compat _ _ (right_ne_zero_of_mul (hstep_nz m))
        have hres := (D.entering_band_product_of_edgeCompat hcompat).2
        simpa [D.primesOf_permAct] using hres
    rw [h0_eq, Finset.prod_congr rfl (fun k _ => hsucc_eq k), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]

/-- **IDENTITY 3 (`M_R^{ref} = (∏_p b'_p) * ⟨b, G_0 O_0 ⋯ G_{2R} b⟩_distinct`):**
Connects the EXACT `M_ref_walk R p3` integrand (equated to `M_R^{ref}` in `operator_MR_ref_eq_walk_sum`
and consumed by `RootToIntegral2R.root_to_integral_2R_concrete`) directly to
`ReturnMomentHistory.reflectedReturnMoment_eq_distinctMatrixElement` for arbitrary `R ≥ 1`
and any Schur gauge `ϑ : ℝˣ`! -/
theorem operator_MR_ref_eq_distinctMatrixElement {R : ℕ} (hR : 1 ≤ R)
    (p3 : ℝ × ℝ × ℝ) (ϑ : ℝˣ)
    (hgap : ∀ p : D.PrimeElt, ((p.1 : ℝ) + 1) ≠ ∑ j : Fin (2 * R + 1), D.eta' R j) :
    let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
    let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
    D.M_ref_walk R p3 =
      (∏ p : D.PrimeElt, bp' p) *
        ∑ γ ∈ D.allClosedWalks R,
          D.pureGeomWalkWeight R p3 γ *
            globalDistinctMatrixElement (D.walkLists γ)
              (fun p j => projLineOf p.1 (D.walkZ γ j)) (D.eta' R) D.V_primeUnit ν ϑ := by
  classical
  intro bp' ν
  have hcard : ∀ p : D.PrimeElt, (Fintype.card (Option (ZMod p.1)) : ℝ) = (p.1 : ℝ) + 1 := by
    intro p; rw [Fintype.card_option, ZMod.card]; push_cast; ring
  have hC_ne : ∀ p : D.PrimeElt, (Fintype.card (Option (ZMod p.1)) : ℝ) ≠ 0 := fun p => by
    rw [hcard p]; positivity
  have hgap' : ∀ p : D.PrimeElt, (Fintype.card (Option (ZMod p.1)) : ℝ) ≠ ∑ j : Fin (2 * R + 1), D.eta' R j :=
    fun p => by rw [hcard p]; exact hgap p
  have hhist := reflectedReturnMoment_eq_distinctMatrixElement
    (walks := D.allClosedWalks R) (listsOf := D.walkLists)
    (zOf := fun γ p j => projLineOf p.1 (D.walkZ γ j))
    (geomWeight := D.pureGeomWalkWeight R p3) (η := D.eta' R)
    (V := D.V_primeUnit) (ϑ := ϑ) hC_ne hgap'
  simp_rw [hcard] at hhist
  rw [← hhist]
  -- Now show `D.M_ref_walk R p3` equals the LHS of `hhist` via `operator_MR_ref_eq_walk_sum`!
  apply Complex.ofReal_injective
  unfold M_ref_walk
  rw [← D.operator_MR_ref_eq_walk_sum hR p3]
  -- Expand LHS of `operator_MR_ref_eq_walk_sum` using `weighted_fiber_moment_eq_closedWalks` + `walk_A_op_prod_eq`!
  have hexp_ℓ : ∀ ℓ : D.LineTuple,
      (D.σ : ℂ) * ⟪rootVector D.rootFiber,
          (((D.A_op p3 ℓ).toEuclideanLin ∘ₗ (D.A_op p3 ℓ).toEuclideanLin.adjoint) ^ R)
            (rootVector D.rootFiber)⟫_ℂ =
        ∑ γ ∈ D.allClosedWalks R,
          if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j) then
            ((D.walkWeight γ *
                ∏ p : D.PrimeElt,
                  D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                      (fun j => p.1 ∉ D.primesOf (γ j).2),
                    if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) : ℝ) : ℂ)
          else 0 := by
    intro ℓ
    rw [weighted_fiber_moment_eq_closedWalks D.σ D.rootFiber (D.A_op p3 ℓ) R, Finset.mul_sum]
    refine Finset.sum_congr
      (by ext γ; simp only [allClosedWalks, Finset.mem_filter, Finset.mem_univ, true_and])
      (fun γ _ => D.walk_A_op_prod_eq hR p3 ℓ γ)
  simp_rw [hexp_ℓ]
  rw [Finset.sum_comm, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  -- Match the `ℓ`-sum for a single walk `γ`!
  have hprod_Pall : (∏ p ∈ D.P_all, ((p : ℝ) + 1)⁻¹) = ∏ p : D.PrimeElt, ((p.1 : ℝ) + 1)⁻¹ :=
    (Finset.prod_attach D.P_all (fun p => ((p : ℝ) + 1)⁻¹)).symm
  have hsingle_real :
      (∏ p ∈ D.P_all, ((p : ℝ) + 1)⁻¹) *
        (∑ ℓ : D.LineTuple,
          if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j) then
            D.walkWeight γ *
              ∏ p : D.PrimeElt,
                D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                    (fun j => p.1 ∉ D.primesOf (γ j).2),
                  if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0)
          else 0) =
      D.pureGeomWalkWeight R p3 γ *
        ((∏ j : Fin (2 * R + 1), ∏ p ∈ enteringPrimes (D.walkLists γ) j, (((D.V_primeUnit p)⁻¹ : ℝˣ) : ℝ)) *
          ∑ ℓ : D.LineTuple, ∏ p : D.PrimeElt,
            ((p.1 : ℝ) + 1)⁻¹ *
              lineWeightAt (fun j => projLineOf p.1 (D.walkZ γ j)) (D.eta' R)
                (listedTimes (D.walkLists γ) p) (ℓ p)) := by
    rw [← mul_assoc, ← D.walkWeight_eq_enteringPrimes_mul_pure p3 γ]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [hprod_Pall]
    -- Compare the per-`(γ, ℓ)` summand with `lineWeightAt`!
    have hline_prod :
        (∏ p : D.PrimeElt,
            lineWeightAt (fun j => projLineOf p.1 (D.walkZ γ j)) (D.eta' R)
              (listedTimes (D.walkLists γ) p) (ℓ p)) =
          if ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j) then
            ∏ p : D.PrimeElt,
              D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                  (fun j => p.1 ∉ D.primesOf (γ j).2),
                if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0)
          else 0 := by
      by_cases hok : ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j)
      · rw [if_pos hok]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        unfold lineWeightAt
        have hlisted1 : (∏ j ∈ listedTimes (D.walkLists γ) p,
            (lineInd (ℓ p) (projLineOf p.1 (D.walkZ γ j)) : ℝ)) = 1 := by
          refine Finset.prod_eq_one (fun j hj => ?_)
          have hpj : p.1 ∈ D.primesOf (γ j).2 := by
            simp only [listedTimes, walkLists, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact hj
          simp [lineInd, walkZ, hok j p hpj]
        rw [hlisted1, one_mul]
        have hsdiff : Finset.univ \ listedTimes (D.walkLists γ) p =
            (Finset.univ : Finset (Fin (2 * R + 1))).filter (fun j => p.1 ∉ D.primesOf (γ j).2) := by
          ext j; simp [listedTimes, walkLists]
        rw [hsdiff, Real.rpow_sum_of_pos D.hρ0]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        unfold eta' lineInd
        by_cases hhit : ℓ p = projLineOf p.1 (D.walkZ γ j)
        · simp [hhit]
        · simp [hhit]
      · rw [if_neg hok]
        push Not at hok
        rcases hok with ⟨j₀, hnot⟩
        unfold lineOK at hnot; push Not at hnot
        rcases hnot with ⟨p₀, hp₀, hne⟩
        refine Finset.prod_eq_zero (Finset.mem_univ p₀) ?_
        unfold lineWeightAt
        have hj₀_mem : j₀ ∈ listedTimes (D.walkLists γ) p₀ := by
          simp [listedTimes, walkLists, hp₀]
        have h0 : (∏ j ∈ listedTimes (D.walkLists γ) p₀,
            (lineInd (ℓ p₀) (projLineOf p₀.1 (D.walkZ γ j)) : ℝ)) = 0 :=
          Finset.prod_eq_zero hj₀_mem (by unfold lineInd walkZ; rw [if_neg hne])
        rw [h0, zero_mul]
    rw [Finset.prod_mul_distrib, hline_prod]
    by_cases hG : D.walkG γ p3 <;> by_cases hok : ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j)
    · rw [if_pos ⟨hG, hok⟩, if_pos hG, if_pos hok, mul_one]; ring
    · simp [hG, hok]
    · simp [hG, hok]
    · simp [hG, hok]
  have hcast_lhs :
      (∑ ℓ : D.LineTuple,
          if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j) then
            ((D.walkWeight γ *
                ∏ p : D.PrimeElt,
                  D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                      (fun j => p.1 ∉ D.primesOf (γ j).2),
                    if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0) : ℝ) : ℂ)
          else 0) =
      ((∑ ℓ : D.LineTuple,
          if D.walkG γ p3 ∧ ∀ j : Fin (2 * R + 1), D.lineOK ℓ (γ j) then
            D.walkWeight γ *
              ∏ p : D.PrimeElt,
                D.ρ ^ (∑ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))).filter
                    (fun j => p.1 ∉ D.primesOf (γ j).2),
                  if ℓ p = projLineOf p.1 (D.walkZ γ j) then vertexMult R j else 0)
          else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun ℓ _ => by split_ifs <;> simp)
  rw [hcast_lhs, ← Complex.ofReal_mul, hsingle_real]

/-- **Deriving `hM_bd` for `RootToIntegral2R` at `K = 26, E_mom = 5.75, G = 5.8`:**
Starting from the EXACT operator-derived integrand `D.M_ref_walk R p3` (which equals `M_R^{ref}`
by `operator_MR_ref_eq_walk_sum` and equals `(∏_p b'_p) * ∑ geomWeight * globalDistinctMatrixElement`
by `operator_MR_ref_eq_distinctMatrixElement`), derives the pointwise bound
`∀ p3 ∈ box3, |D.M_ref_walk R p3| ≤ (3 + b_norm_sq) * L ^ (-(2 * R * 5.75))`
required as `hM_bd` in `RootToIntegral2R.discharge_hroot_le_omega27` and
`RootToIntegral2R.conservative_minor_arc_RE1_omega27_concrete`.

The hypotheses expose the EXACT three Proposition 4.4 estimates that still must be supplied for the
summed distinct-selection matrix element `∑_γ pureGeomWalkWeight γ * globalDistinctMatrixElement`:
1. `hDecomp`: decomposition of `|∑_γ pureGeomWalkWeight γ * globalDistinctMatrixElement|` into
   `M_low + M_high + E_mem` (memory truncation at cap `M_mem` + partition-identity rank split at `κ₀`),
2. `hEmem`: memory-truncation tail `E_mem ≤ L^{-2 R * 5.75}`,
3. `hHigh_sum` & `hHigh_budget`: high-rank (`κ ≥ κ₀`) geometric tail bound,
4. `hLow_sum` & `hLow_budget`: low-rank (`κ < κ₀`) operator-chain norm bound with `≤ 2κ` modified edges
   at `L^{C_*}` and `≥ 2R - 2κ` unmodified edges at `L^{-5.8}`. -/
theorem derive_hM_bd_for_rootToIntegral2R {R κ₀ κ_max : ℕ} (hR : 1 ≤ R)
    (ϑ : ℝˣ) {L C_star C_G B_card b_norm_sq q : ℝ}
    (hL : 1 ≤ L) (hCs : 0 ≤ C_star) (hCG : 0 ≤ C_G) (hB : 1 ≤ B_card)
    (hb : 0 ≤ b_norm_sq) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    -- Punctured-band positivity `0 ≤ b'_p ≤ 1` (since `∑ η'_j ≤ 2R + 1 < p + 1` on `p > exp(L^{a_min})`):
    (hbp_lt : ∀ p : D.PrimeElt, ∑ j : Fin (2 * R + 1), D.eta' R j < (p.1 : ℝ) + 1)
    -- Supplied Proposition 4.4 memory-tail, high-rank, and low-rank bounds on the exact distinct matrix element:
    (E_mem M_low M_high : ℝ × ℝ × ℝ → ℝ)
    (hDecomp : ∀ p3 ∈ box3,
      let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
      let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
      |∑ γ ∈ D.allClosedWalks R,
          D.pureGeomWalkWeight R p3 γ *
            globalDistinctMatrixElement (D.walkLists γ)
              (fun p j => projLineOf p.1 (D.walkZ γ j)) (D.eta' R) D.V_primeUnit ν ϑ| ≤
        M_low p3 + M_high p3 + E_mem p3)
    (hEmem : ∀ p3 ∈ box3, E_mem p3 ≤ L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))))
    (hHigh_sum : ∀ p3 ∈ box3, M_high p3 ≤ ∑ κ ∈ Finset.Ico κ₀ κ_max,
      L ^ (C_star * (2 * (R : ℝ) + 1)) * q ^ κ)
    (hHigh_budget : L ^ (C_star * (2 * (R : ℝ) + 1)) * q ^ κ₀ ≤ L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))))
    (hLow_sum : ∀ p3 ∈ box3, M_low p3 ≤ C_G ^ (2 * R + 1) * b_norm_sq *
      ∑ κ ∈ Finset.range κ₀, B_card ^ (2 * κ) *
        L ^ (-((5.8 : ℝ) * (2 * (R : ℝ) - 2 * (κ : ℝ))) + 2 * C_star * (κ : ℝ)))
    (hLow_budget : C_G ^ (2 * R + 1) * (κ₀ : ℝ) *
        (B_card ^ 2 * L ^ (2 * ((5.8 : ℝ) + C_star))) ^ κ₀ ≤
        L ^ (2 * (R : ℝ) * ((5.8 : ℝ) - (5.75 : ℝ)))) :
    ∀ p3 ∈ box3,
      |D.M_ref_walk R p3| ≤ (3 + b_norm_sq) * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
  intro p3 hp3
  have hgap : ∀ p : D.PrimeElt, ((p.1 : ℝ) + 1) ≠ ∑ j : Fin (2 * R + 1), D.eta' R j :=
    fun p => ne_of_gt (hbp_lt p)
  rw [D.operator_MR_ref_eq_distinctMatrixElement hR p3 ϑ hgap, abs_mul]
  -- Show `0 ≤ ∏ p, bp' p ≤ 1`!
  have hη_nn : ∀ j : Fin (2 * R + 1), 0 ≤ D.eta' R j := by
    intro j; unfold eta'
    have := Real.rpow_le_one (le_of_lt D.hρ0) D.hρ1 (vertexMult_nonneg R j)
    linarith
  have hbp_01 : ∀ p : D.PrimeElt,
      0 ≤ 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1) ∧
      1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1) ≤ 1 := by
    intro p
    have hp1 : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
    have hdiv_lt : (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1) < 1 :=
      (div_lt_one hp1).mpr (hbp_lt p)
    have hdiv_nn : 0 ≤ (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1) :=
      div_nonneg (Finset.sum_nonneg (fun j _ => hη_nn j)) (le_of_lt hp1)
    exact ⟨by linarith, by linarith⟩
  have hprod_0 : 0 ≤ ∏ p : D.PrimeElt, (1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)) :=
    Finset.prod_nonneg (fun p _ => (hbp_01 p).1)
  have hprod_1 : (∏ p : D.PrimeElt, (1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1))) ≤ 1 :=
    Finset.prod_le_one (fun p _ => (hbp_01 p).1) (fun p _ => (hbp_01 p).2)
  rw [abs_of_nonneg hprod_0]
  calc
    (∏ p : D.PrimeElt, (1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1))) *
        |∑ γ ∈ D.allClosedWalks R, _|
        ≤ 1 * |∑ γ ∈ D.allClosedWalks R, _| := mul_le_mul_of_nonneg_right hprod_1 (abs_nonneg _)
    _ = |∑ γ ∈ D.allClosedWalks R, _| := one_mul _
    _ ≤ M_low p3 + M_high p3 + E_mem p3 := hDecomp p3 hp3
    _ ≤ (3 + b_norm_sq) * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) :=
        Goldbach.ReturnMomentOperatorBounds.prop44_return_moment_assembly R κ₀ κ_max L 5.8 5.75 C_star C_G B_card b_norm_sq q
          (E_mem p3) (M_low p3) (M_high p3) hL (by norm_num) hCs hCG hB hb hq0 hq1
          (hEmem p3 hp3) (hHigh_sum p3 hp3) hHigh_budget (hLow_sum p3 hp3) hLow_budget

/-- **End-to-End Single-Dyad Operator `hroot_le` Discharge at `K = 26, E_mom = 5.75`:**
Combines `operator_FR_eq_walk_sum`, `operator_MR_ref_eq_walk_sum`, `root_to_integral_2R_concrete`,
`derive_hM_bd_for_rootToIntegral2R`, and `discharge_hroot_le_omega27` to prove that the
**actual reflected operator root sum**
`∑_{P ∈ primRoots} Re (σ * ⟨u_{(1, 0)}, (A_{1, ℓ(G_N(P))}^{(P, c'/u)} (A_{1, ℓ(G_N(P))}^{(P, c'/u)})^*)^R u_{(1, 0)}⟩)`
satisfies `hroot_le`: `≤ C_F * d₀ * X * Y * L ^ (-(2 * R * 5.75))`! -/
theorem operator_discharge_hroot_le_omega27 (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R B : ℕ} {x X L S_tot_max B_bdry_max W_env E_exp_sum E_tuple_sum C_M : ℝ},
        1 ≤ R → 1 ≤ x → 2 ≤ D.U → 2 ≤ D.V →
        x ^ ((1 : ℝ) / 5) / 2 ≤ D.U → x ^ ((1 : ℝ) / 5) / 2 ≤ D.V →
        (D.N : ℝ) ≤ C_H * D.U * D.V →
        D.U * D.V = D.d₀ * X * D.Y → 0 < X → 1 ≤ L →
        0 ≤ W_env → 0 ≤ B_bdry_max → 0 ≤ E_exp_sum → 0 ≤ E_tuple_sum → 1 ≤ S_tot_max → 0 ≤ C_M →
        (∑ γ ∈ D.consistentWalks R, |D.walkWeight γ|) ≤ W_env →
        (∀ γ ∈ D.consistentWalks R, ∀ q ∈ D.walkUp γ, walkExpH (D.walkZ γ) (vertexMult R) D.ρ q ≤ 1) →
        let M : ℕ := Nat.ceil (x ^ ((1 : ℝ) / 8000))
        (∀ γ ∈ D.consistentWalks R, ∑ q ∈ D.walkUp γ, ((2 * R + 1 : ℝ) / ((q : ℝ) + 1)) ≤ E_exp_sum) →
        (∀ γ ∈ D.consistentWalks R, ((boundaryCubes M (D.walkG γ)).card : ℝ) ≤ B_bdry_max * (M : ℝ) ^ 2) →
        (∀ γ ∈ D.consistentWalks R,
          ∑ k ∈ Finset.range (B + 1), ∑ Q ∈ (D.walkUp γ).powersetCard k,
            ((2 * R + 1 : ℝ) ^ k) * ((D.walkS0 γ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4 ≤ E_tuple_sum * S_tot_max ^ 4) →
        -- Pointwise bound on `D.M_ref_walk R` (supplied by `derive_hM_bd_for_rootToIntegral2R`):
        (∀ p3 ∈ box3, |D.M_ref_walk R p3| ≤ C_M * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ)))) →
        -- Error thresholds for Bonferroni, boundary volume (`x^{-1/8000}`), and discrepancy (`x^{-47/8000}`):
        W_env * (30 / (Real.pi ^ 2 / 6)) * (E_exp_sum ^ B / (B.factorial : ℝ)) ≤
          C_M * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) →
        W_env * (B_bdry_max / (Real.pi ^ 2 / 6)) * Real.exp E_exp_sum * x ^ (-(1 : ℝ) / 8000) ≤
          C_M * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) →
        W_env * (150 * C * E_tuple_sum * S_tot_max ^ 4 * (D.N.divisors.card : ℝ)) * x ^ (-(47 : ℝ) / 8000) ≤
          C_M * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) →
        let primRoots : Finset (ℕ × ℕ) :=
          cor32RootSet D.U D.V (D.N : ℤ) 1 (fun _ => (1, 0))
            (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)
        ∑ uv ∈ primRoots.attach,
          (let huc := (Finset.mem_filter.mp uv.2).2.2.2
           let hu : 1 ≤ uv.1.1 := Classical.choose huc
           let hcop : Nat.Coprime uv.1.1 uv.1.2 := Classical.choose (Classical.choose_spec huc)
           let p3 : ℝ × ℝ × ℝ := ((uv.1.1 : ℝ) / D.U, (uv.1.2 : ℝ) / D.V,
             (detH_c (D.N : ℤ) hu hcop : ℝ) / (uv.1.1 : ℝ))
           let ℓ_P : D.LineTuple := fun p : D.PrimeElt => rowLineOf p.1 uv.1.1 (detH_c (D.N : ℤ) hu hcop)
           ((D.σ : ℂ) * ⟪rootVector D.rootFiber,
               (((D.A_op p3 ℓ_P).toEuclideanLin ∘ₗ (D.A_op p3 ℓ_P).toEuclideanLin.adjoint) ^ R)
                 (rootVector D.rootFiber)⟫_ℂ).re) ≤
          ((15 / (Real.pi ^ 2 / 6) + 3) * C_M) * D.d₀ * X * D.Y * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
  classical
  obtain ⟨C, hC_pos, hroot2int⟩ := root_to_integral_2R_concrete C_H hCH
  refine ⟨C, hC_pos, ?_⟩
  intro R B x X L S_tot_max B_bdry_max W_env E_exp_sum E_tuple_sum C_M
    hR hx hU2 hV2 hUx hVx hN_bd hUV_eq hX_pos hL hWenv hBbdry hEexp hEtup hStot hCM
    hw_sum hExp1 M hExp_sum_le hB_le hTup_le hM_bd hBonf hbdry hdisc primRoots
  -- Step 1: Rewrite the operator root sum as `∑ uv ∈ primRoots, D.F_R_walk R uv` via `operator_FR_eq_walk_sum`!
  have hsum_eq :
      (∑ uv ∈ primRoots.attach,
        (let huc := (Finset.mem_filter.mp uv.2).2.2.2
         let hu : 1 ≤ uv.1.1 := Classical.choose huc
         let hcop : Nat.Coprime uv.1.1 uv.1.2 := Classical.choose (Classical.choose_spec huc)
         let p3 : ℝ × ℝ × ℝ := ((uv.1.1 : ℝ) / D.U, (uv.1.2 : ℝ) / D.V,
           (detH_c (D.N : ℤ) hu hcop : ℝ) / (uv.1.1 : ℝ))
         let ℓ_P : D.LineTuple := fun p : D.PrimeElt => rowLineOf p.1 uv.1.1 (detH_c (D.N : ℤ) hu hcop)
         ((D.σ : ℂ) * ⟪rootVector D.rootFiber,
             (((D.A_op p3 ℓ_P).toEuclideanLin ∘ₗ (D.A_op p3 ℓ_P).toEuclideanLin.adjoint) ^ R)
               (rootVector D.rootFiber)⟫_ℂ).re)) =
      ∑ uv ∈ primRoots, D.F_R_walk R uv := by
    rw [← Finset.sum_attach primRoots (D.F_R_walk R)]
    refine Finset.sum_congr rfl (fun uv _ => ?_)
    have hFR := D.operator_FR_eq_walk_sum hR uv.2
    dsimp only at hFR ⊢
    rw [hFR, Complex.ofReal_re]
    rfl
  rw [hsum_eq]
  -- Step 2: Apply `root_to_integral_2R_concrete` to `(consistentWalks R, walkWeight, walkDListed, walkS0, ...)`!
  have hroot_int := hroot2int (D.consistentWalks R) (B := B)
    D.walkWeight D.walkDListed D.walkS0 D.walkZ (fun _ => vertexMult R) D.walkLine0 D.walkG D.walkUp
    hx hU2 hV2 hUx hVx D.hN_pos hN_bd D.hρ0 D.hρ1 hWenv hBbdry hEexp hEtup hStot
    hw_sum
    (fun γ _ => (D.walkS0_props γ).2.2.2.2.2.2.2)
    (fun _ _ j => vertexMult_nonneg R j)
    (fun γ _ j => D.hZ_prim _ (γ j).1.2)
    (fun γ _ => (D.walkS0_props γ).2.1)
    (fun γ _ => (D.walkS0_props γ).2.2.2.1)
    (fun γ _ => (D.walkS0_props γ).2.2.2.2.2.2.1)
    (fun γ _ q hq => D.mem_P_all_prime (Finset.mem_sdiff.mp hq).1)
    (fun γ _ => (D.walkS0_props γ).2.2.2.2.2.1)
    (fun γ _ q hq => D.mem_P_all_copN (Finset.mem_sdiff.mp hq).1)
    hExp1
    (fun γ _ => walkRegion_measurableSet (D.N : ℝ) D.U D.V _ _ _)
    hExp_sum_le hB_le hTup_le
  -- Step 3: Integrability of `D.M_ref_walk R` on `box3` (finite sum of scalar multiples of measurable indicators)!
  have hM_int : IntegrableOn (D.M_ref_walk R) box3 μ3 := by
    unfold M_ref_walk IntegrableOn
    refine integrable_finset_sum (D.consistentWalks R) (fun γ _ => ?_)
    set c_γ : ℝ := D.walkWeight γ * D.walkDListed γ *
      (1 / ∏ p' ∈ (D.walkS0 γ).primeFactors, ((p' : ℝ) + 1)) *
      (∏ q ∈ D.walkUp γ, (1 - walkExpH (D.walkZ γ) (vertexMult R) D.ρ q))
    have heq : (fun p : ℝ × ℝ × ℝ => c_γ * (if D.walkG γ p then (1 : ℝ) else 0)) =
        Set.indicator {p | D.walkG γ p} (fun _ => c_γ) := by
      ext p; simp only [Set.indicator, Set.mem_setOf_eq]; split_ifs <;> ring
    rw [heq]
    have hfin_box : μ3 box3 < ⊤ := by rw [μ3_box3]; exact ENNReal.ofReal_lt_top
    exact (integrableOn_const (hs := hfin_box.ne)).indicator
      (walkRegion_measurableSet (D.N : ℝ) D.U D.V _ _ _)
  -- Step 4: Discharge `hroot_le` via `discharge_hroot_le_omega27`!
  exact discharge_hroot_le_omega27 (D.F_R_walk R) (D.M_ref_walk R) hUV_eq D.hd₀_pos hX_pos D.hY_pos
    hL hCM hroot_int hM_int hM_bd hBonf hbdry hdisc

end DyadOperatorData

end ReflectedOperatorWalkMoment

/-!
## Axiom Audit
-/
#print axioms ReflectedOperatorWalkMoment.hitsLine_iff_rowLineOf_eq_projLineOf
#print axioms ReflectedOperatorWalkMoment.dvd_det2_iff_projLineOf_eq
#print axioms ReflectedOperatorWalkMoment.DyadOperatorData.S_mat_conjTranspose
#print axioms ReflectedOperatorWalkMoment.DyadOperatorData.S_mat_mul_self
#print axioms ReflectedOperatorWalkMoment.DyadOperatorData.PiN_mat_comm_S_mat
#print axioms ReflectedOperatorWalkMoment.DyadOperatorData.A_op_apply
#print axioms ReflectedOperatorWalkMoment.weighted_fiber_moment_eq_closedWalks
#print axioms ReflectedOperatorWalkMoment.DyadOperatorData.operator_FR_eq_walk_sum
#print axioms ReflectedOperatorWalkMoment.DyadOperatorData.operator_MR_ref_eq_walk_sum
#print axioms ReflectedOperatorWalkMoment.DyadOperatorData.operator_MR_ref_eq_distinctMatrixElement
#print axioms ReflectedOperatorWalkMoment.DyadOperatorData.derive_hM_bd_for_rootToIntegral2R
#print axioms ReflectedOperatorWalkMoment.DyadOperatorData.operator_discharge_hroot_le_omega27
