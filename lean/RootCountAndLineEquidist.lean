import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# Determinant-H Root Counting (Lemma 3.1) and Kernel Line Equidistribution (Corollary 3.2)

This file formalizes the remaining components of Section 3 (`paper/main.tex` lines 407–471),
complementing the all-moduli `3/4`-exponent Kloosterman bound proved in
`KloostermanFourthMoment.lean`:

1. **Section 1: Determinant-`H` Completion `G_H(u, v)` (`(eq:GH-def)`):**
   - `detHCompletion`: unique completion `G_H(u, v) = !![u, c; v, d]` with `0 ≤ c < u`,
     `u d - c v = H`, proved in `detHCompletion_spec` and `detHCompletion_unique`.

2. **Section 2: Local Root Set `R_u`, Exact Cardinality `(eq:Ru-size)`, and Kloosterman
   Averaging `(eq:kloost-avg)`:**
   - `Ru_unique_c_for_v`: for each eligible `v mod q` (`q = u S`, `v ≡ v₀ mod S`, `(v, u) = 1`),
     the congruence `c ≡ c₀ mod S`, `c v ≡ u d₀ - H mod q` has a unique solution `c mod q`.
   - `Ru_coprime_g_of_v0`: `p ∣ (u, S)` and `p ∤ H` force `(v₀, g) = 1`.
   - `card_Ru_eq`: exact cardinality `|R_u| = u * ∏_{p ∣ u, p ∤ S} (1 - 1 / p)` (`(eq:Ru-size)`).
   - `wS_eq_moebius_sum`: exact Möbius expansion `∏_{p ∣ u, p ∤ S} (1 - 1 / p) = ∑_{ℓ ∣ u, (ℓ, S) = 1} μ(ℓ) / ℓ`.
   - `exp_sum_Ru_le_kloosterman_avg`: exact CRT + mod-`g` orthogonality bound (`(eq:kloost-avg)`):
     `‖∑_{(c, v) ∈ R_u} e((m c + n v) / q)‖ ≤ (1 / g) ∑_{j mod g} ‖K_t(γ n + j u, γ m ξ)‖`.

3. **Section 3: 2D Smoothed Torus-Box Discrepancy & Case 1 Exponent Arithmetic:**
   - `torus_rect_discrepancy_of_majorant_minorant`: abstract 2D Fourier majorant–minorant
     discrepancy theorem relating point counts in a torus rectangle to finite exponential sums
     at `0 < max(|m|, |n|) ≤ T`, mean error, and high-frequency Fourier tail.
   - `lemma31_case1_exponents_check`: exact verification of Lemma 3.1 Case 1 exponents
     (`3/4 + 1/200 + 1/20 = 161/200 < 7/8`, `1 - 4 (1/5 - 1/8) = 7/10 < 7/8`).

4. **Section 4: Case 2 (`V < U`) Exact Swap-Shear Identity `(eq:swap-shear)`:**
   - `swap_shear_matrix_identity`: exact matrix factorization
     `G_{-H}(v, u) = !![0, 1; 1, 0] * G_H(u, v) * !![1, -κ; 0, 1]` with
     `κ = ⌊r + H / (u v)⌋`, `r_* = fract(r + H / (u v))`, and exact inverse relation
     `κ = -⌊r_* - H / (u v)⌋`.
   - `swap_shear_kappa_bound`: uniform count of occurring `κ` values when `|H| ≤ C_H U V`.
   - `lemma31_case2_error_exponent`: `W^{-1/8} * (W^{-1/32})^{-3} = W^{-1/32}`.

5. **Section 5: Corollary 3.2 — First-Row Kernel Line Counting & Squarefree Equidistribution:**
   - `card_det_H_matrices_prime`: exact count `#{M ∈ M₂(𝔽_p) : det M = H} = p (p^2 - 1)` for `H ≠ 0`.
   - `card_det_H_with_kernel_line_prime`: exact count `p (p - 1)` of determinant-`H` matrices
     over `𝔽_p` whose first row has prescribed kernel line `ℓ_p ∈ ℙ¹(𝔽_p)`.
   - `cor32_density_ratio_prime` & `cor32_squarefree_ratio_and_bound`:
     `∏_{p ∣ S} (p (p - 1)) / (p (p^2 - 1)) = ∏_{p ∣ S} 1 / (p + 1)` and
     `∏_{p ∣ S} p (p - 1) ≤ S^2`.
   - `cor32_line_equidist_assembly`: summing Lemma 3.1 over the `∏_{p ∣ S} p (p - 1) ≤ S^2`
     admissible classes `G₀ mod S` gives Corollary 3.2's main term and `S^4` error bound.

Every theorem is proved from first principles using only Mathlib and standard Lean axioms.
-/

open scoped BigOperators

namespace RootCountAndLineEquidist

/-!
## Local Additive Character and Complete Kloosterman Sum Definitions
-/

/-- The standard additive character `e(x) = exp(2 π i x)`. -/
noncomputable def eC (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

lemma eC_add_int (x : ℝ) (n : ℤ) : eC (x + (n : ℝ)) = eC x := by
  rw [eC_add, eC_int, mul_one]

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eC_div_eq_of_modEq {t : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (t : ℤ)]) :
    eC ((a : ℝ) / (t : ℝ)) = eC ((b : ℝ) / (t : ℝ)) := by
  by_cases ht : t = 0
  · subst ht; simp [eC]
  · have ht_r : (t : ℝ) ≠ 0 := by exact_mod_cast ht
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
    have hEq : (a : ℝ) / (t : ℝ) = (b : ℝ) / (t : ℝ) + (k : ℝ) := by
      have ha : (a : ℝ) = (b : ℝ) + (t : ℝ) * (k : ℝ) := by exact_mod_cast (by linarith : a = b + t * k)
      rw [ha, add_div, mul_div_cancel_left₀ _ ht_r]
    rw [hEq, eC_add_int]

/-- Additive character on `ZMod t`. -/
noncomputable def eMod (t : ℕ) (z : ZMod t) : ℂ :=
  eC ((z.val : ℝ) / (t : ℝ))

lemma eMod_zero (t : ℕ) : eMod t 0 = 1 := by simp [eMod, eC_zero]

lemma eMod_intCast (t : ℕ) [NeZero t] (a : ℤ) :
    eMod t (a : ZMod t) = eC ((a : ℝ) / (t : ℝ)) := by
  unfold eMod
  apply eC_div_eq_of_modEq
  have h : (((a : ZMod t).val : ℤ) : ZMod t) = (a : ZMod t) := by simp
  exact (ZMod.intCast_eq_intCast_iff _ _ t).mp h

lemma eMod_add (t : ℕ) [NeZero t] (x y : ZMod t) :
    eMod t (x + y) = eMod t x * eMod t y := by
  unfold eMod
  rw [← eC_add, ← add_div]
  have hcast : ((x.val : ℝ) + (y.val : ℝ)) = (((x.val + y.val : ℕ) : ℤ) : ℝ) := by push_cast; ring
  rw [hcast]
  apply eC_div_eq_of_modEq
  have h1 : (((x + y).val : ℤ) : ZMod t) = (((x.val + y.val : ℕ) : ℤ) : ZMod t) := by simp
  exact (ZMod.intCast_eq_intCast_iff _ _ t).mp h1

lemma norm_eMod (t : ℕ) (x : ZMod t) : ‖eMod t x‖ = 1 := norm_eC _

lemma sum_eMod_eq (t : ℕ) [NeZero t] (c : ZMod t) :
    ∑ x : ZMod t, eMod t (c * x) = if c = 0 then (t : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc; simp [eMod_zero, ZMod.card]
  · rw [if_neg hc]
    have hshift : eMod t c * ∑ x : ZMod t, eMod t (c * x) = ∑ x : ZMod t, eMod t (c * x) := by
      rw [Finset.mul_sum]
      calc
        ∑ x : ZMod t, eMod t c * eMod t (c * x)
            = ∑ x : ZMod t, eMod t (c * (x + 1)) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [← eMod_add, mul_add, mul_one, add_comm]
        _ = ∑ x : ZMod t, eMod t (c * x) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod t)) _ _ (fun _ => rfl)
    have hne1 : eMod t c ≠ 1 := by
      intro h1
      unfold eMod eC at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((c.val : ℝ) / (t : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc
          2 * (Real.pi : ℂ) * Complex.I * ((c.val : ℝ) / (t : ℝ) : ℂ)
              = 2 * (Real.pi : ℂ) * Complex.I * (((c.val : ℝ) / (t : ℝ) : ℝ) : ℂ) := by
                push_cast; rfl
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
      have hdiv_r : (c.val : ℝ) / (t : ℝ) = (k : ℝ) := by exact_mod_cast hdiv
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (NeZero.pos t)
      have hc_lt : c.val < t := ZMod.val_lt c
      have hc_eq : (c.val : ℝ) = (k : ℝ) * (t : ℝ) := (div_eq_iff (ne_of_gt ht_pos)).mp hdiv_r
      have hc_int : (c.val : ℤ) = k * (t : ℤ) := by exact_mod_cast hc_eq
      have hcz : c = 0 := by
        have hval0 : c.val = 0 := by
          have hc_nn : (0 : ℤ) ≤ (c.val : ℤ) := Int.natCast_nonneg _
          have hc_lt_z : (c.val : ℤ) < (t : ℤ) := by exact_mod_cast hc_lt
          have hk0 : k = 0 := by nlinarith
          rw [hk0, zero_mul] at hc_int
          exact_mod_cast hc_int
        exact (ZMod.val_eq_zero c).mp hval0
      exact hc hcz
    have hzero : (eMod t c - 1) * ∑ x : ZMod t, eMod t (c * x) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1)

/-- Complete Kloosterman sum `K_t(A, B) = ∑_{y ∈ (ℤ/tℤ)ˣ} e((A y + B y⁻¹) / t)`. -/
noncomputable def kloosterman (t : ℕ) [NeZero t] (A B : ℤ) : ℂ :=
  ∑ y : (ZMod t)ˣ, eMod t ((A : ZMod t) * (y : ZMod t) + (B : ZMod t) * ((y⁻¹ : (ZMod t)ˣ) : ZMod t))

/-!
## Section 1: Determinant-`H` Matrix Completion `G_H(u, v)` (`(eq:GH-def)`)
-/

/-- Unique `c ∈ [0, u)` with `c * v ≡ -H (mod u)` for coprime positive `u, v`. -/
def detH_c (H : ℤ) {u v : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u v) : ℤ :=
  haveI : NeZero u := ⟨Nat.ne_of_gt hu⟩
  (((((-H : ℤ) : ZMod u) * (((ZMod.unitOfCoprime v hcop.symm)⁻¹ : (ZMod u)ˣ) : ZMod u)).val : ℕ) : ℤ)

/-- Associated bottom-right entry `d = (H + c v) / u` of `G_H(u, v)`. -/
def detH_d (H : ℤ) {u v : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u v) : ℤ :=
  (H + detH_c H hu hcop * (v : ℤ)) / (u : ℤ)

private lemma coprime_iff_of_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) :
    Nat.Coprime a m ↔ Nat.Coprime b m := by
  have ha : Nat.gcd a m = Nat.gcd m (a % m) := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  have hb : Nat.gcd b m = Nat.gcd m (b % m) := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  rw [Nat.Coprime, Nat.Coprime, ha, hb]
  exact iff_of_eq (congrArg (fun x => Nat.gcd m x = 1) h)

/-- The canonical determinant-`H` completion `G_H(u, v) = !![u, c; v, d]` (`(eq:GH-def)`). -/
def detHMatrix (H : ℤ) {u v : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u v) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  !![(u : ℤ), detH_c H hu hcop; (v : ℤ), detH_d H hu hcop]

/-- Exact specification of `G_H(u, v)`: `0 ≤ c < u`, `c v ≡ -H [ZMOD u]`, and `det G_H(u, v) = H`. -/
theorem detHCompletion_spec (H : ℤ) {u v : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u v) :
    0 ≤ detH_c H hu hcop ∧
    detH_c H hu hcop < (u : ℤ) ∧
    detH_c H hu hcop * (v : ℤ) ≡ -H [ZMOD (u : ℤ)] ∧
    (u : ℤ) * detH_d H hu hcop - detH_c H hu hcop * (v : ℤ) = H ∧
    (detHMatrix H hu hcop).det = H := by
  haveI : NeZero u := ⟨by omega⟩
  set c_mod : ZMod u := ((-H : ℤ) : ZMod u) * (((ZMod.unitOfCoprime v hcop.symm)⁻¹ : (ZMod u)ˣ) : ZMod u)
  have hc_def : detH_c H hu hcop = (c_mod.val : ℤ) := rfl
  have hc0 : 0 ≤ detH_c H hu hcop := by rw [hc_def]; exact Int.natCast_nonneg _
  have hcu : detH_c H hu hcop < (u : ℤ) := by
    rw [hc_def]
    exact_mod_cast ZMod.val_lt c_mod
  have hcv : detH_c H hu hcop * (v : ℤ) ≡ -H [ZMOD (u : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [hc_def, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hv_eq : (v : ZMod u) = ((ZMod.unitOfCoprime v hcop.symm : (ZMod u)ˣ) : ZMod u) := by
      simp [ZMod.unitOfCoprime]
    rw [hv_eq]
    dsimp only [c_mod]
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    push_cast
    rfl
  have hdvd : (u : ℤ) ∣ (H + detH_c H hu hcop * (v : ℤ)) := by
    have h1 := Int.modEq_iff_dvd.mp hcv.symm
    have heq : detH_c H hu hcop * (v : ℤ) - (-H) = H + detH_c H hu hcop * (v : ℤ) := by ring
    rwa [heq] at h1
  have hdet_eq : (u : ℤ) * detH_d H hu hcop - detH_c H hu hcop * (v : ℤ) = H := by
    unfold detH_d
    have hmul : (u : ℤ) * ((H + detH_c H hu hcop * (v : ℤ)) / (u : ℤ)) =
        H + detH_c H hu hcop * (v : ℤ) := Int.mul_ediv_cancel' hdvd
    linarith
  have hmat_det : (detHMatrix H hu hcop).det = H := by
    simp only [detHMatrix, Matrix.det_fin_two_of]
    linarith
  exact ⟨hc0, hcu, hcv, hdet_eq, hmat_det⟩

/-- Uniqueness of `(c, d)` in `(eq:GH-def)`: any `(c', d')` with `0 ≤ c' < u` and
`u d' - c' v = H` coincides with `(detH_c, detH_d)`. -/
theorem detHCompletion_unique (H : ℤ) {u v : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u v)
    {c' d' : ℤ} (hc'0 : 0 ≤ c') (hc'u : c' < (u : ℤ))
    (hdet' : (u : ℤ) * d' - c' * (v : ℤ) = H) :
    c' = detH_c H hu hcop ∧ d' = detH_d H hu hcop := by
  have ⟨hc0, hcu, _, hdet, _⟩ := detHCompletion_spec H hu hcop
  have hdiff : (c' - detH_c H hu hcop) * (v : ℤ) = (u : ℤ) * (d' - detH_d H hu hcop) := by linarith
  have hdvd : (u : ℤ) ∣ (c' - detH_c H hu hcop) * (v : ℤ) := ⟨d' - detH_d H hu hcop, hdiff⟩
  have hcop_z : IsCoprime (u : ℤ) (v : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd_natCast_natCast] using hcop.gcd_eq_one
  have hdvd_c : (u : ℤ) ∣ (c' - detH_c H hu hcop) := hcop_z.dvd_of_dvd_mul_right hdvd
  rcases hdvd_c with ⟨k, hk⟩
  have hk0 : k = 0 := by nlinarith
  have hc_eq : c' = detH_c H hu hcop := by rw [hk0, mul_zero] at hk; linarith
  have hu_ne : (u : ℤ) ≠ 0 := by omega
  have hd_eq : d' = detH_d H hu hcop := by
    have : (u : ℤ) * (d' - detH_d H hu hcop) = 0 := by rw [← hdiff, hc_eq, sub_self, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu_ne)
  exact ⟨hc_eq, hd_eq⟩

/-!
## Section 2: Local Root Set `R_u`, Cardinality `(eq:Ru-size)`, and Kloosterman Averaging `(eq:kloost-avg)`
-/

/-- The local root set `R_u ⊆ (ZMod (u * S)) × (ZMod (u * S))` from Lemma 3.1 Case 1
(`paper/main.tex` lines 423–426). -/
def localRoots (u S : ℕ) [NeZero u] [NeZero S] (c₀ v₀ d₀ H : ℤ) :
    Finset (ZMod (u * S) × ZMod (u * S)) :=
  haveI : NeZero (u * S) := ⟨mul_ne_zero (NeZero.ne u) (NeZero.ne S)⟩
  Finset.univ.filter (fun cv =>
    (cv.2.val : ZMod S) = (v₀ : ZMod S) ∧
    (cv.1.val : ZMod S) = (c₀ : ZMod S) ∧
    Nat.Coprime cv.2.val u ∧
    cv.1 * cv.2 = (((u : ℤ) * d₀ - H : ℤ) : ZMod (u * S)))

/-- Uniqueness of `c mod (u S)` for each eligible `v mod (u S)` in `localRoots`. -/
theorem Ru_unique_c_for_v {u S : ℕ} [NeZero u] [NeZero S] {u₀ c₀ v₀ d₀ H : ℤ}
    (hu_mod : (u : ZMod S) = (u₀ : ZMod S))
    (hdet0 : ((u₀ * d₀ - c₀ * v₀ : ℤ) : ZMod S) = (H : ZMod S))
    (v : ZMod (u * S))
    (hv_mod : (v.val : ZMod S) = (v₀ : ZMod S))
    (hv_cop : Nat.Coprime v.val u) :
    ∃! c : ZMod (u * S),
      (c.val : ZMod S) = (c₀ : ZMod S) ∧
      c * v = (((u : ℤ) * d₀ - H : ℤ) : ZMod (u * S)) := by
  haveI : NeZero (u * S) := ⟨mul_ne_zero (NeZero.ne u) (NeZero.ne S)⟩
  set ξ : ℤ := (u : ℤ) * d₀ - H
  -- `S ∣ (ξ - c₀ * v.val)` from `u₀ d₀ - c₀ v₀ ≡ H (mod S)`.
  have hS_dvd : (S : ℤ) ∣ (ξ - c₀ * (v.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : ((ξ - c₀ * (v.val : ℤ) : ℤ) : ZMod S) =
        (u : ZMod S) * (d₀ : ZMod S) - (H : ZMod S) - (c₀ : ZMod S) * (v.val : ZMod S) := by
      dsimp only [ξ]; push_cast; ring
    rw [h1, hu_mod, hv_mod]
    push_cast at hdet0
    linear_combination hdet0
  rcases hS_dvd with ⟨w, hw⟩
  -- Solve `j * v ≡ w (mod u)` uniquely in `ZMod u`.
  let vu : (ZMod u)ˣ := ZMod.unitOfCoprime v.val hv_cop
  let j₀ : ZMod u := (w : ZMod u) * ((vu⁻¹ : (ZMod u)ˣ) : ZMod u)
  let c_cand : ZMod (u * S) := ((c₀ + (S : ℤ) * (j₀.val : ℤ) : ℤ) : ZMod (u * S))
  refine ⟨c_cand, ⟨?_, ?_⟩, ?_⟩
  · -- `c_cand.val ≡ c₀ (mod S)`
    have hmod_q : (c_cand.val : ZMod (u * S)) = (c₀ : ZMod (u * S)) + (S : ZMod (u * S)) * (j₀.val : ZMod (u * S)) := by
      dsimp only [c_cand]
      rw [ZMod.natCast_zmod_val]
      push_cast
      rfl
    have hdvd_q : ((u * S : ℕ) : ℤ) ∣ ((c_cand.val : ℤ) - (c₀ + (S : ℤ) * (j₀.val : ℤ))) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (u * S)).mp (by push_cast; exact sub_eq_zero.mpr hmod_q)
    have hdvd_S : (S : ℤ) ∣ ((c_cand.val : ℤ) - c₀) := by
      have h1 : (S : ℤ) ∣ ((c_cand.val : ℤ) - (c₀ + (S : ℤ) * (j₀.val : ℤ))) :=
        dvd_trans (by exact_mod_cast dvd_mul_left S u) hdvd_q
      have h2 := dvd_add h1 (dvd_mul_right (S : ℤ) (j₀.val : ℤ))
      simpa [sub_add_eq_add_sub, add_sub_assoc] using h2
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mpr hdvd_S
    push_cast at h0
    exact sub_eq_zero.mp h0
  · -- `c_cand * v = ξ` in `ZMod (u * S)`
    have hmul_u : (u : ℤ) ∣ ((j₀.val : ℤ) * (v.val : ℤ) - w) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      have hv_eq : ((v.val : ℕ) : ZMod u) = (vu : ZMod u) := by simp [vu, ZMod.unitOfCoprime]
      rw [hv_eq]
      dsimp only [j₀]
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, sub_self]
    rcases hmul_u with ⟨k, hk⟩
    have hdvd_q : ((u * S : ℕ) : ℤ) ∣ ((c₀ + (S : ℤ) * (j₀.val : ℤ)) * (v.val : ℤ) - ξ) := by
      refine ⟨k, ?_⟩
      calc
        (c₀ + (S : ℤ) * (j₀.val : ℤ)) * (v.val : ℤ) - ξ
            = (S : ℤ) * ((j₀.val : ℤ) * (v.val : ℤ) - w) := by linear_combination -hw
        _ = (S : ℤ) * ((u : ℤ) * k) := by rw [hk]
        _ = ((u * S : ℕ) : ℤ) * k := by push_cast; ring
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (u * S)).mpr hdvd_q
    push_cast at h0
    simp only [ZMod.natCast_zmod_val] at h0
    have heq : c_cand = ((c₀ : ZMod (u * S)) + ((S : ℤ) : ZMod (u * S)) * ((j₀.val : ℤ) : ZMod (u * S))) := by
      dsimp only [c_cand]; push_cast; rfl
    rw [heq]
    push_cast at h0 ⊢
    exact sub_eq_zero.mp h0
  · -- Uniqueness
    rintro c ⟨hc_mod, hcv⟩
    have hS_c : (S : ℤ) ∣ ((c.val : ℤ) - c₀) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_eq_zero.mpr hc_mod
    rcases hS_c with ⟨j, hj⟩
    have hq_dvd : ((u * S : ℕ) : ℤ) ∣ ((c.val : ℤ) * (v.val : ℤ) - ξ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      exact sub_eq_zero.mpr hcv
    rcases hq_dvd with ⟨m, hm⟩
    have hS_ne : (S : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne S)
    have hmul_u : (u : ℤ) ∣ (j * (v.val : ℤ) - w) := by
      refine ⟨m, ?_⟩
      have hS_eq : (S : ℤ) * (j * (v.val : ℤ) - w) = (S : ℤ) * ((u : ℤ) * m) := by
        push_cast at hm
        linear_combination hm - (v.val : ℤ) * hj + hw
      exact mul_left_cancel₀ hS_ne hS_eq
    have hj_mod : (j : ZMod u) = j₀ := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ u).mpr hmul_u
      push_cast at h0
      have hv_eq : ((v.val : ℕ) : ZMod u) = (vu : ZMod u) := by simp [vu, ZMod.unitOfCoprime]
      rw [hv_eq] at h0
      have heq1 : (j : ZMod u) * (vu : ZMod u) = (w : ZMod u) := sub_eq_zero.mp h0
      have hmul := congrArg (fun x => x * ((vu⁻¹ : (ZMod u)ˣ) : ZMod u)) heq1
      simpa [j₀, mul_assoc, ← Units.val_mul] using hmul
    have hu_dvd_j : (u : ℤ) ∣ (j - (j₀.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hj_mod, sub_self]
    rcases hu_dvd_j with ⟨r, hr⟩
    have hq_c : ((u * S : ℕ) : ℤ) ∣ ((c.val : ℤ) - (c₀ + (S : ℤ) * (j₀.val : ℤ))) := by
      refine ⟨r, ?_⟩
      calc
        (c.val : ℤ) - (c₀ + (S : ℤ) * (j₀.val : ℤ))
            = (S : ℤ) * (j - (j₀.val : ℤ)) := by linear_combination hj
        _ = (S : ℤ) * ((u : ℤ) * r) := by rw [hr]
        _ = ((u * S : ℕ) : ℤ) * r := by push_cast; ring
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (u * S)).mpr hq_c
    push_cast at h0
    simp only [ZMod.natCast_zmod_val] at h0
    have heq : c_cand = ((c₀ : ZMod (u * S)) + ((S : ℤ) : ZMod (u * S)) * ((j₀.val : ℤ) : ZMod (u * S))) := by
      dsimp only [c_cand]; push_cast; rfl
    rw [heq]
    push_cast at h0 ⊢
    exact sub_eq_zero.mp h0

/-- At every prime `p ∣ (u, S)` with `(S, |H|) = 1`, `u₀ d₀ - c₀ v₀ ≡ H (mod S)` and
`u ≡ u₀ (mod S)` force `p ∤ v₀`, hence `Nat.Coprime v₀.natAbs (Nat.gcd u S)`. -/
theorem Ru_coprime_g_of_v0 {u S : ℕ} [NeZero S] {u₀ c₀ v₀ d₀ H : ℤ}
    (hSH : Nat.Coprime S H.natAbs)
    (hu_mod : (u : ZMod S) = (u₀ : ZMod S))
    (hdet0 : ((u₀ * d₀ - c₀ * v₀ : ℤ) : ZMod S) = (H : ZMod S)) :
    Nat.Coprime v₀.natAbs (Nat.gcd u S) := by
  by_contra hncop
  obtain ⟨p, hp, hp_v0, hp_g⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
  have hp_u : p ∣ u := dvd_trans hp_g (Nat.gcd_dvd_left u S)
  have hp_S : p ∣ S := dvd_trans hp_g (Nat.gcd_dvd_right u S)
  have hp_u0 : (p : ℤ) ∣ u₀ := by
    have hS_dvd : (S : ℤ) ∣ ((u : ℤ) - u₀) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mp (by push_cast; exact sub_eq_zero.mpr hu_mod)
    have hp_diff : (p : ℤ) ∣ ((u : ℤ) - u₀) := dvd_trans (Int.natCast_dvd_natCast.mpr hp_S) hS_dvd
    have hp_u_z : (p : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hp_u
    have := dvd_sub hp_u_z hp_diff
    simpa using this
  have hp_v0_z : (p : ℤ) ∣ v₀ := Int.natCast_dvd.mpr hp_v0
  have hp_det : (p : ℤ) ∣ (u₀ * d₀ - c₀ * v₀ - H) := by
    have hS_dvd : (S : ℤ) ∣ (u₀ * d₀ - c₀ * v₀ - H) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mp (by
        rw [Int.cast_sub]; exact sub_eq_zero.mpr hdet0)
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hp_S) hS_dvd
  have hp_H_z : (p : ℤ) ∣ H := by
    have h1 : (p : ℤ) ∣ (u₀ * d₀ - c₀ * v₀) :=
      dvd_sub (dvd_mul_of_dvd_left hp_u0 d₀) (dvd_mul_of_dvd_right hp_v0_z c₀)
    have := dvd_sub h1 hp_det
    simpa using this
  have hp_H : p ∣ H.natAbs := Int.natCast_dvd.mp hp_H_z
  have := Nat.dvd_gcd hp_S hp_H
  rw [hSH.gcd_eq_one] at this
  exact hp.not_dvd_one this

/-- Exact Euler-product / Möbius identity for the sifted totient weight `w_S(u)` in Lemma 3.1:
`∏_{p ∈ u.primeFactors \ S.primeFactors} (1 - 1 / p) = ∑_{ℓ ∈ u.divisors, (ℓ, S) = 1} μ(ℓ) / ℓ`. -/
theorem wS_eq_moebius_sum {u S : ℕ} (hu : u ≠ 0) (hS : S ≠ 0) :
    ∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) =
      ∑ ℓ ∈ u.divisors.filter (fun ℓ => Nat.Coprime ℓ S),
        ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) := by
  let P : Finset ℕ := u.primeFactors \ S.primeFactors
  have hprod_expand :
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) =
        ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card / ((∏ p ∈ T, p : ℕ) : ℝ) := by
    have h1 : ∏ p ∈ P, ((-(1 : ℝ) / (p : ℝ)) + 1) =
        ∑ T ∈ P.powerset, ∏ p ∈ T, (-(1 : ℝ) / (p : ℝ)) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      simp
    have h2 : ∀ p ∈ P, (1 : ℝ) - 1 / (p : ℝ) = (-(1 : ℝ) / (p : ℝ)) + 1 := fun _ _ => by ring
    rw [Finset.prod_congr rfl h2, h1]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    have hterm : ∀ p ∈ T, -(1 : ℝ) / (p : ℝ) = (-1 : ℝ) * ((p : ℝ)⁻¹) := fun _ _ => by ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_inv_distrib, ← Nat.cast_prod, div_eq_mul_inv]
  rw [hprod_expand]
  -- Map `T ↦ ∏ p ∈ T, p` bijectively onto the squarefree divisors of `u` coprime to `S`.
  let D_all := u.divisors.filter (fun ℓ => Nat.Coprime ℓ S)
  let D_sqf := D_all.filter Squarefree
  have hzero_nonsqf :
      ∑ ℓ ∈ D_all, ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) =
        ∑ ℓ ∈ D_sqf, ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun ℓ hℓ hnot => ?_)
    have hnsqf : ¬ Squarefree ℓ := fun hsq => hnot (Finset.mem_filter.mpr ⟨hℓ, hsq⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsqf]
    simp
  rw [hzero_nonsqf]
  refine Finset.sum_nbij (fun T => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
  · -- MapsTo `P.powerset → D_sqf`
    intro T hT
    rw [Finset.mem_powerset] at hT
    have hT_prime : ∀ p ∈ T, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (hT hp)).1
    have hT_dvd : (∏ p ∈ T, p) ∣ u := by
      have haux : ∀ U : Finset ℕ, U ⊆ P → (∏ p ∈ U, p) ∣ u := by
        intro U
        induction U using Finset.induction_on with
        | empty => intro _; simp
        | @insert q U hq ih =>
          intro hU
          rw [Finset.prod_insert hq]
          have hq_mem : q ∈ u.primeFactors := (Finset.mem_sdiff.mp (hU (Finset.mem_insert_self q U))).1
          have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
          have hq_dvd : q ∣ u := Nat.dvd_of_mem_primeFactors hq_mem
          have hU_sub : U ⊆ P := fun x hx => hU (Finset.mem_insert_of_mem hx)
          have hcop : Nat.Coprime q (∏ p ∈ U, p) := by
            refine Nat.Coprime.prod_right (fun p hp => ?_)
            have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (hU_sub hp)).1
            exact (Nat.coprime_primes hq_prime hp_prime).mpr (fun heq => hq (heq ▸ hp))
          exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd (ih hU_sub)
      exact haux T hT
    have hT_copS : Nat.Coprime (∏ p ∈ T, p) S := by
      refine Nat.Coprime.prod_left (fun p hp => ?_)
      have hp_mem := Finset.mem_sdiff.mp (hT hp)
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem.1
      have hnotdvd : ¬ p ∣ S := fun hd => hp_mem.2 (Nat.mem_primeFactors.mpr ⟨hp_prime, hd, hS⟩)
      exact hp_prime.coprime_iff_not_dvd.mpr hnotdvd
    have hT_sqf : Squarefree (∏ p ∈ T, p) := by
      have haux : ∀ U : Finset ℕ, (∀ p ∈ U, Nat.Prime p) → Squarefree (∏ p ∈ U, p) := by
        intro U
        induction U using Finset.induction_on with
        | empty => intro _; simp
        | @insert q U hq ih =>
          intro hUp
          rw [Finset.prod_insert hq]
          have hq_prime := hUp q (Finset.mem_insert_self q U)
          have hU_prime : ∀ p ∈ U, Nat.Prime p := fun p hp => hUp p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime q (∏ p ∈ U, p) := by
            refine Nat.Coprime.prod_right (fun p hp => ?_)
            exact (Nat.coprime_primes hq_prime (hU_prime p hp)).mpr (fun heq => hq (heq ▸ hp))
          exact (Nat.squarefree_mul hcop).mpr ⟨hq_prime.squarefree, ih hU_prime⟩
      exact haux T hT_prime
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hT_dvd, hu⟩, hT_copS⟩, hT_sqf⟩
  · -- InjOn
    intro T₁ hT₁ T₂ hT₂ hprod
    rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
    dsimp only at hprod
    ext p
    constructor
    · intro hp
      have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (hT₁ hp)).1
      have hdvd : p ∣ ∏ q ∈ T₂, q := by rw [← hprod]; exact Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := hp_prime.prime.exists_mem_finset_dvd hdvd
      have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (hT₂ hq)).1
      rwa [(Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq]
    · intro hp
      have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (hT₂ hp)).1
      have hdvd : p ∣ ∏ q ∈ T₁, q := by rw [hprod]; exact Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hq, hpq⟩ := hp_prime.prime.exists_mem_finset_dvd hdvd
      have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (hT₁ hq)).1
      rwa [(Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq]
  · -- SurjOn
    intro ℓ hℓ
    rcases Finset.mem_filter.mp hℓ with ⟨hℓ_all, hℓ_sqf⟩
    rcases Finset.mem_filter.mp hℓ_all with ⟨hℓ_div, hℓ_copS⟩
    rcases Nat.mem_divisors.mp hℓ_div with ⟨hℓ_dvd, _⟩
    refine ⟨ℓ.primeFactors, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powerset]
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_ℓ := Nat.dvd_of_mem_primeFactors hp
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hp_dvd_ℓ hℓ_dvd, hu⟩, ?_⟩
      intro hpS
      have hp_dvd_S := Nat.dvd_of_mem_primeFactors hpS
      have := Nat.dvd_gcd hp_dvd_ℓ hp_dvd_S
      rw [hℓ_copS.gcd_eq_one] at this
      exact hp_prime.not_dvd_one this
    · exact Nat.prod_primeFactors_of_squarefree hℓ_sqf
  · -- Value equality
    intro T hT
    rw [Finset.mem_powerset] at hT
    have hT_prime : ∀ p ∈ T, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (hT hp)).1
    have hmu : ArithmeticFunction.moebius (∏ p ∈ T, p) = (-1 : ℤ) ^ T.card := by
      have haux : ∀ U : Finset ℕ, (∀ p ∈ U, Nat.Prime p) →
          ArithmeticFunction.moebius (∏ p ∈ U, p) = (-1 : ℤ) ^ U.card := by
        intro U
        induction U using Finset.induction_on with
        | empty => intro _; simp
        | @insert q U hq ih =>
          intro hUp
          have hq_prime := hUp q (Finset.mem_insert_self q U)
          have hU_prime : ∀ p ∈ U, Nat.Prime p := fun p hp => hUp p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime q (∏ p ∈ U, p) := by
            refine Nat.Coprime.prod_right (fun p hp => ?_)
            exact (Nat.coprime_primes hq_prime (hU_prime p hp)).mpr (fun heq => hq (heq ▸ hp))
          rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq, pow_succ',
            ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hq_prime, ih hU_prime]
      exact haux T hT_prime
    rw [hmu]
    push_cast
    rfl

/-- Exact cardinality `(eq:Ru-size)` of the local root set `R_u`:
for squarefree `S ≥ 1` with `(S, |H|) = 1`, `u ≥ 1`, `u ≡ u₀ (mod S)`, and `u₀ d₀ - c₀ v₀ ≡ H (mod S)`,
`(|R_u| : ℝ) = u * ∏_{p ∈ u.primeFactors \ S.primeFactors} (1 - 1 / p)`. -/
theorem card_Ru_eq {u S : ℕ} [NeZero u] [NeZero S] {u₀ c₀ v₀ d₀ H : ℤ}
    (hS_sqf : Squarefree S) (hSH : Nat.Coprime S H.natAbs)
    (hu_mod : (u : ZMod S) = (u₀ : ZMod S))
    (hdet0 : ((u₀ * d₀ - c₀ * v₀ : ℤ) : ZMod S) = (H : ZMod S)) :
    ((localRoots u S c₀ v₀ d₀ H).card : ℝ) =
      (u : ℝ) * ∏ p ∈ u.primeFactors \ S.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
  haveI : NeZero (u * S) := ⟨mul_ne_zero (NeZero.ne u) (NeZero.ne S)⟩
  set g : ℕ := Nat.gcd u S
  set b : ℕ := S / g
  have hg_dvd_u : g ∣ u := Nat.gcd_dvd_left u S
  have hg_dvd_S : g ∣ S := Nat.gcd_dvd_right u S
  have hgb_eq : g * b = S := Nat.mul_div_cancel' hg_dvd_S
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hgb_eq
    exact NeZero.ne S hgb_eq.symm
  have hb_ne : b ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hgb_eq
    exact NeZero.ne S hgb_eq.symm
  haveI : NeZero g := ⟨hg_ne⟩
  haveI : NeZero b := ⟨hb_ne⟩
  have hcop_gb : Nat.Coprime g b := by
    have := (Nat.squarefree_mul_iff.mp (hgb_eq.symm ▸ hS_sqf)).1
    exact this
  have hcop_bu : Nat.Coprime b u := by
    by_contra hncop
    obtain ⟨p, hp, hpb, hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
    have hpS : p ∣ S := dvd_trans hpb (by rw [← hgb_eq]; exact dvd_mul_left b g)
    have hpg : p ∣ g := Nat.dvd_gcd hpu hpS
    have := Nat.dvd_gcd hpg hpb
    rw [hcop_gb.gcd_eq_one] at this
    exact hp.not_dvd_one this
  set t : ℕ := u * g
  have ht_ne : t ≠ 0 := mul_ne_zero (NeZero.ne u) hg_ne
  haveI : NeZero t := ⟨ht_ne⟩
  have hcop_tb : Nat.Coprime t b := Nat.Coprime.mul_left hcop_bu.symm hcop_gb
  have hq_eq : u * S = t * b := by dsimp only [t]; rw [← hgb_eq]; ring
  -- Step 1: Project `localRoots` bijectively onto the eligible `v : ZMod (u * S)`.
  let Vset : Finset (ZMod (u * S)) := Finset.univ.filter (fun v =>
    (v.val : ZMod S) = (v₀ : ZMod S) ∧ Nat.Coprime v.val u)
  have hcard_V : (localRoots u S c₀ v₀ d₀ H).card = Vset.card := by
    refine Finset.card_bij (fun cv _ => cv.2) ?_ ?_ ?_
    · intro cv hcv
      rcases Finset.mem_filter.mp hcv with ⟨_, hv_mod, _, hv_cop, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_mod, hv_cop⟩
    · intro cv₁ hcv₁ cv₂ hcv₂ heq
      dsimp only at heq
      rcases Finset.mem_filter.mp hcv₁ with ⟨_, hv1_mod, hc1_mod, hv1_cop, hmul1⟩
      rcases Finset.mem_filter.mp hcv₂ with ⟨_, _, hc2_mod, _, hmul2⟩
      obtain ⟨c_uniq, _, hc_uniq⟩ := Ru_unique_c_for_v hu_mod hdet0 cv₁.2 hv1_mod hv1_cop
      have h1 : cv₁.1 = c_uniq := hc_uniq cv₁.1 ⟨hc1_mod, hmul1⟩
      have h2 : cv₂.1 = c_uniq := hc_uniq cv₂.1 ⟨hc2_mod, by rwa [heq]⟩
      exact Prod.ext (h1.trans h2.symm) heq
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hv_mod, hv_cop⟩
      obtain ⟨c, ⟨hc_mod, hcv⟩, _⟩ := Ru_unique_c_for_v hu_mod hdet0 v hv_mod hv_cop
      exact ⟨(c, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_mod, hc_mod, hv_cop, hcv⟩, rfl⟩
  -- Step 2: Via CRT `ZMod (u * S) ≃ ZMod t × ZMod b`, `v mod b` is uniquely `v₀`,
  -- and `v mod t` runs over `y ∈ (ZMod t)ˣ` with `y ≡ v₀ (mod g)`.
  let Yset : Finset (ZMod t) := Finset.univ.filter (fun y =>
    (y.val : ZMod g) = (v₀ : ZMod g) ∧ Nat.Coprime y.val u)
  have hcard_Y : Vset.card = Yset.card := by
    let eCast : ZMod (u * S) ≃+* ZMod (t * b) := ZMod.ringEquivCongr hq_eq
    let eCRT : ZMod (u * S) ≃+* ZMod t × ZMod b := eCast.trans (ZMod.chineseRemainder hcop_tb)
    have hmap_nat : ∀ (n : ℕ), eCRT (n : ZMod (u * S)) = ((n : ZMod t), (n : ZMod b)) := by
      intro n
      rw [map_natCast]
      rfl
    have hV_iff : ∀ v : ZMod (u * S),
        v ∈ Vset ↔ (eCRT v).1 ∈ Yset ∧ (eCRT v).2 = (v₀ : ZMod b) := by
      intro v
      have hv_nat : v = (v.val : ZMod (u * S)) := (ZMod.natCast_zmod_val v).symm
      have he1 : (eCRT v).1 = (v.val : ZMod t) := by
        conv_lhs => rw [hv_nat, hmap_nat]
      have he2 : (eCRT v).2 = (v.val : ZMod b) := by
        conv_lhs => rw [hv_nat, hmap_nat]
      have hy_val_mod_g : ((eCRT v).1.val : ZMod g) = (v.val : ZMod g) := by
        rw [he1, ZMod.val_natCast]
        have hmod : v.val % t ≡ v.val [MOD g] :=
          Nat.ModEq.of_dvd (dvd_mul_left g u) (Nat.mod_modEq v.val t)
        exact (ZMod.natCast_eq_natCast_iff _ _ g).mpr hmod
      have hcop_iff : Nat.Coprime (eCRT v).1.val u ↔ Nat.Coprime v.val u := by
        have h1 : (eCRT v).1.val ≡ v.val [MOD u] := by
          rw [he1, ZMod.val_natCast]
          exact Nat.ModEq.of_dvd (dvd_mul_right u g) (Nat.mod_modEq v.val t)
        exact coprime_iff_of_modEq h1
      simp only [Vset, Yset, Finset.mem_filter, Finset.mem_univ, true_and, hy_val_mod_g, hcop_iff]
      rw [he2]
      constructor
      · rintro ⟨hvS, hcop⟩
        have hS_dvd : (S : ℤ) ∣ ((v.val : ℤ) - v₀) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mp (by push_cast; exact sub_eq_zero.mpr hvS)
        have hg_mod : (v.val : ZMod g) = (v₀ : ZMod g) :=
          sub_eq_zero.mp (by
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mpr (dvd_trans (Int.natCast_dvd_natCast.mpr hg_dvd_S) hS_dvd)
            push_cast at this; exact this)
        have hb_mod : (v.val : ZMod b) = (v₀ : ZMod b) :=
          sub_eq_zero.mp (by
            have hb_dvd_S : b ∣ S := by rw [← hgb_eq]; exact dvd_mul_left b g
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mpr (dvd_trans (Int.natCast_dvd_natCast.mpr hb_dvd_S) hS_dvd)
            push_cast at this; exact this)
        exact ⟨⟨hg_mod, hcop⟩, hb_mod⟩
      · rintro ⟨⟨hg_mod, hcop⟩, hb_mod⟩
        refine ⟨?_, hcop⟩
        have hg_dvd : (g : ℤ) ∣ ((v.val : ℤ) - v₀) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp (by push_cast; exact sub_eq_zero.mpr hg_mod)
        have hb_dvd : (b : ℤ) ∣ ((v.val : ℤ) - v₀) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp (by push_cast; exact sub_eq_zero.mpr hb_mod)
        have hcop_z : IsCoprime (g : ℤ) (b : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          simpa [Int.gcd_natCast_natCast] using hcop_gb.gcd_eq_one
        have hS_dvd : (S : ℤ) ∣ ((v.val : ℤ) - v₀) := by
          have : ((g * b : ℕ) : ℤ) ∣ ((v.val : ℤ) - v₀) := by
            push_cast
            exact hcop_z.mul_dvd hg_dvd hb_dvd
          rwa [hgb_eq] at this
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mpr hS_dvd
        push_cast at h0
        exact sub_eq_zero.mp h0
    refine Finset.card_bij (fun v _ => (eCRT v).1) ?_ ?_ ?_
    · intro v hv; exact ((hV_iff v).mp hv).1
    · intro v₁ hv₁ v₂ hv₂ heq
      apply eCRT.injective
      exact Prod.ext heq (((hV_iff v₁).mp hv₁).2.trans ((hV_iff v₂).mp hv₂).2.symm)
    · intro y hy
      refine ⟨eCRT.symm (y, (v₀ : ZMod b)), ?_, by simp⟩
      rw [hV_iff, eCRT.apply_symm_apply]
      exact ⟨hy, rfl⟩
  -- Step 3: Evaluate `Yset.card` via Möbius inversion on `u.primeFactors \ S.primeFactors`!
  -- Every `y ∈ ZMod (u * g)` with `y ≡ v₀ (mod g)` is automatically coprime to `g`
  -- (by `Ru_coprime_g_of_v0`), so `Nat.Coprime y.val u` holds iff `∀ p ∈ P, ¬ p ∣ y.val`.
  have hv0_cop_g : Nat.Coprime v₀.natAbs g := Ru_coprime_g_of_v0 hSH hu_mod hdet0
  let Yg : Finset (ZMod t) := Finset.univ.filter (fun y => (y.val : ZMod g) = (v₀ : ZMod g))
  have hYg_card : ∀ ℓ : ℕ, ℓ ∣ u → Nat.Coprime ℓ S →
      (Yg.filter (fun y => ℓ ∣ y.val)).card = u / ℓ := by
    intro ℓ hℓu hℓS
    have hℓg : Nat.Coprime ℓ g := hℓS.coprime_dvd_right hg_dvd_S
    have hℓg_dvd : ℓ * g ∣ t := Nat.mul_dvd_mul hℓu dvd_rfl
    have hℓ_pos : 0 < ℓ := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_dvd_iff] at hℓu; exact NeZero.ne u hℓu)
    have ht_div : t / (ℓ * g) = u / ℓ := by
      dsimp only [t]
      rw [mul_comm u g, mul_comm ℓ g, Nat.mul_div_mul_left _ _ (NeZero.pos g)]
    -- Unique residue `r₀ < ℓ * g` with `r₀ ≡ 0 (mod ℓ)` and `r₀ ≡ v₀ (mod g)`.
    haveI : NeZero ℓ := ⟨Nat.ne_of_gt hℓ_pos⟩
    haveI : NeZero (ℓ * g) := ⟨mul_ne_zero (NeZero.ne ℓ) hg_ne⟩
    let eℓg : ZMod (ℓ * g) ≃+* ZMod ℓ × ZMod g := ZMod.chineseRemainder hℓg
    let r₀ : ℕ := (eℓg.symm (0, (v₀ : ZMod g))).val
    have hr₀_lt : r₀ < ℓ * g := ZMod.val_lt _
    have hr₀_0 : (r₀ : ZMod ℓ) = 0 := by
      have h1 := congrArg Prod.fst (eℓg.apply_symm_apply (0, (v₀ : ZMod g)))
      have h2 : (eℓg (r₀ : ZMod (ℓ * g))).1 = (r₀ : ZMod ℓ) := by rw [map_natCast]; rfl
      have h3 : (r₀ : ZMod (ℓ * g)) = eℓg.symm (0, (v₀ : ZMod g)) := ZMod.natCast_zmod_val _
      rw [← h2, h3, h1]
    have hr₀_v0 : (r₀ : ZMod g) = (v₀ : ZMod g) := by
      have h1 := congrArg Prod.snd (eℓg.apply_symm_apply (0, (v₀ : ZMod g)))
      have h2 : (eℓg (r₀ : ZMod (ℓ * g))).2 = (r₀ : ZMod g) := by rw [map_natCast]; rfl
      have h3 : (r₀ : ZMod (ℓ * g)) = eℓg.symm (0, (v₀ : ZMod g)) := ZMod.natCast_zmod_val _
      rw [← h2, h3, h1]
    -- Bijection `k ∈ range (u / ℓ) ↦ ((r₀ + (ℓ * g) * k : ℕ) : ZMod t)`.
    symm
    rw [← Finset.card_range (u / ℓ)]
    refine Finset.card_bij (fun k _ => ((r₀ + (ℓ * g) * k : ℕ) : ZMod t)) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      have hlt_t : r₀ + (ℓ * g) * k < t := by
        have hk1 : k + 1 ≤ u / ℓ := hk
        have hmul_eq : (ℓ * g) * (u / ℓ) = t := by
          dsimp only [t]
          calc
            (ℓ * g) * (u / ℓ) = (ℓ * (u / ℓ)) * g := by ring
            _ = u * g := by rw [Nat.mul_div_cancel' hℓu]
        calc
          r₀ + (ℓ * g) * k < (ℓ * g) + (ℓ * g) * k := Nat.add_lt_add_right hr₀_lt _
          _ = (ℓ * g) * (k + 1) := by ring
          _ ≤ (ℓ * g) * (u / ℓ) := Nat.mul_le_mul_left _ hk1
          _ = t := hmul_eq
      have hval : (((r₀ + (ℓ * g) * k : ℕ) : ZMod t)).val = r₀ + (ℓ * g) * k := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_t]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hval]
        push_cast
        have hg0 : (g : ZMod g) = 0 := ZMod.natCast_self g
        rw [hg0, mul_zero, zero_mul, add_zero, hr₀_v0]
      · rw [hval]
        have hℓ_r0 : ℓ ∣ r₀ := (ZMod.natCast_eq_zero_iff r₀ ℓ).mp hr₀_0
        exact dvd_add hℓ_r0 (dvd_mul_of_dvd_left (dvd_mul_right ℓ g) k)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_range] at hk₁ hk₂
      have hmul_eq : (ℓ * g) * (u / ℓ) = t := by
        dsimp only [t]
        calc (ℓ * g) * (u / ℓ) = (ℓ * (u / ℓ)) * g := by ring
        _ = u * g := by rw [Nat.mul_div_cancel' hℓu]
      have hlt1 : r₀ + (ℓ * g) * k₁ < t := by
        calc r₀ + (ℓ * g) * k₁ < (ℓ * g) + (ℓ * g) * k₁ := Nat.add_lt_add_right hr₀_lt _
        _ = (ℓ * g) * (k₁ + 1) := by ring
        _ ≤ (ℓ * g) * (u / ℓ) := Nat.mul_le_mul_left _ hk₁
        _ = t := hmul_eq
      have hlt2 : r₀ + (ℓ * g) * k₂ < t := by
        calc r₀ + (ℓ * g) * k₂ < (ℓ * g) + (ℓ * g) * k₂ := Nat.add_lt_add_right hr₀_lt _
        _ = (ℓ * g) * (k₂ + 1) := by ring
        _ ≤ (ℓ * g) * (u / ℓ) := Nat.mul_le_mul_left _ hk₂
        _ = t := hmul_eq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
      have hℓg_pos : 0 < ℓ * g := Nat.mul_pos hℓ_pos (NeZero.pos g)
      have : (ℓ * g) * k₁ = (ℓ * g) * k₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left hℓg_pos this
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyg, hℓy⟩
      have hyg_mod := (Finset.mem_filter.mp hyg).2
      have hmod_ℓg : (y.val : ZMod (ℓ * g)) = (r₀ : ZMod (ℓ * g)) := by
        apply eℓg.injective
        have h1 : (eℓg (y.val : ZMod (ℓ * g))).1 = (y.val : ZMod ℓ) := by rw [map_natCast]; rfl
        have h2 : (eℓg (y.val : ZMod (ℓ * g))).2 = (y.val : ZMod g) := by rw [map_natCast]; rfl
        have h3 : (eℓg (r₀ : ZMod (ℓ * g))).1 = (r₀ : ZMod ℓ) := by rw [map_natCast]; rfl
        have h4 : (eℓg (r₀ : ZMod (ℓ * g))).2 = (r₀ : ZMod g) := by rw [map_natCast]; rfl
        refine Prod.ext ?_ ?_
        · rw [h1, h3, hr₀_0, (ZMod.natCast_eq_zero_iff y.val ℓ).mpr hℓy]
        · rw [h2, h4, hyg_mod, hr₀_v0]
      have hmod_nat : y.val % (ℓ * g) = r₀ := by
        have := congrArg ZMod.val hmod_ℓg
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr₀_lt] at this
        exact this
      refine ⟨y.val / (ℓ * g), ?_, ?_⟩
      · rw [Finset.mem_range]
        have hy_lt : y.val < t := ZMod.val_lt y
        have hmul_eq : (ℓ * g) * (u / ℓ) = t := by
          dsimp only [t]
          calc (ℓ * g) * (u / ℓ) = (ℓ * (u / ℓ)) * g := by ring
          _ = u * g := by rw [Nat.mul_div_cancel' hℓu]
        exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hℓ_pos (NeZero.pos g))).mpr (by rw [mul_comm, hmul_eq]; exact hy_lt)
      · dsimp only
        have hdecomp : r₀ + (ℓ * g) * (y.val / (ℓ * g)) = y.val := by
          rw [← hmod_nat, add_comm]
          exact Nat.div_add_mod y.val (ℓ * g)
        rw [hdecomp, ZMod.natCast_zmod_val]
  -- Now apply Möbius inversion over `y ∈ Yg`!
  let D_cop := u.divisors.filter (fun ℓ => Nat.Coprime ℓ S)
  have hYset_ind : ∀ y ∈ Yg,
      (if Nat.Coprime y.val u then (1 : ℝ) else 0) =
        ∑ ℓ ∈ D_cop, if ℓ ∣ y.val then ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) else 0 := by
    intro y hy
    have hyg_mod := (Finset.mem_filter.mp hy).2
    -- Since `y ≡ v₀ (mod g)` and `(v₀, g) = 1`, `Nat.Coprime y.val g`, so `gcd(y.val, u)` is coprime to `S`!
    have hy_cop_g : Nat.Coprime y.val g := by
      by_contra hncop
      obtain ⟨p, hp, hpy, hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
      have hg_dvd : (g : ℤ) ∣ ((y.val : ℤ) - v₀) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp (by push_cast; exact sub_eq_zero.mpr hyg_mod)
      have hp_diff : (p : ℤ) ∣ ((y.val : ℤ) - v₀) := dvd_trans (Int.natCast_dvd_natCast.mpr hpg) hg_dvd
      have hp_v0 : (p : ℤ) ∣ v₀ := by
        have := dvd_sub (Int.natCast_dvd_natCast.mpr hpy) hp_diff
        simpa using this
      have := Nat.dvd_gcd (Int.natCast_dvd.mp hp_v0) hpg
      rw [hv0_cop_g.gcd_eq_one] at this
      exact hp.not_dvd_one this
    have hgcd_cop_S : Nat.Coprime (Nat.gcd y.val u) S := by
      by_contra hncop
      obtain ⟨p, hp, hpd, hpS⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
      have hpy : p ∣ y.val := dvd_trans hpd (Nat.gcd_dvd_left y.val u)
      have hpu : p ∣ u := dvd_trans hpd (Nat.gcd_dvd_right y.val u)
      have hpg : p ∣ g := Nat.dvd_gcd hpu hpS
      have := Nat.dvd_gcd hpy hpg
      rw [hy_cop_g.gcd_eq_one] at this
      exact hp.not_dvd_one this
    have hfilt : D_cop.filter (fun ℓ => ℓ ∣ y.val) = (Nat.gcd y.val u).divisors := by
      ext ℓ
      simp only [D_cop, Finset.mem_filter, Nat.mem_divisors]
      have hgcd_ne : Nat.gcd y.val u ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right y.val (NeZero.pos u))
      constructor
      · rintro ⟨⟨⟨hℓu, _⟩, _⟩, hℓy⟩
        exact ⟨Nat.dvd_gcd hℓy hℓu, hgcd_ne⟩
      · rintro ⟨hℓd, _⟩
        have hℓy : ℓ ∣ y.val := dvd_trans hℓd (Nat.gcd_dvd_left y.val u)
        have hℓu : ℓ ∣ u := dvd_trans hℓd (Nat.gcd_dvd_right y.val u)
        exact ⟨⟨⟨hℓu, NeZero.ne u⟩, hgcd_cop_S.coprime_dvd_left hℓd⟩, hℓy⟩
    have hsum_eq :
        ∑ ℓ ∈ D_cop, (if ℓ ∣ y.val then ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) else 0) =
          ((∑ ℓ ∈ (Nat.gcd y.val u).divisors, ArithmeticFunction.moebius ℓ : ℤ) : ℝ) := by
      rw [← Finset.sum_filter, hfilt, Int.cast_sum]
    rw [hsum_eq]
    have hsum_m : ∑ ℓ ∈ (Nat.gcd y.val u).divisors, ArithmeticFunction.moebius ℓ =
        if Nat.gcd y.val u = 1 then 1 else 0 := by
      have h := ArithmeticFunction.moebius_mul_coe_zeta
      have hval := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd y.val u)) h
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at hval
      -- Evaluate directly via `Nat.sum_divisorsAntidiagonal`!
      rw [Nat.sum_divisorsAntidiagonal (f := fun x y => ArithmeticFunction.moebius x *
        ((if y = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))] at hval
      have hclean :
          ∑ x ∈ (Nat.gcd y.val u).divisors,
            ArithmeticFunction.moebius x * ((if Nat.gcd y.val u / x = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
          ∑ x ∈ (Nat.gcd y.val u).divisors, ArithmeticFunction.moebius x := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hgcd_pos : 0 < Nat.gcd y.val u := Nat.gcd_pos_of_pos_right y.val (NeZero.pos u)
        have hx_le : x ≤ Nat.gcd y.val u := Nat.le_of_dvd hgcd_pos (Nat.dvd_of_mem_divisors hx)
        have hx_pos : 0 < x := Nat.pos_of_mem_divisors hx
        have hdiv_ne : Nat.gcd y.val u / x ≠ 0 := Nat.ne_of_gt (Nat.div_pos hx_le hx_pos)
        simp [hdiv_ne]
      rw [← hclean]
      exact hval
    rw [hsum_m]
    unfold Nat.Coprime
    split_ifs <;> simp
  -- Sum `hYset_ind` over `y ∈ Yg` and match `wS_eq_moebius_sum`!
  have hYset_card_r : (Yset.card : ℝ) =
      (u : ℝ) * ∑ ℓ ∈ D_cop, ((ArithmeticFunction.moebius ℓ : ℤ) : ℝ) / (ℓ : ℝ) := by
    have hYset_filt : Yset = Yg.filter (fun y => Nat.Coprime y.val u) := by
      ext y; simp [Yset, Yg]
    have h1 : (Yset.card : ℝ) = ∑ y ∈ Yg, if Nat.Coprime y.val u then (1 : ℝ) else 0 := by
      rw [hYset_filt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, Finset.sum_congr rfl hYset_ind, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
    rcases Finset.mem_filter.mp hℓ with ⟨hℓu_mem, hℓS⟩
    have hℓu : ℓ ∣ u := Nat.dvd_of_mem_divisors hℓu_mem
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_mem_divisors hℓu_mem))
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hYg_card ℓ hℓu hℓS]
    have hdiv_r : ((u / ℓ : ℕ) : ℝ) = (u : ℝ) / (ℓ : ℝ) := by
      rw [Nat.cast_div hℓu hℓ_ne]
    rw [hdiv_r]
    ring
  rw [hcard_V, hcard_Y, hYset_card_r, wS_eq_moebius_sum (NeZero.ne u) (NeZero.ne S)]

/-- Exact Kloosterman averaging bound `(eq:kloost-avg)` of Lemma 3.1:
with `g = gcd(u, S)`, `b = S / g`, `t = u * g`, `γ * b ≡ 1 (mod t)`, and `ξ = u d₀ - H`,
for every frequency `(m, n) ∈ ℤ²`:
`‖∑_{(c, v) ∈ R_u} e((m c + n v) / (u S))‖ ≤ (1 / g) ∑_{j : ZMod g} ‖K_t(γ n + j u, γ m ξ)‖`. -/
theorem exp_sum_Ru_le_kloosterman_avg {u S : ℕ} [NeZero u] [NeZero S]
    {u₀ c₀ v₀ d₀ H γ : ℤ}
    (hS_sqf : Squarefree S)
    (hu_mod : (u : ZMod S) = (u₀ : ZMod S))
    (hdet0 : ((u₀ * d₀ - c₀ * v₀ : ℤ) : ZMod S) = (H : ZMod S))
    (m n : ℤ)
    (hγ : γ * ((S / Nat.gcd u S : ℕ) : ℤ) ≡ 1 [ZMOD ((u * Nat.gcd u S : ℕ) : ℤ)]) :
    haveI : NeZero (u * Nat.gcd u S) := ⟨mul_ne_zero (NeZero.ne u) (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left S (NeZero.pos u)))⟩
    haveI : NeZero (Nat.gcd u S) := ⟨Nat.ne_of_gt (Nat.gcd_pos_of_pos_left S (NeZero.pos u))⟩
    ‖∑ cv ∈ localRoots u S c₀ v₀ d₀ H,
        eC (((m * (cv.1.val : ℤ) + n * (cv.2.val : ℤ) : ℤ) : ℝ) / ((u * S : ℕ) : ℝ))‖ ≤
      (1 / (Nat.gcd u S : ℝ)) *
        ∑ j : ZMod (Nat.gcd u S),
          ‖kloosterman (u * Nat.gcd u S) (γ * n + (j.val : ℤ) * (u : ℤ))
            (γ * m * ((u : ℤ) * d₀ - H))‖ := by
  set g : ℕ := Nat.gcd u S
  set b : ℕ := S / g
  set t : ℕ := u * g
  set ξ : ℤ := (u : ℤ) * d₀ - H
  have hg_dvd_u : g ∣ u := Nat.gcd_dvd_left u S
  have hg_dvd_S : g ∣ S := Nat.gcd_dvd_right u S
  have hgb_eq : g * b = S := Nat.mul_div_cancel' hg_dvd_S
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left S (NeZero.pos u)
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg_pos
  have hb_ne : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hgb_eq; exact NeZero.ne S hgb_eq.symm
  have ht_ne : t ≠ 0 := mul_ne_zero (NeZero.ne u) hg_ne
  haveI : NeZero g := ⟨hg_ne⟩
  haveI : NeZero b := ⟨hb_ne⟩
  haveI : NeZero t := ⟨ht_ne⟩
  haveI : NeZero (u * S) := ⟨mul_ne_zero (NeZero.ne u) (NeZero.ne S)⟩
  have hcop_gb : Nat.Coprime g b := (Nat.squarefree_mul_iff.mp (hgb_eq.symm ▸ hS_sqf)).1
  have hcop_bu : Nat.Coprime b u := by
    by_contra hncop
    obtain ⟨p, hp, hpb, hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
    have hpS : p ∣ S := dvd_trans hpb (by rw [← hgb_eq]; exact dvd_mul_left b g)
    have hpg : p ∣ g := Nat.dvd_gcd hpu hpS
    have := Nat.dvd_gcd hpg hpb
    rw [hcop_gb.gcd_eq_one] at this
    exact hp.not_dvd_one this
  have hcop_tb : Nat.Coprime t b := Nat.Coprime.mul_left hcop_bu.symm hcop_gb
  have hq_eq : u * S = t * b := by dsimp only [t]; rw [← hgb_eq]; ring
  -- Write `γ * b + δ * t = 1` from `hγ`.
  obtain ⟨δ', hδ'⟩ := Int.modEq_iff_dvd.mp hγ
  set δ : ℤ := δ'
  have hbez : γ * (b : ℤ) + δ * (t : ℤ) = 1 := by
    dsimp only [δ]
    linear_combination -hδ'
  -- Map `localRoots` bijectively onto `Y_u = {y : (ZMod t)ˣ | y ≡ v₀ (mod g)}`.
  let Y_u : Finset (ZMod t)ˣ := Finset.univ.filter (fun y => ((y : ZMod t).val : ZMod g) = (v₀ : ZMod g))
  let eCast : ZMod (u * S) ≃+* ZMod (t * b) := ZMod.ringEquivCongr hq_eq
  let eCRT : ZMod (u * S) ≃+* ZMod t × ZMod b := eCast.trans (ZMod.chineseRemainder hcop_tb)
  have hmap_nat : ∀ k : ℕ, eCRT (k : ZMod (u * S)) = ((k : ZMod t), (k : ZMod b)) := by
    intro k; rw [map_natCast]; rfl
  -- Note `Nat.Coprime x u ↔ Nat.Coprime x t` since `t = u * g` and `g ∣ u`.
  have hcop_u_iff_t : ∀ x : ℕ, Nat.Coprime x u ↔ Nat.Coprime x t := by
    intro x
    constructor
    · intro hx; exact Nat.Coprime.mul_right hx (hx.coprime_dvd_right hg_dvd_u)
    · intro hx; exact hx.coprime_dvd_right (dvd_mul_right u g)
  -- Express the sum over `localRoots` as a unit-modulus phase times a sum over `y ∈ Y_u`.
  have hsum_Yu :
      ∑ cv ∈ localRoots u S c₀ v₀ d₀ H,
          eC (((m * (cv.1.val : ℤ) + n * (cv.2.val : ℤ) : ℤ) : ℝ) / ((u * S : ℕ) : ℝ)) =
        eC (((δ * (m * c₀ + n * v₀) : ℤ) : ℝ) / (b : ℝ)) *
          ∑ y ∈ Y_u,
            eMod t (((γ * n : ℤ) : ZMod t) * (y : ZMod t) +
              ((γ * m * ξ : ℤ) : ZMod t) * ((y⁻¹ : (ZMod t)ˣ) : ZMod t)) := by
    rw [Finset.mul_sum]
    have hcop_proj : ∀ cv ∈ localRoots u S c₀ v₀ d₀ H, Nat.Coprime (eCRT cv.2).1.val t := by
      intro cv hcv
      have hv_cop := (Finset.mem_filter.mp hcv).2.2.2.1
      have he1 : (eCRT cv.2).1 = (cv.2.val : ZMod t) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val cv.2, hmap_nat]
      have hmod : (eCRT cv.2).1.val ≡ cv.2.val [MOD t] := by
        rw [he1, ZMod.val_natCast]; exact Nat.mod_modEq cv.2.val t
      exact (coprime_iff_of_modEq hmod).mpr ((hcop_u_iff_t cv.2.val).mp hv_cop)
    refine Finset.sum_nbij'
      (fun cv => if h : cv ∈ localRoots u S c₀ v₀ d₀ H then
          ZMod.unitOfCoprime (eCRT cv.2).1.val (hcop_proj cv h) else 1)
      (fun y =>
        let v := eCRT.symm ((y : ZMod t), (v₀ : ZMod b))
        if h : (v.val : ZMod S) = (v₀ : ZMod S) ∧ Nat.Coprime v.val u then
          (Classical.choose (Ru_unique_c_for_v hu_mod hdet0 v h.1 h.2), v)
        else (0, 0))
      ?_ ?_ ?_ ?_ ?_
    · -- MapsTo `localRoots → Y_u`
      intro cv hcv
      dsimp only
      rw [dif_pos hcv]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hv_mod := (Finset.mem_filter.mp hcv).2.1
      have hS_dvd : (S : ℤ) ∣ ((cv.2.val : ℤ) - v₀) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mp (by push_cast; exact sub_eq_zero.mpr hv_mod)
      have he1 : (eCRT cv.2).1 = (cv.2.val : ZMod t) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val cv.2, hmap_nat]
      have huval : ((ZMod.unitOfCoprime (eCRT cv.2).1.val (hcop_proj cv hcv) : (ZMod t)ˣ) : ZMod t).val =
          cv.2.val % t := by
        change (((eCRT cv.2).1.val : ℕ) : ZMod t).val = _
        rw [ZMod.natCast_zmod_val, he1, ZMod.val_natCast]
      rw [huval]
      have hmod_g : ((cv.2.val % t : ℕ) : ZMod g) = (cv.2.val : ZMod g) := by
        have h1 : cv.2.val % t ≡ cv.2.val [MOD g] :=
          Nat.ModEq.of_dvd (dvd_mul_left g u) (Nat.mod_modEq cv.2.val t)
        exact (ZMod.natCast_eq_natCast_iff _ _ g).mpr h1
      rw [hmod_g]
      have hg_dvd : (g : ℤ) ∣ ((cv.2.val : ℤ) - v₀) := dvd_trans (Int.natCast_dvd_natCast.mpr hg_dvd_S) hS_dvd
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mpr hg_dvd
      push_cast at h0
      exact sub_eq_zero.mp h0
    · -- MapsTo `Y_u → localRoots`
      intro y hy
      dsimp only
      set v := eCRT.symm ((y : ZMod t), (v₀ : ZMod b))
      have hv_ok : (v.val : ZMod S) = (v₀ : ZMod S) ∧ Nat.Coprime v.val u := by
        have he1 : (v.val : ZMod t) = (y : ZMod t) := by
          have := congrArg Prod.fst (eCRT.apply_symm_apply ((y : ZMod t), (v₀ : ZMod b)))
          have h2 : (eCRT v).1 = (v.val : ZMod t) := by conv_lhs => rw [← ZMod.natCast_zmod_val v, hmap_nat]
          rwa [h2] at this
        have he2 : (v.val : ZMod b) = (v₀ : ZMod b) := by
          have := congrArg Prod.snd (eCRT.apply_symm_apply ((y : ZMod t), (v₀ : ZMod b)))
          have h2 : (eCRT v).2 = (v.val : ZMod b) := by conv_lhs => rw [← ZMod.natCast_zmod_val v, hmap_nat]
          rwa [h2] at this
        have hcop_v : Nat.Coprime v.val u := by
          have hcop_y : Nat.Coprime (y : ZMod t).val t :=
            (ZMod.isUnit_iff_coprime _ _).mp (by simp)
          have hmod_t : v.val ≡ (y : ZMod t).val [MOD t] :=
            (ZMod.natCast_eq_natCast_iff _ _ t).mp (by rw [he1, ZMod.natCast_zmod_val])
          exact (hcop_u_iff_t v.val).mpr ((coprime_iff_of_modEq hmod_t).mpr hcop_y)
        have hg_mod : (v.val : ZMod g) = (v₀ : ZMod g) := by
          have hmod_g : v.val ≡ (y : ZMod t).val [MOD g] :=
            Nat.ModEq.of_dvd (dvd_mul_left g u)
              ((ZMod.natCast_eq_natCast_iff _ _ t).mp (by rw [he1, ZMod.natCast_zmod_val]))
          have h1 : (v.val : ZMod g) = ((y : ZMod t).val : ZMod g) :=
            (ZMod.natCast_eq_natCast_iff _ _ g).mpr hmod_g
          rw [h1]
          exact (Finset.mem_filter.mp hy).2
        have hg_dvd : (g : ℤ) ∣ ((v.val : ℤ) - v₀) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp (by push_cast; exact sub_eq_zero.mpr hg_mod)
        have hb_dvd : (b : ℤ) ∣ ((v.val : ℤ) - v₀) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp (by push_cast; exact sub_eq_zero.mpr he2)
        have hcop_z : IsCoprime (g : ℤ) (b : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          simpa [Int.gcd_natCast_natCast] using hcop_gb.gcd_eq_one
        have hS_dvd : (S : ℤ) ∣ ((v.val : ℤ) - v₀) := by
          have : ((g * b : ℕ) : ℤ) ∣ ((v.val : ℤ) - v₀) := by push_cast; exact hcop_z.mul_dvd hg_dvd hb_dvd
          rwa [hgb_eq] at this
        have hS_mod : (v.val : ZMod S) = (v₀ : ZMod S) := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mpr hS_dvd
          push_cast at h0; exact sub_eq_zero.mp h0
        exact ⟨hS_mod, hcop_v⟩
      rw [dif_pos hv_ok]
      have hspec := Classical.choose_spec (Ru_unique_c_for_v hu_mod hdet0 v hv_ok.1 hv_ok.2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ok.1, hspec.1.1, hv_ok.2, hspec.1.2⟩
    · -- LeftInv
      intro cv hcv
      dsimp only
      rw [dif_pos hcv]
      have hv_eq : eCRT.symm ((ZMod.unitOfCoprime (eCRT cv.2).1.val (hcop_proj cv hcv) : ZMod t), (v₀ : ZMod b)) = cv.2 := by
        apply eCRT.injective
        rw [eCRT.apply_symm_apply]
        refine Prod.ext ?_ ?_
        · change (((eCRT cv.2).1.val : ℕ) : ZMod t) = (eCRT cv.2).1
          exact ZMod.natCast_zmod_val _
        · have hv_mod := (Finset.mem_filter.mp hcv).2.1
          have hS_dvd : (S : ℤ) ∣ ((cv.2.val : ℤ) - v₀) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mp (by push_cast; exact sub_eq_zero.mpr hv_mod)
          have hb_dvd : (b : ℤ) ∣ ((cv.2.val : ℤ) - v₀) :=
            dvd_trans (Int.natCast_dvd_natCast.mpr (by rw [← hgb_eq]; exact dvd_mul_left b g)) hS_dvd
          have he2 : (eCRT cv.2).2 = (cv.2.val : ZMod b) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val cv.2, hmap_nat]
          rw [he2]
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mpr hb_dvd
          push_cast at h0
          exact (sub_eq_zero.mp h0).symm
      rw [hv_eq]
      rcases Finset.mem_filter.mp hcv with ⟨_, hv_mod, hc_mod, hv_cop, hcv_mul⟩
      rw [dif_pos ⟨hv_mod, hv_cop⟩]
      have hspec := Classical.choose_spec (Ru_unique_c_for_v hu_mod hdet0 cv.2 hv_mod hv_cop)
      exact Prod.ext (hspec.2 cv.1 ⟨hc_mod, hcv_mul⟩).symm rfl
    · -- RightInv
      intro y hy
      dsimp only
      set v := eCRT.symm ((y : ZMod t), (v₀ : ZMod b))
      have hv_ok : (v.val : ZMod S) = (v₀ : ZMod S) ∧ Nat.Coprime v.val u := by
        have he1 : (v.val : ZMod t) = (y : ZMod t) := by
          have := congrArg Prod.fst (eCRT.apply_symm_apply ((y : ZMod t), (v₀ : ZMod b)))
          have h2 : (eCRT v).1 = (v.val : ZMod t) := by conv_lhs => rw [← ZMod.natCast_zmod_val v, hmap_nat]
          rwa [h2] at this
        have he2 : (v.val : ZMod b) = (v₀ : ZMod b) := by
          have := congrArg Prod.snd (eCRT.apply_symm_apply ((y : ZMod t), (v₀ : ZMod b)))
          have h2 : (eCRT v).2 = (v.val : ZMod b) := by conv_lhs => rw [← ZMod.natCast_zmod_val v, hmap_nat]
          rwa [h2] at this
        have hcop_v : Nat.Coprime v.val u := by
          have hcop_y : Nat.Coprime (y : ZMod t).val t := (ZMod.isUnit_iff_coprime _ _).mp (by simp)
          have hmod_t : v.val ≡ (y : ZMod t).val [MOD t] :=
            (ZMod.natCast_eq_natCast_iff _ _ t).mp (by rw [he1, ZMod.natCast_zmod_val])
          exact (hcop_u_iff_t v.val).mpr ((coprime_iff_of_modEq hmod_t).mpr hcop_y)
        have hg_mod : (v.val : ZMod g) = (v₀ : ZMod g) := by
          have hmod_g : v.val ≡ (y : ZMod t).val [MOD g] :=
            Nat.ModEq.of_dvd (dvd_mul_left g u)
              ((ZMod.natCast_eq_natCast_iff _ _ t).mp (by rw [he1, ZMod.natCast_zmod_val]))
          have h1 : (v.val : ZMod g) = ((y : ZMod t).val : ZMod g) :=
            (ZMod.natCast_eq_natCast_iff _ _ g).mpr hmod_g
          rw [h1]; exact (Finset.mem_filter.mp hy).2
        have hg_dvd : (g : ℤ) ∣ ((v.val : ℤ) - v₀) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ g).mp (by push_cast; exact sub_eq_zero.mpr hg_mod)
        have hb_dvd : (b : ℤ) ∣ ((v.val : ℤ) - v₀) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ b).mp (by push_cast; exact sub_eq_zero.mpr he2)
        have hcop_z : IsCoprime (g : ℤ) (b : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          simpa [Int.gcd_natCast_natCast] using hcop_gb.gcd_eq_one
        have hS_dvd : (S : ℤ) ∣ ((v.val : ℤ) - v₀) := by
          have : ((g * b : ℕ) : ℤ) ∣ ((v.val : ℤ) - v₀) := by push_cast; exact hcop_z.mul_dvd hg_dvd hb_dvd
          rwa [hgb_eq] at this
        have hS_mod : (v.val : ZMod S) = (v₀ : ZMod S) := by
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mpr hS_dvd
          push_cast at h0; exact sub_eq_zero.mp h0
        exact ⟨hS_mod, hcop_v⟩
      rw [dif_pos hv_ok]
      have hmem : (Classical.choose (Ru_unique_c_for_v hu_mod hdet0 v hv_ok.1 hv_ok.2), v) ∈ localRoots u S c₀ v₀ d₀ H := by
        have hspec := Classical.choose_spec (Ru_unique_c_for_v hu_mod hdet0 v hv_ok.1 hv_ok.2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ok.1, hspec.1.1, hv_ok.2, hspec.1.2⟩
      rw [dif_pos hmem]
      apply Units.ext
      change (((eCRT v).1.val : ℕ) : ZMod t) = (y : ZMod t)
      rw [ZMod.natCast_zmod_val, eCRT.apply_symm_apply]
    · -- Summand equality!
      intro cv hcv
      dsimp only
      rw [dif_pos hcv]
      set y : (ZMod t)ˣ := ZMod.unitOfCoprime (eCRT cv.2).1.val (hcop_proj cv hcv)
      rcases Finset.mem_filter.mp hcv with ⟨_, hv_mod, hc_mod, _, hcv_mul⟩
      -- Show `(cv.2.val : ZMod t) = (y : ZMod t)` and `(cv.1.val : ZMod t) = (ξ : ZMod t) * y⁻¹`.
      have hv_t : (cv.2.val : ZMod t) = (y : ZMod t) := by
        have he1 : (eCRT cv.2).1 = (cv.2.val : ZMod t) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val cv.2, hmap_nat]
        change (cv.2.val : ZMod t) = (((eCRT cv.2).1.val : ℕ) : ZMod t)
        rw [ZMod.natCast_zmod_val, he1]
      have hc_t : (cv.1.val : ZMod t) = (ξ : ZMod t) * ((y⁻¹ : (ZMod t)ˣ) : ZMod t) := by
        have hq_dvd : ((u * S : ℕ) : ℤ) ∣ ((cv.1.val : ℤ) * (cv.2.val : ℤ) - ξ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simp only [ZMod.natCast_zmod_val]
          exact sub_eq_zero.mpr hcv_mul
        have ht_dvd : (t : ℤ) ∣ ((cv.1.val : ℤ) * (cv.2.val : ℤ) - ξ) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (by rw [hq_eq]; exact dvd_mul_right t b)) hq_dvd
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ t).mpr ht_dvd
        push_cast at h0
        have hmul_t : (cv.1.val : ZMod t) * (y : ZMod t) = (ξ : ZMod t) := by
          rw [← hv_t]
          exact sub_eq_zero.mp h0
        have := congrArg (fun x => x * ((y⁻¹ : (ZMod t)ˣ) : ZMod t)) hmul_t
        simpa [mul_assoc, ← Units.val_mul] using this
      -- Mod `b`, `cv.1 ≡ c₀` and `cv.2 ≡ v₀`.
      have hmod_b : (δ * (m * (cv.1.val : ℤ) + n * (cv.2.val : ℤ))) ≡
          (δ * (m * c₀ + n * v₀)) [ZMOD (b : ℤ)] := by
        have hS_c : (S : ℤ) ∣ ((cv.1.val : ℤ) - c₀) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mp (by push_cast; exact sub_eq_zero.mpr hc_mod)
        have hS_v : (S : ℤ) ∣ ((cv.2.val : ℤ) - v₀) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ S).mp (by push_cast; exact sub_eq_zero.mpr hv_mod)
        have hb_dvd_S : (b : ℤ) ∣ (S : ℤ) := Int.natCast_dvd_natCast.mpr (by rw [← hgb_eq]; exact dvd_mul_left b g)
        have hb_c : (b : ℤ) ∣ ((cv.1.val : ℤ) - c₀) := dvd_trans hb_dvd_S hS_c
        have hb_v : (b : ℤ) ∣ ((cv.2.val : ℤ) - v₀) := dvd_trans hb_dvd_S hS_v
        refine Int.modEq_iff_dvd.mpr ?_
        have hlin : δ * (m * c₀ + n * v₀) - δ * (m * (cv.1.val : ℤ) + n * (cv.2.val : ℤ)) =
            -(δ * m) * ((cv.1.val : ℤ) - c₀) + -(δ * n) * ((cv.2.val : ℤ) - v₀) := by ring
        rw [hlin]
        exact dvd_add (dvd_mul_of_dvd_right hb_c _) (dvd_mul_of_dvd_right hb_v _)
      -- Combine via `1 / (u S) = γ / t + δ / b`!
      have ht_ne_r : (t : ℝ) ≠ 0 := by exact_mod_cast ht_ne
      have hb_ne_r : (b : ℝ) ≠ 0 := by exact_mod_cast hb_ne
      have hq_r : ((u * S : ℕ) : ℝ) = (t : ℝ) * (b : ℝ) := by exact_mod_cast hq_eq
      have hbez_r : (γ : ℝ) * (b : ℝ) + (δ : ℝ) * (t : ℝ) = 1 := by exact_mod_cast hbez
      have hsplit_phase :
          (((m * (cv.1.val : ℤ) + n * (cv.2.val : ℤ) : ℤ) : ℝ) / ((u * S : ℕ) : ℝ)) =
            (((δ * (m * (cv.1.val : ℤ) + n * (cv.2.val : ℤ)) : ℤ) : ℝ) / (b : ℝ)) +
              (((γ * (m * (cv.1.val : ℤ) + n * (cv.2.val : ℤ)) : ℤ) : ℝ) / (t : ℝ)) := by
        rw [hq_r]
        push_cast
        field_simp [ht_ne_r, hb_ne_r]
        linear_combination ((m : ℝ) * (cv.1.val : ℝ) + (n : ℝ) * (cv.2.val : ℝ)) * hbez_r.symm
      rw [hsplit_phase, eC_add, eC_div_eq_of_modEq hmod_b]
      congr 1
      rw [← eMod_intCast t]
      congr 1
      push_cast
      rw [hv_t, hc_t]
      ring
  -- Now detect `y ∈ Y_u` via additive character orthogonality modulo `g`!
  have horth :
      ∑ y ∈ Y_u,
          eMod t (((γ * n : ℤ) : ZMod t) * (y : ZMod t) +
            ((γ * m * ξ : ℤ) : ZMod t) * ((y⁻¹ : (ZMod t)ˣ) : ZMod t)) =
        ((1 / (g : ℂ)) *
          ∑ j : ZMod g,
            eMod g (-((j.val : ℤ) : ZMod g) * (v₀ : ZMod g)) *
              kloosterman t (γ * n + (j.val : ℤ) * (u : ℤ)) (γ * m * ξ)) := by
    have hg_ne_c : (g : ℂ) ≠ 0 := by exact_mod_cast hg_ne
    have hdet_y : ∀ y : (ZMod t)ˣ,
        (if y ∈ Y_u then (1 : ℂ) else 0) =
          (1 / (g : ℂ)) * ∑ j : ZMod g, eMod g (j * (((y : ZMod t).val : ZMod g) - (v₀ : ZMod g))) := by
      intro y
      have hsum := sum_eMod_eq g (((y : ZMod t).val : ZMod g) - (v₀ : ZMod g))
      have hcomm :
          ∑ j : ZMod g, eMod g (j * (((y : ZMod t).val : ZMod g) - (v₀ : ZMod g))) =
            ∑ j : ZMod g, eMod g ((((y : ZMod t).val : ZMod g) - (v₀ : ZMod g)) * j) :=
        Finset.sum_congr rfl (fun j _ => by rw [mul_comm])
      rw [hcomm, hsum]
      by_cases hy : y ∈ Y_u
      · have h0 : ((y : ZMod t).val : ZMod g) - (v₀ : ZMod g) = 0 :=
          sub_eq_zero.mpr (Finset.mem_filter.mp hy).2
        rw [if_pos hy, if_pos h0, one_div, inv_mul_cancel₀ hg_ne_c]
      · have hne0 : ((y : ZMod t).val : ZMod g) - (v₀ : ZMod g) ≠ 0 := by
          intro h0; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp h0⟩)
        rw [if_neg hy, if_neg hne0, mul_zero]
    -- Directly evaluate with `hdet_y` and swap sums!
    have hstep1 :
        ∑ y ∈ Y_u,
            eMod t (((γ * n : ℤ) : ZMod t) * (y : ZMod t) +
              ((γ * m * ξ : ℤ) : ZMod t) * ((y⁻¹ : (ZMod t)ˣ) : ZMod t)) =
          (1 / (g : ℂ)) * ∑ j : ZMod g, ∑ y : (ZMod t)ˣ,
            eMod g (j * (((y : ZMod t).val : ZMod g) - (v₀ : ZMod g))) *
              eMod t (((γ * n : ℤ) : ZMod t) * (y : ZMod t) +
                ((γ * m * ξ : ℤ) : ZMod t) * ((y⁻¹ : (ZMod t)ˣ) : ZMod t)) := by
      have hfilt : Finset.univ.filter (fun y : (ZMod t)ˣ => y ∈ Y_u) = Y_u := by ext y; simp
      calc
        ∑ y ∈ Y_u,
            eMod t (((γ * n : ℤ) : ZMod t) * (y : ZMod t) +
              ((γ * m * ξ : ℤ) : ZMod t) * ((y⁻¹ : (ZMod t)ˣ) : ZMod t))
            = ∑ y : (ZMod t)ˣ, (if y ∈ Y_u then (1 : ℂ) else 0) *
                eMod t (((γ * n : ℤ) : ZMod t) * (y : ZMod t) +
                  ((γ * m * ξ : ℤ) : ZMod t) * ((y⁻¹ : (ZMod t)ˣ) : ZMod t)) := by
              simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt]
        _ = ∑ y : (ZMod t)ˣ,
              ((1 / (g : ℂ)) * ∑ j : ZMod g, eMod g (j * (((y : ZMod t).val : ZMod g) - (v₀ : ZMod g)))) *
                eMod t (((γ * n : ℤ) : ZMod t) * (y : ZMod t) +
                  ((γ * m * ξ : ℤ) : ZMod t) * ((y⁻¹ : (ZMod t)ˣ) : ZMod t)) :=
              Finset.sum_congr rfl (fun y _ => by rw [hdet_y y])
        _ = (1 / (g : ℂ)) * ∑ y : (ZMod t)ˣ, ∑ j : ZMod g,
              eMod g (j * (((y : ZMod t).val : ZMod g) - (v₀ : ZMod g))) *
                eMod t (((γ * n : ℤ) : ZMod t) * (y : ZMod t) +
                  ((γ * m * ξ : ℤ) : ZMod t) * ((y⁻¹ : (ZMod t)ˣ) : ZMod t)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun y _ => ?_)
              rw [mul_assoc, Finset.sum_mul]
        _ = (1 / (g : ℂ)) * ∑ j : ZMod g, ∑ y : (ZMod t)ˣ,
              eMod g (j * (((y : ZMod t).val : ZMod g) - (v₀ : ZMod g))) *
                eMod t (((γ * n : ℤ) : ZMod t) * (y : ZMod t) +
                  ((γ * m * ξ : ℤ) : ZMod t) * ((y⁻¹ : (ZMod t)ˣ) : ZMod t)) := by
              rw [Finset.sum_comm]
    rw [hstep1]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold kloosterman
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    -- Show `eMod g (j * (y.val - v₀)) = eMod g (-j.val * v₀) * eMod t ((j.val * u) * y)`.
    have hsplit_g :
        eMod g (j * (((y : ZMod t).val : ZMod g) - (v₀ : ZMod g))) =
          eMod g (-((j.val : ℤ) : ZMod g) * (v₀ : ZMod g)) *
            eMod t ((((j.val : ℤ) * (u : ℤ) : ℤ) : ZMod t) * (y : ZMod t)) := by
      have harg : j * (((y : ZMod t).val : ZMod g) - (v₀ : ZMod g)) =
          (-((j.val : ℤ) : ZMod g) * (v₀ : ZMod g)) + (((j.val : ℤ) * ((y : ZMod t).val : ℤ) : ℤ) : ZMod g) := by
        push_cast
        simp only [ZMod.natCast_zmod_val]
        ring
      rw [harg, eMod_add]
      congr 1
      have hlhs_g : eMod g (((j.val : ℤ) * ((y : ZMod t).val : ℤ) : ℤ) : ZMod g) =
          eC ((((j.val : ℤ) * ((y : ZMod t).val : ℤ) : ℤ) : ℝ) / (g : ℝ)) := eMod_intCast g _
      have hrhs_t : eMod t ((((j.val : ℤ) * (u : ℤ) : ℤ) : ZMod t) * (y : ZMod t)) =
          eC ((((j.val : ℤ) * (u : ℤ) * ((y : ZMod t).val : ℤ) : ℤ) : ℝ) / (t : ℝ)) := by
        have hcast : (((j.val : ℤ) * (u : ℤ) : ℤ) : ZMod t) * (y : ZMod t) =
            (((j.val : ℤ) * (u : ℤ) * ((y : ZMod t).val : ℤ) : ℤ) : ZMod t) := by
          push_cast; simp
        rw [hcast, eMod_intCast]
      rw [hlhs_g, hrhs_t]
      congr 1
      have hu_ne_r : (u : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne u)
      have ht_r : (t : ℝ) = (u : ℝ) * (g : ℝ) := by exact_mod_cast (rfl : t = u * g)
      rw [ht_r]
      push_cast
      field_simp [hu_ne_r]
    rw [hsplit_g, mul_assoc, ← eMod_add]
    congr 2
    push_cast
    ring
  rw [hsum_Yu, norm_mul, norm_eC, one_mul, horth, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ‖∑ j : ZMod g,
        eMod g (-((j.val : ℤ) : ZMod g) * (v₀ : ZMod g)) *
          kloosterman t (γ * n + (j.val : ℤ) * (u : ℤ)) (γ * m * ξ)‖
        ≤ ∑ j : ZMod g,
            ‖eMod g (-((j.val : ℤ) : ZMod g) * (v₀ : ZMod g)) *
              kloosterman t (γ * n + (j.val : ℤ) * (u : ℤ)) (γ * m * ξ)‖ :=
          norm_sum_le _ _
    _ = ∑ j : ZMod g, ‖kloosterman t (γ * n + (j.val : ℤ) * (u : ℤ)) (γ * m * ξ)‖ := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [norm_mul, norm_eMod, one_mul]

/-!
## Section 3: 2D Fourier Torus-Box Discrepancy & Case 1 Exponent Arithmetic
-/

/-- 2D Fourier majorant–minorant discrepancy theorem (used in Lemma 3.1 Case 1):
if `Φ⁺, Φ⁻` bracket the indicator `χ` of a torus rectangle on a finite point set `P`
and admit Fourier decompositions `Φ^±(p) = c₀^± + ∑_{k ∈ Low} c_k^± e(k · p) + R^±(p)`
with `|c₀^± - area| ≤ E_mean`, `∑_{k ∈ Low} |c_k^±| ≤ M_low`, `|R^±(p)| ≤ M_tail`,
and uniform exponential-sum bound `‖∑_{p ∈ P} e(k · p)‖ ≤ E_exp` on `k ∈ Low`,
then `|(∑_{p ∈ P} χ p) - (#P) * area| ≤ (#P) * (E_mean + M_tail) + M_low * E_exp`. -/
theorem torus_rect_discrepancy_of_majorant_minorant {ι : Type*}
    (P : Finset ι) (px py : ι → ℝ) (χ Φ_plus Φ_minus R_plus R_minus : ι → ℝ)
    (Low : Finset (ℤ × ℤ)) (c_plus c_minus : ℤ × ℤ → ℂ)
    {area c0_plus c0_minus E_mean M_low M_tail E_exp : ℝ}
    (hE_exp : 0 ≤ E_exp)
    (hbracket : ∀ p ∈ P, Φ_minus p ≤ χ p ∧ χ p ≤ Φ_plus p)
    (hdecomp_plus : ∀ p ∈ P,
      (Φ_plus p : ℂ) = (c0_plus : ℂ) +
        (∑ k ∈ Low, c_plus k * eC ((k.1 : ℝ) * px p + (k.2 : ℝ) * py p)) + (R_plus p : ℂ))
    (hdecomp_minus : ∀ p ∈ P,
      (Φ_minus p : ℂ) = (c0_minus : ℂ) +
        (∑ k ∈ Low, c_minus k * eC ((k.1 : ℝ) * px p + (k.2 : ℝ) * py p)) + (R_minus p : ℂ))
    (hmean_plus : |c0_plus - area| ≤ E_mean)
    (hmean_minus : |c0_minus - area| ≤ E_mean)
    (hM_plus : ∑ k ∈ Low, ‖c_plus k‖ ≤ M_low)
    (hM_minus : ∑ k ∈ Low, ‖c_minus k‖ ≤ M_low)
    (hR_plus : ∀ p ∈ P, |R_plus p| ≤ M_tail)
    (hR_minus : ∀ p ∈ P, |R_minus p| ≤ M_tail)
    (hexp : ∀ k ∈ Low, ‖∑ p ∈ P, eC ((k.1 : ℝ) * px p + (k.2 : ℝ) * py p)‖ ≤ E_exp) :
    |(∑ p ∈ P, χ p) - (P.card : ℝ) * area| ≤
      (P.card : ℝ) * (E_mean + M_tail) + M_low * E_exp := by
  have hbound_aux : ∀ (Φ R : ι → ℝ) (c : ℤ × ℤ → ℂ) (c0 : ℝ),
      (∀ p ∈ P, (Φ p : ℂ) = (c0 : ℂ) +
        (∑ k ∈ Low, c k * eC ((k.1 : ℝ) * px p + (k.2 : ℝ) * py p)) + (R p : ℂ)) →
      |c0 - area| ≤ E_mean →
      ∑ k ∈ Low, ‖c k‖ ≤ M_low →
      (∀ p ∈ P, |R p| ≤ M_tail) →
      |(∑ p ∈ P, Φ p) - (P.card : ℝ) * area| ≤
        (P.card : ℝ) * (E_mean + M_tail) + M_low * E_exp := by
    intro Φ R c c0 hdec hmean hM hR
    have hsum_c :
        (((∑ p ∈ P, Φ p) - (P.card : ℝ) * area : ℝ) : ℂ) =
          (((P.card : ℝ) * (c0 - area) : ℝ) : ℂ) +
            (∑ k ∈ Low, c k * (∑ p ∈ P, eC ((k.1 : ℝ) * px p + (k.2 : ℝ) * py p))) +
            ((∑ p ∈ P, R p : ℝ) : ℂ) := by
      have h1 : ∑ p ∈ P, (Φ p : ℂ) =
          (P.card : ℂ) * (c0 : ℂ) +
            (∑ k ∈ Low, c k * (∑ p ∈ P, eC ((k.1 : ℝ) * px p + (k.2 : ℝ) * py p))) +
            ∑ p ∈ P, (R p : ℂ) := by
        rw [Finset.sum_congr rfl hdec, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
        congr 2
        refine Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
      push_cast
      rw [h1]
      ring
    have hnorm_eq : |(∑ p ∈ P, Φ p) - (P.card : ℝ) * area| =
        ‖(((∑ p ∈ P, Φ p) - (P.card : ℝ) * area : ℝ) : ℂ)‖ :=
      (Complex.norm_real _).symm
    rw [hnorm_eq, hsum_c]
    have hterm1 : ‖(((P.card : ℝ) * (c0 - area) : ℝ) : ℂ)‖ ≤ (P.card : ℝ) * E_mean := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)
    have hterm2 : ‖∑ k ∈ Low, c k * (∑ p ∈ P, eC ((k.1 : ℝ) * px p + (k.2 : ℝ) * py p))‖ ≤
        M_low * E_exp := by
      calc
        ‖∑ k ∈ Low, c k * (∑ p ∈ P, eC ((k.1 : ℝ) * px p + (k.2 : ℝ) * py p))‖
            ≤ ∑ k ∈ Low, ‖c k * (∑ p ∈ P, eC ((k.1 : ℝ) * px p + (k.2 : ℝ) * py p))‖ :=
              norm_sum_le _ _
        _ = ∑ k ∈ Low, ‖c k‖ * ‖∑ p ∈ P, eC ((k.1 : ℝ) * px p + (k.2 : ℝ) * py p)‖ := by
              refine Finset.sum_congr rfl (fun k _ => norm_mul _ _)
        _ ≤ ∑ k ∈ Low, ‖c k‖ * E_exp :=
              Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hexp k hk) (norm_nonneg _))
        _ = (∑ k ∈ Low, ‖c k‖) * E_exp := (Finset.sum_mul _ _ _).symm
        _ ≤ M_low * E_exp := mul_le_mul_of_nonneg_right hM hE_exp
    have hterm3 : ‖((∑ p ∈ P, R p : ℝ) : ℂ)‖ ≤ (P.card : ℝ) * M_tail := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc
        |∑ p ∈ P, R p| ≤ ∑ p ∈ P, |R p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ P, M_tail := Finset.sum_le_sum hR
        _ = (P.card : ℝ) * M_tail := by rw [Finset.sum_const, nsmul_eq_mul]
    have htri1 := norm_add_le
      ((((P.card : ℝ) * (c0 - area) : ℝ) : ℂ) +
        (∑ k ∈ Low, c k * (∑ p ∈ P, eC ((k.1 : ℝ) * px p + (k.2 : ℝ) * py p))))
      ((∑ p ∈ P, R p : ℝ) : ℂ)
    have htri2 := norm_add_le
      (((P.card : ℝ) * (c0 - area) : ℝ) : ℂ)
      (∑ k ∈ Low, c k * (∑ p ∈ P, eC ((k.1 : ℝ) * px p + (k.2 : ℝ) * py p)))
    linarith
  have hplus := hbound_aux Φ_plus R_plus c_plus c0_plus hdecomp_plus hmean_plus hM_plus hR_plus
  have hminus := hbound_aux Φ_minus R_minus c_minus c0_minus hdecomp_minus hmean_minus hM_minus hR_minus
  have hlo : ∑ p ∈ P, Φ_minus p ≤ ∑ p ∈ P, χ p := Finset.sum_le_sum (fun p hp => (hbracket p hp).1)
  have hhi : ∑ p ∈ P, χ p ≤ ∑ p ∈ P, Φ_plus p := Finset.sum_le_sum (fun p hp => (hbracket p hp).2)
  rw [abs_le] at hplus hminus ⊢
  constructor <;> linarith

/-- Exact verification of the Lemma 3.1 Case 1 (`U ≤ V`) error exponents (`paper/main.tex`
lines 437–443):
- Kloosterman exponent `3/4 + 1/200 + 1/20 = 161/200 < 7/8` (margin `7/100`),
- `g`-exponent `3/4 + 1/200 + 1/4 = 201/200 ≤ 2`,
- Smoothing tail `1 - 4 * (1/5 - 1/8) = 7/10 < 7/8`. -/
theorem lemma31_case1_exponents_check :
    (3 : ℝ) / 4 + 1 / 200 + 1 / 20 = 161 / 200 ∧
    (161 : ℝ) / 200 < 7 / 8 ∧
    (3 : ℝ) / 4 + 1 / 200 + 1 / 4 = 201 / 200 ∧
    (201 : ℝ) / 200 ≤ 2 ∧
    (1 : ℝ) - 4 * ((1 : ℝ) / 5 - 1 / 8) = 7 / 10 ∧
    (7 : ℝ) / 10 < 7 / 8 := by
  norm_num

/-!
## Section 4: Case 2 (`V < U`) Exact Swap-Shear Identity `(eq:swap-shear)`
-/

/-- Exact Case 2 swap-shear identity `(eq:swap-shear)` (`paper/main.tex` lines 453–456):
for coprime positive integers `u, v` and `H : ℤ`, putting `r = c / u`,
`κ = ⌊d / v⌋ = ⌊r + H / (u v)⌋`, and `r_* = c_* / v`:
1. `κ = ⌊r + H / (u v)⌋`,
2. `G_{-H}(v, u) = !![0, 1; 1, 0] * G_H(u, v) * !![1, -κ; 0, 1]`,
3. `r_* = Int.fract (r + H / (u v))`,
4. `κ = -⌊r_* - H / (u v)⌋`. -/
theorem swap_shear_matrix_identity (H : ℤ) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hcop : Nat.Coprime u v) :
    let c := detH_c H hu hcop
    let d := detH_d H hu hcop
    let r : ℝ := (c : ℝ) / (u : ℝ)
    let κ : ℤ := ⌊(d : ℝ) / (v : ℝ)⌋
    let r_star : ℝ := (detH_c (-H) hv hcop.symm : ℝ) / (v : ℝ)
    κ = ⌊r + (H : ℝ) / ((u : ℝ) * (v : ℝ))⌋ ∧
    detHMatrix (-H) hv hcop.symm =
      !![(0 : ℤ), 1; 1, 0] * detHMatrix H hu hcop * !![1, -κ; 0, 1] ∧
    r_star = Int.fract (r + (H : ℝ) / ((u : ℝ) * (v : ℝ))) ∧
    κ = -⌊r_star - (H : ℝ) / ((u : ℝ) * (v : ℝ))⌋ := by
  intro c d r κ r_star
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hu)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hv)
  have ⟨hc0, hcu, _, hdet, _⟩ := detHCompletion_spec H hu hcop
  have hdv_eq : (d : ℝ) / (v : ℝ) = r + (H : ℝ) / ((u : ℝ) * (v : ℝ)) := by
    dsimp only [r, c, d]
    have hdet_r : (u : ℝ) * (d : ℝ) - (c : ℝ) * (v : ℝ) = (H : ℝ) := by exact_mod_cast hdet
    field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
    linarith
  have hκ_eq : κ = ⌊r + (H : ℝ) / ((u : ℝ) * (v : ℝ))⌋ := by
    dsimp only [κ]
    rw [hdv_eq]
  -- Check that `(c', d') := (d - κ v, c - κ u)` satisfies the unique specification of `G_{-H}(v, u)`.
  let c' : ℤ := d - κ * (v : ℤ)
  let d' : ℤ := c - κ * (u : ℤ)
  have hc'0 : 0 ≤ c' := by
    have hfl : (κ : ℝ) ≤ (d : ℝ) / (v : ℝ) := Int.floor_le _
    have hmul : (κ : ℝ) * (v : ℝ) ≤ (d : ℝ) := (le_div_iff₀ hv_pos).mp hfl
    have hmul_z : κ * (v : ℤ) ≤ d := by exact_mod_cast hmul
    dsimp only [c']; omega
  have hc'v : c' < (v : ℤ) := by
    have hfl : (d : ℝ) / (v : ℝ) < (κ : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : (d : ℝ) < ((κ : ℝ) + 1) * (v : ℝ) := (div_lt_iff₀ hv_pos).mp hfl
    have hmul_z : d < (κ + 1) * (v : ℤ) := by exact_mod_cast hmul
    dsimp only [c']; nlinarith
  have hdet' : (v : ℤ) * d' - c' * (u : ℤ) = -H := by
    dsimp only [c', d']
    linarith
  obtain ⟨hc_star, hd_star⟩ := detHCompletion_unique (-H) hv hcop.symm hc'0 hc'v hdet'
  have hmat : detHMatrix (-H) hv hcop.symm =
      !![(0 : ℤ), 1; 1, 0] * detHMatrix H hu hcop * !![1, -κ; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [detHMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← hc_star, ← hd_star, c', d', c, d] <;>
      ring
  have hr_star_eq : r_star = Int.fract (r + (H : ℝ) / ((u : ℝ) * (v : ℝ))) := by
    rw [← hdv_eq]
    dsimp only [r_star, Int.fract]
    rw [← hc_star]
    dsimp only [c', κ]
    push_cast
    field_simp [ne_of_gt hv_pos]
  have hr0 : 0 ≤ r := div_nonneg (by exact_mod_cast hc0) (le_of_lt hu_pos)
  have hr1 : r < 1 := (div_lt_one hu_pos).mpr (by exact_mod_cast hcu)
  have hinv_κ : κ = -⌊r_star - (H : ℝ) / ((u : ℝ) * (v : ℝ))⌋ := by
    have hdiff : r_star - (H : ℝ) / ((u : ℝ) * (v : ℝ)) = r + ((-κ : ℤ) : ℝ) := by
      rw [hr_star_eq]
      dsimp only [Int.fract]
      rw [← hκ_eq]
      push_cast
      ring
    rw [hdiff, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨hr0, hr1⟩, zero_add, neg_neg]
  exact ⟨hκ_eq, hmat, hr_star_eq, hinv_κ⟩

/-- Uniform bound on the shear shift `κ` in Case 2:
when `|H| ≤ C_H U V` and `U ≤ u`, `V ≤ v`, we have `-⌈C_H⌉ ≤ κ ≤ ⌈C_H⌉`. -/
theorem swap_shear_kappa_bound {H : ℤ} {u v : ℕ} {U V C_H : ℝ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hcop : Nat.Coprime u v)
    (hV : 0 < V) (hCH : 0 ≤ C_H)
    (huU : U ≤ (u : ℝ)) (hvV : V ≤ (v : ℝ))
    (hH : |(H : ℝ)| ≤ C_H * U * V) :
    -⌈C_H⌉ ≤ ⌊(detH_d H hu hcop : ℝ) / (v : ℝ)⌋ ∧
      ⌊(detH_d H hu hcop : ℝ) / (v : ℝ)⌋ ≤ ⌈C_H⌉ := by
  have hκ := (swap_shear_matrix_identity H hu hv hcop).1
  rw [hκ]
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hu)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hv)
  have ⟨hc0, hcu, _, _, _⟩ := detHCompletion_spec H hu hcop
  have hr0 : 0 ≤ (detH_c H hu hcop : ℝ) / (u : ℝ) := div_nonneg (by exact_mod_cast hc0) (le_of_lt hu_pos)
  have hr1 : (detH_c H hu hcop : ℝ) / (u : ℝ) < 1 := (div_lt_one hu_pos).mpr (by exact_mod_cast hcu)
  have hratio : |(H : ℝ) / ((u : ℝ) * (v : ℝ))| ≤ C_H := by
    rw [abs_div, abs_of_pos (mul_pos hu_pos hv_pos), div_le_iff₀ (mul_pos hu_pos hv_pos)]
    have hUV : U * V ≤ (u : ℝ) * (v : ℝ) := mul_le_mul huU hvV (le_of_lt hV) (le_of_lt hu_pos)
    calc
      |(H : ℝ)| ≤ C_H * (U * V) := by linarith
      _ ≤ C_H * ((u : ℝ) * (v : ℝ)) := mul_le_mul_of_nonneg_left hUV hCH
  rw [abs_le] at hratio
  have hceil : C_H ≤ (⌈C_H⌉ : ℝ) := Int.le_ceil C_H
  constructor
  · exact Int.le_floor.mpr (by push_cast; linarith)
  · have hlt : (detH_c H hu hcop : ℝ) / (u : ℝ) + (H : ℝ) / ((u : ℝ) * (v : ℝ)) < ((⌈C_H⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have := Int.floor_lt.mpr hlt
    omega

/-- Exact Case 2 cube-partition exponent (`paper/main.tex` line 457):
with `η_sh = W^{-1/32}`, `W^{-1/8} * η_sh^{-3} = W^{-1/32}`. -/
theorem lemma31_case2_error_exponent {W : ℝ} (hW : 0 < W) :
    W ^ (-(1 : ℝ) / 8) * (W ^ (-(1 : ℝ) / 32)) ^ (-(3 : ℝ)) = W ^ (-(1 : ℝ) / 32) := by
  rw [← Real.rpow_mul (le_of_lt hW), ← Real.rpow_add hW]
  congr 1
  norm_num

/-!
## Section 5: Corollary 3.2 — First-Row Kernel Line Counting & Squarefree Equidistribution
-/

/-- Helper: for any nonzero `(u₀, c₀) ∈ 𝔽_p²` and any `H : 𝔽_p`, the linear equation
`u₀ * d₀ - c₀ * v₀ = H` has exactly `p` solutions `(v₀, d₀) ∈ 𝔽_p²`. -/
lemma card_linear_det_solutions_prime (p : ℕ) [Fact (Nat.Prime p)]
    {u₀ c₀ : ZMod p} (hrow : u₀ ≠ 0 ∨ c₀ ≠ 0) (H : ZMod p) :
    (Finset.univ.filter (fun vd : ZMod p × ZMod p => u₀ * vd.2 - c₀ * vd.1 = H)).card = p := by
  rcases hrow with hu | hc
  · -- Solve uniquely for `d₀ = u₀⁻¹ * (H + c₀ * v₀)` for each `v₀ : ZMod p`.
    have hbij : Finset.univ.filter (fun vd : ZMod p × ZMod p => u₀ * vd.2 - c₀ * vd.1 = H) =
        (Finset.univ : Finset (ZMod p)).image (fun v₀ => (v₀, u₀⁻¹ * (H + c₀ * v₀))) := by
      ext ⟨v₀, d₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨v₀, rfl, ?_⟩
        have hd : u₀ * d₀ = H + c₀ * v₀ := eq_add_of_sub_eq h
        calc
          u₀⁻¹ * (H + c₀ * v₀) = u₀⁻¹ * (u₀ * d₀) := by rw [hd]
          _ = (u₀⁻¹ * u₀) * d₀ := by ring
          _ = d₀ := by rw [inv_mul_cancel₀ hu, one_mul]
      · rintro ⟨x, rfl, rfl⟩
        calc
          u₀ * (u₀⁻¹ * (H + c₀ * x)) - c₀ * x = (u₀ * u₀⁻¹) * (H + c₀ * x) - c₀ * x := by ring
          _ = H := by rw [mul_inv_cancel₀ hu, one_mul]; ring
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Finset.card_univ, ZMod.card]
  · -- Solve uniquely for `v₀ = c₀⁻¹ * (u₀ * d₀ - H)` for each `d₀ : ZMod p`.
    have hbij : Finset.univ.filter (fun vd : ZMod p × ZMod p => u₀ * vd.2 - c₀ * vd.1 = H) =
        (Finset.univ : Finset (ZMod p)).image (fun d₀ => (c₀⁻¹ * (u₀ * d₀ - H), d₀)) := by
      ext ⟨v₀, d₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨d₀, ?_, rfl⟩
        have hv : c₀ * v₀ = u₀ * d₀ - H := by linear_combination -h
        calc
          c₀⁻¹ * (u₀ * d₀ - H) = c₀⁻¹ * (c₀ * v₀) := by rw [hv]
          _ = (c₀⁻¹ * c₀) * v₀ := by ring
          _ = v₀ := by rw [inv_mul_cancel₀ hc, one_mul]
      · rintro ⟨x, rfl, rfl⟩
        calc
          u₀ * x - c₀ * (c₀⁻¹ * (u₀ * x - H)) = u₀ * x - (c₀ * c₀⁻¹) * (u₀ * x - H) := by ring
          _ = H := by rw [mul_inv_cancel₀ hc, one_mul]; ring
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
      Finset.card_univ, ZMod.card]

/-- Exact cardinality of determinant-`H` matrices over `𝔽_p` (in particular `|SL₂(𝔽_p)|`):
for any prime `p` and `H ≠ 0` in `ZMod p`, `#{M ∈ M₂(𝔽_p) : det M = H} = p * (p^2 - 1)`. -/
theorem card_det_H_matrices_prime (p : ℕ) [Fact (Nat.Prime p)] {H : ZMod p} (hH : H ≠ 0) :
    (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M.det = H)).card =
      p * (p ^ 2 - 1) := by
  let NZ : Finset (ZMod p × ZMod p) := Finset.univ.erase (0, 0)
  have hNZ_card : NZ.card = p ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]
  let Pairs := Finset.univ.filter (fun ab : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
    ab.1.1 * ab.2.2 - ab.1.2 * ab.2.1 = H)
  have hmat_eq : (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M.det = H)).card =
      Pairs.card := by
    refine Finset.card_bij (fun M _ => ((M 0 0, M 0 1), (M 1 0, M 1 1))) ?_ ?_ ?_
    · intro M hM
      have hdet := (Finset.mem_filter.mp hM).2
      rw [Matrix.det_fin_two] at hdet
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet⟩
    · intro M₁ _ M₂ _ heq
      ext i j
      fin_cases i <;> fin_cases j
      · exact congrArg (fun x => x.1.1) heq
      · exact congrArg (fun x => x.1.2) heq
      · exact congrArg (fun x => x.2.1) heq
      · exact congrArg (fun x => x.2.2) heq
    · intro ab hab
      have hdet := (Finset.mem_filter.mp hab).2
      refine ⟨!![ab.1.1, ab.1.2; ab.2.1, ab.2.2], ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [Matrix.det_fin_two] using hdet
  rw [hmat_eq]
  have hfiber : Pairs.card = ∑ uc ∈ NZ,
      (Finset.univ.filter (fun vd : ZMod p × ZMod p => uc.1 * vd.2 - uc.2 * vd.1 = H)).card := by
    have hbiu : Pairs = NZ.biUnion (fun uc =>
        (Finset.univ.filter (fun vd : ZMod p × ZMod p => uc.1 * vd.2 - uc.2 * vd.1 = H)).image
          (fun vd => (uc, vd))) := by
      ext ⟨uc, vd⟩
      simp only [Pairs, NZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_erase, and_true, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro hdet
        have huc_ne : uc ≠ (0, 0) := by
          intro h0
          rw [h0] at hdet
          simp at hdet
          exact hH hdet.symm
        exact ⟨uc, huc_ne, vd, hdet, rfl, rfl⟩
      · rintro ⟨uc', _, vd', hdet, rfl, rfl⟩
        exact hdet
    rw [hbiu, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun uc _ => ?_)
      exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    · intro uc₁ _ uc₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
  rw [hfiber]
  have hconst : ∀ uc ∈ NZ,
      (Finset.univ.filter (fun vd : ZMod p × ZMod p => uc.1 * vd.2 - uc.2 * vd.1 = H)).card = p := by
    intro uc huc
    have hne : uc ≠ (0, 0) := (Finset.mem_erase.mp huc).1
    have hrow : uc.1 ≠ 0 ∨ uc.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    exact card_linear_det_solutions_prime p hrow H
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hNZ_card, smul_eq_mul, mul_comm]

/-- Corollary 3.2 local prime count (`paper/main.tex` line 469):
for a prime `p`, `H ≠ 0` in `ZMod p`, and a prescribed nonzero kernel direction
`w = (w₁, w₂) ∈ 𝔽_p² \ {(0, 0)}` representing `ℓ_p ∈ ℙ¹(𝔽_p)`, there are **EXACTLY `p * (p - 1)`**
matrices `M ∈ M₂(𝔽_p)` with `det M = H` and first-row kernel `ℓ_p` (`M 0 0 * w₁ + M 0 1 * w₂ = 0`). -/
theorem card_det_H_with_kernel_line_prime (p : ℕ) [Fact (Nat.Prime p)]
    {H : ZMod p} (hH : H ≠ 0) {w : ZMod p × ZMod p} (hw : w ≠ (0, 0)) :
    (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) =>
      M.det = H ∧ M 0 0 * w.1 + M 0 1 * w.2 = 0)).card = p * (p - 1) := by
  have hp : Nat.Prime p := Fact.out
  let Rows : Finset (ZMod p × ZMod p) :=
    (Finset.univ.erase (0, 0)).filter (fun uc => uc.1 * w.1 + uc.2 * w.2 = 0)
  -- `Rows` is in bijection with `(ZMod p)ˣ` via `t ↦ (-t * w.2, t * w.1)`.
  have hRows_eq : Rows =
      (Finset.univ : Finset (ZMod p)ˣ).image (fun t : (ZMod p)ˣ => (-(t : ZMod p) * w.2, (t : ZMod p) * w.1)) := by
    ext ⟨u₀, c₀⟩
    simp only [Rows, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, horth⟩
      have hw_or : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
        by_contra h; push Not at h; exact hw (Prod.ext h.1 h.2)
      rcases hw_or with hw1 | hw2
      · have hc0_ne : c₀ ≠ 0 := by
          intro hc0
          rw [hc0, zero_mul, add_zero] at horth
          have hu0 : u₀ = 0 := (mul_eq_zero.mp horth).resolve_right hw1
          exact hne (Prod.ext hu0 hc0)
        let t : (ZMod p)ˣ := Units.mk0 (c₀ * w.1⁻¹) (mul_ne_zero hc0_ne (inv_ne_zero hw1))
        refine ⟨t, ?_, ?_⟩
        · have ht_val : (t : ZMod p) = c₀ * w.1⁻¹ := rfl
          rw [ht_val]
          have h1 : u₀ * w.1 = -(c₀ * w.2) := eq_neg_of_add_eq_zero_left horth
          calc
            -(c₀ * w.1⁻¹) * w.2 = -(c₀ * w.2) * w.1⁻¹ := by ring
            _ = (u₀ * w.1) * w.1⁻¹ := by rw [← h1]
            _ = u₀ := by rw [mul_assoc, mul_inv_cancel₀ hw1, mul_one]
        · have ht_val : (t : ZMod p) = c₀ * w.1⁻¹ := rfl
          rw [ht_val, mul_assoc, inv_mul_cancel₀ hw1, mul_one]
      · have hu0_ne : u₀ ≠ 0 := by
          intro hu0
          rw [hu0, zero_mul, zero_add] at horth
          have hc0 : c₀ = 0 := (mul_eq_zero.mp horth).resolve_right hw2
          exact hne (Prod.ext hu0 hc0)
        let t : (ZMod p)ˣ := Units.mk0 (-u₀ * w.2⁻¹) (mul_ne_zero (neg_ne_zero.mpr hu0_ne) (inv_ne_zero hw2))
        refine ⟨t, ?_, ?_⟩
        · have ht_val : (t : ZMod p) = -u₀ * w.2⁻¹ := rfl
          rw [ht_val]
          calc
            -(-u₀ * w.2⁻¹) * w.2 = u₀ * (w.2⁻¹ * w.2) := by ring
            _ = u₀ := by rw [inv_mul_cancel₀ hw2, mul_one]
        · have ht_val : (t : ZMod p) = -u₀ * w.2⁻¹ := rfl
          rw [ht_val]
          have h1 : c₀ * w.2 = -(u₀ * w.1) := eq_neg_of_add_eq_zero_right horth
          calc
            -u₀ * w.2⁻¹ * w.1 = -(u₀ * w.1) * w.2⁻¹ := by ring
            _ = (c₀ * w.2) * w.2⁻¹ := by rw [← h1]
            _ = c₀ := by rw [mul_assoc, mul_inv_cancel₀ hw2, mul_one]
    · rintro ⟨t, rfl, rfl⟩
      refine ⟨?_, by ring⟩
      intro h0
      have h1 : -(t : ZMod p) * w.2 = 0 := congrArg Prod.fst h0
      have h2 : (t : ZMod p) * w.1 = 0 := congrArg Prod.snd h0
      have ht_ne : (t : ZMod p) ≠ 0 := Units.ne_zero t
      have hw1 : w.1 = 0 := (mul_eq_zero.mp h2).resolve_left ht_ne
      have hw2 : w.2 = 0 := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr ht_ne)
      exact hw (Prod.ext hw1 hw2)
  have hRows_inj : Function.Injective (fun t : (ZMod p)ˣ => (-(t : ZMod p) * w.2, (t : ZMod p) * w.1)) := by
    intro t₁ t₂ h
    have hw_or : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
      by_contra hn; push Not at hn; exact hw (Prod.ext hn.1 hn.2)
    rcases hw_or with hw1 | hw2
    · exact Units.ext (mul_right_cancel₀ hw1 (congrArg Prod.snd h))
    · have h1 : -(t₁ : ZMod p) * w.2 = -(t₂ : ZMod p) * w.2 := congrArg Prod.fst h
      exact Units.ext (neg_injective (mul_right_cancel₀ hw2 h1))
  have hRows_card : Rows.card = p - 1 := by
    rw [hRows_eq, Finset.card_image_of_injective _ hRows_inj, Finset.card_univ,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  -- Fiber count over `Rows`: each row has exactly `p` bottom rows `(v₀, d₀)`.
  let Pairs := Finset.univ.filter (fun ab : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
    ab.1.1 * ab.2.2 - ab.1.2 * ab.2.1 = H ∧ ab.1.1 * w.1 + ab.1.2 * w.2 = 0)
  have hmat_eq : (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) =>
      M.det = H ∧ M 0 0 * w.1 + M 0 1 * w.2 = 0)).card = Pairs.card := by
    refine Finset.card_bij (fun M _ => ((M 0 0, M 0 1), (M 1 0, M 1 1))) ?_ ?_ ?_
    · intro M hM
      rcases (Finset.mem_filter.mp hM).2 with ⟨hdet, horth⟩
      rw [Matrix.det_fin_two] at hdet
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet, horth⟩
    · intro M₁ _ M₂ _ heq
      ext i j
      fin_cases i <;> fin_cases j
      · exact congrArg (fun x => x.1.1) heq
      · exact congrArg (fun x => x.1.2) heq
      · exact congrArg (fun x => x.2.1) heq
      · exact congrArg (fun x => x.2.2) heq
    · intro ab hab
      rcases (Finset.mem_filter.mp hab).2 with ⟨hdet, horth⟩
      refine ⟨!![ab.1.1, ab.1.2; ab.2.1, ab.2.2], ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, horth⟩
      simpa [Matrix.det_fin_two] using hdet
  rw [hmat_eq]
  have hbiu : Pairs = Rows.biUnion (fun uc =>
      (Finset.univ.filter (fun vd : ZMod p × ZMod p => uc.1 * vd.2 - uc.2 * vd.1 = H)).image
        (fun vd => (uc, vd))) := by
    ext ⟨uc, vd⟩
    simp only [Pairs, Rows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, and_true, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hdet, horth⟩
      have huc_ne : uc ≠ (0, 0) := by
        intro h0; rw [h0] at hdet; simp at hdet; exact hH hdet.symm
      exact ⟨uc, ⟨huc_ne, horth⟩, vd, hdet, rfl, rfl⟩
    · rintro ⟨uc', ⟨_, horth⟩, vd', hdet, rfl, rfl⟩
      exact ⟨hdet, horth⟩
  rw [hbiu, Finset.card_biUnion]
  · have hconst : ∀ uc ∈ Rows,
        ((Finset.univ.filter (fun vd : ZMod p × ZMod p => uc.1 * vd.2 - uc.2 * vd.1 = H)).image
          (fun vd => (uc, vd))).card = p := by
      intro uc huc
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      have hne : uc ≠ (0, 0) := (Finset.mem_erase.mp (Finset.mem_filter.mp huc).1).1
      have hrow : uc.1 ≠ 0 ∨ uc.2 ≠ 0 := by
        by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
      exact card_linear_det_solutions_prime p hrow H
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hRows_card, smul_eq_mul, mul_comm]
  · intro uc₁ _ uc₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h2⟩
    exact hne (congrArg Prod.fst h2).symm

/-- Exact prime density ratio in Corollary 3.2: `p (p - 1) / (p (p^2 - 1)) = 1 / (p + 1)`. -/
theorem cor32_density_ratio_prime {p : ℕ} (hp : Nat.Prime p) :
    ((p * (p - 1) : ℕ) : ℝ) / ((p * (p ^ 2 - 1) : ℕ) : ℝ) = 1 / ((p : ℝ) + 1) := by
  have hp1 : 1 ≤ p := hp.one_le
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
  have h2 : ((p ^ 2 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
    have : 1 ≤ p ^ 2 := by nlinarith
    rw [Nat.cast_sub this, Nat.cast_pow, Nat.cast_one]
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp2m1_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    nlinarith
  have hpp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, h1, h2]
  field_simp [hp_ne, hp2m1_ne, hpp1_ne]
  ring

/-- Squarefree product ratio and `≤ S^2` class-count bound for Corollary 3.2:
for squarefree `S ≥ 1`,
`(∏_{p ∣ S} p (p - 1)) / (∏_{p ∣ S} p (p^2 - 1)) = ∏_{p ∣ S} 1 / (p + 1)` and
`∏_{p ∣ S} p (p - 1) ≤ S^2`. -/
theorem cor32_squarefree_ratio_and_bound {S : ℕ} (hS_sqf : Squarefree S) :
    (∏ p ∈ S.primeFactors, ((p * (p - 1) : ℕ) : ℝ)) /
        (∏ p ∈ S.primeFactors, ((p * (p ^ 2 - 1) : ℕ) : ℝ)) =
      ∏ p ∈ S.primeFactors, (1 / ((p : ℝ) + 1)) ∧
    (∏ p ∈ S.primeFactors, p * (p - 1)) ≤ S ^ 2 := by
  constructor
  · rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    exact cor32_density_ratio_prime (Nat.prime_of_mem_primeFactors hp)
  · have hS_eq : ∏ p ∈ S.primeFactors, p = S := Nat.prod_primeFactors_of_squarefree hS_sqf
    calc
      ∏ p ∈ S.primeFactors, p * (p - 1)
          ≤ ∏ p ∈ S.primeFactors, p * p := by
            refine Finset.prod_le_prod' (fun p _ => ?_)
            exact Nat.mul_le_mul_left p (Nat.sub_le p 1)
      _ = (∏ p ∈ S.primeFactors, p) * (∏ p ∈ S.primeFactors, p) := Finset.prod_mul_distrib
      _ = S ^ 2 := by rw [hS_eq, sq]

/-- Final assembly of Corollary 3.2 (`(eq:line-equidist)`):
summing Lemma 3.1's `(eq:root-count)` bound over all `M_cls = ∏_{p ∣ S} p (p - 1) ≤ S^2`
admissible matrix classes `G₀ mod S` matching prescribed kernel lines `(ℓ_p)_{p ∣ S}`
produces main term `vol / ∏_{p ∣ S} (p + 1)` and total error `≤ C_err * U V S^4 τ(|H|) W^{-1/32}`. -/
theorem cor32_line_equidist_assembly {ι : Type*} (Classes : Finset ι)
    (cnt : ι → ℝ) {S : ℕ} (hS_sqf : Squarefree S)
    {vol U V τH W C_err : ℝ}
    (hUV : 0 ≤ U * V) (hτH : 0 ≤ τH) (hW : 0 < W) (hC_err : 0 ≤ C_err)
    (hcard : Classes.card = ∏ p ∈ S.primeFactors, p * (p - 1))
    (hSL2_pos : 0 < ∏ p ∈ S.primeFactors, ((p * (p ^ 2 - 1) : ℕ) : ℝ))
    (hroot : ∀ g ∈ Classes,
      |cnt g - vol / (∏ p ∈ S.primeFactors, ((p * (p ^ 2 - 1) : ℕ) : ℝ))| ≤
        C_err * U * V * (S : ℝ) ^ 2 * τH * W ^ (-(1 : ℝ) / 32)) :
    |(∑ g ∈ Classes, cnt g) - vol * ∏ p ∈ S.primeFactors, (1 / ((p : ℝ) + 1))| ≤
      C_err * U * V * (S : ℝ) ^ 4 * τH * W ^ (-(1 : ℝ) / 32) := by
  have ⟨hratio, hle_S2⟩ := cor32_squarefree_ratio_and_bound hS_sqf
  set SL2 : ℝ := ∏ p ∈ S.primeFactors, ((p * (p ^ 2 - 1) : ℕ) : ℝ)
  have hmain_eq : (Classes.card : ℝ) * (vol / SL2) =
      vol * ∏ p ∈ S.primeFactors, (1 / ((p : ℝ) + 1)) := by
    rw [hcard, Nat.cast_prod]
    calc
      (∏ p ∈ S.primeFactors, ((p * (p - 1) : ℕ) : ℝ)) * (vol / SL2)
          = vol * ((∏ p ∈ S.primeFactors, ((p * (p - 1) : ℕ) : ℝ)) / SL2) := by ring
      _ = vol * ∏ p ∈ S.primeFactors, (1 / ((p : ℝ) + 1)) := by rw [hratio]
  have hdiff : (∑ g ∈ Classes, cnt g) - vol * ∏ p ∈ S.primeFactors, (1 / ((p : ℝ) + 1)) =
      ∑ g ∈ Classes, (cnt g - vol / SL2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hmain_eq]
  have hcard_r : (Classes.card : ℝ) ≤ (S : ℝ) ^ 2 := by
    rw [hcard]
    exact_mod_cast hle_S2
  have _ := hSL2_pos
  calc
    |(∑ g ∈ Classes, cnt g) - vol * ∏ p ∈ S.primeFactors, (1 / ((p : ℝ) + 1))|
        = |∑ g ∈ Classes, (cnt g - vol / SL2)| := by rw [hdiff]
    _ ≤ ∑ g ∈ Classes, |cnt g - vol / SL2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ Classes, (C_err * U * V * (S : ℝ) ^ 2 * τH * W ^ (-(1 : ℝ) / 32)) :=
          Finset.sum_le_sum hroot
    _ = (Classes.card : ℝ) * (C_err * U * V * (S : ℝ) ^ 2 * τH * W ^ (-(1 : ℝ) / 32)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (S : ℝ) ^ 2 * (C_err * U * V * (S : ℝ) ^ 2 * τH * W ^ (-(1 : ℝ) / 32)) := by
          have hnn : 0 ≤ C_err * U * V * (S : ℝ) ^ 2 * τH * W ^ (-(1 : ℝ) / 32) := by
            have h1 : 0 ≤ W ^ (-(1 : ℝ) / 32) := le_of_lt (Real.rpow_pos_of_pos hW _)
            have h2 : 0 ≤ C_err * (U * V) := mul_nonneg hC_err hUV
            have h3 : 0 ≤ (S : ℝ) ^ 2 * τH * W ^ (-(1 : ℝ) / 32) := by positivity
            linarith [mul_nonneg h2 h3]
          exact mul_le_mul_of_nonneg_right hcard_r hnn
    _ = C_err * U * V * (S : ℝ) ^ 4 * τH * W ^ (-(1 : ℝ) / 32) := by ring

end RootCountAndLineEquidist

/-!
## Axiom audit
-/
#print axioms RootCountAndLineEquidist.detHCompletion_spec
#print axioms RootCountAndLineEquidist.detHCompletion_unique
#print axioms RootCountAndLineEquidist.Ru_unique_c_for_v
#print axioms RootCountAndLineEquidist.Ru_coprime_g_of_v0
#print axioms RootCountAndLineEquidist.wS_eq_moebius_sum
#print axioms RootCountAndLineEquidist.card_Ru_eq
#print axioms RootCountAndLineEquidist.exp_sum_Ru_le_kloosterman_avg
#print axioms RootCountAndLineEquidist.torus_rect_discrepancy_of_majorant_minorant
#print axioms RootCountAndLineEquidist.lemma31_case1_exponents_check
#print axioms RootCountAndLineEquidist.swap_shear_matrix_identity
#print axioms RootCountAndLineEquidist.swap_shear_kappa_bound
#print axioms RootCountAndLineEquidist.lemma31_case2_error_exponent
#print axioms RootCountAndLineEquidist.card_det_H_matrices_prime
#print axioms RootCountAndLineEquidist.card_det_H_with_kernel_line_prime
#print axioms RootCountAndLineEquidist.cor32_density_ratio_prime
#print axioms RootCountAndLineEquidist.cor32_squarefree_ratio_and_bound
#print axioms RootCountAndLineEquidist.cor32_line_equidist_assembly
