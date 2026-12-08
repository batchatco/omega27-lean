import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# Elementary 3/4-Exponent Kloosterman Bound for All Moduli (Lemma 3.1)

This file formalizes from first principles — without Weil's Riemann Hypothesis for curves —
the classical `3/4`-exponent bound for complete Kloosterman sums `K_t(A, B)` used in
Lemma 3.1 (`paper/main.tex` lines 432–447), covering **every** positive integer modulus `t ≥ 1`
(including arbitrary prime powers and powers of `2`) and retaining the exact factor
`gcd(A, B, t)^{1/4}`:

- **Section 1 (Additive characters on `ZMod t` and Kloosterman sums):**
  `eC`, `eMod`, `sum_eMod_eq`, `kloostermanZMod`, `kloosterman`, `kloosterman_comm`,
  `kloostermanZMod_mul_unit`.

- **Section 2 (Prime modulus `t = p`, including `p = 2`):**
  Kloosterman's 1926 elementary fourth-moment proof over `ZMod p`
  (`kloosterman_fourth_moment_eq`, `fourth_moment_solutions_card_le`,
  `kloosterman_prime_bound`), giving `‖K_p(A, B)‖ ≤ 3^{1/4} p^{3/4} ≤ 2 p^{3/4}`
  whenever `p ∤ gcd(A, B)`.

- **Section 3 (Prime-power modulus `t = p^k`, `k ≥ 2`, including `p = 2`):**
  Elementary Hensel linearization splitting `k = m + n` with `n = ⌊k/2⌋`, `m = ⌈k/2⌉`
  (`2m ≥ k`), reducing `K_{p^k}(A, B)` to quadratic roots `A u^2 ≡ B (mod p^n)`
  (`kloosterman_prime_pow_prim_bound`), giving `‖K_{p^k}(A, B)‖ ≤ C_p p^{⌈k/2⌉} ≤ C_p (p^k)^{3/4}`
  with `C_p = 2` for odd `p` and `C_2 = 4` for `p = 2`.

- **Section 4 (Common-factor pullout for `p^k`):**
  For every prime power `p^k` (`k ≥ 1`) and ALL `A, B : ℤ` (`kloosterman_prime_pow_bound`):
  `‖K_{p^k}(A, B)‖ ≤ (if p = 2 then 4 else 2) * (p^k)^{3/4} * gcd(A, B, p^k)^{1/4}`.

- **Section 5 (Twisted multiplicativity and global theorem for all `t ≥ 1`):**
  `kloosterman_mul_coprime` (CRT factorization), `kloosterman_three_fourths_omega_bound`,
  and the main theorem `kloosterman_three_fourths_bound`:
  `‖K_t(A, B)‖ ≤ 2 * τ(t) * t^{3/4} * gcd(A, B, t)^{1/4}` for every `t ≥ 1` and all `A, B : ℤ`.

- **Section 6 (Lemma 3.1 arithmetic corollaries):**
  `lemma31_gcd_freq_bound` (`gcd(γ n + j u, γ m ξ, t) ≤ g h T`) and
  `lemma31_sum_gcd_quarter_le` (`∑_{u=1}^X gcd(u, H)^{1/4} ≤ X * τ(H)`).

Every theorem is proved from first principles using only Mathlib and standard Lean axioms.
-/

open scoped BigOperators

namespace KloostermanFourthMoment

/-!
## Section 1: Additive Characters on `ZMod t` and Complete Kloosterman Sums
-/

/-- The standard additive character `e(x) = exp(2 π i x)`. -/
noncomputable def eC (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma eC_zero : eC 0 = 1 := by
  simp [eC]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  rw [Complex.exp_eq_one_iff]
  refine ⟨n, ?_⟩
  push_cast
  ring

lemma eC_add_int (x : ℝ) (n : ℤ) : eC (x + (n : ℝ)) = eC x := by
  rw [eC_add, eC_int, mul_one]

lemma eC_neg (x : ℝ) : eC (-x) = starRingEnd ℂ (eC x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat, Complex.conj_ofReal]

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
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

/-- Additive character on `ZMod t`: `eMod t z = e(z.val / t)`. -/
noncomputable def eMod (t : ℕ) (z : ZMod t) : ℂ :=
  eC ((z.val : ℝ) / (t : ℝ))

lemma eMod_zero (t : ℕ) : eMod t 0 = 1 := by
  simp [eMod, eC_zero]

lemma eMod_intCast (t : ℕ) [NeZero t] (a : ℤ) :
    eMod t (a : ZMod t) = eC ((a : ℝ) / (t : ℝ)) := by
  unfold eMod
  apply eC_div_eq_of_modEq
  have h : (((a : ZMod t).val : ℤ) : ZMod t) = (a : ZMod t) := by
    simp
  exact (ZMod.intCast_eq_intCast_iff _ _ t).mp h

lemma eMod_add (t : ℕ) [NeZero t] (x y : ZMod t) :
    eMod t (x + y) = eMod t x * eMod t y := by
  unfold eMod
  rw [← eC_add, ← add_div]
  have hcast : ((x.val : ℝ) + (y.val : ℝ)) = (((x.val + y.val : ℕ) : ℤ) : ℝ) := by push_cast; ring
  rw [hcast]
  apply eC_div_eq_of_modEq
  have h1 : (((x + y).val : ℤ) : ZMod t) = (((x.val + y.val : ℕ) : ℤ) : ZMod t) := by
    simp
  exact (ZMod.intCast_eq_intCast_iff _ _ t).mp h1

lemma eMod_neg (t : ℕ) [NeZero t] (x : ZMod t) :
    eMod t (-x) = starRingEnd ℂ (eMod t x) := by
  unfold eMod
  rw [← eC_neg, ← neg_div]
  have hneg : -((x.val : ℝ)) = ((-(x.val : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hneg]
  apply eC_div_eq_of_modEq
  have h1 : (((-x).val : ℤ) : ZMod t) = ((-(x.val : ℤ) : ℤ) : ZMod t) := by
    simp
  exact (ZMod.intCast_eq_intCast_iff _ _ t).mp h1

lemma norm_eMod (t : ℕ) (x : ZMod t) : ‖eMod t x‖ = 1 :=
  norm_eC _

/-- Exact additive character orthogonality on `ZMod t`. -/
lemma sum_eMod_eq (t : ℕ) [NeZero t] (c : ZMod t) :
    ∑ x : ZMod t, eMod t (c * x) = if c = 0 then (t : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [eMod_zero, ZMod.card]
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

/-- Complete Kloosterman sum parameterized by `ZMod t` arguments. -/
noncomputable def kloostermanZMod (t : ℕ) [NeZero t] (a b : ZMod t) : ℂ :=
  ∑ y : (ZMod t)ˣ, eMod t (a * (y : ZMod t) + b * ((y⁻¹ : (ZMod t)ˣ) : ZMod t))

/-- Complete Kloosterman sum `K_t(A, B) = ∑_{y ∈ (ℤ/tℤ)ˣ} e((A y + B y⁻¹) / t)`. -/
noncomputable def kloosterman (t : ℕ) [NeZero t] (A B : ℤ) : ℂ :=
  kloostermanZMod t (A : ZMod t) (B : ZMod t)

lemma kloostermanZMod_comm (t : ℕ) [NeZero t] (a b : ZMod t) :
    kloostermanZMod t a b = kloostermanZMod t b a := by
  unfold kloostermanZMod
  refine Fintype.sum_equiv (Equiv.inv (ZMod t)ˣ) _ _ (fun y => ?_)
  simp [add_comm]

lemma kloostermanZMod_mul_unit (t : ℕ) [NeZero t] (c : (ZMod t)ˣ) (a b : ZMod t) :
    kloostermanZMod t (a * (c : ZMod t)) b = kloostermanZMod t a (b * (c : ZMod t)) := by
  unfold kloostermanZMod
  refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ (fun y => ?_)
  have h1 : a * (c : ZMod t) * (y : ZMod t) = a * (((c * y : (ZMod t)ˣ) : ZMod t)) := by
    simp [mul_assoc]
  have h2 : b * ((y⁻¹ : (ZMod t)ˣ) : ZMod t) =
      b * (c : ZMod t) * ((((c * y)⁻¹ : (ZMod t)ˣ) : ZMod t)) := by
    simp only [mul_inv_rev, Units.val_mul]
    rw [mul_assoc, ← mul_assoc (c : ZMod t) ((y⁻¹ : (ZMod t)ˣ) : ZMod t),
      mul_comm (c : ZMod t) ((y⁻¹ : (ZMod t)ˣ) : ZMod t), mul_assoc,
      Units.mul_inv, mul_one]
  rw [h1, h2]
  rfl

lemma norm_kloostermanZMod_le_totient (t : ℕ) [NeZero t] (a b : ZMod t) :
    ‖kloostermanZMod t a b‖ ≤ (Nat.totient t : ℝ) := by
  unfold kloostermanZMod
  calc
    ‖∑ y : (ZMod t)ˣ, eMod t (a * (y : ZMod t) + b * ((y⁻¹ : (ZMod t)ˣ) : ZMod t))‖
        ≤ ∑ y : (ZMod t)ˣ, ‖eMod t (a * (y : ZMod t) + b * ((y⁻¹ : (ZMod t)ˣ) : ZMod t))‖ :=
          norm_sum_le _ _
    _ = ∑ _y : (ZMod t)ˣ, (1 : ℝ) := Finset.sum_congr rfl (fun _ _ => norm_eMod _ _)
    _ = (Fintype.card (ZMod t)ˣ : ℝ) := by simp
    _ = (Nat.totient t : ℝ) := by rw [ZMod.card_units_eq_totient]

/-!
## Section 2: Prime Modulus `t = p` (Elementary Fourth-Moment Proof, Including `p = 2`)
-/

lemma kloostermanZMod_prime_zero_right (p : ℕ) [Fact (Nat.Prime p)] {a : ZMod p} (ha : a ≠ 0) :
    kloostermanZMod p a 0 = -1 := by
  unfold kloostermanZMod
  have hsum : ∑ x : ZMod p, eMod p (a * x) = 0 := by
    rw [sum_eMod_eq, if_neg ha]
  have hsplit : ∑ x : ZMod p, eMod p (a * x) =
      eMod p (a * 0) + ∑ x ∈ Finset.univ.erase (0 : ZMod p), eMod p (a * x) := by
    rw [Finset.add_sum_erase Finset.univ (fun x : ZMod p => eMod p (a * x)) (Finset.mem_univ (0 : ZMod p))]
  have hunits :
      ∑ y : (ZMod p)ˣ, eMod p (a * (y : ZMod p) + 0 * ((y⁻¹ : (ZMod p)ˣ) : ZMod p)) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), eMod p (a * x) := by
    refine Finset.sum_nbij (fun y : (ZMod p)ˣ => (y : ZMod p)) ?_ ?_ ?_ ?_
    · intro y _
      exact Finset.mem_erase.mpr ⟨Units.ne_zero y, Finset.mem_univ _⟩
    · intro y₁ _ y₂ _ h
      exact Units.ext h
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
    · intro y _
      rw [zero_mul, add_zero]
  rw [hunits]
  rw [mul_zero, eMod_zero] at hsplit
  linear_combination hsum - hsplit

/-- Fourth-moment identity for complete Kloosterman sums modulo a prime `p`:
`∑_{a, b ∈ 𝔽_p} ‖K_p(a, b)‖^4 = p^2 * #{(x₁, x₂, x₃, x₄) ∈ (𝔽_pˣ)^4 : x₁ + x₂ = x₃ + x₄ ∧ x₁⁻¹ + x₂⁻¹ = x₃⁻¹ + x₄⁻¹}`. -/
theorem kloosterman_fourth_moment_eq (p : ℕ) [Fact (Nat.Prime p)] :
    ∑ a : ZMod p, ∑ b : ZMod p, ‖kloostermanZMod p a b‖ ^ 4 =
      (p : ℝ) ^ 2 *
        ((Finset.univ.filter (fun q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ =>
          (q.1 : ZMod p) + (q.2.1 : ZMod p) = (q.2.2.1 : ZMod p) + (q.2.2.2 : ZMod p) ∧
          ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) =
            ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p))).card : ℝ) := by
  let P : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ → Prop := fun q =>
    (q.1 : ZMod p) + (q.2.1 : ZMod p) = (q.2.2.1 : ZMod p) + (q.2.2.2 : ZMod p) ∧
    ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) =
      ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)
  have hcomplex :
      ∑ a : ZMod p, ∑ b : ZMod p, (‖kloostermanZMod p a b‖ ^ 4 : ℂ) =
        (p : ℂ) ^ 2 * ((Finset.univ.filter P).card : ℂ) := by
    have hexpand : ∀ a b : ZMod p,
        (‖kloostermanZMod p a b‖ ^ 4 : ℂ) =
          ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
            eMod p (a * ((q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) - (q.2.2.2 : ZMod p))) *
            eMod p (b * (((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
              ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
      intro a b
      have hnorm4 : (‖kloostermanZMod p a b‖ ^ 4 : ℂ) =
          (kloostermanZMod p a b * kloostermanZMod p a b) *
            (starRingEnd ℂ (kloostermanZMod p a b) * starRingEnd ℂ (kloostermanZMod p a b)) := by
        have h2 : (‖kloostermanZMod p a b‖ ^ 2 : ℂ) =
            kloostermanZMod p a b * starRingEnd ℂ (kloostermanZMod p a b) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have h4 : (‖kloostermanZMod p a b‖ ^ 4 : ℂ) = (‖kloostermanZMod p a b‖ ^ 2 : ℂ) ^ 2 := by
          ring
        rw [h4, h2]
        ring
      rw [hnorm4]
      unfold kloostermanZMod
      rw [map_sum]
      simp_rw [← eMod_neg]
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x₃ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x₄ _ => ?_)
      rw [← eMod_add, ← eMod_add, ← eMod_add, ← eMod_add]
      congr 1
      ring
    simp_rw [hexpand]
    have hinner :
        ∀ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
          ∑ a : ZMod p, ∑ b : ZMod p,
              eMod p (a * ((q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) - (q.2.2.2 : ZMod p))) *
              eMod p (b * (((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
                ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p))) =
            if P q then (p : ℂ) ^ 2 else 0 := by
      intro q
      rw [← Finset.sum_mul_sum]
      have h1 :
          ∑ a : ZMod p, eMod p (a * ((q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) - (q.2.2.2 : ZMod p))) =
            if (q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) - (q.2.2.2 : ZMod p) = 0 then (p : ℂ) else 0 := by
        rw [← sum_eMod_eq p ((q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) - (q.2.2.2 : ZMod p))]
        exact Finset.sum_congr rfl (fun a _ => by rw [mul_comm])
      have h2 :
          ∑ b : ZMod p, eMod p (b * (((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
              ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p))) =
            if ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
                ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p) = 0 then (p : ℂ) else 0 := by
        rw [← sum_eMod_eq p (((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
          ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p))]
        exact Finset.sum_congr rfl (fun b _ => by rw [mul_comm])
      rw [h1, h2]
      by_cases hP : P q
      · have ha0 : (q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) - (q.2.2.2 : ZMod p) = 0 := by
          have := hP.1; linear_combination this
        have hb0 : ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
            ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p) = 0 := by
          have := hP.2; linear_combination this
        rw [if_pos ha0, if_pos hb0, if_pos hP, sq]
      · rw [if_neg hP]
        by_cases ha0 : (q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) - (q.2.2.2 : ZMod p) = 0
        · have hb_ne : ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
              ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ 0 := by
            intro hb0
            apply hP
            exact ⟨by linear_combination ha0, by linear_combination hb0⟩
          rw [if_neg hb_ne, mul_zero]
        · rw [if_neg ha0, zero_mul]
    calc
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
            eMod p (a * ((q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) - (q.2.2.2 : ZMod p))) *
            eMod p (b * (((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
              ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)))
          = ∑ a : ZMod p, ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
              ∑ b : ZMod p,
                eMod p (a * ((q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) - (q.2.2.2 : ZMod p))) *
                eMod p (b * (((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
                  ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p))) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
              ∑ a : ZMod p, ∑ b : ZMod p,
                eMod p (a * ((q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) - (q.2.2.2 : ZMod p))) *
                eMod p (b * (((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
                  ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p))) :=
            Finset.sum_comm
      _ = ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ, if P q then (p : ℂ) ^ 2 else 0 :=
            Finset.sum_congr rfl (fun q _ => hinner q)
      _ = (p : ℂ) ^ 2 * ((Finset.univ.filter P).card : ℂ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
  have hcast : ((∑ a : ZMod p, ∑ b : ZMod p, ‖kloostermanZMod p a b‖ ^ 4 : ℝ) : ℂ) =
      (((p : ℝ) ^ 2 * ((Finset.univ.filter P).card : ℝ) : ℝ) : ℂ) := by
    push_cast
    exact hcomplex
  exact Complex.ofReal_injective hcast

/-- Elementary solution count over the field `ZMod p` (valid for ALL primes `p ≥ 2`, including `p = 2`):
`#{(x₁, x₂, x₃, x₄) ∈ (𝔽_pˣ)^4 : x₁ + x₂ = x₃ + x₄ ∧ x₁⁻¹ + x₂⁻¹ = x₃⁻¹ + x₄⁻¹} ≤ (p - 1)^2 + 2 (p - 1) (p - 2)`. -/
theorem fourth_moment_solutions_card_le (p : ℕ) [Fact (Nat.Prime p)] :
    (Finset.univ.filter (fun q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ =>
      (q.1 : ZMod p) + (q.2.1 : ZMod p) = (q.2.2.1 : ZMod p) + (q.2.2.2 : ZMod p) ∧
      ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) =
        ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p))).card ≤
      (p - 1) ^ 2 + 2 * (p - 1) * (p - 2) := by
  have hp : Nat.Prime p := Fact.out
  have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let Sol := Finset.univ.filter (fun q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ =>
    (q.1 : ZMod p) + (q.2.1 : ZMod p) = (q.2.2.1 : ZMod p) + (q.2.2.2 : ZMod p) ∧
    ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) =
      ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p))
  -- Split into `s = 0` (`x₁ + x₂ = 0`) and `s ≠ 0` (`x₁ + x₂ ≠ 0`).
  let Sol0 := Sol.filter (fun q => (q.1 : ZMod p) + (q.2.1 : ZMod p) = 0)
  let Sol1 := Sol.filter (fun q => (q.1 : ZMod p) + (q.2.1 : ZMod p) ≠ 0)
  have hsplit : Sol.card = Sol0.card + Sol1.card := by
    rw [← Finset.card_filter_add_card_filter_not
      (s := Sol) (p := fun q => (q.1 : ZMod p) + (q.2.1 : ZMod p) = 0)]
  -- Bound Sol0: `(q.1, q.2.2.1)` uniquely determines `q.2.1 = -q.1` and `q.2.2.2 = -q.2.2.1`.
  have hSol0 : Sol0.card ≤ (p - 1) ^ 2 := by
    have hinj : Set.InjOn (fun q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ => (q.1, q.2.2.1))
        (Sol0 : Set _) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_coe, Sol0, Sol, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rcases Prod.mk.inj hab with ⟨h1, h3⟩
      have h2 : a.2.1 = b.2.1 := by
        apply Units.ext
        have ha2 : (a.2.1 : ZMod p) = -(a.1 : ZMod p) := eq_neg_of_add_eq_zero_right ha.2
        have hb2 : (b.2.1 : ZMod p) = -(b.1 : ZMod p) := eq_neg_of_add_eq_zero_right hb.2
        rw [ha2, hb2, h1]
      have h4 : a.2.2.2 = b.2.2.2 := by
        apply Units.ext
        have ha34 : (a.2.2.1 : ZMod p) + (a.2.2.2 : ZMod p) = 0 := ha.1.1.symm.trans ha.2
        have hb34 : (b.2.2.1 : ZMod p) + (b.2.2.2 : ZMod p) = 0 := hb.1.1.symm.trans hb.2
        have ha4 : (a.2.2.2 : ZMod p) = -(a.2.2.1 : ZMod p) := eq_neg_of_add_eq_zero_right ha34
        have hb4 : (b.2.2.2 : ZMod p) = -(b.2.2.1 : ZMod p) := eq_neg_of_add_eq_zero_right hb34
        rw [ha4, hb4, h3]
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    calc
      Sol0.card = (Sol0.image (fun q => (q.1, q.2.2.1))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = (p - 1) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, hcard_u, sq]
  -- Bound Sol1: for each `(x₁, x₂)` with `x₁ + x₂ ≠ 0`, `(x₃, x₄) ∈ {(x₁, x₂), (x₂, x₁)}`.
  have hSol1 : Sol1.card ≤ 2 * (p - 1) * (p - 2) := by
    let P_nz := (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).filter
      (fun xy => (xy.1 : ZMod p) + (xy.2 : ZMod p) ≠ 0)
    let T := P_nz.biUnion (fun xy =>
      {(xy.1, xy.2, xy.1, xy.2), (xy.1, xy.2, xy.2, xy.1)})
    have hsub : Sol1 ⊆ T := by
      intro q hq
      simp only [Sol1, Sol, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨⟨hsum, hinv⟩, hs_ne⟩
      rw [Finset.mem_biUnion]
      refine ⟨(q.1, q.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_ne⟩, ?_⟩
      -- Show `q.1 * q.2.1 = q.2.2.1 * q.2.2.2` in `ZMod p`.
      have hprod : (q.1 : ZMod p) * (q.2.1 : ZMod p) = (q.2.2.1 : ZMod p) * (q.2.2.2 : ZMod p) := by
        have h1 : (q.1 : ZMod p) * ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv q.1
        have h2 : (q.2.1 : ZMod p) * ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv q.2.1
        have h3 : (q.2.2.1 : ZMod p) * ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv q.2.2.1
        have h4 : (q.2.2.2 : ZMod p) * ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv q.2.2.2
        have hlhs : ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) =
            ((q.1 : ZMod p) + (q.2.1 : ZMod p)) * ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) * ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) := by
          calc
            ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p)
                = ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) * ((q.2.1 : ZMod p) * ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p)) +
                    ((q.1 : ZMod p) * ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p)) * ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) := by
                  rw [h1, h2, mul_one, one_mul]
            _ = ((q.1 : ZMod p) + (q.2.1 : ZMod p)) * ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) *
                  ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) := by ring
        have hrhs : ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p) =
            ((q.2.2.1 : ZMod p) + (q.2.2.2 : ZMod p)) * ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) *
              ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p) := by
          calc
            ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)
                = ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) * ((q.2.2.2 : ZMod p) * ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)) +
                    ((q.2.2.1 : ZMod p) * ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p)) * ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p) := by
                  rw [h3, h4, mul_one, one_mul]
            _ = ((q.2.2.1 : ZMod p) + (q.2.2.2 : ZMod p)) * ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) *
                  ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p) := by ring
        rw [hlhs, hrhs, ← hsum, mul_assoc, mul_assoc] at hinv
        have hinv_eq : ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) * ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) =
            ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) * ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p) :=
          mul_left_cancel₀ hs_ne hinv
        calc
          (q.1 : ZMod p) * (q.2.1 : ZMod p)
              = (q.1 : ZMod p) * (q.2.1 : ZMod p) *
                  (((q.2.2.1 : ZMod p) * ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p)) *
                    ((q.2.2.2 : ZMod p) * ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
                rw [h3, h4, mul_one, mul_one]
          _ = (q.1 : ZMod p) * (q.2.1 : ZMod p) * ((q.2.2.1 : ZMod p) * (q.2.2.2 : ZMod p)) *
                (((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) * ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)) := by ring
          _ = (q.1 : ZMod p) * (q.2.1 : ZMod p) * ((q.2.2.1 : ZMod p) * (q.2.2.2 : ZMod p)) *
                (((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) * ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p)) := by rw [← hinv_eq]
          _ = ((q.1 : ZMod p) * ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p)) *
                ((q.2.1 : ZMod p) * ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p)) *
                ((q.2.2.1 : ZMod p) * (q.2.2.2 : ZMod p)) := by ring
          _ = (q.2.2.1 : ZMod p) * (q.2.2.2 : ZMod p) := by rw [h1, h2, one_mul, one_mul]
      -- Quadratic factorization `(q.2.2.1 - q.1) * (q.2.2.1 - q.2.1) = 0`.
      have hquad : ((q.2.2.1 : ZMod p) - (q.1 : ZMod p)) * ((q.2.2.1 : ZMod p) - (q.2.1 : ZMod p)) = 0 := by
        linear_combination -(q.2.2.1 : ZMod p) * hsum + hprod
      rcases mul_eq_zero.mp hquad with h31 | h32
      · have hq3 : q.2.2.1 = q.1 := Units.ext (sub_eq_zero.mp h31)
        have hq4 : q.2.2.2 = q.2.1 := Units.ext (by rw [hq3] at hsum; linear_combination -hsum)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        left
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext hq3 hq4))
      · have hq3 : q.2.2.1 = q.2.1 := Units.ext (sub_eq_zero.mp h32)
        have hq4 : q.2.2.2 = q.1 := Units.ext (by rw [hq3] at hsum; linear_combination -hsum)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        right
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext hq3 hq4))
    have hP_nz_card : P_nz.card = (p - 1) * (p - 2) := by
      have hcomp : (Finset.univ.filter (fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
          (xy.1 : ZMod p) + (xy.2 : ZMod p) = 0)).card = p - 1 := by
        have hbij : Finset.univ.filter (fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
            (xy.1 : ZMod p) + (xy.2 : ZMod p) = 0) =
            (Finset.univ : Finset (ZMod p)ˣ).image (fun x => (x, -x)) := by
          ext xy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h
            refine ⟨xy.1, Prod.ext rfl ?_⟩
            apply Units.ext
            simpa using (eq_neg_of_add_eq_zero_right h).symm
          · rintro ⟨x, rfl⟩
            simp
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
          Finset.card_univ, hcard_u]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)))
        (p := fun xy => (xy.1 : ZMod p) + (xy.2 : ZMod p) = 0)
      have hP_eq : Finset.univ.filter (fun xy : (ZMod p)ˣ × (ZMod p)ˣ =>
          ¬ ((xy.1 : ZMod p) + (xy.2 : ZMod p) = 0)) = P_nz := rfl
      rw [hcomp, hP_eq, Finset.card_univ, Fintype.card_prod, hcard_u] at htot
      have hp2 : 2 ≤ p := hp.two_le
      have : (p - 1) * (p - 1) = (p - 1) + (p - 1) * (p - 2) := by
        zify [show 1 ≤ p by omega, hp2]
        ring
      omega
    calc
      Sol1.card ≤ T.card := Finset.card_le_card hsub
      _ ≤ ∑ _xy ∈ P_nz, 2 := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun xy _ => ?_))
        exact Finset.card_le_two
      _ = 2 * P_nz.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 2 * (p - 1) * (p - 2) := by rw [hP_nz_card]; ring
  change Sol.card ≤ (p - 1) ^ 2 + 2 * (p - 1) * (p - 2)
  rw [hsplit]
  exact Nat.add_le_add hSol0 hSol1

/-- Elementary fourth-moment bound for prime moduli `p` (including `p = 2`):
whenever `p` does not divide both `A` and `B`, `‖K_p(A, B)‖ ≤ 3^{1/4} p^{3/4} ≤ 2 p^{3/4}`. -/
theorem kloosterman_prime_bound (p : ℕ) [Fact (Nat.Prime p)] (A B : ℤ)
    (hprim : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B)) :
    ‖kloosterman p A B‖ ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4) := by
  have hp : Nat.Prime p := Fact.out
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  unfold kloosterman
  set a : ZMod p := (A : ZMod p)
  set b : ZMod p := (B : ZMod p)
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    exact hprim ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp h.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp h.2⟩
  by_cases ha0 : a = 0
  · have hb0 : b ≠ 0 := hab_ne.resolve_left (not_not.mpr ha0)
    rw [ha0, kloostermanZMod_comm, kloostermanZMod_prime_zero_right p hb0, norm_neg, norm_one]
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by norm_num) (by norm_num)
    have h2 : (1 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  · by_cases hb0 : b = 0
    · rw [hb0, kloostermanZMod_prime_zero_right p ha0, norm_neg, norm_one]
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by norm_num) (by norm_num)
      have h2 : (1 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith
    · -- Both `a ≠ 0` and `b ≠ 0`: every unit `c ∈ 𝔽_pˣ` gives `K_p(a c, b c⁻¹) = K_p(a, b)`.
      let S : Finset (ZMod p × ZMod p) :=
        (Finset.univ : Finset (ZMod p)ˣ).image
          (fun c : (ZMod p)ˣ => (a * (c : ZMod p), b * ((c⁻¹ : (ZMod p)ˣ) : ZMod p)))
      have hinj : Function.Injective
          (fun c : (ZMod p)ˣ => (a * (c : ZMod p), b * ((c⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
        intro c₁ c₂ h
        have h1 : a * (c₁ : ZMod p) = a * (c₂ : ZMod p) := congrArg Prod.fst h
        exact Units.ext (mul_left_cancel₀ ha0 h1)
      have hS_card : S.card = p - 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
          ZMod.card_units_eq_totient, Nat.totient_prime hp]
      have hS_const : ∀ ab ∈ S, ‖kloostermanZMod p ab.1 ab.2‖ ^ 4 = ‖kloostermanZMod p a b‖ ^ 4 := by
        intro ab hab
        rcases Finset.mem_image.mp hab with ⟨c, _, rfl⟩
        have heq : kloostermanZMod p (a * (c : ZMod p)) (b * ((c⁻¹ : (ZMod p)ˣ) : ZMod p)) =
            kloostermanZMod p a b := by
          rw [kloostermanZMod_mul_unit p c a (b * ((c⁻¹ : (ZMod p)ˣ) : ZMod p))]
          congr 1
          rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        rw [heq]
      have hlower :
          ((p - 1 : ℕ) : ℝ) * ‖kloostermanZMod p a b‖ ^ 4 ≤
            ∑ x : ZMod p, ∑ y : ZMod p, ‖kloostermanZMod p x y‖ ^ 4 := by
        calc
          ((p - 1 : ℕ) : ℝ) * ‖kloostermanZMod p a b‖ ^ 4
              = ∑ ab ∈ S, ‖kloostermanZMod p ab.1 ab.2‖ ^ 4 := by
                rw [Finset.sum_congr rfl hS_const, Finset.sum_const, hS_card, nsmul_eq_mul]
          _ ≤ ∑ ab ∈ (Finset.univ : Finset (ZMod p × ZMod p)), ‖kloostermanZMod p ab.1 ab.2‖ ^ 4 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => by positivity)
          _ = ∑ x : ZMod p, ∑ y : ZMod p, ‖kloostermanZMod p x y‖ ^ 4 :=
                Fintype.sum_prod_type _
      have hupper :
          ∑ x : ZMod p, ∑ y : ZMod p, ‖kloostermanZMod p x y‖ ^ 4 ≤
            (p : ℝ) ^ 2 * (((p - 1) ^ 2 + 2 * (p - 1) * (p - 2) : ℕ) : ℝ) := by
        rw [kloosterman_fourth_moment_eq p]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast fourth_moment_solutions_card_le p) (by positivity)
      have hcount_le : (((p - 1) ^ 2 + 2 * (p - 1) * (p - 2) : ℕ) : ℝ) ≤
          3 * (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by
        have hp1 : 1 ≤ p := hp.one_le
        have hp2 : 2 ≤ p := hp.two_le
        have hnat : (p - 1) ^ 2 + 2 * (p - 1) * (p - 2) ≤ 3 * p * (p - 1) := by
          zify [hp1, hp2]
          nlinarith
        exact_mod_cast hnat
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
        have : 1 ≤ p - 1 := by have := hp.two_le; omega
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one this)
      have hpow4 : ‖kloostermanZMod p a b‖ ^ 4 ≤ 3 * (p : ℝ) ^ 3 := by
        have hmul : ((p - 1 : ℕ) : ℝ) * ‖kloostermanZMod p a b‖ ^ 4 ≤
            ((p - 1 : ℕ) : ℝ) * (3 * (p : ℝ) ^ 3) := by
          calc
            ((p - 1 : ℕ) : ℝ) * ‖kloostermanZMod p a b‖ ^ 4
                ≤ (p : ℝ) ^ 2 * (((p - 1) ^ 2 + 2 * (p - 1) * (p - 2) : ℕ) : ℝ) :=
                  le_trans hlower hupper
            _ ≤ (p : ℝ) ^ 2 * (3 * (p : ℝ) * ((p - 1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hcount_le (by positivity)
            _ = ((p - 1 : ℕ) : ℝ) * (3 * (p : ℝ) ^ 3) := by ring
        exact le_of_mul_le_mul_left hmul hp1_pos
      have hrhs4 : ((3 : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = 3 * (p : ℝ) ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / 4)),
          ← Real.rpow_natCast ((p : ℝ) ^ ((3 : ℝ) / 4)),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (le_of_lt hp_pos)]
        norm_num
      have hle4 : ‖kloostermanZMod p a b‖ ^ 4 ≤
          ((3 : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 := by
        rw [hrhs4]
        exact hpow4
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hle4

/-!
## Section 3: Primitive Prime-Power Modulus `t = p^k` (`k ≥ 2`, Including `p = 2`)
-/

/-- Number of solutions `z ∈ (ZMod (p^n))ˣ` to `z^2 = 1`: at most `2` if `p` is odd,
and at most `4` if `p = 2`. -/
lemma card_sq_eq_one_units_prime_pow (p n : ℕ) (hp : Nat.Prime p) (hn : 1 ≤ n) :
    haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    (Finset.univ.filter (fun z : (ZMod (p ^ n))ˣ => z ^ 2 = 1)).card ≤
      if p = 2 then 4 else 2 := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  by_cases hp2 : p = 2
  · subst hp2
    rw [if_pos rfl]
    -- Every `z` with `z^2 = 1` in `(ZMod (2^n))ˣ` satisfies `2^(n-1) ∣ (z.val - 1)` or `2^(n-1) ∣ (z.val + 1)`.
    let S := Finset.univ.filter (fun z : (ZMod (2 ^ n))ˣ => z ^ 2 = 1)
    let h := 2 ^ (n - 1)
    have h2h : 2 * h = 2 ^ n := by
      dsimp only [h]
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
    let candidates : Finset (ZMod (2 ^ n)) :=
      {1, 1 + (h : ZMod (2 ^ n)), -1, -1 + (h : ZMod (2 ^ n))}
    have hsub : S.image (fun z : (ZMod (2 ^ n))ˣ => (z : ZMod (2 ^ n))) ⊆ candidates := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      have hz2 : z ^ 2 = 1 := (Finset.mem_filter.mp hz).2
      have hval_sq : ((z : ZMod (2 ^ n)) : ZMod (2 ^ n)) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hz2
      have hdvd : ((2 ^ n : ℕ) : ℤ) ∣ ((z : ZMod (2 ^ n)).val : ℤ) ^ 2 - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp [hval_sq]
      have hfac : ((z : ZMod (2 ^ n)).val : ℤ) ^ 2 - 1 =
          (((z : ZMod (2 ^ n)).val : ℤ) - 1) * (((z : ZMod (2 ^ n)).val : ℤ) + 1) := by ring
      rw [hfac] at hdvd
      have hodd : ¬ (2 : ℤ) ∣ ((z : ZMod (2 ^ n)).val : ℤ) := by
        intro h2
        have hcop : Nat.Coprime (z : ZMod (2 ^ n)).val (2 ^ n) :=
          (ZMod.isUnit_iff_coprime _ _).mp (by simp)
        have h2nat : 2 ∣ (z : ZMod (2 ^ n)).val := by exact_mod_cast h2
        have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
        have := Nat.dvd_gcd h2nat h2pow
        rw [hcop.gcd_eq_one] at this
        omega
      -- One of `v - 1` and `v + 1` is `2 mod 4`, so `2^(n-1)` divides the other.
      have hdiv_or : ((h : ℕ) : ℤ) ∣ (((z : ZMod (2 ^ n)).val : ℤ) - 1) ∨
          ((h : ℕ) : ℤ) ∣ (((z : ZMod (2 ^ n)).val : ℤ) + 1) := by
        set v : ℤ := ((z : ZMod (2 ^ n)).val : ℤ)
        have hv_mod : v % 4 = 1 ∨ v % 4 = 3 := by omega
        rcases hv_mod with hv1 | hv3
        · left
          have hcop : IsCoprime ((h : ℕ) : ℤ) ((v + 1) / 2) := by
            have hodd2 : ¬ (2 : ℤ) ∣ ((v + 1) / 2) := by omega
            have hcop2 : IsCoprime (2 : ℤ) ((v + 1) / 2) :=
              (Int.prime_two.coprime_iff_not_dvd).mpr hodd2
            simpa [h] using hcop2.pow_left (m := n - 1)
          have hdvd' : ((h : ℕ) : ℤ) ∣ (v - 1) * ((v + 1) / 2) := by
            have h2eq : (2 : ℤ) * ((h : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h2h
            have hv1_eq : (v + 1) = 2 * ((v + 1) / 2) := by omega
            rw [← h2eq, hv1_eq] at hdvd
            rcases hdvd with ⟨q, hq⟩
            exact ⟨q, by linarith⟩
          exact hcop.dvd_of_dvd_mul_right hdvd'
        · right
          have hcop : IsCoprime ((h : ℕ) : ℤ) ((v - 1) / 2) := by
            have hodd2 : ¬ (2 : ℤ) ∣ ((v - 1) / 2) := by omega
            have hcop2 : IsCoprime (2 : ℤ) ((v - 1) / 2) :=
              (Int.prime_two.coprime_iff_not_dvd).mpr hodd2
            simpa [h] using hcop2.pow_left (m := n - 1)
          have hdvd' : ((h : ℕ) : ℤ) ∣ ((v - 1) / 2) * (v + 1) := by
            have h2eq : (2 : ℤ) * ((h : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h2h
            have hv1_eq : (v - 1) = 2 * ((v - 1) / 2) := by omega
            rw [← h2eq, hv1_eq] at hdvd
            rcases hdvd with ⟨q, hq⟩
            exact ⟨q, by linarith⟩
          exact hcop.dvd_of_dvd_mul_left hdvd'
      simp only [candidates, Finset.mem_insert, Finset.mem_singleton]
      rcases hdiv_or with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hq_mod : q % 2 = 0 ∨ q % 2 = 1 := by omega
        rcases hq_mod with hq0 | hq1
        · left
          have hdvd2 : ((2 ^ n : ℕ) : ℤ) ∣ (((z : ZMod (2 ^ n)).val : ℤ) - 1) := by
            refine ⟨q / 2, ?_⟩
            have h2eq : (2 : ℤ) * ((h : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h2h
            have hq_eq : q = 2 * (q / 2) := by omega
            conv_lhs => rw [hq, hq_eq]
            rw [← h2eq]; ring
          have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ n)).mpr hdvd2
          push_cast at hz0
          simp only [ZMod.natCast_zmod_val] at hz0
          exact sub_eq_zero.mp hz0
        · right; left
          have hdvd2 : ((2 ^ n : ℕ) : ℤ) ∣ (((z : ZMod (2 ^ n)).val : ℤ) - 1 - (h : ℤ)) := by
            refine ⟨(q - 1) / 2, ?_⟩
            have h2eq : (2 : ℤ) * ((h : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h2h
            have hq_eq : q = 2 * ((q - 1) / 2) + 1 := by omega
            conv_lhs => rw [hq, hq_eq]
            rw [← h2eq]; ring
          have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ n)).mpr hdvd2
          push_cast at hz0
          simp only [ZMod.natCast_zmod_val] at hz0
          linear_combination hz0
      · have hq_mod : q % 2 = 0 ∨ q % 2 = 1 := by omega
        rcases hq_mod with hq0 | hq1
        · right; right; left
          have hdvd2 : ((2 ^ n : ℕ) : ℤ) ∣ (((z : ZMod (2 ^ n)).val : ℤ) + 1) := by
            refine ⟨q / 2, ?_⟩
            have h2eq : (2 : ℤ) * ((h : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h2h
            have hq_eq : q = 2 * (q / 2) := by omega
            conv_lhs => rw [hq, hq_eq]
            rw [← h2eq]; ring
          have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ n)).mpr hdvd2
          push_cast at hz0
          simp only [ZMod.natCast_zmod_val] at hz0
          linear_combination hz0
        · right; right; right
          have hdvd2 : ((2 ^ n : ℕ) : ℤ) ∣ (((z : ZMod (2 ^ n)).val : ℤ) + 1 - (h : ℤ)) := by
            refine ⟨(q - 1) / 2, ?_⟩
            have h2eq : (2 : ℤ) * ((h : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h2h
            have hq_eq : q = 2 * ((q - 1) / 2) + 1 := by omega
            conv_lhs => rw [hq, hq_eq]
            rw [← h2eq]; ring
          have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ n)).mpr hdvd2
          push_cast at hz0
          simp only [ZMod.natCast_zmod_val] at hz0
          linear_combination hz0
    calc
      S.card = (S.image (fun z : (ZMod (2 ^ n))ˣ => (z : ZMod (2 ^ n)))).card :=
        (Finset.card_image_of_injective _ Units.val_injective).symm
      _ ≤ candidates.card := Finset.card_le_card hsub
      _ ≤ 4 := by
        dsimp only [candidates]
        refine le_trans (Finset.card_insert_le _ _) ?_
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
        simp
  · rw [if_neg hp2]
    let S := Finset.univ.filter (fun z : (ZMod (p ^ n))ˣ => z ^ 2 = 1)
    let candidates : Finset (ZMod (p ^ n)) := {1, -1}
    have hsub : S.image (fun z : (ZMod (p ^ n))ˣ => (z : ZMod (p ^ n))) ⊆ candidates := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      have hz2 : z ^ 2 = 1 := (Finset.mem_filter.mp hz).2
      have hval_sq : ((z : ZMod (p ^ n)) : ZMod (p ^ n)) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hz2
      have hdvd : ((p ^ n : ℕ) : ℤ) ∣ (((z : ZMod (p ^ n)).val : ℤ) - 1) *
          (((z : ZMod (p ^ n)).val : ℤ) + 1) := by
        have h1 : ((p ^ n : ℕ) : ℤ) ∣ ((z : ZMod (p ^ n)).val : ℤ) ^ 2 - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simp [hval_sq]
        have hfac : ((z : ZMod (p ^ n)).val : ℤ) ^ 2 - 1 =
            (((z : ZMod (p ^ n)).val : ℤ) - 1) * (((z : ZMod (p ^ n)).val : ℤ) + 1) := by ring
        rwa [← hfac]
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hnot_both : ¬ ((p : ℤ) ∣ (((z : ZMod (p ^ n)).val : ℤ) - 1) ∧
          (p : ℤ) ∣ (((z : ZMod (p ^ n)).val : ℤ) + 1)) := by
        rintro ⟨h1, h2⟩
        have hdiff : (p : ℤ) ∣ (2 : ℤ) := by
          have := dvd_sub h2 h1
          simpa using this
        have hnat : p ∣ 2 := by exact_mod_cast hdiff
        have := Nat.le_of_dvd (by norm_num) hnat
        have := hp.two_le
        omega
      simp only [candidates, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : (p : ℤ) ∣ (((z : ZMod (p ^ n)).val : ℤ) - 1)
      · left
        have h2 : ¬ (p : ℤ) ∣ (((z : ZMod (p ^ n)).val : ℤ) + 1) := fun h => hnot_both ⟨h1, h⟩
        have hcop : IsCoprime ((p ^ n : ℕ) : ℤ) (((z : ZMod (p ^ n)).val : ℤ) + 1) := by
          have hcop_p : IsCoprime (p : ℤ) (((z : ZMod (p ^ n)).val : ℤ) + 1) :=
            hp_int.coprime_iff_not_dvd.mpr h2
          simpa using hcop_p.pow_left (m := n)
        have hdvd1 := hcop.dvd_of_dvd_mul_right hdvd
        have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ n)).mpr hdvd1
        push_cast at hz0
        simp only [ZMod.natCast_zmod_val] at hz0
        exact sub_eq_zero.mp hz0
      · right
        have hcop : IsCoprime ((p ^ n : ℕ) : ℤ) (((z : ZMod (p ^ n)).val : ℤ) - 1) := by
          have hcop_p : IsCoprime (p : ℤ) (((z : ZMod (p ^ n)).val : ℤ) - 1) :=
            hp_int.coprime_iff_not_dvd.mpr h1
          simpa using hcop_p.pow_left (m := n)
        have hdvd2 := hcop.dvd_of_dvd_mul_left hdvd
        have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ n)).mpr hdvd2
        push_cast at hz0
        simp only [ZMod.natCast_zmod_val] at hz0
        linear_combination hz0
    calc
      S.card = (S.image (fun z : (ZMod (p ^ n))ˣ => (z : ZMod (p ^ n)))).card :=
        (Finset.card_image_of_injective _ Units.val_injective).symm
      _ ≤ candidates.card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

/-- Primitive prime-power Kloosterman bound for `t = p^k` (`k ≥ 2`, including `p = 2`)
via elementary Hensel linearization:
when `p ∤ gcd(A, B)`, `‖K_{p^k}(A, B)‖ ≤ (if p = 2 then 4 else 2) * (p^k)^{3/4}`. -/
theorem kloosterman_prime_pow_prim_bound (p k : ℕ) (hp : Nat.Prime p) (hk : 2 ≤ k)
    (A B : ℤ) (hprim : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B)) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ‖kloosterman (p ^ k) A B‖ ≤
      (if p = 2 then (4 : ℝ) else 2) * ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  set n : ℕ := k / 2
  set m : ℕ := k - n
  have hn1 : 1 ≤ n := by omega
  have hnm : n ≤ m := by omega
  have hmn : m + n = k := by omega
  have h2m : k ≤ 2 * m := by omega
  have hm1 : 1 ≤ m := by omega
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hpk_eq : p ^ m * p ^ n = p ^ k := by rw [← pow_add, hmn]
  -- Construct bijection `φ : (ZMod (p^m))ˣ × ZMod (p^n) → (ZMod (p^k))ˣ`.
  have hcop_lift : ∀ (u : (ZMod (p ^ m))ˣ) (v : ZMod (p ^ n)),
      Nat.Coprime ((u : ZMod (p ^ m)).val + p ^ m * v.val) (p ^ k) := by
    intro u v
    have hu_cop : Nat.Coprime (u : ZMod (p ^ m)).val (p ^ m) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by simp)
    have hnotdvd : ¬ p ∣ (u : ZMod (p ^ m)).val := by
      intro hd
      have hd_m : p ∣ p ^ m := dvd_pow_self p (by omega)
      have := Nat.dvd_gcd hd hd_m
      rw [hu_cop.gcd_eq_one] at this
      exact hp.not_dvd_one this
    have hnotdvd_sum : ¬ p ∣ ((u : ZMod (p ^ m)).val + p ^ m * v.val) := by
      intro hd
      have hd_m : p ∣ p ^ m * v.val := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      exact hnotdvd ((Nat.dvd_add_left hd_m).mp hd)
    exact (hp.coprime_iff_not_dvd.mpr hnotdvd_sum).symm.pow_right k
  let φ : (ZMod (p ^ m))ˣ × ZMod (p ^ n) → (ZMod (p ^ k))ˣ := fun uv =>
    ZMod.unitOfCoprime ((uv.1 : ZMod (p ^ m)).val + p ^ m * uv.2.val) (hcop_lift uv.1 uv.2)
  have hφ_val : ∀ uv : (ZMod (p ^ m))ˣ × ZMod (p ^ n),
      ((φ uv : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val =
        (uv.1 : ZMod (p ^ m)).val + p ^ m * uv.2.val := by
    intro uv
    have hlt : (uv.1 : ZMod (p ^ m)).val + p ^ m * uv.2.val < p ^ k := by
      have hu_lt : (uv.1 : ZMod (p ^ m)).val < p ^ m := ZMod.val_lt _
      have hv_lt : uv.2.val < p ^ n := ZMod.val_lt _
      have hv_le : uv.2.val + 1 ≤ p ^ n := hv_lt
      calc
        (uv.1 : ZMod (p ^ m)).val + p ^ m * uv.2.val
            < p ^ m + p ^ m * uv.2.val := Nat.add_lt_add_right hu_lt _
        _ = p ^ m * (uv.2.val + 1) := by ring
        _ ≤ p ^ m * p ^ n := Nat.mul_le_mul_left _ hv_le
        _ = p ^ k := hpk_eq
    change (((uv.1 : ZMod (p ^ m)).val + p ^ m * uv.2.val : ℕ) : ZMod (p ^ k)).val = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hφ_inj : Function.Injective φ := by
    intro uv₁ uv₂ h
    have hval := congrArg (fun y : (ZMod (p ^ k))ˣ => (y : ZMod (p ^ k)).val) h
    dsimp only at hval
    rw [hφ_val, hφ_val] at hval
    have hu1_lt : (uv₁.1 : ZMod (p ^ m)).val < p ^ m := ZMod.val_lt _
    have hu2_lt : (uv₂.1 : ZMod (p ^ m)).val < p ^ m := ZMod.val_lt _
    have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
    have hmod := congrArg (fun x => x % p ^ m) hval
    dsimp only at hmod
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hu1_lt, Nat.mod_eq_of_lt hu2_lt] at hmod
    have hdiv := congrArg (fun x => x / p ^ m) hval
    dsimp only at hdiv
    rw [Nat.add_mul_div_left _ _ hpm_pos, Nat.add_mul_div_left _ _ hpm_pos,
      Nat.div_eq_of_lt hu1_lt, Nat.div_eq_of_lt hu2_lt, zero_add, zero_add] at hdiv
    refine Prod.ext (Units.ext ?_) ?_
    · exact ZMod.val_injective (p ^ m) hmod
    · exact ZMod.val_injective (p ^ n) hdiv
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, ZMod.card,
      Nat.totient_prime_pow hp hm1, Nat.totient_prime_pow hp (by omega : 0 < k)]
    have hpow : p ^ (m - 1) * p ^ n = p ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      p ^ (m - 1) * (p - 1) * p ^ n = (p ^ (m - 1) * p ^ n) * (p - 1) := by ring
      _ = p ^ (k - 1) * (p - 1) := by rw [hpow]
  -- Hensel linearization of `φ(u, v)⁻¹` in `ZMod (p^k)`.
  have hcop_u : ∀ u : (ZMod (p ^ m))ˣ, Nat.Coprime (u : ZMod (p ^ m)).val (p ^ k) := by
    intro u
    simpa using hcop_lift u 0
  let liftU : (ZMod (p ^ m))ˣ → (ZMod (p ^ k))ˣ := fun u =>
    ZMod.unitOfCoprime (u : ZMod (p ^ m)).val (hcop_u u)
  have hφ_inv : ∀ (u : (ZMod (p ^ m))ˣ) (v : ZMod (p ^ n)),
      (((φ (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
        (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) -
          ((p ^ m : ℕ) : ZMod (p ^ k)) * (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ 2 *
            (v.val : ZMod (p ^ k)) := by
    intro u v
    set uk : ZMod (p ^ k) := (liftU u : ZMod (p ^ k))
    set uinv : ZMod (p ^ k) := (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
    have huk_inv : uk * uinv = 1 := by simp [uk, uinv]
    have hpm2 : (((p ^ m : ℕ) : ZMod (p ^ k))) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow p (by omega : k ≤ m * 2)
    have hφ_cast : ((φ (u, v) : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
        uk + ((p ^ m : ℕ) : ZMod (p ^ k)) * (v.val : ZMod (p ^ k)) := by
      change (((u : ZMod (p ^ m)).val + p ^ m * v.val : ℕ) : ZMod (p ^ k)) = _
      push_cast
      rfl
    have hmul : ((φ (u, v) : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
        (uinv - ((p ^ m : ℕ) : ZMod (p ^ k)) * uinv ^ 2 * (v.val : ZMod (p ^ k))) = 1 := by
      rw [hφ_cast]
      calc
        (uk + ((p ^ m : ℕ) : ZMod (p ^ k)) * (v.val : ZMod (p ^ k))) *
            (uinv - ((p ^ m : ℕ) : ZMod (p ^ k)) * uinv ^ 2 * (v.val : ZMod (p ^ k)))
            = uk * uinv +
                ((p ^ m : ℕ) : ZMod (p ^ k)) * (v.val : ZMod (p ^ k)) * uinv * (1 - uk * uinv) -
                (((p ^ m : ℕ) : ZMod (p ^ k))) ^ 2 * uinv ^ 2 * (v.val : ZMod (p ^ k)) ^ 2 := by
              ring
        _ = 1 := by rw [huk_inv, hpm2]; ring
    have hleft : ((φ (u, v) : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) *
        (((φ (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 := by simp
    have heq := congrArg (fun x => (((φ (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) * x) (hleft.trans hmul.symm)
    simpa [mul_assoc, ← Units.val_mul] using heq
  -- Rewrite `kloosterman (p^k) A B` as a double sum over `u` and `v`.
  have hsum_split :
      kloosterman (p ^ k) A B =
        ∑ u : (ZMod (p ^ m))ˣ,
          eMod (p ^ k) ((A : ZMod (p ^ k)) * (liftU u : ZMod (p ^ k)) +
            (B : ZMod (p ^ k)) * (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) *
          (∑ v : ZMod (p ^ n),
            eMod (p ^ n) (((A - B * ((((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val : ℤ) ^ 2 : ℤ) : ZMod (p ^ n)) * v)) := by
    unfold kloosterman kloostermanZMod
    rw [← (Equiv.ofBijective φ hφ_bij).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    change eMod (p ^ k) ((A : ZMod (p ^ k)) * ((φ (u, v) : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) +
        (B : ZMod (p ^ k)) * (((φ (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) = _
    have hφ_cast : ((φ (u, v) : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
        (liftU u : ZMod (p ^ k)) + ((p ^ m : ℕ) : ZMod (p ^ k)) * (v.val : ZMod (p ^ k)) := by
      change (((u : ZMod (p ^ m)).val + p ^ m * v.val : ℕ) : ZMod (p ^ k)) = _
      push_cast; rfl
    rw [hφ_cast, hφ_inv u v]
    set uinv : ZMod (p ^ k) := (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
    have hlin :
        (A : ZMod (p ^ k)) * ((liftU u : ZMod (p ^ k)) + ((p ^ m : ℕ) : ZMod (p ^ k)) * (v.val : ZMod (p ^ k))) +
          (B : ZMod (p ^ k)) * (uinv - ((p ^ m : ℕ) : ZMod (p ^ k)) * uinv ^ 2 * (v.val : ZMod (p ^ k))) =
        ((A : ZMod (p ^ k)) * (liftU u : ZMod (p ^ k)) + (B : ZMod (p ^ k)) * uinv) +
          ((((p ^ m : ℕ) : ℤ) * ((A - B * (uinv.val : ℤ) ^ 2) * (v.val : ℤ)) : ℤ) : ZMod (p ^ k)) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    rw [hlin, eMod_add]
    congr 1
    rw [eMod_intCast]
    have heq2 : eMod (p ^ n) (((A - B * (uinv.val : ℤ) ^ 2 : ℤ) : ZMod (p ^ n)) * v) =
        eC ((((A - B * (uinv.val : ℤ) ^ 2) * (v.val : ℤ) : ℤ) : ℝ) / ((p ^ n : ℕ) : ℝ)) := by
      have hv_eq : ((A - B * (uinv.val : ℤ) ^ 2 : ℤ) : ZMod (p ^ n)) * v =
          (((A - B * (uinv.val : ℤ) ^ 2) * (v.val : ℤ) : ℤ) : ZMod (p ^ n)) := by
        push_cast
        simp
      rw [hv_eq, eMod_intCast]
    rw [heq2]
    congr 1
    have hpm_ne : (p : ℝ) ^ m ≠ 0 := by exact_mod_cast pow_ne_zero m hp.ne_zero
    have hpk_r : ((p ^ k : ℕ) : ℝ) = ((p ^ m : ℕ) : ℝ) * ((p ^ n : ℕ) : ℝ) := by
      exact_mod_cast hpk_eq.symm
    rw [hpk_r]
    push_cast
    field_simp [hpm_ne]
  -- Evaluate the inner sum over `v : ZMod (p^n)` and bound by triangle inequality.
  let GoodU := Finset.univ.filter (fun u : (ZMod (p ^ m))ˣ =>
    (A : ZMod (p ^ n)) * ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2 = (B : ZMod (p ^ n)))
  have hnorm_le : ‖kloosterman (p ^ k) A B‖ ≤ ((p ^ n : ℕ) : ℝ) * (GoodU.card : ℝ) := by
    rw [hsum_split]
    calc
      ‖∑ u : (ZMod (p ^ m))ˣ,
          eMod (p ^ k) ((A : ZMod (p ^ k)) * (liftU u : ZMod (p ^ k)) +
            (B : ZMod (p ^ k)) * (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) *
          (∑ v : ZMod (p ^ n),
            eMod (p ^ n) (((A - B * ((((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val : ℤ) ^ 2 : ℤ) : ZMod (p ^ n)) * v))‖
          ≤ ∑ u : (ZMod (p ^ m))ˣ,
              ‖eMod (p ^ k) ((A : ZMod (p ^ k)) * (liftU u : ZMod (p ^ k)) +
                (B : ZMod (p ^ k)) * (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) *
              (∑ v : ZMod (p ^ n),
                eMod (p ^ n) (((A - B * ((((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val : ℤ) ^ 2 : ℤ) : ZMod (p ^ n)) * v))‖ :=
            norm_sum_le _ _
      _ = ∑ u : (ZMod (p ^ m))ˣ,
            if u ∈ GoodU then ((p ^ n : ℕ) : ℝ) else 0 := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [norm_mul, norm_eMod, one_mul, sum_eMod_eq]
            set uinv : ZMod (p ^ k) := (((liftU u)⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))
            -- Show `A - B * uinv^2 = 0` in `ZMod (p^n)` iff `A * u^2 = B` in `ZMod (p^n)`.
            have hcond_iff :
                (((A - B * (uinv.val : ℤ) ^ 2 : ℤ) : ZMod (p ^ n)) = 0) ↔ u ∈ GoodU := by
              have hu_inv_mod : ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) * (uinv.val : ZMod (p ^ n)) = 1 := by
                have hk_mul : (liftU u : ZMod (p ^ k)) * uinv = 1 := by simp [uinv]
                have hdvd_k : ((p ^ k : ℕ) : ℤ) ∣ (((u : ZMod (p ^ m)).val : ℤ) * (uinv.val : ℤ) - 1) := by
                  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
                  push_cast
                  simp only [ZMod.natCast_zmod_val]
                  exact sub_eq_zero.mpr hk_mul
                have hdvd_n : ((p ^ n : ℕ) : ℤ) ∣ (((u : ZMod (p ^ m)).val : ℤ) * (uinv.val : ℤ) - 1) :=
                  dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : n ≤ k)) hdvd_k
                have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ n)).mpr hdvd_n
                push_cast at h0
                exact sub_eq_zero.mp h0
              simp only [GoodU, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro h0
                push_cast at h0
                have hmul := congrArg (fun x => x * ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2) h0
                have hsq1 : (uinv.val : ZMod (p ^ n)) ^ 2 * ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2 = 1 := by
                  calc
                    (uinv.val : ZMod (p ^ n)) ^ 2 * ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2
                        = (((u : ZMod (p ^ m)).val : ZMod (p ^ n)) * (uinv.val : ZMod (p ^ n))) ^ 2 := by ring
                    _ = 1 ^ 2 := by rw [hu_inv_mod]
                    _ = 1 := one_pow 2
                have hsimp : (A : ZMod (p ^ n)) * ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2 - (B : ZMod (p ^ n)) = 0 := by
                  calc
                    (A : ZMod (p ^ n)) * ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2 - (B : ZMod (p ^ n))
                        = (A : ZMod (p ^ n)) * ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2 -
                            (B : ZMod (p ^ n)) * ((uinv.val : ZMod (p ^ n)) ^ 2 * ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2) := by
                          rw [hsq1, mul_one]
                    _ = ((A : ZMod (p ^ n)) - (B : ZMod (p ^ n)) * (uinv.val : ZMod (p ^ n)) ^ 2) *
                          ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2 := by ring
                    _ = 0 * ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2 := by rw [h0]
                    _ = 0 := zero_mul _
                exact sub_eq_zero.mp hsimp
              · intro hAB
                push_cast
                have hsq1 : ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2 * (uinv.val : ZMod (p ^ n)) ^ 2 = 1 := by
                  calc
                    ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2 * (uinv.val : ZMod (p ^ n)) ^ 2
                        = (((u : ZMod (p ^ m)).val : ZMod (p ^ n)) * (uinv.val : ZMod (p ^ n))) ^ 2 := by ring
                    _ = 1 ^ 2 := by rw [hu_inv_mod]
                    _ = 1 := one_pow 2
                calc
                  (A : ZMod (p ^ n)) - (B : ZMod (p ^ n)) * (uinv.val : ZMod (p ^ n)) ^ 2
                      = (A : ZMod (p ^ n)) -
                          ((A : ZMod (p ^ n)) * ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2) *
                            (uinv.val : ZMod (p ^ n)) ^ 2 := by rw [hAB]
                  _ = (A : ZMod (p ^ n)) * (1 - ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2 *
                        (uinv.val : ZMod (p ^ n)) ^ 2) := by ring
                  _ = 0 := by rw [hsq1, sub_self, mul_zero]
            by_cases hu : u ∈ GoodU
            · rw [if_pos (hcond_iff.mpr hu), if_pos hu]
              simp
            · rw [if_neg (fun h => hu (hcond_iff.mp h)), if_neg hu, norm_zero]
      _ = ((p ^ n : ℕ) : ℝ) * (GoodU.card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
            have hfilt : (Finset.univ.filter (fun u : (ZMod (p ^ m))ˣ => u ∈ GoodU)) = GoodU := by
              ext u; simp
            rw [hfilt]
  -- Bound `GoodU.card ≤ (if p = 2 then 4 else 2) * p^(m - n)`.
  have hGoodU_card : GoodU.card ≤ (if p = 2 then 4 else 2) * p ^ (m - n) := by
    by_cases hpA : (p : ℤ) ∣ A
    · -- Since `p ∤ gcd(A, B)`, `p ∤ B`, so `GoodU` is empty!
      have hpB : ¬ (p : ℤ) ∣ B := fun hB => hprim ⟨hpA, hB⟩
      have hemp : GoodU = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu
        have hAB : (A : ZMod (p ^ n)) * ((u : ZMod (p ^ m)).val : ZMod (p ^ n)) ^ 2 = (B : ZMod (p ^ n)) :=
          (Finset.mem_filter.mp hu).2
        have hdvd_n : ((p ^ n : ℕ) : ℤ) ∣ (A * ((u : ZMod (p ^ m)).val : ℤ) ^ 2 - B) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          exact sub_eq_zero.mpr hAB
        have hdvd_p : (p : ℤ) ∣ (A * ((u : ZMod (p ^ m)).val : ℤ) ^ 2 - B) :=
          dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : n ≠ 0)) hdvd_n
        have hB_dvd : (p : ℤ) ∣ B := by
          have := dvd_sub (dvd_mul_of_dvd_left hpA (((u : ZMod (p ^ m)).val : ℤ) ^ 2)) hdvd_p
          simpa using this
        exact hpB hB_dvd
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · -- `p ∤ A`: project `GoodU` to `GoodN ⊆ (ZMod (p^n))ˣ` with fibers of size `≤ p^(m - n)`.
      have hcop_u_n : ∀ u : (ZMod (p ^ m))ˣ, Nat.Coprime (u : ZMod (p ^ m)).val (p ^ n) := by
        intro u
        have hcop_m : Nat.Coprime (u : ZMod (p ^ m)).val (p ^ m) :=
          (ZMod.isUnit_iff_coprime _ _).mp (by simp)
        exact hcop_m.coprime_dvd_right (Nat.pow_dvd_pow p hnm)
      let proj : (ZMod (p ^ m))ˣ → (ZMod (p ^ n))ˣ := fun u =>
        ZMod.unitOfCoprime (u : ZMod (p ^ m)).val (hcop_u_n u)
      let GoodN : Finset (ZMod (p ^ n))ˣ := Finset.univ.filter (fun w : (ZMod (p ^ n))ˣ =>
        (A : ZMod (p ^ n)) * (w : ZMod (p ^ n)) ^ 2 = (B : ZMod (p ^ n)))
      have hproj_maps : ∀ u ∈ GoodU, proj u ∈ GoodN := by
        intro u hu
        have hAB := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB⟩
      have hGoodN_card : GoodN.card ≤ if p = 2 then 4 else 2 := by
        by_cases hne : GoodN.Nonempty
        · rcases hne with ⟨w₀, hw₀⟩
          have hw₀_eq := (Finset.mem_filter.mp hw₀).2
          have hA_unit : IsUnit (A : ZMod (p ^ n)) := by
            have hcop_A : Nat.Coprime A.natAbs (p ^ n) := by
              have hnot : ¬ p ∣ A.natAbs := by
                intro hd
                exact hpA (Int.natCast_dvd.mpr hd)
              exact (hp.coprime_iff_not_dvd.mpr hnot).symm.pow_right n
            have h1 : IsUnit ((A.natAbs : ℤ) : ZMod (p ^ n)) := by
              rw [Int.cast_natCast]
              exact (ZMod.isUnit_iff_coprime A.natAbs (p ^ n)).mpr hcop_A
            rcases Int.natAbs_eq A with hApos | hAneg
            · rw [hApos]; exact h1
            · rw [hAneg, Int.cast_neg]; exact h1.neg
          let Sq1 := Finset.univ.filter (fun z : (ZMod (p ^ n))ˣ => z ^ 2 = 1)
          have hsub_N : GoodN.image (fun w => w * w₀⁻¹) ⊆ Sq1 := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
            have hw_eq := (Finset.mem_filter.mp hw).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hsq_eq : (w : ZMod (p ^ n)) ^ 2 = (w₀ : ZMod (p ^ n)) ^ 2 :=
              hA_unit.mul_left_cancel (hw_eq.trans hw₀_eq.symm)
            apply Units.ext
            simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_one]
            calc
              ((w : ZMod (p ^ n)) * ((w₀⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) ^ 2
                  = (w : ZMod (p ^ n)) ^ 2 * (((w₀⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) ^ 2 := by ring
              _ = (w₀ : ZMod (p ^ n)) ^ 2 * (((w₀⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) ^ 2 := by rw [hsq_eq]
              _ = ((w₀ : ZMod (p ^ n)) * ((w₀⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) ^ 2 := by ring
              _ = 1 := by simp
          calc
            GoodN.card = (GoodN.image (fun w => w * w₀⁻¹)).card :=
              (Finset.card_image_of_injective _ (mul_left_injective w₀⁻¹)).symm
            _ ≤ Sq1.card := Finset.card_le_card hsub_N
            _ ≤ if p = 2 then 4 else 2 := card_sq_eq_one_units_prime_pow p n hp hn1
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      have hfiber_card : ∀ w : (ZMod (p ^ n))ˣ,
          (GoodU.filter (fun u => proj u = w)).card ≤ p ^ (m - n) := by
        intro w
        let F := GoodU.filter (fun u => proj u = w)
        have hinj_q : Set.InjOn (fun u : (ZMod (p ^ m))ˣ => (u : ZMod (p ^ m)).val / p ^ n) (F : Set _) := by
          intro u₁ hu₁ u₂ hu₂ hq
          dsimp only at hq
          have hw1 : proj u₁ = w := (Finset.mem_filter.mp hu₁).2
          have hw2 : proj u₂ = w := (Finset.mem_filter.mp hu₂).2
          have hmod_eq : (u₁ : ZMod (p ^ m)).val % p ^ n = (u₂ : ZMod (p ^ m)).val % p ^ n := by
            have h1 : ((proj u₁ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)).val = (u₁ : ZMod (p ^ m)).val % p ^ n := by
              change (((u₁ : ZMod (p ^ m)).val : ℕ) : ZMod (p ^ n)).val = _
              rw [ZMod.val_natCast]
            have h2 : ((proj u₂ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)).val = (u₂ : ZMod (p ^ m)).val % p ^ n := by
              change (((u₂ : ZMod (p ^ m)).val : ℕ) : ZMod (p ^ n)).val = _
              rw [ZMod.val_natCast]
            rw [← h1, ← h2, hw1, hw2]
          have hval_eq : (u₁ : ZMod (p ^ m)).val = (u₂ : ZMod (p ^ m)).val := by
            rw [← Nat.div_add_mod (u₁ : ZMod (p ^ m)).val (p ^ n),
                ← Nat.div_add_mod (u₂ : ZMod (p ^ m)).val (p ^ n), hq, hmod_eq]
          exact Units.ext (ZMod.val_injective (p ^ m) hval_eq)
        have hsub_rng : F.image (fun u : (ZMod (p ^ m))ˣ => (u : ZMod (p ^ m)).val / p ^ n) ⊆
            Finset.range (p ^ (m - n)) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨u, _, rfl⟩
          rw [Finset.mem_range]
          have hlt : (u : ZMod (p ^ m)).val < p ^ m := ZMod.val_lt _
          have hpm_eq : p ^ n * p ^ (m - n) = p ^ m := by rw [← pow_add, Nat.add_sub_of_le hnm]
          exact (Nat.div_lt_iff_lt_mul (pow_pos hp.pos n)).mpr (by rw [mul_comm, hpm_eq]; exact hlt)
        calc
          F.card = (F.image (fun u : (ZMod (p ^ m))ˣ => (u : ZMod (p ^ m)).val / p ^ n)).card :=
            (Finset.card_image_of_injOn hinj_q).symm
          _ ≤ (Finset.range (p ^ (m - n))).card := Finset.card_le_card hsub_rng
          _ = p ^ (m - n) := Finset.card_range _
      calc
        GoodU.card = ∑ w ∈ GoodN, (GoodU.filter (fun u => proj u = w)).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext u
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun hu => ⟨proj u, hproj_maps u hu, hu, rfl⟩, fun ⟨_, _, hu, _⟩ => hu⟩
          · intro w₁ _ w₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
        _ ≤ ∑ _w ∈ GoodN, p ^ (m - n) := Finset.sum_le_sum (fun w _ => hfiber_card w)
        _ = GoodN.card * p ^ (m - n) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (if p = 2 then 4 else 2) * p ^ (m - n) := Nat.mul_le_mul_right _ hGoodN_card
  -- Combine: `p^n * C_p * p^(m - n) = C_p * p^m ≤ C_p * (p^k)^{3/4}` since `m ≤ 3k/4` for `k ≥ 2`.
  have hpow_le : ((p ^ m : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := le_trans zero_le_one hp_ge1
    have hlhs : ((p ^ m : ℕ) : ℝ) = (p : ℝ) ^ (m : ℝ) := by
      rw [Nat.cast_pow, Real.rpow_natCast]
    have hrhs : ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = (p : ℝ) ^ ((k : ℝ) * (3 / 4)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_nn]
    rw [hlhs, hrhs]
    refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
    have h4m : 4 * m ≤ 3 * k := by omega
    have h4m_r : (4 : ℝ) * (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast h4m
    linarith
  have hGoodU_r : (GoodU.card : ℝ) ≤ (if p = 2 then (4 : ℝ) else 2) * ((p ^ (m - n) : ℕ) : ℝ) := by
    have h1 : (GoodU.card : ℝ) ≤ (((if p = 2 then 4 else 2) * p ^ (m - n) : ℕ) : ℝ) := by
      exact_mod_cast hGoodU_card
    split_ifs at h1 ⊢ <;> simpa [Nat.cast_mul] using h1
  have hpn_pmn : ((p ^ n : ℕ) : ℝ) * ((p ^ (m - n) : ℕ) : ℝ) = ((p ^ m : ℕ) : ℝ) := by
    have : p ^ n * p ^ (m - n) = p ^ m := by rw [← pow_add, Nat.add_sub_of_le hnm]
    exact_mod_cast this
  have hCp_nn : (0 : ℝ) ≤ if p = 2 then (4 : ℝ) else 2 := by split_ifs <;> norm_num
  calc
    ‖kloosterman (p ^ k) A B‖ ≤ ((p ^ n : ℕ) : ℝ) * (GoodU.card : ℝ) := hnorm_le
    _ ≤ ((p ^ n : ℕ) : ℝ) * ((if p = 2 then (4 : ℝ) else 2) * ((p ^ (m - n) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hGoodU_r (by positivity)
    _ = (if p = 2 then (4 : ℝ) else 2) * (((p ^ n : ℕ) : ℝ) * ((p ^ (m - n) : ℕ) : ℝ)) := by ring
    _ = (if p = 2 then (4 : ℝ) else 2) * ((p ^ m : ℕ) : ℝ) := by rw [hpn_pmn]
    _ ≤ (if p = 2 then (4 : ℝ) else 2) * ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hpow_le hCp_nn

/-!
## Section 4: Common-Factor Pullout for Arbitrary Prime Powers `t = p^k`
-/

/-- Exact factor pullout for `K_{p^k}(p^r A', p^r B') = p^r * K_{p^{k - r}}(A', B')` when `r < k`. -/
lemma kloosterman_prime_pow_pullout (p k r : ℕ) (hp : Nat.Prime p) (hrk : r < k) (A' B' : ℤ) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    haveI : NeZero (p ^ (k - r)) := ⟨pow_ne_zero (k - r) hp.ne_zero⟩
    kloosterman (p ^ k) ((p ^ r : ℕ) * A') ((p ^ r : ℕ) * B') =
      ((p ^ r : ℕ) : ℂ) * kloosterman (p ^ (k - r)) A' B' := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  haveI : NeZero (p ^ (k - r)) := ⟨pow_ne_zero (k - r) hp.ne_zero⟩
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  set m : ℕ := k - r
  have hm1 : 1 ≤ m := by omega
  have hmr : m + r = k := by omega
  have hpk_eq : p ^ m * p ^ r = p ^ k := by rw [← pow_add, hmr]
  have hcop_lift : ∀ (u : (ZMod (p ^ m))ˣ) (v : ZMod (p ^ r)),
      Nat.Coprime ((u : ZMod (p ^ m)).val + p ^ m * v.val) (p ^ k) := by
    intro u v
    have hu_cop : Nat.Coprime (u : ZMod (p ^ m)).val (p ^ m) :=
      (ZMod.isUnit_iff_coprime _ _).mp (by simp)
    have hnotdvd : ¬ p ∣ (u : ZMod (p ^ m)).val := by
      intro hd
      have hd_m : p ∣ p ^ m := dvd_pow_self p (by omega)
      have := Nat.dvd_gcd hd hd_m
      rw [hu_cop.gcd_eq_one] at this
      exact hp.not_dvd_one this
    have hnotdvd_sum : ¬ p ∣ ((u : ZMod (p ^ m)).val + p ^ m * v.val) := by
      intro hd
      have hd_m : p ∣ p ^ m * v.val := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
      exact hnotdvd ((Nat.dvd_add_left hd_m).mp hd)
    exact (hp.coprime_iff_not_dvd.mpr hnotdvd_sum).symm.pow_right k
  let φ : (ZMod (p ^ m))ˣ × ZMod (p ^ r) → (ZMod (p ^ k))ˣ := fun uv =>
    ZMod.unitOfCoprime ((uv.1 : ZMod (p ^ m)).val + p ^ m * uv.2.val) (hcop_lift uv.1 uv.2)
  have hφ_val : ∀ uv : (ZMod (p ^ m))ˣ × ZMod (p ^ r),
      ((φ uv : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val =
        (uv.1 : ZMod (p ^ m)).val + p ^ m * uv.2.val := by
    intro uv
    have hlt : (uv.1 : ZMod (p ^ m)).val + p ^ m * uv.2.val < p ^ k := by
      have hu_lt : (uv.1 : ZMod (p ^ m)).val < p ^ m := ZMod.val_lt _
      have hv_lt : uv.2.val < p ^ r := ZMod.val_lt _
      have hv_le : uv.2.val + 1 ≤ p ^ r := hv_lt
      calc
        (uv.1 : ZMod (p ^ m)).val + p ^ m * uv.2.val
            < p ^ m + p ^ m * uv.2.val := Nat.add_lt_add_right hu_lt _
        _ = p ^ m * (uv.2.val + 1) := by ring
        _ ≤ p ^ m * p ^ r := Nat.mul_le_mul_left _ hv_le
        _ = p ^ k := hpk_eq
    change (((uv.1 : ZMod (p ^ m)).val + p ^ m * uv.2.val : ℕ) : ZMod (p ^ k)).val = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hφ_inj : Function.Injective φ := by
    intro uv₁ uv₂ h
    have hval := congrArg (fun y : (ZMod (p ^ k))ˣ => (y : ZMod (p ^ k)).val) h
    dsimp only at hval
    rw [hφ_val, hφ_val] at hval
    have hu1_lt : (uv₁.1 : ZMod (p ^ m)).val < p ^ m := ZMod.val_lt _
    have hu2_lt : (uv₂.1 : ZMod (p ^ m)).val < p ^ m := ZMod.val_lt _
    have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
    have hmod := congrArg (fun x => x % p ^ m) hval
    dsimp only at hmod
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hu1_lt, Nat.mod_eq_of_lt hu2_lt] at hmod
    have hdiv := congrArg (fun x => x / p ^ m) hval
    dsimp only at hdiv
    rw [Nat.add_mul_div_left _ _ hpm_pos, Nat.add_mul_div_left _ _ hpm_pos,
      Nat.div_eq_of_lt hu1_lt, Nat.div_eq_of_lt hu2_lt, zero_add, zero_add] at hdiv
    refine Prod.ext (Units.ext ?_) ?_
    · exact ZMod.val_injective (p ^ m) hmod
    · exact ZMod.val_injective (p ^ r) hdiv
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient, ZMod.card,
      Nat.totient_prime_pow hp hm1, Nat.totient_prime_pow hp (by omega : 0 < k)]
    have hpow : p ^ (m - 1) * p ^ r = p ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      p ^ (m - 1) * (p - 1) * p ^ r = (p ^ (m - 1) * p ^ r) * (p - 1) := by ring
      _ = p ^ (k - 1) * (p - 1) := by rw [hpow]
  unfold kloosterman kloostermanZMod
  rw [← (Equiv.ofBijective φ hφ_bij).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have hterm : ∀ v : ZMod (p ^ r),
      eMod (p ^ k) ((((p ^ r : ℕ) * A' : ℤ) : ZMod (p ^ k)) * ((φ (u, v) : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) +
        (((p ^ r : ℕ) * B' : ℤ) : ZMod (p ^ k)) * (((φ (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) =
      eMod (p ^ m) ((A' : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
        (B' : ZMod (p ^ m)) * ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) := by
    intro v
    set y : (ZMod (p ^ k))ˣ := φ (u, v)
    have hy_mod : ((y : ZMod (p ^ k)).val : ZMod (p ^ m)) = (u : ZMod (p ^ m)) := by
      rw [hφ_val]
      have hpm0 : ((p ^ m : ℕ) : ZMod (p ^ m)) = 0 := ZMod.natCast_self (p ^ m)
      push_cast
      rw [← Nat.cast_pow, hpm0, zero_mul, add_zero, ZMod.natCast_zmod_val]
    have hyinv_mod : (((y⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val : ZMod (p ^ m)) =
        ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) := by
      have hmul_k : (y : ZMod (p ^ k)) * ((y⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 := by simp
      have hdvd_k : ((p ^ k : ℕ) : ℤ) ∣ (((y : ZMod (p ^ k)).val : ℤ) *
          (((y⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val : ℤ) - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        exact sub_eq_zero.mpr hmul_k
      have hdvd_m : ((p ^ m : ℕ) : ℤ) ∣ (((y : ZMod (p ^ k)).val : ℤ) *
          (((y⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val : ℤ) - 1) :=
        dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (by omega : m ≤ k)) hdvd_k
      have hmul_m : (u : ZMod (p ^ m)) *
          ((((y⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val : ZMod (p ^ m))) = 1 := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m)).mpr hdvd_m
        push_cast at h0
        rw [hy_mod] at h0
        exact sub_eq_zero.mp h0
      have hleft := congrArg (fun x => ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * x) hmul_m
      simpa [mul_assoc, ← Units.val_mul] using hleft
    have hlhs_eq :
        ((((p ^ r : ℕ) * A' : ℤ) : ZMod (p ^ k)) * (y : ZMod (p ^ k)) +
          (((p ^ r : ℕ) * B' : ℤ) : ZMod (p ^ k)) * ((y⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) =
        ((((p ^ r : ℕ) : ℤ) * (A' * ((y : ZMod (p ^ k)).val : ℤ) +
          B' * (((y⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val : ℤ)) : ℤ) : ZMod (p ^ k)) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    have hrhs_eq :
        ((A' : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
          (B' : ZMod (p ^ m)) * ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) =
        ((A' * ((y : ZMod (p ^ k)).val : ℤ) +
          B' * (((y⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)).val : ℤ) : ℤ) : ZMod (p ^ m)) := by
      push_cast
      rw [hy_mod, hyinv_mod]
    rw [hlhs_eq, hrhs_eq, eMod_intCast, eMod_intCast]
    congr 1
    have hpr_ne : (p : ℝ) ^ r ≠ 0 := by exact_mod_cast pow_ne_zero r hp.ne_zero
    have hpk_r : ((p ^ k : ℕ) : ℝ) = ((p ^ m : ℕ) : ℝ) * ((p ^ r : ℕ) : ℝ) := by
      exact_mod_cast hpk_eq.symm
    rw [hpk_r]
    push_cast
    field_simp [hpr_ne]
  have hsum_v :
      ∑ v : ZMod (p ^ r),
          eMod (p ^ k) ((((p ^ r : ℕ) * A' : ℤ) : ZMod (p ^ k)) *
              (((Equiv.ofBijective φ hφ_bij) (u, v) : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) +
            (((p ^ r : ℕ) * B' : ℤ) : ZMod (p ^ k)) *
              ((((Equiv.ofBijective φ hφ_bij) (u, v))⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k))) =
        ∑ _v : ZMod (p ^ r),
          eMod (p ^ m) ((A' : ZMod (p ^ m)) * (u : ZMod (p ^ m)) +
            (B' : ZMod (p ^ m)) * ((u⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) :=
    Finset.sum_congr rfl (fun v _ => hterm v)
  rw [hsum_v, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

lemma kloosterman_congr_mod {t₁ t₂ : ℕ} [NeZero t₁] [NeZero t₂] (h : t₁ = t₂) (A B : ℤ) :
    kloosterman t₁ A B = kloosterman t₂ A B := by
  subst h
  rfl

/-- Complete `3/4`-exponent bound for every prime power `t = p^k` (`k ≥ 1`, including `p = 2`)
and ALL integers `A, B`, retaining `gcd(A, B, p^k)^{1/4}`:
`‖K_{p^k}(A, B)‖ ≤ (if p = 2 then 4 else 2) * (p^k)^{3/4} * gcd(A, B, p^k)^{1/4}`. -/
theorem kloosterman_prime_pow_bound (p k : ℕ) (hp : Nat.Prime p) (A B : ℤ) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ‖kloosterman (p ^ k) A B‖ ≤
      (if p = 2 then (4 : ℝ) else 2) *
        ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
        ((Nat.gcd (Int.gcd A B) (p ^ k) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  set d : ℕ := Nat.gcd (Int.gcd A B) (p ^ k)
  have hd_dvd : d ∣ p ^ k := Nat.gcd_dvd_right _ _
  obtain ⟨r, hrk, hdr⟩ := (Nat.dvd_prime_pow hp).mp hd_dvd
  have hCp_ge1 : (1 : ℝ) ≤ if p = 2 then (4 : ℝ) else 2 := by split_ifs <;> norm_num
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos k
  by_cases hr_eq : r = k
  · -- Full divisibility `p^k ∣ gcd(A, B)`: trivial bound `φ(p^k) ≤ p^k = (p^k)^{3/4} * (p^k)^{1/4}`.
    have hd_eq : d = p ^ k := by rw [hdr, hr_eq]
    have hsplit : ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4) =
        ((p ^ k : ℕ) : ℝ) := by
      rw [← Real.rpow_add hpk_pos]
      norm_num
    calc
      ‖kloosterman (p ^ k) A B‖ ≤ (Nat.totient (p ^ k) : ℝ) := norm_kloostermanZMod_le_totient _ _ _
      _ ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.totient_le (p ^ k)
      _ = 1 * (((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
            rw [hsplit, one_mul]
      _ ≤ (if p = 2 then (4 : ℝ) else 2) *
            (((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((d : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
            rw [hd_eq]
            exact mul_le_mul_of_nonneg_right hCp_ge1 (by positivity)
      _ = (if p = 2 then (4 : ℝ) else 2) *
            ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((d : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by ring
  · -- Strict `r < k`: pull out `p^r` and apply primitive bound at `p^(k - r)`.
    have hr_lt : r < k := lt_of_le_of_ne hrk hr_eq
    have hd_dvd_AB : d ∣ Int.gcd A B := Nat.gcd_dvd_left _ _
    have hpr_dvd_A : ((p ^ r : ℕ) : ℤ) ∣ A := by
      rw [← hdr]
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hd_dvd_AB) (Int.gcd_dvd_left A B)
    have hpr_dvd_B : ((p ^ r : ℕ) : ℤ) ∣ B := by
      rw [← hdr]
      exact dvd_trans (Int.natCast_dvd_natCast.mpr hd_dvd_AB) (Int.gcd_dvd_right A B)
    rcases hpr_dvd_A with ⟨A', hA'⟩
    rcases hpr_dvd_B with ⟨B', hB'⟩
    have hprim : ¬ ((p : ℤ) ∣ A' ∧ (p : ℤ) ∣ B') := by
      rintro ⟨h1, h2⟩
      have hpr1_A : ((p ^ (r + 1) : ℕ) : ℤ) ∣ A := by
        rcases h1 with ⟨a1, rfl⟩
        refine ⟨a1, ?_⟩
        rw [hA', pow_succ]
        push_cast; ring
      have hpr1_B : ((p ^ (r + 1) : ℕ) : ℤ) ∣ B := by
        rcases h2 with ⟨b1, rfl⟩
        refine ⟨b1, ?_⟩
        rw [hB', pow_succ]
        push_cast; ring
      have hpr1_gcd : p ^ (r + 1) ∣ Int.gcd A B := Int.dvd_gcd hpr1_A hpr1_B
      have hpr1_pk : p ^ (r + 1) ∣ p ^ k := Nat.pow_dvd_pow p hr_lt
      have hpr1_d : p ^ (r + 1) ∣ d := Nat.dvd_gcd hpr1_gcd hpr1_pk
      rw [hdr] at hpr1_d
      have hle := Nat.le_of_dvd (pow_pos hp.pos r) hpr1_d
      have hlt : p ^ r < p ^ (r + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)
      omega
    haveI : NeZero (p ^ (k - r)) := ⟨pow_ne_zero (k - r) hp.ne_zero⟩
    have hpull := kloosterman_prime_pow_pullout p k r hp hr_lt A' B'
    rw [← hA', ← hB'] at hpull
    have hprim_bound :
        ‖kloosterman (p ^ (k - r)) A' B'‖ ≤
          (if p = 2 then (4 : ℝ) else 2) * ((p ^ (k - r) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
      by_cases hkr1 : k - r = 1
      · haveI : Fact (Nat.Prime p) := ⟨hp⟩
        have hEq : p ^ (k - r) = p := by rw [hkr1, pow_one]
        have hnorm_eq : ‖kloosterman (p ^ (k - r)) A' B'‖ = ‖kloosterman p A' B'‖ := by
          rw [kloosterman_congr_mod hEq]
        rw [hnorm_eq, hEq]
        have h3_le : (3 : ℝ) ^ ((1 : ℝ) / 4) ≤ if p = 2 then (4 : ℝ) else 2 := by
          have h34 : (3 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
            refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) ?_
            rw [← Real.rpow_natCast ((3 : ℝ) ^ ((1 : ℝ) / 4)), ← Real.rpow_mul (by norm_num)]
            norm_num
          split_ifs <;> linarith
        exact le_trans (kloosterman_prime_bound p A' B' hprim)
          (mul_le_mul_of_nonneg_right h3_le (by positivity))
      · exact kloosterman_prime_pow_prim_bound p (k - r) hp (by omega) A' B' hprim
    have hexp_ident :
        ((p ^ r : ℕ) : ℝ) * ((p ^ (k - r) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) =
          ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((d : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [hdr]
      have hpr_pos : (0 : ℝ) < ((p ^ r : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos r
      have hpk_mul : ((p ^ k : ℕ) : ℝ) = ((p ^ r : ℕ) : ℝ) * ((p ^ (k - r) : ℕ) : ℝ) := by
        have : p ^ k = p ^ r * p ^ (k - r) := by rw [← pow_add, Nat.add_sub_of_le hrk]
        exact_mod_cast this
      rw [hpk_mul, Real.mul_rpow (by positivity) (by positivity)]
      have hpr_split : ((p ^ r : ℕ) : ℝ) =
          ((p ^ r : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ r : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hpr_pos]
        norm_num
      conv_lhs => rw [hpr_split]
      ring
    calc
      ‖kloosterman (p ^ k) A B‖
          = ‖((p ^ r : ℕ) : ℂ) * kloosterman (p ^ (k - r)) A' B'‖ := by rw [hpull]
      _ = ((p ^ r : ℕ) : ℝ) * ‖kloosterman (p ^ (k - r)) A' B'‖ := by
            rw [norm_mul, Complex.norm_natCast]
      _ ≤ ((p ^ r : ℕ) : ℝ) *
            ((if p = 2 then (4 : ℝ) else 2) * ((p ^ (k - r) : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hprim_bound (by positivity)
      _ = (if p = 2 then (4 : ℝ) else 2) *
            (((p ^ r : ℕ) : ℝ) * ((p ^ (k - r) : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by ring
      _ = (if p = 2 then (4 : ℝ) else 2) *
            ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((d : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [hexp_ident]; ring

/-!
## Section 5: Twisted Multiplicativity and Global 3/4-Exponent Bound for All Moduli `t ≥ 1`
-/

/-- Twisted multiplicativity (CRT factorization) of complete Kloosterman sums:
for coprime positive moduli `t₁, t₂`, there exist `u₁, u₂ : ℤ` with `u₁ * t₂ + u₂ * t₁ = 1`
such that `K_{t₁ t₂}(A, B) = K_{t₁}(A u₁, B u₁) * K_{t₂}(A u₂, B u₂)`. -/
theorem kloosterman_mul_coprime (t₁ t₂ : ℕ) [NeZero t₁] [NeZero t₂]
    (hcop : Nat.Coprime t₁ t₂) (A B : ℤ) :
    haveI : NeZero (t₁ * t₂) := ⟨mul_ne_zero (NeZero.ne t₁) (NeZero.ne t₂)⟩
    ∃ u₁ u₂ : ℤ,
      u₁ * (t₂ : ℤ) + u₂ * (t₁ : ℤ) = 1 ∧
      kloosterman (t₁ * t₂) A B =
        kloosterman t₁ (A * u₁) (B * u₁) * kloosterman t₂ (A * u₂) (B * u₂) := by
  haveI : NeZero (t₁ * t₂) := ⟨mul_ne_zero (NeZero.ne t₁) (NeZero.ne t₂)⟩
  let u₁ : ℤ := (t₁ : ℤ).gcdB (t₂ : ℤ)
  let u₂ : ℤ := (t₁ : ℤ).gcdA (t₂ : ℤ)
  have hbez : u₁ * (t₂ : ℤ) + u₂ * (t₁ : ℤ) = 1 := by
    have h := Int.gcd_eq_gcd_ab (t₁ : ℤ) (t₂ : ℤ)
    have hgcd : Int.gcd (t₁ : ℤ) (t₂ : ℤ) = 1 := by
      simpa [Int.gcd_natCast_natCast] using hcop.gcd_eq_one
    rw [hgcd, Nat.cast_one] at h
    dsimp only [u₁, u₂]
    linarith
  refine ⟨u₁, u₂, hbez, ?_⟩
  let eRing : ZMod (t₁ * t₂) ≃+* ZMod t₁ × ZMod t₂ := ZMod.chineseRemainder hcop
  let eUnits : (ZMod (t₁ * t₂))ˣ ≃* (ZMod t₁)ˣ × (ZMod t₂)ˣ :=
    (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.prodUnits
  unfold kloosterman kloostermanZMod
  rw [Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type (f := fun p : (ZMod t₁)ˣ × (ZMod t₂)ˣ =>
    eMod t₁ (((A * u₁ : ℤ) : ZMod t₁) * (p.1 : ZMod t₁) +
      ((B * u₁ : ℤ) : ZMod t₁) * ((p.1⁻¹ : (ZMod t₁)ˣ) : ZMod t₁)) *
    eMod t₂ (((A * u₂ : ℤ) : ZMod t₂) * (p.2 : ZMod t₂) +
      ((B * u₂ : ℤ) : ZMod t₂) * ((p.2⁻¹ : (ZMod t₂)ˣ) : ZMod t₂)))]
  refine Fintype.sum_equiv eUnits _ _ (fun y => ?_)
  set y₁ : (ZMod t₁)ˣ := (eUnits y).1
  set y₂ : (ZMod t₂)ˣ := (eUnits y).2
  -- Rewrite all three `eMod` terms via integer representatives of `y` and `y⁻¹`.
  let Y : ℤ := ((y : ZMod (t₁ * t₂)).val : ℤ)
  let Yinv : ℤ := (((y⁻¹ : (ZMod (t₁ * t₂))ˣ) : ZMod (t₁ * t₂)).val : ℤ)
  have hY1 : (Y : ZMod t₁) = (y₁ : ZMod t₁) := by
    have hval : (y : ZMod (t₁ * t₂)) = ((y : ZMod (t₁ * t₂)).val : ZMod (t₁ * t₂)) :=
      (ZMod.natCast_zmod_val _).symm
    have hmap := congrArg (fun x => (eRing x).1) hval
    dsimp only at hmap
    rw [map_natCast] at hmap
    simpa [Y, y₁, eUnits] using hmap.symm
  have hY2 : (Y : ZMod t₂) = (y₂ : ZMod t₂) := by
    have hval : (y : ZMod (t₁ * t₂)) = ((y : ZMod (t₁ * t₂)).val : ZMod (t₁ * t₂)) :=
      (ZMod.natCast_zmod_val _).symm
    have hmap := congrArg (fun x => (eRing x).2) hval
    dsimp only at hmap
    rw [map_natCast] at hmap
    simpa [Y, y₂, eUnits] using hmap.symm
  have hY1inv : (Yinv : ZMod t₁) = ((y₁⁻¹ : (ZMod t₁)ˣ) : ZMod t₁) := by
    have hval : ((y⁻¹ : (ZMod (t₁ * t₂))ˣ) : ZMod (t₁ * t₂)) =
        ((((y⁻¹ : (ZMod (t₁ * t₂))ˣ) : ZMod (t₁ * t₂)).val : ℕ) : ZMod (t₁ * t₂)) :=
      (ZMod.natCast_zmod_val _).symm
    have hmap := congrArg (fun x => (eRing x).1) hval
    dsimp only at hmap
    rw [map_natCast] at hmap
    have hinv1 : ((eUnits y⁻¹).1 : ZMod t₁) = ((y₁⁻¹ : (ZMod t₁)ˣ) : ZMod t₁) := by
      simp [y₁]
    rw [← hinv1]
    simpa [Yinv, eUnits] using hmap.symm
  have hY2inv : (Yinv : ZMod t₂) = ((y₂⁻¹ : (ZMod t₂)ˣ) : ZMod t₂) := by
    have hval : ((y⁻¹ : (ZMod (t₁ * t₂))ˣ) : ZMod (t₁ * t₂)) =
        ((((y⁻¹ : (ZMod (t₁ * t₂))ˣ) : ZMod (t₁ * t₂)).val : ℕ) : ZMod (t₁ * t₂)) :=
      (ZMod.natCast_zmod_val _).symm
    have hmap := congrArg (fun x => (eRing x).2) hval
    dsimp only at hmap
    rw [map_natCast] at hmap
    have hinv2 : ((eUnits y⁻¹).2 : ZMod t₂) = ((y₂⁻¹ : (ZMod t₂)ˣ) : ZMod t₂) := by
      simp [y₂]
    rw [← hinv2]
    simpa [Yinv, eUnits] using hmap.symm
  have hlhs :
      eMod (t₁ * t₂) ((A : ZMod (t₁ * t₂)) * (y : ZMod (t₁ * t₂)) +
        (B : ZMod (t₁ * t₂)) * ((y⁻¹ : (ZMod (t₁ * t₂))ˣ) : ZMod (t₁ * t₂))) =
      eC (((A * Y + B * Yinv : ℤ) : ℝ) / ((t₁ * t₂ : ℕ) : ℝ)) := by
    have hcast :
        (A : ZMod (t₁ * t₂)) * (y : ZMod (t₁ * t₂)) +
          (B : ZMod (t₁ * t₂)) * ((y⁻¹ : (ZMod (t₁ * t₂))ˣ) : ZMod (t₁ * t₂)) =
        ((A * Y + B * Yinv : ℤ) : ZMod (t₁ * t₂)) := by
      push_cast
      simp [Y, Yinv]
    rw [hcast, eMod_intCast]
  have hrhs1 :
      eMod t₁ (((A * u₁ : ℤ) : ZMod t₁) * (y₁ : ZMod t₁) +
        ((B * u₁ : ℤ) : ZMod t₁) * ((y₁⁻¹ : (ZMod t₁)ˣ) : ZMod t₁)) =
      eC (((u₁ * (A * Y + B * Yinv) : ℤ) : ℝ) / (t₁ : ℝ)) := by
    have hcast :
        ((A * u₁ : ℤ) : ZMod t₁) * (y₁ : ZMod t₁) +
          ((B * u₁ : ℤ) : ZMod t₁) * ((y₁⁻¹ : (ZMod t₁)ˣ) : ZMod t₁) =
        ((u₁ * (A * Y + B * Yinv) : ℤ) : ZMod t₁) := by
      rw [← hY1, ← hY1inv]
      push_cast
      ring
    rw [hcast, eMod_intCast]
  have hrhs2 :
      eMod t₂ (((A * u₂ : ℤ) : ZMod t₂) * (y₂ : ZMod t₂) +
        ((B * u₂ : ℤ) : ZMod t₂) * ((y₂⁻¹ : (ZMod t₂)ˣ) : ZMod t₂)) =
      eC (((u₂ * (A * Y + B * Yinv) : ℤ) : ℝ) / (t₂ : ℝ)) := by
    have hcast :
        ((A * u₂ : ℤ) : ZMod t₂) * (y₂ : ZMod t₂) +
          ((B * u₂ : ℤ) : ZMod t₂) * ((y₂⁻¹ : (ZMod t₂)ˣ) : ZMod t₂) =
        ((u₂ * (A * Y + B * Yinv) : ℤ) : ZMod t₂) := by
      rw [← hY2, ← hY2inv]
      push_cast
      ring
    rw [hcast, eMod_intCast]
  change eMod (t₁ * t₂) ((A : ZMod (t₁ * t₂)) * (y : ZMod (t₁ * t₂)) +
        (B : ZMod (t₁ * t₂)) * ((y⁻¹ : (ZMod (t₁ * t₂))ˣ) : ZMod (t₁ * t₂))) =
      eMod t₁ (((A * u₁ : ℤ) : ZMod t₁) * (y₁ : ZMod t₁) +
        ((B * u₁ : ℤ) : ZMod t₁) * ((y₁⁻¹ : (ZMod t₁)ˣ) : ZMod t₁)) *
      eMod t₂ (((A * u₂ : ℤ) : ZMod t₂) * (y₂ : ZMod t₂) +
        ((B * u₂ : ℤ) : ZMod t₂) * ((y₂⁻¹ : (ZMod t₂)ˣ) : ZMod t₂))
  rw [hlhs, hrhs1, hrhs2, ← eC_add]
  congr 1
  have ht1_ne : (t₁ : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne t₁)
  have ht2_ne : (t₂ : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne t₂)
  have hbez_r : (u₁ : ℝ) * (t₂ : ℝ) + (u₂ : ℝ) * (t₁ : ℝ) = 1 := by exact_mod_cast hbez
  push_cast
  field_simp [ht1_ne, ht2_ne]
  linear_combination ((A : ℝ) * (Y : ℝ) + (B : ℝ) * (Yinv : ℝ)) * hbez_r.symm

/-- `2 ^ ω(t) ≤ τ(t)` for every positive integer `t ≥ 1`. -/
lemma two_pow_primeFactors_le_divisors (t : ℕ) (ht : t ≠ 0) :
    2 ^ t.primeFactors.card ≤ t.divisors.card := by
  have hsub : t.primeFactors.powerset.image (fun S => ∏ p ∈ S, p) ⊆ t.divisors := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨S, hS, rfl⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, ht⟩
    rw [Finset.mem_powerset] at hS
    have hprod_sqf : ∀ U : Finset ℕ, U ⊆ t.primeFactors → (∏ p ∈ U, p) ∣ t := by
      intro U
      induction U using Finset.induction_on with
      | empty => intro _; simp
      | @insert q U hq ih =>
        intro hU
        rw [Finset.prod_insert hq]
        have hq_mem : q ∈ t.primeFactors := hU (Finset.mem_insert_self q U)
        have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
        have hq_dvd : q ∣ t := Nat.dvd_of_mem_primeFactors hq_mem
        have hU_sub : U ⊆ t.primeFactors := fun x hx => hU (Finset.mem_insert_of_mem hx)
        have hU_dvd : (∏ p ∈ U, p) ∣ t := ih hU_sub
        have hcop : Nat.Coprime q (∏ p ∈ U, p) := by
          refine Nat.Coprime.prod_right (fun p hp => ?_)
          have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (hU_sub hp)
          have hne : q ≠ p := fun heq => hq (heq ▸ hp)
          exact (Nat.coprime_primes hq_prime hp_prime).mpr hne
        exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd hU_dvd
    exact hprod_sqf S hS
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (t.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ hprod
    dsimp only at hprod
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    ext p
    constructor
    · intro hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (hS₁ hp)
      have hp_dvd : p ∣ ∏ q ∈ S₂, q := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hqS₂, hpq⟩ := hp_prime.prime.exists_mem_finset_dvd hp_dvd
      have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors (hS₂ hqS₂)
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      rwa [heq]
    · intro hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (hS₂ hp)
      have hp_dvd : p ∣ ∏ q ∈ S₁, q := by
        rw [hprod]
        exact Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hqS₁, hpq⟩ := hp_prime.prime.exists_mem_finset_dvd hp_dvd
      have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors (hS₁ hqS₁)
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      rwa [heq]
  calc
    2 ^ t.primeFactors.card = t.primeFactors.powerset.card := (Finset.card_powerset _).symm
    _ = (t.primeFactors.powerset.image (fun S => ∏ p ∈ S, p)).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ t.divisors.card := Finset.card_le_card hsub

/-- Sharp elementary `3/4`-exponent Kloosterman bound for EVERY positive modulus `t ≥ 1`
(including arbitrary prime powers and powers of `2`) and ALL `A, B : ℤ`:
`‖K_t(A, B)‖ ≤ (if 2 ∣ t then 2 else 1) * 2^{ω(t)} * t^{3/4} * gcd(A, B, t)^{1/4}`. -/
theorem kloosterman_three_fourths_omega_bound :
    ∀ t : ℕ, (ht : t ≠ 0) → ∀ A B : ℤ,
      haveI : NeZero t := ⟨ht⟩
      ‖kloosterman t A B‖ ≤
        (if 2 ∣ t then (2 : ℝ) else 1) * (2 : ℝ) ^ t.primeFactors.card *
          (t : ℝ) ^ ((3 : ℝ) / 4) * ((Nat.gcd (Int.gcd A B) t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht A B
    haveI : NeZero t := ⟨ht⟩
    by_cases ht1 : t = 1
    · subst ht1
      have h1 : ‖kloosterman 1 A B‖ ≤ 1 := by
        simpa using norm_kloostermanZMod_le_totient 1 (A : ZMod 1) (B : ZMod 1)
      simpa using h1
    · have ht_ge2 : 2 ≤ t := by omega
      let p : ℕ := t.minFac
      have hp : Nat.Prime p := Nat.minFac_prime ht1
      have hp_dvd : p ∣ t := Nat.minFac_dvd t
      let k : ℕ := t.factorization p
      have hk1 : 1 ≤ k := by
        have hne : k ≠ 0 := by
          dsimp only [k]
          rw [Finsupp.mem_support_iff.symm, Nat.support_factorization]
          exact Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, ht⟩
        omega
      let t₁ : ℕ := p ^ k
      let t₂ : ℕ := t / t₁
      have ht₁_dvd : t₁ ∣ t := Nat.ordProj_dvd t p
      have ht_eq : t₁ * t₂ = t := Nat.mul_div_cancel' ht₁_dvd
      have ht₁_ne : t₁ ≠ 0 := pow_ne_zero k hp.ne_zero
      have ht₂_ne : t₂ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at ht_eq
        exact ht ht_eq.symm
      haveI : NeZero t₁ := ⟨ht₁_ne⟩
      haveI : NeZero t₂ := ⟨ht₂_ne⟩
      have hnot_p_t₂ : ¬ p ∣ t₂ := Nat.not_dvd_ordCompl hp ht
      have hcop : Nat.Coprime t₁ t₂ :=
        (hp.coprime_iff_not_dvd.mpr hnot_p_t₂).pow_left k
      have ht₁_ge2 : 2 ≤ t₁ := by
        calc
          2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk1
      have ht₂_lt : t₂ < t := by
        have ht₂_pos : 0 < t₂ := Nat.pos_of_ne_zero ht₂_ne
        nlinarith
      -- Apply CRT twisted multiplicativity to `t = t₁ * t₂`.
      obtain ⟨u₁, u₂, hbez, hfact⟩ := kloosterman_mul_coprime t₁ t₂ hcop A B
      have hfact' : kloosterman t A B =
          kloosterman t₁ (A * u₁) (B * u₁) * kloosterman t₂ (A * u₂) (B * u₂) := by
        convert hfact using 2
        exact ht_eq.symm
      -- Show `gcd(A u₁, B u₁, t₁) = gcd(A, B, t₁)` and `gcd(A u₂, B u₂, t₂) = gcd(A, B, t₂)`.
      have hgcd_u1 : Nat.gcd (Int.gcd (A * u₁) (B * u₁)) t₁ = Nat.gcd (Int.gcd A B) t₁ := by
        have hcop_u1 : Nat.Coprime u₁.natAbs t₁ := by
          have h1 : IsCoprime u₁ (t₁ : ℤ) := ⟨(t₂ : ℤ), u₂, by linarith⟩
          have h2 : Int.gcd u₁ (t₁ : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp h1
          simpa [Int.gcd] using h2
        rw [Int.gcd_mul_right]
        exact hcop_u1.gcd_mul_right_cancel (Int.gcd A B)
      have hgcd_u2 : Nat.gcd (Int.gcd (A * u₂) (B * u₂)) t₂ = Nat.gcd (Int.gcd A B) t₂ := by
        have hcop_u2 : Nat.Coprime u₂.natAbs t₂ := by
          have h1 : IsCoprime u₂ (t₂ : ℤ) := ⟨(t₁ : ℤ), u₁, by linarith⟩
          have h2 : Int.gcd u₂ (t₂ : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp h1
          simpa [Int.gcd] using h2
        rw [Int.gcd_mul_right]
        exact hcop_u2.gcd_mul_right_cancel (Int.gcd A B)
      have hgcd_mul : Nat.gcd (Int.gcd A B) t =
          Nat.gcd (Int.gcd A B) t₁ * Nat.gcd (Int.gcd A B) t₂ := by
        rw [← ht_eq]
        exact Nat.Coprime.gcd_mul _ hcop
      -- Prime-factor cardinality: `ω(t) = ω(t₂) + 1`.
      have hpf : t.primeFactors.card = t₂.primeFactors.card + 1 := by
        have hpf_eq : t.primeFactors = insert p t₂.primeFactors := by
          ext q
          simp only [Nat.mem_primeFactors, Finset.mem_insert]
          constructor
          · rintro ⟨hq, hqdvd, _⟩
            rw [← ht_eq] at hqdvd
            rcases hq.dvd_mul.mp hqdvd with h1 | h2
            · left
              exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)
            · right
              exact ⟨hq, h2, ht₂_ne⟩
          · rintro (rfl | ⟨hq, hqdvd, _⟩)
            · exact ⟨hp, hp_dvd, ht⟩
            · exact ⟨hq, dvd_trans hqdvd (by rw [← ht_eq]; exact dvd_mul_left t₂ t₁), ht⟩
        have hp_not_mem : p ∉ t₂.primeFactors := fun h =>
          hnot_p_t₂ (Nat.dvd_of_mem_primeFactors h)
        rw [hpf_eq, Finset.card_insert_of_notMem hp_not_mem]
      -- Constant matching `(if p = 2 then 4 else 2) * (if 2 ∣ t₂ then 2 else 1) = (if 2 ∣ t then 2 else 1) * 2`.
      have hconst_eq :
          (if p = 2 then (4 : ℝ) else 2) * ((if 2 ∣ t₂ then (2 : ℝ) else 1) * (2 : ℝ) ^ t₂.primeFactors.card) =
            (if 2 ∣ t then (2 : ℝ) else 1) * (2 : ℝ) ^ t.primeFactors.card := by
        rw [hpf, pow_succ]
        by_cases hp2 : p = 2
        · have h2t : 2 ∣ t := hp2 ▸ hp_dvd
          have hnot2t₂ : ¬ 2 ∣ t₂ := hp2 ▸ hnot_p_t₂
          rw [if_pos hp2, if_neg hnot2t₂, if_pos h2t]
          ring
        · have hnot2t : ¬ 2 ∣ t := by
            intro h2
            have hle := Nat.minFac_le_of_dvd (by norm_num) h2
            have hge := hp.two_le
            change p ≤ 2 at hle
            omega
          have hnot2t₂ : ¬ 2 ∣ t₂ := fun h2 =>
            hnot2t (dvd_trans h2 (by rw [← ht_eq]; exact dvd_mul_left t₂ t₁))
          rw [if_neg hp2, if_neg hnot2t₂, if_neg hnot2t]
          ring
      have h1 := kloosterman_prime_pow_bound p k hp (A * u₁) (B * u₁)
      rw [hgcd_u1] at h1
      have h2 := ih t₂ ht₂_lt ht₂_ne (A * u₂) (B * u₂)
      rw [hgcd_u2] at h2
      have ht_rpow : ((t : ℕ) : ℝ) ^ ((3 : ℝ) / 4) =
          ((t₁ : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((t₂ : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
        have : (t : ℝ) = (t₁ : ℝ) * (t₂ : ℝ) := by exact_mod_cast ht_eq.symm
        rw [this, Real.mul_rpow (by positivity) (by positivity)]
      have hgcd_rpow : ((Nat.gcd (Int.gcd A B) t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) =
          ((Nat.gcd (Int.gcd A B) t₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
            ((Nat.gcd (Int.gcd A B) t₂ : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
        have : (Nat.gcd (Int.gcd A B) t : ℝ) =
            (Nat.gcd (Int.gcd A B) t₁ : ℝ) * (Nat.gcd (Int.gcd A B) t₂ : ℝ) := by
          exact_mod_cast hgcd_mul
        rw [this, Real.mul_rpow (by positivity) (by positivity)]
      calc
        ‖kloosterman t A B‖
            = ‖kloosterman t₁ (A * u₁) (B * u₁)‖ * ‖kloosterman t₂ (A * u₂) (B * u₂)‖ := by
              rw [hfact', norm_mul]
        _ ≤ ((if p = 2 then (4 : ℝ) else 2) * ((t₁ : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
              ((Nat.gcd (Int.gcd A B) t₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) *
            ((if 2 ∣ t₂ then (2 : ℝ) else 1) * (2 : ℝ) ^ t₂.primeFactors.card *
              ((t₂ : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
              ((Nat.gcd (Int.gcd A B) t₂ : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = ((if p = 2 then (4 : ℝ) else 2) *
              ((if 2 ∣ t₂ then (2 : ℝ) else 1) * (2 : ℝ) ^ t₂.primeFactors.card)) *
            (((t₁ : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((t₂ : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
            (((Nat.gcd (Int.gcd A B) t₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 4) *
              ((Nat.gcd (Int.gcd A B) t₂ : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = (if 2 ∣ t then (2 : ℝ) else 1) * (2 : ℝ) ^ t.primeFactors.card *
              ((t : ℕ) : ℝ) ^ ((3 : ℝ) / 4) *
              ((Nat.gcd (Int.gcd A B) t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [hconst_eq, ← ht_rpow, ← hgcd_rpow]

/-- Main elementary Kloosterman theorem for Lemma 3.1:
for EVERY positive modulus `t ≥ 1` (including prime powers and powers of `2`) and ALL `A, B : ℤ`,
`‖K_t(A, B)‖ ≤ 2 * τ(t) * t^{3/4} * gcd(A, B, t)^{1/4}`. -/
theorem kloosterman_three_fourths_bound (t : ℕ) [NeZero t] (A B : ℤ) :
    ‖kloosterman t A B‖ ≤
      2 * (t.divisors.card : ℝ) * (t : ℝ) ^ ((3 : ℝ) / 4) *
        ((Nat.gcd (Int.gcd A B) t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  have h1 := kloosterman_three_fourths_omega_bound t (NeZero.ne t) A B
  have h2_le : (if 2 ∣ t then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
  have hpf_le : (2 : ℝ) ^ t.primeFactors.card ≤ (t.divisors.card : ℝ) := by
    exact_mod_cast two_pow_primeFactors_le_divisors t (NeZero.ne t)
  have hprod : (if 2 ∣ t then (2 : ℝ) else 1) * (2 : ℝ) ^ t.primeFactors.card ≤
      2 * (t.divisors.card : ℝ) :=
    mul_le_mul h2_le hpf_le (by positivity) zero_le_two
  calc
    ‖kloosterman t A B‖
        ≤ ((if 2 ∣ t then (2 : ℝ) else 1) * (2 : ℝ) ^ t.primeFactors.card) *
            ((t : ℝ) ^ ((3 : ℝ) / 4) * ((Nat.gcd (Int.gcd A B) t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
          linarith [h1]
    _ ≤ (2 * (t.divisors.card : ℝ)) *
          ((t : ℝ) ^ ((3 : ℝ) / 4) * ((Nat.gcd (Int.gcd A B) t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = 2 * (t.divisors.card : ℝ) * (t : ℝ) ^ ((3 : ℝ) / 4) *
          ((Nat.gcd (Int.gcd A B) t : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by ring

/-!
## Section 6: Lemma 3.1 Arithmetic Corollaries
-/

/-- Lemma 3.1 (`paper/main.tex` line 436) frequency-gcd bound:
with `t = u * g`, `Int.Coprime γ t` (from `γ b ≡ 1 mod t`), `h = gcd(ξ, u)`, and
`0 < max(|m|, |n|) ≤ T`, we have `gcd(γ n + j u, γ m ξ, t) ≤ g * h * T`. -/
theorem lemma31_gcd_freq_bound {u g T : ℕ} {γ m n j ξ : ℤ}
    (hu : 1 ≤ u) (hg : 1 ≤ g)
    (hγ : Nat.Coprime γ.natAbs (u * g))
    (hmn_nz : m ≠ 0 ∨ n ≠ 0)
    (hm_le : m.natAbs ≤ T) (hn_le : n.natAbs ≤ T) :
    let h : ℕ := Nat.gcd ξ.natAbs u
    Nat.gcd (Int.gcd (γ * n + j * (u : ℤ)) (γ * m * ξ)) (u * g) ≤ g * h * T := by
  intro h
  set d : ℕ := Nat.gcd (Int.gcd (γ * n + j * (u : ℤ)) (γ * m * ξ)) (u * g)
  have hu_pos : 0 < u := lt_of_lt_of_le Nat.zero_lt_one hu
  have hdu_pos : 0 < Nat.gcd d u := Nat.gcd_pos_of_pos_right d hu_pos
  -- First reduce modulo `u`: `d = gcd(d, u * g) ≤ g * gcd(d, u)`.
  have hd_le_g_du : d ≤ g * Nat.gcd d u := by
    have hd_dvd : d ∣ u * g := Nat.gcd_dvd_right _ _
    have hd_mul : d ∣ Nat.gcd d u * g := by
      have h1 : d ∣ d * g := dvd_mul_right d g
      simpa [Nat.gcd_mul_right] using Nat.dvd_gcd h1 hd_dvd
    have hpos : 0 < Nat.gcd d u * g :=
      Nat.mul_pos hdu_pos (lt_of_lt_of_le Nat.zero_lt_one hg)
    rw [mul_comm]
    exact Nat.le_of_dvd hpos hd_mul
  have hcop_γ_u : Nat.Coprime γ.natAbs u := hγ.coprime_dvd_right (dvd_mul_right u g)
  have hdu_dvd_u : Nat.gcd d u ∣ u := Nat.gcd_dvd_right d u
  have hdu_dvd_d : Nat.gcd d u ∣ d := Nat.gcd_dvd_left d u
  have hdu_dvd_1 : ((Nat.gcd d u : ℕ) : ℤ) ∣ (γ * n + j * (u : ℤ)) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans hdu_dvd_d (Nat.gcd_dvd_left _ _)))
      (Int.gcd_dvd_left _ _)
  have hdu_dvd_2 : ((Nat.gcd d u : ℕ) : ℤ) ∣ (γ * m * ξ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans hdu_dvd_d (Nat.gcd_dvd_left _ _)))
      (Int.gcd_dvd_right _ _)
  have hdu_dvd_γn : ((Nat.gcd d u : ℕ) : ℤ) ∣ (γ * n) := by
    have hju : ((Nat.gcd d u : ℕ) : ℤ) ∣ j * (u : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdu_dvd_u) j
    have := dvd_sub hdu_dvd_1 hju
    simpa using this
  have hcop_γ_du : Nat.Coprime (Nat.gcd d u) γ.natAbs :=
    (hcop_γ_u.coprime_dvd_right hdu_dvd_u).symm
  have hdu_dvd_n : Nat.gcd d u ∣ n.natAbs := by
    have hnat : Nat.gcd d u ∣ γ.natAbs * n.natAbs := by
      have := Int.natCast_dvd.mp hdu_dvd_γn
      rwa [Int.natAbs_mul] at this
    exact hcop_γ_du.dvd_of_dvd_mul_left hnat
  have hdu_dvd_mξ : Nat.gcd d u ∣ m.natAbs * ξ.natAbs := by
    have hnat : Nat.gcd d u ∣ γ.natAbs * (m.natAbs * ξ.natAbs) := by
      have := Int.natCast_dvd.mp hdu_dvd_2
      rw [mul_assoc, Int.natAbs_mul, Int.natAbs_mul] at this
      exact this
    exact hcop_γ_du.dvd_of_dvd_mul_left hnat
  have hdu_le_hT : Nat.gcd d u ≤ h * T := by
    by_cases hn0 : n = 0
    · have hm0 : m ≠ 0 := hmn_nz.resolve_right (not_not.mpr hn0)
      have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm0
      have hdu_dvd_mh : Nat.gcd d u ∣ m.natAbs * h := by
        have h1 : Nat.gcd d u ∣ m.natAbs * ξ.natAbs := hdu_dvd_mξ
        have h2 : Nat.gcd d u ∣ m.natAbs * u := dvd_mul_of_dvd_right hdu_dvd_u _
        simpa [h, Nat.gcd_mul_left] using Nat.dvd_gcd h1 h2
      have hh_pos : 0 < h := Nat.gcd_pos_of_pos_right ξ.natAbs hu_pos
      have hle1 : Nat.gcd d u ≤ m.natAbs * h := Nat.le_of_dvd (Nat.mul_pos hm_pos hh_pos) hdu_dvd_mh
      calc
        Nat.gcd d u ≤ m.natAbs * h := hle1
        _ ≤ T * h := Nat.mul_le_mul_right h hm_le
        _ = h * T := mul_comm _ _
    · have hn_pos : 0 < n.natAbs := Int.natAbs_pos.mpr hn0
      have hh_ge1 : 1 ≤ h := Nat.gcd_pos_of_pos_right ξ.natAbs hu_pos
      calc
        Nat.gcd d u ≤ n.natAbs := Nat.le_of_dvd hn_pos hdu_dvd_n
        _ ≤ T := hn_le
        _ = 1 * T := (one_mul T).symm
        _ ≤ h * T := Nat.mul_le_mul_right T hh_ge1
  calc
    d ≤ g * Nat.gcd d u := hd_le_g_du
    _ ≤ g * (h * T) := Nat.mul_le_mul_left g hdu_le_hT
    _ = g * h * T := by ring

/-- Lemma 3.1 (`paper/main.tex` line 445) divisor-sum bound:
for every `H ≥ 1` and `X : ℕ`, `∑_{u=1}^X gcd(u, H)^{1/4} ≤ X * τ(H)`. -/
theorem lemma31_sum_gcd_quarter_le {H : ℕ} (hH : 1 ≤ H) (X : ℕ) :
    ∑ u ∈ Finset.Icc 1 X, ((Nat.gcd u H : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤
      (X : ℝ) * (H.divisors.card : ℝ) := by
  have hH_ne : H ≠ 0 := by omega
  have hterm : ∀ u ∈ Finset.Icc 1 X,
      ((Nat.gcd u H : ℕ) : ℝ) ^ ((1 : ℝ) / 4) ≤
        ∑ e ∈ H.divisors, if e ∣ u then (e : ℝ) ^ ((1 : ℝ) / 4) else 0 := by
    intro u _
    have hmem : Nat.gcd u H ∈ H.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right u H, hH_ne⟩
    have hle := Finset.single_le_sum
      (f := fun e => if e ∣ u then (e : ℝ) ^ ((1 : ℝ) / 4) else 0)
      (fun e _ => by dsimp only; split_ifs <;> positivity) hmem
    simpa [Nat.gcd_dvd_left u H] using hle
  have hswap :
      ∑ u ∈ Finset.Icc 1 X, ∑ e ∈ H.divisors, (if e ∣ u then (e : ℝ) ^ ((1 : ℝ) / 4) else 0) =
        ∑ e ∈ H.divisors, (((Finset.Icc 1 X).filter (fun u => e ∣ u)).card : ℝ) *
          (e : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hmult_count : ∀ e ∈ H.divisors,
      (((Finset.Icc 1 X).filter (fun u => e ∣ u)).card : ℝ) ≤ (X : ℝ) / (e : ℝ) := by
    intro e he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have he_rpos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
    have hsub : (Finset.Icc 1 X).filter (fun u => e ∣ u) ⊆
        (Finset.Icc 1 (X / e)).image (fun q => e * q) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, ⟨q, rfl⟩⟩
      rw [Finset.mem_Icc] at huI
      rw [Finset.mem_image]
      refine ⟨q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at huI
        omega
      · exact (Nat.le_div_iff_mul_le he_pos).mpr (by linarith)
    have hcard : ((Finset.Icc 1 X).filter (fun u => e ∣ u)).card ≤ X / e := by
      calc
        ((Finset.Icc 1 X).filter (fun u => e ∣ u)).card
            ≤ ((Finset.Icc 1 (X / e)).image (fun q => e * q)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / e)).card := Finset.card_image_le
        _ = X / e := by simp [Nat.card_Icc]
    rw [le_div_iff₀ he_rpos]
    have hmul : ((Finset.Icc 1 X).filter (fun u => e ∣ u)).card * e ≤ X :=
      le_trans (Nat.mul_le_mul_right e hcard) (Nat.div_mul_le_self X e)
    exact_mod_cast hmul
  calc
    ∑ u ∈ Finset.Icc 1 X, ((Nat.gcd u H : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
        ≤ ∑ u ∈ Finset.Icc 1 X, ∑ e ∈ H.divisors,
            (if e ∣ u then (e : ℝ) ^ ((1 : ℝ) / 4) else 0) := Finset.sum_le_sum hterm
    _ = ∑ e ∈ H.divisors, (((Finset.Icc 1 X).filter (fun u => e ∣ u)).card : ℝ) *
          (e : ℝ) ^ ((1 : ℝ) / 4) := hswap
    _ ≤ ∑ _e ∈ H.divisors, (X : ℝ) := by
          refine Finset.sum_le_sum (fun e he => ?_)
          have he_ge1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors he
          have he_pos : (0 : ℝ) < (e : ℝ) := lt_of_lt_of_le zero_lt_one he_ge1
          have hpow_le : (e : ℝ) ^ ((1 : ℝ) / 4) ≤ (e : ℝ) := by
            calc
              (e : ℝ) ^ ((1 : ℝ) / 4) ≤ (e : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le he_ge1 (by norm_num)
              _ = (e : ℝ) := Real.rpow_one _
          calc
            (((Finset.Icc 1 X).filter (fun u => e ∣ u)).card : ℝ) * (e : ℝ) ^ ((1 : ℝ) / 4)
                ≤ ((X : ℝ) / (e : ℝ)) * (e : ℝ) :=
                  mul_le_mul (hmult_count e he) hpow_le (by positivity) (by positivity)
            _ = (X : ℝ) := div_mul_cancel₀ _ (ne_of_gt he_pos)
    _ = (X : ℝ) * (H.divisors.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end KloostermanFourthMoment

/-!
## Axiom audit
-/
#print axioms KloostermanFourthMoment.kloosterman_fourth_moment_eq
#print axioms KloostermanFourthMoment.fourth_moment_solutions_card_le
#print axioms KloostermanFourthMoment.kloosterman_prime_bound
#print axioms KloostermanFourthMoment.card_sq_eq_one_units_prime_pow
#print axioms KloostermanFourthMoment.kloosterman_prime_pow_prim_bound
#print axioms KloostermanFourthMoment.kloosterman_prime_pow_bound
#print axioms KloostermanFourthMoment.kloosterman_mul_coprime
#print axioms KloostermanFourthMoment.two_pow_primeFactors_le_divisors
#print axioms KloostermanFourthMoment.kloosterman_three_fourths_omega_bound
#print axioms KloostermanFourthMoment.kloosterman_three_fourths_bound
#print axioms KloostermanFourthMoment.lemma31_gcd_freq_bound
#print axioms KloostermanFourthMoment.lemma31_sum_gcd_quarter_le
