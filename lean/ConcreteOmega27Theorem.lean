import ConcreteOmega27TypeI

/-!
# Section 6 Part 2: Type II Deduction, Partial Summation, and Theorem 1.5 (`Ω(N - p) = 27`)

This module completes the formalization of §6 of `paper/main.tex` (lines 1036–1115) and proves the
main prime-factor theorem (Theorem 1.5): under `Omega27ClassicalInputs θ` (`1/2 ≤ θ < 1`), every
sufficiently large even integer `N` can be written as `N = p + m` with `p` prime, `N/4 < p ≤ N/2`,
and `Ω(N - p) = 27` (`ArithmeticFunction.cardFactors (N - p) = 27` and
`(N - p).primeFactorsList.length = 27`).

## Structure

1. **Section 1 — Trapezoidal Smooth Cutoff and Exact Fourier Inversion:**
   - `trapCutoff a b η t = min 1 (max 0 (min ((t - (a - η)) / η) ((b + η - t) / η)))`,
   - exact closed-form Fourier transform `trapHat_eq_of_ne_zero`,
   - pointwise bounds `‖trapHat v‖ ≤ b - a + 2 η`, `‖trapHat v‖ ≤ 1 / |v|`, and
     `‖trapHat v‖ ≤ 1 / (η v²)`,
   - exact `L¹` and tail bounds `∫ ‖trapHat‖ ≤ 8 + 2 log(1/η)` and
     `∫_{|v| > V} ‖trapHat‖ ≤ 2 / (η V)`,
   - exact Fourier inversion `trapCutoff_fourier_inversion` via `Continuous.fourierInv_fourier_eq`.

2. **Section 2 — Type II Estimate (`Proposition 6.1(3)`, `omega27_typeII_estimate`):**
   - Deletion of `(d * r, N) > 1` in `omega27T3`,
   - Smoothing of `1_{(x, y]}(d * r)` via `trapCutoff` with elementary hyperbola divisor-sum bound,
   - Exact zero-rounding dyadic decomposition `(d, r) ∈ (2^j U, 2^(j+1) U] × (2^l U, 2^(l+1) U]`,
   - Exact dyadic mark partition via `sum_concretePsi0_dyadic_eq_one`, Cauchy–Schwarz over primes
     `h ≤ N / Y` via `chebyshev_pi_le`, and invocation of the verified combined reflected bilinear
     bound `ConcreteOmega27RE2.concreteOmega27_RE_combined_unit` (`K = 26, A = 5.2`),
   - Uniform estimate `|omega27T3 N x y L| ≤ C_II * x * L ^ (-1.05)` for all `y ∈ (x, 2 x]`.

3. **Section 3 — Prime-Power Removal, Partial Summation, and `exists_prime_omega27_of_even`:**
   - `omega27_theta_approx`: combines `omega27_sifted_vaughan`, `omega27_typeI_estimate`,
     `omega27_typeII_estimate`, and `chebyshev_prime_powers_Ioc_le`,
   - `omega27_PN_lower_bound`: carries the positive main term `M_N(x; 2x) ≥ (1/2)^27 * x / L`
     to `∑_{p ∈ (N/4, N/2] prime} G_N(p) ≥ (1/2)^29 * x / L^2 ≥ 1`,
   - `exists_prime_omega27_of_even`, `exists_prime_omega27_of_VK_BV_QRH`, and
     `exists_prime_omega27_of_VK_GRH`.
-/

open scoped BigOperators Classical FourierTransform
open Real MeasureTheory
open Goldbach.ReturnMomentOperatorBounds
open Goldbach.ReturnMomentHistory.Proposition44Discharged
open ConcreteOmega27AnalyticIngredients
open ConcreteOmega27MinorArc
open ConcreteOmega27RE2Parseval
open ConcreteOmega27RE2Mobius
open ConcreteOmega27RE2
open ConcreteOmega27AnalyticSources
open ConcreteOmega27TypeI

namespace ConcreteOmega27Theorem

noncomputable section

/-! ## Section 1: Trapezoidal Smooth Cutoff and Exact Fourier Inversion -/

section TrapezoidalCutoff

/-- Piecewise-linear trapezoidal cutoff equal to `1` on `[a, b]`, supported in `[a - η, b + η]`,
with linear ramps of width `η > 0`. -/
def trapCutoff (a b η t : ℝ) : ℝ :=
  min 1 (max 0 (min ((t - (a - η)) / η) ((b + η - t) / η)))

/-- Fourier transform of `trapCutoff a b η`. -/
def trapHat (a b η v : ℝ) : ℂ :=
  𝓕 (fun t : ℝ => (trapCutoff a b η t : ℂ)) v

lemma trapCutoff_nonneg (a b η t : ℝ) : 0 ≤ trapCutoff a b η t :=
  le_min zero_le_one (le_max_left _ _)

lemma trapCutoff_le_one (a b η t : ℝ) : trapCutoff a b η t ≤ 1 :=
  min_le_left _ _

lemma continuous_trapCutoff (a b η : ℝ) : Continuous (trapCutoff a b η) := by
  unfold trapCutoff; fun_prop

lemma trapCutoff_eq_one_of_mem {a b η t : ℝ} (hη : 0 < η) (ht1 : a ≤ t) (ht2 : t ≤ b) :
    trapCutoff a b η t = 1 := by
  unfold trapCutoff
  have h1 : 1 ≤ (t - (a - η)) / η := (one_le_div hη).mpr (by linarith)
  have h2 : 1 ≤ (b + η - t) / η := (one_le_div hη).mpr (by linarith)
  have hm : 1 ≤ min ((t - (a - η)) / η) ((b + η - t) / η) := le_min h1 h2
  rw [max_eq_right (by linarith), min_eq_left hm]

lemma trapCutoff_eq_zero_of_le {a b η t : ℝ} (hη : 0 < η) (ht : t ≤ a - η) :
    trapCutoff a b η t = 0 := by
  unfold trapCutoff
  have h1 : (t - (a - η)) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hη)
  have hm : min ((t - (a - η)) / η) ((b + η - t) / η) ≤ 0 := (min_le_left _ _).trans h1
  rw [max_eq_left hm, min_eq_right zero_le_one]

lemma trapCutoff_eq_zero_of_ge {a b η t : ℝ} (hη : 0 < η) (ht : b + η ≤ t) :
    trapCutoff a b η t = 0 := by
  unfold trapCutoff
  have h2 : (b + η - t) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hη)
  have hm : min ((t - (a - η)) / η) ((b + η - t) / η) ≤ 0 := (min_le_right _ _).trans h2
  rw [max_eq_left hm, min_eq_right zero_le_one]

lemma trapCutoff_eq_left_ramp {a b η t : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (ht1 : a - η ≤ t) (ht2 : t ≤ a) :
    trapCutoff a b η t = (t - (a - η)) / η := by
  unfold trapCutoff
  have h0 : 0 ≤ (t - (a - η)) / η := div_nonneg (by linarith) (le_of_lt hη)
  have h1 : (t - (a - η)) / η ≤ 1 := (div_le_one hη).mpr (by linarith)
  have h2 : 1 ≤ (b + η - t) / η := (one_le_div hη).mpr (by linarith)
  rw [min_eq_left (h1.trans h2), max_eq_right h0, min_eq_right h1]

lemma trapCutoff_eq_right_ramp {a b η t : ℝ} (hab : a ≤ b) (hη : 0 < η)
    (ht1 : b ≤ t) (ht2 : t ≤ b + η) :
    trapCutoff a b η t = (b + η - t) / η := by
  unfold trapCutoff
  have h0 : 0 ≤ (b + η - t) / η := div_nonneg (by linarith) (le_of_lt hη)
  have h1 : (b + η - t) / η ≤ 1 := (div_le_one hη).mpr (by linarith)
  have h2 : 1 ≤ (t - (a - η)) / η := (one_le_div hη).mpr (by linarith)
  rw [min_eq_right (h1.trans h2), max_eq_right h0, min_eq_right h1]

lemma trapCutoff_integrable {a b η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ => (trapCutoff a b η t : ℂ)) volume := by
  have hc : Continuous (fun t : ℝ => (trapCutoff a b η t : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_trapCutoff a b η)
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a - η) (b := b + η)) ?_)
  intro t ht
  by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · exact ht (by simp [trapCutoff_eq_zero_of_le hη (le_of_lt hlt)])
  · exact ht (by simp [trapCutoff_eq_zero_of_ge hη (le_of_lt hgt)])

lemma trapHat_eq_intervalIntegral {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) (v : ℝ) :
    trapHat a b η v =
      ∫ t in (a - η)..(b + η), ((trapCutoff a b η t : ℝ) : ℂ) * eC (-v * t) := by
  unfold trapHat
  rw [Real.fourier_eq]
  have hfun : (fun t : ℝ => (Real.fourierChar (-(inner ℝ t v))) • ((trapCutoff a b η t : ℝ) : ℂ)) =
      fun t : ℝ => ((trapCutoff a b η t : ℝ) : ℂ) * eC (-v * t) := by
    funext t
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, eC]
    rw [mul_comm]
    congr 2
    have hinner : inner ℝ t v = v * t := rfl
    rw [hinner]; push_cast; ring
  rw [hfun]
  have hsupp : Function.support (fun t : ℝ => ((trapCutoff a b η t : ℝ) : ℂ) * eC (-v * t)) ⊆
      Set.Icc (a - η) (b + η) := by
    intro t ht
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · exact ht (by simp [trapCutoff_eq_zero_of_le hη (le_of_lt hlt)])
    · exact ht (by simp [trapCutoff_eq_zero_of_ge hη (le_of_lt hgt)])
  have hset : (∫ t : ℝ, ((trapCutoff a b η t : ℝ) : ℂ) * eC (-v * t)) =
      ∫ t in Set.Icc (a - η) (b + η), ((trapCutoff a b η t : ℝ) : ℂ) * eC (-v * t) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    by_cases ht : t ∈ Set.Icc (a - η) (b + η)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      by_contra hne; exact ht (hsupp hne)
  rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : a - η ≤ b + η)]

lemma trapHat_norm_le_len {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) (v : ℝ) :
    ‖trapHat a b η v‖ ≤ b - a + 2 * η := by
  rw [trapHat_eq_intervalIntegral hab hη v]
  have hbd : ∀ t ∈ Set.uIoc (a - η) (b + η), ‖((trapCutoff a b η t : ℝ) : ℂ) * eC (-v * t)‖ ≤ 1 := by
    intro t _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trapCutoff_nonneg a b η t),
        ConcreteOmega27RE2Parseval.norm_eC, mul_one]
    exact trapCutoff_le_one a b η t
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [one_mul, abs_of_nonneg (by linarith : 0 ≤ (b + η) - (a - η))] at h1
  linarith

private lemma hasDerivAt_eC_neg_mul (v : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => eC (-v * s))
      ((-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) * eC (-v * t)) t := by
  have heq : (fun s : ℝ => eC (-v * s)) =
      fun s : ℝ => Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) * (s : ℂ)) := by
    funext s; unfold eC; congr 1; push_cast; ring
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) * (s : ℂ))
      ((-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul _
  have hderiv := h1.cexp
  convert hderiv using 1
  unfold eC; rw [mul_one, mul_comm]; congr 2; push_cast; ring

private lemma integral_eC_neg_mul {v : ℝ} (hv : v ≠ 0) (c d : ℝ) :
    ∫ t in c..d, eC (-v * t) =
      (eC (-v * d) - eC (-v * c)) / (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) := by
  set α : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)
  have hα : α ≠ 0 := by
    dsimp only [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hv)
  have hderiv : ∀ t ∈ Set.uIcc c d, HasDerivAt (fun s : ℝ => eC (-v * s) / α) (eC (-v * t)) t := by
    intro t _
    have h := (hasDerivAt_eC_neg_mul v t).div_const α
    have hsimp : α * eC (-v * t) / α = eC (-v * t) := mul_div_cancel_left₀ _ hα
    rwa [hsimp] at h
  have hcont : Continuous (fun s : ℝ => eC (-v * s)) := by
    unfold eC; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable c d), sub_div]

private lemma integral_linear_eC_neg_mul {v : ℝ} (hv : v ≠ 0) (s₀ c d : ℝ) :
    ∫ t in c..d, ((t - s₀ : ℝ) : ℂ) * eC (-v * t) =
      (((d - s₀ : ℝ) : ℂ) * eC (-v * d) - ((c - s₀ : ℝ) : ℂ) * eC (-v * c)) /
        (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) -
      (eC (-v * d) - eC (-v * c)) / (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ^ 2 := by
  set α : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)
  have hα : α ≠ 0 := by
    dsimp only [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hv)
  let F : ℝ → ℂ := fun t => ((((t - s₀ : ℝ) : ℂ) / α - 1 / α ^ 2)) * eC (-v * t)
  have hderiv : ∀ t ∈ Set.uIcc c d, HasDerivAt F (((t - s₀ : ℝ) : ℂ) * eC (-v * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => ((s - s₀ : ℝ) : ℂ) / α - 1 / α ^ 2) (1 / α) t := by
      have hlin : HasDerivAt (fun s : ℝ => ((s - s₀ : ℝ) : ℂ)) 1 t := by
        simpa [Complex.ofReal_sub] using (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (s₀ : ℂ)
      simpa using (hlin.div_const α).sub_const (1 / α ^ 2)
    have h2 := h1.mul (hasDerivAt_eC_neg_mul v t)
    convert h2 using 1
    field_simp [hα]; ring
  have hcont : Continuous (fun t : ℝ => ((t - s₀ : ℝ) : ℂ) * eC (-v * t)) := by
    unfold eC; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable c d)]
  dsimp only [F]; field_simp [hα]; ring

/-- Exact closed-form Fourier transform of `trapCutoff a b η` for every `v ≠ 0`. -/
lemma trapHat_eq_of_ne_zero {a b η v : ℝ} (hab : a ≤ b) (hη : 0 < η) (hv : v ≠ 0) :
    trapHat a b η v =
      ((eC (-v * a) - eC (-v * (a - η))) + (eC (-v * b) - eC (-v * (b + η)))) /
        ((η : ℂ) * (2 * (Real.pi : ℂ) * (v : ℂ)) ^ 2) := by
  rw [trapHat_eq_intervalIntegral hab hη v]
  have hcont : Continuous (fun t : ℝ => ((trapCutoff a b η t : ℝ) : ℂ) * eC (-v * t)) := by
    refine (Complex.continuous_ofReal.comp (continuous_trapCutoff a b η)).mul ?_
    unfold eC; fun_prop
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (a - η) a) (hcont.intervalIntegrable a (b + η))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b (b + η))).symm
  rw [hsplit1, hsplit2]
  have hI1 : (∫ t in (a - η)..a, ((trapCutoff a b η t : ℝ) : ℂ) * eC (-v * t)) =
      (η : ℂ)⁻¹ * ∫ t in (a - η)..a, ((t - (a - η) : ℝ) : ℂ) * eC (-v * t) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by linarith : a - η ≤ a)] at ht
    rw [smul_eq_mul, trapCutoff_eq_left_ramp hab hη ht.1 ht.2, Complex.ofReal_div]
    ring
  have hI2 : (∫ t in a..b, ((trapCutoff a b η t : ℝ) : ℂ) * eC (-v * t)) =
      ∫ t in a..b, eC (-v * t) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le hab] at ht
    rw [trapCutoff_eq_one_of_mem hη ht.1 ht.2, Complex.ofReal_one, one_mul]
  have hI3 : (∫ t in b..(b + η), ((trapCutoff a b η t : ℝ) : ℂ) * eC (-v * t)) =
      (-(η : ℂ)⁻¹) * ∫ t in b..(b + η), ((t - (b + η) : ℝ) : ℂ) * eC (-v * t) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by linarith : b ≤ b + η)] at ht
    rw [smul_eq_mul, trapCutoff_eq_right_ramp hab hη ht.1 ht.2, Complex.ofReal_div]
    push_cast; ring
  rw [hI1, hI2, hI3, integral_linear_eC_neg_mul hv (a - η) (a - η) a,
      integral_eC_neg_mul hv a b, integral_linear_eC_neg_mul hv (b + η) b (b + η)]
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη)
  have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hα : (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpic) Complex.I_ne_zero) hvc
  have hI2sq : Complex.I ^ 2 = -1 := Complex.I_sq
  have hαsq : (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ^ 2 = -(2 * (Real.pi : ℂ) * (v : ℂ)) ^ 2 := by
    calc (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ^ 2
        = Complex.I ^ 2 * (2 * (Real.pi : ℂ) * (v : ℂ)) ^ 2 := by ring
      _ = -(2 * (Real.pi : ℂ) * (v : ℂ)) ^ 2 := by rw [hI2sq]; ring
  simp only [sub_self, sub_sub_cancel, Complex.ofReal_zero, zero_mul, sub_zero, zero_sub]
  have hsub_b : ((b - (b + η) : ℝ) : ℂ) = -(η : ℂ) := by push_cast; ring
  rw [hsub_b]
  field_simp [hηc, hα, hpic, hvc]
  rw [hI2sq]; ring

lemma norm_eC_sub_eC_le (v c d : ℝ) :
    ‖eC (-v * d) - eC (-v * c)‖ ≤ 2 * Real.pi * |v| * |d - c| := by
  have hcont : Continuous (fun s : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) * eC (-v * s)) := by
    unfold eC; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_eC_neg_mul v s) (hcont.intervalIntegrable c d)
  rw [← hftc]
  have hbd : ∀ s ∈ Set.uIoc c d, ‖(-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) * eC (-v * s)‖ ≤ 2 * Real.pi * |v| := by
    intro s _
    rw [norm_mul, ConcreteOmega27RE2Parseval.norm_eC, mul_one, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const hbd

lemma trapHat_norm_le_inv_abs {a b η v : ℝ} (hab : a ≤ b) (hη : 0 < η) (hv : v ≠ 0) :
    ‖trapHat a b η v‖ ≤ |v|⁻¹ := by
  rw [trapHat_eq_of_ne_zero hab hη hv, norm_div]
  have hnum : ‖(eC (-v * a) - eC (-v * (a - η))) + (eC (-v * b) - eC (-v * (b + η)))‖ ≤
      4 * Real.pi * |v| * η := by
    have h1 := norm_eC_sub_eC_le v (a - η) a
    have h2 := norm_eC_sub_eC_le v (b + η) b
    have haη : |a - (a - η)| = η := by rw [sub_sub_cancel, abs_of_pos hη]
    have hbη : |b - (b + η)| = η := by rw [show b - (b + η) = -η by ring, abs_neg, abs_of_pos hη]
    rw [haη] at h1; rw [hbη] at h2
    exact (norm_add_le _ _).trans (by linarith)
  have hden : ‖(η : ℂ) * (2 * (Real.pi : ℂ) * (v : ℂ)) ^ 2‖ = η * (2 * Real.pi * |v|) ^ 2 := by
    rw [norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hη, abs_of_pos Real.pi_pos]
  rw [hden]
  have hv_pos : 0 < |v| := abs_pos.mpr hv
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  calc ‖(eC (-v * a) - eC (-v * (a - η))) + (eC (-v * b) - eC (-v * (b + η)))‖ / (η * (2 * Real.pi * |v|) ^ 2)
      ≤ (4 * Real.pi * |v| * η) / (η * (2 * Real.pi * |v|) ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (Real.pi * |v|)⁻¹ := by field_simp [ne_of_gt hη, ne_of_gt Real.pi_pos, ne_of_gt hv_pos]; ring
    _ ≤ |v|⁻¹ := (inv_le_inv₀ (by positivity) hv_pos).mpr (by nlinarith)

lemma trapHat_norm_le_inv_sq {a b η v : ℝ} (hab : a ≤ b) (hη : 0 < η) (hv : v ≠ 0) :
    ‖trapHat a b η v‖ ≤ (η * v ^ 2)⁻¹ := by
  rw [trapHat_eq_of_ne_zero hab hη hv, norm_div]
  have hnum : ‖(eC (-v * a) - eC (-v * (a - η))) + (eC (-v * b) - eC (-v * (b + η)))‖ ≤ 4 := by
    have h1 : ‖eC (-v * a) - eC (-v * (a - η))‖ ≤ 2 := by
      have := norm_sub_le (eC (-v * a)) (eC (-v * (a - η)))
      rw [ConcreteOmega27RE2Parseval.norm_eC, ConcreteOmega27RE2Parseval.norm_eC] at this; linarith
    have h2 : ‖eC (-v * b) - eC (-v * (b + η))‖ ≤ 2 := by
      have := norm_sub_le (eC (-v * b)) (eC (-v * (b + η)))
      rw [ConcreteOmega27RE2Parseval.norm_eC, ConcreteOmega27RE2Parseval.norm_eC] at this; linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hden : ‖(η : ℂ) * (2 * (Real.pi : ℂ) * (v : ℂ)) ^ 2‖ = 4 * Real.pi ^ 2 * (η * v ^ 2) := by
    rw [norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hη, abs_of_pos Real.pi_pos]
    rw [mul_pow, mul_pow, sq_abs]; ring
  rw [hden]
  have hvsq : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  calc ‖(eC (-v * a) - eC (-v * (a - η))) + (eC (-v * b) - eC (-v * (b + η)))‖ / (4 * Real.pi ^ 2 * (η * v ^ 2))
      ≤ 4 / (4 * Real.pi ^ 2 * (η * v ^ 2)) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = (Real.pi ^ 2 * (η * v ^ 2))⁻¹ := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hη, ne_of_gt hvsq]
    _ ≤ (η * v ^ 2)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).mpr (by nlinarith [mul_pos hη hvsq])

lemma continuous_trapHat {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) :
    Continuous (trapHat a b η) := by
  have heq : trapHat a b η =
      fun v => ∫ t in Set.Icc (a - η) (b + η), ((trapCutoff a b η t : ℝ) : ℂ) * eC (-v * t) := by
    funext v
    rw [trapHat_eq_intervalIntegral hab hη v, intervalIntegral.integral_of_le (by linarith : a - η ≤ b + η),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [heq]
  refine MeasureTheory.continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro v
    have hc : Continuous (fun t : ℝ => ((trapCutoff a b η t : ℝ) : ℂ) * eC (-v * t)) := by
      refine (Complex.continuous_ofReal.comp (continuous_trapCutoff a b η)).mul ?_
      unfold eC; fun_prop
    exact hc.aestronglyMeasurable
  · intro v
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trapCutoff_nonneg a b η t),
        ConcreteOmega27RE2Parseval.norm_eC, mul_one]
    exact trapCutoff_le_one a b η t
  · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  · refine Filter.Eventually.of_forall (fun t => ?_)
    refine continuous_const.mul ?_
    unfold eC; fun_prop

lemma trapHat_integrable {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) :
    Integrable (trapHat a b η) volume := by
  let g : ℝ → ℝ := fun v =>
    if |v| ≤ 1 then b - a + 2 * η else η⁻¹ * (1 / v ^ 2)
  have hg_int : Integrable g volume := by
    have h1 : Integrable (Set.Icc (-1 : ℝ) 1 |>.indicator (fun _ => b - a + 2 * η)) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have h2_pos : IntegrableOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (Set.Ioi 1) volume := by
      have h := integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (c := 1) (by norm_num) zero_lt_one
      refine h.congr_fun (fun v hv => ?_) measurableSet_Ioi
      have hv0 : 0 < v := lt_trans zero_lt_one hv
      rw [one_div, ← Real.rpow_natCast v 2, ← Real.rpow_neg (le_of_lt hv0)]; norm_num
    have h2_neg : IntegrableOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (Set.Iio (-1)) volume := by
      have hcomp : IntegrableOn (fun v : ℝ => (1 : ℝ) / (-v) ^ 2) (-Set.Ioi 1) volume := h2_pos.comp_neg
      rw [Set.neg_Ioi] at hcomp
      refine hcomp.congr_fun (fun v _ => by simp) measurableSet_Iio
    have h2 : Integrable (fun v : ℝ => if 1 < |v| then η⁻¹ * (1 / v ^ 2) else 0) volume := by
      have hset : {v : ℝ | 1 < |v|} = Set.Ioi 1 ∪ Set.Iio (-1) := by
        ext v; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
        constructor <;> (intro h; rcases h with h | h <;> [left; right] <;> linarith)
      have hint : IntegrableOn (fun v : ℝ => η⁻¹ * (1 / v ^ 2)) {v : ℝ | 1 < |v|} volume := by
        rw [hset]; exact (h2_pos.union h2_neg).const_mul η⁻¹
      have hmeas : MeasurableSet {v : ℝ | (1 : ℝ) < |v|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      simpa [Set.indicator] using hint.integrable_indicator hmeas
    have hsum := h1.add h2
    refine hsum.congr (Filter.Eventually.of_forall (fun v => ?_))
    dsimp only [g, Pi.add_apply, Set.indicator]
    by_cases hv : |v| ≤ 1
    · have hv_mem : v ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hv
      rw [if_pos hv_mem, if_neg (not_lt.mpr hv), if_pos hv, add_zero]
    · have hv_nmem : v ∉ Set.Icc (-1 : ℝ) 1 := fun h => hv (abs_le.mpr h)
      rw [if_neg hv_nmem, if_pos (lt_of_not_ge hv), if_neg hv, zero_add]
  refine hg_int.mono' (continuous_trapHat hab hη).aestronglyMeasurable (Filter.Eventually.of_forall (fun v => ?_))
  dsimp only [g]
  split_ifs with hv
  · exact trapHat_norm_le_len hab hη v
  · have hv0 : v ≠ 0 := fun h0 => hv (by simp [h0])
    have h1 := trapHat_norm_le_inv_sq hab hη hv0
    exact h1.trans (le_of_eq (by rw [mul_inv, one_div]))

/-- Exact Fourier inversion for `trapCutoff a b η`. -/
theorem trapCutoff_fourier_inversion {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) (t : ℝ) :
    ((trapCutoff a b η t : ℝ) : ℂ) = ∫ v : ℝ, trapHat a b η v * eC (v * t) := by
  have hc : Continuous (fun s : ℝ => (trapCutoff a b η s : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_trapCutoff a b η)
  have hinv := congrFun (hc.fourierInv_fourier_eq (trapCutoff_integrable hη) (trapHat_integrable hab hη)) t
  have hlhs : (𝓕⁻ (𝓕 (fun s : ℝ => (trapCutoff a b η s : ℂ)))) t =
      ∫ v : ℝ, trapHat a b η v * eC (v * t) := by
    rw [Real.fourierInv_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, trapHat, eC]
    rw [mul_comm]
    congr 2
    have hinner : inner ℝ v t = t * v := rfl
    rw [hinner]; push_cast; ring
  rw [← hlhs]; exact hinv.symm

/-- Tail `L¹` bound for `trapHat`: `∫_{|v| > V} ‖trapHat a b η v‖ ≤ 2 / (η * V)`. -/
lemma trapHat_tail_bound {a b η V : ℝ} (hab : a ≤ b) (hη : 0 < η) (hV : 0 < V) :
    ∫ v in {v : ℝ | V < |v|}, ‖trapHat a b η v‖ ≤ 2 / (η * V) := by
  have hmeas : MeasurableSet {v : ℝ | V < |v|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hsplit : {v : ℝ | V < |v|} = Set.Ioi V ∪ Set.Iio (-V) := by
    ext v; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor <;> (intro h; rcases h with h | h <;> [left; right] <;> linarith)
  have hint_sq : IntegrableOn (fun v : ℝ => (1 : ℝ) / v ^ 2) {v : ℝ | V < |v|} volume := by
    rw [hsplit]
    have hp : IntegrableOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (Set.Ioi V) volume := by
      have h := integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (c := V) (by norm_num) hV
      refine h.congr_fun (fun v hv => ?_) measurableSet_Ioi
      have hv0 : 0 < v := lt_trans hV hv
      rw [one_div, ← Real.rpow_natCast v 2, ← Real.rpow_neg (le_of_lt hv0)]; norm_num
    have hn : IntegrableOn (fun v : ℝ => (1 : ℝ) / v ^ 2) (Set.Iio (-V)) volume := by
      have hcomp : IntegrableOn (fun v : ℝ => (1 : ℝ) / (-v) ^ 2) (-Set.Ioi V) volume := hp.comp_neg
      rw [Set.neg_Ioi] at hcomp
      refine hcomp.congr_fun (fun v _ => by simp) measurableSet_Iio
    exact hp.union hn
  have hmono : (∫ v in {v : ℝ | V < |v|}, ‖trapHat a b η v‖) ≤
      ∫ v in {v : ℝ | V < |v|}, η⁻¹ * ((1 : ℝ) / v ^ 2) := by
    refine setIntegral_mono_on (trapHat_integrable hab hη).norm.integrableOn (hint_sq.const_mul η⁻¹) hmeas ?_
    intro v hv
    have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv; linarith
    have h1 := trapHat_norm_le_inv_sq hab hη hv0
    exact h1.trans (le_of_eq (by rw [mul_inv, one_div]))
  rw [MeasureTheory.integral_const_mul] at hmono
  calc (∫ v in {v : ℝ | V < |v|}, ‖trapHat a b η v‖)
      ≤ η⁻¹ * ∫ v in {v : ℝ | V < |v|}, (1 : ℝ) / v ^ 2 := hmono
    _ ≤ η⁻¹ * (2 / V) := mul_le_mul_of_nonneg_left (lintegral_inv_sq_tail hV) (by positivity)
    _ = 2 / (η * V) := by ring

/-- Global `L¹` bound for `trapHat`: for `b - a ≤ 1` and `0 < η ≤ 1`,
`∫ v, ‖trapHat a b η v‖ ≤ 8 + 2 * Real.log (η⁻¹)`. -/
lemma trapHat_L1_bound {a b η : ℝ} (hab : a ≤ b) (hba : b - a ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∫ v : ℝ, ‖trapHat a b η v‖ ≤ 8 + 2 * Real.log (η⁻¹) := by
  have h1_le : (1 : ℝ) ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
  let S₁ : Set ℝ := {v : ℝ | |v| ≤ 1}
  let S₂ : Set ℝ := {v : ℝ | 1 < |v| ∧ |v| ≤ η⁻¹}
  let S₃ : Set ℝ := {v : ℝ | η⁻¹ < |v|}
  have hm1 : MeasurableSet S₁ := measurableSet_le continuous_abs.measurable measurable_const
  have hm2 : MeasurableSet S₂ := (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)
  have hm3 : MeasurableSet S₃ := measurableSet_lt measurable_const continuous_abs.measurable
  have hunion : S₁ ∪ S₂ ∪ S₃ = Set.univ := by
    ext v; simp only [S₁, S₂, S₃, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    by_cases h1 : |v| ≤ 1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : |v| ≤ η⁻¹
      · exact Or.inl (Or.inr ⟨lt_of_not_ge h1, h2⟩)
      · exact Or.inr (lt_of_not_ge h2)
  have hd12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h1 h2.1)
  have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Set.disjoint_left.mpr (fun _ h12 h3 => by
    rcases h12 with h1 | h2
    · exact not_lt_of_ge (h1.trans h1_le) h3
    · exact not_lt_of_ge h2.2 h3)
  have hint := (trapHat_integrable hab hη).norm
  have hsplit : (∫ v : ℝ, ‖trapHat a b η v‖) =
      (∫ v in S₁, ‖trapHat a b η v‖) + (∫ v in S₂, ‖trapHat a b η v‖) + (∫ v in S₃, ‖trapHat a b η v‖) := by
    rw [← MeasureTheory.setIntegral_univ, ← hunion,
        setIntegral_union hd123 hm3 hint.integrableOn hint.integrableOn,
        setIntegral_union hd12 hm2 hint.integrableOn hint.integrableOn]
  rw [hsplit]
  have hB1 : (∫ v in S₁, ‖trapHat a b η v‖) ≤ 6 := by
    have hS1_eq : S₁ = Set.Icc (-1 : ℝ) 1 := by ext v; simp [S₁, abs_le]
    rw [hS1_eq]
    have hmono : (∫ v in Set.Icc (-1 : ℝ) 1, ‖trapHat a b η v‖) ≤
        ∫ _v in Set.Icc (-1 : ℝ) 1, (3 : ℝ) :=
      setIntegral_mono_on hint.integrableOn
        (integrableOn_const (C := (3 : ℝ)) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
        (fun v _ => (trapHat_norm_le_len hab hη v).trans (by linarith))
    rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hmono
    linarith
  have hB2 : (∫ v in S₂, ‖trapHat a b η v‖) ≤ 2 * Real.log (η⁻¹) := by
    have hS2_eq : S₂ = Set.Ioc 1 (η⁻¹) ∪ Set.Ico (-(η⁻¹)) (-1) := by
      ext v; simp only [S₂, Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioc, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt 0 v with hv | hv
        · rw [abs_of_nonneg hv] at h1 h2; exact Or.inl ⟨h1, h2⟩
        · rw [abs_of_neg hv] at h1 h2; exact Or.inr ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [abs_of_pos (by linarith)]; exact ⟨h1, h2⟩
        · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
    have hdisj : Disjoint (Set.Ioc 1 (η⁻¹)) (Set.Ico (-(η⁻¹)) (-1)) :=
      Set.disjoint_left.mpr (fun _ h1 h2 => by linarith [h1.1, h2.2])
    have hp_val : ∫ v in Set.Ioc 1 (η⁻¹), |v|⁻¹ = Real.log (η⁻¹) := by
      rw [← intervalIntegral.integral_of_le h1_le]
      have hcongr : ∫ v in (1 : ℝ)..(η⁻¹), |v|⁻¹ = ∫ v in (1 : ℝ)..(η⁻¹), v⁻¹ :=
        intervalIntegral.integral_congr (fun v hv => by
          rw [Set.uIcc_of_le h1_le] at hv; rw [abs_of_pos (by linarith [hv.1])])
      rw [hcongr, integral_inv_of_pos zero_lt_one (inv_pos.mpr hη), div_one]
    have hp_int : IntegrableOn (fun v : ℝ => |v|⁻¹) (Set.Ioc 1 (η⁻¹)) volume := by
      have hc : ContinuousOn (fun v : ℝ => |v|⁻¹) (Set.Icc 1 (η⁻¹)) :=
        ContinuousOn.inv₀ continuous_abs.continuousOn (fun v hv => ne_of_gt (by rw [abs_of_pos (by linarith [hv.1])]; linarith [hv.1]))
      exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hn_int : IntegrableOn (fun v : ℝ => |v|⁻¹) (Set.Ico (-(η⁻¹)) (-1)) volume := by
      have hc : ContinuousOn (fun v : ℝ => |v|⁻¹) (Set.Icc (-(η⁻¹)) (-1)) :=
        ContinuousOn.inv₀ continuous_abs.continuousOn (fun v hv => ne_of_gt (by rw [abs_of_neg (by linarith [hv.2])]; linarith [hv.2]))
      exact (hc.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    have hn_val : ∫ v in Set.Ico (-(η⁻¹)) (-1), |v|⁻¹ = Real.log (η⁻¹) := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -(η⁻¹) ≤ -1)]
      have hcongr : ∫ v in (-(η⁻¹))..(-1 : ℝ), |v|⁻¹ = ∫ v in (-(η⁻¹))..(-1 : ℝ), (-v)⁻¹ :=
        intervalIntegral.integral_congr (fun v hv => by
          rw [Set.uIcc_of_le (by linarith : -(η⁻¹) ≤ -1)] at hv; rw [abs_of_neg (by linarith [hv.2])])
      rw [hcongr]
      have hsub := intervalIntegral.integral_comp_neg (f := fun x : ℝ => x⁻¹) (a := -(η⁻¹)) (b := -1)
      simp only [neg_neg] at hsub
      rw [hsub, integral_inv_of_pos zero_lt_one (inv_pos.mpr hη), div_one]
    have hmono : (∫ v in S₂, ‖trapHat a b η v‖) ≤ ∫ v in S₂, |v|⁻¹ := by
      refine setIntegral_mono_on hint.integrableOn (by rw [hS2_eq]; exact hp_int.union hn_int) hm2 ?_
      intro v hv
      have hv0 : v ≠ 0 := fun h0 => by simp [S₂, h0] at hv; linarith [hv.1]
      exact trapHat_norm_le_inv_abs hab hη hv0
    calc (∫ v in S₂, ‖trapHat a b η v‖)
        ≤ ∫ v in S₂, |v|⁻¹ := hmono
      _ = (∫ v in Set.Ioc 1 (η⁻¹), |v|⁻¹) + (∫ v in Set.Ico (-(η⁻¹)) (-1), |v|⁻¹) := by
          rw [hS2_eq, setIntegral_union hdisj measurableSet_Ico hp_int hn_int]
      _ = 2 * Real.log (η⁻¹) := by rw [hp_val, hn_val]; ring
  have hB3 : (∫ v in S₃, ‖trapHat a b η v‖) ≤ 2 := by
    have h := trapHat_tail_bound hab hη (inv_pos.mpr hη)
    rwa [mul_inv_cancel₀ (ne_of_gt hη), div_one] at h
  linarith

end TrapezoidalCutoff

/-! ## Section 2: Type II Estimate (`Proposition 6.1(3)`, `omega27_typeII_estimate`) -/

section TypeIIEstimate

/-- Elementary hyperbola divisor-sum bound on an interval `(A, B]`:
`∑_{⌊A⌋₊ < k ≤ ⌊B⌋₊} τ(k) ≤ 2 * (B - A) * (1 + log B) + 4 * √B`. -/
private lemma sum_divisor_Ioc_le {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (hB1 : 1 ≤ B) :
    (∑ k ∈ Finset.Ioc (Nat.floor A) (Nat.floor B), (k.divisors.card : ℝ)) ≤
      2 * (B - A) * (1 + Real.log B) + 4 * Real.sqrt B := by
  set S : ℕ := Nat.floor (Real.sqrt B)
  have hS1 : 1 ≤ S := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_sqrt.mpr hB1)
  have hS_le : (S : ℝ) ≤ Real.sqrt B := Nat.floor_le (Real.sqrt_nonneg B)
  have htau_le : ∀ k ∈ Finset.Ioc (Nat.floor A) (Nat.floor B),
      k.divisors.card ≤ 2 * (k.divisors.filter (· ≤ S)).card := by
    intro k hk
    have hk_pos : 0 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hk_leB : (k : ℝ) ≤ B := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans (Nat.floor_le (by linarith))
    have hsplit := (Finset.card_filter_add_card_filter_not (s := k.divisors) (p := (· ≤ S))).symm
    have hbig : (k.divisors.filter (fun d => ¬ d ≤ S)).card ≤ (k.divisors.filter (· ≤ S)).card := by
      refine Finset.card_le_card_of_injOn (fun d => k / d) ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hd) with ⟨hdk, hgt⟩
        have hd_dvd : d ∣ k := (Nat.mem_divisors.mp hdk).1
        have hd_gtS : S + 1 ≤ d := by omega
        have hd_gt_sq : Real.sqrt B < (d : ℝ) := by
          have : (S : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd_gtS
          linarith [Nat.lt_floor_add_one (Real.sqrt B)]
        have hq_le : (k / d : ℕ) ≤ S := by
          refine Nat.le_floor ?_
          have hmul : ((k / d : ℕ) : ℝ) * (d : ℝ) = (k : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd_dvd
          have hsq_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr (by linarith)
          have hle_mul : ((k / d : ℕ) : ℝ) * Real.sqrt B ≤ Real.sqrt B * Real.sqrt B := by
            calc ((k / d : ℕ) : ℝ) * Real.sqrt B
                ≤ ((k / d : ℕ) : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hd_gt_sq) (Nat.cast_nonneg _)
              _ = (k : ℝ) := hmul
              _ ≤ B := hk_leB
              _ = Real.sqrt B * Real.sqrt B := (Real.mul_self_sqrt (by linarith)).symm
          exact le_of_mul_le_mul_right hle_mul hsq_pos
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd_dvd, by omega⟩, hq_le⟩)
      · intro d₁ h₁ d₂ h₂ heq
        have hd₁ := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1).1
        have hd₂ := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1).1
        have hq1_pos : 0 < k / d₁ := Nat.div_pos (Nat.le_of_dvd hk_pos hd₁) (Nat.pos_of_dvd_of_pos hd₁ hk_pos)
        have hmul : (k / d₁) * d₁ = (k / d₁) * d₂ := by
          dsimp only at heq; rw [Nat.div_mul_cancel hd₁, heq, Nat.div_mul_cancel hd₂]
        exact Nat.eq_of_mul_eq_mul_left hq1_pos hmul
    omega
  have hswap : (∑ k ∈ Finset.Ioc (Nat.floor A) (Nat.floor B), ((k.divisors.filter (· ≤ S)).card : ℝ)) =
      ∑ d ∈ Finset.Icc 1 S, (((Finset.Ioc (Nat.floor A) (Nat.floor B)).filter (fun k => d ∣ k)).card : ℝ) := by
    have h1 : ∀ k ∈ Finset.Ioc (Nat.floor A) (Nat.floor B),
        ((k.divisors.filter (· ≤ S)).card : ℝ) =
        ∑ d ∈ Finset.Icc 1 S, if d ∣ k then (1 : ℝ) else 0 := by
      intro k hk
      have hk_pos : 0 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdk, _⟩, hdS⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdk hk_pos, hdS⟩, hdk⟩
      · rintro ⟨⟨_, hdS⟩, hdk⟩; exact ⟨⟨hdk, by omega⟩, hdS⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmult_bd : ∀ d ∈ Finset.Icc 1 S,
      (((Finset.Ioc (Nat.floor A) (Nat.floor B)).filter (fun k => d ∣ k)).card : ℝ) ≤ (B - A) / (d : ℝ) + 1 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hcard : ((Finset.Ioc (Nat.floor A) (Nat.floor B)).filter (fun k => d ∣ k)).card ≤
        Nat.floor B / d - Nat.floor A / d := by
      have hinj := Finset.card_le_card_of_injOn (fun k => k / d)
        (s := (Finset.Ioc (Nat.floor A) (Nat.floor B)).filter (fun k => d ∣ k))
        (t := Finset.Ioc (Nat.floor A / d) (Nat.floor B / d))
        (fun k hk => by
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hk) with ⟨hIoc, hdk⟩
          rcases Finset.mem_Ioc.mp hIoc with ⟨hlo, hhi⟩
          refine Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hhi⟩)
          by_contra hle; push Not at hle
          have hmul : k ≤ Nat.floor A := by
            calc k = (k / d) * d := (Nat.div_mul_cancel hdk).symm
              _ ≤ (Nat.floor A / d) * d := Nat.mul_le_mul_right d hle
              _ ≤ Nat.floor A := Nat.div_mul_le_self (Nat.floor A) d
          omega)
        (fun k₁ h₁ k₂ h₂ heq => by
          have hd₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
          have hd₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
          dsimp only at heq; rw [← Nat.div_mul_cancel hd₁, heq, Nat.div_mul_cancel hd₂])
      simpa only [Nat.card_Ioc] using hinj
    have hle_r : ((Nat.floor B / d - Nat.floor A / d : ℕ) : ℝ) ≤ (B - A) / (d : ℝ) + 1 := by
      have hsub_le : Nat.floor A / d ≤ Nat.floor B / d := Nat.div_le_div_right (Nat.floor_mono hAB)
      rw [Nat.cast_sub hsub_le]
      have hB_div : ((Nat.floor B / d : ℕ) : ℝ) ≤ B / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        have h1 : ((Nat.floor B / d : ℕ) : ℝ) * (d : ℝ) ≤ (Nat.floor B : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (Nat.floor B) d
        exact h1.trans (Nat.floor_le (by linarith))
      have hA_div : A / (d : ℝ) - 1 < ((Nat.floor A / d : ℕ) : ℝ) := by
        have hlt_nat : Nat.floor A < (Nat.floor A / d + 1) * d := by
          have h1 := Nat.div_add_mod (Nat.floor A) d
          have h2 := Nat.mod_lt (Nat.floor A) (by omega : 0 < d)
          nlinarith
        have hlt_r : A < (((Nat.floor A / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
          have h1 : (Nat.floor A : ℝ) + 1 ≤ (((Nat.floor A / d + 1) * d : ℕ) : ℝ) := by
            exact_mod_cast hlt_nat
          push_cast at h1
          linarith [Nat.lt_floor_add_one A]
        have hdiv := (div_lt_iff₀ hd_pos).mpr hlt_r
        linarith
      rw [sub_div]; linarith
    exact (Nat.cast_le.mpr hcard).trans hle_r
  have hsum_le : (∑ d ∈ Finset.Icc 1 S, (((Finset.Ioc (Nat.floor A) (Nat.floor B)).filter (fun k => d ∣ k)).card : ℝ)) ≤
      (B - A) * (1 + Real.log B) + Real.sqrt B := by
    have h1 : (∑ d ∈ Finset.Icc 1 S, (((Finset.Ioc (Nat.floor A) (Nat.floor B)).filter (fun k => d ∣ k)).card : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 S, ((B - A) / (d : ℝ) + 1) := Finset.sum_le_sum hmult_bd
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, show S + 1 - 1 = S by omega,
        nsmul_eq_mul, mul_one] at h1
    have hdiv_eq : (∑ d ∈ Finset.Icc 1 S, (B - A) / (d : ℝ)) = (B - A) * ∑ d ∈ Finset.Icc 1 S, (d : ℝ)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => div_eq_mul_inv _ _)
    rw [hdiv_eq] at h1
    have hharm := ConcreteOmega27RE2Mobius.harmonic_sum_le_one_add_log (K := S) hS1
    have hlogS : Real.log (S : ℝ) ≤ Real.log B := by
      have hS_leB : (S : ℝ) ≤ B := hS_le.trans (by
        have h1 : Real.sqrt B ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq (by linarith)] at h1)
      exact Real.log_le_log (Nat.cast_pos.mpr hS1) hS_leB
    have hmul : (B - A) * (∑ d ∈ Finset.Icc 1 S, (d : ℝ)⁻¹) ≤ (B - A) * (1 + Real.log B) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  calc (∑ k ∈ Finset.Ioc (Nat.floor A) (Nat.floor B), (k.divisors.card : ℝ))
      ≤ ∑ k ∈ Finset.Ioc (Nat.floor A) (Nat.floor B), (2 * ((k.divisors.filter (· ≤ S)).card : ℝ)) :=
        Finset.sum_le_sum (fun k hk => by exact_mod_cast htau_le k hk)
    _ = 2 * ∑ k ∈ Finset.Ioc (Nat.floor A) (Nat.floor B), ((k.divisors.filter (· ≤ S)).card : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * ∑ d ∈ Finset.Icc 1 S, (((Finset.Ioc (Nat.floor A) (Nat.floor B)).filter (fun k => d ∣ k)).card : ℝ) := by
        rw [hswap]
    _ ≤ 2 * ((B - A) * (1 + Real.log B) + Real.sqrt B) := mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ ≤ 2 * (B - A) * (1 + Real.log B) + 4 * Real.sqrt B := by linarith [Real.sqrt_nonneg B]

/-- Type II sum `omega27T3` restricted to pairs `(d, r)` both coprime to `N`. -/
def omega27T3_cop (N : ℕ) (x y L : ℝ) : ℝ :=
  ∑ d ∈ (Finset.Ioc (omega27U x) (Nat.floor y)).filter (fun d => IsZRough (omega27Z L) d ∧ Nat.Coprime d N),
    ∑ r ∈ (Finset.Ioc (omega27U x) (Nat.floor y)).filter
        (fun r => IsZRough (omega27Z L) r ∧ Nat.Coprime r N ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * omega27cV (omega27U x) r * omega27GN N L (d * r)

/-- Smooth Type II sum with `1_{(x, y]}(d * r)` replaced by `trapCutoff (log x) (log y) η (log(d * r))`. -/
def omega27T3_smooth (N : ℕ) (x y L η : ℝ) : ℝ :=
  ∑ d ∈ (Finset.Ioc (omega27U x) (Nat.floor (2 * x * Real.exp η))).filter
      (fun d => IsZRough (omega27Z L) d ∧ Nat.Coprime d N),
    ∑ r ∈ (Finset.Ioc (omega27U x) (Nat.floor (2 * x * Real.exp η))).filter
        (fun r => IsZRough (omega27Z L) r ∧ Nat.Coprime r N),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * omega27cV (omega27U x) r * omega27GN N L (d * r) *
        trapCutoff (Real.log x) (Real.log y) η (Real.log ((d * r : ℕ) : ℝ))

/-- Step 2.1: Deleting non-coprime pairs `(d * r, N) > 1` from `omega27T3` costs at most `96 * L^3 * x / Z`. -/
private lemma typeII_coprime_deletion_err {N : ℕ} {x y L : ℝ}
    (hN2 : 2 ≤ N) (hL1 : 1 ≤ L) (hx4 : 4 ≤ x) (hxy : x < y) (hy2x : y ≤ 2 * x)
    (hN4x : (N : ℝ) = 4 * x) (hlogN : Real.log (N : ℝ) ≤ 2 * L)
    (hGN01 : ∀ k : ℕ, 3 * k ≤ 2 * N → 0 ≤ omega27GN N L k ∧ omega27GN N L k ≤ 1) :
    |omega27T3 N x y L - omega27T3_cop N x y L| ≤ 96 * L ^ 3 * x / omega27Z L := by
  set Z : ℝ := omega27Z L
  set U : ℕ := omega27U x
  set Yn : ℕ := Nat.floor y
  have hZ_pos : 0 < Z := Real.exp_pos _
  let All : Finset (ℕ × ℕ) :=
    ((Finset.Ioc U Yn).filter (IsZRough Z) ×ˢ (Finset.Ioc U Yn).filter (IsZRough Z)).filter
      (fun dr => Nat.floor x < dr.1 * dr.2 ∧ dr.1 * dr.2 ≤ Yn)
  let Good : Finset (ℕ × ℕ) := All.filter (fun dr => Nat.Coprime dr.1 N ∧ Nat.Coprime dr.2 N)
  let Bad : Finset (ℕ × ℕ) := All.filter (fun dr => ¬ (Nat.Coprime dr.1 N ∧ Nat.Coprime dr.2 N))
  let term : ℕ × ℕ → ℝ := fun dr =>
    ((ArithmeticFunction.moebius dr.1 : ℤ) : ℝ) * omega27cV U dr.2 * omega27GN N L (dr.1 * dr.2)
  have hT3_eq : omega27T3 N x y L = ∑ dr ∈ All, term dr := by
    symm; unfold omega27T3
    dsimp only [All]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hfilt : (Finset.Ioc U Yn).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * r ∧ d * r ≤ Yn) =
        ((Finset.Ioc U Yn).filter (IsZRough Z)).filter (fun r => Nat.floor x < d * r ∧ d * r ≤ Yn) := by
      ext r; simp only [Finset.mem_filter]; tauto
    rw [hfilt]
    exact (Finset.sum_filter _ _).symm
  have hT3cop_eq : omega27T3_cop N x y L = ∑ dr ∈ Good, term dr := by
    symm; unfold omega27T3_cop
    have hG : Good =
        ((Finset.Ioc U Yn).filter (fun d => IsZRough Z d ∧ Nat.Coprime d N) ×ˢ
         (Finset.Ioc U Yn).filter (fun r => IsZRough Z r ∧ Nat.Coprime r N)).filter
          (fun dr => Nat.floor x < dr.1 * dr.2 ∧ dr.1 * dr.2 ≤ Yn) := by
      ext ⟨d, r⟩; simp only [Good, All, Finset.mem_filter, Finset.mem_product]; tauto
    rw [hG, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hfilt : (Finset.Ioc U Yn).filter (fun r => IsZRough Z r ∧ Nat.Coprime r N ∧ Nat.floor x < d * r ∧ d * r ≤ Yn) =
        ((Finset.Ioc U Yn).filter (fun r => IsZRough Z r ∧ Nat.Coprime r N)).filter (fun r => Nat.floor x < d * r ∧ d * r ≤ Yn) := by
      ext r; simp only [Finset.mem_filter]; tauto
    rw [hfilt]
    exact (Finset.sum_filter _ _).symm
  have hdiff : omega27T3 N x y L - omega27T3_cop N x y L = ∑ dr ∈ Bad, term dr := by
    rw [hT3_eq, hT3cop_eq]
    have hsp := (Finset.sum_filter_add_sum_filter_not All (fun dr => Nat.Coprime dr.1 N ∧ Nat.Coprime dr.2 N) term).symm
    change ∑ dr ∈ All, term dr - ∑ dr ∈ Good, term dr = ∑ dr ∈ Bad, term dr
    dsimp only [Good, Bad]; linarith
  have hterm_bd : ∀ dr ∈ Bad, |term dr| ≤ 2 * L := by
    intro ⟨d, r⟩ hdr
    have hAll := (Finset.mem_filter.mp hdr).1
    rcases Finset.mem_filter.mp hAll with ⟨hprod, _, hdr_le⟩
    rcases Finset.mem_product.mp hprod with ⟨_, hr⟩
    have hr_le : (r : ℝ) ≤ (N : ℝ) := by
      have h1 : (r : ℝ) ≤ y := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2).trans (Nat.floor_le (by linarith))
      linarith
    have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
    have h3dr : 3 * (d * r) ≤ 2 * N := by
      have h1 : ((d * r : ℕ) : ℝ) ≤ 2 * x := (Nat.cast_le.mpr hdr_le).trans ((Nat.floor_le (by linarith)).trans hy2x)
      have h2 : (3 * (d * r) : ℝ) ≤ (2 * N : ℝ) := by push_cast at h1 ⊢; linarith
      exact_mod_cast h2
    have hGN := hGN01 (d * r) h3dr
    have hcV_le : omega27cV U r ≤ 2 * L :=
      (omega27cV_le_log U r).trans ((Real.log_le_log (Nat.cast_pos.mpr hr1) hr_le).trans hlogN)
    have hmu : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := abs_moebius_le_one d
    dsimp only [term]
    rw [abs_mul, abs_mul, abs_of_nonneg (omega27cV_nonneg U r), abs_of_nonneg hGN.1]
    calc _ ≤ 1 * (2 * L) * 1 := mul_le_mul (mul_le_mul hmu hcV_le (omega27cV_nonneg U r) zero_le_one) hGN.2 hGN.1 (by linarith)
      _ = 2 * L := by ring
  -- Bound `Bad.card` by union over primes `p ∈ N.primeFactors` with `Z < p`!
  let PN : Finset ℕ := N.primeFactors.filter (fun p => Z < (p : ℝ))
  let Sp : ℕ → Finset (ℕ × ℕ) := fun p => Bad.filter (fun dr => p ∣ dr.1 ∨ p ∣ dr.2)
  have hBad_sub : Bad ⊆ PN.biUnion Sp := by
    intro ⟨d, r⟩ hdr
    rcases Finset.mem_filter.mp hdr with ⟨hAll, hncop⟩
    rcases Finset.mem_filter.mp hAll with ⟨hprod, _, _⟩
    rcases Finset.mem_product.mp hprod with ⟨hd, hr⟩
    have hdR : IsZRough Z d := (Finset.mem_filter.mp hd).2
    have hrR : IsZRough Z r := (Finset.mem_filter.mp hr).2
    have hor : ¬ Nat.Coprime d N ∨ ¬ Nat.Coprime r N := by tauto
    rcases hor with hnd | hnr
    · have hne : Nat.gcd d N ≠ 1 := fun h => hnd (Nat.coprime_iff_gcd_eq_one.mpr h)
      set p := (Nat.gcd d N).minFac
      have hp : Nat.Prime p := Nat.minFac_prime hne
      have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left d N)
      have hpN : p ∣ N := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right d N)
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩, hdR p hp hpd⟩,
        Finset.mem_filter.mpr ⟨hdr, Or.inl hpd⟩⟩
    · have hne : Nat.gcd r N ≠ 1 := fun h => hnr (Nat.coprime_iff_gcd_eq_one.mpr h)
      set p := (Nat.gcd r N).minFac
      have hp : Nat.Prime p := Nat.minFac_prime hne
      have hpr : p ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left r N)
      have hpN : p ∣ N := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right r N)
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩, hrR p hp hpr⟩,
        Finset.mem_filter.mpr ⟨hdr, Or.inr hpr⟩⟩
  have hSp_card : ∀ p ∈ PN, ((Sp p).card : ℝ) ≤ 12 * L * x / Z := by
    intro p hp
    have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp_gtZ : Z < (p : ℝ) := (Finset.mem_filter.mp hp).2
    have hp_pos : 0 < p := hp_pr.pos
    have hcount_pair : ∀ (T : Finset (ℕ × ℕ)),
        (∀ ab ∈ T, 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ ab.1 * ab.2 ≤ Nat.floor (2 * x / (p : ℝ))) →
        (T.card : ℝ) ≤ 6 * L * x / Z := by
      intro T hT
      set K : ℕ := Nat.floor (2 * x / (p : ℝ))
      by_cases hK : K = 0
      · have hTe : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun ab hab => by
          have := hT ab hab; rw [hK] at this; nlinarith)
        rw [hTe]; simp; positivity
      · have hK1 : 1 ≤ K := by omega
        have hsub : T ⊆ ((Finset.Icc 1 K).sigma (fun a => Finset.Icc 1 (K / a))).image (fun s => (s.1, s.2)) := by
          intro ⟨a, b⟩ hab
          rcases hT (a, b) hab with ⟨ha1, hb1, habK⟩
          dsimp only at ha1 hb1 habK
          refine Finset.mem_image.mpr ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by nlinarith⟩,
            Finset.mem_Icc.mpr ⟨hb1, (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by rw [mul_comm]; exact habK)⟩⟩, rfl⟩
        have hc1 : (T.card : ℝ) ≤ ∑ a ∈ Finset.Icc 1 K, ((K / a : ℕ) : ℝ) := by
          have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [Finset.card_sigma] at hc
          have hI : ∀ a ∈ Finset.Icc 1 K, (Finset.Icc 1 (K / a)).card = K / a :=
            fun a _ => by rw [Nat.card_Icc, Nat.add_sub_cancel]
          rw [Finset.sum_congr rfl hI] at hc
          exact_mod_cast hc
        have hsum_le : (∑ a ∈ Finset.Icc 1 K, ((K / a : ℕ) : ℝ)) ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) := by
          have h1 : (∑ a ∈ Finset.Icc 1 K, ((K / a : ℕ) : ℝ)) ≤ ∑ a ∈ Finset.Icc 1 K, (K : ℝ) * (a : ℝ)⁻¹ :=
            Finset.sum_le_sum (fun a ha => by
              have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
              have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
              rw [← div_eq_mul_inv, le_div_iff₀ ha_pos]
              exact_mod_cast Nat.div_mul_le_self K a)
          rw [← Finset.mul_sum] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (ConcreteOmega27RE2Mobius.harmonic_sum_le_one_add_log (K := K) hK1) (Nat.cast_nonneg K))
        have hK_le : (K : ℝ) ≤ 2 * x / Z :=
          (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_left (by linarith) hZ_pos (le_of_lt hp_gtZ))
        have hK_leN : (K : ℝ) ≤ (N : ℝ) := by
          have h1 : (K : ℝ) ≤ 2 * x / (p : ℝ) := Nat.floor_le (by positivity)
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos
          have h2 : 2 * x / (p : ℝ) ≤ 2 * x := div_le_self (by linarith) hp1
          linarith
        have hlogK : 1 + Real.log (K : ℝ) ≤ 3 * L := by
          have := (Real.log_le_log (Nat.cast_pos.mpr hK1) hK_leN).trans hlogN; linarith
        calc (T.card : ℝ) ≤ (K : ℝ) * (1 + Real.log (K : ℝ)) := hc1.trans hsum_le
          _ ≤ (2 * x / Z) * (3 * L) := mul_le_mul hK_le hlogK (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK1)]) (by positivity)
          _ = 6 * L * x / Z := by ring
    let S1 := (Sp p).filter (fun dr => p ∣ dr.1)
    let S2 := (Sp p).filter (fun dr => p ∣ dr.2)
    have hSp_sub : Sp p ⊆ S1 ∪ S2 := fun dr hdr => by
      rcases (Finset.mem_filter.mp hdr).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdr, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdr, h2⟩)
    have hS1_le : (S1.card : ℝ) ≤ 6 * L * x / Z := by
      let T1 := S1.image (fun dr : ℕ × ℕ => (dr.1 / p, dr.2))
      have hinj1 : S1.card = T1.card := (Finset.card_image_of_injOn (fun x₁ h₁ x₂ h₂ heq => by
        rcases x₁ with ⟨d₁, r₁⟩; rcases x₂ with ⟨d₂, r₂⟩
        dsimp only at heq
        have hd₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have hd₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        have hfst : d₁ / p = d₂ / p := congrArg Prod.fst heq
        have hsnd : r₁ = r₂ := congrArg Prod.snd heq
        exact Prod.ext (by rw [← Nat.div_mul_cancel hd₁, hfst, Nat.div_mul_cancel hd₂]) hsnd)).symm
      rw [hinj1]
      refine hcount_pair T1 (fun ab hab => ?_)
      rcases Finset.mem_image.mp hab with ⟨⟨d, r⟩, hdr, rfl⟩
      have hpd := (Finset.mem_filter.mp hdr).2
      have hAll := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hdr).1).1).1
      rcases Finset.mem_filter.mp hAll with ⟨hprod, _, hdr_le⟩
      rcases Finset.mem_product.mp hprod with ⟨hd, hr⟩
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega
      have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
      have hdp1 : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp_pos
      have hmul_le : ((d / p * r : ℕ) : ℝ) ≤ 2 * x / (p : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hp_pos)]
        have heq : (d / p * r) * p = d * r := by
          calc (d / p * r) * p = (d / p * p) * r := by ring
            _ = d * r := by rw [Nat.div_mul_cancel hpd]
        have h1 : ((d / p * r : ℕ) : ℝ) * (p : ℝ) = ((d * r : ℕ) : ℝ) := by exact_mod_cast heq
        rw [h1]
        exact (Nat.cast_le.mpr hdr_le).trans ((Nat.floor_le (by linarith)).trans hy2x)
      exact ⟨hdp1, hr1, (Nat.le_floor_iff (by positivity)).mpr hmul_le⟩
    have hS2_le : (S2.card : ℝ) ≤ 6 * L * x / Z := by
      let T2 := S2.image (fun dr : ℕ × ℕ => (dr.1, dr.2 / p))
      have hinj2 : S2.card = T2.card := (Finset.card_image_of_injOn (fun x₁ h₁ x₂ h₂ heq => by
        rcases x₁ with ⟨d₁, r₁⟩; rcases x₂ with ⟨d₂, r₂⟩
        dsimp only at heq
        have hr₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have hr₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        have hfst : d₁ = d₂ := congrArg Prod.fst heq
        have hsnd : r₁ / p = r₂ / p := congrArg Prod.snd heq
        exact Prod.ext hfst (by rw [← Nat.div_mul_cancel hr₁, hsnd, Nat.div_mul_cancel hr₂]))).symm
      rw [hinj2]
      refine hcount_pair T2 (fun ab hab => ?_)
      rcases Finset.mem_image.mp hab with ⟨⟨d, r⟩, hdr, rfl⟩
      have hpr := (Finset.mem_filter.mp hdr).2
      have hAll := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hdr).1).1).1
      rcases Finset.mem_filter.mp hAll with ⟨hprod, _, hdr_le⟩
      rcases Finset.mem_product.mp hprod with ⟨hd, hr⟩
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega
      have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
      have hrp1 : 1 ≤ r / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpr) hp_pos
      have hmul_le : ((d * (r / p) : ℕ) : ℝ) ≤ 2 * x / (p : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hp_pos)]
        have heq : (d * (r / p)) * p = d * r := by
          calc (d * (r / p)) * p = d * (r / p * p) := by ring
            _ = d * r := by rw [Nat.div_mul_cancel hpr]
        have h1 : ((d * (r / p) : ℕ) : ℝ) * (p : ℝ) = ((d * r : ℕ) : ℝ) := by exact_mod_cast heq
        rw [h1]
        exact (Nat.cast_le.mpr hdr_le).trans ((Nat.floor_le (by linarith)).trans hy2x)
      exact ⟨hd1, hrp1, (Nat.le_floor_iff (by positivity)).mpr hmul_le⟩
    have hc_le : ((Sp p).card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hSp_sub).trans (Finset.card_union_le S1 S2)
    have h12 : 6 * L * x / Z + 6 * L * x / Z = 12 * L * x / Z := by ring
    linarith
  have hPN_card : (PN.card : ℝ) ≤ 4 * L := by
    have h1 : (PN.card : ℝ) ≤ (N.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    exact h1.trans ((primeFactors_card_le_two_log (by omega : 1 ≤ N)).trans (by linarith))
  have hBad_card : (Bad.card : ℝ) ≤ 48 * L ^ 2 * x / Z := by
    have h1 : (Bad.card : ℝ) ≤ ∑ p ∈ PN, ((Sp p).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
    calc (Bad.card : ℝ) ≤ ∑ p ∈ PN, (12 * L * x / Z) := h1.trans (Finset.sum_le_sum hSp_card)
      _ = (PN.card : ℝ) * (12 * L * x / Z) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * L) * (12 * L * x / Z) := mul_le_mul_of_nonneg_right hPN_card (by positivity)
      _ = 48 * L ^ 2 * x / Z := by ring
  rw [hdiff]
  calc |∑ dr ∈ Bad, term dr|
      ≤ ∑ dr ∈ Bad, |term dr| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _dr ∈ Bad, (2 * L) := Finset.sum_le_sum hterm_bd
    _ = (Bad.card : ℝ) * (2 * L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (48 * L ^ 2 * x / Z) * (2 * L) := mul_le_mul_of_nonneg_right hBad_card (by linarith)
    _ = 96 * L ^ 3 * x / Z := by ring

/-- Step 2.2: Replacing the sharp cutoff `1_{(x, y]}(d * r)` by `trapCutoff (log x) (log y) η (log(d * r))`
costs at most `60 * L^2 * η * x + 32 * L * √x`. -/
private lemma typeII_smoothing_err {N : ℕ} {x y L η : ℝ}
    (hL1 : 1 ≤ L) (hx4 : 4 ≤ x) (hxy : x < y) (hy2x : y ≤ 2 * x)
    (hN4x : (N : ℝ) = 4 * x) (hlogN : Real.log (N : ℝ) ≤ 2 * L)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    (hGN01 : ∀ k : ℕ, 3 * k ≤ 2 * N → 0 ≤ omega27GN N L k ∧ omega27GN N L k ≤ 1) :
    |omega27T3_cop N x y L - omega27T3_smooth N x y L η| ≤
      60 * L ^ 2 * η * x + 32 * L * Real.sqrt x := by
  set Z : ℝ := omega27Z L
  set U : ℕ := omega27U x
  set X_hi : ℝ := 2 * x * Real.exp η
  have hy_pos : 0 < y := by linarith
  have hexp_le : Real.exp η ≤ 1 + (5 / 4 : ℝ) * η := by
    have h1 := Real.exp_bound (x := η) (n := 2) (by rw [abs_of_pos hη_pos]; linarith) (by norm_num)
    have hsum : (∑ m ∈ Finset.range 2, η ^ m / (m.factorial : ℝ)) = 1 + η := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [hsum, abs_le] at h1
    have hrem : |η| ^ 2 * ((2 : ℕ) + 1) / ((Nat.factorial 2 : ℕ) * (2 : ℕ)) ≤ (1 / 4 : ℝ) * η := by
      rw [abs_of_pos hη_pos]; norm_num; nlinarith
    linarith [h1.2]
  have hXhi_le3x : X_hi ≤ 3 * x := by dsimp only [X_hi]; nlinarith
  have hXhi_le_83 : X_hi ≤ 8 * x / 3 := by dsimp only [X_hi]; nlinarith
  have hy_le_Xhi : y ≤ X_hi := by
    have h1 : (1 : ℝ) ≤ Real.exp η := Real.one_le_exp (le_of_lt hη_pos)
    dsimp only [X_hi]; nlinarith
  set S_box := (Finset.Ioc U (Nat.floor X_hi)).filter (fun m => IsZRough Z m ∧ Nat.Coprime m N)
  let ind : ℕ × ℕ → ℝ := fun dr => if Nat.floor x < dr.1 * dr.2 ∧ dr.1 * dr.2 ≤ Nat.floor y then 1 else 0
  let w : ℕ × ℕ → ℝ := fun dr => ((ArithmeticFunction.moebius dr.1 : ℤ) : ℝ) * omega27cV U dr.2 * omega27GN N L (dr.1 * dr.2)
  let tr : ℕ × ℕ → ℝ := fun dr => trapCutoff (Real.log x) (Real.log y) η (Real.log ((dr.1 * dr.2 : ℕ) : ℝ))
  have hcop_eq : omega27T3_cop N x y L = ∑ dr ∈ S_box ×ˢ S_box, w dr * ind dr := by
    unfold omega27T3_cop
    rw [Finset.sum_product]
    have hsub : (Finset.Ioc U (Nat.floor y)).filter (fun m => IsZRough Z m ∧ Nat.Coprime m N) ⊆ S_box := by
      intro m hm; rcases Finset.mem_filter.mp hm with ⟨hI, hR⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hI).1, (Finset.mem_Ioc.mp hI).2.trans (Nat.floor_mono hy_le_Xhi)⟩, hR⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun d hd => ?_)
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega
      have hfilt : (Finset.Ioc U (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.Coprime r N ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y) =
          S_box.filter (fun r => Nat.floor x < d * r ∧ d * r ≤ Nat.floor y) := by
        ext r; simp only [S_box, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hr1, hry⟩, hR, hcop, hlo, hhi⟩
          exact ⟨⟨⟨hr1, hry.trans (Nat.floor_mono hy_le_Xhi)⟩, hR, hcop⟩, hlo, hhi⟩
        · rintro ⟨⟨⟨hr1, _⟩, hR, hcop⟩, hlo, hhi⟩
          have hry : r ≤ Nat.floor y := (Nat.le_mul_of_pos_left r (by omega : 0 < d)).trans hhi
          exact ⟨⟨hr1, hry⟩, hR, hcop, hlo, hhi⟩
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => by dsimp only [w, ind]; split_ifs <;> ring)
    · intro d hd hnot
      refine Finset.sum_eq_zero (fun r hr => ?_)
      have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
      have hgt : Nat.floor y < d := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1, hle⟩, (Finset.mem_filter.mp hd).2⟩)
      have hgt_prod : ¬ (Nat.floor x < d * r ∧ d * r ≤ Nat.floor y) := by
        rintro ⟨_, hle⟩; have : d ≤ d * r := Nat.le_mul_of_pos_right d hr1; omega
      dsimp only [ind]; rw [if_neg hgt_prod, mul_zero]
  have hsm_eq : omega27T3_smooth N x y L η = ∑ dr ∈ S_box ×ˢ S_box, w dr * tr dr := by
    unfold omega27T3_smooth; rw [Finset.sum_product]
  rw [hcop_eq, hsm_eq, ← Finset.sum_sub_distrib]
  -- Only pairs with `d * r ∈ Strip₁ ∪ Strip₂` have `ind dr ≠ tr dr`!
  let Strip₁ := Finset.Ioc (Nat.floor (x * Real.exp (-η))) (Nat.floor x)
  let Strip₂ := Finset.Ioc (Nat.floor y) (Nat.floor (y * Real.exp η))
  let Bdr := (S_box ×ˢ S_box).filter (fun dr => dr.1 * dr.2 ∈ Strip₁ ∪ Strip₂)
  have hzero_out : ∀ dr ∈ S_box ×ˢ S_box, dr ∉ Bdr → w dr * ind dr - w dr * tr dr = 0 := by
    intro ⟨d, r⟩ hdr hnot
    have hnot_strip : d * r ∉ Strip₁ ∪ Strip₂ := fun h => hnot (Finset.mem_filter.mpr ⟨hdr, h⟩)
    rcases Finset.mem_product.mp hdr with ⟨hd, hr⟩
    have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega
    have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
    have hdr_pos : (0 : ℝ) < ((d * r : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    have hEq : ind (d, r) = tr (d, r) := by
      dsimp only [ind, tr]
      by_cases hmid : Nat.floor x < d * r ∧ d * r ≤ Nat.floor y
      · rw [if_pos hmid]
        have hlo : x < ((d * r : ℕ) : ℝ) := (Nat.floor_lt (by linarith)).mp hmid.1
        have hhi : ((d * r : ℕ) : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).mp hmid.2
        symm
        exact trapCutoff_eq_one_of_mem hη_pos (Real.log_le_log (by linarith) (le_of_lt hlo))
          (Real.log_le_log hdr_pos hhi)
      · rw [if_neg hmid]
        rcases le_or_gt (d * r) (Nat.floor x) with hle_x | hgt_x
        · have hle_low : d * r ≤ Nat.floor (x * Real.exp (-η)) := by
            by_contra hgt; push Not at hgt
            exact hnot_strip (Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hgt, hle_x⟩))
          have hle_r : ((d * r : ℕ) : ℝ) ≤ x * Real.exp (-η) :=
            (Nat.le_floor_iff (by positivity)).mp hle_low
          have hlog_le : Real.log ((d * r : ℕ) : ℝ) ≤ Real.log x - η := by
            have h1 := Real.log_le_log hdr_pos hle_r
            rw [Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
            linarith
          exact (trapCutoff_eq_zero_of_le hη_pos hlog_le).symm
        · have hgt_y : Nat.floor y < d * r := by omega
          have hgt_hi : Nat.floor (y * Real.exp η) < d * r := by
            by_contra hle; push Not at hle
            exact hnot_strip (Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨hgt_y, hle⟩))
          have hgt_r : y * Real.exp η < ((d * r : ℕ) : ℝ) :=
            (Nat.floor_lt (by positivity)).mp hgt_hi
          have hlog_ge : Real.log y + η ≤ Real.log ((d * r : ℕ) : ℝ) := by
            have h1 := Real.log_le_log (by positivity) (le_of_lt hgt_r)
            rw [Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
            linarith
          exact (trapCutoff_eq_zero_of_ge hη_pos hlog_ge).symm
    rw [hEq, sub_self]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_out]
  -- Bound each term in `Bdr` by `2 * L`, then group by `k = d * r ∈ Strip₁ ∪ Strip₂`!
  have hpt : ∀ dr ∈ Bdr, |w dr * ind dr - w dr * tr dr| ≤ 2 * L := by
    intro ⟨d, r⟩ hdr
    rcases Finset.mem_filter.mp hdr with ⟨hprod, hmem⟩
    rcases Finset.mem_product.mp hprod with ⟨_, hr⟩
    have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
    have hr_leN : (r : ℝ) ≤ (N : ℝ) := by
      have h1 : (r : ℝ) ≤ X_hi := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2).trans (Nat.floor_le (by positivity))
      linarith
    have hdr_le : ((d * r : ℕ) : ℝ) ≤ X_hi := by
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact ((Nat.cast_le.mpr (Finset.mem_Ioc.mp h1).2).trans (Nat.floor_le (by linarith))).trans (by linarith)
      · exact (Nat.cast_le.mpr (Finset.mem_Ioc.mp h2).2).trans ((Nat.floor_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right hy2x (le_of_lt (Real.exp_pos _))))
    have h3dr : 3 * (d * r) ≤ 2 * N := by
      have h1 : (3 * (d * r) : ℝ) ≤ (2 * N : ℝ) := by push_cast at hdr_le ⊢; linarith
      exact_mod_cast h1
    have hGN := hGN01 (d * r) h3dr
    have hcV : omega27cV U r ≤ 2 * L :=
      (omega27cV_le_log U r).trans ((Real.log_le_log (Nat.cast_pos.mpr hr1) hr_leN).trans hlogN)
    have hmu : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := abs_moebius_le_one d
    have hw : |w (d, r)| ≤ 2 * L := by
      dsimp only [w]; rw [abs_mul, abs_mul, abs_of_nonneg (omega27cV_nonneg U r), abs_of_nonneg hGN.1]
      calc _ ≤ 1 * (2 * L) * 1 := mul_le_mul (mul_le_mul hmu hcV (omega27cV_nonneg U r) zero_le_one) hGN.2 hGN.1 (by linarith)
        _ = 2 * L := by ring
    have hdiff1 : |ind (d, r) - tr (d, r)| ≤ 1 := by
      have ht0 := trapCutoff_nonneg (Real.log x) (Real.log y) η (Real.log ((d * r : ℕ) : ℝ))
      have ht1 := trapCutoff_le_one (Real.log x) (Real.log y) η (Real.log ((d * r : ℕ) : ℝ))
      dsimp only [ind, tr] at ht0 ht1 ⊢
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    rw [← mul_sub, abs_mul]
    calc |w (d, r)| * |ind (d, r) - tr (d, r)| ≤ (2 * L) * 1 := mul_le_mul hw hdiff1 (abs_nonneg _) (by linarith)
      _ = 2 * L := mul_one _
  have hBdr_card : (Bdr.card : ℝ) ≤ ∑ k ∈ Strip₁ ∪ Strip₂, (k.divisors.card : ℝ) := by
    have hfib : Bdr.card = ∑ k ∈ Strip₁ ∪ Strip₂, (Bdr.filter (fun dr => dr.1 * dr.2 = k)).card := by
      rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hne (h1.symm.trans h2)))]
      congr 1; ext dr; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hdr; exact ⟨dr.1 * dr.2, (Finset.mem_filter.mp hdr).2, hdr, rfl⟩
      · rintro ⟨_, _, hdr, _⟩; exact hdr
    rw [hfib]; push_cast
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk_pos : 0 < k := by
      rcases Finset.mem_union.mp hk with h1 | h2
      · have := (Finset.mem_Ioc.mp h1).1; omega
      · have := (Finset.mem_Ioc.mp h2).1; omega
    have hc : (Bdr.filter (fun dr => dr.1 * dr.2 = k)).card ≤ k.divisors.card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro ⟨d, r⟩ hdr
        have heq := (Finset.mem_filter.mp (Finset.mem_coe.mp hdr)).2
        exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨r, heq.symm⟩, by omega⟩)
      · intro ⟨d₁, r₁⟩ h₁ ⟨d₂, r₂⟩ h₂ hfst; dsimp only at hfst
        have heq₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have heq₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        dsimp only at heq₁ heq₂
        have hd1_pos : 0 < d₁ :=
          Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at heq₁; omega)
        exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hd1_pos (by rw [heq₁, ← heq₂, hfst]))
    exact_mod_cast hc
  have hS1 := sum_divisor_Ioc_le (A := x * Real.exp (-η)) (B := x) (by positivity)
    (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.mpr (by linarith))) (by linarith)
  have hS2 := sum_divisor_Ioc_le (A := y) (B := y * Real.exp η) (by linarith)
    (le_mul_of_one_le_right (by linarith) (Real.one_le_exp (le_of_lt hη_pos))) (by nlinarith [Real.one_le_exp (le_of_lt hη_pos)])
  have hdiff1 : x - x * Real.exp (-η) ≤ η * x := by
    have h1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    nlinarith
  have hdiff2 : y * Real.exp η - y ≤ 4 * η * x := by nlinarith
  have hlog_x : 1 + Real.log x ≤ 3 * L := by
    have h1 := (Real.log_le_log (by linarith) (by linarith : x ≤ (N : ℝ))).trans hlogN; linarith
  have hlog_y : 1 + Real.log (y * Real.exp η) ≤ 3 * L := by
    have h1 : y * Real.exp η ≤ (N : ℝ) := by linarith [mul_le_mul_of_nonneg_right hy2x (le_of_lt (Real.exp_pos η))]
    have h2 := (Real.log_le_log (by positivity) h1).trans hlogN; linarith
  have hsq_y : Real.sqrt (y * Real.exp η) ≤ 2 * Real.sqrt x := by
    have h1 : y * Real.exp η ≤ 4 * x := by linarith [mul_le_mul_of_nonneg_right hy2x (le_of_lt (Real.exp_pos η))]
    calc Real.sqrt (y * Real.exp η) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (2 ^ 2) * Real.sqrt x := by rw [Real.sqrt_mul (by norm_num)]; norm_num
      _ = 2 * Real.sqrt x := by rw [Real.sqrt_sq (by norm_num)]
  have hStrip_sum : (∑ k ∈ Strip₁ ∪ Strip₂, (k.divisors.card : ℝ)) ≤ 30 * L * η * x + 16 * Real.sqrt x := by
    have hu : (∑ k ∈ Strip₁ ∪ Strip₂, (k.divisors.card : ℝ)) ≤
        (∑ k ∈ Strip₁, (k.divisors.card : ℝ)) + (∑ k ∈ Strip₂, (k.divisors.card : ℝ)) := by
      have h1 := Finset.sum_union_inter (s₁ := Strip₁) (s₂ := Strip₂) (f := fun k => (k.divisors.card : ℝ))
      have h2 : 0 ≤ ∑ k ∈ Strip₁ ∩ Strip₂, (k.divisors.card : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      linarith
    have h1 : 2 * (x - x * Real.exp (-η)) * (1 + Real.log x) ≤ 6 * L * η * x := by
      have := mul_le_mul hdiff1 hlog_x (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ x by linarith)]) (by positivity)
      linarith
    have h2 : 2 * (y * Real.exp η - y) * (1 + Real.log (y * Real.exp η)) ≤ 24 * L * η * x := by
      have hlog_nn : 0 ≤ 1 + Real.log (y * Real.exp η) := by
        have h1' : (1 : ℝ) ≤ y * Real.exp η := by nlinarith [Real.one_le_exp (le_of_lt hη_pos)]
        linarith [Real.log_nonneg h1']
      have := mul_le_mul hdiff2 hlog_y hlog_nn (by positivity)
      linarith
    linarith [Real.sqrt_nonneg x]
  calc |∑ dr ∈ Bdr, (w dr * ind dr - w dr * tr dr)|
      ≤ ∑ dr ∈ Bdr, |w dr * ind dr - w dr * tr dr| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _dr ∈ Bdr, (2 * L) := Finset.sum_le_sum hpt
    _ = (Bdr.card : ℝ) * (2 * L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (30 * L * η * x + 16 * Real.sqrt x) * (2 * L) := mul_le_mul_of_nonneg_right (hBdr_card.trans hStrip_sum) (by linarith)
    _ = 60 * L ^ 2 * η * x + 32 * L * Real.sqrt x := by ring

/-- Unconditional pointwise bound `0 ≤ omega27GN N L k ≤ 27` for every `k : ℕ`:
if `G_N(k) > 0`, then `N - k` has exactly 27 prime factors with multiplicity, and `a ↦ (N - k) / a`
injects active marks into `(N - k).primeFactors`. -/
lemma omega27GN_nonneg_and_le_27 (N : ℕ) (L : ℝ) (k : ℕ) :
    0 ≤ omega27GN N L k ∧ omega27GN N L k ≤ 27 := by
  let S := (omega27MarkSet N L).filter (fun a => k < N ∧ a ∣ (N - k) ∧ Nat.Prime ((N - k) / a))
  have hGN_eq : omega27GN N L k = (S.card : ℝ) := by
    unfold omega27GN; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hGN_eq]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  by_cases hS : S.Nonempty
  · rcases hS with ⟨a₀, ha₀⟩
    rcases Finset.mem_filter.mp ha₀ with ⟨ha₀_mem, hkN, hdvd₀, hpr₀⟩
    have ha₀_len := (mem_omega27MarkSet_cardFactors ha₀_mem).2
    have hNk_pos : 0 < N - k := by omega
    have ha₀_ne : a₀ ≠ 0 := by intro h0; rw [h0, zero_dvd_iff] at hdvd₀; omega
    have hNk_eq : N - k = a₀ * ((N - k) / a₀) := (Nat.mul_div_cancel' hdvd₀).symm
    have hNk_len : (N - k).primeFactorsList.length = 27 := by
      have hperm := Nat.perm_primeFactorsList_mul ha₀_ne hpr₀.ne_zero
      rw [hNk_eq, hperm.length_eq, List.length_append, ha₀_len, Nat.primeFactorsList_prime hpr₀, List.length_singleton]
    have hcard_le : S.card ≤ (N - k).primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun a => (N - k) / a) ?_ ?_
      · intro a ha
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp ha) with ⟨_, _, hdvd, hpr⟩
        exact Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr ⟨hpr, Nat.div_dvd_of_dvd hdvd, by omega⟩)
      · intro a₁ h₁ a₂ h₂ heq
        have hd₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2.2.1
        have hd₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2.2.1
        have hp₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2.2.2.pos
        have hmul : a₁ * ((N - k) / a₁) = a₂ * ((N - k) / a₁) := by
          dsimp only at heq; rw [Nat.mul_div_cancel' hd₁, heq, Nat.mul_div_cancel' hd₂]
        exact Nat.eq_of_mul_eq_mul_right hp₁ hmul
    have hpf_le : (N - k).primeFactors.card ≤ (N - k).primeFactorsList.length := by
      rw [Nat.primeFactors]; exact List.toFinset_card_le _
    exact_mod_cast hcard_le.trans (hpf_le.trans (le_of_eq hNk_len))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- Step 2.3: For a single dyadic box `(M, N₂)` and single dyadic mark scale `Y = 2^j_Y`,
Cauchy–Schwarz over primes `h ≤ N / Y` plus `Q_Y_sgn` gives `‖B_{box, Y}‖ ≤ √(320 * C_RE) * x * L^(-3.1)`. -/
private lemma typeII_box_B_Y_bound {N M₁ M₂ N₁ N₂_hi : ℕ} {M N₂ Y x L C_RE : ℝ}
    (hL10 : 10 ≤ L) (hx4 : 4 ≤ x) (hN4x : (N : ℝ) = 4 * x) (hx_exp : Real.exp L = x)
    (hY1 : 1 ≤ Y) (hY_le : Y ≤ Real.exp (L / 2))
    (hC_RE_nn : 0 ≤ C_RE)
    (hM_eq : M = (M₁ : ℝ)) (hN2_eq : N₂ = (N₁ : ℝ))
    (hM2_le : M₂ ≤ 2 * M₁) (hN2_le : N₂_hi ≤ 2 * N₁)
    (hMN_le : M * N₂ ≤ (N : ℝ))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hband_mass : ∀ i : Fin 26, (1 : ℝ) / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1)
    (α β : ℕ → ℂ)
    (hα_supp : ∀ m : ℕ, α m ≠ 0 → M₁ < m ∧ m ≤ M₂)
    (hβ_supp : ∀ n : ℕ, β n ≠ 0 → N₁ < n ∧ n ≤ N₂_hi)
    (hQ_bd : ‖Q_Y_sgn N M N₂ Y L α β‖ ≤ C_RE * (M * N₂) * Y * L ^ (-(5.2 : ℝ))) :
    ‖∑ d ∈ Finset.Ioc M₁ M₂, ∑ r ∈ Finset.Ioc N₁ N₂_hi,
      α d * β r * ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
        (if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then (1 : ℂ) else 0)‖ ≤
    Real.sqrt (320 * C_RE) * x * L ^ (-(3.1 : ℝ)) := by
  have hY_pos : 0 < Y := by linarith
  have hL_pos : 0 < L := by linarith
  let P_Y : Finset ℕ := (Finset.Icc 2 (Nat.floor ((N : ℝ) / Y))).filter Nat.Prime
  -- Swap sum to outer sum over primes `h ∈ P_Y`!
  have hswap :
      (∑ d ∈ Finset.Ioc M₁ M₂, ∑ r ∈ Finset.Ioc N₁ N₂_hi,
        α d * β r * ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
          (if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then (1 : ℂ) else 0)) =
      ∑ h ∈ P_Y, ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)), ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
          if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (h : ℤ) then α m * β n else 0 := by
    have hM_sub : Finset.Ioc M₁ M₂ ⊆ Finset.Icc 1 (Nat.floor (2 * M)) := by
      intro m hm; rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩
      refine Finset.mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff (by rw [hM_eq]; positivity)).mpr ?_⟩
      rw [hM_eq]; exact_mod_cast h2.trans hM2_le
    have hN_sub : Finset.Ioc N₁ N₂_hi ⊆ Finset.Icc 1 (Nat.floor (2 * N₂)) := by
      intro n hn; rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩
      refine Finset.mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff (by rw [hN2_eq]; positivity)).mpr ?_⟩
      rw [hN2_eq]; exact_mod_cast h2.trans hN2_le
    have hext1 : ∀ d ∈ Finset.Icc 1 (Nat.floor (2 * M)), ∀ r ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
        α d * β r * (∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
          (if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then (1 : ℂ) else 0)) =
        ∑ h ∈ P_Y, ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
          (if (N : ℤ) - (d : ℤ) * (r : ℤ) = (a : ℤ) * (h : ℤ) then α d * β r else 0) := by
      intro d _ r _
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha2 : 2 ≤ a := (mem_omega27MarkSet_props (by linarith) hP_disj ha).2.2.1
      by_cases hpsi : concretePsi0 ((a : ℝ) / Y) = 0
      · simp [hpsi]
      · have hgt1 : 1 < (a : ℝ) / Y := by
          by_contra hle; exact hpsi (concretePsi0_eq_zero_of_not_mem (fun h => hle h.1))
        have ha_gtY : Y < (a : ℝ) := (one_lt_div hY_pos).mp hgt1
        rw [← Finset.mul_sum]
        have hmul_c : α d * β r * (((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
            if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then (1 : ℂ) else 0) =
            ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
            (if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then α d * β r else 0) := by
          split_ifs <;> ring
        rw [hmul_c]; congr 1
        by_cases hcond : d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a)
        · rw [if_pos hcond]
          set h₀ := (N - d * r) / a
          have hh0_pr : Nat.Prime h₀ := hcond.2.2
          have hh0_eq : (N : ℤ) - (d : ℤ) * (r : ℤ) = (a : ℤ) * (h₀ : ℤ) := by
            have h1 : a * h₀ = N - d * r := Nat.mul_div_cancel' hcond.2.1
            have h2 : (a : ℤ) * (h₀ : ℤ) = ((N - d * r : ℕ) : ℤ) := by exact_mod_cast h1
            rw [Nat.cast_sub (le_of_lt hcond.1), Nat.cast_mul] at h2; exact h2.symm
          have hh0_mem : h₀ ∈ P_Y := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh0_pr.two_le, ?_⟩, hh0_pr⟩
            refine (Nat.le_floor_iff (by positivity)).mpr ?_
            have h1 : (a : ℝ) * (h₀ : ℝ) ≤ (N : ℝ) := by
              have : a * h₀ ≤ N := by rw [Nat.mul_div_cancel' hcond.2.1]; omega
              exact_mod_cast this
            rw [le_div_iff₀ hY_pos]
            calc (h₀ : ℝ) * Y ≤ (h₀ : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt ha_gtY) (Nat.cast_nonneg _)
              _ = (a : ℝ) * (h₀ : ℝ) := mul_comm _ _
              _ ≤ (N : ℝ) := h1
          symm
          rw [Finset.sum_eq_single h₀]
          · rw [if_pos hh0_eq]
          · intro h _ hne
            rw [if_neg]; intro heq
            have hmul : (a : ℤ) * (h : ℤ) = (a : ℤ) * (h₀ : ℤ) := heq.symm.trans hh0_eq
            have heqz : (h : ℤ) = (h₀ : ℤ) := mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) hmul
            exact hne (Int.ofNat.inj heqz)
          · intro hnot; exact absurd hh0_mem hnot
        · rw [if_neg hcond]; symm
          refine Finset.sum_eq_zero (fun h hh => ?_)
          rw [if_neg]; intro heq
          have hh_pr : Nat.Prime h := (Finset.mem_filter.mp hh).2
          have hpos_ah : (0 : ℤ) < (a : ℤ) * (h : ℤ) := by
            have : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha2
            have : (2 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh_pr.two_le
            nlinarith
          have hdr_lt : d * r < N := by
            have : ((d * r : ℕ) : ℤ) < (N : ℤ) := by push_cast; linarith
            exact_mod_cast this
          have hmul_nat : N - d * r = a * h := by
            have h1 : ((N - d * r : ℕ) : ℤ) = ((a * h : ℕ) : ℤ) := by
              rw [Nat.cast_sub (le_of_lt hdr_lt), Nat.cast_mul, Nat.cast_mul]; exact heq
            exact Int.ofNat.inj h1
          have hdvd : a ∣ (N - d * r) := ⟨h, hmul_nat⟩
          have hdiv : (N - d * r) / a = h := by rw [hmul_nat, Nat.mul_div_cancel_left h (by omega)]
          exact hcond ⟨hdr_lt, hdvd, hdiv.symm ▸ hh_pr⟩
    have hzero_d : ∀ d ∈ Finset.Icc 1 (Nat.floor (2 * M)), d ∉ Finset.Ioc M₁ M₂ →
        (∑ r ∈ Finset.Icc 1 (Nat.floor (2 * N₂)), α d * β r *
          ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
            (if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then (1 : ℂ) else 0)) = 0 := by
      intro d _ hd_not
      have hα0 : α d = 0 := by
        by_contra hne; exact hd_not (Finset.mem_Ioc.mpr (hα_supp d hne))
      simp [hα0]
    have hzero_r : ∀ d ∈ Finset.Ioc M₁ M₂, ∀ r ∈ Finset.Icc 1 (Nat.floor (2 * N₂)), r ∉ Finset.Ioc N₁ N₂_hi →
        α d * β r * (∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
          (if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then (1 : ℂ) else 0)) = 0 := by
      intro _ _ r _ hr_not
      have hβ0 : β r = 0 := by
        by_contra hne; exact hr_not (Finset.mem_Ioc.mpr (hβ_supp r hne))
      simp [hβ0]
    calc _ = ∑ d ∈ Finset.Ioc M₁ M₂, ∑ r ∈ Finset.Icc 1 (Nat.floor (2 * N₂)), _ :=
            Finset.sum_congr rfl (fun d hd => Finset.sum_subset hN_sub (hzero_r d hd))
      _ = ∑ d ∈ Finset.Icc 1 (Nat.floor (2 * M)), ∑ r ∈ Finset.Icc 1 (Nat.floor (2 * N₂)), _ :=
            Finset.sum_subset hM_sub hzero_d
      _ = ∑ d ∈ Finset.Icc 1 (Nat.floor (2 * M)), ∑ r ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
            ∑ h ∈ P_Y, ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
              (if (N : ℤ) - (d : ℤ) * (r : ℤ) = (a : ℤ) * (h : ℤ) then α d * β r else 0) :=
            Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun r hr => hext1 d hd r hr))
      _ = ∑ d ∈ Finset.Icc 1 (Nat.floor (2 * M)), ∑ h ∈ P_Y, ∑ r ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
            ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
              (if (N : ℤ) - (d : ℤ) * (r : ℤ) = (a : ℤ) * (h : ℤ) then α d * β r else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ h ∈ P_Y, ∑ d ∈ Finset.Icc 1 (Nat.floor (2 * M)), ∑ r ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
            ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
              (if (N : ℤ) - (d : ℤ) * (r : ℤ) = (a : ℤ) * (h : ℤ) then α d * β r else 0) := Finset.sum_comm
      _ = ∑ h ∈ P_Y, ∑ d ∈ Finset.Icc 1 (Nat.floor (2 * M)), ∑ a ∈ omega27MarkSet N L,
            ∑ r ∈ Finset.Icc 1 (Nat.floor (2 * N₂)), ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
              (if (N : ℤ) - (d : ℤ) * (r : ℤ) = (a : ℤ) * (h : ℤ) then α d * β r else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
      _ = ∑ h ∈ P_Y, ∑ a ∈ omega27MarkSet N L, ∑ d ∈ Finset.Icc 1 (Nat.floor (2 * M)),
            ∑ r ∈ Finset.Icc 1 (Nat.floor (2 * N₂)), ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
              (if (N : ℤ) - (d : ℤ) * (r : ℤ) = (a : ℤ) * (h : ℤ) then α d * β r else 0) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ h ∈ P_Y, ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)), ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
              if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (h : ℤ) then α m * β n else 0 :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)))
  rw [hswap]
  let Fh : ℤ → ℂ := fun h => ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
    ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)), ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
      if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h then α m * β n else 0
  have hQ_ge : (∑ h ∈ P_Y, ‖Fh (h : ℤ)‖ ^ 2) ≤ ‖Q_Y_sgn N M N₂ Y L α β‖ := by
    have hV_ge1 : (1 : ℝ) ≤ (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ :=
        Finset.one_le_prod (fun i _ => (one_le_inv₀ (by linarith [(hband_mass i).1])).mpr (le_of_lt (hband_mass i).2))
      nlinarith
    have hQ_eq : ‖Q_Y_sgn N M N₂ Y L α β‖ =
        (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 * ∑ h ∈ hRange N M N₂, ‖Fh h‖ ^ 2 := by
      unfold Q_Y_sgn
      have hsum_cast : (∑ h ∈ hRange N M N₂, ((‖Fh h‖ ^ 2 : ℝ) : ℂ)) =
          ((∑ h ∈ hRange N M N₂, ‖Fh h‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      change ‖(((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
          ∑ h ∈ hRange N M N₂, ((‖Fh h‖ ^ 2 : ℝ) : ℂ)‖ = _
      rw [hsum_cast, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
    have hsub_img : P_Y.image (fun h : ℕ => (h : ℤ)) ⊆ hRange N M N₂ := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨h, hh, rfl⟩
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1 with ⟨h2, hle⟩
      unfold hRange
      rw [Finset.mem_erase, Finset.mem_Icc]
      have hh_leN : h ≤ N := by
        have h1 : (h : ℝ) ≤ (N : ℝ) / Y := (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
        have h2' : (N : ℝ) / Y ≤ (N : ℝ) := div_le_self (Nat.cast_nonneg N) hY1
        exact_mod_cast h1.trans h2'
      have hnn : (0 : ℤ) ≤ 4 * ((Nat.floor (2 * M) : ℤ) * (Nat.floor (2 * N₂) : ℤ)) := by positivity
      refine ⟨by omega, by omega, by omega⟩
    have hsum_sub : (∑ h ∈ P_Y, ‖Fh (h : ℤ)‖ ^ 2) ≤ ∑ h ∈ hRange N M N₂, ‖Fh h‖ ^ 2 := by
      have himg : (∑ h ∈ P_Y, ‖Fh (h : ℤ)‖ ^ 2) = ∑ z ∈ P_Y.image (fun h : ℕ => (h : ℤ)), ‖Fh z‖ ^ 2 :=
        (Finset.sum_image (f := fun z : ℤ => ‖Fh z‖ ^ 2) (g := fun h : ℕ => (h : ℤ))
          (fun a _ b _ h => by dsimp only at h; exact Int.ofNat.inj h)).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => sq_nonneg _)
    rw [hQ_eq]
    have hnn := Finset.sum_nonneg (s := hRange N M N₂) (fun h _ => sq_nonneg ‖Fh h‖)
    nlinarith
  have hPY_card : (P_Y.card : ℝ) ≤ 20 * (N : ℝ) / (Y * L) := by
    have hNY_ge_exp : Real.exp (L / 2) ≤ (N : ℝ) / Y := by
      rw [le_div_iff₀ hY_pos]
      calc Real.exp (L / 2) * Y ≤ Real.exp (L / 2) * Real.exp (L / 2) :=
            mul_le_mul_of_nonneg_left hY_le (le_of_lt (Real.exp_pos _))
        _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
        _ = x := hx_exp
        _ ≤ (N : ℝ) := by linarith
    have hNY2 : 2 ≤ (N : ℝ) / Y := by
      have h1 : (2 : ℝ) ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
      linarith
    have hlog_ge : L / 2 ≤ Real.log ((N : ℝ) / Y) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hNY_ge_exp
      rwa [Real.log_exp] at h1
    have hpi := chebyshev_pi_le hNY2
    calc (P_Y.card : ℝ) ≤ 10 * ((N : ℝ) / Y) / Real.log ((N : ℝ) / Y) := hpi
      _ ≤ 10 * ((N : ℝ) / Y) / (L / 2) := div_le_div_of_nonneg_left (by positivity) (by linarith) hlog_ge
      _ = 20 * (N : ℝ) / (Y * L) := by ring
  have hCS : ‖∑ h ∈ P_Y, Fh (h : ℤ)‖ ^ 2 ≤ (P_Y.card : ℝ) * ∑ h ∈ P_Y, ‖Fh (h : ℤ)‖ ^ 2 := by
    have h1 : ‖∑ h ∈ P_Y, Fh (h : ℤ)‖ ≤ ∑ h ∈ P_Y, ‖Fh (h : ℤ)‖ := norm_sum_le _ _
    have h2 : ‖∑ h ∈ P_Y, Fh (h : ℤ)‖ ^ 2 ≤ (∑ h ∈ P_Y, ‖Fh (h : ℤ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact h2.trans (re2_sq_sum_le_card_mul_sum_sq P_Y (fun h => ‖Fh (h : ℤ)‖))
  have hsq_bd : ‖∑ h ∈ P_Y, Fh (h : ℤ)‖ ^ 2 ≤ (Real.sqrt (320 * C_RE) * x * L ^ (-(3.1 : ℝ))) ^ 2 := by
    have hpow : L ^ (-(5.2 : ℝ)) / L = (L ^ (-(3.1 : ℝ))) ^ 2 := by
      conv_lhs => arg 2; rw [← Real.rpow_one L]
      rw [← Real.rpow_sub hL_pos, sq, ← Real.rpow_add hL_pos]; congr 1; norm_num
    have hsq_rt : (Real.sqrt (320 * C_RE)) ^ 2 = 320 * C_RE := Real.sq_sqrt (by positivity)
    calc ‖∑ h ∈ P_Y, Fh (h : ℤ)‖ ^ 2
        ≤ (20 * (N : ℝ) / (Y * L)) * (C_RE * (M * N₂) * Y * L ^ (-(5.2 : ℝ))) :=
          hCS.trans (mul_le_mul hPY_card (hQ_ge.trans hQ_bd) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
      _ = 20 * C_RE * ((N : ℝ) * (M * N₂)) * (L ^ (-(5.2 : ℝ)) / L) := by
          field_simp [ne_of_gt hY_pos, ne_of_gt hL_pos]
      _ ≤ 20 * C_RE * ((4 * x) * (4 * x)) * (L ^ (-(5.2 : ℝ)) / L) := by
          have hNM : (N : ℝ) * (M * N₂) ≤ (4 * x) * (4 * x) := by
            have hM_nn : 0 ≤ M := by rw [hM_eq]; exact Nat.cast_nonneg _
            have hN2_nn : 0 ≤ N₂ := by rw [hN2_eq]; exact Nat.cast_nonneg _
            nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNM (by positivity)) (by positivity)
      _ = (320 * C_RE) * x ^ 2 * (L ^ (-(3.1 : ℝ))) ^ 2 := by rw [hpow]; ring
      _ = (Real.sqrt (320 * C_RE) * x * L ^ (-(3.1 : ℝ))) ^ 2 := by rw [mul_pow, mul_pow, hsq_rt]
  exact le_of_sq_le_sq hsq_bd (by positivity)

/-- Step 2.4: Single active dyadic box `(M₁, M₂] × (N₁, N₂_hi]` bound via trapezoidal Fourier inversion,
frequency truncation at `V = L^10`, dyadic mark partition, and `typeII_box_B_Y_bound`. -/
private lemma typeII_single_box_bound {N U M₁ M₂ N₁ N₂_hi : ℕ} {M N₂ x y L η C_RE : ℝ}
    (hL10000 : 10000 ≤ L) (hx4 : 4 ≤ x) (hxy : x < y) (hy2x : y ≤ 2 * x)
    (hN4x : (N : ℝ) = 4 * x) (hx_exp : Real.exp L = x) (hlogN : Real.log (N : ℝ) ≤ 2 * L)
    (hη_eq : η = L ^ (-(5 : ℝ))) (hC_RE_nn : 0 ≤ C_RE)
    (hM_eq : M = (M₁ : ℝ)) (hN2_eq : N₂ = (N₁ : ℝ))
    (hM1_pos : 1 ≤ M₁) (hM12 : M₁ ≤ M₂) (hM2_le : M₂ ≤ 2 * M₁)
    (hN1_pos : 1 ≤ N₁) (hN12 : N₁ ≤ N₂_hi) (hN2_le : N₂_hi ≤ 2 * N₁)
    (hMN_le : M * N₂ ≤ (N : ℝ))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hband_mass : ∀ i : Fin 26, (1 : ℝ) / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1)
    (hexp_a_le : Real.exp (52 * L ^ (0.002 : ℝ)) ≤ Real.exp (L / 4))
    (hlogL_le : Real.log L ≤ L ^ (0.01 : ℝ))
    (hRE_box : ∀ {Y : ℝ}, 1 ≤ Y → Y ≤ Real.exp (L / 2) →
      ∀ {α β : ℕ → ℂ},
        InMobiusCoeffClass N M (omega27Z L) 6 L α →
        InCoeffClass N N₂ (omega27Z L) 1 β →
        ‖Q_Y_sgn N M N₂ Y L α β‖ ≤ C_RE * (M * N₂) * Y * L ^ (-(5.2 : ℝ))) :
    |∑ d ∈ (Finset.Ioc M₁ M₂).filter (fun d => IsZRough (omega27Z L) d ∧ Nat.Coprime d N),
      ∑ r ∈ (Finset.Ioc N₁ N₂_hi).filter (fun r => IsZRough (omega27Z L) r ∧ Nat.Coprime r N),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * omega27cV U r * omega27GN N L (d * r) *
          trapCutoff (Real.log x) (Real.log y) η (Real.log ((d * r : ℕ) : ℝ))| ≤
    4800 * Real.sqrt (320 * C_RE) * x * L ^ (-(2.088 : ℝ)) + 1728 * x * L ^ (-(4 : ℝ)) := by
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hη_le1 : η ≤ 1 := by
    rw [hη_eq, Real.rpow_neg (le_of_lt hL_pos)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL1 (by norm_num))
  have hab : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) (le_of_lt hxy)
  have hba : Real.log y - Real.log x ≤ 1 := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have hdiv2 : y / x ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact (Real.log_le_log (div_pos (by linarith) (by linarith)) hdiv2).trans
      ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
  set Z : ℝ := omega27Z L
  set D_box := (Finset.Ioc M₁ M₂).filter (fun d => IsZRough Z d ∧ Nat.Coprime d N)
  set R_box := (Finset.Ioc N₁ N₂_hi).filter (fun r => IsZRough Z r ∧ Nat.Coprime r N)
  let B_box : ℝ → ℂ := fun v =>
    ∑ d ∈ D_box, ∑ r ∈ R_box,
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((d : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) *
      (((omega27cV U r : ℝ) : ℂ) * ((r : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)))) *
      ((omega27GN N L (d * r) : ℝ) : ℂ)
  -- Express box sum as `∫ v, trapHat (log x) (log y) η v * B_box v` via `trapCutoff_fourier_inversion`!
  have hbox_int :
      ((∑ d ∈ D_box, ∑ r ∈ R_box,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * omega27cV U r * omega27GN N L (d * r) *
          trapCutoff (Real.log x) (Real.log y) η (Real.log ((d * r : ℕ) : ℝ)) : ℝ) : ℂ) =
      ∫ v : ℝ, trapHat (Real.log x) (Real.log y) η v * B_box v := by
    have hterm : ∀ d ∈ D_box, ∀ r ∈ R_box,
        ((((ArithmeticFunction.moebius d : ℤ) : ℝ) * omega27cV U r * omega27GN N L (d * r) *
          trapCutoff (Real.log x) (Real.log y) η (Real.log ((d * r : ℕ) : ℝ)) : ℝ) : ℂ) =
        ∫ v : ℝ, trapHat (Real.log x) (Real.log y) η v *
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((d : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) *
          (((omega27cV U r : ℝ) : ℂ) * ((r : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)))) *
          ((omega27GN N L (d * r) : ℝ) : ℂ)) := by
      intro d hd r hr
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega
      have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      rw [Complex.ofReal_mul, trapCutoff_fourier_inversion hab hη_pos, ← smul_eq_mul, ← MeasureTheory.integral_smul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
      have heC_eq : eC (v * Real.log ((d * r : ℕ) : ℝ)) =
          ((d : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) *
          ((r : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) := by
        have h1 := cpow_I_mul_of_pos hd_pos (2 * Real.pi * v)
        have h2 := cpow_I_mul_of_pos hr_pos (2 * Real.pi * v)
        simp only [Complex.ofReal_natCast] at h1 h2
        rw [h1, h2, ← Complex.exp_add, Nat.cast_mul, Real.log_mul (ne_of_gt hd_pos) (ne_of_gt hr_pos)]
        unfold eC; congr 1; push_cast; ring
      dsimp only; rw [smul_eq_mul, heC_eq]; push_cast; ring
    have hint_pair : ∀ d ∈ D_box, ∀ r ∈ R_box,
        Integrable (fun v : ℝ => trapHat (Real.log x) (Real.log y) η v *
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((d : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) *
          (((omega27cV U r : ℝ) : ℂ) * ((r : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)))) *
          ((omega27GN N L (d * r) : ℝ) : ℂ))) volume := by
      intro d hd r hr
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega
      have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
      have hcont : Continuous (fun v : ℝ => trapHat (Real.log x) (Real.log y) η v *
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((d : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) *
          (((omega27cV U r : ℝ) : ℂ) * ((r : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)))) *
          ((omega27GN N L (d * r) : ℝ) : ℂ))) := by
        have hcd : Continuous (fun v : ℝ => (d : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) := by
          have heq : (fun v : ℝ => (d : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) =
              fun v => Complex.exp ((((2 * Real.pi * v) * Real.log (d : ℝ) : ℝ) : ℂ) * Complex.I) :=
            funext (fun v => by simpa only [Complex.ofReal_natCast] using cpow_I_mul_of_pos hd_pos (2 * Real.pi * v))
          rw [heq]; fun_prop
        have hcr : Continuous (fun v : ℝ => (r : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) := by
          have heq : (fun v : ℝ => (r : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) =
              fun v => Complex.exp ((((2 * Real.pi * v) * Real.log (r : ℝ) : ℝ) : ℂ) * Complex.I) :=
            funext (fun v => by simpa only [Complex.ofReal_natCast] using cpow_I_mul_of_pos hr_pos (2 * Real.pi * v))
          rw [heq]; fun_prop
        exact (continuous_trapHat hab hη_pos).mul (((continuous_const.mul hcd).mul (continuous_const.mul hcr)).mul continuous_const)
      refine ((trapHat_integrable hab hη_pos).norm.const_mul (|((ArithmeticFunction.moebius d : ℤ) : ℝ)| * |omega27cV U r| * |omega27GN N L (d * r)|)).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun v => ?_))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          norm_cpow_I_mul_nat hd1, norm_cpow_I_mul_nat hr1, mul_one, mul_one,
          Complex.norm_intCast,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_of_eq (by ring)
    have hstep1 : ∀ d ∈ D_box,
        (∑ r ∈ R_box, ∫ v : ℝ, trapHat (Real.log x) (Real.log y) η v *
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((d : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) *
          (((omega27cV U r : ℝ) : ℂ) * ((r : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)))) *
          ((omega27GN N L (d * r) : ℝ) : ℂ))) =
        ∫ v : ℝ, ∑ r ∈ R_box, trapHat (Real.log x) (Real.log y) η v *
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((d : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) *
          (((omega27cV U r : ℝ) : ℂ) * ((r : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)))) *
          ((omega27GN N L (d * r) : ℝ) : ℂ)) := fun d hd =>
      (MeasureTheory.integral_finset_sum R_box (fun r hr => hint_pair d hd r hr)).symm
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun r hr => hterm d hd r hr)),
        Finset.sum_congr rfl hstep1,
        ← MeasureTheory.integral_finset_sum D_box (fun d hd => integrable_finset_sum R_box (fun r hr => hint_pair d hd r hr))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    dsimp only [B_box]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => (Finset.mul_sum _ _ _).symm)
  -- Uniform trivial bound `‖B_box v‖ ≤ 864 * L * x` for all `v : ℝ` (using `0 ≤ G_N ≤ 27`)!
  have hB_triv : ∀ v : ℝ, ‖B_box v‖ ≤ 864 * L * x := by
    intro v
    have hD_card : (D_box.card : ℝ) ≤ M := by
      have hc : D_box.card ≤ M₁ := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega)
      rw [hM_eq]; exact_mod_cast hc
    have hR_card : (R_box.card : ℝ) ≤ N₂ := by
      have hc : R_box.card ≤ N₁ := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega)
      rw [hN2_eq]; exact_mod_cast hc
    have hpt : ∀ d ∈ D_box, ∀ r ∈ R_box,
        ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((d : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) *
        (((omega27cV U r : ℝ) : ℂ) * ((r : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)))) *
        ((omega27GN N L (d * r) : ℝ) : ℂ)‖ ≤ 54 * L := by
      intro d hd r hr
      have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega
      have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega
      have hr_leN : (r : ℝ) ≤ 2 * (N : ℝ) := by
        have hN2_leN : N₂ ≤ (N : ℝ) := by
          have hM1r : (1 : ℝ) ≤ M := by rw [hM_eq]; exact_mod_cast hM1_pos
          have hN2_nn : 0 ≤ N₂ := by rw [hN2_eq]; exact Nat.cast_nonneg _
          nlinarith only [hM1r, hN2_nn, hMN_le]
        have hr_le2N : (r : ℝ) ≤ 2 * N₂ := by
          rw [hN2_eq]; exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).2.trans hN2_le
        linarith only [hr_le2N, hN2_leN]
      have hlogr : Real.log (r : ℝ) ≤ 2 * L + 1 := by
        have h1 : Real.log (r : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (Nat.cast_pos.mpr hr1) hr_leN
        rw [Real.log_mul (by norm_num) (by linarith only [hN4x, hx4])] at h1
        have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith only [h1, hlog2, hlogN]
      have hmu : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact abs_moebius_le_one d
      have hcV : ‖((omega27cV U r : ℝ) : ℂ)‖ ≤ 3 * L := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (omega27cV_nonneg U r)]
        exact (omega27cV_le_log U r).trans (by linarith only [hlogr, hL1])
      have hGN := omega27GN_nonneg_and_le_27 N L (d * r)
      have hGN_n : ‖((omega27GN N L (d * r) : ℝ) : ℂ)‖ ≤ 27 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hGN.1]; exact hGN.2
      -- Wait: `3 * L * 27 = 81 * L`, actually `omega27cV U r ≤ Real.log r ≤ 2 * L` when `r ≤ N` (which holds if `2 * N₂ ≤ N`, else `2 * L + 1 ≤ 2.001 * L ≤ 2.1 * L`, `2.1 * 27 = 56.7`; let's use `r ≤ 2 * N` → `Real.log (2 * N) ≤ Real.log (8 * x) = L + Real.log 8 ≤ L + 3 ≤ 2 * L` since `L ≥ 10000`!).
      have hcV2 : ‖((omega27cV U r : ℝ) : ℂ)‖ ≤ 2 * L := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (omega27cV_nonneg U r)]
        have h1 : Real.log (r : ℝ) ≤ Real.log (8 * x) := Real.log_le_log (Nat.cast_pos.mpr hr1) (by linarith only [hr_leN, hN4x])
        rw [Real.log_mul (by norm_num) (by linarith only [hx4]), ← hx_exp, Real.log_exp] at h1
        have hlog8 : Real.log 8 ≤ 8 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        exact (omega27cV_le_log U r).trans (by linarith only [h1, hlog8, hL10000])
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_cpow_I_mul_nat hd1, norm_cpow_I_mul_nat hr1,
          mul_one, mul_one]
      calc ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ‖((omega27cV U r : ℝ) : ℂ)‖ * ‖((omega27GN N L (d * r) : ℝ) : ℂ)‖
          ≤ 1 * (2 * L) * 27 := mul_le_mul (mul_le_mul hmu hcV2 (norm_nonneg _) zero_le_one) hGN_n (norm_nonneg _) (by linarith only [hL1])
        _ = 54 * L := by ring
    have h1 : ‖B_box v‖ ≤ (D_box.card : ℝ) * ((R_box.card : ℝ) * (54 * L)) := by
      dsimp only [B_box]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun d hd =>
        (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun r hr => hpt d hd r hr)).trans
          (by rw [Finset.sum_const, nsmul_eq_mul])))).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    have hMN_le4x : M * N₂ ≤ 4 * x := by linarith only [hMN_le, hN4x]
    calc ‖B_box v‖ ≤ (D_box.card : ℝ) * ((R_box.card : ℝ) * (54 * L)) := h1
      _ ≤ M * (N₂ * (54 * L)) :=
          mul_le_mul hD_card (mul_le_mul_of_nonneg_right hR_card (by linarith only [hL1]))
            (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hL1])) (by rw [hM_eq]; exact Nat.cast_nonneg _)
      _ = (M * N₂) * (54 * L) := by ring
      _ ≤ (4 * x) * (54 * L) := mul_le_mul_of_nonneg_right hMN_le4x (by linarith only [hL1])
      _ ≤ 864 * L * x := by linarith only [mul_nonneg (by linarith only [hL1] : 0 ≤ L) (by linarith only [hx4] : 0 ≤ x)]
  -- On `|v| ≤ L^10`, apply dyadic `Y`-partition + `typeII_box_B_Y_bound`!
  have hB_main : ∀ v : ℝ, |v| ≤ L ^ (10 : ℝ) →
      ‖B_box v‖ ≤ 240 * Real.sqrt (320 * C_RE) * x * L ^ (-(2.098 : ℝ)) := by
    intro v hv
    let α_v : ℕ → ℂ := fun m =>
      if (M₁ : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ (M₂ : ℝ) ∧ IsZRough Z m ∧ Nat.Coprime m N then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)))
      else 0
    let β_v : ℕ → ℂ := fun n =>
      if (N₁ : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (N₂_hi : ℝ) ∧ IsZRough Z n ∧ Nat.Coprime n N then
        (((omega27cV U n / (2 * L) : ℝ) : ℂ)) * ((n : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ)))
      else 0
    have hα_cls : InMobiusCoeffClass N M Z 6 L α_v := by
      refine ⟨(M₁ : ℝ), (M₂ : ℝ), 2 * Real.pi * v, by rw [hM_eq], by exact_mod_cast hM12,
        by rw [hM_eq]; exact_mod_cast hM2_le, ?_, fun m => rfl⟩
      have h2pi : 2 * Real.pi ≤ L ^ (2 : ℝ) := by
        have hpi : Real.pi < 4 := Real.pi_lt_four
        have hL2 : (8 : ℝ) ≤ L ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith only [hL10000]
        linarith only [hpi, hL2]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      calc 2 * Real.pi * |v| ≤ L ^ (2 : ℝ) * L ^ (10 : ℝ) :=
            mul_le_mul h2pi hv (abs_nonneg v) (Real.rpow_nonneg (le_of_lt hL_pos) _)
        _ = L ^ (2 * (6 : ℝ)) := by rw [← Real.rpow_add hL_pos]; norm_num
    have hβ_cls : InCoeffClass N N₂ Z 1 β_v := by
      refine ⟨fun n hn => ?_, fun n => ?_⟩
      · dsimp only [β_v] at hn
        have hcond : (N₁ : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (N₂_hi : ℝ) ∧ IsZRough Z n ∧ Nat.Coprime n N := by
          by_contra hnot; rw [if_neg hnot] at hn; exact hn rfl
        rw [hN2_eq]; exact ⟨hcond.1, hcond.2.1.trans (by exact_mod_cast hN2_le), hcond.2.2⟩
      · dsimp only [β_v]
        split_ifs with hcond
        · have hn1 : 1 ≤ n := by
            have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by exact_mod_cast hN1_pos) hcond.1
            exact_mod_cast le_of_lt this
          have hn_le8x : (n : ℝ) ≤ 8 * x := by
            have hM1r : (1 : ℝ) ≤ M := by rw [hM_eq]; exact_mod_cast hM1_pos
            have hN2_nn : 0 ≤ N₂ := by rw [hN2_eq]; exact Nat.cast_nonneg _
            have hN2_leN : N₂ ≤ 4 * x := by nlinarith only [hM1r, hN2_nn, hMN_le, hN4x]
            have hn_le2N : (n : ℝ) ≤ 2 * N₂ := hcond.2.1.trans (by rw [hN2_eq]; exact_mod_cast hN2_le)
            linarith only [hn_le2N, hN2_leN]
          have hcV_le : omega27cV U n ≤ 2 * L := by
            have h1 : Real.log (n : ℝ) ≤ Real.log (8 * x) := Real.log_le_log (Nat.cast_pos.mpr hn1) hn_le8x
            rw [Real.log_mul (by norm_num) (by linarith only [hx4]), ← hx_exp, Real.log_exp] at h1
            have hlog8 : Real.log 8 ≤ 8 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
            exact (omega27cV_le_log U n).trans (by linarith only [h1, hlog8, hL10000])
          rw [norm_mul, norm_cpow_I_mul_nat hn1, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (omega27cV_nonneg U n) (by linarith only [hL1]))]
          exact (div_le_one (by linarith only [hL1])).mpr hcV_le
        · simp
    set K₂ : ℕ := Nat.ceil (52 * L ^ (0.002 : ℝ) / Real.log 2) + 2
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; have h21 : (2 : ℕ) * ((1 : ℝ) / 2) = 1 := by norm_num
        rw [h21]; have := Real.exp_one_lt_d9; nlinarith
      have := Real.log_le_log (Real.exp_pos _) (by nlinarith [Real.exp_pos ((1 : ℝ) / 2)] : Real.exp ((1 : ℝ) / 2) ≤ 2)
      rwa [Real.log_exp] at this
    have hK2_pow_ge : Real.exp (52 * L ^ (0.002 : ℝ)) ≤ (2 : ℝ) ^ (K₂ : ℤ) := by
      have h1 : 52 * L ^ (0.002 : ℝ) / Real.log 2 ≤ (K₂ : ℝ) := by
        dsimp only [K₂]; push_cast; linarith only [Nat.le_ceil (52 * L ^ (0.002 : ℝ) / Real.log 2)]
      have h2 : 52 * L ^ (0.002 : ℝ) ≤ (K₂ : ℝ) * Real.log 2 := (div_le_iff₀ (by linarith only [hlog2_ge])).mp h1
      have h3 := Real.exp_le_exp.mpr h2
      have h4 : Real.exp ((K₂ : ℝ) * Real.log 2) = (2 : ℝ) ^ (K₂ : ℤ) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Int.cast_natCast K₂, Real.rpow_intCast]
      rwa [h4] at h3
    have hK2_pow_le : (2 : ℝ) ^ (K₂ : ℤ) ≤ Real.exp (L / 2) := by
      have h1 : (K₂ : ℝ) ≤ 52 * L ^ (0.002 : ℝ) / Real.log 2 + 3 := by
        dsimp only [K₂]; push_cast
        have hnn : 0 ≤ 52 * L ^ (0.002 : ℝ) / Real.log 2 := div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hL_pos) _)) (by linarith only [hlog2_ge])
        linarith only [Nat.ceil_lt_add_one hnn]
      have h2 : (K₂ : ℝ) * Real.log 2 ≤ 52 * L ^ (0.002 : ℝ) + 3 * Real.log 2 := by
        have hm := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.log 2 by linarith only [hlog2_ge])
        rwa [add_mul, div_mul_cancel₀ _ (show Real.log 2 ≠ 0 by linarith only [hlog2_ge])] at hm
      have hlog2_le : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h4 : Real.exp ((K₂ : ℝ) * Real.log 2) = (2 : ℝ) ^ (K₂ : ℤ) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Int.cast_natCast K₂, Real.rpow_intCast]
      rw [← h4]
      have h52_le : 52 * L ^ (0.002 : ℝ) ≤ L / 4 := Real.exp_le_exp.mp hexp_a_le
      exact Real.exp_le_exp.mpr (by linarith only [h2, hlog2_le, h52_le, hL10000])
    have hK2_card : ((Finset.Icc (0 : ℤ) (K₂ : ℤ)).card : ℝ) ≤ 120 * L ^ (0.002 : ℝ) := by
      have hc : (Finset.Icc (0 : ℤ) (K₂ : ℤ)).card = K₂ + 1 := by simp [Int.card_Icc]
      rw [hc, Nat.cast_add, Nat.cast_one]
      have h1 : (K₂ : ℝ) ≤ 52 * L ^ (0.002 : ℝ) / Real.log 2 + 3 := by
        dsimp only [K₂]; push_cast
        have hnn : 0 ≤ 52 * L ^ (0.002 : ℝ) / Real.log 2 := div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hL_pos) _)) (by linarith only [hlog2_ge])
        linarith only [Nat.ceil_lt_add_one hnn]
      have hdiv : 52 * L ^ (0.002 : ℝ) / Real.log 2 ≤ 104 * L ^ (0.002 : ℝ) := by
        calc 52 * L ^ (0.002 : ℝ) / Real.log 2
            ≤ 52 * L ^ (0.002 : ℝ) / (1 / 2) := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hL_pos) _)) (by norm_num) hlog2_ge
          _ = 104 * L ^ (0.002 : ℝ) := by ring
      have hL002 : (1 : ℝ) ≤ L ^ (0.002 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      linarith only [h1, hdiv, hL002]
    -- Insert dyadic `Y = 2^j` partition of unity into `B_box v`!
    have hB_decomp : B_box v = ((2 * L : ℝ) : ℂ) *
        ∑ j ∈ Finset.Icc (0 : ℤ) (K₂ : ℤ),
          ∑ d ∈ Finset.Ioc M₁ M₂, ∑ r ∈ Finset.Ioc N₁ N₂_hi,
            α_v d * β_v r * ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / (2 : ℝ) ^ j) : ℝ) : ℂ) *
              (if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then (1 : ℂ) else 0) := by
      have hpsi_sum : ∀ a ∈ omega27MarkSet N L,
          (∑ j ∈ Finset.Icc (0 : ℤ) (K₂ : ℤ), ((concretePsi0 ((a : ℝ) / (2 : ℝ) ^ j) : ℝ) : ℂ)) = 1 := by
        intro a ha
        have hprops := mem_omega27MarkSet_props hL1 hP_disj ha
        have ha_ge16 : (16 : ℝ) ≤ (a : ℝ) := by
          have h1 : (1 : ℝ) ≤ L ^ ((0.001 : ℝ) + 1 / 27000) := Real.one_le_rpow hL1 (by norm_num)
          have h2 : (16 : ℝ) ≤ Real.exp 26 := by linarith only [Real.add_one_le_exp (26 : ℝ)]
          have h3 : Real.exp 26 ≤ Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) := Real.exp_le_exp.mpr (by linarith only [h1])
          linarith only [h2, h3, hprops.2.2.2.1]
        have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ (K₂ : ℤ) :=
          (hprops.2.2.2.2.1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) (by norm_num)))).trans hK2_pow_ge
        have hreal := sum_concretePsi0_dyadic_eq_one (u := (a : ℝ)) (by linarith only [ha_ge16])
          (K₁ := 0) (K₂ := (K₂ : ℤ)) (by norm_num; linarith only [ha_ge16]) ha_le
        exact_mod_cast hreal
      have hterm_eq : ∀ d ∈ Finset.Ioc M₁ M₂, ∀ r ∈ Finset.Ioc N₁ N₂_hi,
          ((2 * L : ℝ) : ℂ) * (α_v d * β_v r * ((omega27GN N L (d * r) : ℝ) : ℂ)) =
          ∑ j ∈ Finset.Icc (0 : ℤ) (K₂ : ℤ),
            ((2 * L : ℝ) : ℂ) * (α_v d * β_v r *
              ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / (2 : ℝ) ^ j) : ℝ) : ℂ) *
                (if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then (1 : ℂ) else 0)) := by
        intro d _ r _
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        congr 2
        unfold omega27GN; push_cast
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [← Finset.sum_mul, hpsi_sum a ha, one_mul]
        split_ifs <;> simp
      have hB_ext : B_box v = ∑ d ∈ Finset.Ioc M₁ M₂, ∑ r ∈ Finset.Ioc N₁ N₂_hi,
          ((2 * L : ℝ) : ℂ) * (α_v d * β_v r * ((omega27GN N L (d * r) : ℝ) : ℂ)) := by
        dsimp only [B_box, D_box, R_box]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun d hd => ?_)
        by_cases hdR : IsZRough Z d ∧ Nat.Coprime d N
        · rw [if_pos hdR, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun r hr => ?_)
          by_cases hrR : IsZRough Z r ∧ Nat.Coprime r N
          · rw [if_pos hrR]
            have hdI : (M₁ : ℝ) < (d : ℝ) ∧ (d : ℝ) ≤ (M₂ : ℝ) := by
              rcases Finset.mem_Ioc.mp hd with ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
            have hrI : (N₁ : ℝ) < (r : ℝ) ∧ (r : ℝ) ≤ (N₂_hi : ℝ) := by
              rcases Finset.mem_Ioc.mp hr with ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
            dsimp only [α_v, β_v]
            rw [if_pos ⟨hdI.1, hdI.2, hdR.1, hdR.2⟩, if_pos ⟨hrI.1, hrI.2, hrR.1, hrR.2⟩]
            have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL_pos)
            push_cast; field_simp [hL_ne]
          · rw [if_neg hrR]
            have hβ0 : β_v r = 0 := by dsimp only [β_v]; rw [if_neg (fun h => hrR h.2.2)]
            simp [hβ0]
        · rw [if_neg hdR]; symm
          refine Finset.sum_eq_zero (fun r _ => ?_)
          have hα0 : α_v d = 0 := by dsimp only [α_v]; rw [if_neg (fun h => hdR h.2.2)]
          simp [hα0]
      rw [hB_ext, Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun r hr => hterm_eq d hd r hr)),
          Finset.mul_sum]
      calc (∑ d ∈ Finset.Ioc M₁ M₂, ∑ r ∈ Finset.Ioc N₁ N₂_hi, ∑ j ∈ Finset.Icc (0 : ℤ) (K₂ : ℤ), _)
          = ∑ d ∈ Finset.Ioc M₁ M₂, ∑ j ∈ Finset.Icc (0 : ℤ) (K₂ : ℤ), ∑ r ∈ Finset.Ioc N₁ N₂_hi, _ :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ j ∈ Finset.Icc (0 : ℤ) (K₂ : ℤ), ∑ d ∈ Finset.Ioc M₁ M₂, ∑ r ∈ Finset.Ioc N₁ N₂_hi, _ :=
              Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun _ _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm))
    rw [hB_decomp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith only [hL1])]
    have hY_bd : ∀ j ∈ Finset.Icc (0 : ℤ) (K₂ : ℤ),
        ‖∑ d ∈ Finset.Ioc M₁ M₂, ∑ r ∈ Finset.Ioc N₁ N₂_hi,
          α_v d * β_v r * ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / (2 : ℝ) ^ j) : ℝ) : ℂ) *
            (if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then (1 : ℂ) else 0)‖ ≤
        Real.sqrt (320 * C_RE) * x * L ^ (-(3.1 : ℝ)) := by
      intro j hj
      have hj0 : 0 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjK : j ≤ (K₂ : ℤ) := (Finset.mem_Icc.mp hj).2
      have hY1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := by
        simpa using zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hj0
      have hY_le : (2 : ℝ) ^ j ≤ Real.exp (L / 2) :=
        (zpow_le_zpow_right₀ (by norm_num) hjK).trans hK2_pow_le
      exact typeII_box_B_Y_bound (by linarith only [hL10000]) hx4 hN4x hx_exp hY1 hY_le hC_RE_nn
        hM_eq hN2_eq hM2_le hN2_le hMN_le hP_disj hband_mass α_v β_v
        (fun m hm => by
          dsimp only [α_v] at hm
          have hc : (M₁ : ℝ) < (m : ℝ) ∧ (m : ℝ) ≤ (M₂ : ℝ) ∧ IsZRough Z m ∧ Nat.Coprime m N := by
            by_contra hnot; rw [if_neg hnot] at hm; exact hm rfl
          exact ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2.1⟩)
        (fun n hn => by
          dsimp only [β_v] at hn
          have hc : (N₁ : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (N₂_hi : ℝ) ∧ IsZRough Z n ∧ Nat.Coprime n N := by
            by_contra hnot; rw [if_neg hnot] at hn; exact hn rfl
          exact ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2.1⟩)
        (hRE_box hY1 hY_le hα_cls hβ_cls)
    have hsum_le :
        ‖∑ j ∈ Finset.Icc (0 : ℤ) (K₂ : ℤ),
          ∑ d ∈ Finset.Ioc M₁ M₂, ∑ r ∈ Finset.Ioc N₁ N₂_hi,
            α_v d * β_v r * ∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / (2 : ℝ) ^ j) : ℝ) : ℂ) *
              (if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then (1 : ℂ) else 0)‖ ≤
        (120 * L ^ (0.002 : ℝ)) * (Real.sqrt (320 * C_RE) * x * L ^ (-(3.1 : ℝ))) := by
      calc _ ≤ ∑ _j ∈ Finset.Icc (0 : ℤ) (K₂ : ℤ), (Real.sqrt (320 * C_RE) * x * L ^ (-(3.1 : ℝ))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hY_bd)
        _ = ((Finset.Icc (0 : ℤ) (K₂ : ℤ)).card : ℝ) * (Real.sqrt (320 * C_RE) * x * L ^ (-(3.1 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (120 * L ^ (0.002 : ℝ)) * (Real.sqrt (320 * C_RE) * x * L ^ (-(3.1 : ℝ))) :=
            mul_le_mul_of_nonneg_right hK2_card (by positivity)
    have hpow_comb : L * L ^ (0.002 : ℝ) * L ^ (-(3.1 : ℝ)) = L ^ (-(2.098 : ℝ)) := by
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; norm_num
    calc (2 * L) * ‖∑ j ∈ Finset.Icc (0 : ℤ) (K₂ : ℤ), _‖
        ≤ (2 * L) * ((120 * L ^ (0.002 : ℝ)) * (Real.sqrt (320 * C_RE) * x * L ^ (-(3.1 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_le (by linarith only [hL1])
      _ = 240 * Real.sqrt (320 * C_RE) * x * (L * L ^ (0.002 : ℝ) * L ^ (-(3.1 : ℝ))) := by ring
      _ = 240 * Real.sqrt (320 * C_RE) * x * L ^ (-(2.098 : ℝ)) := by rw [hpow_comb]
  -- Split `∫ v, trapHat v * B_box v` into `|v| ≤ L^10` and `|v| > L^10`!
  have hnorm_box : |∑ d ∈ D_box, ∑ r ∈ R_box,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * omega27cV U r * omega27GN N L (d * r) *
        trapCutoff (Real.log x) (Real.log y) η (Real.log ((d * r : ℕ) : ℝ))| =
      ‖∫ v : ℝ, trapHat (Real.log x) (Real.log y) η v * B_box v‖ := by
    rw [← hbox_int, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_box]
  set V : ℝ := L ^ (10 : ℝ)
  have hV_pos : 0 < V := Real.rpow_pos_of_pos hL_pos 10
  let Sm : Set ℝ := {v : ℝ | |v| ≤ V}
  let St : Set ℝ := {v : ℝ | V < |v|}
  have hm_Sm : MeasurableSet Sm := measurableSet_le continuous_abs.measurable measurable_const
  have hm_St : MeasurableSet St := measurableSet_lt measurable_const continuous_abs.measurable
  have hB_cont : Continuous B_box := by
    dsimp only [B_box]
    refine continuous_finset_sum D_box (fun d hd => continuous_finset_sum R_box (fun r hr => ?_))
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1).1; omega)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1; omega)
    have hcd : Continuous (fun v : ℝ => (d : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) := by
      have heq : (fun v : ℝ => (d : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) =
          fun v => Complex.exp ((((2 * Real.pi * v) * Real.log (d : ℝ) : ℝ) : ℂ) * Complex.I) :=
        funext (fun v => by simpa only [Complex.ofReal_natCast] using cpow_I_mul_of_pos hd_pos (2 * Real.pi * v))
      rw [heq]; fun_prop
    have hcr : Continuous (fun v : ℝ => (r : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) := by
      have heq : (fun v : ℝ => (r : ℂ) ^ (Complex.I * ((2 * Real.pi * v : ℝ) : ℂ))) =
          fun v => Complex.exp ((((2 * Real.pi * v) * Real.log (r : ℝ) : ℝ) : ℂ) * Complex.I) :=
        funext (fun v => by simpa only [Complex.ofReal_natCast] using cpow_I_mul_of_pos hr_pos (2 * Real.pi * v))
      rw [heq]; fun_prop
    exact ((continuous_const.mul hcd).mul (continuous_const.mul hcr)).mul continuous_const
  have hint_prod : Integrable (fun v : ℝ => trapHat (Real.log x) (Real.log y) η v * B_box v) volume := by
    refine ((trapHat_integrable hab hη_pos).norm.const_mul (864 * L * x)).mono'
      ((continuous_trapHat hab hη_pos).mul hB_cont).aestronglyMeasurable (Filter.Eventually.of_forall (fun v => ?_))
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB_triv v) (norm_nonneg _)
  have hsplit : (∫ v : ℝ, trapHat (Real.log x) (Real.log y) η v * B_box v) =
      (∫ v in Sm, trapHat (Real.log x) (Real.log y) η v * B_box v) +
      (∫ v in St, trapHat (Real.log x) (Real.log y) η v * B_box v) := by
    have hunion : Sm ∪ St = Set.univ := by
      ext v; simp only [Sm, St, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact le_or_gt |v| V
    have hdisj : Disjoint Sm St := Set.disjoint_left.mpr (fun v h1 h2 => by
      dsimp only [Sm, St, Set.mem_setOf_eq] at h1 h2; exact not_lt_of_ge h1 h2)
    rw [← MeasureTheory.setIntegral_univ, ← hunion,
        setIntegral_union hdisj hm_St hint_prod.integrableOn hint_prod.integrableOn]
  have hMain_int : ‖∫ v in Sm, trapHat (Real.log x) (Real.log y) η v * B_box v‖ ≤
      4800 * Real.sqrt (320 * C_RE) * x * L ^ (-(2.088 : ℝ)) := by
    have hL1_hat : ∫ v in Sm, ‖trapHat (Real.log x) (Real.log y) η v‖ ≤ 20 * L ^ (0.01 : ℝ) := by
      have h1 : (∫ v in Sm, ‖trapHat (Real.log x) (Real.log y) η v‖) ≤ ∫ v : ℝ, ‖trapHat (Real.log x) (Real.log y) η v‖ :=
        MeasureTheory.setIntegral_le_integral (trapHat_integrable hab hη_pos).norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      have h2 := trapHat_L1_bound hab hba hη_pos hη_le1
      have hlogη : Real.log (η⁻¹) = 5 * Real.log L := by
        rw [hη_eq, Real.rpow_neg (le_of_lt hL_pos), inv_inv, Real.log_rpow hL_pos]
      have hL001 : (1 : ℝ) ≤ L ^ (0.01 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      linarith only [h1, h2, hlogη, hlogL_le, hL001]
    have hmono : (∫ v in Sm, ‖trapHat (Real.log x) (Real.log y) η v * B_box v‖) ≤
        (240 * Real.sqrt (320 * C_RE) * x * L ^ (-(2.098 : ℝ))) * ∫ v in Sm, ‖trapHat (Real.log x) (Real.log y) η v‖ := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on hint_prod.norm.integrableOn
        ((trapHat_integrable hab hη_pos).norm.integrableOn.const_mul _) hm_Sm (fun v hv => ?_)
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB_main v hv) (norm_nonneg _)
    have hpow : L ^ (-(2.098 : ℝ)) * L ^ (0.01 : ℝ) = L ^ (-(2.088 : ℝ)) := by
      rw [← Real.rpow_add hL_pos]; congr 1; norm_num
    calc ‖∫ v in Sm, trapHat (Real.log x) (Real.log y) η v * B_box v‖
        ≤ ∫ v in Sm, ‖trapHat (Real.log x) (Real.log y) η v * B_box v‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ (240 * Real.sqrt (320 * C_RE) * x * L ^ (-(2.098 : ℝ))) * (20 * L ^ (0.01 : ℝ)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hL1_hat (by positivity))
      _ = 4800 * Real.sqrt (320 * C_RE) * x * (L ^ (-(2.098 : ℝ)) * L ^ (0.01 : ℝ)) := by ring
      _ = 4800 * Real.sqrt (320 * C_RE) * x * L ^ (-(2.088 : ℝ)) := by rw [hpow]
  have hTail_int : ‖∫ v in St, trapHat (Real.log x) (Real.log y) η v * B_box v‖ ≤ 1728 * x * L ^ (-(4 : ℝ)) := by
    have hmono : (∫ v in St, ‖trapHat (Real.log x) (Real.log y) η v * B_box v‖) ≤
        (864 * L * x) * ∫ v in St, ‖trapHat (Real.log x) (Real.log y) η v‖ := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on hint_prod.norm.integrableOn
        ((trapHat_integrable hab hη_pos).norm.integrableOn.const_mul _) hm_St (fun v _ => ?_)
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hB_triv v) (norm_nonneg _)
    have htail := trapHat_tail_bound hab hη_pos hV_pos
    have hηV : η * V = L ^ (5 : ℝ) := by
      dsimp only [V]; rw [hη_eq, ← Real.rpow_add hL_pos]; norm_num
    have hpow : L / L ^ (5 : ℝ) = L ^ (-(4 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_sub hL_pos]; congr 1; norm_num
    calc ‖∫ v in St, trapHat (Real.log x) (Real.log y) η v * B_box v‖
        ≤ ∫ v in St, ‖trapHat (Real.log x) (Real.log y) η v * B_box v‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ (864 * L * x) * (2 / (η * V)) := hmono.trans (mul_le_mul_of_nonneg_left htail (by positivity))
      _ = 1728 * x * (L / L ^ (5 : ℝ)) := by rw [hηV]; ring
      _ = 1728 * x * L ^ (-(4 : ℝ)) := by rw [hpow]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hMain_int hTail_int)

/-- Exact zero-rounding dyadic decomposition of `Finset.Ioc U M_hi` into `J` blocks
`Finset.Ioc (2^j * U) (min (2^(j+1) * U) M_hi)`. -/
private lemma sum_Ioc_dyadic_exact {α : Type*} [AddCommMonoid α] (U M_hi J : ℕ)
    (hcov : M_hi ≤ 2 ^ J * U) (f : ℕ → α) :
    (∑ m ∈ Finset.Ioc U M_hi, f m) =
      ∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ioc (2 ^ j * U) (min (2 ^ (j + 1) * U) M_hi), f m := by
  induction J generalizing M_hi with
  | zero =>
    simp only [pow_zero, one_mul] at hcov
    have hemp : Finset.Ioc U M_hi = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [hemp]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases hle : M_hi ≤ 2 ^ k * U
    · have hemp : Finset.Ioc (2 ^ k * U) (min (2 ^ (k + 1) * U) M_hi) = ∅ :=
        Finset.Ioc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, add_zero]
      exact ih M_hi hle
    · push Not at hle
      have hmin_eq : min (2 ^ (k + 1) * U) M_hi = M_hi := min_eq_right hcov
      have hsplit : Finset.Ioc U M_hi = Finset.Ioc U (2 ^ k * U) ∪ Finset.Ioc (2 ^ k * U) M_hi := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_union]
        have hUk : U ≤ 2 ^ k * U := Nat.le_mul_of_pos_left U (pow_pos (by norm_num) k)
        omega
      have hdisj : Disjoint (Finset.Ioc U (2 ^ k * U)) (Finset.Ioc (2 ^ k * U) M_hi) :=
        Finset.disjoint_left.mpr (fun m h1 h2 => by
          have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega)
      rw [hsplit, Finset.sum_union hdisj, hmin_eq, ih (2 ^ k * U) le_rfl]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj1 : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have hpow_le : 2 ^ (j + 1) * U ≤ 2 ^ k * U := Nat.mul_le_mul_right U (Nat.pow_le_pow_right (by norm_num) hj1)
      rw [min_eq_left hpow_le, min_eq_left (hpow_le.trans (le_of_lt hle))]

/-- Dyadic sum assembly for `omega27T3_smooth N x y L η`:
partitions `d, r ∈ Ioc U ⌊2 x exp η⌋₊` into exact dyadic blocks `(2^j U, 2^(j+1) U]`,
discards inactive pairs `(j, l)` where `trapCutoff` vanishes identically, counts at most `6 * J_M ≤ 18 * L`
active pairs, and applies `typeII_single_box_bound` to each active pair. -/
private lemma typeII_dyadic_sum_bound {N U M_hi J_M : ℕ} {x y L η C_RE : ℝ}
    (hL10000 : 10000 ≤ L) (hx4 : 4 ≤ x) (hxy : x < y) (hy2x : y ≤ 2 * x)
    (hN4x : (N : ℝ) = 4 * x) (hx_exp : Real.exp L = x) (hlogN : Real.log (N : ℝ) ≤ 2 * L)
    (hη_eq : η = L ^ (-(5 : ℝ))) (hη_le14 : η ≤ 1 / 4) (hC_RE_nn : 0 ≤ C_RE)
    (hU_def : U = omega27U x) (hU1 : 1 ≤ U) (hU_ge_half : x ^ ((1 : ℝ) / 5) / 2 ≤ (U : ℝ))
    (hMhi_def : M_hi = Nat.floor (2 * x * Real.exp η))
    (hJM_cov : M_hi ≤ 2 ^ J_M * U) (hJM_le : (J_M : ℝ) ≤ 3 * L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hband_mass : ∀ i : Fin 26, (1 : ℝ) / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1)
    (hexp_a_le : Real.exp (52 * L ^ (0.002 : ℝ)) ≤ Real.exp (L / 4))
    (hlogL_le : Real.log L ≤ L ^ (0.01 : ℝ))
    (hRE_at : ∀ {M N₂ Y : ℝ}, 1 ≤ Y → Y ≤ Real.exp (L / 2) →
      x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
      (N : ℝ) ≤ 32 * (M * N₂) → M * N₂ ≤ 1 * (N : ℝ) →
      ∀ {α β : ℕ → ℂ},
        InMobiusCoeffClass N M (omega27Z L) 6 L α →
        InCoeffClass N N₂ (omega27Z L) 1 β →
        ‖Q_Y_sgn N M N₂ Y L α β‖ ≤ C_RE * (M * N₂) * Y * L ^ (-(5.2 : ℝ))) :
    |omega27T3_smooth N x y L η| ≤
      86400 * Real.sqrt (320 * C_RE) * x * L ^ (-(1.088 : ℝ)) + 31104 * x * L ^ (-(3 : ℝ)) := by
  have hL_pos : 0 < L := by linarith only [hL10000]
  have hL1 : 1 ≤ L := by linarith only [hL10000]
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  set Z : ℝ := omega27Z L
  let BoxVal : ℕ → ℕ → ℝ := fun j l =>
    ∑ d ∈ (Finset.Ioc (2 ^ j * U) (min (2 ^ (j + 1) * U) M_hi)).filter (fun d => IsZRough Z d ∧ Nat.Coprime d N),
      ∑ r ∈ (Finset.Ioc (2 ^ l * U) (min (2 ^ (l + 1) * U) M_hi)).filter (fun r => IsZRough Z r ∧ Nat.Coprime r N),
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * omega27cV U r * omega27GN N L (d * r) *
          trapCutoff (Real.log x) (Real.log y) η (Real.log ((d * r : ℕ) : ℝ))
  -- Exact dyadic rewrite of `omega27T3_smooth N x y L η`:
  have hsm_eq : omega27T3_smooth N x y L η = ∑ jl ∈ Finset.range J_M ×ˢ Finset.range J_M, BoxVal jl.1 jl.2 := by
    unfold omega27T3_smooth
    rw [← hU_def, ← hMhi_def, Finset.sum_product]
    have hfilt_d : ∀ f : ℕ → ℝ,
        (∑ d ∈ (Finset.Ioc U M_hi).filter (fun d => IsZRough Z d ∧ Nat.Coprime d N), f d) =
        ∑ j ∈ Finset.range J_M,
          ∑ d ∈ (Finset.Ioc (2 ^ j * U) (min (2 ^ (j + 1) * U) M_hi)).filter (fun d => IsZRough Z d ∧ Nat.Coprime d N), f d := by
      intro f
      simp_rw [Finset.sum_filter]
      exact sum_Ioc_dyadic_exact U M_hi J_M hJM_cov (fun d => if IsZRough Z d ∧ Nat.Coprime d N then f d else 0)
    rw [hfilt_d]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hinner : ∀ d ∈ (Finset.Ioc (2 ^ j * U) (min (2 ^ (j + 1) * U) M_hi)).filter (fun d => IsZRough Z d ∧ Nat.Coprime d N),
        (∑ r ∈ (Finset.Ioc U M_hi).filter (fun r => IsZRough Z r ∧ Nat.Coprime r N),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * omega27cV U r * omega27GN N L (d * r) *
            trapCutoff (Real.log x) (Real.log y) η (Real.log ((d * r : ℕ) : ℝ))) =
        ∑ l ∈ Finset.range J_M,
          ∑ r ∈ (Finset.Ioc (2 ^ l * U) (min (2 ^ (l + 1) * U) M_hi)).filter (fun r => IsZRough Z r ∧ Nat.Coprime r N),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * omega27cV U r * omega27GN N L (d * r) *
              trapCutoff (Real.log x) (Real.log y) η (Real.log ((d * r : ℕ) : ℝ)) := fun d _ => hfilt_d _
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  -- Active pairs `(j, l)`: `2^j U < M_hi`, `2^l U < M_hi`, and `N ≤ 32 * M * N₂` & `M * N₂ ≤ N`!
  let Act : Finset (ℕ × ℕ) := (Finset.range J_M ×ˢ Finset.range J_M).filter (fun jl =>
    2 ^ jl.1 * U ≤ M_hi ∧ 2 ^ jl.2 * U ≤ M_hi ∧
    (N : ℝ) ≤ 32 * (((2 ^ jl.1 * U : ℕ) : ℝ) * ((2 ^ jl.2 * U : ℕ) : ℝ)) ∧
    ((2 ^ jl.1 * U : ℕ) : ℝ) * ((2 ^ jl.2 * U : ℕ) : ℝ) ≤ (N : ℝ))
  have hinact_zero : ∀ jl ∈ Finset.range J_M ×ˢ Finset.range J_M, jl ∉ Act → BoxVal jl.1 jl.2 = 0 := by
    intro ⟨j, l⟩ hjl hnot
    dsimp only [BoxVal]
    refine Finset.sum_eq_zero (fun d hd => Finset.sum_eq_zero (fun r hr => ?_))
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1 with ⟨hd_lo, hd_hi⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1 with ⟨hr_lo, hr_hi⟩
    have hj_le : 2 ^ j * U ≤ M_hi := le_of_lt (lt_of_lt_of_le hd_lo (hd_hi.trans (min_le_right _ _)))
    have hl_le : 2 ^ l * U ≤ M_hi := le_of_lt (lt_of_lt_of_le hr_lo (hr_hi.trans (min_le_right _ _)))
    have hd_lo_r : ((2 ^ j * U : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hd_lo
    have hr_lo_r : ((2 ^ l * U : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast hr_lo
    have hd_hi_r : (d : ℝ) ≤ 2 * ((2 ^ j * U : ℕ) : ℝ) := by
      have h1 : d ≤ 2 ^ (j + 1) * U := hd_hi.trans (min_le_left _ _)
      have h2 : (d : ℝ) ≤ ((2 ^ (j + 1) * U : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2 ⊢; rw [pow_succ'] at h2; linarith only [h2]
    have hr_hi_r : (r : ℝ) ≤ 2 * ((2 ^ l * U : ℕ) : ℝ) := by
      have h1 : r ≤ 2 ^ (l + 1) * U := hr_hi.trans (min_le_left _ _)
      have h2 : (r : ℝ) ≤ ((2 ^ (l + 1) * U : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2 ⊢; rw [pow_succ'] at h2; linarith only [h2]
    have hdr_pos : (0 : ℝ) < ((d * r : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hfail : ¬ ((N : ℝ) ≤ 32 * (((2 ^ j * U : ℕ) : ℝ) * ((2 ^ l * U : ℕ) : ℝ)) ∧
        ((2 ^ j * U : ℕ) : ℝ) * ((2 ^ l * U : ℕ) : ℝ) ≤ (N : ℝ)) :=
      fun h => hnot (Finset.mem_filter.mpr ⟨hjl, hj_le, hl_le, h.1, h.2⟩)
    have htrap0 : trapCutoff (Real.log x) (Real.log y) η (Real.log ((d * r : ℕ) : ℝ)) = 0 := by
      by_cases hlt : 32 * (((2 ^ j * U : ℕ) : ℝ) * ((2 ^ l * U : ℕ) : ℝ)) < (N : ℝ)
      · -- Upper bound `d * r ≤ 4 * M * N₂ < N / 8 = x / 2 ≤ x * exp(-η)`!
        have hdr_le : ((d * r : ℕ) : ℝ) ≤ x * Real.exp (-η) := by
          have h1 : ((d * r : ℕ) : ℝ) ≤ 4 * (((2 ^ j * U : ℕ) : ℝ) * ((2 ^ l * U : ℕ) : ℝ)) := by
            rw [Nat.cast_mul]
            have := mul_le_mul hd_hi_r hr_hi_r (Nat.cast_nonneg r) (by positivity)
            linarith only [this]
          have h2 : 1 / 2 ≤ Real.exp (-η) := by linarith only [Real.add_one_le_exp (-η), hη_le14]
          nlinarith only [h1, hlt, hN4x, h2, hx4]
        have hlog_le : Real.log ((d * r : ℕ) : ℝ) ≤ Real.log x - η := by
          have h1 := Real.log_le_log hdr_pos hdr_le
          rw [Real.log_mul (by linarith only [hx4]) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
          linarith only [h1]
        exact trapCutoff_eq_zero_of_le hη_pos hlog_le
      · push Not at hlt
        have hgt : (N : ℝ) < ((2 ^ j * U : ℕ) : ℝ) * ((2 ^ l * U : ℕ) : ℝ) := by
          by_contra hle; push Not at hle; exact hfail ⟨hlt, hle⟩
        -- Lower bound `d * r > M * N₂ > N = 4 * x ≥ y * exp η`!
        have hexp_le : Real.exp η ≤ 2 := by
          have h1 := Real.exp_bound (x := η) (n := 2) (by rw [abs_of_pos hη_pos]; linarith only [hη_le14]) (by norm_num)
          have hsum : (∑ m ∈ Finset.range 2, η ^ m / (m.factorial : ℝ)) = 1 + η := by
            rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
          rw [hsum, abs_le] at h1
          have hrem : |η| ^ 2 * ((2 : ℕ) + 1) / ((Nat.factorial 2 : ℕ) * (2 : ℕ)) ≤ 1 / 8 := by
            rw [abs_of_pos hη_pos]; norm_num; nlinarith only [hη_pos, hη_le14]
          linarith only [h1.2, hrem, hη_le14]
        have hdr_ge : y * Real.exp η ≤ ((d * r : ℕ) : ℝ) := by
          have h1 : ((2 ^ j * U : ℕ) : ℝ) * ((2 ^ l * U : ℕ) : ℝ) < ((d * r : ℕ) : ℝ) := by
            conv_rhs => rw [Nat.cast_mul]
            exact mul_lt_mul'' hd_lo_r hr_lo_r (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have h2 : y * Real.exp η ≤ (2 * x) * 2 :=
            mul_le_mul hy2x hexp_le (le_of_lt (Real.exp_pos η)) (by linarith only [hx4])
          linarith only [h1, hgt, hN4x, h2]
        have hlog_ge : Real.log y + η ≤ Real.log ((d * r : ℕ) : ℝ) := by
          have h1 := Real.log_le_log (mul_pos (by linarith only [hx4, hxy]) (Real.exp_pos η)) hdr_ge
          rw [Real.log_mul (by linarith only [hx4, hxy]) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
          linarith only [h1]
        exact trapCutoff_eq_zero_of_ge hη_pos hlog_ge
    rw [htrap0, mul_zero]
  -- Cardinality bound `Act.card ≤ 6 * J_M ≤ 18 * L`!
  have hAct_card : (Act.card : ℝ) ≤ 18 * L := by
    have hfib : Act.card = ∑ j ∈ Finset.range J_M, ((Finset.range J_M).filter (fun l => (j, l) ∈ Act)).card := by
      have hsub_act : Act ⊆ Finset.range J_M ×ˢ Finset.range J_M := Finset.filter_subset _ _
      have h1 : Act.card = ∑ jl ∈ Finset.range J_M ×ˢ Finset.range J_M, if jl ∈ Act then 1 else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_act,
            Finset.sum_const, smul_eq_mul, mul_one]
      rw [h1, Finset.sum_product]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hper_j : ∀ j ∈ Finset.range J_M, ((Finset.range J_M).filter (fun l => (j, l) ∈ Act)).card ≤ 6 := by
      intro j _
      set S_j := (Finset.range J_M).filter (fun l => (j, l) ∈ Act)
      by_cases hne : S_j.Nonempty
      · set l₀ := S_j.min' hne
        have hl0_mem : l₀ ∈ S_j := Finset.min'_mem S_j hne
        have hl0_act : (j, l₀) ∈ Act := (Finset.mem_filter.mp hl0_mem).2
        have hlo0 : (N : ℝ) ≤ 32 * (((2 ^ j * U : ℕ) : ℝ) * ((2 ^ l₀ * U : ℕ) : ℝ)) :=
          (Finset.mem_filter.mp hl0_act).2.2.2.1
        have hsub : S_j ⊆ Finset.Ico l₀ (l₀ + 6) := by
          intro l hl
          have hle_min : l₀ ≤ l := Finset.min'_le S_j l hl
          have hl_act : (j, l) ∈ Act := (Finset.mem_filter.mp hl).2
          have hhi_l : ((2 ^ j * U : ℕ) : ℝ) * ((2 ^ l * U : ℕ) : ℝ) ≤ (N : ℝ) :=
            (Finset.mem_filter.mp hl_act).2.2.2.2
          refine Finset.mem_Ico.mpr ⟨hle_min, ?_⟩
          by_contra hge; push Not at hge
          have hpow : (64 : ℝ) * ((2 ^ l₀ : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) := by
            have h1 : 2 ^ (l₀ + 6) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hge
            have h2 : 2 ^ (l₀ + 6) = 64 * 2 ^ l₀ := by rw [pow_add]; ring
            rw [h2] at h1; exact_mod_cast h1
          have hprod : 64 * (((2 ^ j * U : ℕ) : ℝ) * ((2 ^ l₀ * U : ℕ) : ℝ)) ≤
              ((2 ^ j * U : ℕ) : ℝ) * ((2 ^ l * U : ℕ) : ℝ) := by
            push_cast at hpow ⊢
            have hnn : 0 ≤ (2 : ℝ) ^ j * (U : ℝ) * (U : ℝ) := by positivity
            nlinarith only [hpow, hnn]
          linarith only [hlo0, hhi_l, hprod, hN4x, hx4]
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hcard_nat : Act.card ≤ 6 * J_M := by
      rw [hfib]
      calc (∑ j ∈ Finset.range J_M, ((Finset.range J_M).filter (fun l => (j, l) ∈ Act)).card)
          ≤ ∑ _j ∈ Finset.range J_M, 6 := Finset.sum_le_sum hper_j
        _ = 6 * J_M := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have h1 : (Act.card : ℝ) ≤ 6 * (J_M : ℝ) := by exact_mod_cast hcard_nat
    linarith only [h1, hJM_le]
  -- Bound each active box `(j, l) ∈ Act` via `typeII_single_box_bound`!
  have hact_bd : ∀ jl ∈ Act, |BoxVal jl.1 jl.2| ≤
      4800 * Real.sqrt (320 * C_RE) * x * L ^ (-(2.088 : ℝ)) + 1728 * x * L ^ (-(4 : ℝ)) := by
    intro ⟨j, l⟩ hjl
    rcases Finset.mem_filter.mp hjl with ⟨_, hj_le, hl_le, hN_le32, hMN_leN⟩
    have hM1_pos : 1 ≤ 2 ^ j * U := Nat.mul_pos (pow_pos (by norm_num) j) hU1
    have hN1_pos : 1 ≤ 2 ^ l * U := Nat.mul_pos (pow_pos (by norm_num) l) hU1
    have hM12 : 2 ^ j * U ≤ min (2 ^ (j + 1) * U) M_hi :=
      le_min (Nat.mul_le_mul_right U (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))) hj_le
    have hM2_le : min (2 ^ (j + 1) * U) M_hi ≤ 2 * (2 ^ j * U) :=
      (min_le_left _ _).trans (by rw [pow_succ']; ring_nf; exact le_rfl)
    have hN12 : 2 ^ l * U ≤ min (2 ^ (l + 1) * U) M_hi :=
      le_min (Nat.mul_le_mul_right U (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ l))) hl_le
    have hN2_le : min (2 ^ (l + 1) * U) M_hi ≤ 2 * (2 ^ l * U) :=
      (min_le_left _ _).trans (by rw [pow_succ']; ring_nf; exact le_rfl)
    have hM_ge : x ^ ((1 : ℝ) / 5) / 2 ≤ ((2 ^ j * U : ℕ) : ℝ) :=
      hU_ge_half.trans (by exact_mod_cast Nat.le_mul_of_pos_left U (pow_pos (by norm_num) j))
    have hN_ge : x ^ ((1 : ℝ) / 5) / 2 ≤ ((2 ^ l * U : ℕ) : ℝ) :=
      hU_ge_half.trans (by exact_mod_cast Nat.le_mul_of_pos_left U (pow_pos (by norm_num) l))
    exact typeII_single_box_bound (U := U) hL10000 hx4 hxy hy2x hN4x hx_exp hlogN hη_eq hC_RE_nn
      rfl rfl hM1_pos hM12 hM2_le hN1_pos hN12 hN2_le hMN_leN hP_disj hband_mass hexp_a_le hlogL_le
      (fun {Y} hY1 hY_le {α β} hα hβ => hRE_at hY1 hY_le hM_ge hN_ge hN_le32 (by linarith only [hMN_leN]) hα hβ)
  -- Sum over `Act`!
  rw [hsm_eq, ← Finset.sum_subset (Finset.filter_subset _ _) hinact_zero]
  have hpow1 : L * L ^ (-(2.088 : ℝ)) = L ^ (-(1.088 : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL_pos]; congr 1; norm_num
  have hpow2 : L * L ^ (-(4 : ℝ)) = L ^ (-(3 : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL_pos]; congr 1; norm_num
  calc |∑ jl ∈ Act, BoxVal jl.1 jl.2|
      ≤ ∑ jl ∈ Act, |BoxVal jl.1 jl.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _jl ∈ Act, (4800 * Real.sqrt (320 * C_RE) * x * L ^ (-(2.088 : ℝ)) + 1728 * x * L ^ (-(4 : ℝ))) :=
        Finset.sum_le_sum hact_bd
    _ = (Act.card : ℝ) * (4800 * Real.sqrt (320 * C_RE) * x * L ^ (-(2.088 : ℝ)) + 1728 * x * L ^ (-(4 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (18 * L) * (4800 * Real.sqrt (320 * C_RE) * x * L ^ (-(2.088 : ℝ)) + 1728 * x * L ^ (-(4 : ℝ))) :=
        mul_le_mul_of_nonneg_right hAct_card (by positivity)
    _ = 86400 * Real.sqrt (320 * C_RE) * x * (L * L ^ (-(2.088 : ℝ))) + 31104 * x * (L * L ^ (-(4 : ℝ))) := by ring
    _ = 86400 * Real.sqrt (320 * C_RE) * x * L ^ (-(1.088 : ℝ)) + 31104 * x * L ^ (-(3 : ℝ)) := by rw [hpow1, hpow2]

/-- **Proposition 6.1(3) (`paper/main.tex` eq. (6.3), Type II Estimate):**
Combining the unconditional minor-arc theorem `(RE1)` with the `QRH(θ)` major-arc theorem `(RE2)`
(`ConcreteOmega27RE2.concreteOmega27_RE_combined_unit` at `K = 26, A = 5.2`), there exist `C_II ≥ 0`
and `N₀ ≥ 8` such that for every even `N ≥ N₀`, with `x = N / 4` and `L = Real.log x`, uniformly
for all `y ∈ (x, 2 * x]`:
`|omega27T3 N x y L| ≤ C_II * x * L ^ (-1.05)`. -/
theorem omega27_typeII_estimate {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hPNT : MobiusPNTBound) (hQRH : QRHPrimeSumInput θ) :
    ∃ (C_II : ℝ) (N₀ : ℕ), 0 ≤ C_II ∧ 8 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N → Even N →
        ∀ {y : ℝ}, (N : ℝ) / 4 < y → y ≤ 2 * ((N : ℝ) / 4) →
          |omega27T3 N ((N : ℝ) / 4) y (Real.log ((N : ℝ) / 4))| ≤
            C_II * ((N : ℝ) / 4) * (Real.log ((N : ℝ) / 4)) ^ (-(1.05 : ℝ)) := by
  obtain ⟨C_RE, L_RE, hCRE_nn, _, hRE⟩ :=
    concreteOmega27_RE_combined_unit hθ hθ1 hPNT hQRH 2 32 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L_band, _, hband⟩ := omega27Band_mertens_threshold 2 (by norm_num)
  obtain ⟨L_Z, _, hLZ⟩ := exists_exp_neg_rpow_le_rpow_neg (c := 1) (α := (0.24 : ℝ)) zero_lt_one (by norm_num) 5
  obtain ⟨L_a, _, hLa⟩ := exists_const_mul_rpow_le_rpow 400 0.002 1 (by norm_num) (by norm_num)
  obtain ⟨L_sq, _, hLsq⟩ := exists_exp_neg_rpow_le_rpow_neg (c := (1 : ℝ) / 2) (α := (1 : ℝ)) (by norm_num) zero_lt_one 4
  obtain ⟨L_log, _, hLlog⟩ := exists_const_mul_rpow_le_rpow 200 0.005 0.01 (by norm_num) (by norm_num)
  let L₀ : ℝ := max (max (max L_RE L_band) (max L_Z L_a)) (max (max L_sq L_log) 10000)
  have hL₀_10000 : 10000 ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
  let N₀ : ℕ := max 8 (Nat.ceil (4 * Real.exp L₀))
  let C_II : ℝ := 100000 * Real.sqrt (320 * C_RE) + 50000
  refine ⟨C_II, N₀, by positivity, le_max_left _ _, ?_⟩
  intro N hN _ y hxy hy2x
  set x : ℝ := (N : ℝ) / 4
  set L : ℝ := Real.log x
  have hx_ge : Real.exp L₀ ≤ x := by
    have h1 : 4 * Real.exp L₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 8 _).trans hN)
    dsimp only [x]; linarith only [h1]
  have hL_ge : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hx_ge; rwa [Real.log_exp] at this
  have hL10000 : 10000 ≤ L := hL₀_10000.trans hL_ge
  have hL_pos : 0 < L := by linarith only [hL10000]
  have hL1 : 1 ≤ L := by linarith only [hL10000]
  have hx_exp : Real.exp L = x := Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hx_ge)
  have hx4 : 4 ≤ x := by linarith only [Real.add_one_le_exp L, hx_exp, hL10000]
  have hN4x : (N : ℝ) = 4 * x := by dsimp only [x]; ring
  have hN2 : 2 ≤ N := by omega
  have hlogN : Real.log (N : ℝ) ≤ 2 * L := by
    rw [hN4x, Real.log_mul (by norm_num) (by linarith only [hx4]), ← hx_exp, Real.log_exp]
    have hlog4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith only [hlog4, hL10000]
  obtain ⟨hP_disj, _, hband_mass, _⟩ := hband (by omega : 1 ≤ N)
    (((le_max_right L_RE L_band).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL_ge)) hlogN
  have hLa_bd : 400 * L ^ (0.002 : ℝ) ≤ L := by
    have h := hLa L (((le_max_right L_Z L_a).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL_ge))
    rwa [Real.rpow_one] at h
  have hexp_a_le : Real.exp (52 * L ^ (0.002 : ℝ)) ≤ Real.exp (L / 4) :=
    Real.exp_le_exp.mpr (by linarith only [hLa_bd, Real.rpow_nonneg (le_of_lt hL_pos) (0.002 : ℝ)])
  have hN_large : Real.exp (54 * L ^ (0.002 : ℝ)) < (N : ℝ) / 3 := by
    have h1 : Real.exp (54 * L ^ (0.002 : ℝ)) < Real.exp L :=
      Real.exp_lt_exp.mpr (by linarith only [hLa_bd, Real.rpow_nonneg (le_of_lt hL_pos) (0.002 : ℝ), hL10000])
    linarith only [h1, hx_exp, hN4x, hx4]
  have hGN01 : ∀ k : ℕ, 3 * k ≤ 2 * N → 0 ≤ omega27GN N L k ∧ omega27GN N L k ≤ 1 :=
    fun k hk => (omega27GN_zero_or_one_and_cardFactors hL1 hP_disj hN_large hk).2.1
  set η : ℝ := L ^ (-(5 : ℝ))
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hL_pos _
  have hη_le14 : η ≤ 1 / 4 := by
    dsimp only [η]; rw [Real.rpow_neg (le_of_lt hL_pos)]
    have h4L : (4 : ℝ) ≤ L ^ (5 : ℝ) := by
      have h1 : L ≤ L ^ (5 : ℝ) := by
        conv_lhs => rw [← Real.rpow_one L]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      linarith only [h1, hL10000]
    rw [one_div]; exact (inv_le_inv₀ (Real.rpow_pos_of_pos hL_pos _) (by norm_num)).mpr h4L
  have hlogL_le : Real.log L ≤ L ^ (0.01 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (0.005 : ℝ))
    rw [Real.log_rpow hL_pos] at h1
    have h2 : Real.log L ≤ 200 * L ^ (0.005 : ℝ) := by linarith only [h1]
    have h3 := hLlog L (((le_max_right L_sq L_log).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL_ge))
    exact h2.trans h3
  set U : ℕ := omega27U x
  have hx15_ge2 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
    rw [← hx_exp, ← Real.exp_mul]
    have h1 := Real.add_one_le_exp (L * ((1 : ℝ) / 5))
    linarith only [h1, hL10000]
  have hU1 : 1 ≤ U := Nat.le_floor (by linarith only [hx15_ge2])
  have hU_ge_half : x ^ ((1 : ℝ) / 5) / 2 ≤ (U : ℝ) := by
    have h1 := Nat.sub_one_lt_floor (x ^ ((1 : ℝ) / 5))
    dsimp only [U, omega27U]
    linarith only [h1, hx15_ge2]
  set M_hi : ℕ := Nat.floor (2 * x * Real.exp η)
  set J_M : ℕ := Nat.ceil (2 * L / Real.log 2) + 2
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_gt]
  have hJM_le : (J_M : ℝ) ≤ 3 * L := by
    dsimp only [J_M]; push_cast
    have hceil := Nat.ceil_lt_add_one (a := 2 * L / Real.log 2)
      (div_nonneg (by linarith only [hL_pos]) (le_of_lt hlog2_pos))
    have hdiv : 2 * L / Real.log 2 ≤ 2.9 * L := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_gt, hL_pos]
    linarith only [hceil, hdiv, hL10000]
  have hJM_cov : M_hi ≤ 2 ^ J_M * U := by
    have hexp_le2 : Real.exp η ≤ 2 := by
      have h1 := Real.exp_bound (x := η) (n := 2) (by rw [abs_of_pos hη_pos]; linarith only [hη_le14]) (by norm_num)
      have hsum : (∑ m ∈ Finset.range 2, η ^ m / (m.factorial : ℝ)) = 1 + η := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
      rw [hsum, abs_le] at h1
      have hrem : |η| ^ 2 * ((2 : ℕ) + 1) / ((Nat.factorial 2 : ℕ) * (2 : ℕ)) ≤ 1 / 8 := by
        rw [abs_of_pos hη_pos]; norm_num; nlinarith only [hη_pos, hη_le14]
      linarith only [h1.2, hrem, hη_le14]
    have hMhi_le : (M_hi : ℝ) ≤ Real.exp (2 * L) := by
      have h1 : (M_hi : ℝ) ≤ 4 * x :=
        (Nat.floor_le (by positivity)).trans (by nlinarith only [hexp_le2, hx4])
      have h2 : 4 * x ≤ Real.exp (2 * L) := by
        rw [show (2 * L : ℝ) = L + L by ring, Real.exp_add, hx_exp]
        exact mul_le_mul_of_nonneg_right hx4 (by linarith only [hx4])
      exact h1.trans h2
    have hexp_le2JM : Real.exp (2 * L) ≤ ((2 ^ J_M : ℕ) : ℝ) := by
      have h1 : 2 * L ≤ (J_M : ℝ) * Real.log 2 := by
        have hc : 2 * L / Real.log 2 ≤ (J_M : ℝ) := by
          dsimp only [J_M]; push_cast; linarith only [Nat.le_ceil (2 * L / Real.log 2)]
        exact (div_le_iff₀ hlog2_pos).mp hc
      have h2 : Real.exp ((J_M : ℝ) * Real.log 2) = ((2 ^ J_M : ℕ) : ℝ) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Nat.cast_pow]
        norm_num
      rw [← h2]; exact Real.exp_le_exp.mpr h1
    have hMhi_le_2JM : M_hi ≤ 2 ^ J_M := by exact_mod_cast hMhi_le.trans hexp_le2JM
    exact hMhi_le_2JM.trans (Nat.le_mul_of_pos_right _ hU1)
  have hRE_at : ∀ {M N₂ Y : ℝ}, 1 ≤ Y → Y ≤ Real.exp (L / 2) →
      x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
      (N : ℝ) ≤ 32 * (M * N₂) → M * N₂ ≤ 1 * (N : ℝ) →
      ∀ {α β : ℕ → ℂ},
        InMobiusCoeffClass N M (omega27Z L) 6 L α →
        InCoeffClass N N₂ (omega27Z L) 1 β →
        ‖Q_Y_sgn N M N₂ Y L α β‖ ≤ C_RE * (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by
    intro M N₂ Y hY1 _ hM_ge hN_ge hN32 hMN_le α β hα hβ
    exact hRE hN2 (((le_max_left L_RE L_band).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL_ge))
      (le_of_eq hx_exp) hlogN (by linarith only [hY1]) hM_ge hN_ge hN32 hMN_le hα hβ
  -- Combine the 3 bounds: coprime deletion + smoothing + dyadic sum!
  have herr_cop := typeII_coprime_deletion_err hN2 hL1 hx4 hxy hy2x hN4x hlogN hGN01
  have herr_sm := typeII_smoothing_err hL1 hx4 hxy hy2x hN4x hlogN hη_pos hη_le14 hGN01
  have herr_dy : |omega27T3_smooth N x y L η| ≤
      86400 * Real.sqrt (320 * C_RE) * x * L ^ (-(1.088 : ℝ)) + 31104 * x * L ^ (-(3 : ℝ)) :=
    typeII_dyadic_sum_bound hL10000 hx4 hxy hy2x hN4x hx_exp hlogN
      rfl hη_le14 hCRE_nn rfl hU1 hU_ge_half rfl hJM_cov hJM_le hP_disj hband_mass hexp_a_le hlogL_le hRE_at
  have hcop_le : 96 * L ^ 3 * x / omega27Z L ≤ 96 * x * L ^ (-(1.05 : ℝ)) := by
    have hZ_inv : (omega27Z L)⁻¹ ≤ L ^ (-(5 : ℝ)) := by
      unfold omega27Z; rw [← Real.exp_neg]
      have h := hLZ L (((le_max_left L_Z L_a).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL_ge))
      rwa [one_mul] at h
    have hpow : L ^ 3 * L ^ (-(5 : ℝ)) ≤ L ^ (-(1.05 : ℝ)) := by
      rw [← Real.rpow_natCast L 3, ← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    rw [div_eq_mul_inv]
    calc 96 * L ^ 3 * x * (omega27Z L)⁻¹
        ≤ 96 * L ^ 3 * x * L ^ (-(5 : ℝ)) := mul_le_mul_of_nonneg_left hZ_inv (by positivity)
      _ = 96 * x * (L ^ 3 * L ^ (-(5 : ℝ))) := by ring
      _ ≤ 96 * x * L ^ (-(1.05 : ℝ)) := mul_le_mul_of_nonneg_left hpow (by linarith only [hx4])
  have hsm_le : 60 * L ^ 2 * η * x + 32 * L * Real.sqrt x ≤ 92 * x * L ^ (-(1.05 : ℝ)) := by
    have h1 : L ^ 2 * η ≤ L ^ (-(1.05 : ℝ)) := by
      dsimp only [η]; rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hsqrt_eq : Real.sqrt x = x * Real.exp (-(L / 2)) := by
      rw [← hx_exp, Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    have hexp_sq : Real.exp (-(L / 2)) ≤ L ^ (-(4 : ℝ)) := by
      have h := hLsq L (((le_max_left L_sq L_log).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL_ge))
      rw [Real.rpow_one] at h; convert h using 2; ring
    have h2 : L * Real.sqrt x ≤ x * L ^ (-(1.05 : ℝ)) := by
      rw [hsqrt_eq]
      have hpow : L * L ^ (-(4 : ℝ)) ≤ L ^ (-(1.05 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      calc L * (x * Real.exp (-(L / 2))) ≤ L * (x * L ^ (-(4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_sq (by linarith only [hx4])) (le_of_lt hL_pos)
        _ = x * (L * L ^ (-(4 : ℝ))) := by ring
        _ ≤ x * L ^ (-(1.05 : ℝ)) := mul_le_mul_of_nonneg_left hpow (by linarith only [hx4])
    have h1' : 60 * L ^ 2 * η * x ≤ 60 * x * L ^ (-(1.05 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 60 * x by linarith only [hx4])
      linarith only [this]
    linarith only [h1', h2]
  have hdy_le : 86400 * Real.sqrt (320 * C_RE) * x * L ^ (-(1.088 : ℝ)) + 31104 * x * L ^ (-(3 : ℝ)) ≤
      (86400 * Real.sqrt (320 * C_RE) + 31104) * x * L ^ (-(1.05 : ℝ)) := by
    have hp1 : L ^ (-(1.088 : ℝ)) ≤ L ^ (-(1.05 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hp2 : L ^ (-(3 : ℝ)) ≤ L ^ (-(1.05 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left hp1 (show 0 ≤ 86400 * Real.sqrt (320 * C_RE) * x by positivity)
    have h2 := mul_le_mul_of_nonneg_left hp2 (show 0 ≤ 31104 * x by linarith only [hx4])
    linarith only [h1, h2]
  have htri : |omega27T3 N x y L| ≤
      |omega27T3 N x y L - omega27T3_cop N x y L| +
      |omega27T3_cop N x y L - omega27T3_smooth N x y L η| +
      |omega27T3_smooth N x y L η| := by
    have h1 := abs_add_le (omega27T3 N x y L - omega27T3_cop N x y L)
      (omega27T3_cop N x y L - omega27T3_smooth N x y L η + omega27T3_smooth N x y L η)
    have h2 := abs_add_le (omega27T3_cop N x y L - omega27T3_smooth N x y L η) (omega27T3_smooth N x y L η)
    have heq : omega27T3 N x y L = (omega27T3 N x y L - omega27T3_cop N x y L) +
        (omega27T3_cop N x y L - omega27T3_smooth N x y L η + omega27T3_smooth N x y L η) := by ring
    conv_lhs => rw [heq]
    linarith only [h1, h2]
  have hC_ge : (86400 * Real.sqrt (320 * C_RE) + 31104 + 96 + 92) * (x * L ^ (-(1.05 : ℝ))) ≤
      C_II * (x * L ^ (-(1.05 : ℝ))) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith only [hx4]) (Real.rpow_nonneg (le_of_lt hL_pos) _))
    dsimp only [C_II]
    linarith only [Real.sqrt_nonneg (320 * C_RE)]
  linarith only [htri, herr_cop, herr_sm, herr_dy, hcop_le, hsm_le, hdy_le, hC_ge]

end TypeIIEstimate

/-! ## Section 3: Final Deduction of Theorem 1.5 (`Ω(N - p) = 27`) -/

section MainTheoremOmega27

/-- Prime-weighted count `Θ_N(x, y) = ∑_{x < p ≤ y, p prime} (log p) * G_N(p)`
(`paper/main.tex` §6.3, line 1081). -/
def omega27ThetaN (N : ℕ) (x y L : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc (Nat.floor x) (Nat.floor y)).filter Nat.Prime,
    Real.log (p : ℝ) * omega27GN N L p

/-- Unweighted prime count `P_N(x) = ∑_{x < p ≤ 2 x, p prime} G_N(p)`
(`paper/main.tex` §6.3, line 1086). -/
def omega27PN (N : ℕ) (x L : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc (Nat.floor x) (Nat.floor (2 * x))).filter Nat.Prime,
    omega27GN N L p

/-- **Asymptotic Formula for `Θ_N(x, y)` (`paper/main.tex` §6.3):**
Combining the adapted sifted Vaughan identity (`omega27_sifted_vaughan`), the Type I estimate
(`omega27_typeI_estimate`), the Type II estimate (`omega27_typeII_estimate`), and unconditional
Chebyshev prime-power removal (`chebyshev_prime_powers_Ioc_le`), under `Omega27ClassicalInputs θ`
there exist `C_θ ≥ 0` and `N₀ ≥ 8` such that for every even `N ≥ N₀`, with `x = N / 4` and
`L = Real.log x`, uniformly for all `y ∈ (x, 2 * x]`:
`|omega27ThetaN N x y L - omega27MN N x y L| ≤ C_θ * x * L ^ (-1.05)`. -/
theorem omega27_theta_approx {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hIn : Omega27ClassicalInputs θ) :
    ∃ (C_θ : ℝ) (N₀ : ℕ), 0 ≤ C_θ ∧ 8 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N → Even N →
        ∀ {y : ℝ}, (N : ℝ) / 4 < y → y ≤ 2 * ((N : ℝ) / 4) →
          |omega27ThetaN N ((N : ℝ) / 4) y (Real.log ((N : ℝ) / 4)) -
            omega27MN N ((N : ℝ) / 4) y (Real.log ((N : ℝ) / 4))| ≤
            C_θ * ((N : ℝ) / 4) * (Real.log ((N : ℝ) / 4)) ^ (-(1.05 : ℝ)) := by
  obtain ⟨C_I, N_I, hCI_nn, _, hI⟩ := omega27_typeI_estimate hIn.hPNT hIn.hBV (A_I := 2) (by norm_num)
  obtain ⟨C_II, N_II, hCII_nn, _, hII⟩ :=
    omega27_typeII_estimate hθ hθ1 hIn.hPNT (hIn.hQRH_bridge hIn.hQRH)
  obtain ⟨L_band, _, hband⟩ := omega27Band_mertens_threshold 2 (by norm_num)
  obtain ⟨L_a, _, hLa⟩ := exists_const_mul_rpow_le_rpow 400 0.002 1 (by norm_num) (by norm_num)
  obtain ⟨L_Z, _, hLZ⟩ := exists_const_mul_rpow_le_rpow 2 0.24 1 (by norm_num) (by norm_num)
  obtain ⟨L_sq, _, hLsq⟩ := exists_exp_neg_rpow_le_rpow_neg (c := (1 : ℝ) / 2) (α := (1 : ℝ)) (by norm_num) zero_lt_one 4
  let L₀ : ℝ := max (max L_band L_a) (max (max L_Z L_sq) 10000)
  have hL₀_10000 : 10000 ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
  let N₀ : ℕ := max (max N_I N_II) (max 8 (Nat.ceil (4 * Real.exp L₀)))
  let C_θ : ℝ := C_I + C_II + 20
  refine ⟨C_θ, N₀, by positivity, (le_max_left 8 _).trans (le_max_right _ _), ?_⟩
  intro N hN hNeven y hxy hy2x
  set x : ℝ := (N : ℝ) / 4
  set L : ℝ := Real.log x
  have hN_NI : N_I ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_NII : N_II ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hx_ge : Real.exp L₀ ≤ x := by
    have h1 : 4 * Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 8 _).trans (le_max_right _ _)).trans hN)
    dsimp only [x]; linarith only [h1]
  have hL_ge : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hx_ge; rwa [Real.log_exp] at this
  have hL10000 : 10000 ≤ L := hL₀_10000.trans hL_ge
  have hL_pos : 0 < L := by linarith only [hL10000]
  have hL1 : 1 ≤ L := by linarith only [hL10000]
  have hx_exp : Real.exp L = x := Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hx_ge)
  have hx4 : 4 ≤ x := by linarith only [Real.add_one_le_exp L, hx_exp, hL10000]
  have hN4x : (N : ℝ) = 4 * x := by dsimp only [x]; ring
  have hlogN : Real.log (N : ℝ) ≤ 2 * L := by
    rw [hN4x, Real.log_mul (by norm_num) (by linarith only [hx4]), ← hx_exp, Real.log_exp]
    have hlog4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith only [hlog4, hL10000]
  obtain ⟨hP_disj, _, _, _⟩ := hband (by omega : 1 ≤ N)
    (((le_max_left L_band L_a).trans (le_max_left _ _)).trans hL_ge) hlogN
  have hLa_bd : 400 * L ^ (0.002 : ℝ) ≤ L := by
    have h := hLa L (((le_max_right L_band L_a).trans (le_max_left _ _)).trans hL_ge)
    rwa [Real.rpow_one] at h
  have hN_large : Real.exp (54 * L ^ (0.002 : ℝ)) < (N : ℝ) / 3 := by
    have h1 : Real.exp (54 * L ^ (0.002 : ℝ)) < Real.exp L :=
      Real.exp_lt_exp.mpr (by linarith only [hLa_bd, Real.rpow_nonneg (le_of_lt hL_pos) (0.002 : ℝ), hL10000])
    linarith only [h1, hx_exp, hN4x, hx4]
  have hGN01 : ∀ k ∈ Finset.Ioc (Nat.floor x) (Nat.floor y), 0 ≤ omega27GN N L k ∧ omega27GN N L k ≤ 1 := by
    intro k hk
    have hk_le : (k : ℝ) ≤ 2 * x := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2).trans ((Nat.floor_le (by linarith only [hx4, hxy])).trans hy2x)
    have h3k : 3 * k ≤ 2 * N := by
      have : (3 * k : ℝ) ≤ (2 * N : ℝ) := by linarith only [hk_le, hN4x]
      exact_mod_cast this
    exact (omega27GN_zero_or_one_and_cardFactors hL1 hP_disj hN_large h3k).2.1
  have hUx : omega27U x < Nat.floor x := by
    unfold omega27U
    have hx15 : x ^ ((1 : ℝ) / 5) ≤ x / 2 := by
      have h1 : Real.exp (L / 5) ≤ Real.exp (L - Real.log 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith only [hlog2, hL10000]
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), hx_exp] at h1
      rw [← hx_exp, ← Real.exp_mul]; convert h1 using 2; ring
    have hlt : (Nat.floor (x ^ ((1 : ℝ) / 5)) : ℝ) < (Nat.floor x : ℝ) := by
      have h1 := Nat.floor_le (Real.rpow_nonneg (by linarith only [hx4]) ((1 : ℝ) / 5))
      have h2 := Nat.sub_one_lt_floor x
      linarith only [h1, h2, hx15, hx4]
    exact_mod_cast hlt
  -- 1) Sifted Vaughan identity:
  have hV := omega27_sifted_vaughan (N := N) (L := L) (by linarith only [hx4]) (le_of_lt hxy) hy2x hUx hGN01
  -- 2) Type I bound:
  have hT12 : |(omega27T1 N x y L - omega27T2 N x y L) - omega27MN N x y L| ≤ C_I * x * L ^ (-(2 : ℝ)) :=
    hI hN_NI hNeven hxy hy2x
  -- 3) Type II bound:
  have hT3 : |omega27T3 N x y L| ≤ C_II * x * L ^ (-(1.05 : ℝ)) := hII hN_NII hNeven hxy hy2x
  -- 4) Prime-power removal (`|TN - ThetaN| ≤ 2 * √(2x) * log(2x)`):
  have hPP : |omega27TN N x y L - omega27ThetaN N x y L| ≤ 2 * Real.sqrt (2 * x) * Real.log (2 * x) := by
    unfold omega27TN omega27ThetaN
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc (Nat.floor x) (Nat.floor y)) Nat.Prime
      (fun k => ArithmeticFunction.vonMangoldt k * omega27GN N L k)).symm
    have hpr : (∑ k ∈ (Finset.Ioc (Nat.floor x) (Nat.floor y)).filter Nat.Prime,
          ArithmeticFunction.vonMangoldt k * omega27GN N L k) =
        ∑ p ∈ (Finset.Ioc (Nat.floor x) (Nat.floor y)).filter Nat.Prime,
          Real.log (p : ℝ) * omega27GN N L p :=
      Finset.sum_congr rfl (fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2])
    have hdiff : (∑ k ∈ Finset.Ioc (Nat.floor x) (Nat.floor y),
          ArithmeticFunction.vonMangoldt k * omega27GN N L k) -
        (∑ p ∈ (Finset.Ioc (Nat.floor x) (Nat.floor y)).filter Nat.Prime,
          Real.log (p : ℝ) * omega27GN N L p) =
        ∑ k ∈ (Finset.Ioc (Nat.floor x) (Nat.floor y)).filter (fun k => ¬ Nat.Prime k),
          ArithmeticFunction.vonMangoldt k * omega27GN N L k := by
      rw [hsplit, hpr]; ring
    rw [hdiff]
    have hnn : 0 ≤ ∑ k ∈ (Finset.Ioc (Nat.floor x) (Nat.floor y)).filter (fun k => ¬ Nat.Prime k),
        ArithmeticFunction.vonMangoldt k * omega27GN N L k :=
      Finset.sum_nonneg (fun k hk => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (hGN01 k (Finset.mem_filter.mp hk).1).1)
    rw [abs_of_nonneg hnn]
    have hsub : (Finset.Ioc (Nat.floor x) (Nat.floor y)).filter (fun k => ¬ Nat.Prime k) ⊆
        (Finset.Ioc (Nat.floor x) (Nat.floor (2 * x))).filter (fun k => ¬ Nat.Prime k) := by
      intro k hk; rcases Finset.mem_filter.mp hk with ⟨hI, hnp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hI).1,
        (Finset.mem_Ioc.mp hI).2.trans (Nat.floor_mono hy2x)⟩, hnp⟩
    calc (∑ k ∈ (Finset.Ioc (Nat.floor x) (Nat.floor y)).filter (fun k => ¬ Nat.Prime k),
            ArithmeticFunction.vonMangoldt k * omega27GN N L k)
        ≤ ∑ k ∈ (Finset.Ioc (Nat.floor x) (Nat.floor y)).filter (fun k => ¬ Nat.Prime k),
            ArithmeticFunction.vonMangoldt k :=
          Finset.sum_le_sum (fun k hk => by
            have h1 := (hGN01 k (Finset.mem_filter.mp hk).1).2
            calc ArithmeticFunction.vonMangoldt k * omega27GN N L k
                ≤ ArithmeticFunction.vonMangoldt k * 1 :=
                  mul_le_mul_of_nonneg_left h1 ArithmeticFunction.vonMangoldt_nonneg
              _ = ArithmeticFunction.vonMangoldt k := mul_one _)
      _ ≤ ∑ k ∈ (Finset.Ioc (Nat.floor x) (Nat.floor (2 * x))).filter (fun k => ¬ Nat.Prime k),
            ArithmeticFunction.vonMangoldt k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ 2 * Real.sqrt (2 * x) * Real.log (2 * x) := chebyshev_prime_powers_Ioc_le (by linarith only [hx4])
  -- Bound the two tiny errors (`2 * Z` and `2 * √(2x) * log(2x)`) by `20 * x * L ^ (-1.05)`:
  have hexp_sq : Real.exp (-(L / 2)) ≤ L ^ (-(4 : ℝ)) := by
    have h := hLsq L (((le_max_right L_Z L_sq).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL_ge))
    rw [Real.rpow_one] at h; convert h using 2; ring
  have hsqrt_x : Real.sqrt x ≤ x * L ^ (-(4 : ℝ)) := by
    have heq : Real.sqrt x = x * Real.exp (-(L / 2)) := by
      rw [← hx_exp, Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hexp_sq (by linarith only [hx4])
  have hZ_le : 2 * omega27Z L ≤ 2 * x * L ^ (-(1.05 : ℝ)) := by
    have hLZ_bd : 2 * L ^ (0.24 : ℝ) ≤ L := by
      have h := hLZ L (((le_max_left L_Z L_sq).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL_ge))
      rwa [Real.rpow_one] at h
    have hZ_sqrt : omega27Z L ≤ Real.sqrt x := by
      unfold omega27Z
      rw [← hx_exp, Real.sqrt_eq_rpow, ← Real.exp_mul]
      exact Real.exp_le_exp.mpr (by linarith only [hLZ_bd])
    have hp : L ^ (-(4 : ℝ)) ≤ L ^ (-(1.05 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h1 : omega27Z L ≤ x * L ^ (-(1.05 : ℝ)) :=
      hZ_sqrt.trans (hsqrt_x.trans (mul_le_mul_of_nonneg_left hp (by linarith only [hx4])))
    linarith only [h1]
  have hPP_le : 2 * Real.sqrt (2 * x) * Real.log (2 * x) ≤ 8 * x * L ^ (-(1.05 : ℝ)) := by
    have hrt2 : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg x)
    have hlog2x : Real.log (2 * x) ≤ 2 * L :=
      (Real.log_le_log (by linarith only [hx4]) (by linarith only [hN4x, hx4] : 2 * x ≤ (N : ℝ))).trans hlogN
    have hlog2x_nn : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith only [hx4])
    have hpow : L * L ^ (-(4 : ℝ)) ≤ L ^ (-(1.05 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc 2 * Real.sqrt (2 * x) * Real.log (2 * x)
        ≤ 2 * (2 * Real.sqrt x) * (2 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrt2 (by norm_num)) hlog2x hlog2x_nn (by positivity)
      _ = 8 * L * Real.sqrt x := by ring
      _ ≤ 8 * L * (x * L ^ (-(4 : ℝ))) := mul_le_mul_of_nonneg_left hsqrt_x (by linarith only [hL_pos])
      _ = 8 * x * (L * L ^ (-(4 : ℝ))) := by ring
      _ ≤ 8 * x * L ^ (-(1.05 : ℝ)) := mul_le_mul_of_nonneg_left hpow (by linarith only [hx4])
  have hT12_le : C_I * x * L ^ (-(2 : ℝ)) ≤ C_I * x * L ^ (-(1.05 : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
      (mul_nonneg hCI_nn (by linarith only [hx4]))
  have htri : |omega27ThetaN N x y L - omega27MN N x y L| ≤
      |omega27TN N x y L - omega27ThetaN N x y L| +
      |omega27TN N x y L - (omega27T1 N x y L - omega27T2 N x y L + omega27T3 N x y L)| +
      |(omega27T1 N x y L - omega27T2 N x y L) - omega27MN N x y L| +
      |omega27T3 N x y L| := by
    have h1 := abs_sub_le (omega27ThetaN N x y L) (omega27TN N x y L) (omega27MN N x y L)
    rw [abs_sub_comm (omega27ThetaN N x y L) (omega27TN N x y L)] at h1
    have h2 := abs_sub_le (omega27TN N x y L)
      (omega27T1 N x y L - omega27T2 N x y L + omega27T3 N x y L) (omega27MN N x y L)
    have h3 : |(omega27T1 N x y L - omega27T2 N x y L + omega27T3 N x y L) - omega27MN N x y L| ≤
        |(omega27T1 N x y L - omega27T2 N x y L) - omega27MN N x y L| + |omega27T3 N x y L| := by
      have heq : (omega27T1 N x y L - omega27T2 N x y L + omega27T3 N x y L) - omega27MN N x y L =
          ((omega27T1 N x y L - omega27T2 N x y L) - omega27MN N x y L) + omega27T3 N x y L := by ring
      rw [heq]; exact abs_add_le _ _
    linarith only [h1, h2, h3]
  have hCθ_eq : C_θ * x * L ^ (-(1.05 : ℝ)) =
      C_I * x * L ^ (-(1.05 : ℝ)) + C_II * x * L ^ (-(1.05 : ℝ)) + 20 * x * L ^ (-(1.05 : ℝ)) := by
    dsimp only [C_θ]; ring
  have h10_nn : 0 ≤ 10 * x * L ^ (-(1.05 : ℝ)) := by positivity
  linarith only [htri, hPP, hPP_le, hV, hZ_le, hT12, hT12_le, hT3, hCθ_eq, h10_nn]

/-- **Positive Lower Bound on the Main Term `M_N(x, 2x)` (`paper/main.tex` §6.3, line 1084):**
using `singularSeries (a * N) ≥ 1`, `log((N - u)/a) ≤ 2 L`, and `∑_{a ∈ A_N} 1/a = ∏ V_i^N ≥ (1/2)^26`:
`omega27MN N x (2 * x) L ≥ (1 / 2) ^ 27 * x / L`. -/
lemma omega27MN_lower_bound {N : ℕ} {x L : ℝ}
    (hL10000 : 10000 ≤ L) (hx4 : 4 ≤ x) (hN4x : (N : ℝ) = 4 * x) (hx_exp : Real.exp L = x)
    (hlogN : Real.log (N : ℝ) ≤ 2 * L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hband_mass : ∀ i : Fin 26, (1 : ℝ) / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1)
    (hexp_a_le : Real.exp (52 * L ^ (0.002 : ℝ)) ≤ Real.exp (L / 4)) :
    (1 / 2 : ℝ) ^ 27 * x / L ≤ omega27MN N x (2 * x) L := by
  have hL_pos : 0 < L := by linarith only [hL10000]
  have hL1 : 1 ≤ L := by linarith only [hL10000]
  have hterm : ∀ a ∈ omega27MarkSet N L,
      (a : ℝ)⁻¹ * (x / (2 * L)) ≤
      (singularSeries (a * N) / (a : ℝ)) * ∫ u in x..(2 * x), (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹ := by
    intro a ha
    have hprops := mem_omega27MarkSet_props hL1 hP_disj ha
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by have := hprops.2.2.1; omega)
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by have := hprops.2.2.1; omega)
    have ha_le : (a : ℝ) ≤ Real.exp (L / 4) :=
      (hprops.2.2.2.2.1.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) (by norm_num)))).trans hexp_a_le
    have harg_gt1 : ∀ u ∈ Set.Icc x (2 * x), 1 < ((N : ℝ) - u) / (a : ℝ) := by
      intro u hu
      rw [one_lt_div ha_pos]
      have h1 : Real.exp (L / 4) < Real.exp L := Real.exp_lt_exp.mpr (by linarith only [hL10000])
      linarith only [ha_le, h1, hx_exp, hN4x, hu.2, hx4]
    have hcont : ContinuousOn (fun u : ℝ => (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹) (Set.Icc x (2 * x)) := by
      refine ContinuousOn.inv₀ (ContinuousOn.log ?_ ?_) ?_
      · exact (continuousOn_const.sub continuousOn_id).div_const (a : ℝ)
      · intro u hu; exact ne_of_gt (lt_trans zero_lt_one (harg_gt1 u hu))
      · intro u hu; exact ne_of_gt (Real.log_pos (harg_gt1 u hu))
    have hint_ge : x / (2 * L) ≤ ∫ u in x..(2 * x), (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹ := by
      have hpt : ∀ u ∈ Set.Icc x (2 * x), (2 * L)⁻¹ ≤ (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹ := by
        intro u hu
        have hpos_log : 0 < Real.log (((N : ℝ) - u) / (a : ℝ)) := Real.log_pos (harg_gt1 u hu)
        have hle_N : ((N : ℝ) - u) / (a : ℝ) ≤ (N : ℝ) := by
          rw [div_le_iff₀ ha_pos]
          have hNu_le : (N : ℝ) - u ≤ (N : ℝ) := by linarith only [hu.1, hx4]
          exact hNu_le.trans (le_mul_of_one_le_right (by linarith only [hN4x, hx4]) ha1)
        have hlog_le : Real.log (((N : ℝ) - u) / (a : ℝ)) ≤ 2 * L :=
          (Real.log_le_log (lt_trans zero_lt_one (harg_gt1 u hu)) hle_N).trans hlogN
        exact (inv_le_inv₀ (by linarith only [hL_pos]) hpos_log).mpr hlog_le
      have hmono := intervalIntegral.integral_mono_on (by linarith only [hx4] : x ≤ 2 * x)
        (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable_of_Icc (by linarith only [hx4])) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      calc x / (2 * L) = (2 * x - x) * (2 * L)⁻¹ := by ring
        _ ≤ ∫ u in x..(2 * x), (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹ := hmono
    have hss : (1 : ℝ) ≤ singularSeries (a * N) := singularSeries_ge_one (a * N)
    have hcoeff : (a : ℝ)⁻¹ ≤ singularSeries (a * N) / (a : ℝ) := by
      rw [div_eq_mul_inv]; exact le_mul_of_one_le_left (inv_nonneg.mpr (le_of_lt ha_pos)) hss
    exact mul_le_mul hcoeff hint_ge (by positivity) (div_nonneg (by linarith only [hss]) (le_of_lt ha_pos))
  have hsum_inv_ge : (1 / 2 : ℝ) ^ 26 ≤ ∑ a ∈ omega27MarkSet N L, (a : ℝ)⁻¹ := by
    unfold omega27MarkSet
    rw [Finset.sum_image (fun f hf g hg h => prod_omega27Band_injOn hP_disj hf hg h)]
    have hrew : (∑ f ∈ Fintype.piFinset (fun i : Fin 26 => omega27Band N L i), ((∏ i : Fin 26, f i : ℕ) : ℝ)⁻¹) =
        ∏ i : Fin 26, omega27BandMass N L i := by
      unfold omega27BandMass
      rw [Finset.prod_univ_sum (t := fun i : Fin 26 => omega27Band N L i) (f := fun _ p => (p : ℝ)⁻¹)]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      push_cast; rw [← Finset.prod_inv_distrib]
    rw [hrew]
    calc (1 / 2 : ℝ) ^ 26 = ∏ _i : Fin 26, ((1 : ℝ) / 2) := by simp
      _ ≤ ∏ i : Fin 26, omega27BandMass N L i :=
          Finset.prod_le_prod (fun _ _ => by norm_num) (fun i _ => (hband_mass i).1)
  unfold omega27MN
  calc (1 / 2 : ℝ) ^ 27 * x / L
      = (1 / 2 : ℝ) ^ 26 * (x / (2 * L)) := by ring
    _ ≤ (∑ a ∈ omega27MarkSet N L, (a : ℝ)⁻¹) * (x / (2 * L)) :=
        mul_le_mul_of_nonneg_right hsum_inv_ge (by positivity)
    _ = ∑ a ∈ omega27MarkSet N L, (a : ℝ)⁻¹ * (x / (2 * L)) := Finset.sum_mul _ _ _
    _ ≤ ∑ a ∈ omega27MarkSet N L,
          (singularSeries (a * N) / (a : ℝ)) * ∫ u in x..(2 * x), (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹ :=
        Finset.sum_le_sum hterm

/-- **Quantitative Lower Bound on the Prime Count `P_N(N/4)` (`paper/main.tex` §6.3, line 1086):**
under `Omega27ClassicalInputs θ` (`1 / 2 ≤ θ < 1`), there exists `N₀ ≥ 8` such that for every
even `N ≥ N₀`, with `x = N / 4` and `L = Real.log x`:
`omega27PN N x L ≥ (1 / 2) ^ 29 * x / L ^ 2`. -/
theorem omega27_PN_lower_bound {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hIn : Omega27ClassicalInputs θ) :
    ∃ N₀ : ℕ, 8 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N → Even N →
        (1 / 2 : ℝ) ^ 29 * ((N : ℝ) / 4) / (Real.log ((N : ℝ) / 4)) ^ 2 ≤
          omega27PN N ((N : ℝ) / 4) (Real.log ((N : ℝ) / 4)) := by
  obtain ⟨C_θ, N_θ, hCθ_nn, _, hθ_approx⟩ := omega27_theta_approx hθ hθ1 hIn
  obtain ⟨L_band, _, hband⟩ := omega27Band_mertens_threshold 2 (by norm_num)
  obtain ⟨L_a, _, hLa⟩ := exists_const_mul_rpow_le_rpow 400 0.002 1 (by norm_num) (by norm_num)
  obtain ⟨L_main, _, hLmain⟩ :=
    exists_const_mul_rpow_le_rpow (2 ^ 28 * (C_θ + 1)) 0.01 0.05 (by positivity) (by norm_num)
  let L₀ : ℝ := max (max L_band L_a) (max L_main 10000)
  have hL₀_10000 : 10000 ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
  let N₀ : ℕ := max N_θ (max 8 (Nat.ceil (4 * Real.exp L₀)))
  refine ⟨N₀, (le_max_left 8 _).trans (le_max_right _ _), ?_⟩
  intro N hN hNeven
  set x : ℝ := (N : ℝ) / 4
  set L : ℝ := Real.log x
  have hx_ge : Real.exp L₀ ≤ x := by
    have h1 : 4 * Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 8 _).trans (le_max_right _ _)).trans hN)
    dsimp only [x]; linarith only [h1]
  have hL_ge : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hx_ge; rwa [Real.log_exp] at this
  have hL10000 : 10000 ≤ L := hL₀_10000.trans hL_ge
  have hL_pos : 0 < L := by linarith only [hL10000]
  have hL1 : 1 ≤ L := by linarith only [hL10000]
  have hx_exp : Real.exp L = x := Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hx_ge)
  have hx4 : 4 ≤ x := by linarith only [Real.add_one_le_exp L, hx_exp, hL10000]
  have hN4x : (N : ℝ) = 4 * x := by dsimp only [x]; ring
  have hlogN : Real.log (N : ℝ) ≤ 2 * L := by
    rw [hN4x, Real.log_mul (by norm_num) (by linarith only [hx4]), ← hx_exp, Real.log_exp]
    have hlog4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith only [hlog4, hL10000]
  obtain ⟨hP_disj, _, hband_mass, _⟩ := hband (by omega : 1 ≤ N)
    (((le_max_left L_band L_a).trans (le_max_left _ _)).trans hL_ge) hlogN
  have hLa_bd : 400 * L ^ (0.002 : ℝ) ≤ L := by
    have h := hLa L (((le_max_right L_band L_a).trans (le_max_left _ _)).trans hL_ge)
    rwa [Real.rpow_one] at h
  have hexp_a_le : Real.exp (52 * L ^ (0.002 : ℝ)) ≤ Real.exp (L / 4) :=
    Real.exp_le_exp.mpr (by linarith only [hLa_bd, Real.rpow_nonneg (le_of_lt hL_pos) (0.002 : ℝ)])
  have hMN := omega27MN_lower_bound hL10000 hx4 hN4x hx_exp hlogN hP_disj hband_mass hexp_a_le
  have hTh : |omega27ThetaN N x (2 * x) L - omega27MN N x (2 * x) L| ≤ C_θ * x * L ^ (-(1.05 : ℝ)) :=
    hθ_approx ((le_max_left _ _).trans hN) hNeven (by linarith only [hx4] : x < 2 * x) le_rfl
  have hErr_le : C_θ * x * L ^ (-(1.05 : ℝ)) ≤ (1 / 2 : ℝ) ^ 28 * x / L := by
    have hL001 : (1 : ℝ) ≤ L ^ (0.01 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have hLm := hLmain L (((le_max_left L_main 10000).trans (le_max_right _ _)).trans hL_ge)
    have hC_le : 2 ^ 28 * C_θ ≤ L ^ (0.05 : ℝ) := by
      have h1 : 2 ^ 28 * C_θ ≤ 2 ^ 28 * (C_θ + 1) * L ^ (0.01 : ℝ) := by
        have h2 : 2 ^ 28 * C_θ ≤ 2 ^ 28 * (C_θ + 1) := by linarith only [hCθ_nn]
        exact h2.trans (le_mul_of_one_le_right (by positivity) hL001)
      exact h1.trans hLm
    have hC_rpow : C_θ * L ^ (-(0.05 : ℝ)) ≤ (1 / 2 : ℝ) ^ 28 := by
      rw [Real.rpow_neg (le_of_lt hL_pos), ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
      have hring : ((1 / 2 : ℝ) ^ 28) * (2 ^ 28 : ℝ) = 1 := by norm_num
      nlinarith only [hC_le, hring]
    have hsplit : L ^ (-(1.05 : ℝ)) = L ^ (-(0.05 : ℝ)) * L⁻¹ := by
      conv_rhs => rw [← Real.rpow_neg_one L]
      rw [← Real.rpow_add hL_pos]; congr 1; norm_num
    rw [hsplit, div_eq_mul_inv]
    calc C_θ * x * (L ^ (-(0.05 : ℝ)) * L⁻¹)
        = (C_θ * L ^ (-(0.05 : ℝ))) * (x * L⁻¹) := by ring
      _ ≤ (1 / 2 : ℝ) ^ 28 * (x * L⁻¹) := mul_le_mul_of_nonneg_right hC_rpow (by positivity)
      _ = (1 / 2 : ℝ) ^ 28 * x * L⁻¹ := by ring
  have hTheta_ge : (1 / 2 : ℝ) ^ 28 * x / L ≤ omega27ThetaN N x (2 * x) L := by
    have h1 := (abs_le.mp hTh).1
    have hhalf : (1 / 2 : ℝ) ^ 27 * x / L - (1 / 2 : ℝ) ^ 28 * x / L = (1 / 2 : ℝ) ^ 28 * x / L := by ring
    linarith only [h1, hMN, hErr_le, hhalf]
  have hTheta_le : omega27ThetaN N x (2 * x) L ≤ (2 * L) * omega27PN N x L := by
    unfold omega27ThetaN omega27PN
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
    have hp_le : (p : ℝ) ≤ (N : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2).trans
        ((Nat.floor_le (by linarith only [hx4])).trans (by linarith only [hN4x, hx4]))
    have hlogp : Real.log (p : ℝ) ≤ 2 * L := (Real.log_le_log hp_pos hp_le).trans hlogN
    exact mul_le_mul_of_nonneg_right hlogp (omega27GN_nonneg_and_le_27 N L p).1
  have hdiv : (1 / 2 : ℝ) ^ 29 * x / L ^ 2 ≤ omega27PN N x L := by
    rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
    have h1 : (1 / 2 : ℝ) ^ 28 * x ≤ (2 * L) * omega27PN N x L * L := by
      have h2 := (div_le_iff₀ hL_pos).mp (hTheta_ge.trans hTheta_le)
      linarith only [h2]
    nlinarith only [h1]
  exact hdiv

/-- **Theorem 1.5 (`paper/main.tex` — Every sufficiently large even integer is `p + m` with `Ω(m) = 27`):**
assuming `1 / 2 ≤ θ < 1` and the bundled classical + `QRH(θ)` input package
`Omega27ClassicalInputs θ`, there exists `N₀ : ℕ` such that for every even integer `N ≥ N₀`,
there exists a prime `p` with `N / 4 < p ≤ N / 2` such that `N - p` is a product of exactly `27`
primes counted with multiplicity:
`ArithmeticFunction.cardFactors (N - p) = 27 ∧ (N - p).primeFactorsList.length = 27`. -/
theorem exists_prime_omega27_of_even {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hIn : Omega27ClassicalInputs θ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, Nat.Prime p ∧ N / 4 < p ∧ p ≤ N / 2 ∧
        ArithmeticFunction.cardFactors (N - p) = 27 ∧
        (N - p).primeFactorsList.length = 27 := by
  obtain ⟨N_P, _, hPN⟩ := omega27_PN_lower_bound hθ hθ1 hIn
  obtain ⟨L_band, _, hband⟩ := omega27Band_mertens_threshold 2 (by norm_num)
  obtain ⟨L_a, _, hLa⟩ := exists_const_mul_rpow_le_rpow 400 0.002 1 (by norm_num) (by norm_num)
  let L₀ : ℝ := max (max L_band L_a) 10000
  have hL₀_10000 : 10000 ≤ L₀ := le_max_right _ _
  let N₀ : ℕ := max N_P (max 8 (Nat.ceil (4 * Real.exp L₀)))
  refine ⟨N₀, ?_⟩
  intro N hN hNeven
  set x : ℝ := (N : ℝ) / 4
  set L : ℝ := Real.log x
  have hx_ge : Real.exp L₀ ≤ x := by
    have h1 : 4 * Real.exp L₀ ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right 8 _).trans (le_max_right _ _)).trans hN)
    dsimp only [x]; linarith only [h1]
  have hL_ge : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hx_ge; rwa [Real.log_exp] at this
  have hL10000 : 10000 ≤ L := hL₀_10000.trans hL_ge
  have hL_pos : 0 < L := by linarith only [hL10000]
  have hL1 : 1 ≤ L := by linarith only [hL10000]
  have hx_exp : Real.exp L = x := Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hx_ge)
  have hx4 : 4 ≤ x := by linarith only [Real.add_one_le_exp L, hx_exp, hL10000]
  have hN4x : (N : ℝ) = 4 * x := by dsimp only [x]; ring
  have hlogN : Real.log (N : ℝ) ≤ 2 * L := by
    rw [hN4x, Real.log_mul (by norm_num) (by linarith only [hx4]), ← hx_exp, Real.log_exp]
    have hlog4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith only [hlog4, hL10000]
  obtain ⟨hP_disj, _, _, _⟩ := hband (by omega : 1 ≤ N)
    ((le_max_left L_band L_a).trans ((le_max_left _ _).trans hL_ge)) hlogN
  have hLa_bd : 400 * L ^ (0.002 : ℝ) ≤ L := by
    have h := hLa L ((le_max_right L_band L_a).trans ((le_max_left _ _).trans hL_ge))
    rwa [Real.rpow_one] at h
  have hN_large : Real.exp (54 * L ^ (0.002 : ℝ)) < (N : ℝ) / 3 := by
    have h1 : Real.exp (54 * L ^ (0.002 : ℝ)) < Real.exp L :=
      Real.exp_lt_exp.mpr (by linarith only [hLa_bd, Real.rpow_nonneg (le_of_lt hL_pos) (0.002 : ℝ), hL10000])
    linarith only [h1, hx_exp, hN4x, hx4]
  have hPN_pos : 0 < omega27PN N x L := by
    have h1 := hPN ((le_max_left _ _).trans hN) hNeven
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ 29 * x / L ^ 2 := by positivity
    exact lt_of_lt_of_le h2 h1
  -- Since `omega27PN N x L > 0`, some prime `p ∈ Ioc ⌊x⌋ ⌊2 x⌋` has `omega27GN N L p ≠ 0`!
  have hex : ∃ p ∈ (Finset.Ioc (Nat.floor x) (Nat.floor (2 * x))).filter Nat.Prime,
      omega27GN N L p ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : omega27PN N x L = 0 := Finset.sum_eq_zero hall
    linarith only [hPN_pos, hzero]
  rcases hex with ⟨p, hp_mem, hp_ne⟩
  rcases Finset.mem_filter.mp hp_mem with ⟨hp_Ioc, hp_pr⟩
  rcases Finset.mem_Ioc.mp hp_Ioc with ⟨hp_lo, hp_hi⟩
  have hfl_x : Nat.floor x = N / 4 := by
    dsimp only [x]
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · have h1 : (N / 4 : ℕ) * 4 ≤ N := Nat.div_mul_le_self N 4
      have h1r : ((N / 4 : ℕ) : ℝ) * 4 ≤ (N : ℝ) := by exact_mod_cast h1
      linarith only [h1r]
    · have h1 : N < (N / 4 + 1) * 4 := by omega
      have h1r : (N : ℝ) < (((N / 4 : ℕ) : ℝ) + 1) * 4 := by exact_mod_cast h1
      linarith only [h1r]
  have hfl_2x : Nat.floor (2 * x) = N / 2 := by
    have h2x : 2 * x = (N : ℝ) / 2 := by dsimp only [x]; ring
    rw [h2x, Nat.floor_eq_iff (by positivity)]
    constructor
    · have h1 : (N / 2 : ℕ) * 2 ≤ N := Nat.div_mul_le_self N 2
      have h1r : ((N / 2 : ℕ) : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast h1
      linarith only [h1r]
    · have h1 : N < (N / 2 + 1) * 2 := by omega
      have h1r : (N : ℝ) < (((N / 2 : ℕ) : ℝ) + 1) * 2 := by exact_mod_cast h1
      linarith only [h1r]
  rw [hfl_x] at hp_lo
  rw [hfl_2x] at hp_hi
  have h3p : 3 * p ≤ 2 * N := by omega
  have hGN := omega27GN_zero_or_one_and_cardFactors hL1 hP_disj hN_large h3p
  have hp_one : omega27GN N L p = 1 := hGN.1.resolve_left hp_ne
  obtain ⟨_, _, _, _, _, hcard, hlen⟩ := hGN.2.2 hp_one
  exact ⟨p, hp_pr, hp_lo, hp_hi, hcard, hlen⟩

/-- **Corollary 1 (Vinogradov–Korobov + Bombieri–Vinogradov + `QRH(θ)`):**
Theorem 1.5 stated directly from its four classical / conditional source packages. -/
theorem exists_prime_omega27_of_VK_BV_QRH {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hQRH : QRH θ) (hBridge : QRHToPrimeSumBridge θ)
    (hVK : VinogradovKorobovMobius) (hBV : BombieriVinogradovInput) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, Nat.Prime p ∧ N / 4 < p ∧ p ≤ N / 2 ∧
        ArithmeticFunction.cardFactors (N - p) = 27 ∧
        (N - p).primeFactorsList.length = 27 :=
  exists_prime_omega27_of_even hθ hθ1 (Omega27ClassicalInputs.ofVKAndBV hQRH hBridge hVK hBV)

/-- **Corollary 2 (Vinogradov–Korobov + GRH + EHP2022 Progression Bound):**
Theorem 1.5 under GRH (`θ = 1/2`), where `GRHPrimeProgressionInput` replaces Bombieri–Vinogradov
(`paper/main.tex` lines 1033–1035). -/
theorem exists_prime_omega27_of_VK_GRH
    (hGRH : QRH (1 / 2)) (hBridge : QRHToPrimeSumBridge (1 / 2))
    (hVK : VinogradovKorobovMobius) (hProg : GRHPrimeProgressionInput) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, Nat.Prime p ∧ N / 4 < p ∧ p ≤ N / 2 ∧
        ArithmeticFunction.cardFactors (N - p) = 27 ∧
        (N - p).primeFactorsList.length = 27 :=
  exists_prime_omega27_of_even le_rfl (by norm_num) (Omega27ClassicalInputs.ofVKAndGRH hGRH hBridge hVK hProg)

end MainTheoremOmega27

end

end ConcreteOmega27Theorem

#print axioms ConcreteOmega27Theorem.trapCutoff_fourier_inversion
#print axioms ConcreteOmega27Theorem.omega27GN_nonneg_and_le_27
#print axioms ConcreteOmega27Theorem.omega27_typeII_estimate
#print axioms ConcreteOmega27Theorem.omega27_theta_approx
#print axioms ConcreteOmega27Theorem.omega27_PN_lower_bound
#print axioms ConcreteOmega27Theorem.exists_prime_omega27_of_even
#print axioms ConcreteOmega27Theorem.exists_prime_omega27_of_VK_BV_QRH
#print axioms ConcreteOmega27Theorem.exists_prime_omega27_of_VK_GRH
