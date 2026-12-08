import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import ConcreteOmega27MinorArc

/-!
# Section 2 (`RE2`) Part 1: Fourier-Square Parseval Modulo `kN` and Band Extraction (Lemmas 2.1 & 2.3)

This module proves the **unconditional** analytic and harmonic-analysis backbone of Section 2 (`RE2`)
of `paper/main.tex` for the manuscript's exact major-arc bilinear form
`ConcreteOmega27MinorArc.Q_Y_maj` at the conservative `K = 26`, `A₀ = 7` datum:

1. **Exact definitions** matching `paper/main.tex` §2:
   - `InMobiusCoeffClass N M Z B_Mel L α`: twisted rough Möbius sequences
     `α_m = μ(m) R_Z(m) 1_{(m, N)=1} 1_{(M₁, M₂]}(m) m^{iv}` with `(M₁, M₂] ⊆ (M, 2M]` and `|v| ≤ L^{2 B_Mel}`.
   - Character sums `re2SA`, `re2Sseq`, dyadic prime sums `re2DyadicPrimeSum` (`P_s`), and
     exceptional character sets `re2ExceptionalChars` (`E_χ(P, u)`).
   - Elementary totient ratio bound `(q : ℝ) / q.totient ≤ 2 * log q + 1`.
2. **`C²` compactly supported Fourier inversion & exact Mellin-separation kernels:**
   - `fourier_C2_compact_bounds`: two integrations by parts on `[a, b]` give `L¹` and `1/T` tail bounds
     plus exact Fourier inversion via `Continuous.fourierInv_fourier_eq`.
   - `mellin_sep_exp_phase`: separates `eC (Λ * W)` for `W ∈ [1, 16]` with polynomial `O((1 + |Λ|)²)` cost.
   - `mellin_sep_psi0`: proves `concretePsi0` is `C²` supported in `[1, 4]` and separates
     `y * concretePsi0 y * eC (-Λ * y)` with polynomial `O((1 + |Λ|)²)` cost.
3. **Exact combined additive-to-multiplicative Parseval modulo `kN`** (`combined_parseval_mod_kN`),
   valid without assuming `(k, N) = 1`, cancelling `φ(k)` identically.
4. **Lemma 2.1 (`re2_lemma21_parseval`):** unconditional master bound on `‖Q_Y_maj N M N₂ Y L α β‖`
   in terms of the `ψ mod kN` character-sum mean value plus the `|ξ| > T_ξ` and `|t| > T_M` tails.
5. **Lemma 2.3 (`re2_lemma23_band_mellin`, `re2_lemma23_region1`, `re2_lemma23_region2_count`):**
   band factorization `a = p_{25} * a'`, dyadic decomposition of `P_{25}^N`, Region 1 orthogonality
   bound, and Region 2 `2r`-th moment exceptional character count
   `log(1 + #E_χ(P, u)) ≪ L^{1 - a_{26}} log L + L^{a_{26}}`.
-/

namespace ConcreteOmega27RE2Parseval

open scoped Real ComplexConjugate FourierTransform
open Classical
open MeasureTheory
open ConcreteOmega27AnalyticIngredients
open ConcreteOmega27MinorArc
open Goldbach.ReturnMomentOperatorBounds

noncomputable section

/-! ## Section 1: Exact §2 Definitions, `cpow` Helpers, and Elementary Totient Bound -/

section Definitions

/-- Exact manuscript twisted rough Möbius coefficient class `𝒞_N^μ(M; B_Mel, Z)`
(`paper/main.tex` line 129 & line 248):
`α_m = μ(m) R_Z(m) 1_{(m, N) = 1} 1_{(M₁, M₂]}(m) m^{iv}` with `M ≤ M₁ ≤ M₂ ≤ 2 M`
and `|v| ≤ L^(2 * B_Mel)`. -/
def InMobiusCoeffClass (N : ℕ) (M Z B_Mel L : ℝ) (α : ℕ → ℂ) : Prop :=
  ∃ M₁ M₂ v : ℝ,
    M ≤ M₁ ∧ M₁ ≤ M₂ ∧ M₂ ≤ 2 * M ∧ |v| ≤ L ^ (2 * B_Mel) ∧
    ∀ m : ℕ,
      α m =
        if M₁ < (m : ℝ) ∧ (m : ℝ) ≤ M₂ ∧ IsZRough Z m ∧ Nat.Coprime m N then
          ((ArithmeticFunction.moebius m : ℤ) : ℂ) * ((m : ℂ) ^ (Complex.I * (v : ℂ)))
        else 0

/-- Complex power `x^(i t)` for positive real `x` as `exp((t * log x) * I)`. -/
lemma cpow_I_mul_of_pos {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ((x : ℂ) ^ (Complex.I * (t : ℂ))) =
      Complex.exp (((t * Real.log x : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hx)),
      ← Complex.ofReal_log (le_of_lt hx)]
  congr 1
  push_cast
  ring

lemma norm_cpow_I_mul_of_pos {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖((x : ℂ) ^ (Complex.I * (t : ℂ)))‖ = 1 := by
  rw [cpow_I_mul_of_pos hx t, Complex.norm_exp_ofReal_mul_I]

lemma norm_cpow_I_mul_nat {m : ℕ} (hm : 0 < m) (t : ℝ) :
    ‖((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ = 1 := by
  have h := norm_cpow_I_mul_of_pos (Nat.cast_pos.mpr hm) t
  simpa only [Complex.ofReal_natCast] using h

lemma re2_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h

lemma re2_sum_divisor_sq_le {X : ℕ} (hX : 1 ≤ X) :
    (∑ w ∈ Finset.Icc 1 X, (w.divisors.card : ℝ) ^ 2) ≤
      128 * (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ 3 := by
  have h1 := sum_divisor_sq_le hX
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog3 : 1 < Real.log (3 : ℝ) := by
    have h := Real.exp_one_lt_d9
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hlogX2 : 1 ≤ Real.log ((X : ℝ) + 2) :=
    le_of_lt (lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (by linarith)))
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log ((X : ℝ) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsum_le : 1 + Real.log (X : ℝ) ≤ 2 * Real.log ((X : ℝ) + 2) := by linarith
  have hcube : (1 + Real.log (X : ℝ)) ^ 3 ≤ (2 * Real.log ((X : ℝ) + 2)) ^ 3 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hX1]) hsum_le 3
  calc
    (∑ w ∈ Finset.Icc 1 X, (w.divisors.card : ℝ) ^ 2)
        ≤ 8 * (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := h1
    _ ≤ 8 * (X : ℝ) * (2 * Real.log ((X : ℝ) + 2)) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
    _ = 64 * (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ 3 := by ring
    _ ≤ 128 * (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ 3 := by
          have hnn : 0 ≤ (X : ℝ) * (Real.log ((X : ℝ) + 2)) ^ 3 := by positivity
          linarith

lemma cpow_I_mul_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    (((x * y : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))) =
      ((x : ℂ) ^ (Complex.I * (t : ℂ))) * ((y : ℂ) ^ (Complex.I * (t : ℂ))) := by
  rw [cpow_I_mul_of_pos (mul_pos hx hy) t, cpow_I_mul_of_pos hx t, cpow_I_mul_of_pos hy t,
      ← Complex.exp_add, Real.log_mul (ne_of_gt hx) (ne_of_gt hy)]
  congr 1
  push_cast
  ring

lemma cpow_I_mul_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    (((x / y : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))) =
      ((x : ℂ) ^ (Complex.I * (t : ℂ))) * ((y : ℂ) ^ (Complex.I * ((-t : ℝ) : ℂ))) := by
  rw [cpow_I_mul_of_pos (div_pos hx hy) t, cpow_I_mul_of_pos hx t, cpow_I_mul_of_pos hy (-t),
      ← Complex.exp_add, Real.log_div (ne_of_gt hx) (ne_of_gt hy)]
  congr 1
  push_cast
  ring

lemma cpow_I_mul_add {x : ℝ} (hx : 0 < x) (t₁ t₂ : ℝ) :
    ((x : ℂ) ^ (Complex.I * ((t₁ + t₂ : ℝ) : ℂ))) =
      ((x : ℂ) ^ (Complex.I * (t₁ : ℂ))) * ((x : ℂ) ^ (Complex.I * (t₂ : ℂ))) := by
  rw [cpow_I_mul_of_pos hx (t₁ + t₂), cpow_I_mul_of_pos hx t₁, cpow_I_mul_of_pos hx t₂,
      ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma cpow_I_mul_natCast_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (((a * b : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))) =
      ((a : ℂ) ^ (Complex.I * (t : ℂ))) * ((b : ℂ) ^ (Complex.I * (t : ℂ))) := by
  have ha' : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have h := cpow_I_mul_mul ha' hb' t
  simpa only [Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast] using h

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : (2 * ↑π * Complex.I * ↑x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma star_eC (x : ℝ) : star (eC x) = eC (-x) := by
  unfold eC
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_sub (x y : ℝ) : eC (x - y) = eC x * star (eC y) := by
  rw [star_eC, ← eC_add, sub_eq_add_neg]

lemma eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  have h : (2 * ↑π * Complex.I * ((n : ℝ) : ℂ) : ℂ) = (n : ℂ) * (2 * ↑π * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- Every sequence in `InMobiusCoeffClass N M Z B_Mel L` belongs to `InCoeffClass N M Z 1`
when `0 ≤ M`. -/
lemma InMobiusCoeffClass.toInCoeffClass {N : ℕ} {M Z B_Mel L : ℝ} {α : ℕ → ℂ}
    (hM : 0 ≤ M) (hα : InMobiusCoeffClass N M Z B_Mel L α) :
    InCoeffClass N M Z 1 α := by
  rcases hα with ⟨M₁, M₂, v, hMM₁, hM₁M₂, hM₂M, _, hαeq⟩
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [hαeq m] at hm
    split_ifs at hm with hcond
    · exact ⟨lt_of_le_of_lt hMM₁ hcond.1, hcond.2.1.trans hM₂M, hcond.2.2.1, hcond.2.2.2⟩
    · exact absurd rfl hm
  · intro m
    rw [hαeq m]
    split_ifs with hcond
    · have hm_pos : 0 < m := by
        have : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (hM.trans hMM₁) hcond.1
        exact_mod_cast this
      rw [norm_mul, norm_cpow_I_mul_nat hm_pos v, mul_one, Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
    · simp

/-- Elementary upper bound on the totient ratio `(q : ℝ) / q.totient ≤ 2 * log q + 1` for all `q ≥ 1`.
Proof: ordering the `r = ω(q)` distinct prime factors `p₁ < ... < p_r`, we have `p_i ≥ i + 2`,
so `∏ p_i/(p_i-1) ≤ ∏ (i+2)/(i+1) = r + 1 ≤ 2 * log q + 1`. -/
theorem nat_div_totient_le_two_log_add_one {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (q.totient : ℝ) ≤ 2 * Real.log (q : ℝ) + 1 := by
  have hq0 : q ≠ 0 := by omega
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hEul_Q : (q.totient : ℚ) = (q : ℚ) * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors q
  have hEul_R : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) hEul_Q
    simpa [Rat.cast_prod] using h
  -- Rewrite `(q : ℝ) / q.totient = ∏ p ∈ q.primeFactors, (p / (p - 1))`.
  have hratio : (q : ℝ) / (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hprod_pos : (0 : ℝ) < ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
      refine Finset.prod_pos (fun p hp => ?_)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hinv : (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ =
        ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp0, hp1]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
    rw [hEul_R, div_mul_eq_div_div, div_self hq_ne, one_div, hinv]
  -- Sort `q.primeFactors` in strictly increasing order via `Finset.orderEmbOfFin`.
  set r : ℕ := q.primeFactors.card
  let e : Fin r ↪o ℕ := q.primeFactors.orderEmbOfFin rfl
  have he_ge : ∀ i : Fin r, i.1 + 2 ≤ e i := by
    intro i
    have hr_pos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) i.2
    have h0 : 2 ≤ e ⟨0, hr_pos⟩ := by
      have hm : e ⟨0, hr_pos⟩ ∈ q.primeFactors := Finset.orderEmbOfFin_mem _ rfl _
      exact (Nat.prime_of_mem_primeFactors hm).two_le
    -- By induction on `i.1`, `e ⟨k, hk⟩ ≥ k + 2`.
    suffices ∀ k (hk : k < r), k + 2 ≤ e ⟨k, hk⟩ from this i.1 i.2
    intro k
    induction k with
    | zero => intro hk; exact h0
    | succ k ih =>
      intro hk
      have hlt : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ :=
        e.strictMono (show (⟨k, by omega⟩ : Fin r) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      have hprev := ih (by omega)
      omega
  have hprod_eq : (∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) =
      ∏ i : Fin r, ((e i : ℝ) / ((e i : ℝ) - 1)) := by
    have himg : Finset.univ.map e.toEmbedding = q.primeFactors :=
      Finset.map_orderEmbOfFin_univ q.primeFactors rfl
    rw [← himg, Finset.prod_map]
    rfl
  have hterm_le : ∀ i : Fin r,
      ((e i : ℝ) / ((e i : ℝ) - 1)) ≤ (((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) := by
    intro i
    have h1 : ((i.1 + 2 : ℕ) : ℝ) ≤ (e i : ℝ) := by exact_mod_cast he_ge i
    have hi1_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
    have he1_pos : (0 : ℝ) < (e i : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((i.1 + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ i.1 + 2 by omega)
      linarith
    rw [div_le_div_iff₀ he1_pos hi1_pos]
    push_cast at h1 ⊢
    nlinarith
  have htele : ∏ i : Fin r, (((i.1 + 2 : ℕ) : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) = (r : ℝ) + 1 := by
    rw [Fin.prod_univ_eq_prod_range (fun k => (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) r]
    induction r with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast at hm1 ⊢
      field_simp [hm1]
      ring
  have hprod_le : (∏ i : Fin r, ((e i : ℝ) / ((e i : ℝ) - 1))) ≤ (r : ℝ) + 1 := by
    rw [← htele]
    refine Finset.prod_le_prod (fun i _ => ?_) (fun i _ => hterm_le i)
    have h2 : (2 : ℝ) ≤ (e i : ℝ) := by
      have : 2 ≤ e i := (show 2 ≤ i.1 + 2 by omega).trans (he_ge i)
      exact_mod_cast this
    exact div_nonneg (by linarith) (by linarith)
  have hcard_le : (r : ℝ) ≤ 2 * Real.log (q : ℝ) := primeFactors_card_le_two_log hq
  rw [hratio, hprod_eq]
  linarith

/-- Character sum over the 26-band mark set `A_N` (`paper/main.tex` line 253):
`S_A(ψ, χ; β, t) = ∑_{a ∈ A_N} ψ₀(a/Y) e(-a N β) χ(a) ψ(a) a^{i t}`. -/
def re2SA (N : ℕ) (L Y : ℝ) (k : ℕ)
    (ψ : DirichletCharacter ℂ (k * N)) (χ : DirichletCharacter ℂ k) (β t : ℝ) : ℂ :=
  ∑ a ∈ omega27MarkSet N L,
    ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
      eC (-((a : ℝ) * (N : ℝ) * β)) *
      χ (a : ZMod k) * ψ (a : ZMod (k * N)) *
      ((a : ℂ) ^ (Complex.I * (t : ℂ)))

/-- Character sum of a sequence `α` supported in `[1, ⌊2 M⌋]` (`paper/main.tex` line 254–255):
`S_seq(M, α; ψ, t) = ∑_{1 ≤ m ≤ ⌊2 M⌋} α(m) ψ(m) m^{i t}`. -/
def re2Sseq (M : ℝ) (α : ℕ → ℂ) (q : ℕ) (ψ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
    α m * ψ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))

/-- Dyadic prime sum `P_s(ψ̃; P, u)` over the top band `P_{25}^N ∩ [P, 2 P)` (`paper/main.tex` line 315). -/
def re2DyadicPrimeSum (N : ℕ) (L : ℝ) (q : ℕ) (ψt : DirichletCharacter ℂ q) (P u : ℝ) : ℂ :=
  ∑ p ∈ (omega27Band N L ⟨25, by omega⟩).filter (fun (p : ℕ) => P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P),
    ψt (p : ZMod q) * ((p : ℂ) ^ (Complex.I * (u : ℂ))) / (p : ℂ)

/-- Exceptional character set `E_χ(P, u)` modulo `k * N` (`paper/main.tex` line 317). -/
def re2ExceptionalChars (N : ℕ) (L : ℝ) (k : ℕ)
    (χ : DirichletCharacter ℂ k) (P u A_s : ℝ) : Finset (DirichletCharacter ℂ (k * N)) :=
  Finset.univ.filter (fun ψ =>
    L ^ (-A_s) < ‖re2DyadicPrimeSum N L (k * N)
      (ψ * DirichletCharacter.changeLevel (Nat.dvd_mul_right k N) χ) P u‖)

end Definitions

/-! ## Section 2: `C²` Compactly Supported Fourier Inversion and Exact Mellin Separation -/

section SmoothMellinSeparation

/-- General `C²` compactly supported Fourier decay and exact Fourier inversion lemma. -/
lemma fourier_C2_compact_bounds {a b M₀ M₂ : ℝ} (hab : a < b) (_hM₀ : 0 ≤ M₀) (hM₂ : 0 ≤ M₂)
    {F F' F'' : ℝ → ℂ}
    (hF' : ∀ x : ℝ, HasDerivAt F (F' x) x)
    (hF'' : ∀ x : ℝ, HasDerivAt F' (F'' x) x)
    (hF''_cont : Continuous F'')
    (hsupp : ∀ x : ℝ, x ∉ Set.Icc a b → F x = 0)
    (hbd₀ : ∀ x ∈ Set.Icc a b, ‖F x‖ ≤ M₀)
    (hbd₂ : ∀ x ∈ Set.Icc a b, ‖F'' x‖ ≤ M₂) :
    Integrable F volume ∧
    Integrable (𝓕 F) volume ∧
    (∀ t : ℝ, ‖𝓕 F t‖ ≤ (b - a) * M₀) ∧
    (∀ t : ℝ, t ≠ 0 → ‖𝓕 F t‖ ≤ (b - a) * M₂ / ((2 * π) ^ 2 * t ^ 2)) ∧
    (∀ u : ℝ, F u = ∫ t : ℝ, (𝓕 F t) * eC (t * u)) ∧
    (∫ t : ℝ, ‖𝓕 F t‖ ≤ 2 * (b - a) * M₀ + (b - a) * M₂ / (2 * π ^ 2)) ∧
    (∀ T : ℝ, 0 < T →
      ∫ t in {t : ℝ | T < |t|}, ‖𝓕 F t‖ ≤ (b - a) * M₂ / (2 * π ^ 2 * T)) := by
  have hF'_cont : Continuous F' := continuous_iff_continuousAt.mpr (fun x => (hF'' x).continuousAt)
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF' x).continuousAt)
  -- `F` and `F'` vanish at `a` and `b` because `F = 0` outside `[a, b]`.
  have hFa : F a = 0 := by
    have hlim : Filter.Tendsto F (nhdsWithin a (Set.Iio a)) (nhds (F a)) :=
      hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Filter.Tendsto F (nhdsWithin a (Set.Iio a)) (nhds (0 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hsupp x (fun h => not_lt_of_ge h.1 hx)).symm
    exact tendsto_nhds_unique hlim h0
  have hFb : F b = 0 := by
    have hlim : Filter.Tendsto F (nhdsWithin b (Set.Ioi b)) (nhds (F b)) :=
      hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Filter.Tendsto F (nhdsWithin b (Set.Ioi b)) (nhds (0 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hsupp x (fun h => not_lt_of_ge h.2 hx)).symm
    exact tendsto_nhds_unique hlim h0
  have hF'_supp : ∀ x : ℝ, x < a ∨ b < x → F' x = 0 := by
    intro x hx
    have hzero : ∀ᶠ y in nhds x, F y = 0 := by
      rcases hx with hlt | hgt
      · filter_upwards [Iio_mem_nhds hlt] with y hy
        exact hsupp y (fun h => not_lt_of_ge h.1 hy)
      · filter_upwards [Ioi_mem_nhds hgt] with y hy
        exact hsupp y (fun h => not_lt_of_ge h.2 hy)
    have h0 : HasDerivAt F (0 : ℂ) x :=
      (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq (by filter_upwards [hzero] with y hy; exact hy)
    exact (hF' x).unique h0
  have hF'a : F' a = 0 := by
    have hlim : Filter.Tendsto F' (nhdsWithin a (Set.Iio a)) (nhds (F' a)) :=
      hF'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Filter.Tendsto F' (nhdsWithin a (Set.Iio a)) (nhds (0 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hF'_supp x (Or.inl hx)).symm
    exact tendsto_nhds_unique hlim h0
  have hF'b : F' b = 0 := by
    have hlim : Filter.Tendsto F' (nhdsWithin b (Set.Ioi b)) (nhds (F' b)) :=
      hF'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0 : Filter.Tendsto F' (nhdsWithin b (Set.Ioi b)) (nhds (0 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hF'_supp x (Or.inr hx)).symm
    exact tendsto_nhds_unique hlim h0
  have hF_int : Integrable F volume := by
    have hcs : HasCompactSupport F := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun x hx => by by_contra hn; exact hx (hsupp x hn))
    exact hF_cont.integrable_of_hasCompactSupport hcs
  -- Express `𝓕 F t` as the interval integral `∫ x in a..b, F x * eC (-t * x)`.
  have hFhat_eq : ∀ t : ℝ, 𝓕 F t = ∫ x in a..b, F x * eC (-(t * x)) := by
    intro t
    rw [Real.fourier_eq]
    have hrew : (fun x : ℝ => Real.fourierChar (-inner ℝ x t) • F x) =
        (Set.Icc a b).indicator (fun x : ℝ => F x * eC (-(t * x))) := by
      funext x
      by_cases hx : x ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hx, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
        congr 1
        unfold eC
        congr 1
        have hinner : inner ℝ x t = t * x := rfl
        rw [hinner]
        push_cast; ring
      · rw [Set.indicator_of_notMem hx, hsupp x hx, smul_zero]
    rw [hrew, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hab)]
  -- Bound 1: `‖𝓕 F t‖ ≤ (b - a) * M₀`.
  have hhat_bd₀ : ∀ t : ℝ, ‖𝓕 F t‖ ≤ (b - a) * M₀ := by
    intro t
    rw [hFhat_eq t]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := M₀) (f := fun x => F x * eC (-(t * x))) (fun x hx => by
        rw [Set.uIoc_of_le (le_of_lt hab)] at hx
        rw [norm_mul, norm_eC, mul_one]
        exact hbd₀ x ⟨le_of_lt hx.1, hx.2⟩)
    rwa [abs_of_pos (sub_pos.mpr hab), mul_comm] at hle
  -- Bound 2: Two integrations by parts give `‖𝓕 F t‖ ≤ (b - a) * M₂ / ((2 π)² t²)`.
  have hhat_bd₂ : ∀ t : ℝ, t ≠ 0 → ‖𝓕 F t‖ ≤ (b - a) * M₂ / ((2 * π) ^ 2 * t ^ 2) := by
    intro t ht
    let c : ℂ := -(2 * ↑π * Complex.I * (t : ℂ))
    have hc : c ≠ 0 := by
      dsimp only [c]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr ht))
    have heC_eq : ∀ x : ℝ, eC (-(t * x)) = Complex.exp (c * (x : ℂ)) := by
      intro x; unfold eC; dsimp only [c]; congr 1; push_cast; ring
    have hexp_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (c * (y : ℂ)) / c)
        (Complex.exp (c * (x : ℂ))) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hexp_cont : Continuous (fun y : ℝ => Complex.exp (c * (y : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hibp1 : ∫ x in a..b, F x * Complex.exp (c * (x : ℂ)) =
        -(∫ x in a..b, F' x * (Complex.exp (c * (x : ℂ)) / c)) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := F) (u' := F')
        (v := fun y => Complex.exp (c * (y : ℂ)) / c)
        (v' := fun y => Complex.exp (c * (y : ℂ)))
        (fun x _ => hF' x) (fun x _ => hexp_deriv x)
        (hF'_cont.intervalIntegrable a b) (hexp_cont.intervalIntegrable a b)
      rw [hFa, hFb, zero_mul, zero_mul, sub_self, zero_sub] at h
      exact h
    have hibp2 : ∫ x in a..b, F' x * Complex.exp (c * (x : ℂ)) =
        -(∫ x in a..b, F'' x * (Complex.exp (c * (x : ℂ)) / c)) := by
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := F') (u' := F'')
        (v := fun y => Complex.exp (c * (y : ℂ)) / c)
        (v' := fun y => Complex.exp (c * (y : ℂ)))
        (fun x _ => hF'' x) (fun x _ => hexp_deriv x)
        (hF''_cont.intervalIntegrable a b) (hexp_cont.intervalIntegrable a b)
      rw [hF'a, hF'b, zero_mul, zero_mul, sub_self, zero_sub] at h
      exact h
    have hFhat_ibp : 𝓕 F t = (∫ x in a..b, F'' x * eC (-(t * x))) / c ^ 2 := by
      rw [hFhat_eq t]
      simp_rw [heC_eq]
      rw [hibp1]
      have hpull1 : ∫ x in a..b, F' x * (Complex.exp (c * (x : ℂ)) / c) =
          (∫ x in a..b, F' x * Complex.exp (c * (x : ℂ))) / c := by
        rw [show (fun x => F' x * (Complex.exp (c * (x : ℂ)) / c)) =
              fun x => (F' x * Complex.exp (c * (x : ℂ))) * c⁻¹ from funext (fun x => by rw [div_eq_mul_inv, mul_assoc]),
            intervalIntegral.integral_of_le (le_of_lt hab),
            intervalIntegral.integral_of_le (le_of_lt hab)]
        exact (MeasureTheory.integral_mul_const c⁻¹ (fun x => F' x * Complex.exp (c * (x : ℂ)))).trans (div_eq_mul_inv _ _).symm
      rw [hpull1, hibp2]
      have hpull2 : ∫ x in a..b, F'' x * (Complex.exp (c * (x : ℂ)) / c) =
          (∫ x in a..b, F'' x * Complex.exp (c * (x : ℂ))) / c := by
        rw [show (fun x => F'' x * (Complex.exp (c * (x : ℂ)) / c)) =
              fun x => (F'' x * Complex.exp (c * (x : ℂ))) * c⁻¹ from funext (fun x => by rw [div_eq_mul_inv, mul_assoc]),
            intervalIntegral.integral_of_le (le_of_lt hab),
            intervalIntegral.integral_of_le (le_of_lt hab)]
        exact (MeasureTheory.integral_mul_const c⁻¹ (fun x => F'' x * Complex.exp (c * (x : ℂ)))).trans (div_eq_mul_inv _ _).symm
      rw [hpull2]
      field_simp [hc]
    rw [hFhat_ibp, norm_div, norm_pow]
    have hnc : ‖c‖ = 2 * π * |t| := by
      dsimp only [c]
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (le_of_lt Real.pi_pos), Real.norm_eq_abs]
    have hnc2 : ‖c‖ ^ 2 = (2 * π) ^ 2 * t ^ 2 := by
      rw [hnc, mul_pow, sq_abs]
    rw [hnc2]
    have hnum := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := M₂) (f := fun x => F'' x * eC (-(t * x))) (fun x hx => by
        rw [Set.uIoc_of_le (le_of_lt hab)] at hx
        rw [norm_mul, norm_eC, mul_one]
        exact hbd₂ x ⟨le_of_lt hx.1, hx.2⟩)
    rw [abs_of_pos (sub_pos.mpr hab), mul_comm] at hnum
    exact div_le_div_of_nonneg_right hnum (by positivity)
  -- Continuity and integrability of `𝓕 F`.
  have hhat_cont : Continuous (𝓕 F) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) hF_int
  have htail_bound : ∀ T : ℝ, 0 < T →
      IntegrableOn (fun t : ℝ => ‖𝓕 F t‖) {t : ℝ | T < |t|} volume ∧
      ∫ t in {t : ℝ | T < |t|}, ‖𝓕 F t‖ ≤ (b - a) * M₂ / (2 * π ^ 2 * T) := by
    intro T hT
    have hmeas : MeasurableSet {t : ℝ | T < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hsplit : {t : ℝ | T < |t|} = Set.Ioi T ∪ Set.Iio (-T) := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
      constructor <;> (intro h; rcases h with h | h <;> [left; right] <;> linarith)
    have hint_inv : IntegrableOn (fun t : ℝ => ((b - a) * M₂ / (2 * π) ^ 2) * (1 / t ^ 2))
        {t : ℝ | T < |t|} volume := by
      rw [hsplit]
      have hpos : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Ioi T) volume := by
        have h := integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (c := T) (by norm_num) hT
        refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
        have ht0 : 0 < t := lt_trans hT ht
        rw [one_div, ← Real.rpow_natCast t 2, ← Real.rpow_neg (le_of_lt ht0)]; norm_num
      have hneg : IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Set.Iio (-T)) volume := by
        have hcomp : IntegrableOn (fun t : ℝ => (1 : ℝ) / (-t) ^ 2) (-Set.Ioi T) volume := hpos.comp_neg
        rw [Set.neg_Ioi] at hcomp
        exact hcomp.congr_fun (fun _ _ => by simp) measurableSet_Iio
      exact (hpos.union hneg).const_mul _
    have hdom : ∀ t ∈ {t : ℝ | T < |t|},
        ‖𝓕 F t‖ ≤ ((b - a) * M₂ / (2 * π) ^ 2) * (1 / t ^ 2) := by
      intro t ht
      have ht0 : t ≠ 0 := by intro h0; subst h0; simp only [Set.mem_setOf_eq, abs_zero] at ht; linarith
      have h := hhat_bd₂ t ht0
      have hrew : (b - a) * M₂ / ((2 * π) ^ 2 * t ^ 2) =
          ((b - a) * M₂ / (2 * π) ^ 2) * (1 / t ^ 2) := by ring
      rwa [hrew] at h
    have hint_norm : IntegrableOn (fun t : ℝ => ‖𝓕 F t‖) {t : ℝ | T < |t|} volume :=
      hint_inv.mono' hhat_cont.norm.aestronglyMeasurable
        ((ae_restrict_iff' hmeas).mpr (Filter.Eventually.of_forall (fun t ht => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom t ht)))
    refine ⟨hint_norm, ?_⟩
    have hle := setIntegral_mono_on hint_norm hint_inv hmeas hdom
    rw [integral_const_mul] at hle
    calc
      ∫ t in {t : ℝ | T < |t|}, ‖𝓕 F t‖
          ≤ ((b - a) * M₂ / (2 * π) ^ 2) * (2 / T) :=
            hle.trans (mul_le_mul_of_nonneg_left (lintegral_inv_sq_tail hT)
              (div_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt hab)) hM₂) (sq_nonneg _)))
      _ = (b - a) * M₂ / (2 * π ^ 2 * T) := by ring
  have hhat_int : Integrable (𝓕 F) volume := by
    have hcomp : IntegrableOn (𝓕 F) (Set.Icc (-1 : ℝ) 1) volume := hhat_cont.integrableOn_Icc
    have htail := (htail_bound 1 zero_lt_one).1
    have htail_F : IntegrableOn (𝓕 F) {t : ℝ | (1 : ℝ) < |t|} volume :=
      htail.mono' hhat_cont.aestronglyMeasurable (Filter.Eventually.of_forall (fun _ => le_rfl))
    have hunion : (Set.univ : Set ℝ) = Set.Icc (-1 : ℝ) 1 ∪ {t : ℝ | (1 : ℝ) < |t|} := by
      ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_setOf_eq, true_iff]
      by_cases h : |t| ≤ 1
      · left; exact abs_le.mp h
      · right; linarith
    rw [← integrableOn_univ, hunion]
    exact hcomp.union htail_F
  -- Exact Fourier inversion.
  have hinv : ∀ u : ℝ, F u = ∫ t : ℝ, (𝓕 F t) * eC (t * u) := by
    intro u
    have h := congrFun (hF_cont.fourierInv_fourier_eq hF_int hhat_int) u
    rw [← h, Real.fourierInv_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, eC]
    rw [mul_comm]
    congr 2
    have hinner : inner ℝ t u = u * t := rfl
    rw [hinner]; push_cast; ring
  -- `L¹` norm bound by splitting at `|t| ≤ 1` vs `|t| > 1`.
  have hL1 : ∫ t : ℝ, ‖𝓕 F t‖ ≤ 2 * (b - a) * M₀ + (b - a) * M₂ / (2 * π ^ 2) := by
    have hunion : (Set.univ : Set ℝ) = Set.Icc (-1 : ℝ) 1 ∪ {t : ℝ | (1 : ℝ) < |t|} := by
      ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Icc, Set.mem_setOf_eq, true_iff]
      by_cases h : |t| ≤ 1
      · left; exact abs_le.mp h
      · right; linarith
    have hdisj : Disjoint (Set.Icc (-1 : ℝ) 1) {t : ℝ | (1 : ℝ) < |t|} := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      have hle : |t| ≤ 1 := abs_le.mpr ht1
      linarith [Set.mem_setOf_eq.mp ht2]
    have hmeas_t : MeasurableSet {t : ℝ | (1 : ℝ) < |t|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [← setIntegral_univ, hunion,
        setIntegral_union hdisj hmeas_t hhat_int.norm.integrableOn hhat_int.norm.integrableOn]
    have h1 : ∫ t in Set.Icc (-1 : ℝ) 1, ‖𝓕 F t‖ ≤ 2 * (b - a) * M₀ := by
      have hle := setIntegral_mono_on (s := Set.Icc (-1 : ℝ) 1) hhat_int.norm.integrableOn
        (continuousOn_const (c := (b - a) * M₀)).integrableOn_Icc
        measurableSet_Icc (fun t _ => hhat_bd₀ t)
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - (-1))] at hle
      linarith
    have h2 := (htail_bound 1 zero_lt_one).2
    rw [mul_one] at h2
    linarith
  exact ⟨hF_int, hhat_int, hhat_bd₀, hhat_bd₂, hinv, hL1, fun T hT => (htail_bound T hT).2⟩

/-- Smooth compactly supported bump `ϑ` equal to `1` on `[1, 16]` and supported in `[1/2, 33/2]`. -/
def sepPhaseBump : ContDiffBump ((17 : ℝ) / 2) where
  rIn := 15 / 2
  rOut := 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma sepPhaseBump_eq_one {w : ℝ} (hw1 : 1 ≤ w) (hw16 : w ≤ 16) : sepPhaseBump w = 1 := by
  apply sepPhaseBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |w - 17 / 2| ≤ 15 / 2
  rw [abs_le]; constructor <;> linarith

lemma sepPhaseBump_eq_zero {w : ℝ} (hw : w ≤ 1 / 2 ∨ 33 / 2 ≤ w) : sepPhaseBump w = 0 := by
  apply sepPhaseBump.zero_of_le_dist
  rw [Real.dist_eq]
  change (8 : ℝ) ≤ |w - 17 / 2|
  rcases hw with hlo | hhi
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- **Mellin separation of `eC (Λ * W)` for `W ∈ [1, 16]` (`paper/main.tex` line 283):**
there exists a universal constant `C_sep ≥ 1` such that for every `Λ : ℝ`, there is an integrable
kernel `K_Λ : ℝ → ℂ` satisfying:
- `eC (Λ * W) = ∫ t, K_Λ t * W^(i t)` for all `W ∈ [1, 16]`,
- `∫ t, ‖K_Λ t‖ ≤ C_sep * (1 + |Λ|)^2`,
- `∫_{|t| > T} ‖K_Λ t‖ ≤ C_sep * (1 + |Λ|)^2 / T` for all `T > 0`. -/
theorem mellin_sep_exp_phase :
    ∃ C_sep : ℝ, 1 ≤ C_sep ∧
      ∀ Λ : ℝ, ∃ K : ℝ → ℂ,
        Integrable K volume ∧
        (∀ W : ℝ, 1 ≤ W → W ≤ 16 →
          eC (Λ * W) = ∫ t : ℝ, K t * ((W : ℂ) ^ (Complex.I * (t : ℂ)))) ∧
        (∫ t : ℝ, ‖K t‖ ≤ C_sep * (1 + |Λ|) ^ 2) ∧
        (∀ T : ℝ, 0 < T →
          ∫ t in {t : ℝ | T < |t|}, ‖K t‖ ≤ C_sep * (1 + |Λ|) ^ 2 / T) := by
  let a : ℝ := Real.log (1 / 2)
  let b : ℝ := Real.log 17
  have hab : a < b := Real.log_lt_log (by norm_num) (by norm_num)
  let φ : ℝ → ℝ := fun u => sepPhaseBump (Real.exp u)
  have hφ_smooth : ContDiff ℝ 2 φ :=
    (sepPhaseBump.contDiff (n := (2 : ℕ∞))).comp Real.contDiff_exp
  have hφ'_cont : Continuous (deriv φ) :=
    (hφ_smooth.continuous_deriv (by norm_num))
  have hφ''_cont : Continuous (deriv (deriv φ)) := by
    have h1 : ContDiff ℝ 1 (deriv φ) := by
      have h := (contDiff_succ_iff_deriv (n := 1)).mp hφ_smooth
      exact h.2.2
    exact h1.continuous_deriv le_rfl
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ'_cont.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ''_cont.continuousOn
  let M₂_coeff : ℝ := max 1 (max B₂ 0) + 2 * (2 * π * 17) * max 1 (max B₁ 0) + (2 * π * 17) + (2 * π * 17) ^ 2
  let C_raw : ℝ := 2 * (b - a) + (b - a) * M₂_coeff / (2 * π ^ 2)
  let C_sep : ℝ := max 1 (max C_raw (2 * π * C_raw))
  refine ⟨C_sep, le_max_left _ _, ?_⟩
  intro Λ
  let F : ℝ → ℂ := fun u => ((φ u : ℝ) : ℂ) * eC (Λ * Real.exp u)
  let cΛ : ℂ := 2 * ↑π * Complex.I * (Λ : ℂ)
  let F' : ℝ → ℂ := fun u =>
    (((deriv φ u : ℝ) : ℂ) + cΛ * ((Real.exp u * φ u : ℝ) : ℂ)) * eC (Λ * Real.exp u)
  let F'' : ℝ → ℂ := fun u =>
    ((((deriv (deriv φ) u : ℝ) : ℂ) +
      cΛ * ((Real.exp u * φ u + 2 * Real.exp u * deriv φ u : ℝ) : ℂ) +
      cΛ ^ 2 * (((Real.exp u) ^ 2 * φ u : ℝ) : ℂ)) * eC (Λ * Real.exp u))
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (deriv φ u) u := fun u =>
    (hφ_smooth.differentiable (by norm_num) u).hasDerivAt
  have hφ'_deriv : ∀ u : ℝ, HasDerivAt (deriv φ) (deriv (deriv φ) u) u := fun u => by
    have h1 : ContDiff ℝ 1 (deriv φ) := ((contDiff_succ_iff_deriv (n := 1)).mp hφ_smooth).2.2
    exact (h1.differentiable (by norm_num) u).hasDerivAt
  have heC_deriv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => eC (Λ * Real.exp x))
      (cΛ * ((Real.exp u : ℝ) : ℂ) * eC (Λ * Real.exp u)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => cΛ * ((Real.exp x : ℝ) : ℂ)) (cΛ * ((Real.exp u : ℝ) : ℂ)) u :=
      (Real.hasDerivAt_exp u).ofReal_comp.const_mul cΛ
    have h2 : (fun x : ℝ => eC (Λ * Real.exp x)) = (fun x : ℝ => Complex.exp (cΛ * ((Real.exp x : ℝ) : ℂ))) := by
      funext x; unfold eC; dsimp only [cΛ]; congr 1; push_cast; ring
    have h2u : eC (Λ * Real.exp u) = Complex.exp (cΛ * ((Real.exp u : ℝ) : ℂ)) := congrFun h2 u
    rw [h2, h2u]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (F' u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => ((φ x : ℝ) : ℂ)) ((deriv φ u : ℝ) : ℂ) u :=
      (hφ_deriv u).ofReal_comp
    have hprod := h1.mul (heC_deriv u)
    convert hprod using 1
    dsimp only [F']
    push_cast; ring
  have hF'_deriv : ∀ u : ℝ, HasDerivAt F' (F'' u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => ((deriv φ x : ℝ) : ℂ)) ((deriv (deriv φ) u : ℝ) : ℂ) u :=
      (hφ'_deriv u).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ => Real.exp x * φ x)
        (Real.exp u * φ u + Real.exp u * deriv φ u) u :=
      (Real.hasDerivAt_exp u).mul (hφ_deriv u)
    have h2c : HasDerivAt (fun x : ℝ => cΛ * ((Real.exp x * φ x : ℝ) : ℂ))
        (cΛ * ((Real.exp u * φ u + Real.exp u * deriv φ u : ℝ) : ℂ)) u :=
      h2.ofReal_comp.const_mul cΛ
    have hprod := (h1.add h2c).mul (heC_deriv u)
    convert hprod using 1
    dsimp only [F'', Pi.add_apply]
    push_cast; ring
  have hF''_cont : Continuous F'' := by
    dsimp only [F'']
    have heC_cont : Continuous (fun u : ℝ => eC (Λ * Real.exp u)) := by
      unfold eC
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_exp)))
    fun_prop
  have hsupp : ∀ u : ℝ, u ∉ Set.Icc a b → F u = 0 := by
    intro u hu
    dsimp only [F, φ]
    have hor : Real.exp u ≤ 1 / 2 ∨ 33 / 2 ≤ Real.exp u := by
      by_cases h1 : u < a
      · left; exact le_of_lt ((Real.exp_lt_exp.mpr h1).trans_eq (Real.exp_log (by norm_num)))
      · have h2 : b < u := by
          by_contra hle; exact hu ⟨not_lt.mp h1, not_lt.mp hle⟩
        right
        have h17 : (17 : ℝ) < Real.exp u := by
          simpa only [b, Real.exp_log (by norm_num : (0 : ℝ) < 17)] using Real.exp_lt_exp.mpr h2
        linarith
    rw [sepPhaseBump_eq_zero hor]; simp
  have hbd₀ : ∀ u ∈ Set.Icc a b, ‖F u‖ ≤ 1 := by
    intro u _
    dsimp only [F, φ]
    rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_of_nonneg sepPhaseBump.nonneg]
    exact sepPhaseBump.le_one
  have hbd₂ : ∀ u ∈ Set.Icc a b, ‖F'' u‖ ≤ M₂_coeff * (1 + |Λ|) ^ 2 := by
    intro u hu
    dsimp only [F'']
    rw [norm_mul, norm_eC, mul_one]
    have hexp_le : Real.exp u ≤ 17 := by
      have := Real.exp_le_exp.mpr hu.2
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 17)] at this
    have hexp_nn : 0 ≤ Real.exp u := le_of_lt (Real.exp_pos u)
    have hφ_nn : 0 ≤ φ u := sepPhaseBump.nonneg
    have hφ_le : φ u ≤ 1 := sepPhaseBump.le_one
    have hB1u : |deriv φ u| ≤ max 1 (max B₁ 0) :=
      (by simpa [Real.norm_eq_abs] using hB₁ u hu : |deriv φ u| ≤ B₁).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hB2u : |deriv (deriv φ) u| ≤ max 1 (max B₂ 0) :=
      (by simpa [Real.norm_eq_abs] using hB₂ u hu : |deriv (deriv φ) u| ≤ B₂).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hncΛ : ‖cΛ‖ = 2 * π * |Λ| := by
      dsimp only [cΛ]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_of_nonneg (le_of_lt Real.pi_pos), Real.norm_eq_abs]
    have htri : ‖((deriv (deriv φ) u : ℝ) : ℂ) +
        cΛ * ((Real.exp u * φ u + 2 * Real.exp u * deriv φ u : ℝ) : ℂ) +
        cΛ ^ 2 * (((Real.exp u) ^ 2 * φ u : ℝ) : ℂ)‖ ≤
        ‖((deriv (deriv φ) u : ℝ) : ℂ)‖ +
        ‖cΛ * ((Real.exp u * φ u + 2 * Real.exp u * deriv φ u : ℝ) : ℂ)‖ +
        ‖cΛ ^ 2 * (((Real.exp u) ^ 2 * φ u : ℝ) : ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have ht1 : ‖((deriv (deriv φ) u : ℝ) : ℂ)‖ ≤ max 1 (max B₂ 0) := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hB2u
    have ht2 : ‖cΛ * ((Real.exp u * φ u + 2 * Real.exp u * deriv φ u : ℝ) : ℂ)‖ ≤
        (2 * π * 17) * |Λ| + 2 * (2 * π * 17) * max 1 (max B₁ 0) * |Λ| := by
      rw [norm_mul, hncΛ, Complex.norm_real, Real.norm_eq_abs]
      have habs : |Real.exp u * φ u + 2 * Real.exp u * deriv φ u| ≤
          17 + 2 * 17 * max 1 (max B₁ 0) := by
        calc
          |Real.exp u * φ u + 2 * Real.exp u * deriv φ u|
              ≤ |Real.exp u * φ u| + |2 * Real.exp u * deriv φ u| := abs_add_le _ _
          _ = Real.exp u * φ u + 2 * Real.exp u * |deriv φ u| := by
                rw [abs_of_nonneg (mul_nonneg hexp_nn hφ_nn), abs_mul,
                    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.exp u)]
          _ ≤ 17 * 1 + 2 * 17 * max 1 (max B₁ 0) :=
                add_le_add (mul_le_mul hexp_le hφ_le hφ_nn (by norm_num))
                  (mul_le_mul (by linarith) hB1u (abs_nonneg _) (by norm_num))
          _ = 17 + 2 * 17 * max 1 (max B₁ 0) := by ring
      have h1 := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 2 * π * |Λ|)
      linarith
    have ht3 : ‖cΛ ^ 2 * (((Real.exp u) ^ 2 * φ u : ℝ) : ℂ)‖ ≤ (2 * π * 17) ^ 2 * |Λ| ^ 2 := by
      rw [norm_mul, norm_pow, hncΛ, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hφ_nn)]
      have hsq : (Real.exp u) ^ 2 * φ u ≤ 17 ^ 2 := by
        have h1 : (Real.exp u) ^ 2 ≤ 17 ^ 2 := sq_le_sq' (by linarith) hexp_le
        calc (Real.exp u) ^ 2 * φ u ≤ 17 ^ 2 * 1 := mul_le_mul h1 hφ_le hφ_nn (by positivity)
          _ = 17 ^ 2 := mul_one _
      calc
        (2 * π * |Λ|) ^ 2 * ((Real.exp u) ^ 2 * φ u)
            ≤ (2 * π * |Λ|) ^ 2 * 17 ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 * π * 17) ^ 2 * |Λ| ^ 2 := by ring
    have h1L : 1 ≤ (1 + |Λ|) ^ 2 := by nlinarith [abs_nonneg Λ]
    have hAL : |Λ| ≤ (1 + |Λ|) ^ 2 := by nlinarith [abs_nonneg Λ]
    have hAL2 : |Λ| ^ 2 ≤ (1 + |Λ|) ^ 2 := by nlinarith [abs_nonneg Λ]
    have hpi : 0 ≤ 2 * π * 17 := by positivity
    have hB1_nn : 0 ≤ max 1 (max B₁ 0) := by positivity
    have hB2_nn : 0 ≤ max 1 (max B₂ 0) := by positivity
    calc
      ‖((deriv (deriv φ) u : ℝ) : ℂ) +
        cΛ * ((Real.exp u * φ u + 2 * Real.exp u * deriv φ u : ℝ) : ℂ) +
        cΛ ^ 2 * (((Real.exp u) ^ 2 * φ u : ℝ) : ℂ)‖
          ≤ max 1 (max B₂ 0) + ((2 * π * 17) * |Λ| + 2 * (2 * π * 17) * max 1 (max B₁ 0) * |Λ|) +
            (2 * π * 17) ^ 2 * |Λ| ^ 2 := by linarith
      _ ≤ max 1 (max B₂ 0) * (1 + |Λ|) ^ 2 +
            (2 * π * 17) * (1 + |Λ|) ^ 2 +
            2 * (2 * π * 17) * max 1 (max B₁ 0) * (1 + |Λ|) ^ 2 +
            (2 * π * 17) ^ 2 * (1 + |Λ|) ^ 2 := by
              nlinarith [mul_le_mul_of_nonneg_left h1L hB2_nn,
                mul_le_mul_of_nonneg_left hAL hpi,
                mul_le_mul_of_nonneg_left hAL (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpi) hB1_nn),
                mul_le_mul_of_nonneg_left hAL2 (sq_nonneg (2 * π * 17))]
      _ = M₂_coeff * (1 + |Λ|) ^ 2 := by dsimp only [M₂_coeff]; ring
  obtain ⟨_, hhat_int, _, _, hinv, hL1, htail⟩ :=
    fourier_C2_compact_bounds hab zero_le_one (by positivity)
      hF_deriv hF'_deriv hF''_cont hsupp hbd₀ hbd₂
  -- Rescale frequency `t = 2 π ξ` so `eC (ξ * log W) = W^(i t)`:
  -- `K t = (2 π)⁻¹ * 𝓕 F (t / (2 π))`.
  let K : ℝ → ℂ := fun t => (((2 * π)⁻¹ : ℝ) : ℂ) * 𝓕 F (t / (2 * π))
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hK_int : Integrable K volume := by
    have hcomp : Integrable (fun t : ℝ => 𝓕 F ((2 * π)⁻¹ * t)) volume :=
      hhat_int.comp_mul_left' (inv_ne_zero (ne_of_gt h2pi_pos))
    have heq : K = fun t : ℝ => (((2 * π)⁻¹ : ℝ) : ℂ) * 𝓕 F ((2 * π)⁻¹ * t) := by
      funext t; dsimp only [K]; rw [div_eq_inv_mul]
    rw [heq]
    exact hcomp.const_mul _
  refine ⟨K, hK_int, ?_, ?_, ?_⟩
  · intro W hW1 hW16
    have hW_pos : 0 < W := by linarith
    have hFW : F (Real.log W) = eC (Λ * W) := by
      dsimp only [F, φ]
      rw [Real.exp_log hW_pos, sepPhaseBump_eq_one hW1 hW16]
      simp
    rw [← hFW, hinv (Real.log W)]
    have hsub := MeasureTheory.Measure.integral_comp_div (g := fun ξ : ℝ => 𝓕 F ξ * eC (ξ * Real.log W)) (2 * π)
    rw [abs_of_pos h2pi_pos] at hsub
    have hsub' : ∫ x : ℝ, 𝓕 F (x / (2 * π)) * eC (x / (2 * π) * Real.log W) =
        ((2 * π : ℝ) : ℂ) * ∫ y : ℝ, 𝓕 F y * eC (y * Real.log W) :=
      hsub.trans Complex.real_smul
    have hLHS : ∫ t : ℝ, K t * ((W : ℂ) ^ (Complex.I * (t : ℂ))) =
        (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ, 𝓕 F (t / (2 * π)) * eC ((t / (2 * π)) * Real.log W) := by
      refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))).trans
        (MeasureTheory.integral_const_mul (((2 * π)⁻¹ : ℝ) : ℂ)
          (fun t => 𝓕 F (t / (2 * π)) * eC ((t / (2 * π)) * Real.log W)))
      dsimp only [K]
      rw [mul_assoc, cpow_I_mul_of_pos hW_pos t]
      congr 2
      unfold eC
      congr 1
      have h2pi_ne : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt h2pi_pos
      push_cast
      field_simp [h2pi_ne]
    rw [hLHS, hsub', ← mul_assoc,
        show (((2 * π)⁻¹ : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) = 1 by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt h2pi_pos), Complex.ofReal_one],
        one_mul]
  · -- `L¹` norm of `K` equals `L¹` norm of `𝓕 F`.
    have hK_norm : ∫ t : ℝ, ‖K t‖ = ∫ ξ : ℝ, ‖𝓕 F ξ‖ := by
      have hrew : (fun t : ℝ => ‖K t‖) = fun t : ℝ => (2 * π)⁻¹ * ‖𝓕 F (t / (2 * π))‖ := by
        funext t; dsimp only [K]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt h2pi_pos))]
      rw [hrew, MeasureTheory.integral_const_mul,
          MeasureTheory.Measure.integral_comp_div (g := fun ξ : ℝ => ‖𝓕 F ξ‖) (2 * π),
          abs_of_pos h2pi_pos, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt h2pi_pos), one_mul]
    rw [hK_norm]
    have h1L : 1 ≤ (1 + |Λ|) ^ 2 := by nlinarith [abs_nonneg Λ]
    calc
      ∫ ξ : ℝ, ‖𝓕 F ξ‖
          ≤ 2 * (b - a) * 1 + (b - a) * (M₂_coeff * (1 + |Λ|) ^ 2) / (2 * π ^ 2) := hL1
      _ ≤ 2 * (b - a) * (1 + |Λ|) ^ 2 + (b - a) * (M₂_coeff * (1 + |Λ|) ^ 2) / (2 * π ^ 2) := by
            have hba : 0 ≤ 2 * (b - a) := by linarith
            nlinarith
      _ = C_raw * (1 + |Λ|) ^ 2 := by dsimp only [C_raw]; ring
      _ ≤ C_sep * (1 + |Λ|) ^ 2 := by
            have hle : C_raw ≤ C_sep := (le_max_left _ _).trans (le_max_right _ _)
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · intro T hT
    have hK_tail : ∫ t in {t : ℝ | T < |t|}, ‖K t‖ =
        ∫ ξ in {ξ : ℝ | T / (2 * π) < |ξ|}, ‖𝓕 F ξ‖ := by
      have hmeas1 : MeasurableSet {t : ℝ | T < |t|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hmeas2 : MeasurableSet {ξ : ℝ | T / (2 * π) < |ξ|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      rw [← MeasureTheory.integral_indicator hmeas1, ← MeasureTheory.integral_indicator hmeas2]
      have hrew : {t : ℝ | T < |t|}.indicator (fun t : ℝ => ‖K t‖) =
          fun t : ℝ => (2 * π)⁻¹ * ({ξ : ℝ | T / (2 * π) < |ξ|}.indicator (fun ξ : ℝ => ‖𝓕 F ξ‖) (t / (2 * π))) := by
        funext t
        by_cases ht : T < |t|
        · have ht' : T / (2 * π) < |t / (2 * π)| := by
            rw [abs_div, abs_of_pos h2pi_pos]
            exact div_lt_div_of_pos_right ht h2pi_pos
          rw [Set.indicator_of_mem (show t ∈ {t : ℝ | T < |t|} from ht),
              Set.indicator_of_mem (show t / (2 * π) ∈ {ξ : ℝ | T / (2 * π) < |ξ|} from ht')]
          dsimp only [K]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt h2pi_pos))]
        · have ht' : ¬ (T / (2 * π) < |t / (2 * π)|) := by
            rw [abs_div, abs_of_pos h2pi_pos, div_lt_div_iff_of_pos_right h2pi_pos]; exact ht
          rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | T < |t|} from ht),
              Set.indicator_of_notMem (show t / (2 * π) ∉ {ξ : ℝ | T / (2 * π) < |ξ|} from ht'), mul_zero]
      rw [hrew, MeasureTheory.integral_const_mul,
          MeasureTheory.Measure.integral_comp_div (g := {ξ : ℝ | T / (2 * π) < |ξ|}.indicator (fun ξ : ℝ => ‖𝓕 F ξ‖)) (2 * π),
          abs_of_pos h2pi_pos, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt h2pi_pos), one_mul]
    rw [hK_tail]
    have htbd := htail (T / (2 * π)) (div_pos hT h2pi_pos)
    calc
      ∫ ξ in {ξ : ℝ | T / (2 * π) < |ξ|}, ‖𝓕 F ξ‖
          ≤ (b - a) * (M₂_coeff * (1 + |Λ|) ^ 2) / (2 * π ^ 2 * (T / (2 * π))) := htbd
      _ = (2 * π * ((b - a) * M₂_coeff / (2 * π ^ 2))) * (1 + |Λ|) ^ 2 / T := by
            field_simp [ne_of_gt hT, ne_of_gt Real.pi_pos]
      _ ≤ (2 * π * C_raw) * (1 + |Λ|) ^ 2 / T := by
            have hle : (b - a) * M₂_coeff / (2 * π ^ 2) ≤ C_raw := by
              dsimp only [C_raw]; linarith
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (le_of_lt h2pi_pos)) (sq_nonneg _))
              (le_of_lt hT)
      _ ≤ C_sep * (1 + |Λ|) ^ 2 / T := by
            have hle : 2 * π * C_raw ≤ C_sep := (le_max_right _ _).trans (le_max_right _ _)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (le_of_lt hT)

/-- Smooth 3-term denominator for `concretePsi0`: on `(1, 4)`,
`concretePsi0 t = psi0BaseBump t / (psi0BaseBump (2*t) + psi0BaseBump t + psi0BaseBump (t/2))`. -/
lemma concretePsi0_eq_smooth_ratio (t : ℝ) :
    concretePsi0 t =
      psi0BaseBump t / (psi0BaseBump (2 * t) + psi0BaseBump t + psi0BaseBump (t / 2)) := by
  by_cases ht : 1 < t ∧ t < 4
  · have ht_pos : 0 < t := by linarith
    unfold concretePsi0
    rw [if_pos ht_pos]
    dsimp only
    set k₀ : ℤ := ⌊Real.log t / Real.log 2⌋
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk0_ge0 : 0 ≤ k₀ := Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg (le_of_lt ht.1)) (le_of_lt hlog2))
    have hk0_le1 : k₀ ≤ 1 := by
      have hlt2 : Real.log t / Real.log 2 < 2 := by
        rw [div_lt_iff₀ hlog2]
        have h1 : Real.log t < Real.log (2 ^ 2 : ℝ) := Real.log_lt_log ht_pos (by norm_num; linarith)
        rw [Real.log_pow] at h1; norm_num at h1; linarith
      have : k₀ < 2 := Int.floor_lt.mpr (by exact_mod_cast hlt2)
      omega
    have hcases : k₀ = 0 ∨ k₀ = 1 := by omega
    rcases hcases with hk0 | hk1
    · rw [hk0]
      have h0 : (2 : ℝ) ^ (0 - 2 : ℤ) = (1 : ℝ) / 4 := by norm_num
      have h1 : (2 : ℝ) ^ (0 - 1 : ℤ) = (1 : ℝ) / 2 := by norm_num
      have h2 : (2 : ℝ) ^ (0 : ℤ) = 1 := by norm_num
      have h3 : (2 : ℝ) ^ (0 + 1 : ℤ) = 2 := by norm_num
      rw [h0, h1, h2, h3]
      have hz : psi0BaseBump (t / (1 / 4)) = 0 :=
        psi0BaseBump_zero_of_not_mem (by intro h; linarith [ht.1])
      have h2t : t / (1 / 2) = 2 * t := by ring
      rw [hz, h2t, div_one, zero_add]
    · rw [hk1]
      have h0 : (2 : ℝ) ^ (1 - 2 : ℤ) = (1 : ℝ) / 2 := by norm_num
      have h1 : (2 : ℝ) ^ (1 - 1 : ℤ) = 1 := by norm_num
      have h2 : (2 : ℝ) ^ (1 : ℤ) = 2 := by norm_num
      have h3 : (2 : ℝ) ^ (1 + 1 : ℤ) = 4 := by norm_num
      rw [h0, h1, h2, h3]
      have hz : psi0BaseBump (t / 4) = 0 :=
        psi0BaseBump_zero_of_not_mem (by intro h; linarith [ht.2])
      have h2t : t / (1 / 2) = 2 * t := by ring
      rw [hz, h2t, div_one, add_zero]
  · rw [concretePsi0_eq_zero_of_not_mem ht, psi0BaseBump_zero_of_not_mem ht, zero_div]

/-- `concretePsi0` is `C²` everywhere on `ℝ`. -/
lemma contDiff_concretePsi0 : ContDiff ℝ 2 concretePsi0 := by
  have hden_pos : ∀ t ∈ Set.Ioo ((1 : ℝ) / 2) 8,
      0 < psi0BaseBump (2 * t) + psi0BaseBump t + psi0BaseBump (t / 2) := by
    intro t ht
    have hnn1 : 0 ≤ psi0BaseBump (2 * t) := psi0BaseBump.nonneg
    have hnn2 : 0 ≤ psi0BaseBump t := psi0BaseBump.nonneg
    have hnn3 : 0 ≤ psi0BaseBump (t / 2) := psi0BaseBump.nonneg
    by_cases h1 : t < 2
    · linarith [psi0BaseBump_pos_of_mem (u := 2 * t) (by linarith [ht.1]) (by linarith)]
    · by_cases h2 : t < 4
      · linarith [psi0BaseBump_pos_of_mem (u := t) (by linarith) (by linarith)]
      · linarith [psi0BaseBump_pos_of_mem (u := t / 2) (by linarith) (by linarith [ht.2])]
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ Set.Ioo ((1 : ℝ) / 2) 8
  · have hnum : ContDiffAt ℝ 2 (fun x => psi0BaseBump x) t :=
      (psi0BaseBump.contDiff (n := (2 : ℕ∞))).contDiffAt
    have hden : ContDiffAt ℝ 2 (fun x => psi0BaseBump (2 * x) + psi0BaseBump x + psi0BaseBump (x / 2)) t := by
      have hc : ContDiff ℝ 2 (fun x => psi0BaseBump x) := psi0BaseBump.contDiff (n := (2 : ℕ∞))
      have h1 : ContDiff ℝ 2 (fun x => psi0BaseBump (2 * x)) := hc.comp (contDiff_const.mul contDiff_id)
      have h3 : ContDiff ℝ 2 (fun x => psi0BaseBump (x / 2)) := hc.comp (contDiff_id.div_const 2)
      exact ((h1.add hc).add h3).contDiffAt
    have hdiv := hnum.div hden (ne_of_gt (hden_pos t ht))
    exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x => concretePsi0_eq_smooth_ratio x))
  · have hzero : ∀ᶠ x in nhds t, concretePsi0 x = 0 := by
      by_cases hlo : t ≤ 1 / 2
      · filter_upwards [Iio_mem_nhds (by linarith : t < 1)] with x hx
        exact concretePsi0_eq_zero_of_not_mem (fun h => by linarith [h.1, Set.mem_Iio.mp hx])
      · have hhi : 8 ≤ t := by
          by_contra hlt; exact ht ⟨not_le.mp hlo, not_le.mp hlt⟩
        filter_upwards [Ioi_mem_nhds (by linarith : 4 < t)] with x hx
        exact concretePsi0_eq_zero_of_not_mem (fun h => by linarith [h.2, Set.mem_Ioi.mp hx])
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- **Mellin separation of `y * concretePsi0 y * eC (-Λ * y)` (`paper/main.tex` line 311):**
there exists a universal constant `C_psi0 ≥ 1` such that for every `Λ : ℝ`, there is an integrable
kernel `G : ℝ → ℂ` with `∫ |G| ≤ C_psi0 * (1 + |Λ|)^2` and
`((y * concretePsi0 y : ℝ) : ℂ) * eC (-Λ * y) = ∫ ξ, G ξ * y^(i ξ)` for all `y > 0`. -/
theorem mellin_sep_psi0 :
    ∃ C_psi0 : ℝ, 1 ≤ C_psi0 ∧
      ∀ Λ : ℝ, ∃ G : ℝ → ℂ,
        Integrable G volume ∧
        (∀ y : ℝ, 0 < y →
          ((y * concretePsi0 y : ℝ) : ℂ) * eC (-(Λ * y)) =
            ∫ ξ : ℝ, G ξ * ((y : ℂ) ^ (Complex.I * (ξ : ℂ)))) ∧
        (∫ ξ : ℝ, ‖G ξ‖ ≤ C_psi0 * (1 + |Λ|) ^ 2) := by
  let a : ℝ := 0
  let b : ℝ := Real.log 4
  have hab : a < b := Real.log_pos (by norm_num)
  let φ : ℝ → ℝ := fun u => Real.exp u * concretePsi0 (Real.exp u)
  have hφ_smooth : ContDiff ℝ 2 φ :=
    Real.contDiff_exp.mul (contDiff_concretePsi0.comp Real.contDiff_exp)
  have hφ'_cont : Continuous (deriv φ) := hφ_smooth.continuous_deriv (by norm_num)
  have hφ''_cont : Continuous (deriv (deriv φ)) :=
    (((contDiff_succ_iff_deriv (n := 1)).mp hφ_smooth).2.2).continuous_deriv le_rfl
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ'_cont.continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hφ''_cont.continuousOn
  let M₂_coeff : ℝ := max 1 (max B₂ 0) + 2 * (2 * π * 4) * max 1 (max B₁ 0) +
    4 * (2 * π * 4) + 4 * (2 * π * 4) ^ 2
  let C_psi0 : ℝ := max 1 (2 * (b - a) * 4 + (b - a) * M₂_coeff / (2 * π ^ 2))
  refine ⟨C_psi0, le_max_left _ _, ?_⟩
  intro Λ
  let F : ℝ → ℂ := fun u => ((φ u : ℝ) : ℂ) * eC (-(Λ * Real.exp u))
  let cΛ : ℂ := -(2 * ↑π * Complex.I * (Λ : ℂ))
  let F' : ℝ → ℂ := fun u =>
    (((deriv φ u : ℝ) : ℂ) + cΛ * ((Real.exp u * φ u : ℝ) : ℂ)) * eC (-(Λ * Real.exp u))
  let F'' : ℝ → ℂ := fun u =>
    ((((deriv (deriv φ) u : ℝ) : ℂ) +
      cΛ * ((Real.exp u * φ u + 2 * Real.exp u * deriv φ u : ℝ) : ℂ) +
      cΛ ^ 2 * (((Real.exp u) ^ 2 * φ u : ℝ) : ℂ)) * eC (-(Λ * Real.exp u)))
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (deriv φ u) u := fun u =>
    (hφ_smooth.differentiable (by norm_num) u).hasDerivAt
  have hφ'_deriv : ∀ u : ℝ, HasDerivAt (deriv φ) (deriv (deriv φ) u) u := fun u =>
    ((((contDiff_succ_iff_deriv (n := 1)).mp hφ_smooth).2.2).differentiable (by norm_num) u).hasDerivAt
  have heC_deriv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => eC (-(Λ * Real.exp x)))
      (cΛ * ((Real.exp u : ℝ) : ℂ) * eC (-(Λ * Real.exp u))) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => cΛ * ((Real.exp x : ℝ) : ℂ)) (cΛ * ((Real.exp u : ℝ) : ℂ)) u :=
      (Real.hasDerivAt_exp u).ofReal_comp.const_mul cΛ
    have h2 : (fun x : ℝ => eC (-(Λ * Real.exp x))) =
        (fun x : ℝ => Complex.exp (cΛ * ((Real.exp x : ℝ) : ℂ))) := by
      funext x; unfold eC; dsimp only [cΛ]; congr 1; push_cast; ring
    have h2u : eC (-(Λ * Real.exp u)) = Complex.exp (cΛ * ((Real.exp u : ℝ) : ℂ)) := congrFun h2 u
    rw [h2, h2u]
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (F' u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => ((φ x : ℝ) : ℂ)) ((deriv φ u : ℝ) : ℂ) u :=
      (hφ_deriv u).ofReal_comp
    convert h1.mul (heC_deriv u) using 1
    dsimp only [F']; push_cast; ring
  have hF'_deriv : ∀ u : ℝ, HasDerivAt F' (F'' u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => ((deriv φ x : ℝ) : ℂ)) ((deriv (deriv φ) u : ℝ) : ℂ) u :=
      (hφ'_deriv u).ofReal_comp
    have h2 : HasDerivAt (fun x : ℝ => Real.exp x * φ x)
        (Real.exp u * φ u + Real.exp u * deriv φ u) u :=
      (Real.hasDerivAt_exp u).mul (hφ_deriv u)
    have h2c : HasDerivAt (fun x : ℝ => cΛ * ((Real.exp x * φ x : ℝ) : ℂ))
        (cΛ * ((Real.exp u * φ u + Real.exp u * deriv φ u : ℝ) : ℂ)) u :=
      h2.ofReal_comp.const_mul cΛ
    convert (h1.add h2c).mul (heC_deriv u) using 1
    dsimp only [F'', Pi.add_apply]; push_cast; ring
  have hF''_cont : Continuous F'' := by
    dsimp only [F'']
    have heC_cont : Continuous (fun u : ℝ => eC (-(Λ * Real.exp u))) := by
      unfold eC
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_neg.comp (continuous_const.mul Real.continuous_exp))))
    fun_prop
  have hsupp : ∀ u : ℝ, u ∉ Set.Icc a b → F u = 0 := by
    intro u hu
    dsimp only [F, φ]
    have hnot : ¬ (1 < Real.exp u ∧ Real.exp u < 4) := by
      rintro ⟨h1, h4⟩
      apply hu
      refine ⟨?_, ?_⟩
      · dsimp only [a]; exact le_of_lt (by simpa using Real.log_lt_log zero_lt_one h1)
      · dsimp only [b]; exact le_of_lt (by simpa using Real.log_lt_log (Real.exp_pos u) h4)
    rw [concretePsi0_eq_zero_of_not_mem hnot]; simp
  have hbd₀ : ∀ u ∈ Set.Icc a b, ‖F u‖ ≤ 4 := by
    intro u hu
    dsimp only [F, φ]
    rw [norm_mul, norm_eC, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos u)) (concretePsi0_bounds _).1)]
    have hexp_le : Real.exp u ≤ 4 := by
      have := Real.exp_le_exp.mpr hu.2; rwa [Real.exp_log (by norm_num : (0 : ℝ) < 4)] at this
    calc Real.exp u * concretePsi0 (Real.exp u) ≤ 4 * 1 :=
          mul_le_mul hexp_le (concretePsi0_bounds _).2 (concretePsi0_bounds _).1 (by norm_num)
      _ = 4 := mul_one _
  have hbd₂ : ∀ u ∈ Set.Icc a b, ‖F'' u‖ ≤ M₂_coeff * (1 + |Λ|) ^ 2 := by
    intro u hu
    dsimp only [F'']
    rw [norm_mul, norm_eC, mul_one]
    have hexp_le : Real.exp u ≤ 4 := by
      have := Real.exp_le_exp.mpr hu.2; rwa [Real.exp_log (by norm_num : (0 : ℝ) < 4)] at this
    have hexp_nn : 0 ≤ Real.exp u := le_of_lt (Real.exp_pos u)
    have hφ_nn : 0 ≤ φ u := mul_nonneg hexp_nn (concretePsi0_bounds _).1
    have hφ_le : φ u ≤ 4 := by
      dsimp only [φ]
      calc Real.exp u * concretePsi0 (Real.exp u) ≤ 4 * 1 :=
            mul_le_mul hexp_le (concretePsi0_bounds _).2 (concretePsi0_bounds _).1 (by norm_num)
        _ = 4 := mul_one _
    have hB1u : |deriv φ u| ≤ max 1 (max B₁ 0) :=
      (by simpa [Real.norm_eq_abs] using hB₁ u hu : |deriv φ u| ≤ B₁).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hB2u : |deriv (deriv φ) u| ≤ max 1 (max B₂ 0) :=
      (by simpa [Real.norm_eq_abs] using hB₂ u hu : |deriv (deriv φ) u| ≤ B₂).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hncΛ : ‖cΛ‖ = 2 * π * |Λ| := by
      dsimp only [cΛ]
      rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (le_of_lt Real.pi_pos), Real.norm_eq_abs]
    have htri : ‖((deriv (deriv φ) u : ℝ) : ℂ) +
        cΛ * ((Real.exp u * φ u + 2 * Real.exp u * deriv φ u : ℝ) : ℂ) +
        cΛ ^ 2 * (((Real.exp u) ^ 2 * φ u : ℝ) : ℂ)‖ ≤
        ‖((deriv (deriv φ) u : ℝ) : ℂ)‖ +
        ‖cΛ * ((Real.exp u * φ u + 2 * Real.exp u * deriv φ u : ℝ) : ℂ)‖ +
        ‖cΛ ^ 2 * (((Real.exp u) ^ 2 * φ u : ℝ) : ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have ht1 : ‖((deriv (deriv φ) u : ℝ) : ℂ)‖ ≤ max 1 (max B₂ 0) := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hB2u
    have ht2 : ‖cΛ * ((Real.exp u * φ u + 2 * Real.exp u * deriv φ u : ℝ) : ℂ)‖ ≤
        4 * (2 * π * 4) * |Λ| + 2 * (2 * π * 4) * max 1 (max B₁ 0) * |Λ| := by
      rw [norm_mul, hncΛ, Complex.norm_real, Real.norm_eq_abs]
      have habs : |Real.exp u * φ u + 2 * Real.exp u * deriv φ u| ≤
          4 * 4 + 2 * 4 * max 1 (max B₁ 0) := by
        calc
          |Real.exp u * φ u + 2 * Real.exp u * deriv φ u|
              ≤ |Real.exp u * φ u| + |2 * Real.exp u * deriv φ u| := abs_add_le _ _
          _ = Real.exp u * φ u + 2 * Real.exp u * |deriv φ u| := by
                rw [abs_of_nonneg (mul_nonneg hexp_nn hφ_nn), abs_mul,
                    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.exp u)]
          _ ≤ 4 * 4 + 2 * 4 * max 1 (max B₁ 0) :=
                add_le_add (mul_le_mul hexp_le hφ_le hφ_nn (by norm_num))
                  (mul_le_mul (by linarith) hB1u (abs_nonneg _) (by norm_num))
      have h1 := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 2 * π * |Λ|)
      linarith
    have ht3 : ‖cΛ ^ 2 * (((Real.exp u) ^ 2 * φ u : ℝ) : ℂ)‖ ≤ 4 * (2 * π * 4) ^ 2 * |Λ| ^ 2 := by
      rw [norm_mul, norm_pow, hncΛ, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hφ_nn)]
      have hsq : (Real.exp u) ^ 2 * φ u ≤ 4 ^ 2 * 4 :=
        mul_le_mul (sq_le_sq' (by linarith) hexp_le) hφ_le hφ_nn (by positivity)
      calc
        (2 * π * |Λ|) ^ 2 * ((Real.exp u) ^ 2 * φ u)
            ≤ (2 * π * |Λ|) ^ 2 * (4 ^ 2 * 4) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 4 * (2 * π * 4) ^ 2 * |Λ| ^ 2 := by ring
    have h1L : 1 ≤ (1 + |Λ|) ^ 2 := by nlinarith [abs_nonneg Λ]
    have hAL : |Λ| ≤ (1 + |Λ|) ^ 2 := by nlinarith [abs_nonneg Λ]
    have hAL2 : |Λ| ^ 2 ≤ (1 + |Λ|) ^ 2 := by nlinarith [abs_nonneg Λ]
    have hpi : 0 ≤ 2 * π * 4 := by positivity
    have hB1_nn : 0 ≤ max 1 (max B₁ 0) := by positivity
    have hB2_nn : 0 ≤ max 1 (max B₂ 0) := by positivity
    calc
      ‖((deriv (deriv φ) u : ℝ) : ℂ) +
        cΛ * ((Real.exp u * φ u + 2 * Real.exp u * deriv φ u : ℝ) : ℂ) +
        cΛ ^ 2 * (((Real.exp u) ^ 2 * φ u : ℝ) : ℂ)‖
          ≤ max 1 (max B₂ 0) + (4 * (2 * π * 4) * |Λ| + 2 * (2 * π * 4) * max 1 (max B₁ 0) * |Λ|) +
            4 * (2 * π * 4) ^ 2 * |Λ| ^ 2 := by linarith
      _ ≤ max 1 (max B₂ 0) * (1 + |Λ|) ^ 2 +
            4 * (2 * π * 4) * (1 + |Λ|) ^ 2 +
            2 * (2 * π * 4) * max 1 (max B₁ 0) * (1 + |Λ|) ^ 2 +
            4 * (2 * π * 4) ^ 2 * (1 + |Λ|) ^ 2 := by
              nlinarith [mul_le_mul_of_nonneg_left h1L hB2_nn,
                mul_le_mul_of_nonneg_left hAL (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hpi),
                mul_le_mul_of_nonneg_left hAL (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpi) hB1_nn),
                mul_le_mul_of_nonneg_left hAL2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (2 * π * 4)))]
      _ = M₂_coeff * (1 + |Λ|) ^ 2 := by dsimp only [M₂_coeff]; ring
  obtain ⟨_, hhat_int, _, _, hinv, hL1, _⟩ :=
    fourier_C2_compact_bounds hab (by norm_num : (0 : ℝ) ≤ 4) (by positivity)
      hF_deriv hF'_deriv hF''_cont hsupp hbd₀ hbd₂
  let G : ℝ → ℂ := fun ξ => (((2 * π)⁻¹ : ℝ) : ℂ) * 𝓕 F (ξ / (2 * π))
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hG_int : Integrable G volume := by
    have hcomp : Integrable (fun ξ : ℝ => 𝓕 F ((2 * π)⁻¹ * ξ)) volume :=
      hhat_int.comp_mul_left' (inv_ne_zero (ne_of_gt h2pi_pos))
    have heq : G = fun ξ : ℝ => (((2 * π)⁻¹ : ℝ) : ℂ) * 𝓕 F ((2 * π)⁻¹ * ξ) := by
      funext ξ; dsimp only [G]; rw [div_eq_inv_mul]
    rw [heq]; exact hcomp.const_mul _
  refine ⟨G, hG_int, ?_, ?_⟩
  · intro y hy
    have hFy : F (Real.log y) = ((y * concretePsi0 y : ℝ) : ℂ) * eC (-(Λ * y)) := by
      dsimp only [F, φ]; rw [Real.exp_log hy]
    rw [← hFy, hinv (Real.log y)]
    have hsub := MeasureTheory.Measure.integral_comp_div (g := fun t : ℝ => 𝓕 F t * eC (t * Real.log y)) (2 * π)
    rw [abs_of_pos h2pi_pos] at hsub
    have hsub' : ∫ x : ℝ, 𝓕 F (x / (2 * π)) * eC (x / (2 * π) * Real.log y) =
        ((2 * π : ℝ) : ℂ) * ∫ y_1 : ℝ, 𝓕 F y_1 * eC (y_1 * Real.log y) :=
      hsub.trans Complex.real_smul
    have hLHS : ∫ ξ : ℝ, G ξ * ((y : ℂ) ^ (Complex.I * (ξ : ℂ))) =
        (((2 * π)⁻¹ : ℝ) : ℂ) * ∫ ξ : ℝ, 𝓕 F (ξ / (2 * π)) * eC ((ξ / (2 * π)) * Real.log y) := by
      refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))).trans
        (MeasureTheory.integral_const_mul (((2 * π)⁻¹ : ℝ) : ℂ)
          (fun ξ => 𝓕 F (ξ / (2 * π)) * eC ((ξ / (2 * π)) * Real.log y)))
      dsimp only [G]
      rw [mul_assoc, cpow_I_mul_of_pos hy ξ]
      congr 2
      unfold eC; congr 1
      have h2pi_ne : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt h2pi_pos
      push_cast; field_simp [h2pi_ne]
    rw [hLHS, hsub', ← mul_assoc,
        show (((2 * π)⁻¹ : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) = 1 by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt h2pi_pos), Complex.ofReal_one],
        one_mul]
  · have hG_norm : ∫ ξ : ℝ, ‖G ξ‖ = ∫ t : ℝ, ‖𝓕 F t‖ := by
      have hrew : (fun ξ : ℝ => ‖G ξ‖) = fun ξ : ℝ => (2 * π)⁻¹ * ‖𝓕 F (ξ / (2 * π))‖ := by
        funext ξ; dsimp only [G]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt h2pi_pos))]
      rw [hrew, MeasureTheory.integral_const_mul,
          MeasureTheory.Measure.integral_comp_div (g := fun t : ℝ => ‖𝓕 F t‖) (2 * π),
          abs_of_pos h2pi_pos, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt h2pi_pos), one_mul]
    rw [hG_norm]
    have h1L : 1 ≤ (1 + |Λ|) ^ 2 := by nlinarith [abs_nonneg Λ]
    calc
      ∫ t : ℝ, ‖𝓕 F t‖
          ≤ 2 * (b - a) * 4 + (b - a) * (M₂_coeff * (1 + |Λ|) ^ 2) / (2 * π ^ 2) := hL1
      _ ≤ (2 * (b - a) * 4 + (b - a) * M₂_coeff / (2 * π ^ 2)) * (1 + |Λ|) ^ 2 := by
            have hba : 0 ≤ 2 * (b - a) * 4 := by linarith
            have hmul1 := mul_le_mul_of_nonneg_left h1L hba
            have heq : (2 * (b - a) * 4 + (b - a) * M₂_coeff / (2 * π ^ 2)) * (1 + |Λ|) ^ 2 =
                2 * (b - a) * 4 * (1 + |Λ|) ^ 2 + (b - a) * (M₂_coeff * (1 + |Λ|) ^ 2) / (2 * π ^ 2) := by ring
            linarith
      _ ≤ C_psi0 * (1 + |Λ|) ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end SmoothMellinSeparation

/-! ## Section 3: Exact Combined Additive-to-Multiplicative Parseval Modulo `k * N` -/

section CombinedParseval

/-- Finite additive orthogonality modulo `q`:
`∑_{h = 0}^{q - 1} eC (h * z / q) = if (q : ℤ) ∣ z then q else 0`. -/
lemma sum_eC_div_eq {q : ℕ} (hq : 1 ≤ q) (z : ℤ) :
    (∑ h ∈ Finset.range q, eC ((h : ℝ) * (z : ℝ) / (q : ℝ))) =
      if (q : ℤ) ∣ z then (q : ℂ) else 0 := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  let ζ : ℂ := eC ((z : ℝ) / (q : ℝ))
  have hterm : ∀ h ∈ Finset.range q, eC ((h : ℝ) * (z : ℝ) / (q : ℝ)) = ζ ^ h := by
    intro h _
    dsimp only [ζ]; unfold eC
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hdiv : (q : ℤ) ∣ z
  · rw [if_pos hdiv]
    rcases hdiv with ⟨m, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have harg : (((q : ℤ) * m : ℤ) : ℝ) / (q : ℝ) = (m : ℝ) := by
        push_cast; field_simp [hq0]
      rw [harg, eC_int]
    simp [hζ1]
  · rw [if_neg hdiv]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ] at h1
      unfold eC at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have h2pi_ne : (2 * ↑π * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hrat : (((z : ℝ) / (q : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc
          2 * ↑π * Complex.I * (((z : ℝ) / (q : ℝ) : ℝ) : ℂ) = (m : ℂ) * (2 * ↑π * Complex.I) := hm
          _ = 2 * ↑π * Complex.I * (m : ℂ) := mul_comm _ _
      have hreal : (z : ℝ) / (q : ℝ) = (m : ℝ) := by
        have := congrArg Complex.re hrat
        simpa using this
      have hzq : (z : ℝ) = (q : ℝ) * (m : ℝ) := by
        have := (div_eq_iff hq0).mp hreal; linarith
      have hzint : z = (q : ℤ) * m := by exact_mod_cast hzq
      exact hdiv ⟨m, hzint⟩
    have hζq : ζ ^ q = 1 := by
      dsimp only [ζ]; unfold eC
      rw [← Complex.exp_nat_mul]
      have harg : (q : ℂ) * (2 * ↑π * Complex.I * (((z : ℝ) / (q : ℝ) : ℝ) : ℂ)) =
          (z : ℂ) * (2 * ↑π * Complex.I) := by
        have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
        push_cast; field_simp [hqC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ q
    rw [hζq, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- For a Dirichlet character `χ : DirichletCharacter ℂ q` and a unit `u : ZMod q`,
`star (χ u) = χ u⁻¹`. -/
lemma dirichletChar_star_eq_inv {q : ℕ} (χ : DirichletCharacter ℂ q) {u : ZMod q} (hu : IsUnit u) :
    star (χ u) = χ u⁻¹ := by
  have hnorm : ‖χ u‖ = 1 := by
    have := χ.unit_norm_eq_one hu.unit
    simpa [hu.unit_spec] using this
  have hmul : χ u * star (χ u) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hmul2 : χ u * χ u⁻¹ = 1 := by
    rw [← map_mul, mul_comm, (ZMod.inv_mul_eq_one_of_isUnit hu u).mpr rfl, map_one]
  have hne : χ u ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hmul2.symm)

/-- Multiplicative character orthogonality over `DirichletCharacter ℂ q` in conjugate form:
for `a, b : ℕ` with `Nat.Coprime a q` and `Nat.Coprime b q`,
`∑ χ, χ a * star (χ b) = if (a : ZMod q) = (b : ZMod q) then q.totient else 0`. -/
lemma sum_dirichletChar_mul_star {q : ℕ} [NeZero q] {a b : ℕ} (hb : Nat.Coprime b q) :
    (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * star (χ (b : ZMod q))) =
      if (b : ZMod q) = (a : ZMod q) then (q.totient : ℂ) else 0 := by
  have hbu : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hb
  have hterm : ∀ χ : DirichletCharacter ℂ q,
      χ (a : ZMod q) * star (χ (b : ZMod q)) = χ (b : ZMod q)⁻¹ * χ (a : ZMod q) := by
    intro χ; rw [dirichletChar_star_eq_inv χ hbu, mul_comm]
  rw [Finset.sum_congr rfl (fun χ _ => hterm χ)]
  exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hbu (a : ZMod q)

/-- **Character orthogonality on `(ZMod q)ˣ` in Parseval form:**
for any finite set `S ⊆ ℕ` of integers coprime to `q` and any `f : ℕ → ℂ`,
`∑ ψ : DirichletCharacter ℂ q, ‖∑ x ∈ S, f x * ψ x‖^2 = q.totient * ∑ w : ZMod q, ‖∑ x ∈ S with x ≡ w, f x‖^2`. -/
lemma dirichletChar_parseval_mod_q {q : ℕ} [NeZero q] (S : Finset ℕ)
    (hcop : ∀ x ∈ S, Nat.Coprime x q) (f : ℕ → ℂ) :
    (∑ ψ : DirichletCharacter ℂ q, ‖∑ x ∈ S, f x * ψ (x : ZMod q)‖ ^ 2) =
      (q.totient : ℝ) * ∑ w : ZMod q, ‖∑ x ∈ S.filter (fun (x : ℕ) => (x : ZMod q) = w), f x‖ ^ 2 := by
  -- Prove the equality in `ℂ` and take real parts.
  have hC :
      ((∑ ψ : DirichletCharacter ℂ q, ‖∑ x ∈ S, f x * ψ (x : ZMod q)‖ ^ 2 : ℝ) : ℂ) =
      (((q.totient : ℝ) * ∑ w : ZMod q, ‖∑ x ∈ S.filter (fun (x : ℕ) => (x : ZMod q) = w), f x‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    have hrew1 : (∑ ψ : DirichletCharacter ℂ q, ((‖∑ x ∈ S, f x * ψ (x : ZMod q)‖ : ℂ) ^ 2)) =
        ∑ ψ : DirichletCharacter ℂ q,
          (∑ x ∈ S, f x * ψ (x : ZMod q)) * star (∑ y ∈ S, f y * ψ (y : ZMod q)) :=
      Finset.sum_congr rfl (fun ψ _ => by rw [← Complex.ofReal_pow]; exact hnorm_sq _)
    have hrew2 : (∑ w : ZMod q, ((‖∑ x ∈ S.filter (fun (x : ℕ) => (x : ZMod q) = w), f x‖ : ℂ) ^ 2)) =
        ∑ w : ZMod q,
          (∑ x ∈ S.filter (fun (x : ℕ) => (x : ZMod q) = w), f x) *
            star (∑ y ∈ S.filter (fun (y : ℕ) => (y : ZMod q) = w), f y) :=
      Finset.sum_congr rfl (fun w _ => by rw [← Complex.ofReal_pow]; exact hnorm_sq _)
    rw [hrew1, hrew2]
    have hLHS :
        (∑ ψ : DirichletCharacter ℂ q,
          (∑ x ∈ S, f x * ψ (x : ZMod q)) * star (∑ y ∈ S, f y * ψ (y : ZMod q))) =
        ∑ x ∈ S, ∑ y ∈ S, f x * star (f y) *
          (∑ ψ : DirichletCharacter ℂ q, ψ (x : ZMod q) * star (ψ (y : ZMod q))) := by
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, star_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      refine Finset.sum_congr rfl (fun ψ _ => ?_)
      ring
    have hRHS :
        (q.totient : ℂ) * (∑ w : ZMod q,
          (∑ x ∈ S.filter (fun (x : ℕ) => (x : ZMod q) = w), f x) *
            star (∑ y ∈ S.filter (fun (y : ℕ) => (y : ZMod q) = w), f y)) =
        ∑ x ∈ S, ∑ y ∈ S, f x * star (f y) *
          (if (y : ZMod q) = (x : ZMod q) then (q.totient : ℂ) else 0) := by
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_eq_single (x : ZMod q)]
      · rw [if_pos rfl]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs <;> ring
      · intro w _ hw
        rw [if_neg (Ne.symm hw)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hLHS, hRHS]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y hy => ?_))
    rw [sum_dirichletChar_mul_star (hcop y hy)]
  exact Complex.ofReal_injective hC

/-- **Exact Additive-to-Multiplicative Parseval Modulo `q`:**
for `q ≥ 1` and any finite `S ⊆ ℕ` of integers coprime to `q`,
`∑_{h = 0}^{q - 1} ‖∑_{x ∈ S} f x * eC (h x / q)‖² = (q / φ(q)) * ∑_{ψ mod q} ‖∑_{x ∈ S} f x * ψ x‖²`. -/
lemma additive_to_multiplicative_parseval_mod_q {q : ℕ} [NeZero q] (S : Finset ℕ)
    (hcop : ∀ x ∈ S, Nat.Coprime x q) (f : ℕ → ℂ) :
    (∑ h ∈ Finset.range q, ‖∑ x ∈ S, f x * eC ((h : ℝ) * (x : ℝ) / (q : ℝ))‖ ^ 2) =
      ((q : ℝ) / (q.totient : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ q, ‖∑ x ∈ S, f x * ψ (x : ZMod q)‖ ^ 2 := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hphi_ne : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq1).ne'
  -- Step 1: Additive Parseval mod `q`.
  have hadd :
      (∑ h ∈ Finset.range q, ‖∑ x ∈ S, f x * eC ((h : ℝ) * (x : ℝ) / (q : ℝ))‖ ^ 2) =
      (q : ℝ) * ∑ w : ZMod q, ‖∑ x ∈ S.filter (fun (x : ℕ) => (x : ZMod q) = w), f x‖ ^ 2 := by
    have hC :
        ((∑ h ∈ Finset.range q, ‖∑ x ∈ S, f x * eC ((h : ℝ) * (x : ℝ) / (q : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        (((q : ℝ) * ∑ w : ZMod q, ‖∑ x ∈ S.filter (fun (x : ℕ) => (x : ZMod q) = w), f x‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      have hrew1 : (∑ h ∈ Finset.range q, ((‖∑ x ∈ S, f x * eC ((h : ℝ) * (x : ℝ) / (q : ℝ))‖ : ℂ) ^ 2)) =
          ∑ h ∈ Finset.range q,
            (∑ x ∈ S, f x * eC ((h : ℝ) * (x : ℝ) / (q : ℝ))) *
              star (∑ y ∈ S, f y * eC ((h : ℝ) * (y : ℝ) / (q : ℝ))) :=
        Finset.sum_congr rfl (fun h _ => by rw [← Complex.ofReal_pow]; exact hnorm_sq _)
      have hrew2 : (∑ w : ZMod q, ((‖∑ x ∈ S.filter (fun (x : ℕ) => (x : ZMod q) = w), f x‖ : ℂ) ^ 2)) =
          ∑ w : ZMod q,
            (∑ x ∈ S.filter (fun (x : ℕ) => (x : ZMod q) = w), f x) *
              star (∑ y ∈ S.filter (fun (y : ℕ) => (y : ZMod q) = w), f y) :=
        Finset.sum_congr rfl (fun w _ => by rw [← Complex.ofReal_pow]; exact hnorm_sq _)
      rw [hrew1, hrew2]
      have hLHS :
          (∑ h ∈ Finset.range q,
            (∑ x ∈ S, f x * eC ((h : ℝ) * (x : ℝ) / (q : ℝ))) *
              star (∑ y ∈ S, f y * eC ((h : ℝ) * (y : ℝ) / (q : ℝ)))) =
          ∑ x ∈ S, ∑ y ∈ S, f x * star (f y) *
            (∑ h ∈ Finset.range q, eC ((h : ℝ) * ((x : ℤ) - (y : ℤ) : ℤ) / (q : ℝ))) := by
        simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, star_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [show f x * eC ((h : ℝ) * (x : ℝ) / (q : ℝ)) *
              (star (eC ((h : ℝ) * (y : ℝ) / (q : ℝ))) * star (f y)) =
            f x * star (f y) * (eC ((h : ℝ) * (x : ℝ) / (q : ℝ)) *
              star (eC ((h : ℝ) * (y : ℝ) / (q : ℝ)))) by ring]
        congr 1
        rw [← eC_sub]
        congr 1
        push_cast; ring
      have hRHS :
          (q : ℂ) * (∑ w : ZMod q,
            (∑ x ∈ S.filter (fun (x : ℕ) => (x : ZMod q) = w), f x) *
              star (∑ y ∈ S.filter (fun (y : ℕ) => (y : ZMod q) = w), f y)) =
          ∑ x ∈ S, ∑ y ∈ S, f x * star (f y) *
            (if (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) then (q : ℂ) else 0) := by
        simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_eq_single (x : ZMod q)]
        · rw [if_pos rfl]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          have hiff : (y : ZMod q) = (x : ZMod q) ↔ (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := by
            have hx : ((x : ℤ) : ZMod q) = (x : ZMod q) := Int.cast_natCast x
            have hy : ((y : ℤ) : ZMod q) = (y : ZMod q) := Int.cast_natCast y
            rw [← hx, ← hy, ZMod.intCast_eq_intCast_iff_dvd_sub]
          by_cases h : (y : ZMod q) = (x : ZMod q)
          · rw [if_pos h, if_pos (hiff.mp h)]; ring
          · rw [if_neg h, if_neg (fun hd => h (hiff.mpr hd)), mul_zero]
        · intro w _ hw
          rw [if_neg (Ne.symm hw)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hLHS, hRHS]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      rw [sum_eC_div_eq hq1 ((x : ℤ) - (y : ℤ))]
    exact Complex.ofReal_injective hC
  rw [hadd, dirichletChar_parseval_mod_q S hcop f]
  field_simp [hphi_ne]

/-- Orthogonality of Dirichlet characters over `(ZMod k)ˣ`:
for `χ₁, χ₂ : DirichletCharacter ℂ k`,
`∑ a₀ : (ZMod k)ˣ, χ₁ a₀ * star (χ₂ a₀) = if χ₁ = χ₂ then k.totient else 0`. -/
lemma sum_units_dirichletChar_mul_star {k : ℕ} [NeZero k]
    (χ₁ χ₂ : DirichletCharacter ℂ k) :
    (∑ a₀ : (ZMod k)ˣ, χ₁ (a₀ : ZMod k) * star (χ₂ (a₀ : ZMod k))) =
      if χ₁ = χ₂ then (k.totient : ℂ) else 0 := by
  have hterm : ∀ a₀ : (ZMod k)ˣ,
      χ₁ (a₀ : ZMod k) * star (χ₂ (a₀ : ZMod k)) = (χ₁ * χ₂⁻¹) (a₀ : ZMod k) := by
    intro a₀
    rw [MulChar.mul_apply, dirichletChar_star_eq_inv χ₂ a₀.isUnit]
    congr 1
    have hmul : χ₂ (a₀ : ZMod k) * χ₂⁻¹ (a₀ : ZMod k) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply a₀.isUnit]
    have hmul2 : χ₂ (a₀ : ZMod k) * χ₂ (a₀ : ZMod k)⁻¹ = 1 := by
      rw [← map_mul, mul_comm, (ZMod.inv_mul_eq_one_of_isUnit a₀.isUnit (a₀ : ZMod k)).mpr rfl, map_one]
    have hne : χ₂ (a₀ : ZMod k) ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    exact mul_left_cancel₀ hne (hmul2.trans hmul.symm)
  rw [Finset.sum_congr rfl (fun a₀ _ => hterm a₀)]
  by_cases heq : χ₁ = χ₂
  · subst heq
    rw [if_pos rfl, mul_inv_cancel]
    have h1 : ∀ a₀ : (ZMod k)ˣ, (1 : DirichletCharacter ℂ k) (a₀ : ZMod k) = 1 := fun a₀ =>
      MulChar.one_apply a₀.isUnit
    rw [Finset.sum_congr rfl (fun a₀ _ => h1 a₀), Finset.sum_const, Finset.card_univ,
        ZMod.card_units_eq_totient k, nsmul_eq_mul, mul_one]
  · rw [if_neg heq]
    have hne1 : χ₁ * χ₂⁻¹ ≠ 1 := fun h => heq (eq_of_mul_inv_eq_one h)
    -- There exists a unit `u` with `(χ₁ * χ₂⁻¹) u ≠ 1`.
    have hex : ∃ u : (ZMod k)ˣ, (χ₁ * χ₂⁻¹) (u : ZMod k) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hne1
      ext u
      rw [MulChar.one_apply u.isUnit]
      exact hall u
    rcases hex with ⟨u, hu⟩
    refine eq_zero_of_mul_eq_self_left hu ?_
    rw [Finset.mul_sum]
    have hshift : ∀ a₀ : (ZMod k)ˣ,
        (χ₁ * χ₂⁻¹) (u : ZMod k) * (χ₁ * χ₂⁻¹) (a₀ : ZMod k) = (χ₁ * χ₂⁻¹) ((u * a₀ : (ZMod k)ˣ) : ZMod k) := by
      intro a₀; rw [Units.val_mul, map_mul]
    rw [Finset.sum_congr rfl (fun a₀ _ => hshift a₀)]
    exact Fintype.sum_bijective (fun a₀ => u * a₀) (Group.mulLeft_bijective u) _ _ (fun _ => rfl)

/-- **Combined Additive-to-Multiplicative Parseval Modulo `k * N` (`paper/main.tex` eq. `(eq:post-parseval)`):**
valid for ALL `k ≥ 1`, `N ≥ 1` (no coprimality between `k` and `N` needed!), cancelling `φ(k)` identically. -/
theorem combined_parseval_mod_kN {k N : ℕ} [NeZero k] [NeZero N]
    (A W : Finset ℕ)
    (hAcop : ∀ a ∈ A, Nat.Coprime a (k * N))
    (hWcop : ∀ w ∈ W, Nat.Coprime w (k * N))
    (g : ℕ → ℂ) (F : ℕ → ℕ → ℂ) :
    (∑ h ∈ Finset.range (k * N),
      ‖∑ a ∈ A, g a * eC (-((a : ℝ) * (h : ℝ) / (k : ℝ))) *
        ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ))‖ ^ 2) ≤
    (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ k, ∑ ψ : DirichletCharacter ℂ (k * N),
        ‖∑ a ∈ A, g a * χ (a : ZMod k) * ψ (a : ZMod (k * N)) *
          ∑ w ∈ W, F a w * ψ (w : ZMod (k * N))‖ ^ 2 := by
  haveI : NeZero (k * N) := ⟨mul_ne_zero (NeZero.ne k) (NeZero.ne N)⟩
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hphik_pos : (0 : ℝ) < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk1
  have hphik_ne : (k.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hk1).ne'
  -- Step 1: Split `a ∈ A` by `a₀ : (ZMod k)ˣ`, pull out `eC (-(a₀ h / k))`, apply Cauchy-Schwarz over `a₀`.
  have hstep1 :
      (∑ h ∈ Finset.range (k * N),
        ‖∑ a ∈ A, g a * eC (-((a : ℝ) * (h : ℝ) / (k : ℝ))) *
          ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ))‖ ^ 2) ≤
      (k.totient : ℝ) * ∑ a₀ : (ZMod k)ˣ, ∑ h ∈ Finset.range (k * N),
        ‖∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
          g a * ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ))‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum (fun h _ => ?_)
    -- Partition `A` by `(a : ZMod k) = a₀` (all `a ∈ A` are coprime to `k`).
    have hpart :
        (∑ a ∈ A, g a * eC (-((a : ℝ) * (h : ℝ) / (k : ℝ))) *
          ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ))) =
        ∑ a₀ : (ZMod k)ˣ, eC (-(((a₀ : ZMod k).val : ℝ) * (h : ℝ) / (k : ℝ))) *
          ∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
            g a * ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)) := by
      -- For each `a ∈ A`, `(a : ZMod k)` is a unit.
      have hfib := Finset.sum_fiberwise_of_maps_to (s := A) (t := (Finset.univ : Finset (ZMod k)ˣ))
        (g := fun a => if hcop_k : Nat.Coprime a k then ZMod.unitOfCoprime a hcop_k else 1)
        (f := fun a => g a * eC (-((a : ℝ) * (h : ℝ) / (k : ℝ))) *
          ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)))
        (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl (fun a₀ _ => ?_)
      have hfilt : A.filter (fun a => (if hcop_k : Nat.Coprime a k then ZMod.unitOfCoprime a hcop_k else 1) = a₀) =
          A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)) := by
        ext a; simp only [Finset.mem_filter]
        refine and_congr_right (fun ha => ?_)
        have hck : Nat.Coprime a k := (Nat.coprime_mul_iff_right.mp (hAcop a ha)).1
        rw [dif_pos hck, Units.ext_iff, ZMod.coe_unitOfCoprime]
      rw [hfilt, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha_eq : (a : ZMod k) = (a₀ : ZMod k) := (Finset.mem_filter.mp ha).2
      have hdvd : (k : ℤ) ∣ ((a : ℤ) - (((a₀ : ZMod k).val : ℕ) : ℤ)) := by
        have h1 : (((((a₀ : ZMod k).val : ℕ) : ℤ)) : ZMod k) = ((a : ℤ) : ZMod k) := by
          rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ha_eq]
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
      have heC_eq : eC (-((a : ℝ) * (h : ℝ) / (k : ℝ))) =
          eC (-(((a₀ : ZMod k).val : ℝ) * (h : ℝ) / (k : ℝ))) := by
        rcases hdvd with ⟨m, hm⟩
        have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne k)
        have hdiff : -((a : ℝ) * (h : ℝ) / (k : ℝ)) =
            -(((a₀ : ZMod k).val : ℝ) * (h : ℝ) / (k : ℝ)) + (((-m * (h : ℤ) : ℤ) : ℝ)) := by
          have hmR : (a : ℝ) - ((a₀ : ZMod k).val : ℝ) = (k : ℝ) * (m : ℝ) := by exact_mod_cast hm
          have hmul : ((a : ℝ) - ((a₀ : ZMod k).val : ℝ)) * (h : ℝ) = (k : ℝ) * (m : ℝ) * (h : ℝ) := by rw [hmR]
          push_cast; field_simp [hkr]; linarith
        rw [hdiff, eC_add, eC_int, mul_one]
      rw [heC_eq]; ring
    rw [hpart]
    -- Apply Cauchy-Schwarz over `a₀ : (ZMod k)ˣ` (`card = k.totient`).
    have hcs :
        ‖∑ a₀ : (ZMod k)ˣ, eC (-(((a₀ : ZMod k).val : ℝ) * (h : ℝ) / (k : ℝ))) *
          ∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
            g a * ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ))‖ ^ 2 ≤
        ((Finset.univ : Finset (ZMod k)ˣ).card : ℝ) *
          ∑ a₀ : (ZMod k)ˣ, ‖eC (-(((a₀ : ZMod k).val : ℝ) * (h : ℝ) / (k : ℝ))) *
            ∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
              g a * ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ))‖ ^ 2 := by
      have h1 := norm_sum_le (Finset.univ : Finset (ZMod k)ˣ)
        (fun a₀ => eC (-(((a₀ : ZMod k).val : ℝ) * (h : ℝ) / (k : ℝ))) *
          ∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
            g a * ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)))
      have h2 := sq_le_sq' (by linarith [norm_nonneg (∑ a₀ : (ZMod k)ˣ,
        eC (-(((a₀ : ZMod k).val : ℝ) * (h : ℝ) / (k : ℝ))) *
          ∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
            g a * ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)))]) h1
      exact h2.trans (re2_sq_sum_le_card_mul_sum_sq _ _)
    rw [Finset.card_univ, ZMod.card_units_eq_totient k] at hcs
    refine hcs.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl (fun a₀ _ => ?_)
    rw [norm_mul, norm_eC, one_mul]
  -- Step 2: Apply `additive_to_multiplicative_parseval_mod_q` at `q = k * N` for each fixed `a₀`.
  let Pset : Finset ℕ := (A ×ˢ W).image (fun p => p.1 * p.2)
  have hPcop : ∀ x ∈ Pset, Nat.Coprime x (k * N) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨a, w⟩, haw, rfl⟩
    exact Nat.Coprime.mul_left (hAcop a (Finset.mem_product.mp haw).1) (hWcop w (Finset.mem_product.mp haw).2)
  have hstep2 : ∀ a₀ : (ZMod k)ˣ,
      (∑ h ∈ Finset.range (k * N),
        ‖∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
          g a * ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ))‖ ^ 2) =
      (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ (k * N),
          ‖∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
            g a * ψ (a : ZMod (k * N)) * ∑ w ∈ W, F a w * ψ (w : ZMod (k * N))‖ ^ 2 := by
    intro a₀
    let coeff : ℕ → ℂ := fun x =>
      ∑ p ∈ (A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)) ×ˢ W).filter (fun p => p.1 * p.2 = x),
        g p.1 * F p.1 p.2
    have hrew_add : ∀ h : ℕ,
        (∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
          g a * ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ))) =
        ∑ x ∈ Pset, coeff x * eC ((h : ℝ) * (x : ℝ) / ((k * N : ℕ) : ℝ)) := by
      intro h
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)) ×ˢ W)
        (t := Pset) (g := fun p => p.1 * p.2)
        (f := fun p => g p.1 * F p.1 p.2 * eC ((h : ℝ) * ((p.1 * p.2 : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)))
        (fun p hp => Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1, (Finset.mem_product.mp hp).2⟩, rfl⟩)
      calc
        (∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
            g a * ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)))
            = ∑ p ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)) ×ˢ W,
                g p.1 * F p.1 p.2 * eC ((h : ℝ) * ((p.1 * p.2 : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)) := by
              rw [Finset.sum_product]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w _ => by ring)
        _ = ∑ x ∈ Pset, ∑ p ∈ (A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)) ×ˢ W).filter (fun p => p.1 * p.2 = x),
              g p.1 * F p.1 p.2 * eC ((h : ℝ) * ((p.1 * p.2 : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)) := hfib.symm
        _ = ∑ x ∈ Pset, coeff x * eC ((h : ℝ) * (x : ℝ) / ((k * N : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              dsimp only [coeff]; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
    have hrew_mul : ∀ ψ : DirichletCharacter ℂ (k * N),
        (∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
          g a * ψ (a : ZMod (k * N)) * ∑ w ∈ W, F a w * ψ (w : ZMod (k * N))) =
        ∑ x ∈ Pset, coeff x * ψ (x : ZMod (k * N)) := by
      intro ψ
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)) ×ˢ W)
        (t := Pset) (g := fun p => p.1 * p.2)
        (f := fun p => g p.1 * F p.1 p.2 * ψ ((p.1 * p.2 : ℕ) : ZMod (k * N)))
        (fun p hp => Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1, (Finset.mem_product.mp hp).2⟩, rfl⟩)
      calc
        (∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
            g a * ψ (a : ZMod (k * N)) * ∑ w ∈ W, F a w * ψ (w : ZMod (k * N)))
            = ∑ p ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)) ×ˢ W,
                g p.1 * F p.1 p.2 * ψ ((p.1 * p.2 : ℕ) : ZMod (k * N)) := by
              rw [Finset.sum_product]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun w _ => ?_)
              rw [Nat.cast_mul, map_mul]; ring
        _ = ∑ x ∈ Pset, ∑ p ∈ (A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)) ×ˢ W).filter (fun p => p.1 * p.2 = x),
              g p.1 * F p.1 p.2 * ψ ((p.1 * p.2 : ℕ) : ZMod (k * N)) := hfib.symm
        _ = ∑ x ∈ Pset, coeff x * ψ (x : ZMod (k * N)) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              dsimp only [coeff]; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
    simp_rw [hrew_add, hrew_mul]
    exact additive_to_multiplicative_parseval_mod_q Pset hPcop coeff
  -- Step 3: Expand `1_{a ≡ a₀ (mod k)}` via characters `χ mod k` and sum over `a₀`, cancelling `φ(k)`!
  have hstep3 : ∀ ψ : DirichletCharacter ℂ (k * N),
      (k.totient : ℝ) * ∑ a₀ : (ZMod k)ˣ,
        ‖∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
          g a * ψ (a : ZMod (k * N)) * ∑ w ∈ W, F a w * ψ (w : ZMod (k * N))‖ ^ 2 =
      ∑ χ : DirichletCharacter ℂ k,
        ‖∑ a ∈ A, g a * χ (a : ZMod k) * ψ (a : ZMod (k * N)) *
          ∑ w ∈ W, F a w * ψ (w : ZMod (k * N))‖ ^ 2 := by
    intro ψ
    let hA : ℕ → ℂ := fun a => g a * ψ (a : ZMod (k * N)) * ∑ w ∈ W, F a w * ψ (w : ZMod (k * N))
    have hC :
        (((k.totient : ℝ) * ∑ a₀ : (ZMod k)ˣ,
          ‖∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)), hA a‖ ^ 2 : ℝ) : ℂ) =
        ((∑ χ : DirichletCharacter ℂ k, ‖∑ a ∈ A, hA a * χ (a : ZMod k)‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      have hrew1 : (∑ a₀ : (ZMod k)ˣ, ((‖∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)), hA a‖ : ℂ) ^ 2)) =
          ∑ a₀ : (ZMod k)ˣ,
            (∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)), hA a) *
              star (∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)), hA a) :=
        Finset.sum_congr rfl (fun a₀ _ => by rw [← Complex.ofReal_pow]; exact hnorm_sq _)
      have hrew2 : (∑ χ : DirichletCharacter ℂ k, ((‖∑ a ∈ A, hA a * χ (a : ZMod k)‖ : ℂ) ^ 2)) =
          ∑ χ : DirichletCharacter ℂ k,
            (∑ a ∈ A, hA a * χ (a : ZMod k)) * star (∑ a ∈ A, hA a * χ (a : ZMod k)) :=
        Finset.sum_congr rfl (fun χ _ => by rw [← Complex.ofReal_pow]; exact hnorm_sq _)
      rw [hrew1, hrew2]
      -- Expand each `a₀` sum via `1_{a ≡ a₀} = φ(k)⁻¹ ∑ χ, star (χ a₀) * χ a`.
      have hexpand : ∀ a₀ : (ZMod k)ˣ,
          (∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)), hA a) =
          (k.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ k,
            star (χ (a₀ : ZMod k)) * (∑ a ∈ A, hA a * χ (a : ZMod k)) := by
        intro a₀
        rw [Finset.sum_filter, Finset.mul_sum]
        conv_rhs =>
          arg 2; ext χ
          rw [Finset.mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        have hrew : (∑ χ : DirichletCharacter ℂ k,
            (k.totient : ℂ)⁻¹ * (star (χ (a₀ : ZMod k)) * (hA a * χ (a : ZMod k)))) =
            (k.totient : ℂ)⁻¹ * hA a *
              (∑ χ : DirichletCharacter ℂ k, χ (a₀ : ZMod k)⁻¹ * χ (a : ZMod k)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun χ _ => ?_)
          rw [dirichletChar_star_eq_inv χ a₀.isUnit]; ring
        rw [hrew, DirichletCharacter.sum_char_inv_mul_char_eq ℂ a₀.isUnit (a : ZMod k)]
        by_cases heq : (a : ZMod k) = (a₀ : ZMod k)
        · rw [if_pos heq, if_pos heq.symm]
          field_simp [hphik_ne]
        · rw [if_neg heq, if_neg (Ne.symm heq), mul_zero]
      let T : DirichletCharacter ℂ k → ℂ := fun χ => ∑ a ∈ A, hA a * χ (a : ZMod k)
      have hLHS :
          (k.totient : ℂ) * ∑ a₀ : (ZMod k)ˣ,
            (∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)), hA a) *
              star (∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)), hA a) =
          (k.totient : ℂ)⁻¹ * ∑ χ₁ : DirichletCharacter ℂ k, ∑ χ₂ : DirichletCharacter ℂ k,
            T χ₁ * star (T χ₂) *
              (∑ a₀ : (ZMod k)ˣ, χ₂ (a₀ : ZMod k) * star (χ₁ (a₀ : ZMod k))) := by
        simp_rw [hexpand]
        have hstar_inv : star ((k.totient : ℂ)⁻¹) = (k.totient : ℂ)⁻¹ := by
          rw [star_inv₀, Complex.star_def, Complex.conj_natCast]
        have hinner : ∀ a₀ : (ZMod k)ˣ,
            ((k.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ k, star (χ (a₀ : ZMod k)) * T χ) *
              star ((k.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ k, star (χ (a₀ : ZMod k)) * T χ) =
            ((k.totient : ℂ)⁻¹ * (k.totient : ℂ)⁻¹) *
              ∑ χ₁ : DirichletCharacter ℂ k, ∑ χ₂ : DirichletCharacter ℂ k,
                T χ₁ * star (T χ₂) * (χ₂ (a₀ : ZMod k) * star (χ₁ (a₀ : ZMod k))) := by
          intro a₀
          rw [star_mul, hstar_inv, star_sum]
          have h1 : ((k.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ k, star (χ (a₀ : ZMod k)) * T χ) *
              ((∑ χ : DirichletCharacter ℂ k, star (star (χ (a₀ : ZMod k)) * T χ)) * (k.totient : ℂ)⁻¹) =
              ((k.totient : ℂ)⁻¹ * (k.totient : ℂ)⁻¹) *
              ((∑ χ : DirichletCharacter ℂ k, star (χ (a₀ : ZMod k)) * T χ) *
               (∑ χ : DirichletCharacter ℂ k, star (star (χ (a₀ : ZMod k)) * T χ))) := by ring
          rw [h1]; congr 1
          simp_rw [Finset.sum_mul, Finset.mul_sum, star_mul, star_star]
          refine Finset.sum_congr rfl (fun χ₁ _ => Finset.sum_congr rfl (fun χ₂ _ => by ring))
        rw [Finset.sum_congr rfl (fun a₀ _ => hinner a₀), ← Finset.mul_sum,
            ← mul_assoc (k.totient : ℂ), ← mul_assoc (k.totient : ℂ),
            mul_inv_cancel₀ hphik_ne, one_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun χ₁ _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun χ₂ _ => ?_)
        rw [Finset.mul_sum]
      rw [hLHS]
      have horth :
          (∑ χ₁ : DirichletCharacter ℂ k, ∑ χ₂ : DirichletCharacter ℂ k,
            T χ₁ * star (T χ₂) *
              (∑ a₀ : (ZMod k)ˣ, χ₂ (a₀ : ZMod k) * star (χ₁ (a₀ : ZMod k)))) =
          (k.totient : ℂ) * ∑ χ : DirichletCharacter ℂ k, T χ * star (T χ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun χ₁ _ => ?_)
        rw [Finset.sum_eq_single χ₁]
        · rw [sum_units_dirichletChar_mul_star χ₁ χ₁, if_pos rfl]; ring
        · intro χ₂ _ hne
          rw [sum_units_dirichletChar_mul_star χ₂ χ₁, if_neg hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [horth, ← mul_assoc, inv_mul_cancel₀ hphik_ne, one_mul]
    have hR := Complex.ofReal_injective hC
    refine hR.trans (Finset.sum_congr rfl (fun χ _ => ?_))
    congr 2
    refine Finset.sum_congr rfl (fun a _ => ?_)
    dsimp only [hA]; ring
  calc
    (∑ h ∈ Finset.range (k * N),
      ‖∑ a ∈ A, g a * eC (-((a : ℝ) * (h : ℝ) / (k : ℝ))) *
        ∑ w ∈ W, F a w * eC ((h : ℝ) * ((a * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ))‖ ^ 2)
        ≤ (k.totient : ℝ) * ∑ a₀ : (ZMod k)ˣ,
            (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
              ∑ ψ : DirichletCharacter ℂ (k * N),
                ‖∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
                  g a * ψ (a : ZMod (k * N)) * ∑ w ∈ W, F a w * ψ (w : ZMod (k * N))‖ ^ 2 := by
          refine hstep1.trans (le_of_eq ?_)
          congr 1; exact Finset.sum_congr rfl (fun a₀ _ => hstep2 a₀)
    _ = (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
          ∑ ψ : DirichletCharacter ℂ (k * N),
            ((k.totient : ℝ) * ∑ a₀ : (ZMod k)ˣ,
              ‖∑ a ∈ A.filter (fun (a : ℕ) => (a : ZMod k) = (a₀ : ZMod k)),
                g a * ψ (a : ZMod (k * N)) * ∑ w ∈ W, F a w * ψ (w : ZMod (k * N))‖ ^ 2) := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (k.totient : ℝ), mul_assoc]
          congr 1
          rw [Finset.sum_comm, Finset.mul_sum]
    _ = (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ k, ∑ ψ : DirichletCharacter ℂ (k * N),
            ‖∑ a ∈ A, g a * χ (a : ZMod k) * ψ (a : ZMod (k * N)) *
              ∑ w ∈ W, F a w * ψ (w : ZMod (k * N))‖ ^ 2 := by
          congr 1
          rw [Finset.sum_congr rfl (fun ψ _ => hstep3 ψ), Finset.sum_comm]

end CombinedParseval

/-! ## Section 4: Lemma 2.3 (Band Extraction, Region 1 Orthogonality, and Region 2 Count) -/

section Lemma23Bands

/-- Product set of the first 25 bands `A_N' = {∏_{i < 25} p_i : p_i ∈ P_i^N}` (`paper/main.tex` line 311). -/
def omega27MarkSet25 (N : ℕ) (L : ℝ) : Finset ℕ :=
  (Fintype.piFinset (fun i : Fin 25 => omega27Band N L ⟨i.1, by omega⟩)).image
    (fun p => ∏ i : Fin 25, p i)

/-- Helper: split a product over `Fin 26` into its top coordinate `25` and the first `25` coordinates. -/
private lemma fin26_prod_split (p : Fin 26 → ℕ) :
    (∏ i : Fin 26, p i) = p ⟨25, by omega⟩ * ∏ i : Fin 25, p ⟨i.1, by omega⟩ := by
  rw [Fin.prod_univ_castSucc, mul_comm]
  rfl

/-- Exact factorization of the 26-band mark set `A_N = P_{25}^N · A_N'` when bands are pairwise disjoint. -/
lemma sum_omega27MarkSet_split {N : ℕ} {L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (f : ℕ → ℂ) :
    (∑ a ∈ omega27MarkSet N L, f a) =
      ∑ p ∈ omega27Band N L ⟨25, by omega⟩, ∑ a' ∈ omega27MarkSet25 N L, f (p * a') := by
  let S26 := Fintype.piFinset (fun i : Fin 26 => omega27Band N L i)
  let S25 := Fintype.piFinset (fun i : Fin 25 => omega27Band N L ⟨i.1, by omega⟩)
  have hinj26 := prod_omega27Band_injOn hP_disj
  have hinj25 : Set.InjOn (fun q : Fin 25 → ℕ => ∏ i : Fin 25, q i) (S25 : Set (Fin 25 → ℕ)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hq₁' := Fintype.mem_piFinset.mp hq₁
    have hq₂' := Fintype.mem_piFinset.mp hq₂
    funext i
    have hpr : Nat.Prime (q₁ i) := (mem_omega27Band_iff.mp (hq₁' i)).1
    have hdvd : q₁ i ∣ ∏ j : Fin 25, q₂ j := by
      have heq' : ∏ j : Fin 25, q₁ j = ∏ j : Fin 25, q₂ j := heq
      rw [← heq']; exact Finset.dvd_prod_of_mem q₁ (Finset.mem_univ i)
    rcases (Prime.dvd_finset_prod_iff hpr.prime _).mp hdvd with ⟨j, _, hj⟩
    have hpr2 : Nat.Prime (q₂ j) := (mem_omega27Band_iff.mp (hq₂' j)).1
    have hval : q₁ i = q₂ j := (Nat.prime_dvd_prime_iff_eq hpr hpr2).mp hj
    have hij : i = j := by
      by_contra hne
      have hne26 : (⟨i.1, by omega⟩ : Fin 26) ≠ ⟨j.1, by omega⟩ := fun h =>
        hne (Fin.ext (by simpa using congrArg Fin.val h))
      exact Finset.disjoint_left.mp (hP_disj hne26) (hq₁' i) (hval ▸ hq₂' j)
    subst hij; exact hval
  rw [show omega27MarkSet N L = S26.image (fun p => ∏ i : Fin 26, p i) from rfl,
      show omega27MarkSet25 N L = S25.image (fun q => ∏ i : Fin 25, q i) from rfl,
      Finset.sum_image (fun p hp q hq heq => hinj26 hp hq heq)]
  simp_rw [Finset.sum_image (fun p hp q hq heq => hinj25 hp hq heq)]
  -- Bijection between `S26` and `omega27Band N L 25 ×ˢ S25`.
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun (p : Fin 26 → ℕ) _ => (p ⟨25, by omega⟩, fun i : Fin 25 => p ⟨i.1, by omega⟩))
    (fun p hp => by
      have hp' := Fintype.mem_piFinset.mp hp
      exact Finset.mem_product.mpr ⟨hp' ⟨25, by omega⟩, Fintype.mem_piFinset.mpr (fun i => hp' ⟨i.1, by omega⟩)⟩)
    (fun p₁ _ p₂ _ heq => by
      rcases Prod.ext_iff.mp heq with ⟨hlast, hinit⟩
      funext i
      have hi26 : i.1 < 26 := i.2
      by_cases hi : i.1 < 25
      · exact congrFun hinit ⟨i.1, hi⟩
      · have h25 : i = ⟨25, by omega⟩ := Fin.ext (show i.1 = 25 by omega)
        rw [h25]; exact hlast)
    (fun ⟨p25, q⟩ hmem => by
      rcases Finset.mem_product.mp hmem with ⟨hp25, hq⟩
      have hq' := Fintype.mem_piFinset.mp hq
      let g : Fin 26 → ℕ := fun i => if h : i.1 < 25 then q ⟨i.1, h⟩ else p25
      refine ⟨g, Fintype.mem_piFinset.mpr (fun i => ?_), ?_⟩
      · dsimp only [g]
        have hi26 : i.1 < 26 := i.2
        split_ifs with h
        · exact hq' ⟨i.1, h⟩
        · have h25 : i = ⟨25, by omega⟩ := Fin.ext (show i.1 = 25 by omega)
          rw [h25]; exact hp25
      · ext
        · dsimp only [g]; rw [dif_neg (by omega)]
        · dsimp only [g]; rw [dif_pos (by omega)])
    (fun p _ => congrArg f (fin26_prod_split p))

/-- Reciprocal sum over the first 25 bands equals `∏_{i < 25} V_i^N ≤ 1`. -/
lemma sum_inv_omega27MarkSet25_le_one {N : ℕ} {L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_lt1 : ∀ i : Fin 26, omega27BandMass N L i < 1) :
    (∑ a' ∈ omega27MarkSet25 N L, (a' : ℝ)⁻¹) ≤ 1 := by
  let S25 := Fintype.piFinset (fun i : Fin 25 => omega27Band N L ⟨i.1, by omega⟩)
  have hinj25 : Set.InjOn (fun q : Fin 25 → ℕ => ∏ i : Fin 25, q i) (S25 : Set (Fin 25 → ℕ)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hq₁' := Fintype.mem_piFinset.mp hq₁
    have hq₂' := Fintype.mem_piFinset.mp hq₂
    funext i
    have hpr : Nat.Prime (q₁ i) := (mem_omega27Band_iff.mp (hq₁' i)).1
    have hdvd : q₁ i ∣ ∏ j : Fin 25, q₂ j := by
      have heq' : ∏ j : Fin 25, q₁ j = ∏ j : Fin 25, q₂ j := heq
      rw [← heq']; exact Finset.dvd_prod_of_mem q₁ (Finset.mem_univ i)
    rcases (Prime.dvd_finset_prod_iff hpr.prime _).mp hdvd with ⟨j, _, hj⟩
    have hpr2 : Nat.Prime (q₂ j) := (mem_omega27Band_iff.mp (hq₂' j)).1
    have hval : q₁ i = q₂ j := (Nat.prime_dvd_prime_iff_eq hpr hpr2).mp hj
    have hij : i = j := by
      by_contra hne
      have hne26 : (⟨i.1, by omega⟩ : Fin 26) ≠ ⟨j.1, by omega⟩ := fun h =>
        hne (Fin.ext (by simpa using congrArg Fin.val h))
      exact Finset.disjoint_left.mp (hP_disj hne26) (hq₁' i) (hval ▸ hq₂' j)
    subst hij; exact hval
  rw [show omega27MarkSet25 N L = S25.image (fun q => ∏ i : Fin 25, q i) from rfl,
      Finset.sum_image (fun p hp q hq heq => hinj25 hp hq heq)]
  have hprod : (∑ q ∈ S25, ((∏ i : Fin 25, q i : ℕ) : ℝ)⁻¹) =
      ∏ i : Fin 25, omega27BandMass N L ⟨i.1, by omega⟩ := by
    have h1 : ∀ q ∈ S25, ((∏ i : Fin 25, q i : ℕ) : ℝ)⁻¹ = ∏ i : Fin 25, ((q i : ℝ)⁻¹) := by
      intro q _; push_cast; rw [Finset.prod_inv_distrib]
    rw [Finset.sum_congr rfl h1]
    exact (Finset.prod_univ_sum (fun i : Fin 25 => omega27Band N L ⟨i.1, by omega⟩)
      (fun (_ : Fin 25) (p : ℕ) => (p : ℝ)⁻¹)).symm
  rw [hprod]
  exact Finset.prod_le_one (fun i _ => Finset.sum_nonneg (fun p _ => by positivity))
    (fun i _ => le_of_lt (hV_lt1 ⟨i.1, by omega⟩))

/-- **Lemma 2.3 (Region 1 character orthogonality bound, unconditional):**
for `α ∈ 𝒞_N(M; B_α, Z)`, `β ∈ 𝒞_N(N₂; B_β, Z)` with `Z > k`, `M * N₂ ≤ C_X * N`,
`∑_{ψ mod kN} ‖S_α(ψ; t) * S_β(ψ; t)‖^2 ≤ C_R1 * φ(kN) * B_α^2 * B_β^2 * (M * N₂) * (log(4 M N₂ + 2))^3`. -/
theorem re2_lemma23_orthogonality_Salpha_Sbeta {N k : ℕ} [NeZero N] [NeZero k]
    {M N₂ Z B_α B_β C_X : ℝ} (hM : 1 ≤ M) (hN₂ : 1 ≤ N₂) (hBα : 0 ≤ B_α) (hBβ : 0 ≤ B_β)
    (hCX : 1 ≤ C_X) (hX_le : M * N₂ ≤ C_X * (N : ℝ)) (hZk : (k : ℝ) ≤ Z)
    {α β : ℕ → ℂ}
    (hα : InCoeffClass N M Z B_α α) (hβ : InCoeffClass N N₂ Z B_β β) (t : ℝ) :
    (∑ ψ : DirichletCharacter ℂ (k * N),
      ‖re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤
    (4 * C_X + 1) * 16 * 128 * ((k * N).totient : ℝ) * B_α ^ 2 * B_β ^ 2 *
      (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3 := by
  haveI : NeZero (k * N) := ⟨mul_ne_zero (NeZero.ne k) (NeZero.ne N)⟩
  let X : ℝ := M * N₂
  let X4 : ℕ := Nat.floor (4 * X)
  let boxM := Finset.Icc 1 (Nat.floor (2 * M))
  let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
  let S : Finset ℕ := (Finset.Icc 1 X4).filter (fun w => Nat.Coprime w (k * N))
  let f : ℕ → ℂ := fun w =>
    ∑ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w),
      α p.1 * β p.2 * ((w : ℂ) ^ (Complex.I * (t : ℂ)))
  have hprod_eq : ∀ ψ : DirichletCharacter ℂ (k * N),
      re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t =
        ∑ w ∈ S, f w * ψ (w : ZMod (k * N)) := by
    intro ψ
    unfold re2Sseq
    have hmul :
        (∑ m ∈ boxM, α m * ψ (m : ZMod (k * N)) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))) *
          (∑ n ∈ boxN2, β n * ψ (n : ZMod (k * N)) * ((n : ℂ) ^ (Complex.I * (t : ℂ)))) =
        ∑ p ∈ boxM ×ˢ boxN2,
          α p.1 * β p.2 * ((p.1 * p.2 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) *
            ψ ((p.1 * p.2 : ℕ) : ZMod (k * N)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl (fun ⟨m, n⟩ hmn => ?_)
      have hm1 : 0 < m := (Finset.mem_Icc.mp (Finset.mem_product.mp hmn).1).1
      have hn1 : 0 < n := (Finset.mem_Icc.mp (Finset.mem_product.mp hmn).2).1
      rw [cpow_I_mul_natCast_mul hm1 hn1 t, Nat.cast_mul, map_mul]; ring
    rw [hmul]
    -- Restrict `boxM ×ˢ boxN2` to pairs where `α p.1 * β p.2 ≠ 0` (then `p.1 * p.2 ∈ S`).
    let act := (boxM ×ˢ boxN2).filter (fun p => α p.1 ≠ 0 ∧ β p.2 ≠ 0)
    have hact : (∑ p ∈ boxM ×ˢ boxN2,
        α p.1 * β p.2 * ((p.1 * p.2 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) *
          ψ ((p.1 * p.2 : ℕ) : ZMod (k * N))) =
      ∑ p ∈ act, α p.1 * β p.2 * ((p.1 * p.2 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ)) *
        ψ ((p.1 * p.2 : ℕ) : ZMod (k * N)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      split_ifs with h
      · rfl
      · by_cases h1 : α p.1 = 0
        · simp [h1]
        · have h2 : β p.2 = 0 := by by_contra hn; exact h ⟨h1, hn⟩
          simp [h2]
    rw [hact]
    have hmaps : ∀ p ∈ act, p.1 * p.2 ∈ S := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmn, hαne, hβne⟩
      have hαp := hα.1 p.1 hαne
      have hβp := hβ.1 p.2 hβne
      have hm1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmn).1).1
      have hn1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmn).2).1
      have hle4X : ((p.1 * p.2 : ℕ) : ℝ) ≤ 4 * X := by
        push_cast; dsimp only [X]
        calc (p.1 : ℝ) * (p.2 : ℝ) ≤ (2 * M) * (2 * N₂) :=
              mul_le_mul hαp.2.1 hβp.2.1 (Nat.cast_nonneg _) (by linarith)
          _ = 4 * (M * N₂) := by ring
      have hcopk : Nat.Coprime (p.1 * p.2) k := by
        refine Nat.Coprime.mul_left ?_ ?_
        · refine Nat.coprime_of_dvd (fun q hq hq1 hqk => ?_)
          have hqZ : Z < (q : ℝ) := hαp.2.2.1 q hq hq1
          have hqk' : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne k)) hqk
          linarith
        · refine Nat.coprime_of_dvd (fun q hq hq2 hqk => ?_)
          have hqZ : Z < (q : ℝ) := hβp.2.2.1 q hq hq2
          have hqk' : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne k)) hqk
          linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hn1, Nat.le_floor hle4X⟩,
        Nat.Coprime.mul_right hcopk (Nat.Coprime.mul_left hαp.2.2.2 hβp.2.2.2)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    dsimp only [f]
    rw [Finset.sum_mul]
    have hfilt : (act.filter (fun p => p.1 * p.2 = w)) ⊆ ((boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w)) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    rw [Finset.sum_subset hfilt]
    · refine Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
    · intro p hp1 hp2
      have hnot : ¬ (α p.1 ≠ 0 ∧ β p.2 ≠ 0) := fun h =>
        hp2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1, h⟩, (Finset.mem_filter.mp hp1).2⟩)
      by_cases h1 : α p.1 = 0
      · simp [h1]
      · have h2 : β p.2 = 0 := by by_contra hn; exact hnot ⟨h1, hn⟩
        simp [h2]
  simp_rw [hprod_eq]
  rw [dirichletChar_parseval_mod_q S (fun w hw => (Finset.mem_filter.mp hw).2) f]
  -- Each residue class `w₀ mod (k * N)` contains at most `⌊4 C_X⌋ + 1 ≤ 4 C_X + 1` elements of `S ⊆ [1, X4]`.
  have hclass_card : ∀ w₀ : ZMod (k * N),
      ((S.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀)).card : ℝ) ≤ 4 * C_X + 1 := by
    intro w₀
    let T := S.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀)
    have hq_pos : 0 < k * N := Nat.pos_of_ne_zero (NeZero.ne (k * N))
    have hX4_le : X4 ≤ Nat.floor (4 * C_X) * (k * N) + (k * N - 1) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
      have hq_pos_R : (0 : ℝ) < ((k * N : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
      have h1 : (X4 : ℝ) ≤ 4 * C_X * ((k * N : ℕ) : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
        have hCN_nn : 0 ≤ 4 * C_X * (N : ℝ) := by positivity
        calc
          (X4 : ℝ) ≤ 4 * X := Nat.floor_le (by positivity)
          _ ≤ 4 * (C_X * (N : ℝ)) := by linarith
          _ = 1 * (4 * C_X * (N : ℝ)) := by ring
          _ ≤ (k : ℝ) * (4 * C_X * (N : ℝ)) := mul_le_mul_of_nonneg_right hk1 hCN_nn
          _ = 4 * C_X * ((k * N : ℕ) : ℝ) := by push_cast; ring
      have hfl : 4 * C_X < ((Nat.floor (4 * C_X) : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (X4 : ℝ) < (((Nat.floor (4 * C_X) + 1) * (k * N) : ℕ) : ℝ) := by
        have hmul : 4 * C_X * ((k * N : ℕ) : ℝ) < (((Nat.floor (4 * C_X) : ℕ) : ℝ) + 1) * ((k * N : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_right hfl hq_pos_R
        have hcast : (((Nat.floor (4 * C_X) + 1) * (k * N) : ℕ) : ℝ) =
            (((Nat.floor (4 * C_X) : ℕ) : ℝ) + 1) * ((k * N : ℕ) : ℝ) := by push_cast; ring
        linarith
      have h3 : X4 < (Nat.floor (4 * C_X) + 1) * (k * N) := by exact_mod_cast h2
      have h4 : (Nat.floor (4 * C_X) + 1) * (k * N) = Nat.floor (4 * C_X) * (k * N) + k * N := by ring
      omega
    -- Map `w ∈ T ↦ w / (k * N) ∈ range (⌊4 C_X⌋ + 1)` injectively!
    have hinj : Set.InjOn (fun w : ℕ => w / (k * N)) (T : Set ℕ) := by
      intro w₁ hw₁ w₂ hw₂ hdiv
      have hdiv' : w₁ / (k * N) = w₂ / (k * N) := hdiv
      have hm1 : w₁ % (k * N) = w₀.val := by
        have h := (Finset.mem_filter.mp hw₁).2
        rw [← h, ZMod.val_natCast]
      have hm2 : w₂ % (k * N) = w₀.val := by
        have h := (Finset.mem_filter.mp hw₂).2
        rw [← h, ZMod.val_natCast]
      have h1 := Nat.div_add_mod w₁ (k * N)
      have h2 := Nat.div_add_mod w₂ (k * N)
      rw [← h1, ← h2, hdiv', hm1, hm2]
    have himg : T.image (fun w => w / (k * N)) ⊆ Finset.range (Nat.floor (4 * C_X) + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
      have hw_le : w ≤ X4 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).2
      rw [Finset.mem_range]
      have hlt : w < (Nat.floor (4 * C_X) + 1) * (k * N) := by
        have h4 : (Nat.floor (4 * C_X) + 1) * (k * N) = Nat.floor (4 * C_X) * (k * N) + k * N := by ring
        omega
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hcard_le : T.card ≤ Nat.floor (4 * C_X) + 1 := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card himg).trans (by simp)
    have hfl_le : (Nat.floor (4 * C_X) : ℝ) ≤ 4 * C_X := Nat.floor_le (by positivity)
    have hcr : (T.card : ℝ) ≤ (Nat.floor (4 * C_X) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  -- Cauchy-Schwarz per residue class + partition of `S` back into `Finset.Icc 1 X4`.
  have hsum_w₀ :
      (∑ w₀ : ZMod (k * N), ‖∑ w ∈ S.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀), f w‖ ^ 2) ≤
      (4 * C_X + 1) * ∑ w ∈ S, ‖f w‖ ^ 2 := by
    have hcs : ∀ w₀ : ZMod (k * N),
        ‖∑ w ∈ S.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀), f w‖ ^ 2 ≤
        (4 * C_X + 1) * ∑ w ∈ S.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀), ‖f w‖ ^ 2 := by
      intro w₀
      have h1 := norm_sum_le (S.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀)) f
      have h2 := sq_le_sq' (by linarith [norm_nonneg (∑ w ∈ S.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀), f w)]) h1
      exact (h2.trans (re2_sq_sum_le_card_mul_sum_sq _ _)).trans
        (mul_le_mul_of_nonneg_right (hclass_card w₀) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    calc
      (∑ w₀ : ZMod (k * N), ‖∑ w ∈ S.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀), f w‖ ^ 2)
          ≤ ∑ w₀ : ZMod (k * N), (4 * C_X + 1) * ∑ w ∈ S.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀), ‖f w‖ ^ 2 :=
            Finset.sum_le_sum (fun w₀ _ => hcs w₀)
      _ = (4 * C_X + 1) * ∑ w₀ : ZMod (k * N), ∑ w ∈ S.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀), ‖f w‖ ^ 2 := by
            rw [Finset.mul_sum]
      _ = (4 * C_X + 1) * ∑ w ∈ S, ‖f w‖ ^ 2 := by
            congr 1
            exact Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset (ZMod (k * N))))
              (g := fun (w : ℕ) => (w : ZMod (k * N))) (f := fun w => ‖f w‖ ^ 2)
              (fun _ _ => Finset.mem_univ _)
  -- Pointwise divisor bound `‖f w‖ ≤ B_α * B_β * τ(w)`.
  have hf_bd : ∀ w ∈ S, ‖f w‖ ^ 2 ≤ B_α ^ 2 * B_β ^ 2 * (w.divisors.card : ℝ) ^ 2 := by
    intro w hw
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).1
    have hnorm : ‖f w‖ ≤ B_α * B_β * (w.divisors.card : ℝ) := by
      dsimp only [f]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w),
          ‖α p.1 * β p.2 * ((w : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ B_α * B_β := by
        intro p _
        rw [norm_mul, norm_mul, norm_cpow_I_mul_nat (by omega) t, mul_one]
        exact mul_le_mul (hα.2 p.1) (hβ.2 p.2) (norm_nonneg _) hBα
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hBα hBβ)
      -- Injection `p ↦ p.1 ∈ w.divisors`.
      have hinj : Set.InjOn Prod.fst (((boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w)) : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ hf1
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have hp1_pos : 0 < p₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1
        ext
        · exact hf1
        · exact Nat.eq_of_mul_eq_mul_left hp1_pos (h1.trans (h2.symm.trans (by rw [hf1])))
      have himg : ((boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w)).image Prod.fst ⊆ w.divisors := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
        exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, by omega⟩
      have hcard : ((boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w)).card ≤ w.divisors.card := by
        rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
      exact_mod_cast hcard
    have hsq := sq_le_sq' (by linarith [norm_nonneg (f w)]) hnorm
    linarith [show (B_α * B_β * (w.divisors.card : ℝ)) ^ 2 = B_α ^ 2 * B_β ^ 2 * (w.divisors.card : ℝ) ^ 2 by ring]
  have hdiv_sum : (∑ w ∈ S, ‖f w‖ ^ 2) ≤
      B_α ^ 2 * B_β ^ 2 * (16 * 128 * X * (Real.log (4 * X + 2)) ^ 3) := by
    have h1 : (∑ w ∈ S, ‖f w‖ ^ 2) ≤
        B_α ^ 2 * B_β ^ 2 * ∑ w ∈ Finset.Icc 1 X4, (w.divisors.card : ℝ) ^ 2 := by
      calc
        (∑ w ∈ S, ‖f w‖ ^ 2)
            ≤ ∑ w ∈ S, B_α ^ 2 * B_β ^ 2 * (w.divisors.card : ℝ) ^ 2 := Finset.sum_le_sum hf_bd
        _ = B_α ^ 2 * B_β ^ 2 * ∑ w ∈ S, (w.divisors.card : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ B_α ^ 2 * B_β ^ 2 * ∑ w ∈ Finset.Icc 1 X4, (w.divisors.card : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _))
                (by positivity)
    have hX4_ge1 : 1 ≤ X4 := Nat.le_floor (by
      have h1 : 1 ≤ M * N₂ := by nlinarith
      dsimp only [X]; norm_cast; linarith)
    have htau := re2_sum_divisor_sq_le hX4_ge1
    have hX4_r : (X4 : ℝ) ≤ 4 * X := Nat.floor_le (by positivity)
    have hlog_le : Real.log ((X4 : ℝ) + 2) ≤ Real.log (4 * X + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_nn : 0 ≤ Real.log ((X4 : ℝ) + 2) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (X4 : ℝ) from Nat.cast_nonneg _])
    have hcube : (Real.log ((X4 : ℝ) + 2)) ^ 3 ≤ (Real.log (4 * X + 2)) ^ 3 :=
      pow_le_pow_left₀ hlog_nn hlog_le 3
    have htau' : (∑ w ∈ Finset.Icc 1 X4, (w.divisors.card : ℝ) ^ 2) ≤
        16 * 128 * X * (Real.log (4 * X + 2)) ^ 3 := by
      calc
        (∑ w ∈ Finset.Icc 1 X4, (w.divisors.card : ℝ) ^ 2)
            ≤ 128 * (X4 : ℝ) * (Real.log ((X4 : ℝ) + 2)) ^ 3 := htau
        _ ≤ 128 * (4 * X) * (Real.log (4 * X + 2)) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hX4_r (by norm_num)) hcube (pow_nonneg hlog_nn 3) (by positivity)
        _ ≤ 16 * 128 * X * (Real.log (4 * X + 2)) ^ 3 := by
              have hnn : 0 ≤ X * (Real.log (4 * X + 2)) ^ 3 :=
                mul_nonneg (by positivity) (pow_nonneg (hlog_nn.trans hlog_le) 3)
              nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left htau' (by positivity))
  calc
    ((k * N).totient : ℝ) * ∑ w₀ : ZMod (k * N),
        ‖∑ w ∈ S.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀), f w‖ ^ 2
        ≤ ((k * N).totient : ℝ) * ((4 * C_X + 1) * (B_α ^ 2 * B_β ^ 2 * (16 * 128 * X * (Real.log (4 * X + 2)) ^ 3))) :=
          mul_le_mul_of_nonneg_left (hsum_w₀.trans (mul_le_mul_of_nonneg_left hdiv_sum (by positivity)))
            (Nat.cast_nonneg _)
    _ = (4 * C_X + 1) * 16 * 128 * ((k * N).totient : ℝ) * B_α ^ 2 * B_β ^ 2 *
          (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3 := by dsimp only [X]; ring

/-- Unique prime factorization fiber bound: for any `r : ℕ`, finite set `P` of primes,
and integer `w`, at most `r!` ordered tuples `f : Fin r → P` satisfy `∏ i, f i = w`. -/
lemma card_prime_tuple_prod_fiber_le_factorial (r : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (w : ℕ) :
    ((Fintype.piFinset (fun _ : Fin r => P)).filter (fun f => ∏ i : Fin r, f i = w)).card ≤
      Nat.factorial r := by
  set fib := (Fintype.piFinset (fun _ : Fin r => P)).filter (fun f => ∏ i : Fin r, f i = w)
  by_cases hne : fib.Nonempty
  · rcases hne with ⟨f₀, hf₀⟩
    have hf₀_mem : ∀ i : Fin r, f₀ i ∈ P := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf₀).1
    have hf₀_prod : ∏ i : Fin r, f₀ i = w := (Finset.mem_filter.mp hf₀).2
    -- Every `f ∈ fib` equals `fun i => f₀ (σ i)` for some permutation `σ : Equiv.Perm (Fin r)`.
    have hsub : fib ⊆ (Finset.univ : Finset (Equiv.Perm (Fin r))).image (fun σ => fun i => f₀ (σ i)) := by
      intro f hf
      have hf_mem : ∀ i : Fin r, f i ∈ P := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1
      have hf_prod : ∏ i : Fin r, f i = w := (Finset.mem_filter.mp hf).2
      -- Compare prime-factor lists via `Nat.primeFactorsList_unique`!
      have hperm1 : (List.ofFn f).Perm w.primeFactorsList :=
        Nat.primeFactorsList_unique (by rw [List.prod_ofFn, hf_prod]) (fun p hp => by
          rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; exact hP (f i) (hf_mem i))
      have hperm2 : (List.ofFn f₀).Perm w.primeFactorsList :=
        Nat.primeFactorsList_unique (by rw [List.prod_ofFn, hf₀_prod]) (fun p hp => by
          rcases List.mem_ofFn.mp hp with ⟨i, rfl⟩; exact hP (f₀ i) (hf₀_mem i))
      have hperm : (List.ofFn f).Perm (List.ofFn f₀) := hperm1.trans hperm2.symm
      -- Lift the list permutation to `σ : Equiv.Perm (Fin r)` with `f = fun i => f₀ (σ i)`.
      have hcount : ∀ x : ℕ, (Finset.univ.filter (fun i : Fin r => f i = x)).card =
          (Finset.univ.filter (fun i : Fin r => f₀ i = x)).card := by
        intro x
        have hcount_ofFn : ∀ g : Fin r → ℕ, (List.ofFn g).count x = (Finset.univ.filter (fun i : Fin r => g i = x)).card := by
          intro g
          rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
          have hpred : ((fun a : ℕ => a == x) ∘ g) = (fun i : Fin r => decide (g i = x)) := by
            funext i; by_cases h : g i = x <;> simp [Function.comp, h]
          rw [hpred, List.countP_eq_length_filter]
          have hnodup : ((List.finRange r).filter (fun i => decide (g i = x))).Nodup :=
            (List.nodup_finRange r).filter _
          rw [← List.toFinset_card_of_nodup hnodup]
          congr 1; ext i; simp
        rw [← hcount_ofFn f, ← hcount_ofFn f₀]
        exact hperm.count_eq x
      have hfib_equiv : ∀ x : ℕ,
          Nonempty ({i : Fin r // f i = x} ≃ {i : Fin r // f₀ i = x}) := fun x =>
        Fintype.card_eq.mp (by
          rw [Fintype.card_subtype, Fintype.card_subtype]; exact hcount x)
      let e_x : ∀ x : ℕ, {i : Fin r // f i = x} ≃ {i : Fin r // f₀ i = x} :=
        fun x => Classical.choice (hfib_equiv x)
      let σ : Equiv.Perm (Fin r) :=
        (Equiv.sigmaFiberEquiv f).symm.trans
          ((Equiv.sigmaCongrRight e_x).trans (Equiv.sigmaFiberEquiv f₀))
      refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, ?_⟩
      funext i
      change f₀ ((e_x (f i) ⟨i, rfl⟩).1) = f i
      exact (e_x (f i) ⟨i, rfl⟩).2
    calc
      fib.card ≤ ((Finset.univ : Finset (Equiv.Perm (Fin r))).image (fun σ => fun i => f₀ (σ i))).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin r))).card := Finset.card_image_le
      _ = Nat.factorial r := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- **Lemma 2.3(2) (Region 2 exceptional character count, 100% unconditional):**
for `1 ≤ k`, `1 ≤ N`, `1 ≤ P`, `2 * P ≤ k * N`, `A_s > 0`, `L ≥ 2`, setting
`r = ⌊log(k * N) / log(2 * P)⌋₊` (so `r ≥ 1` and `(2 * P)^r ≤ k * N < (2 * P)^(r + 1)`):
`(#E_χ(P, u) : ℝ) ≤ 2 * P * (4 * (r : ℝ) * L ^ (2 * A_s)) ^ r`
and hence `log (1 + #E_χ(P, u)) ≤ log (4 * P) + r * log (4 * r * L ^ (2 * A_s))`. -/
theorem re2_lemma23_region2_count {N k : ℕ} [NeZero N] [NeZero k]
    {L P u A_s : ℝ} (hL : 2 ≤ L) (hP1 : 1 ≤ P) (h2P_le : 2 * P ≤ ((k * N : ℕ) : ℝ))
    (_hAs : 0 < A_s) (hPk : (k : ℝ) < P) (χ : DirichletCharacter ℂ k) :
    let r : ℕ := Nat.floor (Real.log ((k * N : ℕ) : ℝ) / Real.log (2 * P))
    1 ≤ r ∧
    (r : ℝ) ≤ Real.log ((k * N : ℕ) : ℝ) / Real.log (2 * P) ∧
    ((re2ExceptionalChars N L k χ P u A_s).card : ℝ) ≤
      2 * P * (4 * (r : ℝ) * L ^ (2 * A_s)) ^ r := by
  haveI : NeZero (k * N) := ⟨mul_ne_zero (NeZero.ne k) (NeZero.ne N)⟩
  have h2P_gt1 : 1 < 2 * P := by linarith
  have hlog2P_pos : 0 < Real.log (2 * P) := Real.log_pos h2P_gt1
  have hq_pos : (0 : ℝ) < ((k * N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k * N)))
  set r : ℕ := Nat.floor (Real.log ((k * N : ℕ) : ℝ) / Real.log (2 * P))
  have hr_ge1 : 1 ≤ r := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hlog2P_pos, one_mul]
    exact Real.log_le_log (by positivity) h2P_le
  have hr_le : (r : ℝ) ≤ Real.log ((k * N : ℕ) : ℝ) / Real.log (2 * P) :=
    Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2P_pos))
  have hr_lt : Real.log ((k * N : ℕ) : ℝ) / Real.log (2 * P) < (r : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2Pr_le : (2 * P) ^ r ≤ ((k * N : ℕ) : ℝ) := by
    have h1 : (r : ℝ) * Real.log (2 * P) ≤ Real.log ((k * N : ℕ) : ℝ) :=
      (le_div_iff₀ hlog2P_pos).mp hr_le
    have h2 := Real.exp_le_exp.mpr h1
    rw [Real.exp_log hq_pos] at h2
    have h3 : Real.exp ((r : ℝ) * Real.log (2 * P)) = (2 * P) ^ r := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by positivity : 0 < 2 * P), Real.rpow_natCast]
    rwa [h3] at h2
  have hq_lt_2Pr1 : ((k * N : ℕ) : ℝ) < (2 * P) ^ (r + 1) := by
    have h1 : Real.log ((k * N : ℕ) : ℝ) < ((r : ℝ) + 1) * Real.log (2 * P) :=
      (div_lt_iff₀ hlog2P_pos).mp hr_lt
    have h2 := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log hq_pos] at h2
    have h3 : Real.exp (((r : ℝ) + 1) * Real.log (2 * P)) = (2 * P) ^ (r + 1) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by positivity : 0 < 2 * P)]
      have : ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [this, Real.rpow_natCast]
    rwa [h3] at h2
  refine ⟨hr_ge1, hr_le, ?_⟩
  let Pdyad : Finset ℕ := (omega27Band N L ⟨25, by omega⟩).filter (fun (p : ℕ) => P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P)
  have hPdyad_props : ∀ p ∈ Pdyad, Nat.Prime p ∧ Nat.Coprime p (k * N) ∧ P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hband, hlo, hhi⟩
    have hb := mem_omega27Band_iff.mp hband
    have hcopN : Nat.Coprime p N := hb.1.coprime_iff_not_dvd.mpr hb.2.1
    have hcopk : Nat.Coprime p k := hb.1.coprime_iff_not_dvd.mpr (fun hdvd => by
      have hle : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne k)) hdvd
      linarith)
    exact ⟨hb.1, Nat.Coprime.mul_right hcopk hcopN, hlo, hhi⟩
  -- Step 1: Markov's inequality on the `2r`-th moment, shifting by `χ` (bijection on `DirichletCharacter ℂ (k*N)`).
  let χlift : DirichletCharacter ℂ (k * N) := DirichletCharacter.changeLevel (Nat.dvd_mul_right k N) χ
  have hmarkov :
      ((re2ExceptionalChars N L k χ P u A_s).card : ℝ) * (L ^ (-A_s)) ^ (2 * r) ≤
      ∑ ψt : DirichletCharacter ℂ (k * N), ‖re2DyadicPrimeSum N L (k * N) ψt P u‖ ^ (2 * r) := by
    have h1 :
        ((re2ExceptionalChars N L k χ P u A_s).card : ℝ) * (L ^ (-A_s)) ^ (2 * r) ≤
        ∑ ψ ∈ re2ExceptionalChars N L k χ P u A_s,
          ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ (2 * r) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum (fun ψ hψ => ?_)
      have hgt : L ^ (-A_s) < ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ :=
        (Finset.mem_filter.mp hψ).2
      exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) (le_of_lt hgt) (2 * r)
    have h2 :
        (∑ ψ ∈ re2ExceptionalChars N L k χ P u A_s,
          ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ (2 * r)) ≤
        ∑ ψ : DirichletCharacter ℂ (k * N),
          ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ (2 * r) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => pow_nonneg (norm_nonneg _) _)
    have h3 :
        (∑ ψ : DirichletCharacter ℂ (k * N),
          ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ (2 * r)) =
        ∑ ψt : DirichletCharacter ℂ (k * N),
          ‖re2DyadicPrimeSum N L (k * N) ψt P u‖ ^ (2 * r) :=
      Fintype.sum_bijective (fun ψ => ψ * χlift) (Group.mulRight_bijective χlift) _ _ (fun _ => rfl)
    exact h1.trans (h2.trans (le_of_eq h3))
  -- Step 2: Expand `P_s(ψt)^r = ∑_{w ∈ S_w} c_w * ψt(w)` with `w < k * N` (zero wrap-around!).
  let S_w : Finset ℕ := (Finset.Icc 1 (k * N - 1)).filter (fun w => Nat.Coprime w (k * N))
  let c : ℕ → ℂ := fun w =>
    ∑ f ∈ (Fintype.piFinset (fun _ : Fin r => Pdyad)).filter (fun f => ∏ i : Fin r, f i = w),
      ∏ i : Fin r, (((f i : ℂ) ^ (Complex.I * (u : ℂ))) / (f i : ℂ))
  have hpow_eq : ∀ ψt : DirichletCharacter ℂ (k * N),
      (re2DyadicPrimeSum N L (k * N) ψt P u) ^ r = ∑ w ∈ S_w, c w * ψt (w : ZMod (k * N)) := by
    intro ψt
    unfold re2DyadicPrimeSum
    rw [Finset.sum_pow']
    have hterm : ∀ f ∈ Fintype.piFinset (fun _ : Fin r => Pdyad),
        (∏ i : Fin r, ψt ((f i : ℕ) : ZMod (k * N)) * ((f i : ℂ) ^ (Complex.I * (u : ℂ))) / (f i : ℂ)) =
        (∏ i : Fin r, (((f i : ℂ) ^ (Complex.I * (u : ℂ))) / (f i : ℂ))) *
          ψt ((∏ i : Fin r, f i : ℕ) : ZMod (k * N)) := by
      intro f _
      rw [Nat.cast_prod, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => by ring)
    rw [Finset.sum_congr rfl hterm]
    have hmaps : ∀ f ∈ Fintype.piFinset (fun _ : Fin r => Pdyad), (∏ i : Fin r, f i) ∈ S_w := by
      intro f hf
      have hf' := Fintype.mem_piFinset.mp hf
      have hpos : 1 ≤ ∏ i : Fin r, f i :=
        Finset.one_le_prod' (fun i _ => (hPdyad_props (f i) (hf' i)).1.one_le)
      have hlt : ((∏ i : Fin r, f i : ℕ) : ℝ) < (2 * P) ^ r := by
        push_cast
        have hlt_i : ∀ i : Fin r, (f i : ℝ) < 2 * P := fun i => (hPdyad_props (f i) (hf' i)).2.2.2
        have hr0 : (⟨0, by omega⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
        calc
          ∏ i : Fin r, (f i : ℝ) < ∏ _i : Fin r, (2 * P) :=
            Finset.prod_lt_prod (fun i _ => Nat.cast_pos.mpr (hPdyad_props (f i) (hf' i)).1.pos)
              (fun i _ => le_of_lt (hlt_i i))
              ⟨⟨0, by omega⟩, hr0, hlt_i ⟨0, by omega⟩⟩
          _ = (2 * P) ^ r := by simp
      have hlt_q : ∏ i : Fin r, f i < k * N := by exact_mod_cast lt_of_lt_of_le hlt h2Pr_le
      have hcop : Nat.Coprime (∏ i : Fin r, f i) (k * N) :=
        Nat.Coprime.prod_left (fun i _ => (hPdyad_props (f i) (hf' i)).2.1)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, by omega⟩, hcop⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    dsimp only [c]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun f hf => by rw [(Finset.mem_filter.mp hf).2])
  -- Step 3: Apply character orthogonality `dirichletChar_parseval_mod_q` with ZERO wrap-around!
  have hmoment :
      (∑ ψt : DirichletCharacter ℂ (k * N), ‖re2DyadicPrimeSum N L (k * N) ψt P u‖ ^ (2 * r)) =
      ((k * N).totient : ℝ) * ∑ w ∈ S_w, ‖c w‖ ^ 2 := by
    have hsq : ∀ ψt : DirichletCharacter ℂ (k * N),
        ‖re2DyadicPrimeSum N L (k * N) ψt P u‖ ^ (2 * r) =
          ‖∑ w ∈ S_w, c w * ψt (w : ZMod (k * N))‖ ^ 2 := by
      intro ψt
      rw [← hpow_eq ψt, norm_pow, ← pow_mul, show 2 * r = r * 2 by ring]
    simp_rw [hsq]
    rw [dirichletChar_parseval_mod_q S_w (fun w hw => (Finset.mem_filter.mp hw).2) c]
    congr 1
    -- Since `S_w ⊆ [1, k * N - 1]`, `w ↦ (w : ZMod (k * N))` is INJECTIVE on `S_w`!
    have hinj : Set.InjOn (fun w : ℕ => (w : ZMod (k * N))) (S_w : Set ℕ) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 : w₁ < k * N := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw₁).1).2
        have hq1 : 1 ≤ k * N := Nat.pos_of_ne_zero (NeZero.ne (k * N))
        omega
      have h2 : w₂ < k * N := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hw₂).1).2
        have hq1 : 1 ≤ k * N := Nat.pos_of_ne_zero (NeZero.ne (k * N))
        omega
      have hv1 : ((w₁ : ZMod (k * N)).val) = w₁ := ZMod.val_natCast_of_lt h1
      have hv2 : ((w₂ : ZMod (k * N)).val) = w₂ := ZMod.val_natCast_of_lt h2
      have heq' : (w₁ : ZMod (k * N)) = (w₂ : ZMod (k * N)) := heq
      rw [← hv1, ← hv2, heq']
    -- Every `w₀ : ZMod (k * N)` has at most 1 element of `S_w`, so the sum of squares equals `∑_{w ∈ S_w} ‖c w‖^2`.
    have hsum_single : ∀ w₀ : ZMod (k * N),
        ‖∑ w ∈ S_w.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀), c w‖ ^ 2 =
        ∑ w ∈ S_w.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀), ‖c w‖ ^ 2 := by
      intro w₀
      by_cases hne : (S_w.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀)).Nonempty
      · rcases hne with ⟨w₁, hw₁⟩
        have hsub : S_w.filter (fun (w : ℕ) => (w : ZMod (k * N)) = w₀) = {w₁} := by
          ext w; simp only [Finset.mem_singleton]
          constructor
          · intro hw
            exact hinj (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw₁).1
              ((Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hw₁).2.symm)
          · rintro rfl; exact hw₁
        rw [hsub, Finset.sum_singleton, Finset.sum_singleton]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    simp_rw [hsum_single]
    exact Finset.sum_fiberwise_of_maps_to (s := S_w) (t := (Finset.univ : Finset (ZMod (k * N))))
      (g := fun (w : ℕ) => (w : ZMod (k * N))) (f := fun w => ‖c w‖ ^ 2)
      (fun _ _ => Finset.mem_univ _)
  -- Step 4: Bound `∑_{w ∈ S_w} ‖c w‖^2 ≤ r! * (∑_{p ∈ Pdyad} 1/p^2)^r ≤ r! * (2 / P)^r`.
  have hcw_sum : (∑ w ∈ S_w, ‖c w‖ ^ 2) ≤ (Nat.factorial r : ℝ) * (2 / P) ^ r := by
    have hper_w : ∀ w ∈ S_w, ‖c w‖ ^ 2 ≤
        (Nat.factorial r : ℝ) *
          ∑ f ∈ (Fintype.piFinset (fun _ : Fin r => Pdyad)).filter (fun f => ∏ i : Fin r, f i = w),
            ∏ i : Fin r, ((1 : ℝ) / (f i : ℝ) ^ 2) := by
      intro w _
      dsimp only [c]
      have h1 := norm_sum_le ((Fintype.piFinset (fun _ : Fin r => Pdyad)).filter (fun f => ∏ i : Fin r, f i = w))
        (fun f => ∏ i : Fin r, (((f i : ℂ) ^ (Complex.I * (u : ℂ))) / (f i : ℂ)))
      have h2 := sq_le_sq' (by linarith [norm_nonneg (∑ f ∈ (Fintype.piFinset (fun _ : Fin r => Pdyad)).filter (fun f => ∏ i : Fin r, f i = w),
        ∏ i : Fin r, (((f i : ℂ) ^ (Complex.I * (u : ℂ))) / (f i : ℂ)))]) h1
      have hcs := h2.trans (re2_sq_sum_le_card_mul_sum_sq _ _)
      have hcard : (((Fintype.piFinset (fun _ : Fin r => Pdyad)).filter (fun f => ∏ i : Fin r, f i = w)).card : ℝ) ≤
          (Nat.factorial r : ℝ) := by
        exact_mod_cast card_prime_tuple_prod_fiber_le_factorial r Pdyad
          (fun p hp => (hPdyad_props p hp).1) w
      refine hcs.trans ?_
      refine mul_le_mul hcard (le_of_eq ?_) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
      refine Finset.sum_congr rfl (fun f hf => ?_)
      have hf' := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1
      rw [norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hp_pos : 0 < f i := (hPdyad_props (f i) (hf' i)).1.pos
      rw [norm_div, norm_cpow_I_mul_nat hp_pos u, Complex.norm_natCast, div_pow, one_pow]
    have hsum_all :
        (∑ w ∈ S_w, ∑ f ∈ (Fintype.piFinset (fun _ : Fin r => Pdyad)).filter (fun f => ∏ i : Fin r, f i = w),
          ∏ i : Fin r, ((1 : ℝ) / (f i : ℝ) ^ 2)) =
        (∑ p ∈ Pdyad, (1 : ℝ) / (p : ℝ) ^ 2) ^ r := by
      have hmaps : ∀ f ∈ Fintype.piFinset (fun _ : Fin r => Pdyad), (∏ i : Fin r, f i) ∈ S_w := by
        intro f hf
        have hf' := Fintype.mem_piFinset.mp hf
        have hpos : 1 ≤ ∏ i : Fin r, f i :=
          Finset.one_le_prod' (fun i _ => (hPdyad_props (f i) (hf' i)).1.one_le)
        have hlt : ((∏ i : Fin r, f i : ℕ) : ℝ) < (2 * P) ^ r := by
          push_cast
          have hlt_i : ∀ i : Fin r, (f i : ℝ) < 2 * P := fun i => (hPdyad_props (f i) (hf' i)).2.2.2
          calc ∏ i : Fin r, (f i : ℝ) < ∏ _i : Fin r, (2 * P) :=
                Finset.prod_lt_prod (fun i _ => Nat.cast_pos.mpr (hPdyad_props (f i) (hf' i)).1.pos)
                  (fun i _ => le_of_lt (hlt_i i))
                  ⟨⟨0, by omega⟩, Finset.mem_univ _, hlt_i ⟨0, by omega⟩⟩
            _ = (2 * P) ^ r := by simp
        have hlt_q : ∏ i : Fin r, f i < k * N := by exact_mod_cast lt_of_lt_of_le hlt h2Pr_le
        have hcop : Nat.Coprime (∏ i : Fin r, f i) (k * N) :=
          Nat.Coprime.prod_left (fun i _ => (hPdyad_props (f i) (hf' i)).2.1)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, by omega⟩, hcop⟩
      rw [Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_pow']
    have hPdyad_recip : (∑ p ∈ Pdyad, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 2 / P := by
      have hsub : Pdyad ⊆ Finset.Icc 1 (Nat.floor (2 * P)) := by
        intro p hp
        have hpr := hPdyad_props p hp
        exact Finset.mem_Icc.mpr ⟨hpr.1.one_le, Nat.le_floor (le_of_lt hpr.2.2.2)⟩
      have hcard : (Pdyad.card : ℝ) ≤ 2 * P := by
        have h1 : Pdyad.card ≤ Nat.floor (2 * P) :=
          (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
        exact (by exact_mod_cast h1 : (Pdyad.card : ℝ) ≤ (Nat.floor (2 * P) : ℝ)).trans
          (Nat.floor_le (by positivity))
      calc
        (∑ p ∈ Pdyad, (1 : ℝ) / (p : ℝ) ^ 2)
            ≤ ∑ _p ∈ Pdyad, (1 : ℝ) / P ^ 2 := Finset.sum_le_sum (fun p hp =>
                one_div_le_one_div_of_le (by positivity)
                  (sq_le_sq' (by linarith [(hPdyad_props p hp).2.2.1]) (hPdyad_props p hp).2.2.1))
        _ = (Pdyad.card : ℝ) * (1 / P ^ 2) := by simp
        _ ≤ (2 * P) * (1 / P ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 / P := by field_simp [ne_of_gt (by linarith : 0 < P)]
    calc
      (∑ w ∈ S_w, ‖c w‖ ^ 2)
          ≤ ∑ w ∈ S_w, (Nat.factorial r : ℝ) *
              ∑ f ∈ (Fintype.piFinset (fun _ : Fin r => Pdyad)).filter (fun f => ∏ i : Fin r, f i = w),
                ∏ i : Fin r, ((1 : ℝ) / (f i : ℝ) ^ 2) := Finset.sum_le_sum hper_w
      _ = (Nat.factorial r : ℝ) * (∑ p ∈ Pdyad, (1 : ℝ) / (p : ℝ) ^ 2) ^ r := by
            rw [← Finset.mul_sum, hsum_all]
      _ ≤ (Nat.factorial r : ℝ) * (2 / P) ^ r :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hPdyad_recip r)
              (Nat.cast_nonneg _)
  -- Step 5: Combine `φ(kN) ≤ kN < (2P)^(r+1)` and `r! ≤ r^r`!
  have hfac_le : (Nat.factorial r : ℝ) ≤ (r : ℝ) ^ r := by
    exact_mod_cast Nat.factorial_le_pow r
  have hphi_le : ((k * N).totient : ℝ) ≤ (2 * P) ^ (r + 1) :=
    (by exact_mod_cast Nat.totient_le (k * N) : ((k * N).totient : ℝ) ≤ ((k * N : ℕ) : ℝ)).trans
      (le_of_lt hq_lt_2Pr1)
  have hcomb :
      ((re2ExceptionalChars N L k χ P u A_s).card : ℝ) * (L ^ (-A_s)) ^ (2 * r) ≤
      2 * P * (4 * (r : ℝ)) ^ r := by
    calc
      ((re2ExceptionalChars N L k χ P u A_s).card : ℝ) * (L ^ (-A_s)) ^ (2 * r)
          ≤ ((k * N).totient : ℝ) * ((Nat.factorial r : ℝ) * (2 / P) ^ r) := by
            have h1 : ((re2ExceptionalChars N L k χ P u A_s).card : ℝ) * (L ^ (-A_s)) ^ (2 * r) ≤
                ((k * N).totient : ℝ) * ∑ w ∈ S_w, ‖c w‖ ^ 2 := hmarkov.trans (le_of_eq hmoment)
            exact h1.trans (mul_le_mul_of_nonneg_left hcw_sum (Nat.cast_nonneg _))
      _ ≤ (2 * P) ^ (r + 1) * ((r : ℝ) ^ r * (2 / P) ^ r) :=
            mul_le_mul hphi_le (mul_le_mul_of_nonneg_right hfac_le (by positivity))
              (by positivity) (by positivity)
      _ = 2 * P * (4 * (r : ℝ)) ^ r := by
            rw [pow_succ', mul_assoc, ← mul_assoc ((2 * P) ^ r), mul_comm ((2 * P) ^ r),
                mul_assoc ((r : ℝ) ^ r), ← mul_pow, ← mul_pow]
            have hP_ne : P ≠ 0 := by linarith
            have h4 : (2 * P) * (2 / P) = 4 := by field_simp [hP_ne]; ring
            rw [h4, mul_comm (r : ℝ) 4]
  have hLpow_pos : (0 : ℝ) < (L ^ (-A_s)) ^ (2 * r) := pow_pos (Real.rpow_pos_of_pos (by linarith) _) _
  have hLpow_inv : ((L ^ (-A_s)) ^ (2 * r))⁻¹ = (L ^ (2 * A_s)) ^ r := by
    rw [pow_mul, ← Real.rpow_natCast (L ^ (-A_s)) 2, ← Real.rpow_mul (by linarith : 0 ≤ L),
        ← inv_pow, ← Real.rpow_neg (by linarith : 0 ≤ L)]
    congr 2; ring
  calc
    ((re2ExceptionalChars N L k χ P u A_s).card : ℝ)
        = (((re2ExceptionalChars N L k χ P u A_s).card : ℝ) * (L ^ (-A_s)) ^ (2 * r)) *
            ((L ^ (-A_s)) ^ (2 * r))⁻¹ := by rw [mul_inv_cancel_right₀ (ne_of_gt hLpow_pos)]
    _ ≤ (2 * P * (4 * (r : ℝ)) ^ r) * (L ^ (2 * A_s)) ^ r := by
          rw [hLpow_inv] at *
          exact mul_le_mul_of_nonneg_right hcomb (by positivity)
    _ = 2 * P * (4 * (r : ℝ) * L ^ (2 * A_s)) ^ r := by rw [mul_assoc, ← mul_pow]

/-- Exact dyadic partition of the top band `P_{25}^N` into `J_P + 1` intervals `[P_j, 2 * P_j)`. -/
def topBandDyadCount (L : ℝ) : ℕ :=
  Nat.ceil (L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2) + 1

def topBandDyadP (L : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * Real.exp (L ^ omega27BandExp ⟨25, by omega⟩)

lemma sum_topBand_eq_dyadic_sum (N : ℕ) (L : ℝ) (_hL : 1 ≤ L) (f : ℕ → ℂ) :
    (∑ p ∈ omega27Band N L ⟨25, by omega⟩, f p) =
      ∑ j ∈ Finset.range (topBandDyadCount L),
        ∑ p ∈ (omega27Band N L ⟨25, by omega⟩).filter
          (fun (p : ℕ) => topBandDyadP L j ≤ (p : ℝ) ∧ (p : ℝ) < 2 * topBandDyadP L j), f p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let E := Real.exp (L ^ omega27BandExp ⟨25, by omega⟩)
  have hE_pos : 0 < E := Real.exp_pos _
  -- Map each `p ∈ P_{25}^N` to `j = ⌊log(p / E) / log 2⌋₊ ∈ range (topBandDyadCount L)`.
  let jOf : ℕ → ℕ := fun p => Nat.floor (Real.log ((p : ℝ) / E) / Real.log 2)
  have hmaps : ∀ p ∈ omega27Band N L ⟨25, by omega⟩, jOf p ∈ Finset.range (topBandDyadCount L) := by
    intro p hp
    have hb := mem_omega27Band_iff.mp hp
    have hdiv_gt1 : 1 < (p : ℝ) / E := (one_lt_div hE_pos).mpr hb.2.2.1
    have hdiv_le : (p : ℝ) / E ≤ E := by
      rw [div_le_iff₀ hE_pos]
      have hE2 : E * E = Real.exp (2 * L ^ omega27BandExp ⟨25, by omega⟩) := by
        dsimp only [E]; rw [← Real.exp_add]; congr 1; ring
      rw [hE2]; exact hb.2.2.2
    have hlog_le : Real.log ((p : ℝ) / E) ≤ L ^ omega27BandExp ⟨25, by omega⟩ := by
      calc Real.log ((p : ℝ) / E) ≤ Real.log E := Real.log_le_log (by linarith) hdiv_le
        _ = L ^ omega27BandExp ⟨25, by omega⟩ := Real.log_exp _
    have hq_le : Real.log ((p : ℝ) / E) / Real.log 2 ≤ L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2)
    rw [Finset.mem_range]
    unfold topBandDyadCount
    have h1 : (jOf p : ℝ) ≤ L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2 :=
      (Nat.floor_le (div_nonneg (Real.log_nonneg (le_of_lt hdiv_gt1)) (le_of_lt hlog2))).trans hq_le
    have h2 : (jOf p : ℝ) ≤ (Nat.ceil (L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2) : ℝ) :=
      h1.trans (Nat.le_ceil _)
    have h3 : jOf p ≤ Nat.ceil (L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2) := by exact_mod_cast h2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr ?_ (fun _ _ => rfl))
  ext p
  simp only [Finset.mem_filter]
  refine and_congr_right (fun hp => ?_)
  have hb := mem_omega27Band_iff.mp hp
  have hdiv_gt1 : 1 < (p : ℝ) / E := (one_lt_div hE_pos).mpr hb.2.2.1
  have hratio_nn : 0 ≤ Real.log ((p : ℝ) / E) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (le_of_lt hdiv_gt1)) (le_of_lt hlog2)
  have hpow : ∀ n : ℕ, Real.exp ((n : ℝ) * Real.log 2) = (2 : ℝ) ^ n := fun n => by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  constructor
  · rintro rfl
    have hlo := Nat.floor_le hratio_nn
    have hhi := Nat.lt_floor_add_one (Real.log ((p : ℝ) / E) / Real.log 2)
    constructor
    · have h1 : (jOf p : ℝ) * Real.log 2 ≤ Real.log ((p : ℝ) / E) := (le_div_iff₀ hlog2).mp hlo
      have h2 := Real.exp_le_exp.mpr h1
      rw [hpow, Real.exp_log (by linarith)] at h2
      unfold topBandDyadP; exact (le_div_iff₀ hE_pos).mp h2
    · have h1 : Real.log ((p : ℝ) / E) < ((jOf p : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hhi
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log (by linarith), show ((jOf p : ℝ) + 1) * Real.log 2 = ((jOf p + 1 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
          hpow, pow_succ'] at h2
      unfold topBandDyadP; have := (div_lt_iff₀ hE_pos).mp h2; linarith
  · rintro ⟨hlo, hhi⟩
    unfold topBandDyadP at hlo hhi
    have hlo' : (2 : ℝ) ^ j ≤ (p : ℝ) / E := (le_div_iff₀ hE_pos).mpr hlo
    have hhi' : (p : ℝ) / E < (2 : ℝ) ^ (j + 1) := by
      rw [pow_succ']; exact (div_lt_iff₀ hE_pos).mpr (by linarith)
    have h1 : (j : ℝ) ≤ Real.log ((p : ℝ) / E) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      have := Real.log_le_log (by positivity) hlo'
      rwa [Real.log_pow] at this
    have h2 : Real.log ((p : ℝ) / E) / Real.log 2 < (j : ℝ) + 1 := by
      rw [div_lt_iff₀ hlog2]
      have := Real.log_lt_log (by linarith) hhi'
      rw [Real.log_pow] at this; push_cast at this; linarith
    exact (Nat.floor_eq_iff hratio_nn).mpr ⟨h1, h2⟩

end Lemma23Bands

/-! ## Section 5: Lemma 2.1 (Fourier-Square Separation and Combined Parseval Modulo `kN`) -/

section Lemma21Parseval

/-- **Exact `|ξ| > T_ξ` tail bound in Lemma 2.1 (`paper/main.tex` line 268):**
retaining `1_{N ∣ bmn - ars}` and using `Nat.Coprime a N`, Cauchy-Schwarz + `sum_divisor_sq_le`
gives `‖tail‖ ≤ C_tail * (M * N₂) * Y * B_α^2 * B_β^2 * L^21 * (log(4 M N₂ + 2))^3 * T_ξ⁻¹`. -/
lemma re2_lemma21_xi_tail_bound {N : ℕ} (hN : 2 ≤ N) {M N₂ Y L B_α B_β C_X T_ξ : ℝ}
    (hL : 2 ≤ L) (hY : 0 < Y) (hM : 1 ≤ M) (hN₂ : 1 ≤ N₂) (hBα : 0 ≤ B_α) (hBβ : 0 ≤ B_β)
    (hCX : 1 ≤ C_X) (hX_le : M * N₂ ≤ C_X * (N : ℝ)) (_hTξ : 0 < T_ξ)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {α β : ℕ → ℂ} (hα : InCoeffClass N M (omega27Z L) B_α α)
    (hβ : InCoeffClass N N₂ (omega27Z L) B_β β) :
    let boxM := Finset.Icc 1 (Nat.floor (2 * M))
    let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
    let tailKernel : ℤ → ℕ → ℕ → ℂ := fun t a b =>
      if (N : ℤ) ∣ t then
        (∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, concretePsi1Hat ξ * eC (ξ * ((t : ℝ) / ((N : ℝ) * Y)))) *
          ((concreteKmaj L Y (t / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
      else 0
    ‖∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
        ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
        ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
          α m * star (α r) * β n * star (β s) *
            tailKernel ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b‖ ≤
      (∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ‖) *
        (8 * L ^ (21 : ℝ) / Y) * (16 * Y ^ 2) * (4 * C_X + 1) *
        B_α ^ 2 * B_β ^ 2 * (16 * 128 * (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3) := by
  intro boxM boxN2 tailKernel
  let X : ℝ := M * N₂
  let X4 : ℕ := Nat.floor (4 * X)
  have hIξ_nn : 0 ≤ ∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ‖ :=
    integral_nonneg (fun _ => norm_nonneg _)
  -- Step 1: Uniform bound on `‖tailKernel t a b‖`.
  have htk_bd : ∀ t : ℤ, ∀ a b : ℕ,
      ‖tailKernel t a b‖ ≤
        if (N : ℤ) ∣ t then
          (∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ‖) * (8 * L ^ (21 : ℝ) / Y)
        else 0 := by
    intro t a b
    dsimp only [tailKernel]
    split_ifs with hdiv
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, concretePsi1Hat ξ * eC (ξ * ((t : ℝ) / ((N : ℝ) * Y)))‖ ≤
          ∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ‖ := by
        calc
          ‖∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, concretePsi1Hat ξ * eC (ξ * ((t : ℝ) / ((N : ℝ) * Y)))‖
              ≤ ∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ * eC (ξ * ((t : ℝ) / ((N : ℝ) * Y)))‖ :=
                norm_integral_le_integral_norm _
          _ = ∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ‖ := by
                refine setIntegral_congr_fun (measurableSet_lt measurable_const continuous_abs.measurable)
                  (fun ξ _ => by rw [norm_mul, norm_eC, mul_one])
      exact mul_le_mul h1 (concreteKmaj_abs_le (by linarith) hY _) (abs_nonneg _) hIξ_nn
    · simp
  -- Step 2: Count active marks `a ∈ A_N` with `concretePsi0 (a/Y) ≠ 0` (`≤ 4 Y`).
  let Aact := (omega27MarkSet N L).filter (fun (a : ℕ) => concretePsi0 ((a : ℝ) / Y) ≠ 0)
  have hAact_card : (Aact.card : ℝ) ≤ 4 * Y := by
    have hsub : Aact ⊆ Finset.Icc 1 (Nat.floor (4 * Y)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨hA, hne⟩
      have hlt : 1 < (a : ℝ) / Y ∧ (a : ℝ) / Y < 4 := by
        by_contra hn; exact hne (concretePsi0_eq_zero_of_not_mem hn)
      have hge1 : 1 ≤ a := by linarith [(mem_omega27MarkSet_props (by linarith) hP_disj hA).2.2.1]
      exact Finset.mem_Icc.mpr ⟨hge1, Nat.le_floor (le_of_lt ((div_lt_iff₀ hY).mp hlt.2))⟩
    have hc : Aact.card ≤ Nat.floor (4 * Y) :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (by exact_mod_cast hc : (Aact.card : ℝ) ≤ (Nat.floor (4 * Y) : ℝ)).trans
      (Nat.floor_le (by positivity))
  -- Step 3: For each fixed pair `(a, b) ∈ Aact × Aact`, bound the `(m, n, r, s)` sum using
  -- `N ∣ (b * k₁ - a * l₁)` with `Nat.Coprime a N` and `Nat.Coprime b N`!
  have hpair_bd : ∀ a ∈ Aact, ∀ b ∈ Aact,
      (∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
        ‖α m * star (α r) * β n * star (β s)‖ *
          (if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then (1 : ℝ) else 0)) ≤
      (4 * C_X + 1) * B_α ^ 2 * B_β ^ 2 * (16 * 128 * X * (Real.log (4 * X + 2)) ^ 3) := by
    intro a ha b hb
    have ha_cop : Nat.Coprime a N :=
      (mem_omega27MarkSet_props (by linarith) hP_disj (Finset.mem_filter.mp ha).1).2.1
    have hb_cop : Nat.Coprime b N :=
      (mem_omega27MarkSet_props (by linarith) hP_disj (Finset.mem_filter.mp hb).1).2.1
    -- Collapse `(m, n) ↦ k₁ = m * n ∈ [1, X4]` and `(r, s) ↦ l₁ = r * s ∈ [1, X4]`.
    have hcoeff_bd : ∀ m ∈ boxM, ∀ n ∈ boxN2, ∀ r ∈ boxM, ∀ s ∈ boxN2,
        ‖α m * star (α r) * β n * star (β s)‖ ≤ B_α ^ 2 * B_β ^ 2 := by
      intro m _ n _ r _ s _
      rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
      calc
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖
            ≤ B_α * B_α * B_β * B_β :=
              mul_le_mul (mul_le_mul (mul_le_mul (hα.2 m) (hα.2 r) (norm_nonneg _) hBα)
                (hβ.2 n) (norm_nonneg _) (by positivity)) (hβ.2 s) (norm_nonneg _) (by positivity)
        _ = B_α ^ 2 * B_β ^ 2 := by ring
    -- Count pairs `(m, n) ∈ boxM × boxN2` with `m * n = k₁` by `τ(k₁)`.
    have hfib_le : ∀ k₁ ∈ Finset.Icc 1 X4,
        (((boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = k₁)).card : ℝ) ≤ (k₁.divisors.card : ℝ) := by
      intro k₁ hk₁
      have hk1 : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
      have hinj : Set.InjOn Prod.fst (((boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = k₁)) : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ hf1
        have hp1_pos : 0 < p₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1
        ext
        · exact hf1
        · exact Nat.eq_of_mul_eq_mul_left hp1_pos
            ((Finset.mem_filter.mp hp₁).2.trans ((Finset.mem_filter.mp hp₂).2.symm.trans (by rw [hf1])))
      have himg : ((boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = k₁)).image Prod.fst ⊆ k₁.divisors := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
        exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, by omega⟩
      exact_mod_cast (by rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg)
    have hmaps : ∀ p ∈ boxM ×ˢ boxN2, p.1 * p.2 ∈ Finset.Icc 1 X4 := by
      intro p hp
      have hm := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
      have hn := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
      have hle : ((p.1 * p.2 : ℕ) : ℝ) ≤ 4 * X := by
        push_cast; dsimp only [X]
        have hm' : (p.1 : ℝ) ≤ 2 * M := (by exact_mod_cast hm.2 : (p.1 : ℝ) ≤ (Nat.floor (2 * M) : ℝ)).trans (Nat.floor_le (by positivity))
        have hn' : (p.2 : ℝ) ≤ 2 * N₂ := (by exact_mod_cast hn.2 : (p.2 : ℝ) ≤ (Nat.floor (2 * N₂) : ℝ)).trans (Nat.floor_le (by positivity))
        nlinarith
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm.1 hn.1, Nat.le_floor hle⟩
    have hstep1 :
        (∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
          ‖α m * star (α r) * β n * star (β s)‖ *
            (if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then (1 : ℝ) else 0)) ≤
        B_α ^ 2 * B_β ^ 2 * ∑ k₁ ∈ Finset.Icc 1 X4, ∑ l₁ ∈ Finset.Icc 1 X4,
          (if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)) then
            (k₁.divisors.card : ℝ) * (l₁.divisors.card : ℝ)
          else 0) := by
      have hle0 :
          (∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
            ‖α m * star (α r) * β n * star (β s)‖ *
              (if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then (1 : ℝ) else 0)) ≤
          B_α ^ 2 * B_β ^ 2 *
            ∑ p ∈ boxM ×ˢ boxN2, ∑ q ∈ boxM ×ˢ boxN2,
              if (N : ℤ) ∣ ((b : ℤ) * ((p.1 * p.2 : ℕ) : ℤ) - (a : ℤ) * ((q.1 * q.2 : ℕ) : ℤ)) then (1 : ℝ) else 0 := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_le_sum (fun m hm => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun n hn => ?_)
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_le_sum (fun r hr => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun s hs => ?_)
        have hrew : (b : ℤ) * ((m * n : ℕ) : ℤ) - (a : ℤ) * ((r * s : ℕ) : ℤ) =
            (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) := by push_cast; ring
        rw [hrew]
        split_ifs
        · rw [mul_one, mul_one]; exact hcoeff_bd m hm n hn r hr s hs
        · simp
      refine hle0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum (fun k₁ hk₁ => ?_)
      have hinner :
          (∑ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = k₁),
            ∑ q ∈ boxM ×ˢ boxN2,
              if (N : ℤ) ∣ ((b : ℤ) * ((p.1 * p.2 : ℕ) : ℤ) - (a : ℤ) * ((q.1 * q.2 : ℕ) : ℤ)) then (1 : ℝ) else 0) =
          (((boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = k₁)).card : ℝ) *
            ∑ l₁ ∈ Finset.Icc 1 X4,
              (((boxM ×ˢ boxN2).filter (fun q => q.1 * q.2 = l₁)).card : ℝ) *
                (if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)) then (1 : ℝ) else 0) := by
        have h1 : ∀ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = k₁),
            (∑ q ∈ boxM ×ˢ boxN2,
              if (N : ℤ) ∣ ((b : ℤ) * ((p.1 * p.2 : ℕ) : ℤ) - (a : ℤ) * ((q.1 * q.2 : ℕ) : ℤ)) then (1 : ℝ) else 0) =
            ∑ l₁ ∈ Finset.Icc 1 X4,
              (((boxM ×ˢ boxN2).filter (fun q => q.1 * q.2 = l₁)).card : ℝ) *
                (if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)) then (1 : ℝ) else 0) := by
          intro p hp
          rw [(Finset.mem_filter.mp hp).2, ← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl (fun l₁ _ => ?_)
          have h2 : ∀ q ∈ (boxM ×ˢ boxN2).filter (fun q => q.1 * q.2 = l₁),
              (if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * ((q.1 * q.2 : ℕ) : ℤ)) then (1 : ℝ) else 0) =
              if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)) then (1 : ℝ) else 0 := by
            intro q hq; rw [(Finset.mem_filter.mp hq).2]
          rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hinner, Finset.mul_sum]
      refine Finset.sum_le_sum (fun l₁ hl₁ => ?_)
      split_ifs
      · rw [mul_one]
        exact mul_le_mul (hfib_le k₁ hk₁) (hfib_le l₁ hl₁) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · simp
    -- Bound `τ(k₁) τ(l₁) ≤ (τ(k₁)² + τ(l₁)²)/2` and count solutions for fixed `k₁` (resp. fixed `l₁`).
    have hcount_l : ∀ k₁ ∈ Finset.Icc 1 X4,
        (((Finset.Icc 1 X4).filter (fun (l₁ : ℕ) => (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)))).card : ℝ) ≤
          4 * C_X + 1 := by
      intro k₁ _
      let T := (Finset.Icc 1 X4).filter (fun (l₁ : ℕ) => (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)))
      -- All `l₁ ∈ T` are congruent mod `N` because `Nat.Coprime a N`.
      have hcong : ∀ l₁ ∈ T, ∀ l₂ ∈ T, l₁ % N = l₂ % N := by
        intro l₁ hl₁ l₂ hl₂
        have hd1 := (Finset.mem_filter.mp hl₁).2
        have hd2 := (Finset.mem_filter.mp hl₂).2
        have hsub : (N : ℤ) ∣ ((a : ℤ) * ((l₂ : ℤ) - (l₁ : ℤ))) := by
          have h := dvd_sub hd1 hd2
          convert h using 1; ring
        have hcopZ : IsCoprime (N : ℤ) (a : ℤ) := ha_cop.symm.isCoprime
        have hdvd : (N : ℤ) ∣ ((l₂ : ℤ) - (l₁ : ℤ)) := hcopZ.dvd_of_dvd_mul_left hsub
        have hz : (l₁ : ZMod N) = (l₂ : ZMod N) := by
          have hcast : ((l₁ : ℤ) : ZMod N) = ((l₂ : ℤ) : ZMod N) := by
            rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
            exact hdvd
          simpa only [Int.cast_natCast] using hcast
        haveI : NeZero N := ⟨by omega⟩
        have h1 : (l₁ : ZMod N).val = l₁ % N := by rw [ZMod.val_natCast]
        have h2 : (l₂ : ZMod N).val = l₂ % N := by rw [ZMod.val_natCast]
        rw [← h1, ← h2, hz]
      have hinj : Set.InjOn (fun l₁ : ℕ => l₁ / N) (T : Set ℕ) := by
        intro l₁ hl₁ l₂ hl₂ hdiv
        have hdiv' : l₁ / N = l₂ / N := hdiv
        have hm := hcong l₁ hl₁ l₂ hl₂
        have h1 := Nat.div_add_mod l₁ N
        have h2 := Nat.div_add_mod l₂ N
        rw [← h1, ← h2, hdiv', hm]
      have himg : T.image (fun l₁ => l₁ / N) ⊆ Finset.range (Nat.floor (4 * C_X) + 1) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨l₁, hl₁, rfl⟩
        have hl_le : (l₁ : ℝ) ≤ 4 * C_X * (N : ℝ) := by
          have h1 : (l₁ : ℝ) ≤ (X4 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hl₁).1).2
          have h2 : (X4 : ℝ) ≤ 4 * X := Nat.floor_le (by positivity)
          dsimp only [X] at h2; linarith
        have hlt : (l₁ : ℝ) < (((Nat.floor (4 * C_X) + 1) * N : ℕ) : ℝ) := by
          have hfl : 4 * C_X < (Nat.floor (4 * C_X) : ℝ) + 1 := Nat.lt_floor_add_one _
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
          push_cast; nlinarith
        have hltN : l₁ < (Nat.floor (4 * C_X) + 1) * N := by exact_mod_cast hlt
        rw [Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hcard : T.card ≤ Nat.floor (4 * C_X) + 1 := by
        rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card himg).trans (by simp)
      have hfl : (Nat.floor (4 * C_X) : ℝ) ≤ 4 * C_X := Nat.floor_le (by positivity)
      have hcr : (T.card : ℝ) ≤ (Nat.floor (4 * C_X) : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    have hcount_k : ∀ l₁ ∈ Finset.Icc 1 X4,
        (((Finset.Icc 1 X4).filter (fun (k₁ : ℕ) => (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)))).card : ℝ) ≤
          4 * C_X + 1 := by
      intro l₁ _
      let T := (Finset.Icc 1 X4).filter (fun (k₁ : ℕ) => (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)))
      have hcong : ∀ k₁ ∈ T, ∀ k₂ ∈ T, k₁ % N = k₂ % N := by
        intro k₁ hk₁ k₂ hk₂
        have hd1 := (Finset.mem_filter.mp hk₁).2
        have hd2 := (Finset.mem_filter.mp hk₂).2
        have hsub : (N : ℤ) ∣ ((b : ℤ) * ((k₁ : ℤ) - (k₂ : ℤ))) := by
          have h := dvd_sub hd1 hd2
          convert h using 1; ring
        have hcopZ : IsCoprime (N : ℤ) (b : ℤ) := hb_cop.symm.isCoprime
        have hdvd : (N : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) := hcopZ.dvd_of_dvd_mul_left hsub
        have hz : (k₁ : ZMod N) = (k₂ : ZMod N) := by
          have hcast : ((k₁ : ℤ) : ZMod N) = ((k₂ : ℤ) : ZMod N) := by
            rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
            simpa [neg_sub] using dvd_neg.mpr hdvd
          simpa only [Int.cast_natCast] using hcast
        haveI : NeZero N := ⟨by omega⟩
        have h1 : (k₁ : ZMod N).val = k₁ % N := by rw [ZMod.val_natCast]
        have h2 : (k₂ : ZMod N).val = k₂ % N := by rw [ZMod.val_natCast]
        rw [← h1, ← h2, hz]
      have hinj : Set.InjOn (fun k₁ : ℕ => k₁ / N) (T : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ hdiv
        have hdiv' : k₁ / N = k₂ / N := hdiv
        have hm := hcong k₁ hk₁ k₂ hk₂
        have h1 := Nat.div_add_mod k₁ N
        have h2 := Nat.div_add_mod k₂ N
        rw [← h1, ← h2, hdiv', hm]
      have himg : T.image (fun k₁ => k₁ / N) ⊆ Finset.range (Nat.floor (4 * C_X) + 1) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨k₁, hk₁, rfl⟩
        have hk_le : (k₁ : ℝ) ≤ 4 * C_X * (N : ℝ) := by
          have h1 : (k₁ : ℝ) ≤ (X4 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1).2
          have h2 : (X4 : ℝ) ≤ 4 * X := Nat.floor_le (by positivity)
          dsimp only [X] at h2; linarith
        have hlt : (k₁ : ℝ) < (((Nat.floor (4 * C_X) + 1) * N : ℕ) : ℝ) := by
          have hfl : 4 * C_X < (Nat.floor (4 * C_X) : ℝ) + 1 := Nat.lt_floor_add_one _
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
          push_cast; nlinarith
        have hltN : k₁ < (Nat.floor (4 * C_X) + 1) * N := by exact_mod_cast hlt
        rw [Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hcard : T.card ≤ Nat.floor (4 * C_X) + 1 := by
        rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card himg).trans (by simp)
      have hfl : (Nat.floor (4 * C_X) : ℝ) ≤ 4 * C_X := Nat.floor_le (by positivity)
      have hcr : (T.card : ℝ) ≤ (Nat.floor (4 * C_X) : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    have hamgm :
        (∑ k₁ ∈ Finset.Icc 1 X4, ∑ l₁ ∈ Finset.Icc 1 X4,
          if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)) then
            (k₁.divisors.card : ℝ) * (l₁.divisors.card : ℝ)
          else 0) ≤
        (4 * C_X + 1) * ∑ w ∈ Finset.Icc 1 X4, (w.divisors.card : ℝ) ^ 2 := by
      have hsplit :
          (∑ k₁ ∈ Finset.Icc 1 X4, ∑ l₁ ∈ Finset.Icc 1 X4,
            if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)) then
              (k₁.divisors.card : ℝ) * (l₁.divisors.card : ℝ)
            else 0) ≤
          (1 / 2) * (∑ k₁ ∈ Finset.Icc 1 X4, ∑ l₁ ∈ Finset.Icc 1 X4,
            if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)) then
              (k₁.divisors.card : ℝ) ^ 2 else 0) +
          (1 / 2) * (∑ k₁ ∈ Finset.Icc 1 X4, ∑ l₁ ∈ Finset.Icc 1 X4,
            if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)) then
              (l₁.divisors.card : ℝ) ^ 2 else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun k₁ _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun l₁ _ => ?_)
        split_ifs
        · nlinarith [sq_nonneg ((k₁.divisors.card : ℝ) - (l₁.divisors.card : ℝ))]
        · simp
      have hS1 :
          (∑ k₁ ∈ Finset.Icc 1 X4, ∑ l₁ ∈ Finset.Icc 1 X4,
            if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)) then
              (k₁.divisors.card : ℝ) ^ 2 else 0) ≤
          (4 * C_X + 1) * ∑ k₁ ∈ Finset.Icc 1 X4, (k₁.divisors.card : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun k₁ hk₁ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcount_l k₁ hk₁) (sq_nonneg _)
      have hS2 :
          (∑ k₁ ∈ Finset.Icc 1 X4, ∑ l₁ ∈ Finset.Icc 1 X4,
            if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (l₁ : ℤ)) then
              (l₁.divisors.card : ℝ) ^ 2 else 0) ≤
          (4 * C_X + 1) * ∑ l₁ ∈ Finset.Icc 1 X4, (l₁.divisors.card : ℝ) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum (fun l₁ hl₁ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcount_k l₁ hl₁) (sq_nonneg _)
      linarith
    have hX4_ge1 : 1 ≤ X4 := Nat.le_floor (by
      have h1 : 1 ≤ M * N₂ := by nlinarith
      dsimp only [X]; norm_cast; linarith)
    have htau := re2_sum_divisor_sq_le hX4_ge1
    have hX4_r : (X4 : ℝ) ≤ 4 * X := Nat.floor_le (by positivity)
    have hlog_le : Real.log ((X4 : ℝ) + 2) ≤ Real.log (4 * X + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_nn : 0 ≤ Real.log ((X4 : ℝ) + 2) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (X4 : ℝ) from Nat.cast_nonneg _])
    have htau' : (∑ w ∈ Finset.Icc 1 X4, (w.divisors.card : ℝ) ^ 2) ≤
        16 * 128 * X * (Real.log (4 * X + 2)) ^ 3 := by
      have hcube : (Real.log ((X4 : ℝ) + 2)) ^ 3 ≤ (Real.log (4 * X + 2)) ^ 3 :=
        pow_le_pow_left₀ hlog_nn hlog_le 3
      calc
        (∑ w ∈ Finset.Icc 1 X4, (w.divisors.card : ℝ) ^ 2)
            ≤ 128 * (X4 : ℝ) * (Real.log ((X4 : ℝ) + 2)) ^ 3 := htau
        _ ≤ 128 * (4 * X) * (Real.log (4 * X + 2)) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hX4_r (by norm_num)) hcube (pow_nonneg hlog_nn 3) (by positivity)
        _ ≤ 16 * 128 * X * (Real.log (4 * X + 2)) ^ 3 := by
              have hnn : 0 ≤ X * (Real.log (4 * X + 2)) ^ 3 :=
                mul_nonneg (by positivity) (pow_nonneg (hlog_nn.trans hlog_le) 3)
              nlinarith
    calc
      (∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
          ‖α m * star (α r) * β n * star (β s)‖ *
            (if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then (1 : ℝ) else 0))
          ≤ B_α ^ 2 * B_β ^ 2 * ((4 * C_X + 1) * (16 * 128 * X * (Real.log (4 * X + 2)) ^ 3)) :=
            hstep1.trans (mul_le_mul_of_nonneg_left (hamgm.trans (mul_le_mul_of_nonneg_left htau' (by positivity)))
              (by positivity))
      _ = (4 * C_X + 1) * B_α ^ 2 * B_β ^ 2 * (16 * 128 * X * (Real.log (4 * X + 2)) ^ 3) := by ring
  -- Step 4: Sum over `(a, b) ∈ Aact × Aact` (`card ≤ (4 Y)^2 = 16 Y^2`).
  have hnorm_sum :
      ‖∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
          ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
          ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
            α m * star (α r) * β n * star (β s) *
              tailKernel ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b‖ ≤
      ∑ a ∈ Aact, ∑ b ∈ Aact,
        ((∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ‖) * (8 * L ^ (21 : ℝ) / Y)) *
          ((4 * C_X + 1) * B_α ^ 2 * B_β ^ 2 * (16 * 128 * X * (Real.log (4 * X + 2)) ^ 3)) := by
    have hrestrict :
        (∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
          ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
          ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
            α m * star (α r) * β n * star (β s) *
              tailKernel ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b) =
        ∑ a ∈ Aact, ∑ b ∈ Aact,
          ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
          ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
            α m * star (α r) * β n * star (β s) *
              tailKernel ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b := by
      dsimp only [Aact]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs with ha
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        split_ifs with hb
        · rfl
        · push Not at hb; simp [hb]
      · push Not at ha
        exact Finset.sum_eq_zero (fun b _ => by simp [ha])
    rw [hrestrict]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a ha => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b hb => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (concretePsi0_bounds _).1 (concretePsi0_bounds _).1)]
    have hpsi_le : concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) ≤ 1 := by
      calc concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y)
          ≤ 1 * 1 := mul_le_mul (concretePsi0_bounds _).2 (concretePsi0_bounds _).2
            (concretePsi0_bounds _).1 zero_le_one
        _ = 1 := mul_one _
    have hinner :
        ‖∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
            α m * star (α r) * β n * star (β s) *
              tailKernel ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b‖ ≤
        ((∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ‖) * (8 * L ^ (21 : ℝ) / Y)) *
          ((4 * C_X + 1) * B_α ^ 2 * B_β ^ 2 * (16 * 128 * X * (Real.log (4 * X + 2)) ^ 3)) := by
      have h1 :
          ‖∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
              α m * star (α r) * β n * star (β s) *
                tailKernel ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b‖ ≤
          ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
            ‖α m * star (α r) * β n * star (β s)‖ *
              ‖tailKernel ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m _ => ?_))
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
        rw [norm_mul]
      have h2 :
          (∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
            ‖α m * star (α r) * β n * star (β s)‖ *
              ‖tailKernel ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b‖) ≤
          ((∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ‖) * (8 * L ^ (21 : ℝ) / Y)) *
            (∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
              ‖α m * star (α r) * β n * star (β s)‖ *
                (if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then (1 : ℝ) else 0)) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ =>
          Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun s _ => ?_))))
        have htk := htk_bd ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b
        split_ifs at htk ⊢
        · rw [mul_one, mul_comm (‖α m * star (α r) * β n * star (β s)‖)]
          exact mul_le_mul_of_nonneg_right htk (norm_nonneg _)
        · rw [mul_zero, mul_zero]
          have h0 : ‖tailKernel ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b‖ = 0 :=
            le_antisymm htk (norm_nonneg _)
          rw [h0, mul_zero]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (hpair_bd a ha b hb) (by positivity)))
    calc
      (concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y)) *
          ‖∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
              α m * star (α r) * β n * star (β s) *
                tailKernel ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b‖
          ≤ 1 * (((∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ‖) * (8 * L ^ (21 : ℝ) / Y)) *
              ((4 * C_X + 1) * B_α ^ 2 * B_β ^ 2 * (16 * 128 * X * (Real.log (4 * X + 2)) ^ 3))) :=
            mul_le_mul hpsi_le hinner (norm_nonneg _) zero_le_one
      _ = ((∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ‖) * (8 * L ^ (21 : ℝ) / Y)) *
            ((4 * C_X + 1) * B_α ^ 2 * B_β ^ 2 * (16 * 128 * X * (Real.log (4 * X + 2)) ^ 3)) := one_mul _
  refine hnorm_sum.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
  have hsqA : (Aact.card : ℝ) * (Aact.card : ℝ) ≤ 16 * Y ^ 2 := by
    calc (Aact.card : ℝ) * (Aact.card : ℝ) ≤ (4 * Y) * (4 * Y) :=
          mul_le_mul hAact_card hAact_card (Nat.cast_nonneg _) (by positivity)
      _ = 16 * Y ^ 2 := by ring
  have hpos_rhs : 0 ≤ ((∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ‖) * (8 * L ^ (21 : ℝ) / Y)) *
      ((4 * C_X + 1) * B_α ^ 2 * B_β ^ 2 * (16 * 128 * X * (Real.log (4 * X + 2)) ^ 3)) := by
    have hlog_nn : 0 ≤ Real.log (4 * X + 2) := Real.log_nonneg (by dsimp only [X]; nlinarith)
    have h1 : 0 ≤ (∫ ξ in {ξ : ℝ | T_ξ < |ξ|}, ‖concretePsi1Hat ξ‖) * (8 * L ^ (21 : ℝ) / Y) :=
      mul_nonneg hIξ_nn (by positivity)
    have h2 : 0 ≤ (4 * C_X + 1) * B_α ^ 2 * B_β ^ 2 * (16 * 128 * X * (Real.log (4 * X + 2)) ^ 3) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg hlog_nn 3))
    exact mul_nonneg h1 h2
  have hle := mul_le_mul_of_nonneg_right hsqA hpos_rhs
  have hX_eq : X = M * N₂ := rfl
  rw [hX_eq] at hle
  linarith

/-- Exact major-arc square factorization at fixed frequency `ξ : ℝ` (`paper/main.tex` line 272):
for `N ≥ 1`, `Y > 0`, `M, N₂ ≥ 1`:
`∑_{a, b, m, n, r, s} ... 1_{N ∣ bmn - ars} eC(ξ (bmn - ars)/(NY)) K_maj((bmn - ars)/N - b + a)`
`= (1 / N) * ∑_{j = 0}^{N - 1} ∫_{ψ ∈ M₁} ‖S((j + ψ) / N, ξ)‖^2 dψ`. -/
lemma re2_lemma21_exact_square_at_xi {N : ℕ} (hN : 1 ≤ N) {M N₂ Y L : ℝ}
    (α β : ℕ → ℂ) (ξ : ℝ) :
    let boxM := Finset.Icc 1 (Nat.floor (2 * M))
    let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
    let Sφ : ℝ → ℂ := fun φ =>
      ∑ b ∈ omega27MarkSet N L, ((concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) * eC (-((b : ℝ) * (N : ℝ) * φ)) *
        ∑ m ∈ boxM, ∑ n ∈ boxN2,
          α m * β n * eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * (φ + ξ / ((N : ℝ) * Y)))
    (∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
      ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
      ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
        α m * star (α r) * β n * star (β s) *
          (if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then
            eC (ξ * ((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((N : ℝ) * Y))) *
              ((concreteKmaj L Y (((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
          else 0)) =
    (((1 / (N : ℝ) : ℝ) : ℂ)) *
      ∑ j ∈ Finset.range N,
        ∫ ψ in concreteMajorArc L Y, ((‖Sφ (((j : ℝ) + ψ) / (N : ℝ))‖ ^ 2 : ℝ) : ℂ) := by
  intro boxM boxN2 Sφ
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  -- First rewrite each `(a, b, m, n, r, s)` kernel using `sum_eC_div_eq` and `integral_eC_concreteMajorArc_eq_real`.
  have hker : ∀ a b m n r s : ℕ,
      (if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then
        eC (ξ * ((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((N : ℝ) * Y))) *
          ((concreteKmaj L Y (((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
      else 0) =
      (((1 / (N : ℝ) : ℝ) : ℂ)) * ∑ j ∈ Finset.range N,
        ∫ ψ in concreteMajorArc L Y,
          eC (-((b : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
            eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y))) *
          star (eC (-((a : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
            eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y)))) := by
    intro a b m n r s
    set t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
    -- Simplify the integrand at fixed `j, ψ`.
    have hint_eq : ∀ j : ℕ, ∀ ψ : ℝ,
        eC (-((b : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
          eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y))) *
        star (eC (-((a : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
          eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y)))) =
        eC (ξ * ((t : ℝ) / ((N : ℝ) * Y))) * eC ((j : ℝ) * (t : ℝ) / (N : ℝ)) *
          eC (ψ * ((t : ℝ) / (N : ℝ) - (b : ℝ) + (a : ℝ))) := by
      intro j ψ
      rw [star_mul, star_eC, star_eC, ← eC_add, ← eC_add, ← eC_add, ← eC_add, ← eC_add]
      have hdiff :
          (-((b : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ))) +
            (b : ℝ) * (m : ℝ) * (n : ℝ) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y)) +
            (-((a : ℝ) * (r : ℝ) * (s : ℝ) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y))) +
              - -((a : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ))))) =
          (ξ * ((t : ℝ) / ((N : ℝ) * Y)) + (j : ℝ) * (t : ℝ) / (N : ℝ) +
            ψ * ((t : ℝ) / (N : ℝ) - (b : ℝ) + (a : ℝ))) +
            ((((j : ℤ) * ((a : ℤ) - (b : ℤ)) : ℤ) : ℝ)) := by
        have htR : (t : ℝ) = (b : ℝ) * (m : ℝ) * (n : ℝ) - (a : ℝ) * (r : ℝ) * (s : ℝ) := by
          dsimp only [t]; push_cast; ring
        rw [htR]; push_cast; field_simp [hNr]; ring
      rw [hdiff, eC_add, eC_int, mul_one]
    have hRHS_eq :
        (((1 / (N : ℝ) : ℝ) : ℂ)) * ∑ j ∈ Finset.range N,
          ∫ ψ in concreteMajorArc L Y,
            eC (-((b : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
              eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y))) *
            star (eC (-((a : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
              eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y)))) =
        (((1 / (N : ℝ) : ℝ) : ℂ)) * (∑ j ∈ Finset.range N, eC ((j : ℝ) * (t : ℝ) / (N : ℝ))) *
          (eC (ξ * ((t : ℝ) / ((N : ℝ) * Y))) *
            ∫ ψ in concreteMajorArc L Y, eC (ψ * ((t : ℝ) / (N : ℝ) - (b : ℝ) + (a : ℝ)))) := by
      have h1 : ∀ j ∈ Finset.range N,
          (∫ ψ in concreteMajorArc L Y,
            eC (-((b : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
              eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y))) *
            star (eC (-((a : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
              eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y))))) =
          eC ((j : ℝ) * (t : ℝ) / (N : ℝ)) *
            (eC (ξ * ((t : ℝ) / ((N : ℝ) * Y))) *
              ∫ ψ in concreteMajorArc L Y, eC (ψ * ((t : ℝ) / (N : ℝ) - (b : ℝ) + (a : ℝ)))) := by
        intro j _
        rw [setIntegral_congr_fun (concreteMajorArc_measurableSet L Y) (fun ψ _ => hint_eq j ψ)]
        have hpull := MeasureTheory.integral_const_mul
          (μ := volume.restrict (concreteMajorArc L Y))
          (eC (ξ * ((t : ℝ) / ((N : ℝ) * Y))) * eC ((j : ℝ) * (t : ℝ) / (N : ℝ)))
          (fun ψ : ℝ => eC (ψ * ((t : ℝ) / (N : ℝ) - (b : ℝ) + (a : ℝ))))
        exact hpull.trans (by rw [mul_comm (eC (ξ * ((t : ℝ) / ((N : ℝ) * Y)))), mul_assoc]; rfl)
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, mul_assoc]
    rw [hRHS_eq, sum_eC_div_eq hN t]
    split_ifs with hdiv
    · rcases hdiv with ⟨q, hq⟩
      have hq_div : t / (N : ℤ) = q := by rw [hq]; exact Int.mul_ediv_cancel_left q (by omega)
      have hq_R : (t : ℝ) / (N : ℝ) = (q : ℝ) := by
        have : (t : ℝ) = (N : ℝ) * (q : ℝ) := by exact_mod_cast hq
        rw [this, mul_div_cancel_left₀ _ hNr]
      rw [hq_div, hq_R]
      have h1N : (((1 / (N : ℝ) : ℝ) : ℂ)) * (N : ℂ) = 1 := by push_cast; field_simp [hNC]
      rw [h1N, one_mul, ← integral_eC_concreteMajorArc_eq_real]
      congr 2; ext ψ; congr 1; push_cast; ring
    · simp
  -- Substitute `hker`, pull `1/N * ∑_j ∫_ψ` outside the finite `(a, b, m, n, r, s)` sums, and factor as `‖Sφ‖^2`!
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hSφ_expand : ∀ φ : ℝ,
      ((‖Sφ φ‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
        ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
        ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
          α m * star (α r) * β n * star (β s) *
            (eC (-((b : ℝ) * (N : ℝ) * φ)) * eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * (φ + ξ / ((N : ℝ) * Y))) *
              star (eC (-((a : ℝ) * (N : ℝ) * φ)) * eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * (φ + ξ / ((N : ℝ) * Y))))) := by
    intro φ
    rw [hnorm_sq]
    dsimp only [Sφ]
    rw [star_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [star_mul, star_mul, star_sum, Complex.star_def, Complex.conj_ofReal]
    simp_rw [map_sum, map_mul, ← Complex.star_def]
    have hpull :
        ((concretePsi0 ((b : ℝ) / Y) : ℂ) * eC (-((b : ℝ) * (N : ℝ) * φ)) *
          ∑ m ∈ boxM, ∑ n ∈ boxN2, α m * β n * eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * (φ + ξ / ((N : ℝ) * Y)))) *
        ((∑ r ∈ boxM, ∑ s ∈ boxN2, star (α r) * star (β s) * star (eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * (φ + ξ / ((N : ℝ) * Y))))) *
          (star (eC (-((a : ℝ) * (N : ℝ) * φ))) * (concretePsi0 ((a : ℝ) / Y) : ℂ))) =
        ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
        ((∑ m ∈ boxM, ∑ n ∈ boxN2, α m * β n *
            (eC (-((b : ℝ) * (N : ℝ) * φ)) * eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * (φ + ξ / ((N : ℝ) * Y))))) *
         (∑ r ∈ boxM, ∑ s ∈ boxN2, star (α r) * star (β s) *
            star (eC (-((a : ℝ) * (N : ℝ) * φ)) * eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * (φ + ξ / ((N : ℝ) * Y)))))) := by
      have hL :
          eC (-((b : ℝ) * (N : ℝ) * φ)) *
            (∑ m ∈ boxM, ∑ n ∈ boxN2, α m * β n * eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * (φ + ξ / ((N : ℝ) * Y)))) =
          ∑ m ∈ boxM, ∑ n ∈ boxN2, α m * β n *
            (eC (-((b : ℝ) * (N : ℝ) * φ)) * eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * (φ + ξ / ((N : ℝ) * Y)))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => by ring)
      have hR :
          (∑ r ∈ boxM, ∑ s ∈ boxN2, star (α r) * star (β s) * star (eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * (φ + ξ / ((N : ℝ) * Y))))) *
            star (eC (-((a : ℝ) * (N : ℝ) * φ))) =
          ∑ r ∈ boxM, ∑ s ∈ boxN2, star (α r) * star (β s) *
            star (eC (-((a : ℝ) * (N : ℝ) * φ)) * eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * (φ + ξ / ((N : ℝ) * Y)))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun s _ => by rw [star_mul]; ring)
      rw [mul_assoc (concretePsi0 ((b : ℝ) / Y) : ℂ), hL, ← mul_assoc _ (star (eC _)), hR]
      push_cast; ring
    rw [hpull]; congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ =>
      Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by rw [star_mul]; ring))))
  -- Integrability of every exponential term on `concreteMajorArc L Y ⊆ [0, 1]`.
  have hint_term : ∀ j a b m n r s : ℕ,
      IntegrableOn (fun ψ : ℝ =>
        eC (-((b : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
          eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y))) *
        star (eC (-((a : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
          eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y)))))
      (concreteMajorArc L Y) volume := by
    intro j a b m n r s
    have hcont : Continuous (fun ψ : ℝ =>
        eC (-((b : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
          eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y))) *
        star (eC (-((a : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
          eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y))))) := by
      unfold eC; fun_prop
    exact hcont.integrableOn_Icc.mono_set Set.inter_subset_left
  -- Push the integral inside `hSφ_expand` on the RHS and compare!
  symm
  have hRHS_int : ∀ j ∈ Finset.range N,
      (∫ ψ in concreteMajorArc L Y, ((‖Sφ (((j : ℝ) + ψ) / (N : ℝ))‖ ^ 2 : ℝ) : ℂ)) =
      ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
        ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
        ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
          α m * star (α r) * β n * star (β s) *
            ∫ ψ in concreteMajorArc L Y,
              eC (-((b : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
                eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y))) *
              star (eC (-((a : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
                eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y)))) := by
    intro j _
    simp_rw [hSφ_expand]
    rw [MeasureTheory.integral_finset_sum _ (fun a _ => by
      refine MeasureTheory.integrable_finset_sum _ (fun b _ => ?_)
      refine Integrable.const_mul ?_ _
      refine MeasureTheory.integrable_finset_sum _ (fun m _ => MeasureTheory.integrable_finset_sum _ (fun n _ =>
        MeasureTheory.integrable_finset_sum _ (fun r _ => MeasureTheory.integrable_finset_sum _ (fun s _ =>
          (hint_term j a b m n r s).const_mul _)))))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [MeasureTheory.integral_finset_sum _ (fun b _ => by
      refine Integrable.const_mul ?_ _
      refine MeasureTheory.integrable_finset_sum _ (fun m _ => MeasureTheory.integrable_finset_sum _ (fun n _ =>
        MeasureTheory.integrable_finset_sum _ (fun r _ => MeasureTheory.integrable_finset_sum _ (fun s _ =>
          (hint_term j a b m n r s).const_mul _)))))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hpull := MeasureTheory.integral_const_mul
      (μ := volume.restrict (concreteMajorArc L Y))
      (((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ))
      (fun ψ : ℝ => ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
        α m * star (α r) * β n * star (β s) *
          (eC (-((b : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
            eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y))) *
          star (eC (-((a : ℝ) * (N : ℝ) * (((j : ℝ) + ψ) / (N : ℝ)))) *
            eC (((a : ℝ) * (r : ℝ) * (s : ℝ)) * ((((j : ℝ) + ψ) / (N : ℝ)) + ξ / ((N : ℝ) * Y))))))
    refine hpull.trans (congr_arg _ ?_)
    refine (MeasureTheory.integral_finset_sum _ (fun m _ => MeasureTheory.integrable_finset_sum _ (fun n _ =>
      MeasureTheory.integrable_finset_sum _ (fun r _ => MeasureTheory.integrable_finset_sum _ (fun s _ =>
        (hint_term j a b m n r s).const_mul _))))).trans (Finset.sum_congr rfl (fun m _ => ?_))
    refine (MeasureTheory.integral_finset_sum _ (fun n _ => MeasureTheory.integrable_finset_sum _ (fun r _ =>
      MeasureTheory.integrable_finset_sum _ (fun s _ => (hint_term j a b m n r s).const_mul _)))).trans
      (Finset.sum_congr rfl (fun n _ => ?_))
    refine (MeasureTheory.integral_finset_sum _ (fun r _ => MeasureTheory.integrable_finset_sum _ (fun s _ =>
      (hint_term j a b m n r s).const_mul _))).trans (Finset.sum_congr rfl (fun r _ => ?_))
    refine (MeasureTheory.integral_finset_sum _ (fun s _ => (hint_term j a b m n r s).const_mul _)).trans
      (Finset.sum_congr rfl (fun s _ => MeasureTheory.integral_const_mul _ _))
  rw [Finset.sum_congr rfl hRHS_int]
  -- Swap `∑ j` and `1/N *` inside all 6 finite sums and match `hker`!
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((1 / (N : ℝ) : ℝ) : ℂ)), mul_assoc]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (((1 / (N : ℝ) : ℝ) : ℂ)), mul_assoc, ← hker]

/-- Subadditivity of `setIntegral` over a finite union for a nonnegative function. -/
lemma setIntegral_biUnion_le_sum {ι : Type*} (s : Finset ι) (A : ι → Set ℝ)
    {g : ℝ → ℝ} (hg_nn : ∀ ψ : ℝ, 0 ≤ g ψ)
    (hmA : ∀ i ∈ s, MeasurableSet (A i))
    (hA : ∀ i ∈ s, IntegrableOn g (A i) volume) :
    (∫ ψ in (⋃ i ∈ s, A i), g ψ) ≤ ∑ i ∈ s, ∫ ψ in A i, g ψ := by
  classical
  have hunion_le : ∀ {u v : Set ℝ}, MeasurableSet u → MeasurableSet v →
      IntegrableOn g u volume → IntegrableOn g v volume →
      (∫ ψ in u ∪ v, g ψ) ≤ (∫ ψ in u, g ψ) + (∫ ψ in v, g ψ) := by
    intro u v hu hv hint_u hint_v
    have huv : u ∪ v = u ∪ (v \ u) := (Set.union_diff_self).symm
    rw [huv, MeasureTheory.setIntegral_union disjoint_sdiff_self_right (hv.diff hu) hint_u
      (hint_v.mono_set Set.diff_subset)]
    exact add_le_add le_rfl (MeasureTheory.setIntegral_mono_set hint_v
      (Filter.Eventually.of_forall hg_nn) Set.diff_subset.eventuallyLE)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have hm_i := hmA i (Finset.mem_insert_self i s)
    have hm_s : MeasurableSet (⋃ a ∈ s, A a) :=
      Finset.measurableSet_biUnion s (fun a ha => hmA a (Finset.mem_insert_of_mem ha))
    have hint_i := hA i (Finset.mem_insert_self i s)
    have hint_s : IntegrableOn g (⋃ a ∈ s, A a) volume :=
      MeasureTheory.integrableOn_finset_iUnion.mpr (fun a ha => hA a (Finset.mem_insert_of_mem ha))
    exact (hunion_le hm_i hm_s hint_i hint_s).trans
      (add_le_add le_rfl (ih (fun a ha => hmA a (Finset.mem_insert_of_mem ha))
        (fun a ha => hA a (Finset.mem_insert_of_mem ha))))

/-- **Major-arc covering bound (`paper/main.tex` lines 274–277):**
for any nonnegative 1-periodic continuous function `g : ℝ → ℝ`,
`(1 / N) * ∑_{j = 0}^{N - 1} ∫_{ψ ∈ concreteMajorArc L Y} g ((j + ψ) / N) dψ`
`≤ 2 * ∑_{k = 1}^{⌊L^7⌋} ∫_{β ∈ [-2 L^7/(N Y), 2 L^7/(N Y)]} ∑_{h = 0}^{k N - 1} g (h / (k N) + β) dβ`. -/
lemma majorArc_sum_integral_le_arcs {N : ℕ} (hN : 1 ≤ N) {L Y : ℝ} (hL : 1 ≤ L) (hY : 0 < Y)
    {g : ℝ → ℝ} (hg_nn : ∀ φ, 0 ≤ g φ) (hg_cont : Continuous g) (hg_per : ∀ φ, g (φ + 1) = g φ) :
    (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ∫ ψ in concreteMajorArc L Y, g (((j : ℝ) + ψ) / (N : ℝ)) ≤
      2 * ∑ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))),
        ∫ β in Set.Icc (-(2 * L ^ (7 : ℝ) / ((N : ℝ) * Y))) (2 * L ^ (7 : ℝ) / ((N : ℝ) * Y)),
          ∑ h ∈ Finset.range (k * N), g ((h : ℝ) / ((k * N : ℕ) : ℝ) + β) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let Δ : ℝ := 2 * L ^ (7 : ℝ) / Y
  have hΔ_pos : 0 < Δ := by positivity
  let I : ℕ → ℕ → Set ℝ := fun k c => Set.Icc ((c : ℝ) / (k : ℝ) - Δ) ((c : ℝ) / (k : ℝ) + Δ)
  -- Step 1: Cover `concreteMajorArc L Y` by `⋃_{k=1}^{⌊L^7⌋} ⋃_{c=0}^k I k c`.
  have hsub : concreteMajorArc L Y ⊆
      ⋃ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))), ⋃ c ∈ Finset.Icc 0 k, I k c :=
    Set.inter_subset_right
  have hint_j : ∀ j : ℕ, ∀ s : Set ℝ, IsCompact s →
      IntegrableOn (fun ψ : ℝ => g (((j : ℝ) + ψ) / (N : ℝ))) s volume := fun j s hs =>
    (hg_cont.comp ((continuous_const.add continuous_id).div_const (N : ℝ))).continuousOn.integrableOn_compact hs
  have hstep1 : ∀ j ∈ Finset.range N,
      (∫ ψ in concreteMajorArc L Y, g (((j : ℝ) + ψ) / (N : ℝ))) ≤
      ∑ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))),
        ∑ c ∈ Finset.Icc 0 k, ∫ ψ in I k c, g (((j : ℝ) + ψ) / (N : ℝ)) := by
    intro j _
    let gj : ℝ → ℝ := fun ψ => g (((j : ℝ) + ψ) / (N : ℝ))
    have hgj_nn : ∀ ψ : ℝ, 0 ≤ gj ψ := fun _ => hg_nn _
    have hint_k : ∀ k : ℕ, IntegrableOn gj (⋃ c ∈ Finset.Icc 0 k, I k c) volume := fun k =>
      MeasureTheory.integrableOn_finset_iUnion.mpr (fun c _ => hint_j j (I k c) isCompact_Icc)
    have hint_U : IntegrableOn gj
        (⋃ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))), ⋃ c ∈ Finset.Icc 0 k, I k c) volume :=
      MeasureTheory.integrableOn_finset_iUnion.mpr (fun k _ => hint_k k)
    calc
      (∫ ψ in concreteMajorArc L Y, gj ψ)
          ≤ ∫ ψ in (⋃ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))), ⋃ c ∈ Finset.Icc 0 k, I k c), gj ψ :=
            MeasureTheory.setIntegral_mono_set hint_U (Filter.Eventually.of_forall hgj_nn)
              hsub.eventuallyLE
      _ ≤ ∑ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))),
            ∫ ψ in (⋃ c ∈ Finset.Icc 0 k, I k c), gj ψ :=
            setIntegral_biUnion_le_sum (Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))))
              (fun k => ⋃ c ∈ Finset.Icc 0 k, I k c) hgj_nn
              (fun k _ => Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc))
              (fun k _ => hint_k k)
      _ ≤ ∑ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))),
            ∑ c ∈ Finset.Icc 0 k, ∫ ψ in I k c, gj ψ :=
            Finset.sum_le_sum (fun k _ => setIntegral_biUnion_le_sum (Finset.Icc 0 k) (fun c => I k c)
              hgj_nn (fun _ _ => measurableSet_Icc) (fun c _ => hint_j j (I k c) isCompact_Icc))
  -- Step 2: Change variables `ψ = c / k + N * β` on `I k c` (`(1/N) dψ = dβ`).
  have hcv : ∀ j k c : ℕ, 1 ≤ k →
      (1 / (N : ℝ)) * (∫ ψ in I k c, g (((j : ℝ) + ψ) / (N : ℝ))) =
      ∫ β in Set.Icc (-(Δ / (N : ℝ))) (Δ / (N : ℝ)),
        g (((j * k + c : ℕ) : ℝ) / ((k * N : ℕ) : ℝ) + β) := by
    intro j k c hk
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : (c : ℝ) / (k : ℝ) - Δ ≤ (c : ℝ) / (k : ℝ) + Δ),
        ← intervalIntegral.integral_of_le (by linarith [div_pos hΔ_pos hN_pos] : -(Δ / (N : ℝ)) ≤ Δ / (N : ℝ))]
    -- Substitute `ψ = (N : ℝ) * β + (c : ℝ) / (k : ℝ)`.
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun ψ : ℝ => g (((j : ℝ) + ψ) / (N : ℝ))) (a := -(Δ / (N : ℝ))) (b := Δ / (N : ℝ))
      (c := (N : ℝ)) (d := (c : ℝ) / (k : ℝ)) hN_ne
    have hlo : (N : ℝ) * -(Δ / (N : ℝ)) + (c : ℝ) / (k : ℝ) = (c : ℝ) / (k : ℝ) - Δ := by
      field_simp [hN_ne]; ring
    have hhi : (N : ℝ) * (Δ / (N : ℝ)) + (c : ℝ) / (k : ℝ) = (c : ℝ) / (k : ℝ) + Δ := by
      field_simp [hN_ne]; ring
    rw [hlo, hhi, smul_eq_mul] at hcomp
    rw [one_div, ← hcomp]
    refine intervalIntegral.integral_congr (fun β _ => ?_)
    congr 1
    push_cast; field_simp [hk_ne, hN_ne]; ring
  -- Step 3: For each `k ≥ 1`, `∑_{j=0}^{N-1} ∑_{c=0}^k g((j*k+c)/(kN) + β) ≤ 2 * ∑_{h=0}^{kN-1} g(h/(kN) + β)`.
  have hfold : ∀ k : ℕ, 1 ≤ k → ∀ β : ℝ,
      (∑ j ∈ Finset.range N, ∑ c ∈ Finset.Icc 0 k,
        g (((j * k + c : ℕ) : ℝ) / ((k * N : ℕ) : ℝ) + β)) ≤
      2 * ∑ h ∈ Finset.range (k * N), g ((h : ℝ) / ((k * N : ℕ) : ℝ) + β) := by
    intro k hk β
    -- Split `c ∈ Icc 0 k` into `c ∈ range k` and `c = k`.
    have hsplit_c : ∀ j : ℕ,
        (∑ c ∈ Finset.Icc 0 k, g (((j * k + c : ℕ) : ℝ) / ((k * N : ℕ) : ℝ) + β)) =
        (∑ c ∈ Finset.range k, g (((j * k + c : ℕ) : ℝ) / ((k * N : ℕ) : ℝ) + β)) +
          g (((j * k + k : ℕ) : ℝ) / ((k * N : ℕ) : ℝ) + β) := by
      intro j
      have heq : Finset.Icc 0 k = insert k (Finset.range k) := by
        ext c; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_range]; omega
      rw [heq, Finset.sum_insert (Finset.notMem_range_self), add_comm]
    simp_rw [hsplit_c, Finset.sum_add_distrib]
    -- Part A: `(j, c) ∈ range N × range k ↦ j * k + c ∈ range (k * N)` is a bijection!
    have hpartA :
        (∑ j ∈ Finset.range N, ∑ c ∈ Finset.range k,
          g (((j * k + c : ℕ) : ℝ) / ((k * N : ℕ) : ℝ) + β)) =
        ∑ h ∈ Finset.range (k * N), g ((h : ℝ) / ((k * N : ℕ) : ℝ) + β) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => p.1 * k + p.2)
        (fun p hp => by
          have hj := Finset.mem_range.mp (Finset.mem_product.mp hp).1
          have hc := Finset.mem_range.mp (Finset.mem_product.mp hp).2
          rw [Finset.mem_range]; nlinarith)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          dsimp only at heq
          have hc1 := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
          have hc2 := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
          have hq : (p₁.1 * k + p₁.2) / k = p₁.1 := by
            rw [mul_comm p₁.1 k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc1, add_zero]
          have hq2 : (p₂.1 * k + p₂.2) / k = p₂.1 := by
            rw [mul_comm p₂.1 k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc2, add_zero]
          have h1 : p₁.1 = p₂.1 := by rw [← hq, heq, hq2]
          ext
          · exact h1
          · rw [h1] at heq; omega)
        (fun h hh => by
          have hh' := Finset.mem_range.mp hh
          refine ⟨(h / k, h % k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr (Nat.mod_lt h (by omega))⟩, ?_⟩
          · exact Nat.div_lt_of_lt_mul (by linarith)
          · have := Nat.div_add_mod h k; linarith)
        (fun _ _ => rfl)
    -- Part B: `j ∈ range N ↦ ((j + 1) % N) * k ∈ range (k * N)` is injective and preserves `g` by 1-periodicity!
    have hpartB :
        (∑ j ∈ Finset.range N, g (((j * k + k : ℕ) : ℝ) / ((k * N : ℕ) : ℝ) + β)) ≤
        ∑ h ∈ Finset.range (k * N), g ((h : ℝ) / ((k * N : ℕ) : ℝ) + β) := by
      let φj : ℕ → ℕ := fun j => ((j + 1) % N) * k
      have hterm : ∀ j ∈ Finset.range N,
          g (((j * k + k : ℕ) : ℝ) / ((k * N : ℕ) : ℝ) + β) =
          g ((φj j : ℝ) / ((k * N : ℕ) : ℝ) + β) := by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        by_cases hlast : j + 1 = N
        · have h1 : j * k + k = k * N := by nlinarith
          have h2 : φj j = 0 := by dsimp only [φj]; rw [hlast, Nat.mod_self, zero_mul]
          rw [h1, h2, Nat.cast_zero, zero_div, zero_add, div_self (by positivity : ((k * N : ℕ) : ℝ) ≠ 0),
              add_comm, hg_per]
        · have hlt : j + 1 < N := by omega
          have h2 : φj j = j * k + k := by dsimp only [φj]; rw [Nat.mod_eq_of_lt hlt]; ring
          rw [h2]
      rw [Finset.sum_congr rfl hterm]
      have hinj : Set.InjOn φj (Finset.range N : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have hj1 := Finset.mem_range.mp hj₁
        have hj2 := Finset.mem_range.mp hj₂
        have hmod : (j₁ + 1) % N = (j₂ + 1) % N := Nat.eq_of_mul_eq_mul_right (by omega) heq
        by_cases h1 : j₁ + 1 = N <;> by_cases h2 : j₂ + 1 = N
        · omega
        · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      have hsubB : (Finset.range N).image φj ⊆ Finset.range (k * N) := by
        intro h hh
        rcases Finset.mem_image.mp hh with ⟨j, _, rfl⟩
        rw [Finset.mem_range]
        have hlt := Nat.mod_lt (j + 1) (by omega : 0 < N)
        dsimp only [φj]; nlinarith
      rw [← Finset.sum_image (f := fun h : ℕ => g ((h : ℝ) / ((k * N : ℕ) : ℝ) + β))
        (fun j₁ hj₁ j₂ hj₂ heq => hinj hj₁ hj₂ heq)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubB (fun _ _ _ => hg_nn _)
    linarith
  -- Assemble Steps 1–3!
  have hmain :
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ∫ ψ in concreteMajorArc L Y, g (((j : ℝ) + ψ) / (N : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))),
        ∫ β in Set.Icc (-(Δ / (N : ℝ))) (Δ / (N : ℝ)),
          ∑ j ∈ Finset.range N, ∑ c ∈ Finset.Icc 0 k,
            g (((j * k + c : ℕ) : ℝ) / ((k * N : ℕ) : ℝ) + β) := by
    calc
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, ∫ ψ in concreteMajorArc L Y, g (((j : ℝ) + ψ) / (N : ℝ))
          ≤ (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
              ∑ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))),
                ∑ c ∈ Finset.Icc 0 k, ∫ ψ in I k c, g (((j : ℝ) + ψ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep1) (by positivity)
      _ = ∑ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))),
            ∑ j ∈ Finset.range N, ∑ c ∈ Finset.Icc 0 k,
              ((1 / (N : ℝ)) * ∫ ψ in I k c, g (((j : ℝ) + ψ) / (N : ℝ))) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => Finset.mul_sum ..)
      _ = ∑ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))),
            ∑ j ∈ Finset.range N, ∑ c ∈ Finset.Icc 0 k,
              ∫ β in Set.Icc (-(Δ / (N : ℝ))) (Δ / (N : ℝ)),
                g (((j * k + c : ℕ) : ℝ) / ((k * N : ℕ) : ℝ) + β) := by
            refine Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun j _ =>
              Finset.sum_congr rfl (fun c _ => hcv j k c (Finset.mem_Icc.mp hk).1)))
      _ = ∑ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))),
            ∫ β in Set.Icc (-(Δ / (N : ℝ))) (Δ / (N : ℝ)),
              ∑ j ∈ Finset.range N, ∑ c ∈ Finset.Icc 0 k,
                g (((j * k + c : ℕ) : ℝ) / ((k * N : ℕ) : ℝ) + β) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            have hint_β : ∀ j c : ℕ, IntegrableOn (fun β : ℝ =>
                g (((j * k + c : ℕ) : ℝ) / ((k * N : ℕ) : ℝ) + β))
                (Set.Icc (-(Δ / (N : ℝ))) (Δ / (N : ℝ))) volume := fun j c =>
              (hg_cont.comp (continuous_const.add continuous_id)).integrableOn_Icc
            symm
            rw [MeasureTheory.integral_finset_sum _ (fun j _ =>
              MeasureTheory.integrable_finset_sum _ (fun c _ => hint_β j c))]
            exact Finset.sum_congr rfl (fun j _ => MeasureTheory.integral_finset_sum _ (fun c _ => hint_β j c))
  refine hmain.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k hk => ?_)
  have hΔN : Δ / (N : ℝ) = 2 * L ^ (7 : ℝ) / ((N : ℝ) * Y) := by
    dsimp only [Δ]; rw [div_div, mul_comm Y (N : ℝ)]
  rw [← hΔN, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Icc (fun β _ => hfold k (Finset.mem_Icc.mp hk).1 β)
  · exact MeasureTheory.integrable_finset_sum _ (fun j _ => MeasureTheory.integrable_finset_sum _ (fun c _ =>
      (hg_cont.comp (continuous_const.add continuous_id)).integrableOn_Icc))
  · exact (MeasureTheory.integrable_finset_sum _ (fun h _ =>
      (hg_cont.comp (continuous_const.add continuous_id)).integrableOn_Icc)).const_mul 2

/-- Exponential sum `S_φ(ξ, φ)` appearing in the exact major-arc square factorization
(`paper/main.tex` line 272). -/
def re2Sphi (N : ℕ) (M N₂ Y L : ℝ) (α β : ℕ → ℂ) (ξ φ : ℝ) : ℂ :=
  ∑ b ∈ omega27MarkSet N L, ((concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) * eC (-((b : ℝ) * (N : ℝ) * φ)) *
    ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)), ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
      α m * β n * eC (((b : ℝ) * (m : ℝ) * (n : ℝ)) * (φ + ξ / ((N : ℝ) * Y)))

/-- Weighted Cauchy-Schwarz on a measurable set `S ⊆ ℝ`:
`‖∫_S g(t) Φ(t)‖^2 ≤ (∫_S ‖g(t)‖) * (∫_S ‖g(t)‖ * ‖Φ(t)‖^2)` when `g` is integrable and `Φ` is
continuous and bounded. -/
lemma re2_weighted_cs {S : Set ℝ} (hS : MeasurableSet S)
    {g Φ : ℝ → ℂ} (hg : Integrable g volume) (hΦ_cont : Continuous Φ)
    {BΦ : ℝ} (hBΦ : 0 ≤ BΦ) (hΦ_le : ∀ t : ℝ, ‖Φ t‖ ≤ BΦ) :
    ‖∫ t in S, g t * Φ t‖ ^ 2 ≤
      (∫ t in S, ‖g t‖) * (∫ t in S, ‖g t‖ * ‖Φ t‖ ^ 2) := by
  have hint1 : IntegrableOn (fun t : ℝ => ‖g t‖) S volume := hg.norm.integrableOn
  have hint2 : IntegrableOn (fun t : ℝ => ‖g t‖ * ‖Φ t‖) S volume :=
    (hg.norm.const_mul BΦ).integrableOn.mono'
      (hg.norm.aestronglyMeasurable.mul hΦ_cont.norm.aestronglyMeasurable).restrict
      (Filter.Eventually.of_forall (fun t => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm BΦ]
        exact mul_le_mul_of_nonneg_left (hΦ_le t) (norm_nonneg _)))
  have hint3 : IntegrableOn (fun t : ℝ => ‖g t‖ * ‖Φ t‖ ^ 2) S volume :=
    (hg.norm.const_mul (BΦ ^ 2)).integrableOn.mono'
      (hg.norm.aestronglyMeasurable.mul (hΦ_cont.norm.pow 2).aestronglyMeasurable).restrict
      (Filter.Eventually.of_forall (fun t => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)), mul_comm (BΦ ^ 2)]
        exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (Φ t)]) (hΦ_le t)) (norm_nonneg _)))
  have hnorm_int : ‖∫ t in S, g t * Φ t‖ ≤ ∫ t in S, ‖g t‖ * ‖Φ t‖ := by
    calc ‖∫ t in S, g t * Φ t‖
        ≤ ∫ t in S, ‖g t * Φ t‖ := norm_integral_le_integral_norm _
      _ = ∫ t in S, ‖g t‖ * ‖Φ t‖ := setIntegral_congr_fun hS (fun t _ => norm_mul _ _)
  have hdisc : (∫ t in S, ‖g t‖ * ‖Φ t‖) ^ 2 ≤ (∫ t in S, ‖g t‖) * (∫ t in S, ‖g t‖ * ‖Φ t‖ ^ 2) := by
    set A := ∫ t in S, ‖g t‖
    set B := ∫ t in S, ‖g t‖ * ‖Φ t‖
    set C := ∫ t in S, ‖g t‖ * ‖Φ t‖ ^ 2
    have hquad : ∀ lam : ℝ, 0 ≤ A * lam ^ 2 - 2 * B * lam + C := by
      intro lam
      have hnn : 0 ≤ ∫ t in S, ‖g t‖ * (lam - ‖Φ t‖) ^ 2 :=
        integral_nonneg (fun t => mul_nonneg (norm_nonneg _) (sq_nonneg _))
      have hexp : (fun t : ℝ => ‖g t‖ * (lam - ‖Φ t‖) ^ 2) =
          fun t : ℝ => (lam ^ 2 * ‖g t‖ - 2 * lam * (‖g t‖ * ‖Φ t‖)) + (‖g t‖ * ‖Φ t‖ ^ 2) := by
        funext t; ring
      have h12 : IntegrableOn (fun t : ℝ => lam ^ 2 * ‖g t‖ - 2 * lam * (‖g t‖ * ‖Φ t‖)) S volume :=
        (hint1.const_mul (lam ^ 2)).sub (hint2.const_mul (2 * lam))
      have hadd := MeasureTheory.integral_add h12 hint3
      have hsub := MeasureTheory.integral_sub (hint1.const_mul (lam ^ 2)) (hint2.const_mul (2 * lam))
      rw [hexp, hadd, hsub, integral_const_mul, integral_const_mul] at hnn
      linarith
    by_cases hA0 : A = 0
    · have h2B : ∀ lam : ℝ, 0 ≤ -2 * B * lam + C := fun lam => by
        have := hquad lam; rw [hA0, zero_mul, zero_sub] at this; linarith
      have hB0 : B = 0 := by
        by_contra hne
        have := h2B ((C + 1) / (2 * B))
        have hcancel : -2 * B * ((C + 1) / (2 * B)) = -(C + 1) := by field_simp [hne]
        linarith
      rw [hB0, hA0]; simp
    · have hA_pos : 0 < A := lt_of_le_of_ne (integral_nonneg (fun _ => norm_nonneg _)) (Ne.symm hA0)
      have hval := hquad (B / A)
      have hrew : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
        field_simp [ne_of_gt hA_pos]; ring
      rw [hrew, div_nonneg_iff] at hval
      rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  exact (sq_le_sq' (by linarith [norm_nonneg (∫ t in S, g t * Φ t)]) hnorm_int).trans hdisc

/-- Continuity and uniform boundedness of `t ↦ re2SA * re2Sseq α * re2Sseq β`. -/
lemma re2_char_triple_cont_bdd {N k : ℕ} {M N₂ Y L B_α B_β : ℝ} (hL1 : 1 ≤ L)
    (hBα : 0 ≤ B_α) (hBβ : 0 ≤ B_β)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {α β : ℕ → ℂ} (hα : InCoeffClass N M (omega27Z L) B_α α)
    (hβ : InCoeffClass N N₂ (omega27Z L) B_β β)
    (χ : DirichletCharacter ℂ k) (ψ : DirichletCharacter ℂ (k * N)) (β_arc : ℝ) :
    let Φ : ℝ → ℂ := fun t => re2SA N L Y k ψ χ β_arc t * re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t
    Continuous Φ ∧ ∃ BΦ : ℝ, 0 ≤ BΦ ∧ ∀ t : ℝ, ‖Φ t‖ ≤ BΦ := by
  intro Φ
  let boxM := Finset.Icc 1 (Nat.floor (2 * M))
  let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
  have hpow_c : ∀ m : ℕ, 1 ≤ m → Continuous (fun t : ℝ => (m : ℂ) ^ (Complex.I * (t : ℂ))) := fun m hm => by
    have heq : (fun t : ℝ => (m : ℂ) ^ (Complex.I * (t : ℂ))) =
        fun t : ℝ => Complex.exp (((t * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) :=
      funext (fun t => by simpa only [Complex.ofReal_natCast] using cpow_I_mul_of_pos (Nat.cast_pos.mpr (by omega)) t)
    rw [heq]; fun_prop
  have hcont : Continuous Φ := by
    have hc1 : Continuous (fun t : ℝ => re2SA N L Y k ψ χ β_arc t) := by
      unfold re2SA
      exact continuous_finset_sum _ (fun a ha => continuous_const.mul
        (hpow_c a (by linarith [(mem_omega27MarkSet_props hL1 hP_disj ha).2.2.1])))
    have hc2 : Continuous (fun t : ℝ => re2Sseq M α (k * N) ψ t) := by
      unfold re2Sseq
      exact continuous_finset_sum _ (fun m hm => continuous_const.mul (hpow_c m (Finset.mem_Icc.mp hm).1))
    have hc3 : Continuous (fun t : ℝ => re2Sseq N₂ β (k * N) ψ t) := by
      unfold re2Sseq
      exact continuous_finset_sum _ (fun n hn => continuous_const.mul (hpow_c n (Finset.mem_Icc.mp hn).1))
    exact (hc1.mul hc2).mul hc3
  refine ⟨hcont, ((omega27MarkSet N L).card : ℝ) * ((boxM.card : ℝ) * B_α) * ((boxN2.card : ℝ) * B_β), by positivity, fun t => ?_⟩
  dsimp only [Φ]
  rw [norm_mul, norm_mul]
  have h1 : ‖re2SA N L Y k ψ χ β_arc t‖ ≤ (omega27MarkSet N L).card := by
    unfold re2SA; refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun a ha => ?_)).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
    have ha_pos : 0 < a := by linarith [(mem_omega27MarkSet_props hL1 hP_disj ha).2.2.1]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_cpow_I_mul_nat ha_pos t, mul_one,
        norm_eC, mul_one, Complex.norm_real, Real.norm_of_nonneg (concretePsi0_bounds _).1]
    exact mul_le_one₀ (mul_le_one₀ (concretePsi0_bounds _).2 (norm_nonneg _) (χ.norm_le_one _))
      (norm_nonneg _) (ψ.norm_le_one _)
  have h2 : ‖re2Sseq M α (k * N) ψ t‖ ≤ (boxM.card : ℝ) * B_α := by
    unfold re2Sseq; refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun m hm => ?_)).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [norm_mul, norm_mul, norm_cpow_I_mul_nat (Finset.mem_Icc.mp hm).1 t, mul_one]
    exact (mul_le_mul (hα.2 m) (ψ.norm_le_one _) (norm_nonneg _) hBα).trans (by rw [mul_one])
  have h3 : ‖re2Sseq N₂ β (k * N) ψ t‖ ≤ (boxN2.card : ℝ) * B_β := by
    unfold re2Sseq; refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun n hn => ?_)).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [norm_mul, norm_mul, norm_cpow_I_mul_nat (Finset.mem_Icc.mp hn).1 t, mul_one]
    exact (mul_le_mul (hβ.2 n) (ψ.norm_le_one _) (norm_nonneg _) hBβ).trans (by rw [mul_one])
  exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)) h3 (norm_nonneg _) (by positivity)

/-- Trivial mark-sum bound `‖re2SA N L Y k ψ χ β_arc t‖^2 ≤ 16 * Y^2`. -/
lemma re2SA_norm_sq_le {N k : ℕ} {Y L : ℝ} (hL1 : 1 ≤ L) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (χ : DirichletCharacter ℂ k) (ψ : DirichletCharacter ℂ (k * N)) (β_arc t : ℝ) :
    ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 ≤ 16 * Y ^ 2 := by
  let Aact := (omega27MarkSet N L).filter (fun (a : ℕ) => concretePsi0 ((a : ℝ) / Y) ≠ 0)
  have hAcard : (Aact.card : ℝ) ≤ 4 * Y := by
    have hsub : Aact ⊆ Finset.Icc 1 (Nat.floor (4 * Y)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨hA, hne⟩
      have hlt : 1 < (a : ℝ) / Y ∧ (a : ℝ) / Y < 4 := by
        by_contra hn; exact hne (concretePsi0_eq_zero_of_not_mem hn)
      exact Finset.mem_Icc.mpr ⟨by linarith [(mem_omega27MarkSet_props hL1 hP_disj hA).2.2.1],
        Nat.le_floor (le_of_lt ((div_lt_iff₀ hY).mp hlt.2))⟩
    have hc : Aact.card ≤ Nat.floor (4 * Y) := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (by exact_mod_cast hc : (Aact.card : ℝ) ≤ (Nat.floor (4 * Y) : ℝ)).trans (Nat.floor_le (by positivity))
  have h1 : ‖re2SA N L Y k ψ χ β_arc t‖ ≤ 4 * Y := by
    unfold re2SA
    have hrew : (∑ a ∈ omega27MarkSet N L,
        ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) * eC (-((a : ℝ) * (N : ℝ) * β_arc)) *
          χ (a : ZMod k) * ψ (a : ZMod (k * N)) * ((a : ℂ) ^ (Complex.I * (t : ℂ)))) =
        ∑ a ∈ Aact,
          ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) * eC (-((a : ℝ) * (N : ℝ) * β_arc)) *
            χ (a : ZMod k) * ψ (a : ZMod (k * N)) * ((a : ℂ) ^ (Complex.I * (t : ℂ))) := by
      dsimp only [Aact]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs with ha
      · rfl
      · push Not at ha; simp [ha]
    rw [hrew]
    refine (norm_sum_le _ _).trans ?_
    have ht : ∀ a ∈ Aact,
        ‖((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) * eC (-((a : ℝ) * (N : ℝ) * β_arc)) *
          χ (a : ZMod k) * ψ (a : ZMod (k * N)) * ((a : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ 1 := by
      intro a ha
      have ha_pos : 0 < a := by linarith [(mem_omega27MarkSet_props hL1 hP_disj (Finset.mem_filter.mp ha).1).2.2.1]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_cpow_I_mul_nat ha_pos t, mul_one,
          norm_eC, mul_one, Complex.norm_real, Real.norm_of_nonneg (concretePsi0_bounds _).1]
      exact mul_le_one₀ (mul_le_one₀ (concretePsi0_bounds _).2 (norm_nonneg _) (χ.norm_le_one _))
        (norm_nonneg _) (ψ.norm_le_one _)
    exact ((Finset.sum_le_sum ht).trans (by simp)).trans hAcard
  have hsq := sq_le_sq' (by linarith [norm_nonneg (re2SA N L Y k ψ χ β_arc t)]) h1
  linarith

/-- Exact Mellin-separation integral representation of each `(χ, ψ)` character sum in Lemma 2.1. -/
lemma re2_lemma21_char_mellin_rep {N k : ℕ} [NeZero N] [NeZero k] (hk1 : 1 ≤ k)
    {M N₂ Y L B_α B_β ξ β_arc : ℝ}
    (hL : 2 ≤ L) (hY : 0 < Y) (hM : 1 ≤ M) (hN₂ : 1 ≤ N₂)
    (hkL : (k : ℝ) ≤ L ^ (7 : ℝ)) (hLk_Z : L ^ (7 : ℝ) ≤ omega27Z L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {α β : ℕ → ℂ} (hα : InCoeffClass N M (omega27Z L) B_α α)
    (hβ : InCoeffClass N N₂ (omega27Z L) B_β β)
    {K_Λ : ℝ → ℂ} (hK_int : Integrable K_Λ volume)
    (hK_inv : ∀ W : ℝ, 1 ≤ W → W ≤ 16 →
      eC (((M * N₂) * Y * (β_arc + ξ / ((N : ℝ) * Y))) * W) =
        ∫ t : ℝ, K_Λ t * ((W : ℂ) ^ (Complex.I * (t : ℂ))))
    (χ : DirichletCharacter ℂ k) (ψ : DirichletCharacter ℂ (k * N)) :
    let boxM := Finset.Icc 1 (Nat.floor (2 * M))
    let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
    let Aact := (omega27MarkSet N L).filter (fun (b : ℕ) => concretePsi0 ((b : ℝ) / Y) ≠ 0)
    let Wact := (Finset.Icc 1 (Nat.floor (4 * (M * N₂)))).filter (fun (w : ℕ) => Nat.Coprime w (k * N))
    let β' : ℝ := β_arc + ξ / ((N : ℝ) * Y)
    let g_b : ℕ → ℂ := fun b => ((concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) * eC (-((b : ℝ) * (N : ℝ) * β_arc))
    let F_bw : ℕ → ℕ → ℂ := fun b w =>
      (∑ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w), α p.1 * β p.2) * eC (((b : ℝ) * (w : ℝ)) * β')
    (∑ b ∈ Aact, g_b b * χ (b : ZMod k) * ψ (b : ZMod (k * N)) *
      ∑ w ∈ Wact, F_bw b w * ψ (w : ZMod (k * N))) =
      ∫ t : ℝ, (K_Λ t * ((((M * N₂) * Y : ℝ) : ℂ) ^ (Complex.I * ((-t : ℝ) : ℂ)))) *
        (re2SA N L Y k ψ χ β_arc t * re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t) := by
  intro boxM boxN2 Aact Wact β' g_b F_bw
  have hL1 : 1 ≤ L := by linarith
  have hXY_pos : 0 < (M * N₂) * Y := by positivity
  let gK : ℝ → ℂ := fun t => K_Λ t * ((((M * N₂) * Y : ℝ) : ℂ) ^ (Complex.I * ((-t : ℝ) : ℂ)))
  let Φ : ℝ → ℂ := fun t => re2SA N L Y k ψ χ β_arc t * re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t
  have hprod_t : ∀ t : ℝ, gK t * Φ t =
      ∑ b ∈ Aact, g_b b * χ (b : ZMod k) * ψ (b : ZMod (k * N)) *
        ∑ w ∈ Wact, ((∑ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w), α p.1 * β p.2) *
          ψ (w : ZMod (k * N))) *
          (K_Λ t * (((((b : ℝ) * (w : ℝ)) / ((M * N₂) * Y) : ℝ) : ℂ) ^ (Complex.I * (t : ℂ)))) := by
    intro t
    have hSA : re2SA N L Y k ψ χ β_arc t =
        ∑ b ∈ Aact, g_b b * χ (b : ZMod k) * ψ (b : ZMod (k * N)) * ((b : ℂ) ^ (Complex.I * (t : ℂ))) := by
      unfold re2SA; dsimp only [Aact, g_b]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      split_ifs with hb
      · ring
      · push Not at hb; simp [hb]
    have hSαβ : re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t =
        ∑ w ∈ Wact, (∑ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w), α p.1 * β p.2) *
          ψ (w : ZMod (k * N)) * ((w : ℂ) ^ (Complex.I * (t : ℂ))) := by
      unfold re2Sseq; rw [Finset.sum_mul_sum, ← Finset.sum_product']
      let act := (boxM ×ˢ boxN2).filter (fun p => α p.1 ≠ 0 ∧ β p.2 ≠ 0)
      have hact : (∑ p ∈ boxM ×ˢ boxN2,
          (α p.1 * ψ (p.1 : ZMod (k * N)) * ((p.1 : ℂ) ^ (Complex.I * (t : ℂ)))) *
          (β p.2 * ψ (p.2 : ZMod (k * N)) * ((p.2 : ℂ) ^ (Complex.I * (t : ℂ))))) =
          ∑ p ∈ act, α p.1 * β p.2 * ψ ((p.1 * p.2 : ℕ) : ZMod (k * N)) *
            (((p.1 * p.2 : ℕ) : ℂ) ^ (Complex.I * (t : ℂ))) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun p hp => ?_)
        have hm1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
        have hn1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
        split_ifs with h
        · rw [Nat.cast_mul, map_mul, cpow_I_mul_natCast_mul hm1 hn1 t]; ring
        · by_cases h1 : α p.1 = 0
          · simp [h1]
          · have h2 : β p.2 = 0 := by by_contra hn; exact h ⟨h1, hn⟩
            simp [h2]
      rw [hact]
      have hmaps : ∀ p ∈ act, p.1 * p.2 ∈ Wact := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmn, hαne, hβne⟩
        have hαp := hα.1 p.1 hαne; have hβp := hβ.1 p.2 hβne
        have hm1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmn).1).1
        have hn1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmn).2).1
        have hcopk : Nat.Coprime (p.1 * p.2) k := Nat.Coprime.mul_left
          (Nat.coprime_of_dvd (fun q hq hq1 hqk => by
            have := hαp.2.2.1 q hq hq1
            have : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hqk
            linarith))
          (Nat.coprime_of_dvd (fun q hq hq2 hqk => by
            have := hβp.2.2.1 q hq hq2
            have : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hqk
            linarith))
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hn1,
          Nat.le_floor (by push_cast; nlinarith [hαp.2.1, hβp.2.1])⟩,
          Nat.Coprime.mul_right hcopk (Nat.Coprime.mul_left hαp.2.2.2 hβp.2.2.2)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [mul_assoc, Finset.sum_mul]
      have hsub := Finset.filter_subset_filter (fun p : ℕ × ℕ => p.1 * p.2 = w)
        (Finset.filter_subset (fun p : ℕ × ℕ => α p.1 ≠ 0 ∧ β p.2 ≠ 0) (boxM ×ˢ boxN2))
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]; ring)
      · intro p hp1 hp2
        have hnot : ¬ (α p.1 ≠ 0 ∧ β p.2 ≠ 0) := fun h =>
          hp2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1, h⟩, (Finset.mem_filter.mp hp1).2⟩)
        by_cases h1 : α p.1 = 0
        · simp [h1]
        · have h2 : β p.2 = 0 := by by_contra hn; exact hnot ⟨h1, hn⟩
          simp [h2]
    dsimp only [Φ, gK]
    rw [mul_assoc (re2SA N L Y k ψ χ β_arc t), hSA, hSαβ, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      exact_mod_cast (show 0 < b by linarith [(mem_omega27MarkSet_props hL1 hP_disj (Finset.mem_filter.mp hb).1).2.2.1])
    rw [← mul_assoc, mul_comm (K_Λ t * _), mul_assoc, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun w hw => ?_)
    have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).1
    have hdiv := cpow_I_mul_div (mul_pos hb_pos hw_pos) hXY_pos t
    have hmul := cpow_I_mul_mul hb_pos hw_pos t
    rw [hmul] at hdiv
    simp only [Complex.ofReal_natCast] at hdiv
    rw [hdiv]; ring
  have hint_bw : ∀ b ∈ Aact, ∀ w ∈ Wact,
      Integrable (fun t : ℝ => K_Λ t * (((((b : ℝ) * (w : ℝ)) / ((M * N₂) * Y) : ℝ) : ℂ) ^ (Complex.I * (t : ℂ)))) volume := by
    intro b hb w hw
    have hb_pos : (0 : ℝ) < (b : ℝ) := by
      exact_mod_cast (show 0 < b by linarith [(mem_omega27MarkSet_props hL1 hP_disj (Finset.mem_filter.mp hb).1).2.2.1])
    have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).1
    have hW_pos : 0 < ((b : ℝ) * (w : ℝ)) / ((M * N₂) * Y) := by positivity
    refine hK_int.norm.mono' ?_ (Filter.Eventually.of_forall (fun t => by
      rw [norm_mul, norm_cpow_I_mul_of_pos hW_pos t, mul_one]))
    have hc : Continuous (fun t : ℝ => ((((b : ℝ) * (w : ℝ)) / ((M * N₂) * Y) : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))) := by
      have heq : (fun t : ℝ => ((((b : ℝ) * (w : ℝ)) / ((M * N₂) * Y) : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))) =
          fun t : ℝ => Complex.exp (((t * Real.log (((b : ℝ) * (w : ℝ)) / ((M * N₂) * Y)) : ℝ) : ℂ) * Complex.I) :=
        funext (cpow_I_mul_of_pos hW_pos)
      rw [heq]; fun_prop
    exact hK_int.aestronglyMeasurable.mul hc.aestronglyMeasurable
  symm
  change (∫ t : ℝ, gK t * Φ t) = _
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hprod_t),
      MeasureTheory.integral_finset_sum _ (fun b hb =>
        Integrable.const_mul (MeasureTheory.integrable_finset_sum _ (fun w hw => (hint_bw b hb w hw).const_mul _)) _)]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  have hpull_b := MeasureTheory.integral_const_mul (μ := volume)
    (g_b b * χ (b : ZMod k) * ψ (b : ZMod (k * N)))
    (fun t : ℝ => ∑ w ∈ Wact,
      ((∑ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w), α p.1 * β p.2) * ψ (w : ZMod (k * N))) *
        (K_Λ t * (((((b : ℝ) * (w : ℝ)) / ((M * N₂) * Y) : ℝ) : ℂ) ^ (Complex.I * (t : ℂ)))))
  refine hpull_b.trans (congr_arg _ ?_)
  refine (MeasureTheory.integral_finset_sum _ (fun w hw => (hint_bw b hb w hw).const_mul _)).trans
    (Finset.sum_congr rfl (fun w hw => ?_))
  have hpull_w := MeasureTheory.integral_const_mul (μ := volume)
    ((∑ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w), α p.1 * β p.2) * ψ (w : ZMod (k * N)))
    (fun t : ℝ => K_Λ t * (((((b : ℝ) * (w : ℝ)) / ((M * N₂) * Y) : ℝ) : ℂ) ^ (Complex.I * (t : ℂ))))
  refine hpull_w.trans ?_
  dsimp only [F_bw]
  by_cases hsum0 : (∑ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w), α p.1 * β p.2) = 0
  · simp [hsum0]
  · have hex : ∃ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w), α p.1 * β p.2 ≠ 0 := by
      by_contra hno; push Not at hno; exact hsum0 (Finset.sum_eq_zero hno)
    rcases hex with ⟨⟨m, n⟩, hmn, hne⟩
    have hαp := hα.1 m (left_ne_zero_of_mul hne); have hβp := hβ.1 n (right_ne_zero_of_mul hne)
    have hw_eq : (w : ℝ) = (m : ℝ) * (n : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hmn).2.symm
    have hb_ran : 1 < (b : ℝ) / Y ∧ (b : ℝ) / Y < 4 := by
      by_contra hn; exact (Finset.mem_filter.mp hb).2 (concretePsi0_eq_zero_of_not_mem hn)
    have hW1 : 1 ≤ ((b : ℝ) * (w : ℝ)) / ((M * N₂) * Y) := by
      rw [one_le_div hXY_pos, hw_eq]
      have h1 : Y < (b : ℝ) := (one_lt_div hY).mp hb_ran.1
      have h2 : M * N₂ < (m : ℝ) * (n : ℝ) := mul_lt_mul'' hαp.1 hβp.1 (by positivity) (by positivity)
      nlinarith
    have hW16 : ((b : ℝ) * (w : ℝ)) / ((M * N₂) * Y) ≤ 16 := by
      rw [div_le_iff₀ hXY_pos, hw_eq]
      have h1 : (b : ℝ) < 4 * Y := (div_lt_iff₀ hY).mp hb_ran.2
      have h2 : (m : ℝ) * (n : ℝ) ≤ 4 * (M * N₂) := by nlinarith [hαp.2.1, hβp.2.1]
      nlinarith
    have hinvW := hK_inv (((b : ℝ) * (w : ℝ)) / ((M * N₂) * Y)) hW1 hW16
    have hΛW : ((M * N₂) * Y * (β_arc + ξ / ((N : ℝ) * Y))) * (((b : ℝ) * (w : ℝ)) / ((M * N₂) * Y)) =
        (b : ℝ) * (w : ℝ) * β' := by dsimp only [β']; field_simp [ne_of_gt hXY_pos]
    rw [hΛW] at hinvW; rw [hinvW, mul_assoc, mul_comm (ψ _), ← mul_assoc]; rfl

/-- Trivial bound on the number of Dirichlet characters modulo `k`. -/
private lemma card_dirichletChar_le (k : ℕ) [NeZero k] :
    ((Finset.univ : Finset (DirichletCharacter ℂ k)).card : ℝ) ≤ (k : ℝ) := by
  have h1 : (Finset.univ : Finset (DirichletCharacter ℂ k)).card = k.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ k
  rw [h1]; exact_mod_cast Nat.totient_le k

/-- Squared Mellin-separation bound at a fixed `(χ, ψ)` pair in Lemma 2.1. -/
private lemma re2_lemma21_char_sq_bd {N k : ℕ} [NeZero N] [NeZero k] (hk1 : 1 ≤ k)
    {M N₂ Y L B_α B_β T_M ξ β_arc : ℝ}
    (hL : 2 ≤ L) (hY : 0 < Y) (hM : 1 ≤ M) (hN₂ : 1 ≤ N₂) (hBα : 0 ≤ B_α) (hBβ : 0 ≤ B_β)
    (hkL : (k : ℝ) ≤ L ^ (7 : ℝ)) (hLk_Z : L ^ (7 : ℝ) ≤ omega27Z L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {α β : ℕ → ℂ} (hα : InCoeffClass N M (omega27Z L) B_α α)
    (hβ : InCoeffClass N N₂ (omega27Z L) B_β β)
    {K_Λ : ℝ → ℂ} (hK_int : Integrable K_Λ volume)
    (hK_inv : ∀ W : ℝ, 1 ≤ W → W ≤ 16 →
      eC (((M * N₂) * Y * (β_arc + ξ / ((N : ℝ) * Y))) * W) =
        ∫ t : ℝ, K_Λ t * ((W : ℂ) ^ (Complex.I * (t : ℂ))))
    (χ : DirichletCharacter ℂ k) (ψ : DirichletCharacter ℂ (k * N)) :
    let boxM := Finset.Icc 1 (Nat.floor (2 * M))
    let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
    let Aact := (omega27MarkSet N L).filter (fun (b : ℕ) => concretePsi0 ((b : ℝ) / Y) ≠ 0)
    let Wact := (Finset.Icc 1 (Nat.floor (4 * (M * N₂)))).filter (fun (w : ℕ) => Nat.Coprime w (k * N))
    let β' : ℝ := β_arc + ξ / ((N : ℝ) * Y)
    let g_b : ℕ → ℂ := fun b => ((concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) * eC (-((b : ℝ) * (N : ℝ) * β_arc))
    let F_bw : ℕ → ℕ → ℂ := fun b w =>
      (∑ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w), α p.1 * β p.2) * eC (((b : ℝ) * (w : ℝ)) * β')
    ‖∑ b ∈ Aact, g_b b * χ (b : ZMod k) * ψ (b : ZMod (k * N)) *
      ∑ w ∈ Wact, F_bw b w * ψ (w : ZMod (k * N))‖ ^ 2 ≤
    2 * (∫ t : ℝ, ‖K_Λ t‖) *
      (∫ t in {t : ℝ | |t| ≤ T_M}, ‖K_Λ t‖ *
        (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) +
    2 * (∫ t in {t : ℝ | T_M < |t|}, ‖K_Λ t‖) *
      (∫ t in {t : ℝ | T_M < |t|}, ‖K_Λ t‖ *
        (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) := by
  intro boxM boxN2 Aact Wact β' g_b F_bw
  have hL1 : 1 ≤ L := by linarith
  have hXY_pos : 0 < (M * N₂) * Y := by positivity
  let gK : ℝ → ℂ := fun t => K_Λ t * ((((M * N₂) * Y : ℝ) : ℂ) ^ (Complex.I * ((-t : ℝ) : ℂ)))
  let Φ : ℝ → ℂ := fun t => re2SA N L Y k ψ χ β_arc t * re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t
  have hgK_norm : ∀ t : ℝ, ‖gK t‖ = ‖K_Λ t‖ := fun t => by
    dsimp only [gK]; rw [norm_mul, norm_cpow_I_mul_of_pos hXY_pos (-t), mul_one]
  have hgK_int : Integrable gK volume := by
    refine hK_int.norm.mono' ?_ (Filter.Eventually.of_forall (fun t => by rw [hgK_norm]))
    have hc : Continuous (fun t : ℝ => ((((M * N₂) * Y : ℝ) : ℂ) ^ (Complex.I * ((-t : ℝ) : ℂ)))) := by
      have heq : (fun t : ℝ => ((((M * N₂) * Y : ℝ) : ℂ) ^ (Complex.I * ((-t : ℝ) : ℂ)))) =
          fun t : ℝ => Complex.exp ((((-t) * Real.log ((M * N₂) * Y) : ℝ) : ℂ) * Complex.I) :=
        funext (fun t => cpow_I_mul_of_pos hXY_pos (-t))
      rw [heq]; fun_prop
    exact hK_int.aestronglyMeasurable.mul hc.aestronglyMeasurable
  have hrep : (∑ b ∈ Aact, g_b b * χ (b : ZMod k) * ψ (b : ZMod (k * N)) *
      ∑ w ∈ Wact, F_bw b w * ψ (w : ZMod (k * N))) = ∫ t : ℝ, gK t * Φ t :=
    re2_lemma21_char_mellin_rep hk1 hL hY hM hN₂ hkL hLk_Z hP_disj hα hβ hK_int hK_inv χ ψ
  rw [hrep]
  obtain ⟨hΦ_cont, BΦ, hBΦ, hΦ_le⟩ := re2_char_triple_cont_bdd hL1 hBα hBβ hP_disj hα hβ χ ψ β_arc
  have hint_full : Integrable (fun t : ℝ => gK t * Φ t) volume :=
    (hgK_int.norm.const_mul BΦ).mono' (hgK_int.aestronglyMeasurable.mul hΦ_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun t => by
        rw [norm_mul, mul_comm BΦ]
        exact mul_le_mul_of_nonneg_left (hΦ_le t) (norm_nonneg _)))
  let S1 : Set ℝ := {t : ℝ | |t| ≤ T_M}
  let S2 : Set ℝ := {t : ℝ | T_M < |t|}
  have hmeas1 : MeasurableSet S1 := measurableSet_le continuous_abs.measurable measurable_const
  have hmeas2 : MeasurableSet S2 := measurableSet_lt measurable_const continuous_abs.measurable
  have hsplit : (∫ t : ℝ, gK t * Φ t) = (∫ t in S1, gK t * Φ t) + (∫ t in S2, gK t * Φ t) := by
    have hunion : (Set.univ : Set ℝ) = S1 ∪ S2 := by
      ext t; simp only [Set.mem_univ, Set.mem_union, S1, S2, Set.mem_setOf_eq, true_iff]; exact le_or_gt |t| T_M
    have hdisj : Disjoint S1 S2 := Set.disjoint_left.mpr (fun _ h1 h2 =>
      not_lt_of_ge (Set.mem_setOf_eq.mp h1) (Set.mem_setOf_eq.mp h2))
    rw [← setIntegral_univ, hunion, setIntegral_union hdisj hmeas2 hint_full.integrableOn hint_full.integrableOn]
  have hsq2 : ‖∫ t : ℝ, gK t * Φ t‖ ^ 2 ≤
      2 * ‖∫ t in S1, gK t * Φ t‖ ^ 2 + 2 * ‖∫ t in S2, gK t * Φ t‖ ^ 2 := by
    rw [hsplit]
    have h1 := sq_le_sq'
      (by linarith [norm_nonneg ((∫ t in S1, gK t * Φ t) + (∫ t in S2, gK t * Φ t)),
          norm_nonneg (∫ t in S1, gK t * Φ t), norm_nonneg (∫ t in S2, gK t * Φ t)])
      (norm_add_le (∫ t in S1, gK t * Φ t) (∫ t in S2, gK t * Φ t))
    nlinarith [sq_nonneg (‖∫ t in S1, gK t * Φ t‖ - ‖∫ t in S2, gK t * Φ t‖)]
  have hcs1 := re2_weighted_cs hmeas1 hgK_int hΦ_cont hBΦ hΦ_le
  have hcs2 := re2_weighted_cs hmeas2 hgK_int hΦ_cont hBΦ hΦ_le
  simp_rw [hgK_norm] at hcs1 hcs2
  have hS1_le : ∫ t in S1, ‖K_Λ t‖ ≤ ∫ t : ℝ, ‖K_Λ t‖ :=
    setIntegral_le_integral hK_int.norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
  have hΦsq : ∀ t : ℝ, ‖Φ t‖ ^ 2 =
      ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2 := by
    intro t; dsimp only [Φ]; rw [norm_mul, norm_mul, mul_pow, mul_pow]
  simp_rw [← hΦsq]
  have h1 := hcs1.trans (mul_le_mul_of_nonneg_right hS1_le
    (integral_nonneg (fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))))
  linarith

/-- Per-`(k, β_arc)` Parseval + Mellin-separation bound in Lemma 2.1. -/
lemma re2_lemma21_per_kbeta {N k : ℕ} [NeZero N] [NeZero k] (hN2 : 2 ≤ N) (hk1 : 1 ≤ k)
    {M N₂ Y L B_α B_β C_X T_ξ T_M C_sep S_sup ξ β_arc : ℝ}
    (hL : 2 ≤ L) (hY : 0 < Y) (hM : 1 ≤ M) (hN₂ : 1 ≤ N₂) (hBα : 0 ≤ B_α) (hBβ : 0 ≤ B_β)
    (hCX : 1 ≤ C_X) (hX_le : M * N₂ ≤ C_X * (N : ℝ)) (hTξ : 1 ≤ T_ξ) (hTM : 1 ≤ T_M)
    (hCsep : 1 ≤ C_sep) (hSsup_nn : 0 ≤ S_sup)
    (hkL : (k : ℝ) ≤ L ^ (7 : ℝ))
    (hLk_band : L ^ (7 : ℝ) < Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)))
    (hLk_Z : L ^ (7 : ℝ) ≤ omega27Z L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hξ : |ξ| ≤ T_ξ) (hβ_abs : |β_arc| ≤ 2 * L ^ (7 : ℝ) / ((N : ℝ) * Y))
    {α β : ℕ → ℂ} (hα : InCoeffClass N M (omega27Z L) B_α α)
    (hβ : InCoeffClass N N₂ (omega27Z L) B_β β)
    {K_Λ : ℝ → ℂ} (hK_int : Integrable K_Λ volume)
    (hK_inv : ∀ W : ℝ, 1 ≤ W → W ≤ 16 →
      eC (((M * N₂) * Y * (β_arc + ξ / ((N : ℝ) * Y))) * W) =
        ∫ t : ℝ, K_Λ t * ((W : ℂ) ^ (Complex.I * (t : ℂ))))
    (hK_L1 : ∫ t : ℝ, ‖K_Λ t‖ ≤ C_sep * (1 + |(M * N₂) * Y * (β_arc + ξ / ((N : ℝ) * Y))|) ^ 2)
    (hK_tail : ∀ T : ℝ, 0 < T →
      ∫ t in {t : ℝ | T < |t|}, ‖K_Λ t‖ ≤
        C_sep * (1 + |(M * N₂) * Y * (β_arc + ξ / ((N : ℝ) * Y))|) ^ 2 / T)
    (hSsup : ∀ (χ : DirichletCharacter ℂ k) (t : ℝ), |t| ≤ T_M →
      (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        (∑ ψ : DirichletCharacter ℂ (k * N),
          ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤ S_sup) :
    (∑ h ∈ Finset.range (k * N), ‖re2Sphi N M N₂ Y L α β ξ ((h : ℝ) / ((k * N : ℕ) : ℝ) + β_arc)‖ ^ 2) ≤
      (k : ℝ) * ((N : ℝ) * Y) *
        (2 * C_sep ^ 2 * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup +
         2 * C_sep ^ 2 * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 *
           16 * (4 * C_X + 1) * 16 * 128 * (k : ℝ) * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 *
           (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2) := by
  haveI : NeZero (k * N) := ⟨mul_ne_zero (NeZero.ne k) (NeZero.ne N)⟩
  have hL1 : 1 ≤ L := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let boxM := Finset.Icc 1 (Nat.floor (2 * M))
  let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
  let Aact := (omega27MarkSet N L).filter (fun (b : ℕ) => concretePsi0 ((b : ℝ) / Y) ≠ 0)
  let Wact := (Finset.Icc 1 (Nat.floor (4 * (M * N₂)))).filter (fun (w : ℕ) => Nat.Coprime w (k * N))
  let β' : ℝ := β_arc + ξ / ((N : ℝ) * Y)
  let Λ : ℝ := (M * N₂) * Y * β'
  let g_b : ℕ → ℂ := fun b => ((concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) * eC (-((b : ℝ) * (N : ℝ) * β_arc))
  let F_bw : ℕ → ℕ → ℂ := fun b w =>
    (∑ p ∈ (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = w), α p.1 * β p.2) * eC (((b : ℝ) * (w : ℝ)) * β')
  have hAcop : ∀ b ∈ Aact, Nat.Coprime b (k * N) := by
    intro b hb
    have hpr := mem_omega27MarkSet_props hL1 hP_disj (Finset.mem_filter.mp hb).1
    have hcopk : Nat.Coprime b k := by
      refine Nat.coprime_of_dvd (fun p hp hpb hpk => ?_)
      have hp_min := (mem_omega27BandUnion_props hL1 (hpr.2.2.2.2.2 p hp hpb).1).2.2.1
      have hpk' : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hpk
      linarith
    exact Nat.Coprime.mul_right hcopk hpr.2.1
  -- Step 1: Rewrite `re2Sphi` into the exact shape of `combined_parseval_mod_kN`.
  have hSφ_rew : ∀ h : ℕ,
      re2Sphi N M N₂ Y L α β ξ ((h : ℝ) / ((k * N : ℕ) : ℝ) + β_arc) =
      ∑ b ∈ Aact, g_b b * eC (-((b : ℝ) * (h : ℝ) / (k : ℝ))) *
        ∑ w ∈ Wact, F_bw b w * eC ((h : ℝ) * ((b * w : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)) := by
    intro h
    unfold re2Sphi; dsimp only [Aact]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    split_ifs with hpsi
    · have hpre : ((concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
          eC (-((b : ℝ) * (N : ℝ) * ((h : ℝ) / ((k * N : ℕ) : ℝ) + β_arc))) =
          g_b b * eC (-((b : ℝ) * (h : ℝ) / (k : ℝ))) := by
        dsimp only [g_b]
        conv_rhs => rw [mul_assoc, ← eC_add]
        congr 2
        have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        have hNr : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
        push_cast; field_simp [hkr, hNr]; ring
      rw [hpre]; congr 1
      let act := (boxM ×ˢ boxN2).filter (fun p => α p.1 ≠ 0 ∧ β p.2 ≠ 0)
      have h1 :
          (∑ m ∈ boxM, ∑ n ∈ boxN2, α m * β n *
            eC ((b : ℝ) * (m : ℝ) * (n : ℝ) * ((h : ℝ) / ((k * N : ℕ) : ℝ) + β_arc + ξ / ((N : ℝ) * Y)))) =
          ∑ p ∈ act, α p.1 * β p.2 *
            eC (((b : ℝ) * ((p.1 * p.2 : ℕ) : ℝ)) * β') *
            eC ((h : ℝ) * ((b * (p.1 * p.2) : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)) := by
        rw [← Finset.sum_product', Finset.sum_filter]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        split_ifs with hp
        · conv_rhs => rw [mul_assoc, ← eC_add]
          congr 2; dsimp only [β']; push_cast; ring
        · by_cases h1 : α p.1 = 0
          · simp [h1]
          · have h2 : β p.2 = 0 := by by_contra hn; exact hp ⟨h1, hn⟩
            simp [h2]
      rw [h1]
      have hmaps : ∀ p ∈ act, p.1 * p.2 ∈ Wact := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmn, hαne, hβne⟩
        have hαp := hα.1 p.1 hαne; have hβp := hβ.1 p.2 hβne
        have hm1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmn).1).1
        have hn1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hmn).2).1
        have hcopk : Nat.Coprime (p.1 * p.2) k := Nat.Coprime.mul_left
          (Nat.coprime_of_dvd (fun q hq hq1 hqk => by
            have := hαp.2.2.1 q hq hq1
            have : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hqk
            linarith))
          (Nat.coprime_of_dvd (fun q hq hq2 hqk => by
            have := hβp.2.2.1 q hq hq2
            have : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hqk
            linarith))
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hn1,
          Nat.le_floor (by push_cast; nlinarith [hαp.2.1, hβp.2.1])⟩,
          Nat.Coprime.mul_right hcopk (Nat.Coprime.mul_left hαp.2.2.2 hβp.2.2.2)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      dsimp only [F_bw]
      rw [mul_assoc, Finset.sum_mul]
      have hsub := Finset.filter_subset_filter (fun p : ℕ × ℕ => p.1 * p.2 = w)
        (Finset.filter_subset (fun p : ℕ × ℕ => α p.1 ≠ 0 ∧ β p.2 ≠ 0) (boxM ×ˢ boxN2))
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]; ring)
      · intro p hp1 hp2
        have hnot : ¬ (α p.1 ≠ 0 ∧ β p.2 ≠ 0) := fun h =>
          hp2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1, h⟩, (Finset.mem_filter.mp hp1).2⟩)
        by_cases h1 : α p.1 = 0
        · simp [h1]
        · have h2 : β p.2 = 0 := by by_contra hn; exact hnot ⟨h1, hn⟩
          simp [h2]
    · push Not at hpsi; simp [hpsi]
  -- Step 2: Bound `1 + |Λ| ≤ 1 + C_X * (2 L^7 + T_ξ)`.
  have hΛ_bd : 1 + |Λ| ≤ 1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ) := by
    have hβ'_bd : |β'| ≤ (2 * L ^ (7 : ℝ) + T_ξ) / ((N : ℝ) * Y) := by
      dsimp only [β']
      calc |β_arc + ξ / ((N : ℝ) * Y)| ≤ |β_arc| + |ξ / ((N : ℝ) * Y)| := abs_add_le _ _
        _ ≤ 2 * L ^ (7 : ℝ) / ((N : ℝ) * Y) + T_ξ / ((N : ℝ) * Y) := by
              rw [abs_div, abs_of_pos (mul_pos hN_pos hY)]
              exact add_le_add hβ_abs (div_le_div_of_nonneg_right hξ (le_of_lt (mul_pos hN_pos hY)))
        _ = (2 * L ^ (7 : ℝ) + T_ξ) / ((N : ℝ) * Y) := by ring
    dsimp only [Λ]
    rw [abs_mul, abs_of_pos (by positivity : 0 < (M * N₂) * Y)]
    have h1 := mul_le_mul_of_nonneg_left hβ'_bd (by positivity : 0 ≤ (M * N₂) * Y)
    have h2 : (M * N₂) * Y * ((2 * L ^ (7 : ℝ) + T_ξ) / ((N : ℝ) * Y)) ≤ C_X * (2 * L ^ (7 : ℝ) + T_ξ) := by
      rw [show (M * N₂) * Y * ((2 * L ^ (7 : ℝ) + T_ξ) / ((N : ℝ) * Y)) =
        ((M * N₂) / (N : ℝ)) * (2 * L ^ (7 : ℝ) + T_ξ) by field_simp [ne_of_gt hN_pos, ne_of_gt hY]]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hN_pos).mpr hX_le) (by positivity)
    linarith
  have hKL1_bd : ∫ t : ℝ, ‖K_Λ t‖ ≤ C_sep * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 2 :=
    hK_L1.trans (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg Λ]) hΛ_bd) (by linarith))
  have hKtail_bd : ∫ t in {t : ℝ | T_M < |t|}, ‖K_Λ t‖ ≤
      C_sep * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 2 / T_M :=
    (hK_tail T_M (by linarith)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [abs_nonneg Λ]) hΛ_bd) (by linarith)) (by linarith))
  -- Step 3: Mellin representation of each `(χ, ψ)` sum + split at `|t| ≤ T_M`.
  have hchar_bd : ∀ (χ : DirichletCharacter ℂ k) (ψ : DirichletCharacter ℂ (k * N)),
      ‖∑ b ∈ Aact, g_b b * χ (b : ZMod k) * ψ (b : ZMod (k * N)) *
        ∑ w ∈ Wact, F_bw b w * ψ (w : ZMod (k * N))‖ ^ 2 ≤
      2 * (∫ t : ℝ, ‖K_Λ t‖) *
        (∫ t in {t : ℝ | |t| ≤ T_M}, ‖K_Λ t‖ *
          (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) +
      2 * (∫ t in {t : ℝ | T_M < |t|}, ‖K_Λ t‖) *
        (∫ t in {t : ℝ | T_M < |t|}, ‖K_Λ t‖ *
          (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) :=
    fun χ ψ => re2_lemma21_char_sq_bd hk1 hL hY hM hN₂ hBα hBβ hkL hLk_Z hP_disj hα hβ hK_int hK_inv χ ψ
  -- Step 4: Apply `combined_parseval_mod_kN`, sum `hchar_bd` over `ψ` and `χ`!
  simp_rw [hSφ_rew]
  refine (combined_parseval_mod_kN (k := k) (N := N) Aact Wact hAcop
    (fun w hw => (Finset.mem_filter.mp hw).2) g_b F_bw).trans ?_
  have hint_sq : ∀ (χ : DirichletCharacter ℂ k) (ψ : DirichletCharacter ℂ (k * N)) (S : Set ℝ),
      IntegrableOn (fun t : ℝ => ‖K_Λ t‖ *
        (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2))
        S volume := by
    intro χ ψ S
    obtain ⟨hΦ_cont, BΦ, hBΦ, hΦ_le⟩ := re2_char_triple_cont_bdd hL1 hBα hBβ hP_disj hα hβ χ ψ β_arc
    have heq : (fun t : ℝ => ‖K_Λ t‖ *
        (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) =
        fun t : ℝ => ‖K_Λ t‖ * ‖re2SA N L Y k ψ χ β_arc t * re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t‖ ^ 2 := by
      funext t; rw [norm_mul, norm_mul, mul_pow, mul_pow]
    rw [heq]
    exact (hK_int.norm.const_mul (BΦ ^ 2)).integrableOn.mono'
      (hK_int.norm.aestronglyMeasurable.mul (hΦ_cont.norm.pow 2).aestronglyMeasurable).restrict
      (Filter.Eventually.of_forall (fun t => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)), mul_comm (BΦ ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [norm_nonneg (re2SA N L Y k ψ χ β_arc t * re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t)]) (hΦ_le t))
          (norm_nonneg _)))
  have hper_χ : ∀ χ : DirichletCharacter ℂ k,
      (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ (k * N),
          ‖∑ b ∈ Aact, g_b b * χ (b : ZMod k) * ψ (b : ZMod (k * N)) *
            ∑ w ∈ Wact, F_bw b w * ψ (w : ZMod (k * N))‖ ^ 2 ≤
      ((N : ℝ) * Y) *
        (2 * C_sep ^ 2 * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup +
         2 * C_sep ^ 2 * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 *
           16 * (4 * C_X + 1) * 16 * 128 * (k : ℝ) * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 *
           (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2) := by
    intro χ
    have hsum_bd := Finset.sum_le_sum (fun ψ (_ : ψ ∈ Finset.univ) => hchar_bd χ ψ)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_bd
    have hq_pos : (0 : ℝ) < ((k * N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k * N)))
    have hphi_pos : (0 : ℝ) < ((k * N).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (k * N)))
    -- Piece 1 (`|t| ≤ T_M`):
    have hpiece1 :
        (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
          (2 * (∫ t : ℝ, ‖K_Λ t‖) *
            ∑ ψ : DirichletCharacter ℂ (k * N),
              ∫ t in {t : ℝ | |t| ≤ T_M}, ‖K_Λ t‖ *
                (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) ≤
        ((N : ℝ) * Y) * (2 * C_sep ^ 2 * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup) := by
      rw [← MeasureTheory.integral_finset_sum _ (fun ψ _ => hint_sq χ ψ _)]
      have hpt1 : ∀ t ∈ {t : ℝ | |t| ≤ T_M},
          ∑ ψ : DirichletCharacter ℂ (k * N),
            ‖K_Λ t‖ * (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤
          ‖K_Λ t‖ * (((N : ℝ) * Y) * (((k * N).totient : ℝ) / ((k * N : ℕ) : ℝ)) * S_sup) := by
        intro t ht
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hs := hSsup χ t ht
        have hfac_pos : 0 < (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) := by positivity
        have hinv : ((1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)))⁻¹ =
            ((N : ℝ) * Y) * (((k * N).totient : ℝ) / ((k * N : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hN_pos, ne_of_gt hY, ne_of_gt hq_pos, ne_of_gt hphi_pos]
        rw [← hinv]; exact (le_inv_mul_iff₀ hfac_pos).mpr hs
      have hle1 := setIntegral_mono_on (MeasureTheory.integrable_finset_sum _ (fun ψ _ => hint_sq χ ψ _))
        (hK_int.norm.integrableOn.mul_const _) (measurableSet_le continuous_abs.measurable measurable_const) hpt1
      rw [integral_mul_const] at hle1
      have hS1_le := setIntegral_le_integral (s := {t : ℝ | |t| ≤ T_M}) hK_int.norm
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      calc
        (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) * (2 * (∫ t : ℝ, ‖K_Λ t‖) *
            ∫ t in {t : ℝ | |t| ≤ T_M}, ∑ ψ : DirichletCharacter ℂ (k * N),
              ‖K_Λ t‖ * (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2))
            ≤ (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) * (2 * (∫ t : ℝ, ‖K_Λ t‖) *
                ((∫ t : ℝ, ‖K_Λ t‖) * (((N : ℝ) * Y) * (((k * N).totient : ℝ) / ((k * N : ℕ) : ℝ)) * S_sup))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (hle1.trans (mul_le_mul_of_nonneg_right hS1_le (by positivity))) (by positivity)) (by positivity)
        _ = ((N : ℝ) * Y) * (2 * (∫ t : ℝ, ‖K_Λ t‖) ^ 2 * S_sup) := by
              field_simp [ne_of_gt hq_pos, ne_of_gt hphi_pos]
        _ ≤ ((N : ℝ) * Y) * (2 * (C_sep * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 2) ^ 2 * S_sup) := by
              have hnnK : 0 ≤ ∫ t : ℝ, ‖K_Λ t‖ := integral_nonneg (f := fun t : ℝ => ‖K_Λ t‖) (fun t => norm_nonneg (K_Λ t))
              have hsq := sq_le_sq' (by linarith) hKL1_bd
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hSsup_nn) (by positivity)
        _ = ((N : ℝ) * Y) * (2 * C_sep ^ 2 * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup) := by ring
    -- Piece 2 (`|t| > T_M`):
    have hpiece2 :
        (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
          (2 * (∫ t in {t : ℝ | T_M < |t|}, ‖K_Λ t‖) *
            ∑ ψ : DirichletCharacter ℂ (k * N),
              ∫ t in {t : ℝ | T_M < |t|}, ‖K_Λ t‖ *
                (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) ≤
        ((N : ℝ) * Y) *
          (2 * C_sep ^ 2 * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 *
            16 * (4 * C_X + 1) * 16 * 128 * (k : ℝ) * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 *
            (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2) := by
      rw [← MeasureTheory.integral_finset_sum _ (fun ψ _ => hint_sq χ ψ _)]
      let Borth : ℝ := (4 * C_X + 1) * 16 * 128 * ((k * N).totient : ℝ) * B_α ^ 2 * B_β ^ 2 *
        (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3
      have hpt2 : ∀ t ∈ {t : ℝ | T_M < |t|},
          ∑ ψ : DirichletCharacter ℂ (k * N),
            ‖K_Λ t‖ * (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤
          ‖K_Λ t‖ * (16 * Y ^ 2 * Borth) := by
        intro t _
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h1 : (∑ ψ : DirichletCharacter ℂ (k * N),
            ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤
            16 * Y ^ 2 * ∑ ψ : DirichletCharacter ℂ (k * N),
              ‖re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun ψ _ => ?_)
          rw [norm_mul, mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_right (re2SA_norm_sq_le hL1 hY hP_disj χ ψ β_arc t) (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_left
          (re2_lemma23_orthogonality_Salpha_Sbeta hM hN₂ hBα hBβ hCX hX_le (hkL.trans hLk_Z) hα hβ t) (by positivity))
      have hle2 := setIntegral_mono_on (MeasureTheory.integrable_finset_sum _ (fun ψ _ => hint_sq χ ψ _))
        (hK_int.norm.integrableOn.mul_const _) (measurableSet_lt measurable_const continuous_abs.measurable) hpt2
      rw [integral_mul_const] at hle2
      have hlog_nn : 0 ≤ Real.log (4 * (M * N₂) + 2) :=
        Real.log_nonneg (by have : 1 ≤ M * N₂ := one_le_mul_of_one_le_of_one_le hM hN₂; linarith)
      calc
        (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) * (2 * (∫ t in {t : ℝ | T_M < |t|}, ‖K_Λ t‖) *
            ∫ t in {t : ℝ | T_M < |t|}, ∑ ψ : DirichletCharacter ℂ (k * N),
              ‖K_Λ t‖ * (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2))
            ≤ (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) * (2 * (∫ t in {t : ℝ | T_M < |t|}, ‖K_Λ t‖) *
                ((∫ t in {t : ℝ | T_M < |t|}, ‖K_Λ t‖) * (16 * Y ^ 2 * Borth))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle2 (by positivity)) (by positivity)
        _ = ((N : ℝ) * Y) * (2 * (∫ t in {t : ℝ | T_M < |t|}, ‖K_Λ t‖) ^ 2 *
              (16 * (4 * C_X + 1) * 16 * 128 * (k : ℝ) * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 *
                (Real.log (4 * (M * N₂) + 2)) ^ 3)) := by
              dsimp only [Borth]; push_cast; field_simp [ne_of_gt hphi_pos]
        _ ≤ ((N : ℝ) * Y) * (2 * (C_sep * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 2 / T_M) ^ 2 *
              (16 * (4 * C_X + 1) * 16 * 128 * (k : ℝ) * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 *
                (Real.log (4 * (M * N₂) + 2)) ^ 3)) := by
              have hnnK : 0 ≤ ∫ t in {t : ℝ | T_M < |t|}, ‖K_Λ t‖ :=
                integral_nonneg (f := fun t : ℝ => ‖K_Λ t‖) (fun t => norm_nonneg (K_Λ t))
              have hsq := sq_le_sq' (by linarith) hKtail_bd
              have hnn : 0 ≤ 16 * (4 * C_X + 1) * 16 * 128 * (k : ℝ) * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 *
                  (Real.log (4 * (M * N₂) + 2)) ^ 3 := mul_nonneg (by positivity) (pow_nonneg hlog_nn 3)
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hnn) (by positivity)
        _ = ((N : ℝ) * Y) * (2 * C_sep ^ 2 * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 *
              16 * (4 * C_X + 1) * 16 * 128 * (k : ℝ) * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 *
              (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2) := by
              ring
    have htot := mul_le_mul_of_nonneg_left hsum_bd (by positivity : 0 ≤ ((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ))
    rw [mul_add] at htot; linarith
  have hcard_χ : ((Finset.univ : Finset (DirichletCharacter ℂ k)).card : ℝ) ≤ (k : ℝ) :=
    card_dirichletChar_le k
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun χ _ => hper_χ χ)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hlog_nn : 0 ≤ Real.log (4 * (M * N₂) + 2) :=
    Real.log_nonneg (by have : 1 ≤ M * N₂ := one_le_mul_of_one_le_of_one_le hM hN₂; linarith)
  have hpos_r : 0 ≤ ((N : ℝ) * Y) *
      (2 * C_sep ^ 2 * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup +
       2 * C_sep ^ 2 * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 *
         16 * (4 * C_X + 1) * 16 * 128 * (k : ℝ) * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 *
         (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2) :=
    mul_nonneg (by positivity) (add_nonneg (by positivity)
      (div_nonneg (mul_nonneg (by positivity) (pow_nonneg hlog_nn 3)) (sq_nonneg _)))
  exact (mul_le_mul_of_nonneg_right hcard_χ hpos_r).trans (le_of_eq (mul_assoc (k : ℝ) ((N : ℝ) * Y) _).symm)

/-- Fixed-frequency `|ξ| ≤ T_ξ` bound in Lemma 2.1, combining `majorArc_sum_integral_le_arcs`
with `re2_lemma21_per_kbeta`. -/
lemma re2_lemma21_innerMain_le {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {M N₂ Y L B_α B_β C_X T_ξ T_M C_sep S_sup ξ : ℝ}
    (hL : 2 ≤ L) (hY : 0 < Y) (hM : 1 ≤ M) (hN₂ : 1 ≤ N₂) (hBα : 0 ≤ B_α) (hBβ : 0 ≤ B_β)
    (hCX : 1 ≤ C_X) (hX_le : M * N₂ ≤ C_X * (N : ℝ)) (hTξ : 1 ≤ T_ξ) (hTM : 1 ≤ T_M)
    (hCsep : 1 ≤ C_sep) (hSsup_nn : 0 ≤ S_sup) (hξ : |ξ| ≤ T_ξ)
    (hLk_band : L ^ (7 : ℝ) < Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)))
    (hLk_Z : L ^ (7 : ℝ) ≤ omega27Z L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {α β : ℕ → ℂ} (hα : InCoeffClass N M (omega27Z L) B_α α)
    (hβ : InCoeffClass N N₂ (omega27Z L) B_β β)
    (hSep : ∀ Λ : ℝ, ∃ K : ℝ → ℂ, Integrable K volume ∧
      (∀ W : ℝ, 1 ≤ W → W ≤ 16 → eC (Λ * W) = ∫ t : ℝ, K t * ((W : ℂ) ^ (Complex.I * (t : ℂ)))) ∧
      (∫ t : ℝ, ‖K t‖ ≤ C_sep * (1 + |Λ|) ^ 2) ∧
      (∀ T : ℝ, 0 < T → ∫ t in {t : ℝ | T < |t|}, ‖K t‖ ≤ C_sep * (1 + |Λ|) ^ 2 / T))
    (hSsup : ∀ (k : ℕ) [NeZero k], 1 ≤ k → (k : ℝ) ≤ L ^ (7 : ℝ) →
      ∀ (χ : DirichletCharacter ℂ k) (β_arc : ℝ), |β_arc| ≤ 2 * L ^ (7 : ℝ) / ((N : ℝ) * Y) →
      ∀ t : ℝ, |t| ≤ T_M →
        (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
          (∑ ψ : DirichletCharacter ℂ (k * N),
            ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤ S_sup) :
    (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
      ∫ ψ in concreteMajorArc L Y, ‖re2Sphi N M N₂ Y L α β ξ (((j : ℝ) + ψ) / (N : ℝ))‖ ^ 2 ≤
      16 * C_sep ^ 2 * L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup +
      16 * C_sep ^ 2 * 16 * (4 * C_X + 1) * 16 * 128 * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 *
        L ^ (28 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 *
        (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_cont : Continuous (fun φ : ℝ => ‖re2Sphi N M N₂ Y L α β ξ φ‖ ^ 2) := by
    unfold re2Sphi eC; fun_prop
  have hg_per : ∀ φ : ℝ, ‖re2Sphi N M N₂ Y L α β ξ (φ + 1)‖ ^ 2 = ‖re2Sphi N M N₂ Y L α β ξ φ‖ ^ 2 := by
    intro φ; congr 2; unfold re2Sphi
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have h1 : eC (-((b : ℝ) * (N : ℝ) * (φ + 1))) = eC (-((b : ℝ) * (N : ℝ) * φ)) := by
      rw [show -((b : ℝ) * (N : ℝ) * (φ + 1)) = -((b : ℝ) * (N : ℝ) * φ) + (((-((b : ℤ) * (N : ℤ)) : ℤ) : ℝ)) by push_cast; ring,
          eC_add, eC_int, mul_one]
    rw [h1]; congr 1
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
    rw [show (b : ℝ) * (m : ℝ) * (n : ℝ) * (φ + 1 + ξ / ((N : ℝ) * Y)) =
      (b : ℝ) * (m : ℝ) * (n : ℝ) * (φ + ξ / ((N : ℝ) * Y)) + ((((b : ℤ) * (m : ℤ) * (n : ℤ) : ℤ) : ℝ)) by push_cast; ring,
      eC_add, eC_int, mul_one]
  refine (majorArc_sum_integral_le_arcs hN1 (by linarith) hY (fun _ => sq_nonneg _) hg_cont hg_per).trans ?_
  let Ck : ℝ := 2 * C_sep ^ 2 * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup
  let Ck2 : ℝ := 2 * C_sep ^ 2 * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 *
    16 * (4 * C_X + 1) * 16 * 128 * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 *
    (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2
  have hlog_nn : 0 ≤ Real.log (4 * (M * N₂) + 2) := Real.log_nonneg (by nlinarith)
  have hCk_nn : 0 ≤ Ck := by positivity
  have hCk2_nn : 0 ≤ Ck2 := div_nonneg (mul_nonneg (by positivity) (pow_nonneg hlog_nn 3)) (sq_nonneg _)
  have hper_k : ∀ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))),
      (∫ β_arc in Set.Icc (-(2 * L ^ (7 : ℝ) / ((N : ℝ) * Y))) (2 * L ^ (7 : ℝ) / ((N : ℝ) * Y)),
        ∑ h ∈ Finset.range (k * N), ‖re2Sphi N M N₂ Y L α β ξ ((h : ℝ) / ((k * N : ℕ) : ℝ) + β_arc)‖ ^ 2) ≤
      4 * L ^ (7 : ℝ) * ((k : ℝ) * Ck + (k : ℝ) ^ 2 * Ck2) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkL : (k : ℝ) ≤ L ^ (7 : ℝ) :=
      (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ (Nat.floor (L ^ (7 : ℝ)) : ℝ)).trans (Nat.floor_le (by positivity))
    haveI : NeZero k := ⟨by omega⟩
    have hint_lhs : IntegrableOn (fun β_arc : ℝ =>
        ∑ h ∈ Finset.range (k * N), ‖re2Sphi N M N₂ Y L α β ξ ((h : ℝ) / ((k * N : ℕ) : ℝ) + β_arc)‖ ^ 2)
        (Set.Icc (-(2 * L ^ (7 : ℝ) / ((N : ℝ) * Y))) (2 * L ^ (7 : ℝ) / ((N : ℝ) * Y))) volume :=
      MeasureTheory.integrable_finset_sum _ (fun h _ => (hg_cont.comp (continuous_const.add continuous_id)).integrableOn_Icc)
    have hpt : ∀ β_arc ∈ Set.Icc (-(2 * L ^ (7 : ℝ) / ((N : ℝ) * Y))) (2 * L ^ (7 : ℝ) / ((N : ℝ) * Y)),
        (∑ h ∈ Finset.range (k * N), ‖re2Sphi N M N₂ Y L α β ξ ((h : ℝ) / ((k * N : ℕ) : ℝ) + β_arc)‖ ^ 2) ≤
        (k : ℝ) * ((N : ℝ) * Y) * (Ck + (k : ℝ) * Ck2) := by
      intro β_arc hβ_arc
      obtain ⟨K_Λ, hK_int, hK_inv, hK_L1, hK_tail⟩ := hSep ((M * N₂) * Y * (β_arc + ξ / ((N : ℝ) * Y)))
      have hbd := re2_lemma21_per_kbeta hN2 hk1 hL hY hM hN₂ hBα hBβ hCX hX_le hTξ hTM hCsep hSsup_nn
        hkL hLk_band hLk_Z hP_disj hξ (abs_le.mpr hβ_arc) hα hβ hK_int hK_inv hK_L1 hK_tail
        (fun χ t ht => hSsup k hk1 hkL χ β_arc (abs_le.mpr hβ_arc) t ht)
      exact hbd.trans (le_of_eq (by dsimp only [Ck, Ck2]; ring))
    have hle := setIntegral_mono_on hint_lhs
      (continuousOn_const (c := (k : ℝ) * ((N : ℝ) * Y) * (Ck + (k : ℝ) * Ck2))).integrableOn_Icc
      measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by rw [sub_neg_eq_add]; positivity)] at hle
    have hvol : (2 * L ^ (7 : ℝ) / ((N : ℝ) * Y) - -(2 * L ^ (7 : ℝ) / ((N : ℝ) * Y))) *
        ((k : ℝ) * ((N : ℝ) * Y) * (Ck + (k : ℝ) * Ck2)) =
        4 * L ^ (7 : ℝ) * ((k : ℝ) * Ck + (k : ℝ) ^ 2 * Ck2) := by
      field_simp [ne_of_gt hN_pos, ne_of_gt hY]; ring
    linarith
  have hsum_k :
      (∑ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))),
        4 * L ^ (7 : ℝ) * ((k : ℝ) * Ck + (k : ℝ) ^ 2 * Ck2)) ≤
      4 * L ^ (21 : ℝ) * Ck + 4 * L ^ (28 : ℝ) * Ck2 := by
    have hp14 : L ^ (7 : ℝ) * L ^ (7 : ℝ) = L ^ (14 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have hp21 : L ^ (7 : ℝ) * L ^ (14 : ℝ) = L ^ (21 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have hp28 : L ^ (7 : ℝ) * L ^ (21 : ℝ) = L ^ (28 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
    have hterm : ∀ k ∈ Finset.Icc 1 (Nat.floor (L ^ (7 : ℝ))),
        4 * L ^ (7 : ℝ) * ((k : ℝ) * Ck + (k : ℝ) ^ 2 * Ck2) ≤
        4 * L ^ (14 : ℝ) * Ck + 4 * L ^ (21 : ℝ) * Ck2 := by
      intro k hk
      have hkL : (k : ℝ) ≤ L ^ (7 : ℝ) :=
        (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ (Nat.floor (L ^ (7 : ℝ)) : ℝ)).trans (Nat.floor_le (by positivity))
      have hk2 : (k : ℝ) ^ 2 ≤ L ^ (14 : ℝ) := by
        calc (k : ℝ) ^ 2 ≤ (L ^ (7 : ℝ)) ^ 2 := sq_le_sq' (by linarith) hkL
          _ = L ^ (14 : ℝ) := by rw [sq, hp14]
      calc 4 * L ^ (7 : ℝ) * ((k : ℝ) * Ck + (k : ℝ) ^ 2 * Ck2)
          ≤ 4 * L ^ (7 : ℝ) * (L ^ (7 : ℝ) * Ck + L ^ (14 : ℝ) * Ck2) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hkL hCk_nn)
              (mul_le_mul_of_nonneg_right hk2 hCk2_nn)) (by positivity)
        _ = 4 * (L ^ (7 : ℝ) * L ^ (7 : ℝ)) * Ck + 4 * (L ^ (7 : ℝ) * L ^ (14 : ℝ)) * Ck2 := by ring
        _ = 4 * L ^ (14 : ℝ) * Ck + 4 * L ^ (21 : ℝ) * Ck2 := by rw [hp14, hp21]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hfl : (Nat.floor (L ^ (7 : ℝ)) : ℝ) ≤ L ^ (7 : ℝ) := Nat.floor_le (by positivity)
    calc (Nat.floor (L ^ (7 : ℝ)) : ℝ) * (4 * L ^ (14 : ℝ) * Ck + 4 * L ^ (21 : ℝ) * Ck2)
        ≤ L ^ (7 : ℝ) * (4 * L ^ (14 : ℝ) * Ck + 4 * L ^ (21 : ℝ) * Ck2) :=
          mul_le_mul_of_nonneg_right hfl (by positivity)
      _ = 4 * (L ^ (7 : ℝ) * L ^ (14 : ℝ)) * Ck + 4 * (L ^ (7 : ℝ) * L ^ (21 : ℝ)) * Ck2 := by ring
      _ = 4 * L ^ (21 : ℝ) * Ck + 4 * L ^ (28 : ℝ) * Ck2 := by rw [hp21, hp28]
  have h2 := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hper_k).trans hsum_k) (by norm_num : (0 : ℝ) ≤ 2)
  dsimp only [Ck, Ck2] at h2
  refine h2.trans (le_of_eq ?_)
  ring

/-- **Lemma 2.1 (`paper/main.tex` eq. `(eq:RE2-master)`, 100% unconditional):**
Fourier-square separation and combined additive-to-multiplicative Parseval modulo `k * N` for the
manuscript's exact `Q_Y_maj N M N₂ Y L α β` at `K = 26, A₀ = 7`. -/
theorem re2_lemma21_parseval (C_X : ℝ) (hCX : 1 ≤ C_X) :
    ∃ (C_main C_tail₁ C_tail₂ : ℝ), 1 ≤ C_main ∧ 1 ≤ C_tail₁ ∧ 1 ≤ C_tail₂ ∧
      ∀ {N : ℕ} [NeZero N], 2 ≤ N →
        ∀ {M N₂ Y L B_α B_β T_ξ T_M : ℝ},
          2 ≤ L → 0 < Y → 1 ≤ M → 1 ≤ N₂ → 0 ≤ B_α → 0 ≤ B_β →
          M * N₂ ≤ C_X * (N : ℝ) → 1 ≤ T_ξ → 1 ≤ T_M →
          L ^ (7 : ℝ) < Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)) →
          L ^ (7 : ℝ) ≤ omega27Z L →
          Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)) →
          (∀ i : Fin 26, (1 : ℝ) / 2 ≤ omega27BandMass N L i) →
          ∀ {α β : ℕ → ℂ},
            InCoeffClass N M (omega27Z L) B_α α →
            InCoeffClass N N₂ (omega27Z L) B_β β →
            ∀ S_sup : ℝ, 0 ≤ S_sup →
            (∀ (k : ℕ) [NeZero k], 1 ≤ k → (k : ℝ) ≤ L ^ (7 : ℝ) →
              ∀ (χ : DirichletCharacter ℂ k),
              ∀ β_arc : ℝ, |β_arc| ≤ 2 * L ^ (7 : ℝ) / ((N : ℝ) * Y) →
              ∀ t : ℝ, |t| ≤ T_M →
                (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
                  (∑ ψ : DirichletCharacter ℂ (k * N),
                    ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 *
                      ‖re2Sseq M α (k * N) ψ t‖ ^ 2 *
                      ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤ S_sup) →
            ‖Q_Y_maj N M N₂ Y L α β‖ ≤
              C_main * L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup +
              C_tail₁ * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (21 : ℝ) *
                (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_ξ +
              C_tail₂ * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (28 : ℝ) *
                (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 *
                (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2 := by
  obtain ⟨C_sep, hCsep_1, hSep⟩ := mellin_sep_exp_phase
  obtain ⟨C₂_psi1, hC₂_pos, hC₂_psi1⟩ := concretePsi1HatSchwartz.decay 2 0
  let C_hat : ℝ := max 1 (∫ ξ : ℝ, ‖concretePsi1Hat ξ‖)
  let P26 : ℝ := (4 : ℝ) ^ 26
  let C_main : ℝ := max 1 (P26 * C_hat * 16 * C_sep ^ 2)
  let C_tail₁ : ℝ := max 1 (P26 * (2 * C₂_psi1) * 8 * 16 * (4 * C_X + 1) * 16 * 128)
  let C_tail₂ : ℝ := max 1 (P26 * C_hat * 16 * C_sep ^ 2 * 16 * (4 * C_X + 1) * 16 * 128)
  refine ⟨C_main, C_tail₁, C_tail₂, le_max_left _ _, le_max_left _ _, le_max_left _ _, ?_⟩
  intro N _ hN2 M N₂ Y L B_α B_β T_ξ T_M hL hY hM hN₂ hBα hBβ hX_le hTξ hTM hLk_band hLk_Z hP_disj hV_lo α β hα hβ S_sup hSsup_nn hSsup
  have hN1 : 1 ≤ N := by omega
  have hlog_nn : 0 ≤ Real.log (4 * (M * N₂) + 2) := Real.log_nonneg (by nlinarith)
  -- Prefactor `(∏ (V_i^N)⁻¹)^2 ≤ 4^26`.
  have hpref_bd : (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 ≤ P26 := by
    have hinv_le : ∀ i : Fin 26, (omega27BandMass N L i)⁻¹ ≤ 2 := fun i => by
      rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) (hV_lo i)) (by norm_num : (0 : ℝ) < 2)]
      linarith [hV_lo i]
    have hprod_le : (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ≤ (2 : ℝ) ^ 26 :=
      (Finset.prod_le_prod (fun i _ => inv_nonneg.mpr (by linarith [hV_lo i])) (fun i _ => hinv_le i)).trans (by simp)
    have hprod_nn : 0 ≤ ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ :=
      Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (by linarith [hV_lo i]))
    calc (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 ≤ ((2 : ℝ) ^ 26) ^ 2 := sq_le_sq' (by linarith) hprod_le
      _ = P26 := by dsimp only [P26]; norm_num
  let boxM := Finset.Icc 1 (Nat.floor (2 * M))
  let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
  let mainSet : Set ℝ := {ξ : ℝ | |ξ| ≤ T_ξ}
  let tailSet : Set ℝ := {ξ : ℝ | T_ξ < |ξ|}
  have hmeas_main : MeasurableSet mainSet := measurableSet_le continuous_abs.measurable measurable_const
  have hmeas_tail : MeasurableSet tailSet := measurableSet_lt measurable_const continuous_abs.measurable
  have hpsi1_split : ∀ w : ℝ, ((concretePsi1 w : ℝ) : ℂ) =
      (∫ ξ in mainSet, concretePsi1Hat ξ * eC (ξ * w)) + (∫ ξ in tailSet, concretePsi1Hat ξ * eC (ξ * w)) := by
    intro w
    rw [concretePsi1_fourier_inversion w]
    have hint : Integrable (fun ξ : ℝ => concretePsi1Hat ξ * eC (ξ * w)) volume :=
      concretePsi1Hat_integrable.norm.mono'
        (concretePsi1Hat_integrable.aestronglyMeasurable.mul (by unfold eC; fun_prop : Continuous (fun ξ : ℝ => eC (ξ * w))).aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun ξ => by rw [norm_mul, norm_eC, mul_one]))
    have hunion : (Set.univ : Set ℝ) = mainSet ∪ tailSet := by
      ext ξ; simp only [Set.mem_univ, Set.mem_union, mainSet, tailSet, Set.mem_setOf_eq, true_iff]; exact le_or_gt |ξ| T_ξ
    have hdisj : Disjoint mainSet tailSet := Set.disjoint_left.mpr (fun _ h1 h2 =>
      not_lt_of_ge (Set.mem_setOf_eq.mp h1) (Set.mem_setOf_eq.mp h2))
    rw [← setIntegral_univ, hunion, setIntegral_union hdisj hmeas_tail hint.integrableOn hint.integrableOn]
  let MainSum : ℂ :=
    ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
      ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
      ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2, α m * star (α r) * β n * star (β s) *
        if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then
          (∫ ξ in mainSet, concretePsi1Hat ξ *
            eC (ξ * ((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((N : ℝ) * Y)))) *
            ((concreteKmaj L Y (((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
        else 0
  let TailSum : ℂ :=
    ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
      ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
      ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2, α m * star (α r) * β n * star (β s) *
        if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then
          (∫ ξ in tailSet, concretePsi1Hat ξ *
            eC (ξ * ((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((N : ℝ) * Y)))) *
            ((concreteKmaj L Y (((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
        else 0
  have hQ_eq : Q_Y_maj N M N₂ Y L α β =
      (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) * (MainSum + TailSum) := by
    unfold Q_Y_maj; congr 1; dsimp only [MainSum, TailSum]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← mul_add]; congr 1
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← mul_add]; congr 1
    rw [concreteHN_eq_integral hN1, integral_eC_concreteMajorArc_eq_real]
    split_ifs
    · rw [hpsi1_split, add_mul]
    · simp
  -- Bound `TailSum` via `re2_lemma21_xi_tail_bound` + `concretePsi1HatSchwartz.decay 2 0`.
  have hIξ_tail : ∫ ξ in tailSet, ‖concretePsi1Hat ξ‖ ≤ 2 * C₂_psi1 / T_ξ := by
    have hpt : ∀ ξ ∈ tailSet, ‖concretePsi1Hat ξ‖ ≤ C₂_psi1 * ((1 : ℝ) / ξ ^ 2) := by
      intro ξ hξ
      have hne : ξ ≠ 0 := by intro h0; subst h0; simp only [tailSet, Set.mem_setOf_eq, abs_zero] at hξ; linarith
      have hdec := hC₂_psi1 ξ; simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at hdec
      have hξ2 : 0 < ξ ^ 2 := sq_pos_of_ne_zero hne
      calc ‖concretePsi1Hat ξ‖ = (ξ ^ 2 * ‖concretePsi1Hat ξ‖) / ξ ^ 2 := by field_simp [ne_of_gt hξ2]
        _ ≤ C₂_psi1 / ξ ^ 2 := div_le_div_of_nonneg_right hdec (le_of_lt hξ2)
        _ = C₂_psi1 * (1 / ξ ^ 2) := by ring
    have hint_rhs : IntegrableOn (fun ξ : ℝ => C₂_psi1 * ((1 : ℝ) / ξ ^ 2)) tailSet volume := by
      have hsplit : tailSet = Set.Ioi T_ξ ∪ Set.Iio (-T_ξ) := by
        ext ξ; simp only [tailSet, Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
        constructor <;> (intro h; rcases h with h | h <;> [left; right] <;> linarith)
      rw [hsplit]
      have hpos : IntegrableOn (fun ξ : ℝ => (1 : ℝ) / ξ ^ 2) (Set.Ioi T_ξ) volume := by
        refine (integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (c := T_ξ) (by norm_num) (by linarith)).congr_fun
          (fun ξ hξ => ?_) measurableSet_Ioi
        rw [one_div, ← Real.rpow_natCast ξ 2, ← Real.rpow_neg (le_of_lt (lt_trans (by linarith) hξ))]; norm_num
      have hneg : IntegrableOn (fun ξ : ℝ => (1 : ℝ) / ξ ^ 2) (Set.Iio (-T_ξ)) volume := by
        have hc := hpos.comp_neg; rw [Set.neg_Ioi] at hc
        exact hc.congr_fun (fun _ _ => by simp) measurableSet_Iio
      exact (hpos.union hneg).const_mul C₂_psi1
    have hle := setIntegral_mono_on concretePsi1Hat_integrable.norm.integrableOn hint_rhs hmeas_tail hpt
    rw [integral_const_mul] at hle
    calc ∫ ξ in tailSet, ‖concretePsi1Hat ξ‖
        ≤ C₂_psi1 * (2 / T_ξ) := hle.trans (mul_le_mul_of_nonneg_left (lintegral_inv_sq_tail (by linarith)) (le_of_lt hC₂_pos))
      _ = 2 * C₂_psi1 / T_ξ := by ring
  have hTail_bd : P26 * ‖TailSum‖ ≤
      C_tail₁ * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (21 : ℝ) * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_ξ := by
    have h1 := re2_lemma21_xi_tail_bound hN2 hL hY hM hN₂ hBα hBβ hCX hX_le (by linarith : 0 < T_ξ) hP_disj hα hβ
    have hpos_rest : 0 ≤ (8 * L ^ (21 : ℝ) / Y) * (16 * Y ^ 2) * (4 * C_X + 1) *
        B_α ^ 2 * B_β ^ 2 * (16 * 128 * (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg hlog_nn 3))
    have h1' : ‖TailSum‖ ≤ (∫ ξ in tailSet, ‖concretePsi1Hat ξ‖) *
        ((8 * L ^ (21 : ℝ) / Y) * (16 * Y ^ 2) * (4 * C_X + 1) * B_α ^ 2 * B_β ^ 2 *
          (16 * 128 * (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3)) :=
      h1.trans (le_of_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_left (h1'.trans (mul_le_mul_of_nonneg_right hIξ_tail hpos_rest)) (by positivity : 0 ≤ P26)
    have hrew : P26 * (2 * C₂_psi1 / T_ξ * ((8 * L ^ (21 : ℝ) / Y) * (16 * Y ^ 2) * (4 * C_X + 1) *
        B_α ^ 2 * B_β ^ 2 * (16 * 128 * (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3))) =
        (P26 * (2 * C₂_psi1) * 8 * 16 * (4 * C_X + 1) * 16 * 128) *
          ((M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (21 : ℝ) * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_ξ) := by
      field_simp [ne_of_gt hY, ne_of_gt (show 0 < T_ξ by linarith)]
    have h3 : (P26 * (2 * C₂_psi1) * 8 * 16 * (4 * C_X + 1) * 16 * 128) *
        ((M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (21 : ℝ) * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_ξ) ≤
        C_tail₁ * ((M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (21 : ℝ) * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_ξ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _)
        (div_nonneg (mul_nonneg (by positivity) (pow_nonneg hlog_nn 3)) (by linarith))
    exact (h2.trans (le_of_eq hrew)).trans (h3.trans (le_of_eq (by ring)))
  -- Bound `MainSum` by rewriting `MainSum = ∫_{ξ ∈ mainSet} concretePsi1Hat ξ * innerMain ξ`!
  let innerMain : ℝ → ℝ := fun ξ =>
    (1 / (N : ℝ)) * ∑ j ∈ Finset.range N,
      ∫ ψ in concreteMajorArc L Y, ‖re2Sphi N M N₂ Y L α β ξ (((j : ℝ) + ψ) / (N : ℝ))‖ ^ 2
  have hMain_eq : MainSum = ∫ ξ in mainSet, concretePsi1Hat ξ * ((innerMain ξ : ℝ) : ℂ) := by
    have hrew : ∀ ξ : ℝ, ((innerMain ξ : ℝ) : ℂ) =
        ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
          ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
          ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2, α m * star (α r) * β n * star (β s) *
            if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then
              eC (ξ * ((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((N : ℝ) * Y))) *
                ((concreteKmaj L Y (((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
            else 0 := by
      intro ξ
      rw [re2_lemma21_exact_square_at_xi hN1 α β ξ]
      dsimp only [innerMain]; push_cast; congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp_rw [← Complex.ofReal_pow]
      exact (integral_ofReal (f := fun ψ : ℝ => ‖re2Sphi N M N₂ Y L α β ξ (((j : ℝ) + ψ) / (N : ℝ))‖ ^ 2)).symm
    have hite_int : ∀ (t : ℤ) (a b : ℕ),
        IntegrableOn (fun ξ : ℝ => concretePsi1Hat ξ *
          if (N : ℤ) ∣ t then eC (ξ * ((t : ℝ) / ((N : ℝ) * Y))) *
            ((concreteKmaj L Y (t / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ) else 0) mainSet volume := by
      intro t a b
      by_cases hdiv : (N : ℤ) ∣ t
      · simp_rw [if_pos hdiv, ← mul_assoc]
        refine (concretePsi1Hat_integrable.norm.integrableOn.mono' ?_ (Filter.Eventually.of_forall (fun ξ => by
          rw [norm_mul, norm_eC, mul_one]))).mul_const _
        exact (concretePsi1Hat_integrable.aestronglyMeasurable.mul
          (by unfold eC; fun_prop : Continuous (fun ξ : ℝ => eC (ξ * ((t : ℝ) / ((N : ℝ) * Y))))).aestronglyMeasurable).restrict
      · simp_rw [if_neg hdiv, mul_zero]; exact integrableOn_zero
    have hrew_ab : ∀ a b : ℕ,
        (fun ξ : ℝ => concretePsi1Hat ξ *
          (((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
            ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2, α m * star (α r) * β n * star (β s) *
              if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then
                eC (ξ * ((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((N : ℝ) * Y))) *
                  ((concreteKmaj L Y (((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
              else 0)) =
        fun ξ : ℝ => ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
          ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2, α m * star (α r) * β n * star (β s) *
            (concretePsi1Hat ξ *
              if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then
                eC (ξ * ((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((N : ℝ) * Y))) *
                  ((concreteKmaj L Y (((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
              else 0) := by
      intro a b; funext ξ
      rw [← mul_assoc, mul_comm (concretePsi1Hat ξ), mul_assoc]; congr 1
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ =>
        Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by ring))))
    have hint_ab : ∀ a b : ℕ, IntegrableOn (fun ξ : ℝ => concretePsi1Hat ξ *
        (((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
          ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2, α m * star (α r) * β n * star (β s) *
            if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then
              eC (ξ * ((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((N : ℝ) * Y))) *
                ((concreteKmaj L Y (((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
            else 0)) mainSet volume := fun a b => by
      rw [hrew_ab a b]
      exact (MeasureTheory.integrable_finset_sum _ (fun m _ => MeasureTheory.integrable_finset_sum _ (fun n _ =>
        MeasureTheory.integrable_finset_sum _ (fun r _ => MeasureTheory.integrable_finset_sum _ (fun s _ =>
          (hite_int _ a b).const_mul _))))).const_mul _
    symm
    have hstepA : (∫ ξ in mainSet, concretePsi1Hat ξ * ((innerMain ξ : ℝ) : ℂ)) =
        ∫ ξ in mainSet, ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
          concretePsi1Hat ξ *
            (((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
              ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2, α m * star (α r) * β n * star (β s) *
                if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then
                  eC (ξ * ((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((N : ℝ) * Y))) *
                    ((concreteKmaj L Y (((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
                else 0) := by
      refine setIntegral_congr_fun hmeas_main (fun ξ _ => ?_)
      rw [hrew ξ, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => Finset.mul_sum ..)
    rw [hstepA, MeasureTheory.integral_finset_sum _ (fun a _ => MeasureTheory.integrable_finset_sum _ (fun b _ => hint_ab a b))]
    dsimp only [MainSum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [MeasureTheory.integral_finset_sum _ (fun b _ => hint_ab a b)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [hrew_ab a b]
    have hpull_ab := MeasureTheory.integral_const_mul (μ := volume.restrict mainSet)
      (((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ))
      (fun ξ : ℝ => ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2, α m * star (α r) * β n * star (β s) *
        (concretePsi1Hat ξ *
          if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then
            eC (ξ * ((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((N : ℝ) * Y))) *
              ((concreteKmaj L Y (((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
          else 0))
    refine hpull_ab.trans (congr_arg _ ?_)
    refine (MeasureTheory.integral_finset_sum _ (fun m _ => MeasureTheory.integrable_finset_sum _ (fun n _ =>
      MeasureTheory.integrable_finset_sum _ (fun r _ => MeasureTheory.integrable_finset_sum _ (fun s _ =>
        (hite_int _ a b).const_mul _))))).trans (Finset.sum_congr rfl (fun m _ => ?_))
    refine (MeasureTheory.integral_finset_sum _ (fun n _ => MeasureTheory.integrable_finset_sum _ (fun r _ =>
      MeasureTheory.integrable_finset_sum _ (fun s _ => (hite_int _ a b).const_mul _)))).trans
      (Finset.sum_congr rfl (fun n _ => ?_))
    refine (MeasureTheory.integral_finset_sum _ (fun r _ => MeasureTheory.integrable_finset_sum _ (fun s _ =>
      (hite_int _ a b).const_mul _))).trans (Finset.sum_congr rfl (fun r _ => ?_))
    refine (MeasureTheory.integral_finset_sum _ (fun s _ => (hite_int _ a b).const_mul _)).trans
      (Finset.sum_congr rfl (fun s _ => ?_))
    have hpull_s := MeasureTheory.integral_const_mul (μ := volume.restrict mainSet)
      (α m * star (α r) * β n * star (β s))
      (fun ξ : ℝ => concretePsi1Hat ξ *
        if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then
          eC (ξ * ((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((N : ℝ) * Y))) *
            ((concreteKmaj L Y (((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
        else 0)
    refine hpull_s.trans (congr_arg _ ?_)
    by_cases hdiv : (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ))
    · simp_rw [if_pos hdiv, ← mul_assoc]; exact MeasureTheory.integral_mul_const _ _
    · simp_rw [if_neg hdiv, mul_zero]; simp
  let U : ℝ :=
    16 * C_sep ^ 2 * L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup +
    16 * C_sep ^ 2 * 16 * (4 * C_X + 1) * 16 * 128 * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 *
      L ^ (28 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2
  have hU_nn : 0 ≤ U := add_nonneg (by positivity)
    (div_nonneg (mul_nonneg (by positivity) (pow_nonneg hlog_nn 3)) (sq_nonneg _))
  have hinner_bd : ∀ ξ ∈ mainSet, innerMain ξ ≤ U := fun ξ hξ =>
    re2_lemma21_innerMain_le hN2 hL hY hM hN₂ hBα hBβ hCX hX_le hTξ hTM hCsep_1 hSsup_nn hξ
      hLk_band hLk_Z hP_disj hα hβ hSep hSsup
  have hinner_nn : ∀ ξ : ℝ, 0 ≤ innerMain ξ := fun ξ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)))
  have hcont_in : Continuous innerMain := by
    have heq : innerMain = fun ξ => (∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
        ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
        ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2, α m * star (α r) * β n * star (β s) *
          if (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) then
            eC (ξ * ((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) : ℤ) : ℝ) / ((N : ℝ) * Y))) *
              ((concreteKmaj L Y (((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
          else 0).re := by
      funext ξ
      rw [re2_lemma21_exact_square_at_xi hN1 α β ξ]
      have h2 : (((1 / (N : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range N,
          ∫ ψ in concreteMajorArc L Y, ((‖re2Sphi N M N₂ Y L α β ξ (((j : ℝ) + ψ) / (N : ℝ))‖ ^ 2 : ℝ) : ℂ)) =
          ((innerMain ξ : ℝ) : ℂ) := by
        dsimp only [innerMain]; push_cast; congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp_rw [← Complex.ofReal_pow]
        exact integral_ofReal (𝕜 := ℂ) (f := fun ψ : ℝ => ‖re2Sphi N M N₂ Y L α β ξ (((j : ℝ) + ψ) / (N : ℝ))‖ ^ 2)
      change innerMain ξ = ((((1 / (N : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range N,
          ∫ ψ in concreteMajorArc L Y, ((‖re2Sphi N M N₂ Y L α β ξ (((j : ℝ) + ψ) / (N : ℝ))‖ ^ 2 : ℝ) : ℂ))).re
      rw [h2, Complex.ofReal_re]
    rw [heq]
    refine Complex.continuous_re.comp (continuous_finset_sum _ (fun a _ => continuous_finset_sum _ (fun b _ =>
      continuous_const.mul (continuous_finset_sum _ (fun m _ => continuous_finset_sum _ (fun n _ =>
        continuous_finset_sum _ (fun r _ => continuous_finset_sum _ (fun s _ => continuous_const.mul ?_))))))))
    by_cases hd : (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ))
    · simp_rw [if_pos hd]; unfold eC; fun_prop
    · simp_rw [if_neg hd]; exact continuous_const
  have hnormM : ‖MainSum‖ ≤ C_hat * U := by
    rw [hMain_eq]
    have h1 : ‖∫ ξ in mainSet, concretePsi1Hat ξ * ((innerMain ξ : ℝ) : ℂ)‖ ≤ ∫ ξ in mainSet, ‖concretePsi1Hat ξ‖ * U := by
      calc ‖∫ ξ in mainSet, concretePsi1Hat ξ * ((innerMain ξ : ℝ) : ℂ)‖
          ≤ ∫ ξ in mainSet, ‖concretePsi1Hat ξ * ((innerMain ξ : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ξ in mainSet, ‖concretePsi1Hat ξ‖ * U := by
              refine setIntegral_mono_on ?_ (concretePsi1Hat_integrable.norm.integrableOn.mul_const U) hmeas_main
                (fun ξ hξ => by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hinner_nn ξ)]
                  exact mul_le_mul_of_nonneg_left (hinner_bd ξ hξ) (norm_nonneg _))
              exact (concretePsi1Hat_integrable.norm.integrableOn.mul_const U).mono'
                ((concretePsi1Hat_integrable.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp hcont_in).aestronglyMeasurable).norm).restrict
                ((ae_restrict_iff' hmeas_main).mpr (Filter.Eventually.of_forall (fun ξ hξ => by
                  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_of_nonneg (hinner_nn ξ)]
                  exact mul_le_mul_of_nonneg_left (hinner_bd ξ hξ) (norm_nonneg _))))
    rw [integral_mul_const] at h1
    have hhat_le : ∫ ξ in mainSet, ‖concretePsi1Hat ξ‖ ≤ C_hat :=
      (setIntegral_le_integral concretePsi1Hat_integrable.norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _))).trans (le_max_right _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hhat_le hU_nn)
  have hMain_bd : P26 * ‖MainSum‖ ≤
      C_main * L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup +
      C_tail₂ * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (28 : ℝ) *
        (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hnormM (by positivity : 0 ≤ P26)
    have h1 := mul_le_mul_of_nonneg_right (le_max_right 1 (P26 * C_hat * 16 * C_sep ^ 2))
      (by positivity : 0 ≤ L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 (P26 * C_hat * 16 * C_sep ^ 2 * 16 * (4 * C_X + 1) * 16 * 128))
      (div_nonneg (mul_nonneg (by positivity) (pow_nonneg hlog_nn 3)) (sq_nonneg _) :
        0 ≤ (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (28 : ℝ) *
          (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2)
    have hdist : P26 * (C_hat * U) =
        (P26 * C_hat * 16 * C_sep ^ 2) * (L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup) +
        (P26 * C_hat * 16 * C_sep ^ 2 * 16 * (4 * C_X + 1) * 16 * 128) *
          ((M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (28 : ℝ) *
            (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2) := by
      dsimp only [U]; ring
    have hrhs : C_main * L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup +
        C_tail₂ * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (28 : ℝ) *
          (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2 =
        C_main * (L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup) +
        C_tail₂ * ((M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (28 : ℝ) *
          (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2) := by ring
    dsimp only [C_main, C_tail₂] at hrhs ⊢
    calc
      P26 * ‖MainSum‖ ≤ P26 * (C_hat * U) := hmul
      _ = (P26 * C_hat * 16 * C_sep ^ 2) * (L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup) +
          (P26 * C_hat * 16 * C_sep ^ 2 * 16 * (4 * C_X + 1) * 16 * 128) *
            ((M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (28 : ℝ) *
              (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2) := hdist
      _ ≤ max 1 (P26 * C_hat * 16 * C_sep ^ 2) * (L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup) +
          max 1 (P26 * C_hat * 16 * C_sep ^ 2 * 16 * (4 * C_X + 1) * 16 * 128) *
            ((M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (28 : ℝ) *
              (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2) :=
            add_le_add h1 h2
      _ = max 1 (P26 * C_hat * 16 * C_sep ^ 2) * L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup +
          max 1 (P26 * C_hat * 16 * C_sep ^ 2 * 16 * (4 * C_X + 1) * 16 * 128) * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (28 : ℝ) *
            (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2 := hrhs.symm
  rw [hQ_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  calc
    (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 * ‖MainSum + TailSum‖
        ≤ P26 * (‖MainSum‖ + ‖TailSum‖) := mul_le_mul hpref_bd (norm_add_le _ _) (norm_nonneg _) (by positivity)
    _ = P26 * ‖MainSum‖ + P26 * ‖TailSum‖ := by ring
    _ ≤ C_main * L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup +
        C_tail₁ * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (21 : ℝ) * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_ξ +
        C_tail₂ * (M * N₂) * Y * B_α ^ 2 * B_β ^ 2 * L ^ (28 : ℝ) *
          (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2 := by linarith

end Lemma21Parseval

end

end ConcreteOmega27RE2Parseval

#print axioms ConcreteOmega27RE2Parseval.nat_div_totient_le_two_log_add_one
#print axioms ConcreteOmega27RE2Parseval.mellin_sep_exp_phase
#print axioms ConcreteOmega27RE2Parseval.mellin_sep_psi0
#print axioms ConcreteOmega27RE2Parseval.combined_parseval_mod_kN
#print axioms ConcreteOmega27RE2Parseval.re2_lemma23_orthogonality_Salpha_Sbeta
#print axioms ConcreteOmega27RE2Parseval.re2_lemma23_region2_count
#print axioms ConcreteOmega27RE2Parseval.re2_lemma21_parseval
