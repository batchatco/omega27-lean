import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.PrimesInAP
import ConcreteOmega27SourceAudit

/-!
# Uniform Smoothed-Perron Bridge from Dirichlet Nonvanishing (`QRH θ`)

This module proves the uniform Perron bridge for the §2 major-arc estimate (`RE2`) inside Lean:
assuming only Dirichlet `L`-function nonvanishing `QRH θ` for `1/2 ≤ θ < 1`, we prove
`QRHVonMangoldtInput θ` and hence `QRHToPrimeSumBridge θ` (`QRH θ → QRHPrimeSumInput θ`) with
zero `sorry` and standard axioms only.

## Main Results

* `ConcreteOmega27Perron.norm_LFunction_le_of_re_ge`:
  elementary `O(f · ‖s‖ · (1 + 1/δ))` bound for `LFunction ψ s` on `Re(s) ≥ δ > 0` via Abel
  summation and analytic continuation (no functional equation or Phragmén–Lindelöf needed).
* `ConcreteOmega27Perron.norm_logDeriv_LFunction_le`:
  under `QRH θ`, uniform `O(log (f · (2 + |s.im|)))` bound on `-L'/L(s, ψ)` for `σ₀ ≤ Re(s) ≤ 3`
  via local holomorphic logarithms (`DifferentiableOn.isExactOn_ball`), Borel–Carathéodory
  (`Complex.borelCaratheodory`), and Cauchy's derivative estimate.
* `ConcreteOmega27Perron.qrh_implies_vonMangoldt`:
  uniform smoothed-Perron bound `QRH θ → QRHVonMangoldtInput θ` via Fourier inversion
  (`Continuous.fourierInv_fourier_eq`) and rectangle contour shift
  (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`).
* `ConcreteOmega27Perron.qrh_implies_primeSum_bridge`:
  unconditional proof of `QRHToPrimeSumBridge θ` for all `1/2 ≤ θ < 1`.
* `ConcreteOmega27Perron.exists_prime_omega27_of_qrh_dlvp_bv` and
  `ConcreteOmega27Perron.exists_prime_omega27_of_dirichlet_grh_dlvp_ehp`:
  end-to-end `Ω(N - p) = 27` corollaries requiring NO `QRHToPrimeSumBridge` hypothesis.
-/

noncomputable section

open scoped BigOperators Real FourierTransform
open Complex MeasureTheory Metric Set Filter Topology
open ConcreteOmega27AnalyticSources ConcreteOmega27RE2Mobius ConcreteOmega27SourceAudit
open ConcreteOmega27Theorem

namespace ConcreteOmega27Perron

/-! ### Section 1: Elementary growth & lower bounds for `LFunction ψ` on `Re(s) > 0` -/

/-- Partial character sum `S_ψ(n) = ∑_{k=1}^n ψ(k)`. -/
def charPartialSum {f : ℕ} (ψ : DirichletCharacter ℂ f) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, ψ k

lemma charPartialSum_zero {f : ℕ} (ψ : DirichletCharacter ℂ f) :
    charPartialSum ψ 0 = 0 := by
  simp [charPartialSum]

lemma charPartialSum_succ {f : ℕ} (ψ : DirichletCharacter ℂ f) (n : ℕ) :
    charPartialSum ψ (n + 1) = charPartialSum ψ n + ψ (n + 1 : ℕ) := by
  unfold charPartialSum
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- A complete block of `f` consecutive integers sums to `0` for any nontrivial character `ψ ≠ 1`. -/
lemma sum_char_block_eq_zero {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hψ : ψ ≠ 1)
    (m : ℕ) : ∑ k ∈ Finset.Icc (m * f + 1) ((m + 1) * f), ψ k = 0 := by
  have hf_pos : 0 < f := NeZero.pos f
  have hzero : ∑ a : ZMod f, ψ a = 0 := MulChar.sum_eq_zero_of_ne_one hψ
  rw [← hzero]
  refine Finset.sum_bij (fun k _ => (k : ZMod f)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    have hmod : k₁ % f = k₂ % f := by
      have h1 : ((k₁ : ZMod f).val) = ((k₂ : ZMod f).val) := congrArg ZMod.val heq
      simpa [ZMod.val_natCast] using h1
    have hsub1 : (k₁ : ℤ) ≡ (k₂ : ℤ) [ZMOD f] := Int.natCast_modEq_iff.mpr hmod
    have hdiff_lt : |(k₁ : ℤ) - (k₂ : ℤ)| < f := by
      rw [abs_lt]
      have : (m + 1) * f = m * f + f := by ring
      constructor <;> omega
    have hdvd_diff : (f : ℤ) ∣ (k₁ : ℤ) - (k₂ : ℤ) := Int.modEq_iff_dvd.mp hsub1.symm
    rcases hdvd_diff with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hqne
      have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
      have h2 : (f : ℤ) ≤ |(f : ℤ) * q| := by
        rw [abs_mul, abs_of_pos (by exact_mod_cast hf_pos : (0 : ℤ) < f)]
        nlinarith
      rw [← hq] at h2
      omega
    rw [hq0, mul_zero] at hq
    omega
  · intro a _
    set r := (a.val + f - 1) % f
    refine ⟨m * f + 1 + r, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have hr : r < f := Nat.mod_lt _ hf_pos
      have : (m + 1) * f = m * f + f := by ring
      omega
    · have hval_lt : a.val < f := a.val_lt
      have hr_mod : (1 + r) % f = a.val % f := by
        dsimp only [r]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : 1 + (a.val + f - 1) = a.val + f := by omega
        rw [this, Nat.add_mod_right]
      have hcast : ((m * f + 1 + r : ℕ) : ZMod f) = ((a.val : ℕ) : ZMod f) := by
        rw [ZMod.natCast_eq_natCast_iff]
        show (m * f + 1 + r) % f = a.val % f
        rw [show m * f + 1 + r = (1 + r) + m * f by ring, Nat.add_mul_mod_self_right, hr_mod]
      show ((m * f + 1 + r : ℕ) : ZMod f) = a
      rw [hcast, ZMod.natCast_zmod_val]

/-- Every partial character sum of a nontrivial character mod `f` has norm at most `f`. -/
lemma norm_charPartialSum_le {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hψ : ψ ≠ 1)
    (n : ℕ) : ‖charPartialSum ψ n‖ ≤ (f : ℝ) := by
  have hf_pos : 0 < f := NeZero.pos f
  have hblock_zero : ∀ q : ℕ, charPartialSum ψ (q * f) = 0 := by
    intro q
    induction q with
    | zero => simp [charPartialSum_zero]
    | succ m ih =>
      unfold charPartialSum at ih ⊢
      have hsplit : Finset.Icc 1 ((m + 1) * f) =
          Finset.Icc 1 (m * f) ∪ Finset.Icc (m * f + 1) ((m + 1) * f) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]
        have : (m + 1) * f = m * f + f := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (m * f)) (Finset.Icc (m * f + 1) ((m + 1) * f)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        rw [Finset.mem_Icc] at hk1 hk2; omega
      rw [hsplit, Finset.sum_union hdisj, ih, zero_add, sum_char_block_eq_zero hψ m]
  set q := n / f
  set r := n % f
  have hn_eq : n = q * f + r := by rw [mul_comm]; exact (Nat.div_add_mod n f).symm
  have hr_lt : r < f := Nat.mod_lt n hf_pos
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 (q * f) ∪ Finset.Icc (q * f + 1) n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (q * f)) (Finset.Icc (q * f + 1) n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1 hk2; omega
  have hval : charPartialSum ψ n = ∑ k ∈ Finset.Icc (q * f + 1) n, ψ k := by
    unfold charPartialSum
    rw [hsplit, Finset.sum_union hdisj]
    have h0 : ∑ k ∈ Finset.Icc 1 (q * f), ψ k = 0 := hblock_zero q
    rw [h0, zero_add]
  rw [hval]
  calc ‖∑ k ∈ Finset.Icc (q * f + 1) n, ψ k‖
      ≤ ∑ k ∈ Finset.Icc (q * f + 1) n, ‖ψ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc (q * f + 1) n, (1 : ℝ) :=
        Finset.sum_le_sum (fun k _ => ψ.norm_le_one _)
    _ = ((Finset.Icc (q * f + 1) n).card : ℝ) := by simp
    _ ≤ (f : ℝ) := by
        have hcard : (Finset.Icc (q * f + 1) n).card ≤ f := by
          rw [Nat.card_Icc]; omega
        exact_mod_cast hcard

/-- Mean-value bound on `n^(-s) - (n + 1)^(-s)` for `n ≥ 1` and `Re(s) > 0`. -/
lemma norm_cpow_neg_sub_succ_le {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let g : ℝ → ℂ := fun t => Complex.exp (-s * (Real.log t : ℂ))
  have hg_eq : ∀ t : ℝ, 0 < t → g t = (t : ℂ) ^ (-s) := by
    intro t ht
    dsimp only [g]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
      ← Complex.ofReal_log ht.le, mul_comm]
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt g ((-s * ((t : ℂ)⁻¹)) * Complex.exp (-s * (Real.log t : ℂ))) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
      (Real.hasDerivAt_log ht_pos.ne').ofReal_comp
    have hmul : HasDerivAt (fun x : ℝ => -s * (Real.log x : ℂ)) (-s * ((t : ℂ)⁻¹)) t := by
      simpa [Complex.ofReal_inv] using hlog.const_mul (-s)
    simpa [g, mul_comm] using hmul.cexp
  have hbd : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      ‖(-s * ((t : ℂ)⁻¹)) * Complex.exp (-s * (Real.log t : ℂ))‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    have hre : (-s * (Real.log t : ℂ)).re = -s.re * Real.log t := by simp
    rw [norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht_pos, Complex.norm_exp, hre]
    have hexp : Real.exp (-s.re * Real.log t) = t ^ (-s.re) := by
      rw [Real.rpow_def_of_pos ht_pos, mul_comm]
    rw [hexp, mul_assoc]
    have hcomb : t⁻¹ * t ^ (-s.re) = t ^ (-s.re - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]; ring_nf
    rw [hcomb]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos hn_pos ht.1 (by linarith)
  have hmvt := (convex_Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbd
    (Set.left_mem_Icc.mpr (by exact_mod_cast Nat.le_succ n))
    (Set.right_mem_Icc.mpr (by exact_mod_cast Nat.le_succ n))
  have h1 : ‖((n + 1 : ℕ) : ℝ) - (n : ℝ)‖ = 1 := by
    have : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [this, norm_one]
  rw [h1, mul_one, norm_sub_rev] at hmvt
  rwa [hg_eq (n : ℝ) hn_pos, hg_eq ((n + 1 : ℕ) : ℝ) (by positivity)] at hmvt

/-- Elementary bound `∑' n ≥ 1, n^(-(1 + δ)) ≤ 1 + 1 / δ` for `δ > 0`. -/
lemma tsum_nat_rpow_neg_one_add_le {δ : ℝ} (hδ : 0 < δ) :
    (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) ≤ 1 + 1 / δ := by
  have hsum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    refine h0.congr (fun n => ?_)
    by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow (by linarith : 1 + δ ≠ 0)]
    · rw [if_neg hn, Real.rpow_neg (Nat.cast_nonneg n)]
  have hfin : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) ≤ 1 + 1 / δ := by
    intro N
    cases N with
    | zero => simp; positivity
    | succ M =>
      have hsplit : (∑ n ∈ Finset.range (M + 1),
          if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + δ))) =
          ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(1 + δ)) := by
        rw [Finset.sum_range_succ']
        simp only [ite_true, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; dsimp only; rw [Finset.mem_Icc]; rw [Finset.mem_range] at hk; omega
        · intro a _ b _ h; dsimp only at h; omega
        · intro b hb; rw [Finset.mem_Icc] at hb
          exact ⟨b - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro k _; simp
      rw [hsplit]
      cases M with
      | zero => simp; positivity
      | succ K =>
        have hIcc : Finset.Icc 1 (K + 1) = insert 1 (Finset.Icc 2 (K + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
        have hcont : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
            ContinuousOn (fun t : ℝ => t ^ (-(1 + δ))) (Set.Icc a b) :=
          fun a b ha _ => ContinuousOn.rpow_const continuousOn_id
            (fun x hx => Or.inl (by linarith [hx.1]))
        have htail : ∑ n ∈ Finset.Icc 2 (K + 1), (n : ℝ) ^ (-(1 + δ)) ≤
            ∫ t in (1 : ℝ)..((K + 1 : ℕ) : ℝ), t ^ (-(1 + δ)) := by
          have hstep : ∀ k : ℕ, 1 ≤ k →
              ∑ n ∈ Finset.Icc 2 k, (n : ℝ) ^ (-(1 + δ)) ≤
              ∫ t in (1 : ℝ)..(k : ℝ), t ^ (-(1 + δ)) := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              have hIcc_m : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
              have hadj : (∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), t ^ (-(1 + δ))) =
                  (∫ t in (1 : ℝ)..(m : ℝ), t ^ (-(1 + δ))) +
                  ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), t ^ (-(1 + δ)) :=
                (intervalIntegral.integral_add_adjacent_intervals
                  ((hcont 1 m le_rfl hm1r).intervalIntegrable_of_Icc hm1r)
                  ((hcont m (m + 1 : ℕ) hm1r hle).intervalIntegrable_of_Icc hle)).symm
              have hmono : ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) ≤
                  ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), t ^ (-(1 + δ)) := by
                have h := intervalIntegral.integral_mono_on hle
                  (intervalIntegrable_const (μ := volume))
                  ((hcont m (m + 1 : ℕ) hm1r hle).intervalIntegrable_of_Icc hle)
                  (fun t ht => Real.rpow_le_rpow_of_nonpos (by linarith [ht.1, hm1r]) ht.2
                    (by linarith))
                rw [intervalIntegral.integral_const, smul_eq_mul] at h
                have hm1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
                rw [hm1, one_mul] at h
                exact h
              rw [hIcc_m, Finset.sum_insert (by simp), hadj]
              linarith
          exact hstep (K + 1) (by omega)
        have hint : ∫ t in (1 : ℝ)..((K + 1 : ℕ) : ℝ), t ^ (-(1 + δ)) ≤ 1 / δ := by
          have hK1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
          have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t : ℝ => -(1 / δ) * t ^ (-δ))
            (f' := fun t : ℝ => t ^ (-(1 + δ)))
            (fun t ht => by
              rw [Set.uIcc_of_le hK1] at ht
              have ht_pos : 0 < t := by linarith [ht.1]
              have hd := (Real.hasDerivAt_rpow_const (p := -δ) (Or.inl ht_pos.ne')).const_mul (-(1 / δ))
              convert hd using 1
              have hne : δ ≠ 0 := hδ.ne'
              have hexp : -δ - 1 = -(1 + δ) := by ring
              rw [hexp]; field_simp)
            ((hcont 1 (K + 1 : ℕ) le_rfl hK1).intervalIntegrable_of_Icc hK1)
          dsimp only at hFTC
          rw [hFTC, Real.one_rpow]
          have hpow_nn : 0 ≤ ((K + 1 : ℕ) : ℝ) ^ (-δ) := Real.rpow_nonneg (by linarith) _
          have hterm_nn : 0 ≤ (1 / δ) * ((K + 1 : ℕ) : ℝ) ^ (-δ) := mul_nonneg (by positivity) hpow_nn
          linarith
        linarith
  exact hsum.tsum_le_of_sum_range_le hfin

/-- Term of the Abel-summed representation of `LFunction ψ s` on `Re(s) > 0`. -/
def abelTerm {f : ℕ} (ψ : DirichletCharacter ℂ f) (n : ℕ) (s : ℂ) : ℂ :=
  if n = 0 then 0 else charPartialSum ψ n * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))

/-- Finite Abel summation identity for `∑_{n=1}^N ψ(n) n^(-s)`. -/
lemma sum_abelTerm_eq {f : ℕ} (ψ : DirichletCharacter ℂ f) (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, abelTerm ψ n s =
      (∑ n ∈ Finset.Icc 1 N, ψ n * (n : ℂ) ^ (-s)) -
      charPartialSum ψ N * ((N + 1 : ℕ) : ℂ) ^ (-s) := by
  induction N with
  | zero => simp [charPartialSum_zero]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
    simp only [abelTerm, Nat.succ_ne_zero, ite_false, charPartialSum_succ]
    ring

/-- The Abel-summed series `∑' n, abelTerm ψ n s` agrees with `LFunction ψ s` on `{s | 0 < s.re}`. -/
lemma LFunction_eq_abel_tsum {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hψ : ψ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction ψ s = ∑' n : ℕ, abelTerm ψ n s := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := fun w => ∑' n : ℕ, abelTerm ψ n w
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hterm_diff : ∀ n : ℕ, Differentiable ℂ (fun w : ℂ => abelTerm ψ n w) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [abelTerm]
    · have h1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have h2 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hd1 : Differentiable ℂ (fun w : ℂ => (n : ℂ) ^ (-w)) :=
        Differentiable.const_cpow differentiable_neg (Or.inl h1)
      have hd2 : Differentiable ℂ (fun w : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-w)) :=
        Differentiable.const_cpow differentiable_neg (Or.inl h2)
      have heq : (fun w : ℂ => abelTerm ψ n w) =
          fun w => charPartialSum ψ n * ((n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)) := by
        ext w; simp [abelTerm, hn]
      rw [heq]
      exact (differentiable_const _).mul (hd1.sub hd2)
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z hz
    have hz_pos : 0 < z.re := hz
    set δ := z.re / 2
    have hδ : 0 < δ := by positivity
    let B := ball z δ
    have hB_open : IsOpen B := isOpen_ball
    let u : ℕ → ℝ := fun n =>
      if n = 0 then 0 else (f : ℝ) * (‖z‖ + δ) * (n : ℝ) ^ (-(1 + δ))
    have hu_sum : Summable u := by
      have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by linarith)
      refine (h0.mul_left ((f : ℝ) * (‖z‖ + δ))).congr (fun n => ?_)
      by_cases hn : n = 0
      · subst hn; simp [u, Real.zero_rpow (by linarith : 1 + δ ≠ 0)]
      · dsimp only [u]; rw [if_neg hn, Real.rpow_neg (Nat.cast_nonneg n)]
    have hB_diff : DifferentiableOn ℂ F B := by
      refine differentiableOn_tsum_of_summable_norm hu_sum
        (fun n => (hterm_diff n).differentiableOn) hB_open (fun n w hw => ?_)
      by_cases hn : n = 0
      · subst hn; simp [abelTerm, u]
      · have hw_dist : ‖w - z‖ < δ := by simpa [B, Metric.mem_ball, dist_eq_norm] using hw
        have hw_re : δ ≤ w.re := by
          have h1 : |w.re - z.re| ≤ ‖w - z‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
          have h2 := (abs_le.mp (le_of_lt (lt_of_le_of_lt h1 hw_dist))).1
          dsimp only [δ] at h2 ⊢; linarith
        have hw_norm : ‖w‖ ≤ ‖z‖ + δ := by
          have h := norm_le_norm_sub_add w z
          linarith
        simp only [abelTerm, u, hn, ite_false, norm_mul]
        have h1 : ‖charPartialSum ψ n‖ ≤ (f : ℝ) := norm_charPartialSum_le hψ n
        have h2 : ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖ ≤
            ‖w‖ * (n : ℝ) ^ (-w.re - 1) :=
          norm_cpow_neg_sub_succ_le (Nat.one_le_iff_ne_zero.mpr hn) (by linarith)
        have h3 : (n : ℝ) ^ (-w.re - 1) ≤ (n : ℝ) ^ (-(1 + δ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn))
            (by linarith)
        calc ‖charPartialSum ψ n‖ * ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖
            ≤ (f : ℝ) * (‖w‖ * (n : ℝ) ^ (-w.re - 1)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg f)
          _ ≤ (f : ℝ) * ((‖z‖ + δ) * (n : ℝ) ^ (-(1 + δ))) := by
              gcongr
          _ = (f : ℝ) * (‖z‖ + δ) * (n : ℝ) ^ (-(1 + δ)) := by ring
    exact (hB_diff.differentiableAt (hB_open.mem_nhds (mem_ball_self hδ))).differentiableWithinAt
  have hEq_right : ∀ w : ℂ, 1 < w.re → DirichletCharacter.LFunction ψ w = F w := by
    intro w hw
    have hw_pos : 0 < w.re := by linarith
    -- Summability of `abelTerm ψ · w`
    have hsum_abel : Summable (fun n : ℕ => abelTerm ψ n w) := by
      have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + w.re))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by linarith)
      refine Summable.of_norm_bounded (g := fun n : ℕ => (f : ℝ) * ‖w‖ * ((n : ℝ) ^ (1 + w.re))⁻¹)
        (h0.mul_left _) (fun n => ?_)
      by_cases hn : n = 0
      · subst hn; simp [abelTerm, Real.zero_rpow (by linarith : 1 + w.re ≠ 0)]
      · simp only [abelTerm, hn, ite_false, norm_mul]
        have h1 := norm_charPartialSum_le hψ n
        have h2 := norm_cpow_neg_sub_succ_le (Nat.one_le_iff_ne_zero.mpr hn) hw_pos
        rw [show -w.re - 1 = -(1 + w.re) by ring, Real.rpow_neg (Nat.cast_nonneg n)] at h2
        calc ‖charPartialSum ψ n‖ * ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖
            ≤ (f : ℝ) * (‖w‖ * ((n : ℝ) ^ (1 + w.re))⁻¹) :=
              mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg f)
          _ = (f : ℝ) * ‖w‖ * ((n : ℝ) ^ (1 + w.re))⁻¹ := by ring
    have htend_lhs : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, abelTerm ψ n w)
        atTop (𝓝 (F w)) := by
      have h1 := hsum_abel.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine h1.congr (fun N => ?_)
      simp only [Function.comp_apply, Finset.sum_range_succ', abelTerm, ite_true, add_zero]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; dsimp only; rw [Finset.mem_Icc]; rw [Finset.mem_range] at hk; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro b hb; rw [Finset.mem_Icc] at hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro k _; simp
    have hLsum : LSeriesSummable (fun n => ψ n) w :=
      (DirichletCharacter.LSeriesSummable_iff (NeZero.ne f) ψ).mpr hw
    have htend_ser : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ψ n * (n : ℂ) ^ (-w))
        atTop (𝓝 (DirichletCharacter.LFunction ψ w)) := by
      rw [DirichletCharacter.LFunction_eq_LSeries ψ hw]
      have h1 := hLsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine h1.congr (fun N => ?_)
      simp only [Function.comp_apply, Finset.sum_range_succ', LSeries.term_zero, add_zero]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; dsimp only; rw [Finset.mem_Icc]; rw [Finset.mem_range] at hk; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro b hb; rw [Finset.mem_Icc] at hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro k _
        simp only [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), div_eq_mul_inv,
          Complex.cpow_neg]
    have htend_rem : Tendsto (fun N : ℕ => charPartialSum ψ N * ((N + 1 : ℕ) : ℂ) ^ (-w))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun N : ℕ => (f : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (-w.re))) atTop (𝓝 0) := by
        have hpow : Tendsto (fun x : ℝ => x ^ (-w.re)) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop hw_pos
        have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        simpa using (hpow.comp hnat).const_mul (f : ℝ)
      refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) h0
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), Complex.neg_re]
      exact mul_le_mul_of_nonneg_right (norm_charPartialSum_le hψ N) (by positivity)
    have htend_rhs : Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N, ψ n * (n : ℂ) ^ (-w)) -
        charPartialSum ψ N * ((N + 1 : ℕ) : ℂ) ^ (-w))
        atTop (𝓝 (DirichletCharacter.LFunction ψ w)) := by
      simpa using htend_ser.sub htend_rem
    have hcongr : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, abelTerm ψ n w) =
        fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, ψ n * (n : ℂ) ^ (-w)) -
          charPartialSum ψ N * ((N + 1 : ℕ) : ℂ) ^ (-w) :=
      funext (sum_abelTerm_eq ψ w)
    rw [hcongr] at htend_lhs
    exact tendsto_nhds_unique htend_rhs htend_lhs
  have hL_ana : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) U :=
    (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd hU_open
  have hF_ana : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), DirichletCharacter.LFunction ψ w = F w := by
    refine Filter.Eventually.frequently ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with w hw
    exact hEq_right w hw
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hF_ana hU_conn
    (show (2 : ℂ) ∈ U by simp [U]) hfreq hs

/-- Uniform polynomial growth bound on `LFunction ψ s` for `Re(s) ≥ δ > 0`:
`‖LFunction ψ s‖ ≤ f · ‖s‖ · (1 + 1 / δ)`. -/
lemma norm_LFunction_le_of_re_ge {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hψ : ψ ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) :
    ‖DirichletCharacter.LFunction ψ s‖ ≤ (f : ℝ) * ‖s‖ * (1 + 1 / δ) := by
  have hs_pos : 0 < s.re := lt_of_lt_of_le hδ hs
  rw [LFunction_eq_abel_tsum hψ hs_pos]
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ) ^ (-(1 + δ))
  have hu_sum : Summable u := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    refine h0.congr (fun n => ?_)
    by_cases hn : n = 0
    · subst hn; simp [u, Real.zero_rpow (by linarith : 1 + δ ≠ 0)]
    · dsimp only [u]; rw [if_neg hn, Real.rpow_neg (Nat.cast_nonneg n)]
  have hbd : ∀ n : ℕ, ‖abelTerm ψ n s‖ ≤ (f : ℝ) * ‖s‖ * u n := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [abelTerm, u]
    · simp only [abelTerm, u, hn, ite_false, norm_mul]
      have h1 := norm_charPartialSum_le hψ n
      have h2 := norm_cpow_neg_sub_succ_le (Nat.one_le_iff_ne_zero.mpr hn) hs_pos
      have h3 : (n : ℝ) ^ (-s.re - 1) ≤ (n : ℝ) ^ (-(1 + δ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn))
          (by linarith)
      calc ‖charPartialSum ψ n‖ * ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖
          ≤ (f : ℝ) * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg f)
        _ ≤ (f : ℝ) * (‖s‖ * (n : ℝ) ^ (-(1 + δ))) := by gcongr
        _ = (f : ℝ) * ‖s‖ * (n : ℝ) ^ (-(1 + δ)) := by ring
  have hsum_norm : Summable (fun n : ℕ => ‖abelTerm ψ n s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd (hu_sum.mul_left _)
  calc ‖∑' n : ℕ, abelTerm ψ n s‖
      ≤ ∑' n : ℕ, ‖abelTerm ψ n s‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (f : ℝ) * ‖s‖ * u n := hsum_norm.tsum_le_tsum hbd (hu_sum.mul_left _)
    _ = (f : ℝ) * ‖s‖ * ∑' n : ℕ, u n := tsum_mul_left
    _ ≤ (f : ℝ) * ‖s‖ * (1 + 1 / δ) :=
        mul_le_mul_of_nonneg_left (tsum_nat_rpow_neg_one_add_le hδ) (by positivity)

/-- For `3 ≤ s.re`, `‖LFunction ψ s - 1‖ ≤ 1 / 2`. -/
lemma norm_LFunction_sub_one_le_of_re_ge_three {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : 3 ≤ s.re) :
    ‖DirichletCharacter.LFunction ψ s - 1‖ ≤ 1 / 2 := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries ψ hs1, LSeries]
  have hsum : LSeriesSummable (fun n => ψ n) s :=
    (DirichletCharacter.LSeriesSummable_iff (NeZero.ne f) ψ).mpr hs1
  have hsplit : (∑' n : ℕ, LSeries.term (fun k => ψ k) s n) - 1 =
      ∑' n : ℕ, LSeries.term (fun k => ψ k) s (n + 2) := by
    have hterm0 : LSeries.term (fun k => ψ k) s 0 = 0 := LSeries.term_zero _ _
    have hterm1 : LSeries.term (fun k => ψ k) s 1 = 1 := by simp [LSeries.term_of_ne_zero]
    have h1 := hsum.tsum_eq_zero_add
    rw [hterm0, zero_add] at h1
    have hsum1 : Summable (fun n : ℕ => LSeries.term (fun k => ψ k) s (n + 1)) :=
      (summable_nat_add_iff 1).mpr hsum
    have h2 := hsum1.tsum_eq_zero_add
    rw [zero_add, hterm1] at h2
    rw [h1, h2, add_sub_cancel_left]
  rw [hsplit]
  let u : ℕ → ℝ := fun n => (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ - ((n + 2 : ℕ) : ℝ)⁻¹)
  have htele : ∀ N : ℕ, ∑ n ∈ Finset.range N, u n ≤ 1 / 2 := by
    intro N
    have hstep : ∑ n ∈ Finset.range N, u n = (1 / 2 : ℝ) * (1 - ((N + 1 : ℕ) : ℝ)⁻¹) := by
      induction N with
      | zero => simp [u]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [u]; ring
    rw [hstep]
    have hinv_nn : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := by
    intro n
    dsimp only [u]
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (n + 1)
    have h3 : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := inv_anti₀ h1 h2
    linarith
  have hu_sum : Summable u := summable_of_sum_range_le hu_nn htele
  have hbd : ∀ n : ℕ, ‖LSeries.term (fun k => ψ k) s (n + 2)‖ ≤ u n := by
    intro n
    set m := n + 2
    have hm2 : 2 ≤ m := by omega
    simp only [LSeries.term_of_ne_zero (by omega : m ≠ 0), norm_div,
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < m)]
    have hψ1 : ‖ψ m‖ ≤ 1 := ψ.norm_le_one _
    have hpow : ((m : ℝ) ^ (3 : ℕ)) ≤ (m : ℝ) ^ s.re := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m))
        (by norm_num; linarith)
    have hdiv : ‖ψ m‖ / (m : ℝ) ^ s.re ≤ ((m : ℝ) ^ (3 : ℕ))⁻¹ := by
      rw [inv_eq_one_div]
      exact div_le_div₀ zero_le_one hψ1 (by positivity) hpow
    refine hdiv.trans ?_
    dsimp only [u]
    have hm1 : ((n + 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by dsimp only [m]; push_cast; ring
    have hm2' : ((n + 2 : ℕ) : ℝ) = (m : ℝ) := rfl
    rw [hm1, hm2']
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hdiff : ((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹ = (((m : ℝ) - 1) * (m : ℝ))⁻¹ := by
      field_simp; ring
    rw [hdiff]
    have h2m : 2 * ((m : ℝ) - 1) * (m : ℝ) ≤ (m : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith [sq_nonneg ((m : ℝ) - 1)]
    have hmul : ((m : ℝ) ^ (3 : ℕ))⁻¹ ≤ (2 * (((m : ℝ) - 1) * (m : ℝ)))⁻¹ := by
      apply inv_anti₀ (by positivity); linarith
    simpa [mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term (fun k => ψ k) s (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hu_sum
  calc ‖∑' n : ℕ, LSeries.term (fun k => ψ k) s (n + 2)‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k => ψ k) s (n + 2)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, u n := hsum_norm.tsum_le_tsum hbd hu_sum
    _ ≤ 1 / 2 := hu_sum.tsum_le_of_sum_range_le htele

/-- At `Re(s) ≥ 3`, `‖Complex.log (LFunction ψ s)‖ ≤ 4`. -/
lemma norm_log_LFunction_le_four_of_re_ge_three {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : 3 ≤ s.re) :
    ‖Complex.log (DirichletCharacter.LFunction ψ s)‖ ≤ 4 := by
  set z := DirichletCharacter.LFunction ψ s
  have hsub : ‖z - 1‖ ≤ 1 / 2 := norm_LFunction_sub_one_le_of_re_ge_three ψ hs
  have hlo : (1 / 2 : ℝ) ≤ ‖z‖ := by
    have h := norm_sub_norm_le 1 z
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hhi : ‖z‖ ≤ 3 / 2 := by
    have h := norm_add_le (z - 1) 1
    simp only [sub_add_cancel, norm_one] at h
    linarith
  have hlog_re : |Real.log ‖z‖| ≤ Real.log 2 := by
    rw [abs_le]
    constructor
    · have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log ‖z‖ :=
        Real.log_le_log (by norm_num) hlo
      rw [one_div, Real.log_inv] at h1
      exact h1
    · exact Real.log_le_log (by linarith) (by linarith)
  have harg : |z.arg| ≤ Real.pi := Complex.abs_arg_le_pi z
  have hnorm : ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| :=
    Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [Complex.log_re, Complex.log_im] at hnorm
  have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  linarith

/-! ### Section 2: Borel–Carathéodory + Cauchy estimate for `-L'/L(s, ψ)` under `QRH θ` -/

lemma differentiable_deriv_LFunction {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hψ : ψ ≠ 1) :
    Differentiable ℂ (deriv (DirichletCharacter.LFunction ψ)) :=
  differentiableOn_univ.mp ((DirichletCharacter.differentiable_LFunction hψ).differentiableOn.deriv isOpen_univ)

/-- Under `QRH θ` (`1/2 ≤ θ < 1`), for any `σ₀ ∈ (θ, 1)` there exists a constant `C > 0`
(depending only on `θ, σ₀`) such that for all `f > 1`, nontrivial `ψ ≠ 1`, and all `s` with
`σ₀ ≤ s.re ≤ 3`, `‖-deriv (LFunction ψ) s / LFunction ψ s‖ ≤ C * log (f * (2 + |s.im|))`. -/
theorem norm_logDeriv_LFunction_le {θ : ℝ} (hθ : 1 / 2 ≤ θ) (_hθ1 : θ < 1)
    (hQRH : QRH θ) {σ₀ : ℝ} (hσ₀_lo : θ < σ₀) (hσ₀_hi : σ₀ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f),
        1 < f → ψ ≠ 1 →
        ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 3 →
          ‖-deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤
            C * Real.log ((f : ℝ) * (2 + |s.im|)) := by
  set θ₁ : ℝ := (θ + σ₀) / 2
  set R : ℝ := 3 - θ₁
  set r₁ : ℝ := 3 - (θ₁ + σ₀) / 2
  set r₂ : ℝ := 3 - σ₀
  have hθ₁_lo : θ < θ₁ := by dsimp only [θ₁]; linarith
  have hθ₁_half : (1 / 2 : ℝ) < θ₁ := by linarith
  have hθ₁_hi : θ₁ < σ₀ := by dsimp only [θ₁]; linarith
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_le : R ≤ 3 := by dsimp only [R]; linarith
  have hr₁_lt_R : r₁ < R := by dsimp only [r₁, R]; linarith
  have hr₂_lt_r₁ : r₂ < r₁ := by dsimp only [r₂, r₁]; linarith
  have hr₁_pos : 0 < r₁ := by dsimp only [r₁]; linarith
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; linarith
  set C_bc : ℝ := (6 * r₁ + 4 * (R + r₁)) / (R - r₁)
  set C : ℝ := C_bc / (r₁ - r₂)
  have hC_bc_pos : 0 < C_bc := by
    dsimp only [C_bc]
    exact div_pos (by nlinarith) (by linarith)
  have hC_pos : 0 < C := div_pos hC_bc_pos (by linarith)
  refine ⟨C, hC_pos, ?_⟩
  intro f _ ψ hf hψ s hs_lo hs_hi
  set s₀ : ℂ := (3 : ℂ) + (s.im : ℂ) * Complex.I
  have hs₀_re : s₀.re = 3 := by simp [s₀]
  have hs₀_im : s₀.im = s.im := by simp [s₀]
  have hL_ne : ∀ z ∈ ball s₀ R, DirichletCharacter.LFunction ψ z ≠ 0 := by
    intro z hz
    have hz_dist : ‖z - s₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz_re : θ₁ < z.re := by
      have h1 : |z.re - 3| ≤ ‖z - s₀‖ := by
        have := Complex.abs_re_le_norm (z - s₀)
        simpa [s₀] using this
      have h2 := (abs_lt.mp (lt_of_le_of_lt h1 hz_dist)).1
      dsimp only [R] at h2; linarith
    by_cases hz1 : z = 1
    · subst hz1; exact DirichletCharacter.LFunction_apply_one_ne_zero hψ
    · exact hQRH f ψ z (by linarith) hz1
  -- Construct a holomorphic logarithm `g` of `LFunction ψ` on `ball s₀ R`.
  have hL_diff : Differentiable ℂ (DirichletCharacter.LFunction ψ) :=
    DirichletCharacter.differentiable_LFunction hψ
  have hlogDeriv_diff : DifferentiableOn ℂ
      (fun z => deriv (DirichletCharacter.LFunction ψ) z / DirichletCharacter.LFunction ψ z)
      (ball s₀ R) :=
    ((differentiable_deriv_LFunction hψ).differentiableOn).div hL_diff.differentiableOn hL_ne
  obtain ⟨g, hg_s₀, hg_deriv⟩ :=
    hlogDeriv_diff.isExactOn_ball.with_val_at s₀ (Complex.log (DirichletCharacter.LFunction ψ s₀))
  have hg_diff : DifferentiableOn ℂ g (ball s₀ R) :=
    fun z hz => (hg_deriv z hz).differentiableAt.differentiableWithinAt
  have hL_s₀_ne : DirichletCharacter.LFunction ψ s₀ ≠ 0 := hL_ne s₀ (mem_ball_self hR_pos)
  have hexp_g : ∀ z ∈ ball s₀ R, Complex.exp (g z) = DirichletCharacter.LFunction ψ z := by
    let u : ℂ → ℂ := fun z => Complex.exp (-g z) * DirichletCharacter.LFunction ψ z
    have hu_deriv : ∀ z ∈ ball s₀ R, HasDerivAt u 0 z := by
      intro z hz
      have hd1 : HasDerivAt (fun w => Complex.exp (-g w))
          (Complex.exp (-g z) * (-(deriv (DirichletCharacter.LFunction ψ) z /
            DirichletCharacter.LFunction ψ z))) z :=
        ((hg_deriv z hz).neg).cexp
      have hd2 : HasDerivAt (DirichletCharacter.LFunction ψ)
          (deriv (DirichletCharacter.LFunction ψ) z) z :=
        (hL_diff z).hasDerivAt
      have hmul := hd1.mul hd2
      convert hmul using 1
      have hne := hL_ne z hz
      field_simp [hne]; ring
    have hu_diff : DifferentiableOn ℂ u (ball s₀ R) :=
      fun z hz => (hu_deriv z hz).differentiableAt.differentiableWithinAt
    have hu_eq : ∀ z ∈ ball s₀ R, u z = u s₀ := fun z hz =>
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ R).isPreconnected hu_diff
        (fun w hw => (hu_deriv w hw).deriv) hz (mem_ball_self hR_pos)
    intro z hz
    have h1 := hu_eq z hz
    have hu_s₀ : u s₀ = 1 := by
      simp only [u, hg_s₀, Complex.exp_neg, Complex.exp_log hL_s₀_ne]
      exact inv_mul_cancel₀ hL_s₀_ne
    rw [hu_s₀] at h1
    dsimp only [u] at h1
    calc Complex.exp (g z) = Complex.exp (g z) * 1 := (mul_one _).symm
      _ = Complex.exp (g z) * (Complex.exp (-g z) * DirichletCharacter.LFunction ψ z) := by rw [h1]
      _ = (Complex.exp (g z) * Complex.exp (-g z)) * DirichletCharacter.LFunction ψ z := by ring
      _ = DirichletCharacter.LFunction ψ z := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  -- Upper bound on `(g z).re` for `z ∈ ball s₀ R`.
  set X : ℝ := (f : ℝ) * (2 + |s.im|)
  have hX_ge4 : 4 ≤ X := by
    have hf2 : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
    have h2 : (2 : ℝ) ≤ 2 + |s.im| := by linarith [abs_nonneg s.im]
    dsimp only [X]; nlinarith
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have h4 : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) h4
  have hlogX_pos : 0 < Real.log X := by linarith
  set M : ℝ := 3 * Real.log X
  have hM_pos : 0 < M := by positivity
  have hre_le : ∀ z ∈ ball s₀ R, (g z).re ≤ M := by
    intro z hz
    have hz_dist : ‖z - s₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz_re : (1 / 2 : ℝ) ≤ z.re := by
      have h1 : |z.re - 3| ≤ ‖z - s₀‖ := by
        have := Complex.abs_re_le_norm (z - s₀)
        simpa [s₀] using this
      have h2 := (abs_lt.mp (lt_of_le_of_lt h1 hz_dist)).1
      dsimp only [R] at h2; linarith
    have hz_norm : ‖z‖ ≤ 3 * (2 + |s.im|) := by
      have hs₀_norm : ‖s₀‖ ≤ 3 + |s.im| := by
        have := Complex.norm_le_abs_re_add_abs_im s₀
        rw [hs₀_re, hs₀_im, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
        exact this
      have h1 : ‖z‖ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_le_norm_sub_add z s₀
      linarith [abs_nonneg s.im]
    have hL_bd : ‖DirichletCharacter.LFunction ψ z‖ ≤ X ^ (3 : ℕ) := by
      have h1 := norm_LFunction_le_of_re_ge hψ (by norm_num : (0 : ℝ) < 1 / 2) hz_re
      have h2 : (1 + 1 / (1 / 2 : ℝ)) = 3 := by norm_num
      rw [h2] at h1
      have h3 : (f : ℝ) * ‖z‖ * 3 ≤ 9 * X := by
        dsimp only [X]
        nlinarith [Nat.cast_nonneg (α := ℝ) f]
      have h4 : 9 * X ≤ X ^ (3 : ℕ) := by
        have : 9 ≤ X ^ (2 : ℕ) := by nlinarith
        calc 9 * X ≤ X ^ (2 : ℕ) * X := mul_le_mul_of_nonneg_right this (by linarith)
          _ = X ^ (3 : ℕ) := by ring
      exact (h1.trans h3).trans h4
    have hexp_eq : Real.exp (g z).re = ‖DirichletCharacter.LFunction ψ z‖ := by
      rw [← Complex.norm_exp, hexp_g z hz]
    have hpos : 0 < ‖DirichletCharacter.LFunction ψ z‖ := norm_pos_iff.mpr (hL_ne z hz)
    have hlog := Real.log_le_log hpos hL_bd
    rw [← hexp_eq, Real.log_exp, Real.log_pow] at hlog
    simpa [M] using hlog
  -- Apply `Complex.borelCaratheodory` to `w ↦ g (s₀ + w)` on `ball 0 R`.
  have hg_bc : ∀ z ∈ closedBall s₀ r₁, ‖g z‖ ≤ C_bc * Real.log X := by
    intro z hz
    set w := z - s₀
    have hw_norm : ‖w‖ ≤ r₁ := by simpa [w, Metric.mem_closedBall, dist_eq_norm] using hz
    have hw_ball : w ∈ ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hh_diff : DifferentiableOn ℂ (fun u => g (s₀ + u)) (ball (0 : ℂ) R) := by
      refine hg_diff.comp (differentiable_const s₀ |>.add differentiable_id).differentiableOn ?_
      intro u hu
      simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hh_maps : Set.MapsTo (fun u => g (s₀ + u)) (ball (0 : ℂ) R) {u | u.re ≤ M} := by
      intro u hu
      exact hre_le (s₀ + u) (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
    have hbc := Complex.borelCaratheodory hM_pos hh_diff hh_maps hR_pos hw_ball
    have hgz : g (s₀ + w) = g z := by simp [w]
    rw [hgz, add_zero] at hbc
    have hgs₀_le : ‖g s₀‖ ≤ 4 * Real.log X := by
      rw [hg_s₀]
      have h4 := norm_log_LFunction_le_four_of_re_ge_three ψ (by linarith [hs₀_re])
      linarith
    have hden_ge : R - r₁ ≤ R - ‖w‖ := by linarith
    have hden_pos : 0 < R - r₁ := by linarith
    have hterm1 : 2 * M * ‖w‖ / (R - ‖w‖) ≤ 2 * M * r₁ / (R - r₁) := by
      exact div_le_div₀ (by positivity) (by gcongr) hden_pos hden_ge
    have hterm2 : ‖g s₀‖ * (R + ‖w‖) / (R - ‖w‖) ≤ (4 * Real.log X) * (R + r₁) / (R - r₁) := by
      exact div_le_div₀ (by positivity)
        (mul_le_mul hgs₀_le (by linarith) (by positivity) (by positivity)) hden_pos hden_ge
    calc ‖g z‖ ≤ 2 * M * ‖w‖ / (R - ‖w‖) + ‖g s₀‖ * (R + ‖w‖) / (R - ‖w‖) := hbc
      _ ≤ 2 * M * r₁ / (R - r₁) + (4 * Real.log X) * (R + r₁) / (R - r₁) := add_le_add hterm1 hterm2
      _ = C_bc * Real.log X := by dsimp only [C_bc, M]; ring
  -- Apply Cauchy's derivative estimate on `ball s (r₁ - r₂) ⊆ closedBall s₀ r₁`.
  have hs_in_r₂ : ‖s - s₀‖ ≤ r₂ := by
    have hsub : s - s₀ = ((s.re - 3 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s₀]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    dsimp only [r₂]; linarith
  have hball_sub : closedBall s (r₁ - r₂) ⊆ closedBall s₀ r₁ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    calc ‖z - s₀‖ = ‖(z - s) + (s - s₀)‖ := by ring_nf
      _ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
      _ ≤ (r₁ - r₂) + r₂ := add_le_add hz hs_in_r₂
      _ = r₁ := by ring
  have hball_open_sub : closedBall s (r₁ - r₂) ⊆ ball s₀ R :=
    hball_sub.trans (closedBall_subset_ball hr₁_lt_R)
  have hg_diffCont : DiffContOnCl ℂ g (ball s (r₁ - r₂)) := by
    refine ⟨hg_diff.mono (ball_subset_closedBall.trans hball_open_sub), ?_⟩
    rw [closure_ball s (by linarith : r₁ - r₂ ≠ 0)]
    exact (hg_diff.mono hball_open_sub).continuousOn
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < r₁ - r₂)
    hg_diffCont (fun z hz => hg_bc z (hball_sub (sphere_subset_closedBall hz)))
  have hs_ball : s ∈ ball s₀ R := hball_open_sub (mem_closedBall_self (by linarith))
  have hderiv_s : deriv g s = deriv (DirichletCharacter.LFunction ψ) s /
      DirichletCharacter.LFunction ψ s := (hg_deriv s hs_ball).deriv
  rw [neg_div, norm_neg, ← hderiv_s]
  calc ‖deriv g s‖ ≤ C_bc * Real.log X / (r₁ - r₂) := hcauchy
    _ = C * Real.log X := by dsimp only [C]; ring

/-! ### Section 3: Smoothed Perron kernel via Fourier inversion & `Ψ₁` representation -/

/-- Improper integral `∫_{x > 0} exp(-a · x) dx = a⁻¹` for `Re(a) > 0`. -/
lemma integral_Ioi_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) :
    ∫ x in Set.Ioi (0 : ℝ), Complex.exp (-a * (x : ℂ)) = a⁻¹ := by
  have ha_ne : a ≠ 0 := by intro h; rw [h, Complex.zero_re] at ha; exact lt_irrefl 0 ha
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -a⁻¹ * Complex.exp (-a * (t : ℂ))) (Complex.exp (-a * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -a * (t : ℂ)) (-a) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-a)
    have h2 := h1.cexp.const_mul (-a⁻¹)
    convert h2 using 1
    field_simp [ha_ne]
  have hint_norm : IntegrableOn (fun x : ℝ => Real.exp (-a.re * x)) (Set.Ioi 0) volume := by
    have h2 : IntegrableOn (fun x : ℝ => Real.exp (-(a.re * x))) (Set.Ioi 0) volume :=
      (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ => Real.exp (-u)) 0 ha).mpr
        (by simpa using integrableOn_exp_neg_Ioi (0 : ℝ))
    exact h2.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi
  have hint : IntegrableOn (fun x : ℝ => Complex.exp (-a * (x : ℂ))) (Set.Ioi 0) volume := by
    refine hint_norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Complex.norm_exp]
    have : (-a * (x : ℂ)).re = -a.re * x := by simp
    rw [this]
  have htend : Tendsto (fun t : ℝ => -a⁻¹ * Complex.exp (-a * (t : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun t : ℝ => ‖-a⁻¹‖ * Real.exp (-a.re * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -a.re * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ‖-a⁻¹‖
    refine h0.congr (fun t => ?_)
    rw [norm_mul, Complex.norm_exp]
    have : (-a * (t : ℂ)).re = -a.re * t := by simp
    rw [this]
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hFTC

/-- Continuous `L¹` Mellin/Fourier weight `h(x) = (e^(-2x) - e^(-3x)) · 1_{x ≥ 0}`. -/
def smoothedPerronWeight (x : ℝ) : ℂ :=
  if 0 ≤ x then Complex.exp (-2 * (x : ℂ)) - Complex.exp (-3 * (x : ℂ)) else 0

lemma continuous_smoothedPerronWeight : Continuous smoothedPerronWeight := by
  unfold smoothedPerronWeight
  refine Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id ?_
  intro x hx; rw [← hx]; simp

lemma integrable_smoothedPerronWeight : Integrable smoothedPerronWeight volume := by
  have h_Ioi : IntegrableOn smoothedPerronWeight (Set.Ioi 0) volume := by
    have h2 : IntegrableOn (fun x : ℝ => Complex.exp (-(2 : ℂ) * (x : ℂ))) (Set.Ioi 0) volume := by
      have hr : IntegrableOn (fun x : ℝ => Real.exp (-(2 : ℝ) * x)) (Set.Ioi 0) volume := by
        have h := (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ => Real.exp (-u)) 0
          (by norm_num : (0 : ℝ) < 2)).mpr (by simpa using integrableOn_exp_neg_Ioi (0 : ℝ))
        exact h.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi
      refine hr.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with x
      rw [Complex.norm_exp]; simp
    have h3 : IntegrableOn (fun x : ℝ => Complex.exp (-(3 : ℂ) * (x : ℂ))) (Set.Ioi 0) volume := by
      have hr : IntegrableOn (fun x : ℝ => Real.exp (-(3 : ℝ) * x)) (Set.Ioi 0) volume := by
        have h := (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ => Real.exp (-u)) 0
          (by norm_num : (0 : ℝ) < 3)).mpr (by simpa using integrableOn_exp_neg_Ioi (0 : ℝ))
        exact h.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi
      refine hr.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards with x
      rw [Complex.norm_exp]; simp
    refine (h2.sub h3).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp [smoothedPerronWeight, le_of_lt (Set.mem_Ioi.mp hx)]
  have h_Iic : IntegrableOn smoothedPerronWeight (Set.Iic 0) volume := by
    have h0 : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Set.Iic 0) volume := integrableOn_zero
    refine Integrable.congr h0 ?_
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Iic (0 : ℝ))), x < 0 := by
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (0 : ℝ) := by
        rw [ae_iff]; simp
      have h1 : ∀ᵐ x ∂(volume.restrict (Set.Iic (0 : ℝ))), x ≠ 0 :=
        ae_restrict_of_ae hne
      have h2 : ∀ᵐ x ∂(volume.restrict (Set.Iic (0 : ℝ))), x ≤ 0 :=
        ae_restrict_mem measurableSet_Iic
      filter_upwards [h1, h2] with x hx1 hx2
      exact lt_of_le_of_ne hx2 hx1
    filter_upwards [hae] with x hx
    simp [smoothedPerronWeight, not_le.mpr hx]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h_Iic.union h_Ioi

lemma fourier_smoothedPerronWeight (ξ : ℝ) :
    𝓕 smoothedPerronWeight ξ =
      ((2 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
        (3 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))⁻¹ := by
  rw [Real.fourier_eq']
  simp only [smul_eq_mul]
  have hsplit : (∫ x : ℝ, Complex.exp (((-2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
      smoothedPerronWeight x) =
      ∫ x in Set.Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (-2 * (x : ℂ)) - Complex.exp (-3 * (x : ℂ))) := by
    have hint : Integrable (fun x : ℝ =>
        Complex.exp (((-2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * smoothedPerronWeight x) volume := by
      refine integrable_smoothedPerronWeight.norm.mono'
        (Continuous.aestronglyMeasurable ((by fun_prop : Continuous fun x : ℝ =>
          Complex.exp (((-2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I)).mul
          continuous_smoothedPerronWeight)) ?_
      filter_upwards with x
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← MeasureTheory.integral_add_compl measurableSet_Ioi hint]
    have hzero : ∫ x in (Set.Ioi (0 : ℝ))ᶜ,
        Complex.exp (((-2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) * smoothedPerronWeight x = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      have hne : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))ᶜ), x ≠ (0 : ℝ) :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      have hle : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))ᶜ), x ≤ (0 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi.compl] with x hx
        exact not_lt.mp hx
      filter_upwards [hne, hle] with x hx1 hx2
      simp [smoothedPerronWeight, not_le.mpr (lt_of_le_of_ne hx2 hx1)]
    rw [hzero, add_zero]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp [smoothedPerronWeight, le_of_lt (Set.mem_Ioi.mp hx)]
  have hcongr_v : (∫ v : ℝ, Complex.exp (((-2 * Real.pi * inner ℝ v ξ : ℝ) : ℂ) * Complex.I) *
      smoothedPerronWeight v) =
      ∫ x : ℝ, Complex.exp (((-2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
        smoothedPerronWeight x := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    have hinner : inner ℝ v ξ = ξ * v := rfl
    rw [hinner]
  rw [hcongr_v, hsplit]
  set a₂ : ℂ := 2 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
  set a₃ : ℂ := 3 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
  have ha₂_re : 0 < a₂.re := by simp [a₂]
  have ha₃_re : 0 < a₃.re := by simp [a₃]
  have hcongr : ∀ x : ℝ,
      Complex.exp (((-2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (-2 * (x : ℂ)) - Complex.exp (-3 * (x : ℂ))) =
      Complex.exp (-a₂ * (x : ℂ)) - Complex.exp (-a₃ * (x : ℂ)) := by
    intro x
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> (congr 1; dsimp only [a₂, a₃]; push_cast; ring)
  simp_rw [hcongr]
  have hint2 : IntegrableOn (fun x : ℝ => Complex.exp (-a₂ * (x : ℂ))) (Set.Ioi 0) volume := by
    have hr : IntegrableOn (fun x : ℝ => Real.exp (-2 * x)) (Set.Ioi 0) volume := by
      have h := (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ => Real.exp (-u)) 0
        (by norm_num : (0 : ℝ) < 2)).mpr (by simpa using integrableOn_exp_neg_Ioi (0 : ℝ))
      exact h.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi
    refine hr.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Complex.norm_exp]; simp [a₂]
  have hint3 : IntegrableOn (fun x : ℝ => Complex.exp (-a₃ * (x : ℂ))) (Set.Ioi 0) volume := by
    have hr : IntegrableOn (fun x : ℝ => Real.exp (-3 * x)) (Set.Ioi 0) volume := by
      have h := (integrableOn_Ioi_comp_mul_left_iff (f := fun u : ℝ => Real.exp (-u)) 0
        (by norm_num : (0 : ℝ) < 3)).mpr (by simpa using integrableOn_exp_neg_Ioi (0 : ℝ))
      exact h.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi
    refine hr.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [Complex.norm_exp]; simp [a₃]
  rw [MeasureTheory.integral_sub hint2 hint3,
    integral_Ioi_cexp_neg_mul ha₂_re, integral_Ioi_cexp_neg_mul ha₃_re]
  have ha₂_ne : a₂ ≠ 0 := by intro h; rw [h, Complex.zero_re] at ha₂_re; exact lt_irrefl 0 ha₂_re
  have ha₃_ne : a₃ ≠ 0 := by intro h; rw [h, Complex.zero_re] at ha₃_re; exact lt_irrefl 0 ha₃_re
  have hdiff : a₃ - a₂ = 1 := by dsimp only [a₂, a₃]; ring
  field_simp [ha₂_ne, ha₃_ne]
  rw [hdiff]

lemma integrable_fourier_smoothedPerronWeight :
    Integrable (𝓕 smoothedPerronWeight) volume := by
  have heq : 𝓕 smoothedPerronWeight = fun ξ : ℝ =>
      ((2 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
        (3 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))⁻¹ :=
    funext fourier_smoothedPerronWeight
  rw [heq]
  refine integrable_inv_one_add_sq.mono' (Continuous.aestronglyMeasurable ?_) ?_
  · refine Continuous.inv₀ (by fun_prop) (fun ξ => mul_ne_zero ?_ ?_)
    · intro h; have := congrArg Complex.re h; simp at this
    · intro h; have := congrArg Complex.re h; simp at this
  · filter_upwards with ξ
    rw [norm_inv, norm_mul]
    have hnorm2 : 4 + (2 * Real.pi * ξ) ^ 2 = ‖2 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hnorm3 : 9 + (2 * Real.pi * ξ) ^ 2 = ‖3 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h1 : 1 + ξ ^ 2 ≤ ‖2 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ *
        ‖3 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I‖ := by
      have hsq : (1 + ξ ^ 2) ^ 2 ≤ (4 + (2 * Real.pi * ξ) ^ 2) * (9 + (2 * Real.pi * ξ) ^ 2) := by
        have hpi2 : ξ ^ 2 ≤ (2 * Real.pi * ξ) ^ 2 := by
          rw [mul_pow]
          have hsqpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
          nlinarith [sq_nonneg ξ]
        nlinarith [sq_nonneg ξ, sq_nonneg (2 * Real.pi * ξ)]
      rw [hnorm2, hnorm3, ← mul_pow] at hsq
      exact le_of_sq_le_sq hsq (by positivity)
    exact inv_anti₀ (by positivity) h1

/-- Exact smoothed Perron Mellin identity on `Re(s) = 2`:
for every `u > 0`,
`(2π)⁻¹ ∫_ℝ u^(2 + it) / ((2 + it)(3 + it)) dt = if 1 ≤ u then 1 - u⁻¹ else 0`. -/
lemma smoothed_perron_mellin {u : ℝ} (hu : 0 < u) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (u : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
        (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I)) =
    if 1 ≤ u then (1 - (u : ℂ)⁻¹) else 0 := by
  have hinv := congrFun (continuous_smoothedPerronWeight.fourierInv_fourier_eq
    integrable_smoothedPerronWeight integrable_fourier_smoothedPerronWeight) (Real.log u)
  rw [Real.fourierInv_eq'] at hinv
  simp only [smul_eq_mul, fourier_smoothedPerronWeight] at hinv
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Substitute `t = 2 * π * ξ` using `Measure.integral_comp_mul_left`.
  let φ : ℝ → ℂ := fun t =>
    Complex.exp (((Real.log u * t : ℝ) : ℂ) * Complex.I) *
      (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I))⁻¹
  have hsub := MeasureTheory.Measure.integral_comp_mul_left (g := φ) (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr h2pi_pos)] at hsub
  have hcongr_ξ : (fun ξ : ℝ => φ (2 * Real.pi * ξ)) = fun ξ : ℝ =>
      Complex.exp (((2 * Real.pi * (ξ * Real.log u) : ℝ) : ℂ) * Complex.I) *
        ((2 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
          (3 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))⁻¹ := by
    ext ξ; dsimp only [φ]; congr 2; congr 1; push_cast; ring
  have hcongr_v : (∫ v : ℝ, Complex.exp (((2 * Real.pi * (v * Real.log u) : ℝ) : ℂ) * Complex.I) *
      ((2 + ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I) *
        (3 + ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I))⁻¹) =
      smoothedPerronWeight (Real.log u) := by
    rw [← hinv]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    have hinner : inner ℝ v (Real.log u) = Real.log u * v := rfl
    rw [hinner, mul_comm (Real.log u) v]
  rw [hcongr_ξ, hcongr_v] at hsub
  have hmul : ((u : ℂ) ^ (2 : ℕ)) * smoothedPerronWeight (Real.log u) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, (u : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
        (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I)) := by
    have hsmul : ((2 * Real.pi)⁻¹ : ℝ) • (∫ y : ℝ, φ y) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, φ y := by
      rw [← Complex.ofReal_inv]; exact Complex.real_smul
    have hsub' : smoothedPerronWeight (Real.log u) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, φ y :=
      hsub.trans hsmul
    have hcmul : (u : ℂ) ^ (2 : ℕ) * ∫ y : ℝ, φ y = ∫ y : ℝ, (u : ℂ) ^ (2 : ℕ) * φ y :=
      (MeasureTheory.integral_const_mul ((u : ℂ) ^ (2 : ℕ)) φ).symm
    calc (u : ℂ) ^ (2 : ℕ) * smoothedPerronWeight (Real.log u)
        = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((u : ℂ) ^ (2 : ℕ) * ∫ y : ℝ, φ y) := by rw [hsub']; ring
      _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, (u : ℂ) ^ (2 : ℕ) * φ t := by rw [hcmul]
      _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, (u : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
            (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I)) := by
          congr 1; refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          dsimp only [φ]
          rw [div_eq_mul_inv, ← mul_assoc]
          congr 1
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
            ← Complex.ofReal_log hu.le, mul_add, Complex.exp_add]
          congr 1
          · rw [mul_comm (Complex.ofReal (Real.log u)) (2 : ℂ),
              show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
              ← Complex.ofReal_exp, Real.exp_log hu]
          · congr 1; push_cast; ring
  rw [← hmul]
  by_cases hu1 : 1 ≤ u
  · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu1
    simp only [smoothedPerronWeight, hlog_nn, ite_true, hu1]
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hexp2 : Complex.exp (-2 * ((Real.log u : ℝ) : ℂ)) = ((u : ℂ) ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℂ) * ((Real.log u : ℝ) : ℂ) = -(((2 : ℕ) : ℂ) * ((Real.log u : ℝ) : ℂ)) by norm_num,
        Complex.exp_neg, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hu]
    have hexp3 : Complex.exp (-3 * ((Real.log u : ℝ) : ℂ)) = ((u : ℂ) ^ (3 : ℕ))⁻¹ := by
      rw [show (-3 : ℂ) * ((Real.log u : ℝ) : ℂ) = -(((3 : ℕ) : ℂ) * ((Real.log u : ℝ) : ℂ)) by norm_num,
        Complex.exp_neg, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hu]
    rw [hexp2, hexp3]
    field_simp [hu_ne]
  · have hlog_neg : ¬(0 ≤ Real.log u) := not_le.mpr (Real.log_neg hu (not_le.mp hu1))
    simp [smoothedPerronWeight, hlog_neg, hu1]

/-- Cesàro-1 (Riesz) integrated twisted von Mangoldt sum
`Ψ₁(ψ, w, x) = ∑_{1 ≤ n ≤ ⌊x⌋} Λ(n) ψ(n) n^(-i w) (x - n)`. -/
def psi1Sum {f : ℕ} (ψ : DirichletCharacter ℂ f) (w x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x),
    (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I) *
      ((x : ℂ) - (n : ℂ))

/-- The unit difference `Ψ₁(y + 1) - Ψ₁(y)` differs from `∑_{1 ≤ n ≤ y} Λ(n) ψ(n) n^(-iw)` by a
single term of norm at most `log(y + 1)`. -/
lemma norm_vonMangoldtSum_sub_psi1Sum_diff_le {f : ℕ} (ψ : DirichletCharacter ℂ f)
    (w y : ℝ) (hy : 2 ≤ y) :
    ‖(∑ n ∈ Finset.Icc 1 (Nat.floor y),
        (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I)) -
      (psi1Sum ψ w (y + 1) - psi1Sum ψ w y)‖ ≤ Real.log (y + 1) := by
  have hy_nn : 0 ≤ y := by linarith
  have hfl : Nat.floor (y + 1) = Nat.floor y + 1 := Nat.floor_add_one hy_nn
  set K := Nat.floor y
  have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  unfold psi1Sum
  rw [hfl, hIcc, Finset.sum_insert (by simp)]
  have hsub_sum :
      (∑ n ∈ Finset.Icc 1 K,
        (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I) *
          (((y + 1 : ℝ) : ℂ) - (n : ℂ))) -
      (∑ n ∈ Finset.Icc 1 K,
        (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I) *
          ((y : ℂ) - (n : ℂ))) =
      ∑ n ∈ Finset.Icc 1 K,
        (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    push_cast; ring
  have hdiff : (∑ n ∈ Finset.Icc 1 K,
        (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I)) -
      ((ArithmeticFunction.vonMangoldt (K + 1) : ℂ) * ψ (K + 1 : ℕ) *
        ((K + 1 : ℕ) : ℂ) ^ (-(w : ℂ) * Complex.I) * (((y + 1 : ℝ) : ℂ) - ((K + 1 : ℕ) : ℂ)) +
       (∑ n ∈ Finset.Icc 1 K,
        (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I) *
          (((y + 1 : ℝ) : ℂ) - (n : ℂ))) -
       (∑ n ∈ Finset.Icc 1 K,
        (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I) *
          ((y : ℂ) - (n : ℂ)))) =
      -((ArithmeticFunction.vonMangoldt (K + 1) : ℂ) * ψ (K + 1 : ℕ) *
        ((K + 1 : ℕ) : ℂ) ^ (-(w : ℂ) * Complex.I) * (((y + 1 : ℝ) : ℂ) - ((K + 1 : ℕ) : ℂ))) := by
    have := hsub_sum
    linear_combination -this
  rw [hdiff, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hcpow1 : ‖((K + 1 : ℕ) : ℂ) ^ (-(w : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos K)]
    simp
  rw [hcpow1, mul_one]
  have hfrac : ‖(((y + 1 : ℝ) : ℂ) - ((K + 1 : ℕ) : ℂ))‖ ≤ 1 := by
    have hcast : (((y + 1 : ℝ) : ℂ) - ((K + 1 : ℕ) : ℂ)) = (((y - (K : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hlo : (K : ℝ) ≤ y := Nat.floor_le hy_nn
    have hhi : y < (K : ℝ) + 1 := Nat.lt_floor_add_one y
    rw [abs_of_nonneg (by linarith)]; linarith
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ y + 1 := by
    have : (K : ℝ) ≤ y := Nat.floor_le hy_nn
    push_cast; linarith
  have hΛ : ArithmeticFunction.vonMangoldt (K + 1) ≤ Real.log (y + 1) :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity) hK1_le)
  calc ArithmeticFunction.vonMangoldt (K + 1) * ‖ψ (K + 1 : ℕ)‖ *
        ‖(((y + 1 : ℝ) : ℂ) - ((K + 1 : ℕ) : ℂ))‖
      ≤ Real.log (y + 1) * 1 * 1 := by
        refine mul_le_mul (mul_le_mul hΛ (ψ.norm_le_one _) (norm_nonneg _)
          (Real.log_nonneg (by linarith))) hfrac (norm_nonneg _)
          (mul_nonneg (Real.log_nonneg (by linarith)) zero_le_one)
    _ = Real.log (y + 1) := by ring

/-- Exact Perron line-integral representation of `Ψ₁(ψ, w, x)` on `Re(s) = 2`. -/
lemma psi1Sum_eq_perron_line_two {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f)
    (w x : ℝ) (hx : 0 < x) :
    psi1Sum ψ w x = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (-deriv (DirichletCharacter.LFunction ψ) ((2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I) /
        DirichletCharacter.LFunction ψ ((2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I)) *
        (x : ℂ) ^ ((3 : ℂ) + (t : ℂ) * Complex.I) /
        (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I)) := by
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else
      ((ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I)) *
        ((x : ℂ) ^ ((3 : ℂ) + (t : ℂ) * Complex.I) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I)))
  -- Integrability of `t ↦ (‖2 + it‖ · ‖3 + it‖)⁻¹`.
  have hker_int : Integrable (fun t : ℝ =>
      (‖(2 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(3 : ℂ) + (t : ℂ) * Complex.I‖)⁻¹) volume := by
    refine (integrable_inv_one_add_sq.const_mul (1 : ℝ)).mono' (Continuous.aestronglyMeasurable ?_) ?_
    · refine Continuous.inv₀ (by fun_prop) (fun t => mul_ne_zero ?_ ?_)
      · exact norm_ne_zero_iff.mpr (fun h => by have := congrArg Complex.re h; simp at this)
      · exact norm_ne_zero_iff.mpr (fun h => by have := congrArg Complex.re h; simp at this)
    · filter_upwards with t
      rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : 1 + t ^ 2 ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(3 : ℂ) + (t : ℂ) * Complex.I‖ := by
        have hsq : (1 + t ^ 2) ^ 2 ≤ (4 + t ^ 2) * (9 + t ^ 2) := by nlinarith [sq_nonneg t]
        have hn2 : 4 + t ^ 2 = ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        have hn3 : 9 + t ^ 2 = ‖(3 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        rw [hn2, hn3, ← mul_pow] at hsq
        exact le_of_sq_le_sq hsq (by positivity)
      exact inv_anti₀ (by positivity) h1
  have hF_norm : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ,
      ‖F n t‖ = ArithmeticFunction.vonMangoldt n * ‖ψ n‖ * x ^ (3 : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) *
        (‖(2 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(3 : ℂ) + (t : ℂ) * Complex.I‖)⁻¹ := by
    intro n hn t
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    simp only [F, hn, ite_false, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos hn_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre1 : (-(w : ℂ) * Complex.I).re = 0 := by simp
    have hre2 : ((3 : ℂ) + (t : ℂ) * Complex.I).re = 3 := by simp
    have hre3 : (-((2 : ℂ) + (t : ℂ) * Complex.I)).re = -2 := by simp
    rw [hre1, hre2, hre3, Real.rpow_zero, mul_one, div_eq_mul_inv]
    ring
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [F]
    · refine (hker_int.const_mul (ArithmeticFunction.vonMangoldt n * ‖ψ n‖ * x ^ (3 : ℝ) *
        (n : ℝ) ^ (-(2 : ℝ)))).mono' (Continuous.aestronglyMeasurable ?_) ?_
      · have hcont_n : Continuous (fun t : ℝ => (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn))
        have hcont_x : Continuous (fun t : ℝ => (x : ℂ) ^ ((3 : ℂ) + (t : ℂ) * Complex.I)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
        have hcont_den : Continuous (fun t : ℝ =>
            (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
          refine Continuous.inv₀ (by fun_prop) (fun t => mul_ne_zero ?_ ?_)
          · intro h; have := congrArg Complex.re h; simp at this
          · intro h; have := congrArg Complex.re h; simp at this
        have heq : F n = fun t : ℝ =>
            ((ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I)) *
              (((x : ℂ) ^ ((3 : ℂ) + (t : ℂ) * Complex.I) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I))) *
                (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I))⁻¹) := by
          ext t; simp [F, hn, div_eq_mul_inv]
        rw [heq]; exact continuous_const.mul ((hcont_x.mul hcont_n).mul hcont_den)
      · filter_upwards with t
        rw [hF_norm n hn t]
  have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    set I₀ := ∫ t : ℝ, (‖(2 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(3 : ℂ) + (t : ℂ) * Complex.I‖)⁻¹
    have hI₀_nn : 0 ≤ I₀ := MeasureTheory.integral_nonneg (fun _ => by positivity)
    have hΛ_sum : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
    have hreal_sum : Summable (fun n : ℕ => ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) 2 n‖) :=
      hΛ_sum.norm
    refine Summable.of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg (fun _ => norm_nonneg _))
      (fun n => ?_) (hreal_sum.mul_left (x ^ (3 : ℝ) * I₀))
    by_cases hn : n = 0
    · subst hn; simp [F]
    · have h1 : ∫ t : ℝ, ‖F n t‖ =
          ArithmeticFunction.vonMangoldt n * ‖ψ n‖ * x ^ (3 : ℝ) * (n : ℝ) ^ (-(2 : ℝ)) * I₀ := by
        simp_rw [hF_norm n hn]
        exact MeasureTheory.integral_const_mul _ _
      rw [h1, LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      simp only [Complex.re_ofNat, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      have hψ1 : ‖ψ n‖ ≤ 1 := ψ.norm_le_one _
      have hΛ_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      have : ArithmeticFunction.vonMangoldt n * ‖ψ n‖ * x ^ (3 : ℝ) * ((n : ℝ) ^ (2 : ℝ))⁻¹ * I₀ ≤
          ArithmeticFunction.vonMangoldt n * 1 * x ^ (3 : ℝ) * ((n : ℝ) ^ (2 : ℝ))⁻¹ * I₀ := by
        gcongr
      linarith
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  -- Evaluate the LHS of `htsum_eq` using `smoothed_perron_mellin`.
  have hlhs : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∑' n : ℕ, ∫ t : ℝ, F n t = psi1Sum ψ w x := by
    rw [← tsum_mul_left]
    have hterm : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F n t =
        if n = 0 then 0 else
          if (n : ℝ) ≤ x then
            (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I) *
              ((x : ℂ) - (n : ℂ))
          else 0 := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [F]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hu_pos : 0 < x / (n : ℝ) := div_pos hx hn_pos
        have hF_rw : ∀ t : ℝ, F n t =
            ((ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I) * (x : ℂ)) *
              (((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
                (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I))) := by
          intro t
          simp only [F, hn, ite_false]
          have hpow : (x : ℂ) * ((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) =
              (x : ℂ) ^ ((3 : ℂ) + (t : ℂ) * Complex.I) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) := by
            have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
            have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
            have hu_ne : ((x / (n : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
            have hdiv : ((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) =
                (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) *
                (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) := by
              rw [Complex.cpow_def_of_ne_zero hu_ne, Complex.cpow_def_of_ne_zero hx_ne,
                Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_log hu_pos.le,
                ← Complex.ofReal_log hx.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
                Real.log_div hx.ne' hn_pos.ne', Complex.ofReal_sub, sub_mul, ← Complex.exp_add]
              congr 1; ring
            rw [hdiv, ← mul_assoc]
            congr 1
            have h1 : (x : ℂ) = (x : ℂ) ^ (1 : ℂ) := (Complex.cpow_one _).symm
            conv_lhs => arg 1; rw [h1]
            rw [← Complex.cpow_add _ _ hx_ne]
            congr 1; ring
          calc ((ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I)) *
                ((x : ℂ) ^ ((3 : ℂ) + (t : ℂ) * Complex.I) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) /
                  (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I)))
              = ((ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I)) *
                ((x : ℂ) * ((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
                  (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I))) := by
                rw [hpow]
            _ = ((ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I) * (x : ℂ)) *
                (((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
                  (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I))) := by ring
        set c_n : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I) * (x : ℂ)
        have hF_rw' : (∫ t : ℝ, F n t) = c_n * ∫ t : ℝ,
            (((x / (n : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I) /
              (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I))) := by
          rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hF_rw)]
          exact MeasureTheory.integral_const_mul c_n _
        rw [hF_rw', ← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc,
          smoothed_perron_mellin hu_pos]
        rw [if_neg hn]
        have hiff : (1 : ℝ) ≤ x / (n : ℝ) ↔ (n : ℝ) ≤ x := by
          rw [le_div_iff₀ hn_pos, one_mul]
        simp only [hiff]
        split_ifs with hle
        · have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
          have : (x : ℂ) * (1 - ((x / (n : ℝ) : ℝ) : ℂ)⁻¹) = (x : ℂ) - (n : ℂ) := by
            rw [Complex.ofReal_div, inv_div]; field_simp [hx_ne]; simp
          dsimp only [c_n]; rw [mul_assoc, this]
        · rw [mul_zero]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.Icc 1 (Nat.floor x))]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hle : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp hn.2
      simp [hn0, hle]
    · intro n hn
      rw [Finset.mem_Icc] at hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · have hgt : ¬((n : ℝ) ≤ x) := by
          intro hle
          exact hn ⟨Nat.one_le_iff_ne_zero.mpr hn0, (Nat.le_floor_iff hx.le).mpr hle⟩
        simp [hn0, hgt]
  -- Evaluate the RHS of `htsum_eq` using `LSeries_twist_vonMangoldt_eq`.
  have hrhs : ∀ t : ℝ, ∑' n : ℕ, F n t =
      (-deriv (DirichletCharacter.LFunction ψ) ((2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I) /
        DirichletCharacter.LFunction ψ ((2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I)) *
        (x : ℂ) ^ ((3 : ℂ) + (t : ℂ) * Complex.I) /
        (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I)) := by
    intro t
    set s : ℂ := (2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I
    have hs_re : 1 < s.re := by simp [s]
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hs_re
    rw [← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hs_re,
      ← DirichletCharacter.LFunction_eq_LSeries ψ hs_re] at hL
    rw [← hL, LSeries, mul_div_assoc, ← tsum_mul_right]
    refine tsum_congr (fun n => ?_)
    by_cases hn : n = 0
    · subst hn; simp [F, LSeries.term_zero]
    · simp only [F, hn, ite_false, LSeries.term_of_ne_zero hn, Pi.mul_apply,
        div_eq_mul_inv, ← Complex.cpow_neg]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hpow : (n : ℂ) ^ (-s) =
          (n : ℂ) ^ (-(w : ℂ) * Complex.I) * (n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) := by
        rw [← Complex.cpow_add _ _ hn_ne]
        congr 1; dsimp only [s]; push_cast; ring
      rw [hpow]; ring
  rw [← hlhs, htsum_eq]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hrhs)

/-- Integrand for the differenced smoothed Perron integral `Ψ₁(y + 1) - Ψ₁(y)`. -/
def perronIntegrand {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (w y : ℝ) (s : ℂ) : ℂ :=
  (-deriv (DirichletCharacter.LFunction ψ) (s + (w : ℂ) * Complex.I) /
    DirichletCharacter.LFunction ψ (s + (w : ℂ) * Complex.I)) *
    ((((y + 1 : ℝ) : ℂ) ^ (s + 1) - (y : ℂ) ^ (s + 1)) / (s * (s + 1)))

lemma psi1Sum_diff_eq_perron_line_two {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f)
    {w y : ℝ} (hy : 2 ≤ y) (hlog_int : ∀ x : ℝ, 0 < x →
      Integrable (fun t : ℝ =>
        (-deriv (DirichletCharacter.LFunction ψ) ((2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I) /
          DirichletCharacter.LFunction ψ ((2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I)) *
          (x : ℂ) ^ ((3 : ℂ) + (t : ℂ) * Complex.I) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I))) volume) :
    psi1Sum ψ w (y + 1) - psi1Sum ψ w y =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, perronIntegrand ψ w y ((2 : ℂ) + (t : ℂ) * Complex.I) := by
  rw [psi1Sum_eq_perron_line_two ψ w (y + 1) (by linarith),
    psi1Sum_eq_perron_line_two ψ w y (by linarith),
    ← mul_sub, ← MeasureTheory.integral_sub (hlog_int (y + 1) (by linarith)) (hlog_int y (by linarith))]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [perronIntegrand]
  have hs1 : (2 : ℂ) + (t : ℂ) * Complex.I + (w : ℂ) * Complex.I =
      (2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hs2 : (2 : ℂ) + (t : ℂ) * Complex.I + 1 = (3 : ℂ) + (t : ℂ) * Complex.I := by ring
  rw [hs1, hs2]; ring

/-! ### Section 4: Rectangle contour shift `Re(s) = 2 → Re(s) = σ₀` & integral split -/

/-- Auxiliary elementary bound: for `a ≥ 2` and `t ∈ ℝ`, `log (a * (2 + |t|)) ≤ a * (1 + |t|)^(1/2)`.
Actually simpler: `log u ≤ 2 * √u` for all `u > 0`. -/
lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)
  have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    rw [Real.log_sqrt hu.le]; ring
  linarith

/-- Integrability of `t ↦ log (f * (2 + |t + w|)) / (σ^2 + t^2)` for `σ > 0`. -/
lemma integrable_log_div_sq {f : ℕ} (hf : 1 < f) (w : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ => Real.log ((f : ℝ) * (2 + |t + w|)) / (σ ^ 2 + t ^ 2)) volume := by
  have hsum_int : Integrable (fun t : ℝ =>
      (Real.log ((f : ℝ) * (2 + |w|)) + 2 * (1 + t ^ 2) ^ ((1 : ℝ) / 4)) / (σ ^ 2 + t ^ 2)) volume := by
    have hinv_int : Integrable (fun t : ℝ => (σ ^ 2 + t ^ 2)⁻¹) volume := by
      have hc : Integrable (fun t : ℝ => (min (σ ^ 2) 1)⁻¹ * (1 + t ^ 2)⁻¹) volume :=
        integrable_inv_one_add_sq.const_mul _
      refine hc.mono' (Continuous.aestronglyMeasurable
        (Continuous.inv₀ (by fun_prop) (fun t => by positivity))) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hm_pos : 0 < min (σ ^ 2) 1 := lt_min (by positivity) zero_lt_one
      have hle : min (σ ^ 2) 1 * (1 + t ^ 2) ≤ σ ^ 2 + t ^ 2 := by
        have h1 : min (σ ^ 2) 1 ≤ σ ^ 2 := min_le_left _ _
        have h2 : min (σ ^ 2) 1 ≤ 1 := min_le_right _ _
        nlinarith [sq_nonneg t]
      calc (σ ^ 2 + t ^ 2)⁻¹ ≤ (min (σ ^ 2) 1 * (1 + t ^ 2))⁻¹ :=
            inv_anti₀ (by positivity) hle
        _ = (min (σ ^ 2) 1)⁻¹ * (1 + t ^ 2)⁻¹ := mul_inv _ _
    have hpow_int : Integrable (fun t : ℝ => (1 + t ^ 2) ^ ((1 : ℝ) / 4) / (σ ^ 2 + t ^ 2)) volume := by
      -- On `|t| ≤ 1`, bounded; on `|t| > 1`, `≤ C * |t| ^ (-3/2)`.
      have h_Ioi : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ ((1 : ℝ) / 4) / (σ ^ 2 + t ^ 2))
          (Set.Ioi 1) volume := by
        have hr : IntegrableOn (fun t : ℝ => (2 : ℝ) * t ^ (-(3 / 2 : ℝ))) (Set.Ioi 1) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul 2
        have hc_num : Continuous (fun t : ℝ => (1 + t ^ 2) ^ ((1 : ℝ) / 4)) :=
          (continuous_const.add (continuous_id.pow 2)).rpow_const (fun _ => Or.inr (by norm_num))
        refine hr.mono' (Continuous.aestronglyMeasurable
          (hc_num.div (by fun_prop) (fun t => by positivity))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : (1 : ℝ) < t := ht
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hnum : (1 + t ^ 2) ^ ((1 : ℝ) / 4) ≤ 2 * t ^ ((1 : ℝ) / 2) := by
          have h1 : 1 + t ^ 2 ≤ 2 * t ^ 2 := by nlinarith
          calc (1 + t ^ 2) ^ ((1 : ℝ) / 4) ≤ (2 * t ^ 2) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow (by positivity) h1 (by positivity)
            _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * (t ^ (2 : ℝ)) ^ ((1 : ℝ) / 4) := by
                rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_two]
            _ ≤ 2 * t ^ ((1 : ℝ) / 2) := by
                rw [← Real.rpow_mul (by linarith)]
                norm_num
                have h24 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
                  calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    _ = 2 := Real.rpow_one 2
                gcongr
        have hden : t ^ (2 : ℝ) ≤ σ ^ 2 + t ^ 2 := by
          rw [Real.rpow_two]; linarith [sq_nonneg σ]
        calc (1 + t ^ 2) ^ ((1 : ℝ) / 4) / (σ ^ 2 + t ^ 2)
            ≤ 2 * t ^ ((1 : ℝ) / 2) / t ^ (2 : ℝ) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 2 * (t ^ ((1 : ℝ) / 2) / t ^ (2 : ℝ)) := by ring
          _ = 2 * t ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_sub (by linarith)]; norm_num
      have h_Iic : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ ((1 : ℝ) / 4) / (σ ^ 2 + t ^ 2))
          (Set.Iio (-1)) volume := by
        have hneg := h_Ioi.comp_neg
        have hpre : -Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) := by
          ext t; simp
        rw [hpre] at hneg
        exact hneg.congr_fun (fun t _ => by simp) measurableSet_Iio
      have h_Icc : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ ((1 : ℝ) / 4) / (σ ^ 2 + t ^ 2))
          (Set.Icc (-1) 1) volume := by
        have hc_num : Continuous (fun t : ℝ => (1 + t ^ 2) ^ ((1 : ℝ) / 4)) :=
          (continuous_const.add (continuous_id.pow 2)).rpow_const (fun _ => Or.inr (by norm_num))
        exact (hc_num.div (by fun_prop) (fun t => by positivity)).continuousOn.integrableOn_Icc
      have huniv : (Set.univ : Set ℝ) = Set.Iio (-1) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 := by
        ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
        rcases lt_or_ge t (-1) with h | h
        · exact Or.inl (Or.inl h)
        · rcases le_or_gt t 1 with h2 | h2
          · exact Or.inl (Or.inr ⟨h, h2⟩)
          · exact Or.inr h2
      rw [← integrableOn_univ, huniv]
      exact (h_Iic.union h_Icc).union h_Ioi
    have h1 := (hinv_int.const_mul (Real.log ((f : ℝ) * (2 + |w|)))).add (hpow_int.const_mul 2)
    exact h1.congr (Filter.Eventually.of_forall fun t => by simp only [Pi.add_apply]; ring)
  refine hsum_int.mono' (Continuous.aestronglyMeasurable ?_) ?_
  · refine Continuous.div ?_ (by fun_prop) (fun t => by positivity)
    refine Continuous.log (by fun_prop) (fun t => ?_)
    have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
    have h2 : (0 : ℝ) < 2 + |t + w| := by linarith [abs_nonneg (t + w)]
    exact (mul_pos hf_pos h2).ne'
  · filter_upwards with t
    have hf2 : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
    have hlog_nn : 0 ≤ Real.log ((f : ℝ) * (2 + |t + w|)) :=
      Real.log_nonneg (by nlinarith [abs_nonneg (t + w)])
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlog_nn (by positivity))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hmul : (f : ℝ) * (2 + |t + w|) ≤ (f : ℝ) * (2 + |w|) * (1 + |t|) := by
      have htri : |t + w| ≤ |t| + |w| := abs_add_le t w
      have hstep : 2 + |t + w| ≤ (2 + |w|) * (1 + |t|) := by nlinarith [abs_nonneg t, abs_nonneg w]
      calc (f : ℝ) * (2 + |t + w|) ≤ (f : ℝ) * ((2 + |w|) * (1 + |t|)) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg f)
        _ = (f : ℝ) * (2 + |w|) * (1 + |t|) := by ring
    have hlog1 : Real.log ((f : ℝ) * (2 + |t + w|)) ≤
        Real.log ((f : ℝ) * (2 + |w|)) + Real.log (1 + |t|) := by
      have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
      have hpos1 : (0 : ℝ) < (f : ℝ) * (2 + |t + w|) := mul_pos hf_pos (by linarith [abs_nonneg (t + w)])
      have hpos2 : (0 : ℝ) < (f : ℝ) * (2 + |w|) := mul_pos hf_pos (by linarith [abs_nonneg w])
      have hpos3 : (0 : ℝ) < 1 + |t| := by linarith [abs_nonneg t]
      calc Real.log ((f : ℝ) * (2 + |t + w|))
          ≤ Real.log ((f : ℝ) * (2 + |w|) * (1 + |t|)) := Real.log_le_log hpos1 hmul
        _ = Real.log ((f : ℝ) * (2 + |w|)) + Real.log (1 + |t|) := Real.log_mul hpos2.ne' hpos3.ne'
    have hlog2 : Real.log (1 + |t|) ≤ 2 * (1 + t ^ 2) ^ ((1 : ℝ) / 4) := by
      have hsq : 1 + |t| ≤ 2 * Real.sqrt (1 + t ^ 2) := by
        have h1 : (1 + |t|) ^ 2 ≤ 2 * (1 + t ^ 2) := by
          have : |t| ^ 2 = t ^ 2 := sq_abs t
          nlinarith [sq_nonneg (1 - |t|)]
        have h2 : (1 + |t|) ^ 2 ≤ (2 * Real.sqrt (1 + t ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
        exact le_of_sq_le_sq h2 (by positivity)
      have hlog_sq : Real.log (1 + |t|) ≤ Real.log 2 + Real.log (Real.sqrt (1 + t ^ 2)) := by
        rw [← Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne']
        exact Real.log_le_log (by positivity) hsq
      have hlog_sqrt : Real.log (Real.sqrt (1 + t ^ 2)) =
          2 * Real.log ((1 + t ^ 2) ^ ((1 : ℝ) / 4)) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity), Real.log_rpow (by positivity)]; ring
      have hle_sub : Real.log ((1 + t ^ 2) ^ ((1 : ℝ) / 4)) ≤ (1 + t ^ 2) ^ ((1 : ℝ) / 4) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hlog2_le : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
      linarith
    linarith

/-- Contour shift of `perronIntegrand` from `Re(s) = 2` to `Re(s) = σ₀` under `QRH θ`. -/
lemma perron_line_shift {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) (hQRH : QRH θ)
    {σ₀ : ℝ} (hσ₀_lo : θ < σ₀) (hσ₀_hi : σ₀ < 1)
    {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hf : 1 < f) (hψ : ψ ≠ 1)
    {w y : ℝ} (hy : 2 ≤ y) :
    ∫ t : ℝ, perronIntegrand ψ w y ((2 : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t : ℝ, perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
  obtain ⟨C, hC_pos, hC⟩ := norm_logDeriv_LFunction_le hθ hθ1 hQRH hσ₀_lo hσ₀_hi
  have hσ₀_pos : 0 < σ₀ := by linarith
  have hL_diff : Differentiable ℂ (DirichletCharacter.LFunction ψ) :=
    DirichletCharacter.differentiable_LFunction hψ
  -- Holomorphy of `perronIntegrand ψ w y` on `{s | θ < s.re}`.
  have hG_diff : DifferentiableOn ℂ (perronIntegrand ψ w y) {s : ℂ | θ < s.re} := by
    intro s hs
    have hs_re : θ < s.re := hs
    have hL_ne : DirichletCharacter.LFunction ψ (s + (w : ℂ) * Complex.I) ≠ 0 := by
      by_cases h1 : s + (w : ℂ) * Complex.I = 1
      · rw [h1]; exact DirichletCharacter.LFunction_apply_one_ne_zero hψ
      · exact hQRH f ψ (s + (w : ℂ) * Complex.I) (by simpa using hs_re) h1
    have hs_ne0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs_re; linarith
    have hs_ne1 : s + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hd1 : DifferentiableAt ℂ (fun z => -deriv (DirichletCharacter.LFunction ψ) (z + (w : ℂ) * Complex.I) /
        DirichletCharacter.LFunction ψ (z + (w : ℂ) * Complex.I)) s := by
      refine DifferentiableAt.div ?_ ?_ hL_ne
      · exact (((differentiable_deriv_LFunction hψ).comp (differentiable_id.add (differentiable_const _))).neg) s
      · exact (hL_diff.comp (differentiable_id.add (differentiable_const _))) s
    have hd2 : DifferentiableAt ℂ (fun z => (((y + 1 : ℝ) : ℂ) ^ (z + 1) - (y : ℂ) ^ (z + 1)) /
        (z * (z + 1))) s := by
      refine DifferentiableAt.div ?_ (by fun_prop) (mul_ne_zero hs_ne0 hs_ne1)
      have hy1_ne : ((y + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      exact ((Differentiable.const_cpow (differentiable_id.add (differentiable_const 1)) (Or.inl hy1_ne)) s).sub
        ((Differentiable.const_cpow (differentiable_id.add (differentiable_const 1)) (Or.inl hy_ne)) s)
    exact (hd1.mul hd2).differentiableWithinAt
  -- Integrability on vertical lines `Re(s) = σ` for any `σ ∈ [σ₀, 2]`.
  have hvert_int : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 2 →
      Integrable (fun t : ℝ => perronIntegrand ψ w y ((σ : ℂ) + (t : ℂ) * Complex.I)) volume := by
    intro σ hσ_lo hσ_hi
    have hσ_pos : 0 < σ := by linarith
    have hdom : Integrable (fun t : ℝ =>
        (C * (2 * (y + 1) ^ (3 : ℝ))) *
          (Real.log ((f : ℝ) * (2 + |t + w|)) / (σ ^ 2 + t ^ 2))) volume :=
      (integrable_log_div_sq hf w hσ_pos).const_mul _
    refine hdom.mono' (Continuous.aestronglyMeasurable ?_) ?_
    · refine (hG_diff.continuousOn).comp_continuous
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) (fun t => ?_)
      simp; linarith
    · filter_upwards with t
      dsimp only [perronIntegrand]
      have hshift_re : (((σ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I).re = σ := by simp
      have hshift_im : (((σ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I).im = t + w := by simp
      have hld := hC f ψ hf hψ _ (by linarith) (by linarith)
      rw [hshift_im] at hld
      rw [norm_mul]
      conv_lhs => arg 2; rw [norm_div]
      have hnum : ‖((y + 1 : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1) -
          (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖ ≤ 2 * (y + 1) ^ (3 : ℝ) := by
        have hre : ((σ : ℂ) + (t : ℂ) * Complex.I + 1).re = σ + 1 := by simp
        calc ‖((y + 1 : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1) -
              (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖
            ≤ ‖((y + 1 : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖ +
              ‖(y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := norm_sub_le _ _
          _ = (y + 1) ^ (σ + 1) + y ^ (σ + 1) := by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
                Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre]
          _ ≤ (y + 1) ^ (3 : ℝ) + (y + 1) ^ (3 : ℝ) := by
              have h1 : (y + 1) ^ (σ + 1) ≤ (y + 1) ^ (3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              have h2 : y ^ (σ + 1) ≤ (y + 1) ^ (3 : ℝ) :=
                (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)).trans h1
              linarith
          _ = 2 * (y + 1) ^ (3 : ℝ) := by ring
      have hden : σ ^ 2 + t ^ 2 ≤ ‖((σ : ℂ) + (t : ℂ) * Complex.I) *
          ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := by
        rw [norm_mul]
        have hn1 : σ ^ 2 + t ^ 2 = ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        have hn2 : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
          have hsq : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 ≤
              ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
            simp; nlinarith
          exact le_of_sq_le_sq hsq (norm_nonneg _)
        rw [hn1, sq]; gcongr
      calc ‖-deriv (DirichletCharacter.LFunction ψ)
              (((σ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I) /
            DirichletCharacter.LFunction ψ (((σ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I)‖ *
          (‖((y + 1 : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1) -
            (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖ /
            ‖((σ : ℂ) + (t : ℂ) * Complex.I) * ((σ : ℂ) + (t : ℂ) * Complex.I + 1)‖)
          ≤ (C * Real.log ((f : ℝ) * (2 + |t + w|))) * ((2 * (y + 1) ^ (3 : ℝ)) / (σ ^ 2 + t ^ 2)) := by
            exact mul_le_mul hld (div_le_div₀ (by positivity) hnum (by positivity) hden)
              (by positivity) (mul_nonneg hC_pos.le (Real.log_nonneg (by
                have hf2 : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
                nlinarith [abs_nonneg (t + w)])))
        _ = C * (2 * (y + 1) ^ (3 : ℝ)) * (Real.log ((f : ℝ) * (2 + |t + w|)) / (σ ^ 2 + t ^ 2)) := by
            ring
  -- Rectangle identity for each `T ≥ 1`.
  have hrect : ∀ T : ℝ, 1 ≤ T →
      (∫ t in (-T)..T, perronIntegrand ψ w y ((2 : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t in (-T)..T, perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.I * ((∫ σ in σ₀..2, perronIntegrand ψ w y ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ σ in σ₀..2, perronIntegrand ψ w y ((σ : ℂ) + (T : ℂ) * Complex.I))) := by
    intro T _
    set z₁ : ℂ := (σ₀ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
    set z₂ : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
    have hsub : (Set.uIcc z₁.re z₂.re) ×ℂ (Set.uIcc z₁.im z₂.im) ⊆ {s : ℂ | θ < s.re} := by
      intro s hs
      have hre : s.re ∈ Set.uIcc σ₀ 2 := by simpa [z₁, z₂] using hs.1
      rw [Set.uIcc_of_le (by linarith)] at hre
      exact lt_of_lt_of_le hσ₀_lo hre.1
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (perronIntegrand ψ w y)
      z₁ z₂ (hG_diff.mono hsub)
    simp only [z₁, z₂, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, re_ofNat, add_im, mul_im, zero_add, im_ofNat, smul_eq_mul] at hc
    -- `hc : (H_bot - H_top) + I * V_right - I * V_left = 0`
    -- Multiply by `-I`: `V_right - V_left = I * (H_bot - H_top)`.
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hmul := congrArg (fun u => -Complex.I * u) hc
    simp only [mul_zero] at hmul
    linear_combination hmul + (Complex.I_mul_I) *
      ((∫ t in (-T)..T, perronIntegrand ψ w y ((2 : ℂ) + (t : ℂ) * Complex.I)) -
       (∫ t in (-T)..T, perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)))
  -- Horizontal edges tend to `0` as `T → ∞`.
  have hhoriz_zero : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun T : ℝ =>
        ∫ σ in σ₀..2, perronIntegrand ψ w y ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set K := 2 * C * (2 * (y + 1) ^ (3 : ℝ)) * (2 * Real.sqrt ((f : ℝ) * (2 + |w| + 1)))
    have hK_tend : Tendsto (fun T : ℝ => K * T ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).const_mul K
    refine squeeze_zero_norm' (a := fun T : ℝ => K * T ^ (-(3 / 2 : ℝ))) ?_ hK_tend
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hbd_seg : ∀ σ ∈ Set.uIoc σ₀ 2,
        ‖perronIntegrand ψ w y ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
          C * (2 * (y + 1) ^ (3 : ℝ)) * (2 * Real.sqrt ((f : ℝ) * (2 + |w| + 1))) *
            T ^ (-(3 / 2 : ℝ)) := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      dsimp only [perronIntegrand]
      rw [norm_mul]
      conv_lhs => arg 2; rw [norm_div]
      have hre_seg : (((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) + (w : ℂ) * Complex.I).re = σ := by simp
      have hld := hC f ψ hf hψ _ (by linarith [hσ.1]) (by linarith [hσ.2])
      have him : (((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) + (w : ℂ) * Complex.I).im =
          sgn * T + w := by simp
      rw [him] at hld
      have habs : |sgn * T + w| ≤ T + |w| := by
        calc |sgn * T + w| ≤ |sgn * T| + |w| := abs_add_le _ _
          _ = |sgn| * |T| + |w| := by rw [abs_mul]
          _ = T + |w| := by rw [hsgn, one_mul, abs_of_pos (by linarith)]
      have hlog_bd : Real.log ((f : ℝ) * (2 + |sgn * T + w|)) ≤
          2 * Real.sqrt ((f : ℝ) * (2 + |w| + 1)) * Real.sqrt T := by
        have h1 : (f : ℝ) * (2 + |sgn * T + w|) ≤ (f : ℝ) * (2 + |w| + 1) * T := by
          have : 2 + |sgn * T + w| ≤ (2 + |w| + 1) * T := by nlinarith [abs_nonneg w]
          have hf_nn : (0 : ℝ) ≤ (f : ℝ) := Nat.cast_nonneg f
          calc (f : ℝ) * (2 + |sgn * T + w|) ≤ (f : ℝ) * ((2 + |w| + 1) * T) :=
                mul_le_mul_of_nonneg_left this hf_nn
            _ = (f : ℝ) * (2 + |w| + 1) * T := by ring
        calc Real.log ((f : ℝ) * (2 + |sgn * T + w|))
            ≤ Real.log ((f : ℝ) * (2 + |w| + 1) * T) := Real.log_le_log (by
                have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
                exact mul_pos hf_pos (by linarith [abs_nonneg (sgn * T + w)])) h1
          _ ≤ 2 * Real.sqrt ((f : ℝ) * (2 + |w| + 1) * T) :=
              log_le_two_sqrt (by
                have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
                positivity)
          _ = 2 * Real.sqrt ((f : ℝ) * (2 + |w| + 1)) * Real.sqrt T := by
              rw [Real.sqrt_mul (by positivity)]; ring
      have hnum : ‖((y + 1 : ℝ) : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1) -
          (y : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1)‖ ≤ 2 * (y + 1) ^ (3 : ℝ) := by
        have hre : ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1).re = σ + 1 := by simp
        calc ‖((y + 1 : ℝ) : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1) -
              (y : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1)‖
            ≤ (y + 1) ^ (σ + 1) + y ^ (σ + 1) := by
              calc _ ≤ ‖((y + 1 : ℝ) : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1)‖ +
                  ‖(y : ℂ) ^ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1)‖ := norm_sub_le _ _
                _ = (y + 1) ^ (σ + 1) + y ^ (σ + 1) := by
                    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
                      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre]
          _ ≤ 2 * (y + 1) ^ (3 : ℝ) := by
              have h1 : (y + 1) ^ (σ + 1) ≤ (y + 1) ^ (3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ.2])
              have h2 : y ^ (σ + 1) ≤ (y + 1) ^ (3 : ℝ) :=
                (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith [hσ.1])).trans h1
              linarith
      have hden : T ^ (2 : ℝ) ≤ ‖((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) *
          ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1)‖ := by
        rw [norm_mul, Real.rpow_two]
        have h1 : T ≤ ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
            zero_add, abs_mul, hsgn, one_mul, abs_of_pos (by linarith : 0 < T)] at this
          exact this
        have h2 : T ≤ ‖(σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I + 1)
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
            zero_add, one_im, abs_mul, hsgn, one_mul, abs_of_pos (by linarith : 0 < T)] at this
          exact this
        rw [sq]; exact mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
      have hpow_comb : Real.sqrt T / T ^ (2 : ℝ) = T ^ (-(3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (by linarith)]; norm_num
      calc ‖-deriv (DirichletCharacter.LFunction ψ) _ / DirichletCharacter.LFunction ψ _‖ *
            (‖_ - _‖ / ‖_ * _‖)
          ≤ (C * (2 * Real.sqrt ((f : ℝ) * (2 + |w| + 1)) * Real.sqrt T)) *
              ((2 * (y + 1) ^ (3 : ℝ)) / T ^ (2 : ℝ)) := by
            exact mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_bd hC_pos.le))
              (div_le_div₀ (by positivity) hnum (by positivity) hden) (by positivity) (by positivity)
        _ = C * (2 * (y + 1) ^ (3 : ℝ)) * (2 * Real.sqrt ((f : ℝ) * (2 + |w| + 1))) *
              (Real.sqrt T / T ^ (2 : ℝ)) := by ring
        _ = C * (2 * (y + 1) ^ (3 : ℝ)) * (2 * Real.sqrt ((f : ℝ) * (2 + |w| + 1))) *
              T ^ (-(3 / 2 : ℝ)) := by rw [hpow_comb]
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hbd_seg
    have hlen : |2 - σ₀| ≤ 2 := by rw [abs_of_pos (by linarith)]; linarith
    calc ‖∫ σ in σ₀..2, perronIntegrand ψ w y ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
        ≤ C * (2 * (y + 1) ^ (3 : ℝ)) * (2 * Real.sqrt ((f : ℝ) * (2 + |w| + 1))) *
            T ^ (-(3 / 2 : ℝ)) * |2 - σ₀| := hnorm_int
      _ ≤ C * (2 * (y + 1) ^ (3 : ℝ)) * (2 * Real.sqrt ((f : ℝ) * (2 + |w| + 1))) *
            T ^ (-(3 / 2 : ℝ)) * 2 := by gcongr
      _ = K * T ^ (-(3 / 2 : ℝ)) := by dsimp only [K]; ring
  -- Take `T → ∞` in `hrect`.
  have htend_v2 : Tendsto (fun T : ℝ =>
      ∫ t in (-T)..T, perronIntegrand ψ w y ((2 : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, perronIntegrand ψ w y ((2 : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral (hvert_int 2 (by linarith) le_rfl)
      tendsto_neg_atTop_atBot tendsto_id
  have htend_vσ : Tendsto (fun T : ℝ =>
      ∫ t in (-T)..T, perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (∫ t : ℝ, perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral (hvert_int σ₀ le_rfl (by linarith))
      tendsto_neg_atTop_atBot tendsto_id
  have htend_rhs : Tendsto (fun T : ℝ =>
      Complex.I * ((∫ σ in σ₀..2, perronIntegrand ψ w y ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
        (∫ σ in σ₀..2, perronIntegrand ψ w y ((σ : ℂ) + (T : ℂ) * Complex.I))))
      atTop (𝓝 0) := by
    have hbot : Tendsto (fun T : ℝ =>
        ∫ σ in σ₀..2, perronIntegrand ψ w y ((σ : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      simpa using hhoriz_zero (-1) (by norm_num)
    have htop : Tendsto (fun T : ℝ =>
        ∫ σ in σ₀..2, perronIntegrand ψ w y ((σ : ℂ) + (T : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      simpa using hhoriz_zero 1 (by norm_num)
    simpa using (hbot.sub htop).const_mul Complex.I
  have htend_diff : Tendsto (fun T : ℝ =>
      (∫ t in (-T)..T, perronIntegrand ψ w y ((2 : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t in (-T)..T, perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
    refine htend_rhs.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with T hT
    exact (hrect T hT).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique (htend_v2.sub htend_vσ) htend_diff)

/-- Exact improper integral `∫_{t > y} (A + log (t / y)) / t^2 dt = (A + 1) / y` for `y > 0`. -/
lemma integral_Ioi_add_log_div_sq {A y : ℝ} (hA : 0 ≤ A) (hy : 0 < y) :
    ∫ t in Set.Ioi y, (A + Real.log (t / y)) / t ^ 2 = (A + 1) / y := by
  let F : ℝ → ℝ := fun t => -(A + 1 + Real.log (t / y)) / t
  have hderiv : ∀ t ∈ Set.Ici y, HasDerivAt F ((A + Real.log (t / y)) / t ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hy ht
    have h1 : HasDerivAt (fun u : ℝ => u / y) (1 / y) t := (hasDerivAt_id t).div_const y
    have h2 : HasDerivAt (fun u : ℝ => Real.log (u / y)) (1 / t) t := by
      have := h1.log (div_pos ht_pos hy).ne'
      convert this using 1; field_simp [ht_pos.ne', hy.ne']
    have h3 : HasDerivAt (fun u : ℝ => -(A + 1 + Real.log (u / y))) (-(1 / t)) t :=
      ((h2.const_add (A + 1)).neg)
    have h4 := h3.div (hasDerivAt_id t) ht_pos.ne'
    convert h4 using 1
    simp only [id_eq]; field_simp [ht_pos.ne']; ring
  have hint : IntegrableOn (fun t : ℝ => (A + Real.log (t / y)) / t ^ 2) (Set.Ioi y) volume := by
    have hr : IntegrableOn (fun t : ℝ =>
        A * t ^ (-(2 : ℝ)) + (2 / Real.sqrt y) * t ^ (-(3 / 2 : ℝ))) (Set.Ioi y) volume :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hy).const_mul A).add
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hy).const_mul _)
    refine hr.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
    · refine ContinuousOn.div ?_ (continuousOn_id.pow 2) (fun t ht => by
        have : 0 < t := lt_trans hy ht; positivity)
      refine continuousOn_const.add (ContinuousOn.log (continuousOn_id.div_const y) (fun t ht => ?_))
      exact (div_pos (lt_trans hy ht) hy).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := lt_trans hy ht
      have hlog_nn : 0 ≤ Real.log (t / y) := Real.log_nonneg ((one_le_div hy).mpr (le_of_lt ht))
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      have hlog_bd : Real.log (t / y) ≤ 2 * Real.sqrt (t / y) :=
        log_le_two_sqrt (div_pos ht_pos hy)
      have hterm1 : A / t ^ 2 = A * t ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg ht_pos.le, Real.rpow_two, div_eq_mul_inv]
      have hterm2 : Real.log (t / y) / t ^ 2 ≤ (2 / Real.sqrt y) * t ^ (-(3 / 2 : ℝ)) := by
        calc Real.log (t / y) / t ^ 2 ≤ (2 * Real.sqrt (t / y)) / t ^ 2 :=
              div_le_div_of_nonneg_right hlog_bd (by positivity)
          _ = (2 / Real.sqrt y) * (Real.sqrt t / t ^ (2 : ℝ)) := by
              rw [Real.sqrt_div ht_pos.le, Real.rpow_two]; ring
          _ = (2 / Real.sqrt y) * t ^ (-(3 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow t, ← Real.rpow_sub ht_pos]; norm_num
      rw [add_div, hterm1]; linarith
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun t : ℝ => (A + 1) * t ^ (-(1 : ℝ)) +
        (2 / Real.sqrt y) * t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop zero_lt_one).const_mul (A + 1)
      have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 / Real.sqrt y)
      simpa using h1.add h2
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Filter.eventually_gt_atTop y] with t ht
    have ht_pos : 0 < t := lt_trans hy ht
    have hlog_nn : 0 ≤ Real.log (t / y) := Real.log_nonneg ((one_le_div hy).mpr (le_of_lt ht))
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
    dsimp only [F]
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg (by linarith) ht_pos.le), add_div]
    have h1 : (A + 1) / t = (A + 1) * t ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    have h2 : Real.log (t / y) / t ≤ (2 / Real.sqrt y) * t ^ (-(1 / 2 : ℝ)) := by
      calc Real.log (t / y) / t ≤ (2 * Real.sqrt (t / y)) / t :=
            div_le_div_of_nonneg_right (log_le_two_sqrt (div_pos ht_pos hy)) ht_pos.le
        _ = (2 / Real.sqrt y) * (Real.sqrt t / t ^ (1 : ℝ)) := by
            rw [Real.sqrt_div ht_pos.le, Real.rpow_one]; ring
        _ = (2 / Real.sqrt y) * t ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_eq_rpow t, ← Real.rpow_sub ht_pos]; norm_num
    linarith
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  dsimp only [F] at hFTC
  rw [div_self hy.ne', Real.log_one, add_zero] at hFTC
  rw [hFTC]; ring

/-- Mean-value cancellation of `s + 1` on `|t| ≤ y`:
`‖((y + 1)^(s + 1) - y^(s + 1)) / (s * (s + 1))‖ ≤ (y + 1)^(s.re) / ‖s‖`. -/
lemma norm_diff_cpow_div_le {y : ℝ} (hy : 2 ≤ y) {s : ℂ} (hs : 0 < s.re) :
    ‖(((y + 1 : ℝ) : ℂ) ^ (s + 1) - (y : ℂ) ^ (s + 1)) / (s * (s + 1))‖ ≤
      (y + 1) ^ s.re / ‖s‖ := by
  have hs_ne0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hs_ne1 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  let g : ℝ → ℂ := fun u => Complex.exp ((s + 1) * (Real.log u : ℂ))
  have hg_eq : ∀ u : ℝ, 0 < u → g u = (u : ℂ) ^ (s + 1) := by
    intro u hu
    dsimp only [g]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
      ← Complex.ofReal_log hu.le, mul_comm]
  have hderiv : ∀ u ∈ Set.Icc y (y + 1),
      HasDerivAt g (((s + 1) * ((u : ℂ)⁻¹)) * Complex.exp ((s + 1) * (Real.log u : ℂ))) u := by
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
      (Real.hasDerivAt_log hu_pos.ne').ofReal_comp
    have hmul : HasDerivAt (fun x : ℝ => (s + 1) * (Real.log x : ℂ)) ((s + 1) * ((u : ℂ)⁻¹)) u := by
      simpa [Complex.ofReal_inv] using hlog.const_mul (s + 1)
    simpa [g, mul_comm] using hmul.cexp
  have hbd : ∀ u ∈ Set.Icc y (y + 1),
      ‖((s + 1) * ((u : ℂ)⁻¹)) * Complex.exp ((s + 1) * (Real.log u : ℂ))‖ ≤
        ‖s + 1‖ * (y + 1) ^ s.re := by
    intro u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hre : ((s + 1) * (Real.log u : ℂ)).re = (s.re + 1) * Real.log u := by simp
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu_pos, Complex.norm_exp, hre]
    have hexp : Real.exp ((s.re + 1) * Real.log u) = u ^ (s.re + 1) := by
      rw [Real.rpow_def_of_pos hu_pos, mul_comm]
    rw [hexp, mul_assoc]
    have hcomb : u⁻¹ * u ^ (s.re + 1) = u ^ s.re := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu_pos]; ring_nf
    rw [hcomb]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_pos.le hu.2 hs.le) (norm_nonneg _)
  have hmvt := (convex_Icc y (y + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hderiv u hu).hasDerivWithinAt) hbd
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  have h1 : ‖(y + 1) - y‖ = 1 := by simp
  rw [h1, mul_one, hg_eq (y + 1) (by linarith), hg_eq y (by linarith)] at hmvt
  rw [norm_div, norm_mul]
  have hsp1_pos : 0 < ‖s + 1‖ := norm_pos_iff.mpr hs_ne1
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne0
  calc ‖((y + 1 : ℝ) : ℂ) ^ (s + 1) - (y : ℂ) ^ (s + 1)‖ / (‖s‖ * ‖s + 1‖)
      ≤ (‖s + 1‖ * (y + 1) ^ s.re) / (‖s‖ * ‖s + 1‖) :=
        div_le_div_of_nonneg_right hmvt (by positivity)
    _ = (y + 1) ^ s.re / ‖s‖ := by field_simp [hsp1_pos.ne']

/-- Inner-interval (`|t| ≤ y`) bound for the shifted smoothed-Perron line integral. -/
lemma perron_inner_integral_bound {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hf : 1 < f)
    {σ₀ C₀ w y : ℝ} (hσ₀_pos : 0 < σ₀) (hσ₀_hi : σ₀ < 1) (hC₀_pos : 0 < C₀) (hy : 2 ≤ y)
    (hC₀ : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 3 →
      ‖-deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤
        C₀ * Real.log ((f : ℝ) * (2 + |s.im|)))
    (hgNorm_int : Integrable (fun t : ℝ => ‖perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) volume) :
    ∫ t in Set.Icc (-y) y, ‖perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * C₀ * (1 / σ₀ + 1) * y ^ σ₀ * (Real.log ((f : ℝ) * (2 + |w| + y))) ^ 2 := by
  have hf2 : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  set L : ℝ := Real.log ((f : ℝ) * (2 + |w| + y))
  have hL_ge1 : 1 ≤ L := by
    have h4 : Real.exp 1 ≤ (f : ℝ) * (2 + |w| + y) := by
      have : (8 : ℝ) ≤ (f : ℝ) * (2 + |w| + y) := by nlinarith [abs_nonneg w]
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 1) h4
  have hL_pos : 0 < L := by linarith
  have hy1_pow : (y + 1) ^ σ₀ ≤ 2 * y ^ σ₀ := by
    have h1 : y + 1 ≤ 2 * y := by linarith
    calc (y + 1) ^ σ₀ ≤ (2 * y) ^ σ₀ := Real.rpow_le_rpow (by linarith) h1 hσ₀_pos.le
      _ = (2 : ℝ) ^ σ₀ * y ^ σ₀ := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * y ^ σ₀ := by
          have h2 : (2 : ℝ) ^ σ₀ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₀_hi.le
          rw [Real.rpow_one] at h2
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
  let gNorm : ℝ → ℝ := fun t => ‖perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
  have hdom_inner : ∀ t ∈ Set.Icc (-y) y,
      gNorm t ≤ 2 * C₀ * y ^ σ₀ * L / ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ := by
    intro t ht
    dsimp only [gNorm, perronIntegrand]
    rw [norm_mul]
    have hre_w : (((σ₀ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I).re = σ₀ := by simp
    have hld := hC₀ _ (by linarith) (by linarith)
    have him : (((σ₀ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I).im = t + w := by simp
    rw [him] at hld
    have hlog_le : Real.log ((f : ℝ) * (2 + |t + w|)) ≤ L := by
      apply Real.log_le_log (by
        have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
        exact mul_pos hf_pos (by linarith [abs_nonneg (t + w)]))
      have ht_abs : |t| ≤ y := abs_le.mpr ht
      have htri : |t + w| ≤ |w| + y := by linarith [abs_add_le t w]
      nlinarith [Nat.cast_nonneg (α := ℝ) f]
    have hmvt := norm_diff_cpow_div_le hy (s := (σ₀ : ℂ) + (t : ℂ) * Complex.I) (by simp; linarith)
    have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ := by simp
    rw [hre] at hmvt
    have hstep := mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_le hC₀_pos.le))
      (hmvt.trans (div_le_div_of_nonneg_right hy1_pow (norm_nonneg _)))
      (norm_nonneg _) (by positivity)
    exact hstep.trans_eq (by ring)
  have hsplit_int : ∫ t in Set.Icc (-y) y, gNorm t =
      (∫ t in Set.Icc (-y) (-1), gNorm t) +
      (∫ t in Set.Icc (-1) 1, gNorm t) +
      (∫ t in Set.Icc 1 y, gNorm t) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -y ≤ y),
      ← intervalIntegral.integral_of_le (by linarith : -y ≤ -1),
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ y)]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := -y) (b := -1) (c := 1)
      (hgNorm_int.intervalIntegrable) (hgNorm_int.intervalIntegrable)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := -y) (b := 1) (c := y)
      (hgNorm_int.intervalIntegrable) (hgNorm_int.intervalIntegrable)
    rw [← h2, ← h1]
  show ∫ t in Set.Icc (-y) y, gNorm t ≤ 4 * C₀ * (1 / σ₀ + 1) * y ^ σ₀ * L ^ 2
  rw [hsplit_int]
  have hmid : ∫ t in Set.Icc (-1 : ℝ) 1, gNorm t ≤ 4 * C₀ * y ^ σ₀ * L / σ₀ := by
    have hle : ∀ t ∈ Set.Icc (-1 : ℝ) 1, gNorm t ≤ 2 * C₀ * y ^ σ₀ * L / σ₀ := by
      intro t ht
      refine (hdom_inner t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans ?_
      have hre_le : σ₀ ≤ ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ := by
        have := Complex.abs_re_le_norm ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
        simpa [abs_of_pos hσ₀_pos] using this
      exact div_le_div_of_nonneg_left (by positivity) hσ₀_pos hre_le
    calc ∫ t in Set.Icc (-1 : ℝ) 1, gNorm t
        ≤ ∫ _t in Set.Icc (-1 : ℝ) 1, (2 * C₀ * y ^ σ₀ * L / σ₀) :=
          MeasureTheory.setIntegral_mono_on hgNorm_int.integrableOn continuousOn_const.integrableOn_Icc
            measurableSet_Icc hle
      _ = 2 * (2 * C₀ * y ^ σ₀ * L / σ₀) := by
          rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
          norm_num
      _ = 4 * C₀ * y ^ σ₀ * L / σ₀ := by ring
  have hright : ∫ t in Set.Icc (1 : ℝ) y, gNorm t ≤ 2 * C₀ * y ^ σ₀ * L * Real.log y := by
    have hcont_inv : ContinuousOn (fun t : ℝ => (2 * C₀ * y ^ σ₀ * L) * t⁻¹) (Set.Icc 1 y) :=
      continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => by dsimp only [id_eq]; linarith [ht.1]))
    have hle : ∀ t ∈ Set.Icc (1 : ℝ) y, gNorm t ≤ (2 * C₀ * y ^ σ₀ * L) * t⁻¹ := by
      intro t ht
      refine (hdom_inner t ⟨by linarith [ht.1], ht.2⟩).trans ?_
      rw [div_eq_mul_inv]
      have him_le : t ≤ ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ := by
        have := Complex.abs_im_le_norm ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
        simpa [abs_of_pos (by linarith [ht.1] : 0 < t)] using this
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith [ht.1]) him_le) (by positivity)
    calc ∫ t in Set.Icc (1 : ℝ) y, gNorm t
        ≤ ∫ t in Set.Icc (1 : ℝ) y, (2 * C₀ * y ^ σ₀ * L) * t⁻¹ :=
          MeasureTheory.setIntegral_mono_on hgNorm_int.integrableOn hcont_inv.integrableOn_Icc
            measurableSet_Icc hle
      _ = (2 * C₀ * y ^ σ₀ * L) * ∫ t in (1 : ℝ)..y, t⁻¹ := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
            intervalIntegral.integral_of_le (by linarith)]
      _ = 2 * C₀ * y ^ σ₀ * L * Real.log y := by
          rw [integral_inv_of_pos zero_lt_one (by linarith), div_one]
  have hleft : ∫ t in Set.Icc (-y) (-1 : ℝ), gNorm t ≤ 2 * C₀ * y ^ σ₀ * L * Real.log y := by
    have hcont_inv : ContinuousOn (fun t : ℝ => (2 * C₀ * y ^ σ₀ * L) * (-t)⁻¹) (Set.Icc (-y) (-1)) :=
      continuousOn_const.mul (continuousOn_neg.inv₀ (fun t ht => by linarith [ht.2]))
    have hle : ∀ t ∈ Set.Icc (-y) (-1 : ℝ), gNorm t ≤ (2 * C₀ * y ^ σ₀ * L) * (-t)⁻¹ := by
      intro t ht
      refine (hdom_inner t ⟨ht.1, by linarith [ht.2]⟩).trans ?_
      rw [div_eq_mul_inv]
      have him_le : -t ≤ ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ := by
        have := Complex.abs_im_le_norm ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
        simpa [abs_of_neg (by linarith [ht.2] : t < 0)] using this
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith [ht.2]) him_le) (by positivity)
    calc ∫ t in Set.Icc (-y) (-1 : ℝ), gNorm t
        ≤ ∫ t in Set.Icc (-y) (-1 : ℝ), (2 * C₀ * y ^ σ₀ * L) * (-t)⁻¹ :=
          MeasureTheory.setIntegral_mono_on hgNorm_int.integrableOn hcont_inv.integrableOn_Icc
            measurableSet_Icc hle
      _ = (2 * C₀ * y ^ σ₀ * L) * ∫ t in (-y)..(-1 : ℝ), (-t)⁻¹ := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
            intervalIntegral.integral_of_le (by linarith)]
      _ = (2 * C₀ * y ^ σ₀ * L) * ∫ t in (1 : ℝ)..y, t⁻¹ := by
          rw [intervalIntegral.integral_comp_neg (f := fun u : ℝ => u⁻¹)]
          simp
      _ = 2 * C₀ * y ^ σ₀ * L * Real.log y := by
          rw [integral_inv_of_pos zero_lt_one (by linarith), div_one]
  have hlogy_le : Real.log y ≤ L :=
    Real.log_le_log (by linarith) (by nlinarith [abs_nonneg w])
  have hL_le_sq : L ≤ L ^ 2 := by nlinarith
  calc (∫ t in Set.Icc (-y) (-1), gNorm t) + (∫ t in Set.Icc (-1) 1, gNorm t) +
        (∫ t in Set.Icc 1 y, gNorm t)
      ≤ 2 * C₀ * y ^ σ₀ * L * Real.log y + 4 * C₀ * y ^ σ₀ * L / σ₀ +
        2 * C₀ * y ^ σ₀ * L * Real.log y := by linarith
    _ = 4 * C₀ * y ^ σ₀ * (L / σ₀ + L * Real.log y) := by ring
    _ ≤ 4 * C₀ * y ^ σ₀ * (L ^ 2 / σ₀ + L * L) := by gcongr
    _ = 4 * C₀ * (1 / σ₀ + 1) * y ^ σ₀ * L ^ 2 := by ring

/-- Outer-interval (`|t| > y`) bound for the shifted smoothed-Perron line integral. -/
lemma perron_outer_integral_bound {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hf : 1 < f)
    {σ₀ C₀ w y : ℝ} (hσ₀_pos : 0 < σ₀) (hσ₀_hi : σ₀ < 1) (hC₀_pos : 0 < C₀) (hy : 2 ≤ y)
    (hC₀ : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 3 →
      ‖-deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s‖ ≤
        C₀ * Real.log ((f : ℝ) * (2 + |s.im|)))
    (hgNorm_int : Integrable (fun t : ℝ => ‖perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖) volume) :
    ∫ t in (Set.Icc (-y) y)ᶜ, ‖perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      32 * C₀ * y ^ σ₀ * (Real.log ((f : ℝ) * (2 + |w| + y))) ^ 2 := by
  have hf2 : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  set L : ℝ := Real.log ((f : ℝ) * (2 + |w| + y))
  have hL_ge1 : 1 ≤ L := by
    have h4 : Real.exp 1 ≤ (f : ℝ) * (2 + |w| + y) := by
      have : (8 : ℝ) ≤ (f : ℝ) * (2 + |w| + y) := by nlinarith [abs_nonneg w]
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 1) h4
  have hL_pos : 0 < L := by linarith
  have hy1_pow : (y + 1) ^ σ₀ ≤ 2 * y ^ σ₀ := by
    have h1 : y + 1 ≤ 2 * y := by linarith
    calc (y + 1) ^ σ₀ ≤ (2 * y) ^ σ₀ := Real.rpow_le_rpow (by linarith) h1 hσ₀_pos.le
      _ = (2 : ℝ) ^ σ₀ * y ^ σ₀ := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * y ^ σ₀ := by
          have h2 : (2 : ℝ) ^ σ₀ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₀_hi.le
          rw [Real.rpow_one] at h2
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hy1_pow1 : (y + 1) ^ (σ₀ + 1) ≤ 4 * y ^ (σ₀ + 1) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one, Real.rpow_add (by linarith), Real.rpow_one]
    have h1 : y + 1 ≤ 2 * y := by linarith
    nlinarith [hy1_pow, Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ y) σ₀]
  let gNorm : ℝ → ℝ := fun t => ‖perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
  have hcompl : (Set.Icc (-y) y)ᶜ = Set.Iio (-y) ∪ Set.Ioi y := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union,
      Set.mem_Iio, Set.mem_Ioi]
  have hdisj : Disjoint (Set.Iio (-y)) (Set.Ioi y) := by
    rw [Set.disjoint_left]; intro t ht1 ht2
    simp only [Set.mem_Iio, Set.mem_Ioi] at ht1 ht2; linarith
  show ∫ t in (Set.Icc (-y) y)ᶜ, gNorm t ≤ 32 * C₀ * y ^ σ₀ * L ^ 2
  rw [hcompl, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    hgNorm_int.integrableOn hgNorm_int.integrableOn]
  have houter_bd : ∀ t : ℝ, y < |t| →
      gNorm t ≤ 8 * C₀ * y ^ (σ₀ + 1) * ((L + Real.log (|t| / y)) / |t| ^ 2) := by
    intro t ht
    dsimp only [gNorm, perronIntegrand]
    rw [norm_mul]
    conv_lhs => arg 2; rw [norm_div]
    have hre_w : (((σ₀ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I).re = σ₀ := by simp
    have hld := hC₀ _ (by linarith) (by linarith)
    have him : (((σ₀ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I).im = t + w := by simp
    rw [him] at hld
    have hlog_bd : Real.log ((f : ℝ) * (2 + |t + w|)) ≤ L + Real.log (|t| / y) := by
      have h1 : (f : ℝ) * (2 + |t + w|) ≤ (f : ℝ) * (2 + |w| + y) * (|t| / y) := by
        have htri : |t + w| ≤ |t| + |w| := abs_add_le t w
        have h2w : (2 + |w|) ≤ (2 + |w|) * (|t| / y) := by
          have hge1 : 1 ≤ |t| / y := (one_le_div (by linarith)).mpr (le_of_lt ht)
          nlinarith [abs_nonneg w]
        have hyt : y * (|t| / y) = |t| := mul_div_cancel₀ _ (by linarith)
        have hsum : 2 + |t + w| ≤ (2 + |w| + y) * (|t| / y) := by linarith
        calc (f : ℝ) * (2 + |t + w|) ≤ (f : ℝ) * ((2 + |w| + y) * (|t| / y)) :=
              mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg f)
          _ = (f : ℝ) * (2 + |w| + y) * (|t| / y) := by ring
      have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
      have hpos1 : (0 : ℝ) < (f : ℝ) * (2 + |t + w|) := mul_pos hf_pos (by linarith [abs_nonneg (t + w)])
      have hpos2 : (0 : ℝ) < (f : ℝ) * (2 + |w| + y) := mul_pos hf_pos (by linarith [abs_nonneg w])
      have hpos3 : (0 : ℝ) < |t| / y := div_pos (by linarith) (by linarith)
      calc Real.log ((f : ℝ) * (2 + |t + w|))
          ≤ Real.log ((f : ℝ) * (2 + |w| + y) * (|t| / y)) := Real.log_le_log hpos1 h1
        _ = L + Real.log (|t| / y) := Real.log_mul hpos2.ne' hpos3.ne'
    have hnum : ‖((y + 1 : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1) -
        (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)‖ ≤ 8 * y ^ (σ₀ + 1) := by
      have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1).re = σ₀ + 1 := by simp
      calc ‖((y + 1 : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1) -
            (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)‖
          ≤ (y + 1) ^ (σ₀ + 1) + y ^ (σ₀ + 1) := by
            calc _ ≤ ‖((y + 1 : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)‖ +
                ‖(y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := norm_sub_le _ _
              _ = (y + 1) ^ (σ₀ + 1) + y ^ (σ₀ + 1) := by
                  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
                    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre]
        _ ≤ 4 * y ^ (σ₀ + 1) + 4 * y ^ (σ₀ + 1) := by
            linarith [hy1_pow1, Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ y) (σ₀ + 1)]
        _ = 8 * y ^ (σ₀ + 1) := by ring
    have hden : |t| ^ 2 ≤ ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) *
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := by
      rw [norm_mul, sq]
      have h1 : |t| ≤ ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ := by
        simpa using Complex.abs_im_le_norm ((σ₀ : ℂ) + (t : ℂ) * Complex.I)
      have h2 : |t| ≤ ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
        simpa using Complex.abs_im_le_norm ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)
      exact mul_le_mul h1 h2 (abs_nonneg t) (norm_nonneg _)
    have ht2_pos : 0 < |t| ^ 2 := by nlinarith [ht, hy]
    have hlog_nn : 0 ≤ Real.log (|t| / y) := Real.log_nonneg ((one_le_div (by linarith)).mpr ht.le)
    have hstep := mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_bd hC₀_pos.le))
      (div_le_div₀ (by positivity) hnum ht2_pos hden) (by positivity) (by positivity)
    exact hstep.trans_eq (by ring)
  have hIoi_int : IntegrableOn (fun t : ℝ => (L + Real.log (t / y)) / t ^ 2) (Set.Ioi y) volume := by
    have hr : IntegrableOn (fun t : ℝ =>
        L * t ^ (-(2 : ℝ)) + (2 / Real.sqrt y) * t ^ (-(3 / 2 : ℝ))) (Set.Ioi y) volume :=
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) (by linarith)).const_mul L).add
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) (by linarith)).const_mul _)
    refine hr.mono' (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
    · refine ContinuousOn.div ?_ (continuousOn_id.pow 2) (fun t ht => by
        have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
        exact pow_ne_zero 2 ht_pos.ne')
      refine continuousOn_const.add (ContinuousOn.log (continuousOn_id.div_const y) (fun t ht => ?_))
      exact (div_pos (by linarith [Set.mem_Ioi.mp ht]) (by linarith)).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      have hlog_nn : 0 ≤ Real.log (t / y) := Real.log_nonneg ((one_le_div (by linarith)).mpr ht.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), add_div]
      have h1 : L / t ^ 2 = L * t ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg ht_pos.le, Real.rpow_two, div_eq_mul_inv]
      have h2 : Real.log (t / y) / t ^ 2 ≤ (2 / Real.sqrt y) * t ^ (-(3 / 2 : ℝ)) := by
        calc Real.log (t / y) / t ^ 2 ≤ (2 * Real.sqrt (t / y)) / t ^ 2 :=
              div_le_div_of_nonneg_right (log_le_two_sqrt (div_pos ht_pos (by linarith))) (by positivity)
          _ = (2 / Real.sqrt y) * (Real.sqrt t / t ^ (2 : ℝ)) := by
              rw [Real.sqrt_div ht_pos.le, Real.rpow_two]; ring
          _ = (2 / Real.sqrt y) * t ^ (-(3 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow t, ← Real.rpow_sub ht_pos]; norm_num
      linarith
  have hpos_side : ∫ t in Set.Ioi y, gNorm t ≤ 8 * C₀ * y ^ σ₀ * (L + 1) := by
    calc ∫ t in Set.Ioi y, gNorm t
        ≤ ∫ t in Set.Ioi y, 8 * C₀ * y ^ (σ₀ + 1) * ((L + Real.log (t / y)) / t ^ 2) := by
          refine MeasureTheory.setIntegral_mono_on hgNorm_int.integrableOn
            (hIoi_int.const_mul _) measurableSet_Ioi (fun t ht => ?_)
          have h1 := houter_bd t (by rw [abs_of_pos (by linarith [Set.mem_Ioi.mp ht])]; exact ht)
          rwa [abs_of_pos (by linarith [Set.mem_Ioi.mp ht])] at h1
      _ = 8 * C₀ * y ^ (σ₀ + 1) * ∫ t in Set.Ioi y, (L + Real.log (t / y)) / t ^ 2 :=
          MeasureTheory.integral_const_mul _ _
      _ = 8 * C₀ * y ^ (σ₀ + 1) * ((L + 1) / y) := by
          rw [integral_Ioi_add_log_div_sq hL_pos.le (by linarith)]
      _ = 8 * C₀ * y ^ σ₀ * (L + 1) := by
          rw [Real.rpow_add (by linarith), Real.rpow_one]
          field_simp [(by linarith : y ≠ 0)]
  have hneg_side : ∫ t in Set.Iio (-y), gNorm t ≤ 8 * C₀ * y ^ σ₀ * (L + 1) := by
    have hpre : -Set.Ioi y = Set.Iio (-y) := by ext t; simp
    have hneg_int : IntegrableOn (fun t : ℝ => (L + Real.log ((-t) / y)) / (-t) ^ 2)
        (Set.Iio (-y)) volume := by
      simpa [hpre] using hIoi_int.comp_neg
    have hneg_val : ∫ t in Set.Iio (-y), (L + Real.log ((-t) / y)) / (-t) ^ 2 = (L + 1) / y := by
      rw [← integral_Ioi_add_log_div_sq hL_pos.le (by linarith)]
      rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      rw [← MeasureTheory.integral_neg_eq_self (f := Set.indicator (Set.Ioi y)
        (fun u : ℝ => (L + Real.log (u / y)) / u ^ 2))]
      congr 1; ext t
      by_cases ht : t < -y
      · have ht' : y < -t := by linarith
        simp [Set.indicator_of_mem, ht, ht']
      · have ht' : ¬(y < -t) := by linarith
        simp [Set.indicator_of_notMem, ht, ht']
    calc ∫ t in Set.Iio (-y), gNorm t
        ≤ ∫ t in Set.Iio (-y), 8 * C₀ * y ^ (σ₀ + 1) * ((L + Real.log ((-t) / y)) / (-t) ^ 2) := by
          refine MeasureTheory.setIntegral_mono_on hgNorm_int.integrableOn
            (hneg_int.const_mul _) measurableSet_Iio (fun t ht => ?_)
          have htn : t < 0 := by linarith [Set.mem_Iio.mp ht]
          have h1 := houter_bd t (by rw [abs_of_neg htn]; linarith [Set.mem_Iio.mp ht])
          rwa [abs_of_neg htn] at h1
      _ = 8 * C₀ * y ^ (σ₀ + 1) * ∫ t in Set.Iio (-y), (L + Real.log ((-t) / y)) / (-t) ^ 2 :=
          MeasureTheory.integral_const_mul _ _
      _ = 8 * C₀ * y ^ (σ₀ + 1) * ((L + 1) / y) := by rw [hneg_val]
      _ = 8 * C₀ * y ^ σ₀ * (L + 1) := by
          rw [Real.rpow_add (by linarith), Real.rpow_one]
          field_simp [(by linarith : y ≠ 0)]
  have hL1 : L + 1 ≤ 2 * L ^ 2 := by nlinarith
  calc (∫ t in Set.Iio (-y), gNorm t) + (∫ t in Set.Ioi y, gNorm t)
      ≤ 8 * C₀ * y ^ σ₀ * (L + 1) + 8 * C₀ * y ^ σ₀ * (L + 1) := add_le_add hneg_side hpos_side
    _ = 16 * C₀ * y ^ σ₀ * (L + 1) := by ring
    _ ≤ 16 * C₀ * y ^ σ₀ * (2 * L ^ 2) := by gcongr
    _ = 32 * C₀ * y ^ σ₀ * L ^ 2 := by ring

/-- **Main Perron Bridge (`QRH θ → QRHVonMangoldtInput θ`):**
for `1/2 ≤ θ < 1`, Dirichlet `L`-function nonvanishing `QRH θ` implies the uniform twisted
von Mangoldt estimate `QRHVonMangoldtInput θ`. -/
theorem qrh_implies_vonMangoldt {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) :
    QRH θ → QRHVonMangoldtInput θ := by
  intro hQRH σ₀ hσ₀_lo hσ₀_hi
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_logDeriv_LFunction_le hθ hθ1 hQRH hσ₀_lo hσ₀_hi
  have hσ₀_pos : 0 < σ₀ := by linarith
  set C₁ : ℝ := 1 + C₀ * (4 * (1 / σ₀ + 1) + 32)
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos.le, ?_⟩
  intro f _ hf ψ _hprim hψ y hy w
  have hf2 : (2 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  set L : ℝ := Real.log ((f : ℝ) * (2 + |w| + y))
  have hL_ge1 : 1 ≤ L := by
    have h4 : Real.exp 1 ≤ (f : ℝ) * (2 + |w| + y) := by
      have : (8 : ℝ) ≤ (f : ℝ) * (2 + |w| + y) := by nlinarith [abs_nonneg w]
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 1) h4
  have hL_pos : 0 < L := by linarith
  -- Integrability on `Re(s) = 2` for individual `x > 0` (to justify subtracting `y + 1` and `y`).
  have hline2_int : ∀ x : ℝ, 0 < x →
      Integrable (fun t : ℝ =>
        (-deriv (DirichletCharacter.LFunction ψ) ((2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I) /
          DirichletCharacter.LFunction ψ ((2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I)) *
          (x : ℂ) ^ ((3 : ℂ) + (t : ℂ) * Complex.I) /
          (((2 : ℂ) + (t : ℂ) * Complex.I) * ((3 : ℂ) + (t : ℂ) * Complex.I))) volume := by
    intro x hx
    have hdom : Integrable (fun t : ℝ =>
        (C₀ * x ^ (3 : ℝ)) * (Real.log ((f : ℝ) * (2 + |t + w|)) / ((2 : ℝ) ^ 2 + t ^ 2))) volume :=
      (integrable_log_div_sq hf w (by norm_num)).const_mul _
    refine hdom.mono' (Continuous.aestronglyMeasurable ?_) ?_
    · have hL_diff := DirichletCharacter.differentiable_LFunction hψ
      have hne : ∀ t : ℝ, DirichletCharacter.LFunction ψ ((2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        intro t
        exact hQRH f ψ _ (by simp; linarith) (fun h => by have := congrArg Complex.re h; simp at this)
      have hc1 : Continuous (fun t : ℝ =>
          -deriv (DirichletCharacter.LFunction ψ) ((2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I) /
            DirichletCharacter.LFunction ψ ((2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I)) :=
        (((differentiable_deriv_LFunction hψ).continuous.comp (by fun_prop)).neg).div
          (hL_diff.continuous.comp (by fun_prop)) hne
      have hc2 : Continuous (fun t : ℝ => (x : ℂ) ^ ((3 : ℂ) + (t : ℂ) * Complex.I)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      refine (hc1.mul hc2).div (by fun_prop) (fun t => mul_ne_zero ?_ ?_)
      · intro h; have := congrArg Complex.re h; simp at this
      · intro h; have := congrArg Complex.re h; simp at this
    · filter_upwards with t
      have hld := hC₀ f ψ hf hψ ((2 : ℂ) + ((t + w : ℝ) : ℂ) * Complex.I)
        (by simp; linarith) (by simp; norm_num)
      simp only [add_im, im_ofNat, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero, zero_add] at hld
      rw [norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre3 : ((3 : ℂ) + (t : ℂ) * Complex.I).re = 3 := by simp
      rw [hre3]
      have hden : (2 : ℝ) ^ 2 + t ^ 2 ≤
          ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(3 : ℂ) + (t : ℂ) * Complex.I‖ := by
        have hn2 : (2 : ℝ) ^ 2 + t ^ 2 = ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        have hn3 : ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(3 : ℂ) + (t : ℂ) * Complex.I‖ := by
          have hsq : ‖(2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 ≤ ‖(3 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
            simp; linarith
          exact le_of_sq_le_sq hsq (norm_nonneg _)
        rw [hn2, sq]; gcongr
      have hlog_nn : 0 ≤ Real.log ((f : ℝ) * (2 + |t + w|)) :=
        Real.log_nonneg (by nlinarith [abs_nonneg (t + w)])
      calc ‖-deriv (DirichletCharacter.LFunction ψ) _ / DirichletCharacter.LFunction ψ _‖ *
            x ^ (3 : ℝ) / (‖(2 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(3 : ℂ) + (t : ℂ) * Complex.I‖)
          ≤ (C₀ * Real.log ((f : ℝ) * (2 + |t + w|))) * x ^ (3 : ℝ) / ((2 : ℝ) ^ 2 + t ^ 2) := by
            exact div_le_div₀ (mul_nonneg (mul_nonneg hC₀_pos.le hlog_nn) (by positivity))
              (mul_le_mul_of_nonneg_right hld (by positivity)) (by positivity) hden
        _ = C₀ * x ^ (3 : ℝ) * (Real.log ((f : ℝ) * (2 + |t + w|)) / ((2 : ℝ) ^ 2 + t ^ 2)) := by
            ring
  -- Shift the Perron line to `Re(s) = σ₀`.
  have hpsi1_eq : psi1Sum ψ w (y + 1) - psi1Sum ψ w y =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
    rw [psi1Sum_diff_eq_perron_line_two ψ hy hline2_int,
      perron_line_shift hθ hθ1 hQRH hσ₀_lo hσ₀_hi hf hψ hy]
  -- Integrability of `gNorm t = ‖perronIntegrand ψ w y (σ₀ + t * I)‖`.
  let gNorm : ℝ → ℝ := fun t => ‖perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
  have hgNorm_int : Integrable gNorm volume := by
    have hdom : Integrable (fun t : ℝ =>
        (C₀ * (2 * (y + 1) ^ (3 : ℝ))) *
          (Real.log ((f : ℝ) * (2 + |t + w|)) / (σ₀ ^ 2 + t ^ 2))) volume :=
      (integrable_log_div_sq hf w hσ₀_pos).const_mul _
    refine hdom.mono' (Continuous.aestronglyMeasurable ?_) ?_
    · have hL_diff := DirichletCharacter.differentiable_LFunction hψ
      have hne : ∀ t : ℝ, DirichletCharacter.LFunction ψ (((σ₀ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I) ≠ 0 := by
        intro t
        exact hQRH f ψ _ (by simp; linarith) (fun h => by have := congrArg Complex.re h; simp at this; linarith)
      have hc1 : Continuous (fun t : ℝ =>
          -deriv (DirichletCharacter.LFunction ψ) (((σ₀ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I) /
            DirichletCharacter.LFunction ψ (((σ₀ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I)) :=
        (((differentiable_deriv_LFunction hψ).continuous.comp (by fun_prop)).neg).div
          (hL_diff.continuous.comp (by fun_prop)) hne
      have hc2 : Continuous (fun t : ℝ =>
          ((((y + 1 : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1) -
            (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)) /
            (((σ₀ : ℂ) + (t : ℂ) * Complex.I) * ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)))) := by
        have hcy1 : Continuous (fun t : ℝ => ((y + 1 : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
        have hcy : Continuous (fun t : ℝ => (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)) :=
          Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))
        refine (hcy1.sub hcy).div (by fun_prop) (fun t => mul_ne_zero ?_ ?_)
        · intro h; have := congrArg Complex.re h; simp at this; linarith
        · intro h; have := congrArg Complex.re h; simp at this; linarith
      exact (hc1.mul hc2).norm
    · filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      dsimp only [gNorm, perronIntegrand]
      have hre_w : (((σ₀ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I).re = σ₀ := by simp
      have hld := hC₀ f ψ hf hψ _ (by linarith) (by linarith)
      have him : (((σ₀ : ℂ) + (t : ℂ) * Complex.I) + (w : ℂ) * Complex.I).im = t + w := by simp
      rw [him] at hld
      rw [norm_mul]
      conv_lhs => arg 2; rw [norm_div]
      have hnum : ‖((y + 1 : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1) -
          (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)‖ ≤ 2 * (y + 1) ^ (3 : ℝ) := by
        have hre : ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1).re = σ₀ + 1 := by simp
        calc ‖((y + 1 : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1) -
              (y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)‖
            ≤ (y + 1) ^ (σ₀ + 1) + y ^ (σ₀ + 1) := by
              calc _ ≤ ‖((y + 1 : ℝ) : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)‖ +
                  ‖(y : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := norm_sub_le _ _
                _ = (y + 1) ^ (σ₀ + 1) + y ^ (σ₀ + 1) := by
                    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
                      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hre]
          _ ≤ 2 * (y + 1) ^ (3 : ℝ) := by
              have h1 : (y + 1) ^ (σ₀ + 1) ≤ (y + 1) ^ (3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              have h2 : y ^ (σ₀ + 1) ≤ (y + 1) ^ (3 : ℝ) :=
                (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)).trans h1
              linarith
      have hden : σ₀ ^ 2 + t ^ 2 ≤ ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) *
          ((σ₀ : ℂ) + (t : ℂ) * Complex.I + 1)‖ := by
        rw [norm_mul]
        have hn1 : σ₀ ^ 2 + t ^ 2 = ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
        have hn2 : ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
          have hsq : ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 ≤
              ‖(σ₀ : ℂ) + (t : ℂ) * Complex.I + 1‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
            simp; nlinarith
          exact le_of_sq_le_sq hsq (norm_nonneg _)
        rw [hn1, sq]; gcongr
      calc ‖-deriv (DirichletCharacter.LFunction ψ) _ / DirichletCharacter.LFunction ψ _‖ *
            (‖_ - _‖ / ‖_ * _‖)
          ≤ (C₀ * Real.log ((f : ℝ) * (2 + |t + w|))) * ((2 * (y + 1) ^ (3 : ℝ)) / (σ₀ ^ 2 + t ^ 2)) :=
            mul_le_mul hld (div_le_div₀ (by positivity) hnum (by positivity) hden) (by positivity)
              (mul_nonneg hC₀_pos.le (Real.log_nonneg (by nlinarith [abs_nonneg (t + w)])))
        _ = C₀ * (2 * (y + 1) ^ (3 : ℝ)) * (Real.log ((f : ℝ) * (2 + |t + w|)) / (σ₀ ^ 2 + t ^ 2)) := by
            ring
  have hpartA := perron_inner_integral_bound hf hσ₀_pos hσ₀_hi hC₀_pos hy (hC₀ f ψ hf hψ) hgNorm_int
  have hpartB := perron_outer_integral_bound hf hσ₀_pos hσ₀_hi hC₀_pos hy (hC₀ f ψ hf hψ) hgNorm_int
  -- Combine Part A, Part B, and the 1-term difference bound.
  have hint_total : ‖psi1Sum ψ w (y + 1) - psi1Sum ψ w y‖ ≤
      C₀ * (4 * (1 / σ₀ + 1) + 32) * y ^ σ₀ * L ^ 2 := by
    rw [hpsi1_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have h2pi_inv : (2 * Real.pi)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; linarith [Real.pi_gt_three]
    have hnorm_le : ‖∫ t : ℝ, perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ∫ t : ℝ, gNorm t := MeasureTheory.norm_integral_le_integral_norm _
    have hsplit : ∫ t : ℝ, gNorm t =
        (∫ t in Set.Icc (-y) y, gNorm t) + ∫ t in (Set.Icc (-y) y)ᶜ, gNorm t :=
      (MeasureTheory.integral_add_compl measurableSet_Icc hgNorm_int).symm
    calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, perronIntegrand ψ w y ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 1 * ∫ t : ℝ, gNorm t :=
          mul_le_mul h2pi_inv hnorm_le (norm_nonneg _) zero_le_one
      _ = (∫ t in Set.Icc (-y) y, gNorm t) + ∫ t in (Set.Icc (-y) y)ᶜ, gNorm t := by
          rw [one_mul, hsplit]
      _ ≤ 4 * C₀ * (1 / σ₀ + 1) * y ^ σ₀ * L ^ 2 + 32 * C₀ * y ^ σ₀ * L ^ 2 :=
          add_le_add hpartA hpartB
      _ = C₀ * (4 * (1 / σ₀ + 1) + 32) * y ^ σ₀ * L ^ 2 := by ring
  have h1term := norm_vonMangoldtSum_sub_psi1Sum_diff_le ψ w y hy
  have hlog_y1 : Real.log (y + 1) ≤ y ^ σ₀ * L ^ 2 := by
    have hlog_le : Real.log (y + 1) ≤ L :=
      Real.log_le_log (by linarith) (by nlinarith [abs_nonneg w])
    have hy_ge1 : (1 : ℝ) ≤ y ^ σ₀ := Real.one_le_rpow (by linarith) hσ₀_pos.le
    have hL_le : L ≤ L ^ 2 := by nlinarith
    calc Real.log (y + 1) ≤ L := hlog_le
      _ ≤ 1 * L ^ 2 := by linarith
      _ ≤ y ^ σ₀ * L ^ 2 := mul_le_mul_of_nonneg_right hy_ge1 (by positivity)
  have hsum_comm : (∑ n ∈ Finset.Icc 1 (Nat.floor y),
        (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(Complex.I * (w : ℂ)))) =
      ∑ n ∈ Finset.Icc 1 (Nat.floor y),
        (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    congr 2; ring
  rw [hsum_comm]
  calc ‖∑ n ∈ Finset.Icc 1 (Nat.floor y),
          (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I)‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 (Nat.floor y),
            (ArithmeticFunction.vonMangoldt n : ℂ) * ψ n * (n : ℂ) ^ (-(w : ℂ) * Complex.I)) -
          (psi1Sum ψ w (y + 1) - psi1Sum ψ w y)‖ +
        ‖psi1Sum ψ w (y + 1) - psi1Sum ψ w y‖ := norm_le_norm_sub_add _ _
    _ ≤ y ^ σ₀ * L ^ 2 + C₀ * (4 * (1 / σ₀ + 1) + 32) * y ^ σ₀ * L ^ 2 :=
        add_le_add (h1term.trans hlog_y1) hint_total
    _ = C₁ * y ^ σ₀ * L ^ 2 := by dsimp only [C₁]; ring

/-- **Complete RE2 Analytic Bridge (`QRHToPrimeSumBridge θ`):**
proved unconditionally inside Lean for every `1/2 ≤ θ < 1`. -/
theorem qrh_implies_primeSum_bridge {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) :
    QRHToPrimeSumBridge θ :=
  fun hQRH => qrhVonMangoldt_implies_primeSum hθ (qrh_implies_vonMangoldt hθ hθ1 hQRH)

/-! ### Section 5: End-to-End `Ω(N - p) = 27` Theorems Without `QRHToPrimeSumBridge` -/

/-- **General `θ ∈ [1/2, 1)` Corollary (RE2 Bridge Discharged):**
from ONLY (1) `QRHPrimitive θ` (e.g., Alpöge's Dirichlet GRH at `θ = 1/2` or OpenAI's `QRH(7/8)`),
(2) `DeLaValleePoussinMobius` (or `VinogradovKorobovMobiusExact`), and
(3) `BombieriVinogradovPsi` (`MV2007` Vol. II §20.2 / `IK2004` Thm. 17.1),
every sufficiently large even integer `N` admits a prime `p ∈ (N/4, N/2]` with `Ω(N - p) = 27`. -/
theorem exists_prime_omega27_of_qrh_dlvp_bv {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hQRH : QRHPrimitive θ)
    (hDLVP : DeLaValleePoussinMobius)
    (hBVψ : BombieriVinogradovPsi) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, Nat.Prime p ∧ N / 4 < p ∧ p ≤ N / 2 ∧
        ArithmeticFunction.cardFactors (N - p) = 27 ∧
        (N - p).primeFactorsList.length = 27 :=
  exists_prime_omega27_from_textbook_sources hθ hθ1 hQRH
    (qrh_implies_vonMangoldt hθ hθ1) hDLVP hBVψ

/-- **Shorter Dirichlet-GRH Route (RE2 Bridge Discharged, Bypasses Cyclotomic Factorization):**
from ONLY (1) `QRHStrong (1 / 2)` (matching Alpöge's Dirichlet `LFunction_ne_zero_of_half_lt_re`
at the statement level), (2) `DeLaValleePoussinMobius`, (3) `EHP2022Theorem1Psi` (`EHP2022` Thm. 3,
`m ≥ 3, z ≥ m`), and (4) `RHPsiBound` (`m = 1, 2`),
every sufficiently large even integer `N` admits a prime `p ∈ (N/4, N/2]` with `Ω(N - p) = 27`. -/
theorem exists_prime_omega27_of_dirichlet_grh_dlvp_ehp
    (hGRH : QRHStrong (1 / 2))
    (hDLVP : DeLaValleePoussinMobius)
    (hEHP : EHP2022Theorem1Psi)
    (hRHψ : RHPsiBound) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, Nat.Prime p ∧ N / 4 < p ∧ p ≤ N / 2 ∧
        ArithmeticFunction.cardFactors (N - p) = 27 ∧
        (N - p).primeFactorsList.length = 27 :=
  exists_prime_omega27_of_even le_rfl (by norm_num)
    ⟨(qrhStrong_iff_qrh (1 / 2)).mp hGRH,
     qrh_implies_primeSum_bridge le_rfl (by norm_num),
     vinogradovKorobov_implies_mobiusPNT hDLVP,
     grh_progression_implies_bv (ehp2022_and_rh_implies_grh_pi hEHP hRHψ)⟩

/-- **Dedekind-ERH Route (RE2 Bridge Discharged):**
from `AlpoegeERHStatement` + `CyclotomicDedekindFactorization` + `DeLaValleePoussinMobius` +
`EHP2022Theorem1Psi` + `RHPsiBound`, every sufficiently large even `N` admits a prime
`p ∈ (N/4, N/2]` with `Ω(N - p) = 27`. -/
theorem exists_prime_omega27_of_alpoege_ERH_dlvp_ehp
    (hERH : AlpoegeERHStatement)
    (hFact : CyclotomicDedekindFactorization)
    (hDLVP : DeLaValleePoussinMobius)
    (hEHP : EHP2022Theorem1Psi)
    (hRHψ : RHPsiBound) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, Nat.Prime p ∧ N / 4 < p ∧ p ≤ N / 2 ∧
        ArithmeticFunction.cardFactors (N - p) = 27 ∧
        (N - p).primeFactorsList.length = 27 :=
  exists_prime_omega27_from_alpoege_ERH_and_EHP2022 hERH hFact
    (qrh_implies_vonMangoldt le_rfl (by norm_num)) hDLVP hEHP hRHψ

#print axioms norm_LFunction_le_of_re_ge
#print axioms norm_logDeriv_LFunction_le
#print axioms smoothed_perron_mellin
#print axioms perron_line_shift
#print axioms qrh_implies_vonMangoldt
#print axioms qrh_implies_primeSum_bridge
#print axioms exists_prime_omega27_of_qrh_dlvp_bv
#print axioms exists_prime_omega27_of_dirichlet_grh_dlvp_ehp
#print axioms exists_prime_omega27_of_alpoege_ERH_dlvp_ehp

end ConcreteOmega27Perron
