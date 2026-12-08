import ConcreteOmega27RE2Mobius

/-!
# Concrete `Ω = 27` Reflected Major-Arc Assembly (`RE2`) and Combined `(RE1) + (RE2)`

This module completes the §2 reflected major-arc estimate (`paper/main.tex` Proposition 2.5 /
Theorem 1.3(`RE2`)) for the manuscript's exact bilinear form `Q_Y_maj N M N₂ Y L α β`
(`ConcreteOmega27MinorArc.Q_Y_maj`), and combines it with the unconditional minor-arc theorem
`ConcreteOmega27MinorArc.concreteOmega27_RE1_minor_arc_scaled` (`RE1`) to obtain the full
reflected bilinear estimate on `Q_Y_sgn N M N₂ Y L α β` at `K = 26, A = 5.2`.

## Dependency & Hypothesis Boundary

* `ConcreteOmega27MinorArc` (`RE1`) and `ConcreteOmega27RE2Parseval` (Lemmas 2.1 and 2.3) are
  100% unconditional.
* `ConcreteOmega27RE2Mobius` (Lemmas 2.2 and 2.4) and this final assembly take the two explicit
  analytic hypotheses stated in `paper/main.tex` §2:
  1. `MobiusPNTBound`: classical Siegel–Walfisz / PNT twisted Möbius bound (used only for the
     principal character `ψ = 1`, Lemma 2.2);
  2. `QRHPrimeSumInput θ` (`1 / 2 ≤ θ < 1`): quasi-GRH prime-sum input for primitive characters
     (used only for nonprincipal characters `ψ ≠ 1`, Lemma 2.4).
* No custom axioms, `sorry`, or `admit` are introduced anywhere.
-/

open scoped BigOperators Classical
open Real MeasureTheory
open Goldbach.ReturnMomentOperatorBounds
open Goldbach.ReturnMomentHistory.Proposition44Discharged
open ConcreteOmega27AnalyticIngredients
open ConcreteOmega27MinorArc
open ConcreteOmega27RE2Parseval
open ConcreteOmega27RE2Mobius

namespace ConcreteOmega27RE2

noncomputable section

/-! ## Section 1: Elementary Bounds & Exceptional-Character Exponential Bound -/

section ElementaryHelpers

/-- Trivial triangle bound on `re2Sseq`: `‖re2Sseq M α q ψ t‖ ≤ 2 * M * B`. -/
lemma re2Sseq_norm_le {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    {q : ℕ} {α : ℕ → ℂ} (hα : ∀ m : ℕ, ‖α m‖ ≤ B)
    (ψ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖re2Sseq M α q ψ t‖ ≤ 2 * M * B := by
  unfold re2Sseq
  have h1 : ‖∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
      α m * ψ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
      ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)), B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m hm => ?_))
    have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
    rw [norm_mul, norm_mul, norm_cpow_I_mul_nat hm1 t, mul_one]
    exact (mul_le_mul (hα m) (ψ.norm_le_one _) (norm_nonneg _) hB).trans (by rw [mul_one])
  have hcard : ((Finset.Icc 1 (Nat.floor (2 * M))).card : ℝ) ≤ 2 * M := by
    rw [Nat.card_Icc]
    have hle : Nat.floor (2 * M) + 1 - 1 = Nat.floor (2 * M) := by omega
    rw [hle]
    exact Nat.floor_le (by linarith)
  calc ‖∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
          α m * ψ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖
      ≤ ((Finset.Icc 1 (Nat.floor (2 * M))).card : ℝ) * B := by
        simpa [Finset.sum_const, nsmul_eq_mul] using h1
    _ ≤ 2 * M * B := mul_le_mul_of_nonneg_right hcard hB

/-- Trivial bound on a dyadic prime sum over the top band: `‖re2DyadicPrimeSum ...‖ ≤ 1`
whenever `omega27BandMass N L 25 < 1`. -/
lemma re2DyadicPrimeSum_norm_le_one {N q : ℕ} {L P u : ℝ}
    (hV_lt1 : omega27BandMass N L ⟨25, by omega⟩ < 1)
    (ψt : DirichletCharacter ℂ q) :
    ‖re2DyadicPrimeSum N L q ψt P u‖ ≤ 1 := by
  unfold re2DyadicPrimeSum
  have h1 : ‖∑ p ∈ (omega27Band N L ⟨25, by omega⟩).filter
        (fun (p : ℕ) => P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P),
      ψt (p : ZMod q) * ((p : ℂ) ^ (Complex.I * (u : ℂ))) / (p : ℂ)‖ ≤
      ∑ p ∈ (omega27Band N L ⟨25, by omega⟩).filter
        (fun (p : ℕ) => P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P), (p : ℝ)⁻¹ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
    have hp_band : p ∈ omega27Band N L ⟨25, by omega⟩ := (Finset.mem_filter.mp hp).1
    have hp_pos : 0 < p := (mem_omega27Band_iff.mp hp_band).1.pos
    rw [norm_div, norm_mul, norm_cpow_I_mul_nat hp_pos u, mul_one, Complex.norm_natCast]
    calc ‖ψt (p : ZMod q)‖ / (p : ℝ)
        ≤ 1 / (p : ℝ) := div_le_div_of_nonneg_right (ψt.norm_le_one _) (Nat.cast_nonneg _)
      _ = (p : ℝ)⁻¹ := one_div _
  have h2 : (∑ p ∈ (omega27Band N L ⟨25, by omega⟩).filter
        (fun (p : ℕ) => P ≤ (p : ℝ) ∧ (p : ℝ) < 2 * P), (p : ℝ)⁻¹) ≤
      omega27BandMass N L ⟨25, by omega⟩ := by
    unfold omega27BandMass
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  linarith

/-- Continuity of `u ↦ re2DyadicPrimeSum N L q ψt P u`. -/
lemma continuous_re2DyadicPrimeSum (N q : ℕ) (L P : ℝ) (ψt : DirichletCharacter ℂ q) :
    Continuous (fun u : ℝ => re2DyadicPrimeSum N L q ψt P u) := by
  unfold re2DyadicPrimeSum
  refine continuous_finset_sum _ (fun p hp => ?_)
  have hp_pos : (0 : ℝ) < (p : ℝ) :=
    Nat.cast_pos.mpr (mem_omega27Band_iff.mp (Finset.mem_filter.mp hp).1).1.pos
  have heq : (fun u : ℝ => (p : ℂ) ^ (Complex.I * (u : ℂ))) =
      fun u : ℝ => Complex.exp (((u * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) :=
    funext (fun u => by simpa only [Complex.ofReal_natCast] using cpow_I_mul_of_pos hp_pos u)
  have hc : Continuous (fun u : ℝ => (p : ℂ) ^ (Complex.I * (u : ℂ))) := by
    rw [heq]; fun_prop
  exact (continuous_const.mul hc).div_const _

/-- Upper bound on the dyadic count of the top band: `(topBandDyadCount L : ℝ) ≤ 4 * L` for `2 ≤ L`. -/
lemma topBandDyadCount_le {L : ℝ} (hL : 2 ≤ L) :
    (topBandDyadCount L : ℝ) ≤ 4 * L := by
  unfold topBandDyadCount
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        have h21 : (2 : ℕ) * ((1 : ℝ) / 2) = 1 := by norm_num
        rw [h21]
        have := Real.exp_one_lt_d9
        nlinarith
      nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hpow : L ^ omega27BandExp ⟨25, by omega⟩ ≤ L := by
    have hle1 : omega27BandExp ⟨25, by omega⟩ ≤ 1 := by
      linarith [(omega27BandExp_bounds ⟨25, by omega⟩).2]
    calc L ^ omega27BandExp ⟨25, by omega⟩
        ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hle1
      _ = L := Real.rpow_one L
  have hdiv : L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2 ≤ 2 * L := by
    calc L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2
        ≤ L / (1 / 2) := div_le_div₀ (by linarith) hpow (by norm_num) hlog2
      _ = 2 * L := by ring
  have hceil : (Nat.ceil (L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2) : ℝ) ≤
      L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2 + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)))
  rw [Nat.cast_add, Nat.cast_one]
  linarith

/-- Lower and upper bounds on each dyadic scale `topBandDyadP L j` for `j < topBandDyadCount L`. -/
lemma topBandDyadP_bounds {L : ℝ} (hL : 1 ≤ L) {j : ℕ} (hj : j < topBandDyadCount L) :
    Real.exp (L ^ omega27BandExp ⟨25, by omega⟩) ≤ topBandDyadP L j ∧
    Real.exp (L ^ (0.001 : ℝ)) ≤ topBandDyadP L j ∧
    topBandDyadP L j ≤ 2 * Real.exp (2 * L ^ (0.002 : ℝ)) := by
  unfold topBandDyadP
  have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hlo1 : Real.exp (L ^ omega27BandExp ⟨25, by omega⟩) ≤
      (2 : ℝ) ^ j * Real.exp (L ^ omega27BandExp ⟨25, by omega⟩) := by
    calc Real.exp (L ^ omega27BandExp ⟨25, by omega⟩)
        = 1 * Real.exp (L ^ omega27BandExp ⟨25, by omega⟩) := (one_mul _).symm
      _ ≤ (2 : ℝ) ^ j * Real.exp (L ^ omega27BandExp ⟨25, by omega⟩) :=
        mul_le_mul_of_nonneg_right h2j_ge1 (le_of_lt (Real.exp_pos _))
  have hlo2 : Real.exp (L ^ (0.001 : ℝ)) ≤ Real.exp (L ^ omega27BandExp ⟨25, by omega⟩) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (le_of_lt (omega27BandExp_bounds _).1))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj_le : j ≤ Nat.ceil (L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2) := by
    unfold topBandDyadCount at hj; omega
  have hj_r : (j : ℝ) ≤ L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2 + 1 := by
    have h1 : (j : ℝ) ≤ (Nat.ceil (L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2) : ℝ) := by
      exact_mod_cast hj_le
    have h2 : (Nat.ceil (L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2) : ℝ) ≤
        L ^ omega27BandExp ⟨25, by omega⟩ / Real.log 2 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg (by linarith) _) (le_of_lt hlog2_pos)))
    linarith
  have h2j_le : (2 : ℝ) ^ j ≤ 2 * Real.exp (L ^ omega27BandExp ⟨25, by omega⟩) := by
    have h2eq : (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    have hmul : (j : ℝ) * Real.log 2 ≤ L ^ omega27BandExp ⟨25, by omega⟩ + Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hj_r (le_of_lt hlog2_pos)
      rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt hlog2_pos), one_mul] at this
    rw [h2eq]
    calc Real.exp ((j : ℝ) * Real.log 2)
        ≤ Real.exp (L ^ omega27BandExp ⟨25, by omega⟩ + Real.log 2) := Real.exp_le_exp.mpr hmul
      _ = Real.exp (L ^ omega27BandExp ⟨25, by omega⟩) * Real.exp (Real.log 2) := Real.exp_add _ _
      _ = 2 * Real.exp (L ^ omega27BandExp ⟨25, by omega⟩) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  have ha_le : L ^ omega27BandExp ⟨25, by omega⟩ ≤ L ^ (0.002 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (le_of_lt (omega27BandExp_bounds _).2)
  have hhi : (2 : ℝ) ^ j * Real.exp (L ^ omega27BandExp ⟨25, by omega⟩) ≤
      2 * Real.exp (2 * L ^ (0.002 : ℝ)) := by
    calc (2 : ℝ) ^ j * Real.exp (L ^ omega27BandExp ⟨25, by omega⟩)
        ≤ (2 * Real.exp (L ^ omega27BandExp ⟨25, by omega⟩)) * Real.exp (L ^ omega27BandExp ⟨25, by omega⟩) :=
          mul_le_mul_of_nonneg_right h2j_le (le_of_lt (Real.exp_pos _))
      _ = 2 * Real.exp (2 * L ^ omega27BandExp ⟨25, by omega⟩) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (2 * L ^ (0.002 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  exact ⟨hlo1, hlo2.trans hlo1, hhi⟩

/-- Uniform sub-exponential bound on the Region 2 exceptional character count across all dyadic
scales `P_j = topBandDyadP L j` (`j < topBandDyadCount L`) and all shifts `u : ℝ`:
`(#E_χ(P_j, u) : ℝ) ≤ exp(c_e * L)` for any fixed `c_e > 0` once `L ≥ L₀`. -/
lemma re2_region2_card_exp_bound (C_N C_X A_s c_e : ℝ)
    (hCN : 1 ≤ C_N) (hCX : 1 ≤ C_X) (hAs : 0 < A_s) (hce : 0 < c_e) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N k : ℕ} [NeZero N] [NeZero k], 2 ≤ N → 1 ≤ k →
        ∀ {M x L : ℝ},
          L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
          x ^ ((1 : ℝ) / 5) / 2 ≤ M → M ≤ C_X * (N : ℝ) →
          (k : ℝ) ≤ L ^ (7 : ℝ) →
          ∀ (χ : DirichletCharacter ℂ k) (j : ℕ), j < topBandDyadCount L →
          ∀ u : ℝ,
            ((re2ExceptionalChars N L k χ (topBandDyadP L j) u A_s).card : ℝ) ≤
              Real.exp (c_e * L) := by
  -- Choose `L₀` large enough for:
  -- 1. `L^7 < exp(L^0.001)` (so `k < P_j`)
  -- 2. `4 * exp(2 * L^0.002) ≤ exp(L/5) / (2 * C_X)` (so `2 * P_j ≤ k * N`)
  -- 3. `4 * L^0.002 + C_r * L^0.9995 ≤ c_e * L`
  obtain ⟨L_kP, _, hLkP⟩ := exists_exp_neg_rpow_le_rpow_neg (c := 1) (α := (0.001 : ℝ))
    zero_lt_one (by norm_num) 8
  obtain ⟨L_2P, _, hL2P⟩ := exists_const_mul_rpow_le_rpow 20 0.002 1 (by norm_num) (by norm_num)
  let C_r1 : ℝ := (C_N + 7) * (Real.log (4 * (C_N + 7)) + 2000 * (2 * A_s + 1) + 1)
  have hCr1_pos : 0 < C_r1 := by
    dsimp only [C_r1]
    have hlog : 0 ≤ Real.log (4 * (C_N + 7)) := Real.log_nonneg (by linarith)
    positivity
  obtain ⟨L_ce1, _, hLce1⟩ := exists_const_mul_rpow_le_rpow (8 / c_e) 0.002 1 (by positivity) (by norm_num)
  obtain ⟨L_ce2, _, hLce2⟩ := exists_const_mul_rpow_le_rpow (2 * C_r1 / c_e) 0.9995 1 (by positivity) (by norm_num)
  let L_log : ℝ := max 200 (10 * Real.log (8 * C_X) + 20)
  let L₀ : ℝ := max (max L_kP L_2P) (max (max L_ce1 L_ce2) L_log)
  have hL₀_200 : 200 ≤ L₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨L₀, by linarith, ?_⟩
  intro N k _ _ hN2 hk1 M x L hL hx_exp hlogN hMx hM_leN hkL χ j hj u
  have hL200 : 200 ≤ L := hL₀_200.trans hL
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL_kP : L_kP ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_2P : L_2P ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_ce1 : L_ce1 ≤ L := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL
  have hL_ce2 : L_ce2 ≤ L := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL
  have hL_log : L_log ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  set P : ℝ := topBandDyadP L j
  obtain ⟨_, hP_lo, hP_hi⟩ := topBandDyadP_bounds hL1 hj
  have hP1 : 1 ≤ P := (Real.one_le_exp (Real.rpow_nonneg (by linarith) _)).trans hP_lo
  -- `k < P`
  have hkP : (k : ℝ) < P := by
    have hexp_inv := hLkP L hL_kP
    rw [one_mul, Real.exp_neg, Real.rpow_neg (by linarith)] at hexp_inv
    have hL8 : L ^ (8 : ℝ) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
      have hpos1 : 0 < Real.exp (L ^ (0.001 : ℝ)) := Real.exp_pos _
      have hpos2 : 0 < L ^ (8 : ℝ) := Real.rpow_pos_of_pos hL_pos 8
      exact (inv_le_inv₀ hpos1 hpos2).mp hexp_inv
    have h78 : L ^ (7 : ℝ) < L ^ (8 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    linarith
  -- `2 * P ≤ k * N`
  have h2P_le : 2 * P ≤ ((k * N : ℕ) : ℝ) := by
    have hN_ge : Real.exp (L / 5) / (2 * C_X) ≤ (N : ℝ) := by
      have hx_pow : Real.exp (L / 5) ≤ x ^ ((1 : ℝ) / 5) := by
        have h1 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos L)) hx_exp (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [← Real.exp_mul] at h1; simpa [div_eq_mul_inv] using h1
      have hM_ge : Real.exp (L / 5) / 2 ≤ M := by linarith
      have hdiv := div_le_div_of_nonneg_right (hM_ge.trans hM_leN) (by linarith : (0 : ℝ) ≤ C_X)
      rw [mul_div_cancel_left₀ _ (by linarith : C_X ≠ 0), div_div] at hdiv
      exact hdiv
    have hkN_ge : (N : ℝ) ≤ ((k * N : ℕ) : ℝ) := by
      push_cast
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      calc (N : ℝ) = 1 * (N : ℝ) := (one_mul _).symm
        _ ≤ (k : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hk_ge1 (Nat.cast_nonneg _)
    have h20 : 20 * L ^ (0.002 : ℝ) ≤ L := by
      have h := hL2P L hL_2P; rwa [Real.rpow_one] at h
    have h8CX : 8 * C_X ≤ Real.exp (L / 10) := by
      have hlog : Real.log (8 * C_X) ≤ L / 10 := by
        have h := (le_max_right (200 : ℝ) _).trans hL_log
        linarith
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (by positivity)] at this
    have h4P : 4 * Real.exp (2 * L ^ (0.002 : ℝ)) ≤ Real.exp (L / 5) / (2 * C_X) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_X)]
      calc 4 * Real.exp (2 * L ^ (0.002 : ℝ)) * (2 * C_X)
          = (8 * C_X) * Real.exp (2 * L ^ (0.002 : ℝ)) := by ring
        _ ≤ Real.exp (L / 10) * Real.exp (L / 10) :=
            mul_le_mul h8CX (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L / 5) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  -- Apply `re2_lemma23_region2_count`!
  obtain ⟨hr1, hr_le, hcard⟩ := re2_lemma23_region2_count (L := L) (u := u) (by linarith) hP1 h2P_le hAs hkP χ
  set r : ℕ := Nat.floor (Real.log ((k * N : ℕ) : ℝ) / Real.log (2 * P))
  -- Upper bound on `r`: `r ≤ (C_N + 7) * L ^ 0.999`!
  have hlog2P_ge : L ^ (0.001 : ℝ) ≤ Real.log (2 * P) := by
    have h1 : Real.exp (L ^ (0.001 : ℝ)) ≤ 2 * P := by linarith
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hlogkN_le : Real.log ((k * N : ℕ) : ℝ) ≤ (C_N + 7) * L := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogk : Real.log (k : ℝ) ≤ 7 * L := by
      have h1 : Real.log (k : ℝ) ≤ Real.log (L ^ (7 : ℝ)) := Real.log_le_log hk_pos hkL
      rw [Real.log_rpow hL_pos] at h1
      have hlogL : Real.log L ≤ L := le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith)
      linarith
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hk_pos) (ne_of_gt hN_pos)]
    linarith
  have hr_bd : (r : ℝ) ≤ (C_N + 7) * L ^ (0.999 : ℝ) := by
    have hL001_pos : 0 < L ^ (0.001 : ℝ) := Real.rpow_pos_of_pos hL_pos _
    have hdiv : Real.log ((k * N : ℕ) : ℝ) / Real.log (2 * P) ≤ ((C_N + 7) * L) / L ^ (0.001 : ℝ) :=
      div_le_div₀ (by positivity) hlogkN_le hL001_pos hlog2P_ge
    have hrpow : L / L ^ (0.001 : ℝ) = L ^ (0.999 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_sub hL_pos]; congr 1; norm_num
    calc (r : ℝ) ≤ Real.log ((k * N : ℕ) : ℝ) / Real.log (2 * P) := hr_le
      _ ≤ (C_N + 7) * (L / L ^ (0.001 : ℝ)) := by simpa [mul_div_assoc] using hdiv
      _ = (C_N + 7) * L ^ (0.999 : ℝ) := by rw [hrpow]
  -- `log L ≤ 2000 * L ^ 0.0005` (elementary, zero threshold!).
  have hlogL_rpow : Real.log L ≤ 2000 * L ^ (0.0005 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (0.0005 : ℝ))
    rw [Real.log_rpow hL_pos] at h1
    linarith
  -- Bound `(4 * r * L ^ (2 * A_s)) ^ r ≤ exp (C_r1 * L ^ 0.9995)`!
  have hbase_pos : 0 < 4 * (r : ℝ) * L ^ (2 * A_s) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hr_le_L : (r : ℝ) ≤ (C_N + 7) * L := by
    have hpow : L ^ (0.999 : ℝ) ≤ L := by
      calc L ^ (0.999 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = L := Real.rpow_one L
    exact hr_bd.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
  have hlog_base : Real.log (4 * (r : ℝ) * L ^ (2 * A_s)) ≤
      (Real.log (4 * (C_N + 7)) + 2000 * (2 * A_s + 1) + 1) * L ^ (0.0005 : ℝ) := by
    have h1 : 4 * (r : ℝ) * L ^ (2 * A_s) ≤ 4 * (C_N + 7) * L ^ (2 * A_s + 1) := by
      rw [Real.rpow_add hL_pos, Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le_L (by norm_num : (0 : ℝ) ≤ 4))
        (Real.rpow_nonneg (le_of_lt hL_pos) (2 * A_s))
      linarith
    have h2 : Real.log (4 * (r : ℝ) * L ^ (2 * A_s)) ≤
        Real.log (4 * (C_N + 7)) + (2 * A_s + 1) * Real.log L := by
      calc Real.log (4 * (r : ℝ) * L ^ (2 * A_s))
          ≤ Real.log (4 * (C_N + 7) * L ^ (2 * A_s + 1)) := Real.log_le_log hbase_pos h1
        _ = Real.log (4 * (C_N + 7)) + Real.log (L ^ (2 * A_s + 1)) :=
            Real.log_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos hL_pos _))
        _ = Real.log (4 * (C_N + 7)) + (2 * A_s + 1) * Real.log L := by rw [Real.log_rpow hL_pos]
    have hL0005 : (1 : ℝ) ≤ L ^ (0.0005 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have hlog4_nn : 0 ≤ Real.log (4 * (C_N + 7)) := Real.log_nonneg (by linarith)
    have h3 : Real.log (4 * (C_N + 7)) ≤ Real.log (4 * (C_N + 7)) * L ^ (0.0005 : ℝ) :=
      le_mul_of_one_le_right hlog4_nn hL0005
    have h4 : (2 * A_s + 1) * Real.log L ≤ (2000 * (2 * A_s + 1)) * L ^ (0.0005 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogL_rpow (by linarith : (0 : ℝ) ≤ 2 * A_s + 1)
      linarith
    linarith [h2, h3, h4, hL0005]
  have hpow_exp : (4 * (r : ℝ) * L ^ (2 * A_s)) ^ r ≤ Real.exp (C_r1 * L ^ (0.9995 : ℝ)) := by
    have heq : (4 * (r : ℝ) * L ^ (2 * A_s)) ^ r =
        Real.exp ((r : ℝ) * Real.log (4 * (r : ℝ) * L ^ (2 * A_s))) := by
      rw [mul_comm (r : ℝ), ← Real.rpow_def_of_pos hbase_pos, Real.rpow_natCast]
    rw [heq]
    apply Real.exp_le_exp.mpr
    have hprod : L ^ (0.999 : ℝ) * L ^ (0.0005 : ℝ) = L ^ (0.9995 : ℝ) := by
      rw [← Real.rpow_add hL_pos]; congr 1; norm_num
    have hlog_nn : 0 ≤ (Real.log (4 * (C_N + 7)) + 2000 * (2 * A_s + 1) + 1) * L ^ (0.0005 : ℝ) := by
      have : 0 ≤ Real.log (4 * (C_N + 7)) := Real.log_nonneg (by linarith)
      positivity
    calc (r : ℝ) * Real.log (4 * (r : ℝ) * L ^ (2 * A_s))
        ≤ ((C_N + 7) * L ^ (0.999 : ℝ)) *
            ((Real.log (4 * (C_N + 7)) + 2000 * (2 * A_s + 1) + 1) * L ^ (0.0005 : ℝ)) := by
          have h1 : (r : ℝ) * Real.log (4 * (r : ℝ) * L ^ (2 * A_s)) ≤
              (r : ℝ) * ((Real.log (4 * (C_N + 7)) + 2000 * (2 * A_s + 1) + 1) * L ^ (0.0005 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_base (Nat.cast_nonneg _)
          exact h1.trans (mul_le_mul_of_nonneg_right hr_bd hlog_nn)
      _ = C_r1 * (L ^ (0.999 : ℝ) * L ^ (0.0005 : ℝ)) := by dsimp only [C_r1]; ring
      _ = C_r1 * L ^ (0.9995 : ℝ) := by rw [hprod]
  -- Bound `2 * P ≤ exp(4 * L ^ 0.002)` and combine with `hpow_exp`!
  have h2P_exp : 2 * P ≤ Real.exp (4 * L ^ (0.002 : ℝ)) := by
    have h4 : (4 : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ)) := by
      have h1 : (1 : ℝ) ≤ L ^ (0.002 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      have h2 : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      exact h2.trans (Real.exp_le_exp.mpr (by linarith))
    calc 2 * P ≤ 4 * Real.exp (2 * L ^ (0.002 : ℝ)) := by linarith
      _ ≤ Real.exp (2 * L ^ (0.002 : ℝ)) * Real.exp (2 * L ^ (0.002 : ℝ)) :=
        mul_le_mul_of_nonneg_right h4 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (4 * L ^ (0.002 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hce_sum : 4 * L ^ (0.002 : ℝ) + C_r1 * L ^ (0.9995 : ℝ) ≤ c_e * L := by
    have h1 : (8 / c_e) * L ^ (0.002 : ℝ) ≤ L := by
      have h := hLce1 L hL_ce1; rwa [Real.rpow_one] at h
    have h2 : (2 * C_r1 / c_e) * L ^ (0.9995 : ℝ) ≤ L := by
      have h := hLce2 L hL_ce2; rwa [Real.rpow_one] at h
    have h1' : 4 * L ^ (0.002 : ℝ) ≤ (c_e / 2) * L := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ c_e / 2)
      have heq : (c_e / 2) * ((8 / c_e) * L ^ (0.002 : ℝ)) = 4 * L ^ (0.002 : ℝ) := by
        field_simp [ne_of_gt hce]; ring
      linarith
    have h2' : C_r1 * L ^ (0.9995 : ℝ) ≤ (c_e / 2) * L := by
      have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ c_e / 2)
      have heq : (c_e / 2) * ((2 * C_r1 / c_e) * L ^ (0.9995 : ℝ)) = C_r1 * L ^ (0.9995 : ℝ) := by
        field_simp [ne_of_gt hce]
      linarith
    linarith
  calc ((re2ExceptionalChars N L k χ P u A_s).card : ℝ)
      ≤ (2 * P) * (4 * (r : ℝ) * L ^ (2 * A_s)) ^ r := hcard
    _ ≤ Real.exp (4 * L ^ (0.002 : ℝ)) * Real.exp (C_r1 * L ^ (0.9995 : ℝ)) :=
        mul_le_mul h2P_exp hpow_exp (pow_nonneg (le_of_lt hbase_pos) _) (le_of_lt (Real.exp_pos _))
    _ = Real.exp (4 * L ^ (0.002 : ℝ) + C_r1 * L ^ (0.9995 : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (c_e * L) := Real.exp_le_exp.mpr hce_sum

end ElementaryHelpers

/-! ## Section 2: Mellin-Dyadic Factorization of `re2SA` -/

section MellinDyadicFactorization

/-- For `a ∈ omega27MarkSet N L`, if `k < exp(L ^ (0.001 + 1/27000))`, then `Nat.Coprime a (k * N)`
and `(ψ * changeLevel χ) a = χ a * ψ a`. -/
private lemma markSet_coprime_and_mul_char {N k : ℕ} [NeZero N] [NeZero k]
    {L : ℝ} (hL1 : 1 ≤ L)
    (hk_band : (k : ℝ) < Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (χ : DirichletCharacter ℂ k) (ψ : DirichletCharacter ℂ (k * N))
    {a : ℕ} (ha : a ∈ omega27MarkSet N L) :
    Nat.Coprime a (k * N) ∧
    χ (a : ZMod k) * ψ (a : ZMod (k * N)) =
      (ψ * DirichletCharacter.changeLevel (Nat.dvd_mul_right k N) χ) (a : ZMod (k * N)) := by
  have hprops := mem_omega27MarkSet_props hL1 hP_disj ha
  have hcopN : Nat.Coprime a N := hprops.2.1
  have hcopk : Nat.Coprime a k := by
    rw [Nat.coprime_comm]
    refine Nat.Coprime.symm (Nat.coprime_of_dvd (fun p hp hpa hpk => ?_))
    -- Every prime factor `p ∣ a` lies in some band `omega27Band N L i`, hence `p > k`!
    unfold omega27MarkSet at ha
    rcases Finset.mem_image.mp ha with ⟨f, hf, rfl⟩
    rcases (Prime.dvd_finset_prod_iff hp.prime _).mp hpa with ⟨i, _, hpf⟩
    have hfi := mem_omega27Band_iff.mp (Fintype.mem_piFinset.mp hf i)
    have hpeq : p = f i := (Nat.prime_dvd_prime_iff_eq hp hfi.1).mp hpf
    have hpk_le : (p : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne k)) hpk
    have hexp_ge : (0.001 : ℝ) + 1 / 27000 ≤ omega27BandExp i := by
      unfold omega27BandExp
      have hi1 : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.1 + 1 by omega)
      linarith
    have hlo : Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)) < (p : ℝ) := by
      rw [hpeq]
      calc Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000))
          ≤ Real.exp (L ^ omega27BandExp i) :=
            Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1 hexp_ge)
        _ < (f i : ℝ) := hfi.2.2.1
    linarith
  have hcop : Nat.Coprime a (k * N) := Nat.Coprime.mul_right hcopk hcopN
  refine ⟨hcop, ?_⟩
  have hcl : DirichletCharacter.changeLevel (Nat.dvd_mul_right k N) χ (a : ZMod (k * N)) =
      χ (a : ZMod k) := by
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd χ (Nat.dvd_mul_right k N)
      (ZMod.unitOfCoprime a hcop)
    simpa only [ZMod.coe_unitOfCoprime, Nat.dvd_mul_right, ZMod.cast_natCast] using h1
  rw [MulChar.mul_apply, hcl, mul_comm]

/-- Exact Mellin-separated integral representation of `re2SA N L Y k ψ χ β_arc t`, splitting the
top band `P_{25}^N` from the lower 25 bands `omega27MarkSet25 N L`. -/
lemma re2_SA_mellin_integral_rep {N k : ℕ} [NeZero N] [NeZero k]
    {L Y β_arc t : ℝ} (hL1 : 1 ≤ L) (hY : 0 < Y)
    (hk_band : (k : ℝ) < Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (χ : DirichletCharacter ℂ k) (ψ : DirichletCharacter ℂ (k * N))
    {G : ℝ → ℂ} (hG_int : Integrable G volume)
    (hG_rep : ∀ y : ℝ, 0 < y →
      ((y * concretePsi0 y : ℝ) : ℂ) * eC (-(((N : ℝ) * β_arc * Y) * y)) =
        ∫ ξ : ℝ, G ξ * ((y : ℂ) ^ (Complex.I * (ξ : ℂ)))) :
    let ψt : DirichletCharacter ℂ (k * N) :=
      ψ * DirichletCharacter.changeLevel (Nat.dvd_mul_right k N) χ
    let A25 : ℝ → ℂ := fun ξ =>
      ∑ a' ∈ omega27MarkSet25 N L,
        ψt (a' : ZMod (k * N)) * ((a' : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) / (a' : ℂ)
    let Ptop : ℝ → ℂ := fun ξ =>
      ∑ p ∈ omega27Band N L ⟨25, by omega⟩,
        ψt (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) / (p : ℂ)
    re2SA N L Y k ψ χ β_arc t =
      ∫ ξ : ℝ, (G ξ * ((Y : ℂ) * ((Y : ℂ) ^ (Complex.I * (ξ : ℂ)))⁻¹)) * (A25 ξ * Ptop ξ) := by
  intro ψt A25 Ptop
  -- Rewrite each summand `a ∈ omega27MarkSet N L` as an integral over `ξ`.
  have hterm : ∀ a ∈ omega27MarkSet N L,
      ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
        eC (-((a : ℝ) * (N : ℝ) * β_arc)) *
        χ (a : ZMod k) * ψ (a : ZMod (k * N)) *
        ((a : ℂ) ^ (Complex.I * (t : ℂ))) =
      ∫ ξ : ℝ, (G ξ * ((Y : ℂ) * ((Y : ℂ) ^ (Complex.I * (ξ : ℂ)))⁻¹)) *
        (ψt (a : ZMod (k * N)) * ((a : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) / (a : ℂ)) := by
    intro a ha
    have ha_ge1 : 1 ≤ a := by linarith [(mem_omega27MarkSet_props hL1 hP_disj ha).2.2.1]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have haC_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hy_pos : 0 < (a : ℝ) / Y := div_pos ha_pos hY
    have hmul_eq : ((N : ℝ) * β_arc * Y) * ((a : ℝ) / Y) = (a : ℝ) * (N : ℝ) * β_arc := by
      field_simp [ne_of_gt hY]
    have hpsi_eq : ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) * eC (-((a : ℝ) * (N : ℝ) * β_arc)) =
        ((Y : ℂ) / (a : ℂ)) * ((((a : ℝ) / Y) * concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
          eC (-(((N : ℝ) * β_arc * Y) * ((a : ℝ) / Y))) := by
      rw [hmul_eq]; push_cast; field_simp [haC_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt hY)]
    have hchar := (markSet_coprime_and_mul_char hL1 hk_band hP_disj χ ψ ha).2
    rw [hpsi_eq, mul_assoc ((Y : ℂ) / (a : ℂ)), hG_rep ((a : ℝ) / Y) hy_pos]
    have hpull : ((Y : ℂ) / (a : ℂ)) * (∫ ξ : ℝ, G ξ * ((((a : ℝ) / Y : ℝ) : ℂ) ^ (Complex.I * (ξ : ℂ)))) *
        χ (a : ZMod k) * ψ (a : ZMod (k * N)) * ((a : ℂ) ^ (Complex.I * (t : ℂ))) =
        (((Y : ℂ) / (a : ℂ)) * (χ (a : ZMod k) * ψ (a : ZMod (k * N))) * ((a : ℂ) ^ (Complex.I * (t : ℂ)))) *
          (∫ ξ : ℝ, G ξ * ((((a : ℝ) / Y : ℝ) : ℂ) ^ (Complex.I * (ξ : ℂ)))) := by ring
    have hcm : (((Y : ℂ) / (a : ℂ)) * ψt (a : ZMod (k * N)) * ((a : ℂ) ^ (Complex.I * (t : ℂ)))) *
        (∫ ξ : ℝ, G ξ * ((((a : ℝ) / Y : ℝ) : ℂ) ^ (Complex.I * (ξ : ℂ)))) =
        ∫ ξ : ℝ, (((Y : ℂ) / (a : ℂ)) * ψt (a : ZMod (k * N)) * ((a : ℂ) ^ (Complex.I * (t : ℂ)))) *
          (G ξ * ((((a : ℝ) / Y : ℝ) : ℂ) ^ (Complex.I * (ξ : ℂ)))) :=
      (MeasureTheory.integral_const_mul (μ := volume) _ _).symm
    rw [hpull, hchar, hcm]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
    dsimp only
    have hdiv := cpow_I_mul_div ha_pos hY ξ
    have hadd := cpow_I_mul_add ha_pos t ξ
    have hYinv : (Y : ℂ) ^ (Complex.I * ((-ξ : ℝ) : ℂ)) = ((Y : ℂ) ^ (Complex.I * (ξ : ℂ)))⁻¹ := by
      rw [Complex.ofReal_neg, mul_neg, Complex.cpow_neg]
    simp only [Complex.ofReal_natCast] at hdiv hadd
    rw [hdiv, hYinv, hadd]
    ring
  -- Integrability of each `a`-term in `ξ`.
  have hint_a : ∀ a ∈ omega27MarkSet N L,
      Integrable (fun ξ : ℝ =>
        (G ξ * ((Y : ℂ) * ((Y : ℂ) ^ (Complex.I * (ξ : ℂ)))⁻¹)) *
          (ψt (a : ZMod (k * N)) * ((a : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) / (a : ℂ))) volume := by
    intro a ha
    have ha_pos : (0 : ℝ) < (a : ℝ) :=
      Nat.cast_pos.mpr (by linarith [(mem_omega27MarkSet_props hL1 hP_disj ha).2.2.1])
    have hY_cont : Continuous (fun ξ : ℝ => (Y : ℂ) ^ (Complex.I * (ξ : ℂ))) := by
      have heq : (fun ξ : ℝ => (Y : ℂ) ^ (Complex.I * (ξ : ℂ))) =
          fun ξ : ℝ => Complex.exp (((ξ * Real.log Y : ℝ) : ℂ) * Complex.I) :=
        funext (fun ξ => cpow_I_mul_of_pos hY ξ)
      rw [heq]; fun_prop
    have ha_cont : Continuous (fun ξ : ℝ => (a : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) := by
      have heq : (fun ξ : ℝ => (a : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) =
          fun ξ : ℝ => Complex.exp ((((t + ξ) * Real.log (a : ℝ) : ℝ) : ℂ) * Complex.I) :=
        funext (fun ξ => by simpa only [Complex.ofReal_natCast] using cpow_I_mul_of_pos ha_pos (t + ξ))
      rw [heq]; fun_prop
    have hY_ne : ∀ ξ : ℝ, (Y : ℂ) ^ (Complex.I * (ξ : ℂ)) ≠ 0 := fun ξ => by
      intro h0
      have h1 := norm_cpow_I_mul_of_pos hY ξ
      rw [h0, norm_zero] at h1; norm_num at h1
    have hmeas : AEStronglyMeasurable (fun ξ : ℝ =>
        (G ξ * ((Y : ℂ) * ((Y : ℂ) ^ (Complex.I * (ξ : ℂ)))⁻¹)) *
          (ψt (a : ZMod (k * N)) * ((a : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) / (a : ℂ))) volume :=
      (hG_int.aestronglyMeasurable.mul (continuous_const.mul (hY_cont.inv₀ hY_ne)).aestronglyMeasurable).mul
        ((continuous_const.mul ha_cont).div_const _).aestronglyMeasurable
    refine (hG_int.norm.const_mul (Y / (a : ℝ))).mono' hmeas (Filter.Eventually.of_forall (fun ξ => ?_))
    rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hY), norm_cpow_I_mul_of_pos hY ξ, inv_one, mul_one,
        norm_mul, norm_cpow_I_mul_nat (by linarith [(mem_omega27MarkSet_props hL1 hP_disj ha).2.2.1]) (t + ξ),
        mul_one, Complex.norm_natCast]
    have hle1 : ‖ψt (a : ZMod (k * N))‖ ≤ 1 := ψt.norm_le_one _
    calc (‖G ξ‖ * Y) * (‖ψt (a : ZMod (k * N))‖ / (a : ℝ))
        ≤ (‖G ξ‖ * Y) * (1 / (a : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle1 (le_of_lt ha_pos)) (by positivity)
      _ = (Y / (a : ℝ)) * ‖G ξ‖ := by ring
  -- Swap `∑ a` and `∫ ξ`, then factor `omega27MarkSet N L` via `sum_omega27MarkSet_split`.
  unfold re2SA
  rw [Finset.sum_congr rfl hterm, ← MeasureTheory.integral_finset_sum _ hint_a]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  rw [sum_omega27MarkSet_split hP_disj]
  dsimp only [A25, Ptop]
  rw [mul_comm (∑ a' ∈ omega27MarkSet25 N L, _), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun a' ha' => ?_))
  have hp_pos : 0 < p := (mem_omega27Band_iff.mp hp).1.pos
  have ha'_pos : 0 < a' := by
    unfold omega27MarkSet25 at ha'
    rcases Finset.mem_image.mp ha' with ⟨q, hq, rfl⟩
    exact Finset.prod_pos (fun i _ => (mem_omega27Band_iff.mp (Fintype.mem_piFinset.mp hq i)).1.pos)
  rw [Nat.cast_mul, map_mul, cpow_I_mul_natCast_mul hp_pos ha'_pos (t + ξ), Nat.cast_mul]
  ring

/-- Mellin-dyadic `L²` bound on `re2SA`: for every `ψ : DirichletCharacter ℂ (k * N)`:
`‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 ≤ Y ^ 2 * (∫ ‖G‖) * J_P * ∫ ξ, ‖G ξ‖ * ∑_{j < J_P} ‖P_s(ψ * χlift, P_j, t + ξ)‖ ^ 2`. -/
lemma re2_SA_mellin_dyadic_sq_le {N k : ℕ} [NeZero N] [NeZero k]
    {L Y β_arc t : ℝ} (hL1 : 1 ≤ L) (hY : 0 < Y)
    (hk_band : (k : ℝ) < Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_lt1 : ∀ i : Fin 26, omega27BandMass N L i < 1)
    (χ : DirichletCharacter ℂ k) (ψ : DirichletCharacter ℂ (k * N))
    {G : ℝ → ℂ} (hG_int : Integrable G volume)
    (hG_rep : ∀ y : ℝ, 0 < y →
      ((y * concretePsi0 y : ℝ) : ℂ) * eC (-(((N : ℝ) * β_arc * Y) * y)) =
        ∫ ξ : ℝ, G ξ * ((y : ℂ) ^ (Complex.I * (ξ : ℂ)))) :
    let ψt : DirichletCharacter ℂ (k * N) :=
      ψ * DirichletCharacter.changeLevel (Nat.dvd_mul_right k N) χ
    ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 ≤
      Y ^ 2 * (∫ ξ : ℝ, ‖G ξ‖) * (topBandDyadCount L : ℝ) *
        ∫ ξ : ℝ, ‖G ξ‖ *
          ∑ j ∈ Finset.range (topBandDyadCount L),
            ‖re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ)‖ ^ 2 := by
  intro ψt
  let A25 : ℝ → ℂ := fun ξ =>
    ∑ a' ∈ omega27MarkSet25 N L,
      ψt (a' : ZMod (k * N)) * ((a' : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) / (a' : ℂ)
  let Ptop : ℝ → ℂ := fun ξ =>
    ∑ p ∈ omega27Band N L ⟨25, by omega⟩,
      ψt (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) / (p : ℂ)
  let g : ℝ → ℂ := fun ξ => G ξ * ((Y : ℂ) * ((Y : ℂ) ^ (Complex.I * (ξ : ℂ)))⁻¹)
  let Φ : ℝ → ℂ := fun ξ => A25 ξ * Ptop ξ
  have hrep := re2_SA_mellin_integral_rep (t := t) hL1 hY hk_band hP_disj χ ψ hG_int hG_rep
  -- Norm of `g ξ` is `‖G ξ‖ * Y`, and `g` is integrable.
  have hg_norm : ∀ ξ : ℝ, ‖g ξ‖ = ‖G ξ‖ * Y := fun ξ => by
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hY),
        norm_cpow_I_mul_of_pos hY ξ, inv_one, mul_one]
  have hg_int : Integrable g volume := by
    have hY_cont : Continuous (fun ξ : ℝ => (Y : ℂ) ^ (Complex.I * (ξ : ℂ))) := by
      have heq : (fun ξ : ℝ => (Y : ℂ) ^ (Complex.I * (ξ : ℂ))) =
          fun ξ : ℝ => Complex.exp (((ξ * Real.log Y : ℝ) : ℂ) * Complex.I) :=
        funext (fun ξ => cpow_I_mul_of_pos hY ξ)
      rw [heq]; fun_prop
    have hY_ne : ∀ ξ : ℝ, (Y : ℂ) ^ (Complex.I * (ξ : ℂ)) ≠ 0 := fun ξ => by
      intro h0; have h1 := norm_cpow_I_mul_of_pos hY ξ; rw [h0, norm_zero] at h1; norm_num at h1
    refine (hG_int.norm.mul_const Y).mono'
      (hG_int.aestronglyMeasurable.mul (continuous_const.mul (hY_cont.inv₀ hY_ne)).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun ξ => by rw [hg_norm ξ]))
  -- `A25` and `Ptop` are continuous and bounded by `1`.
  have hA25_bd : ∀ ξ : ℝ, ‖A25 ξ‖ ≤ 1 := fun ξ => by
    dsimp only [A25]
    have h1 : ‖∑ a' ∈ omega27MarkSet25 N L,
          ψt (a' : ZMod (k * N)) * ((a' : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) / (a' : ℂ)‖ ≤
        ∑ a' ∈ omega27MarkSet25 N L, (a' : ℝ)⁻¹ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a' ha' => ?_))
      have ha'_pos : 0 < a' := by
        unfold omega27MarkSet25 at ha'
        rcases Finset.mem_image.mp ha' with ⟨q, hq, rfl⟩
        exact Finset.prod_pos (fun i _ => (mem_omega27Band_iff.mp (Fintype.mem_piFinset.mp hq i)).1.pos)
      rw [norm_div, norm_mul, norm_cpow_I_mul_nat ha'_pos (t + ξ), mul_one, Complex.norm_natCast]
      calc ‖ψt (a' : ZMod (k * N))‖ / (a' : ℝ)
          ≤ 1 / (a' : ℝ) := div_le_div_of_nonneg_right (ψt.norm_le_one _) (Nat.cast_nonneg _)
        _ = (a' : ℝ)⁻¹ := one_div _
    exact h1.trans (sum_inv_omega27MarkSet25_le_one hP_disj hV_lt1)
  have hPtop_bd : ∀ ξ : ℝ, ‖Ptop ξ‖ ≤ 1 := fun ξ => by
    dsimp only [Ptop]
    have h1 : ‖∑ p ∈ omega27Band N L ⟨25, by omega⟩,
          ψt (p : ZMod (k * N)) * ((p : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) / (p : ℂ)‖ ≤
        omega27BandMass N L ⟨25, by omega⟩ := by
      unfold omega27BandMass
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
      have hp_pos : 0 < p := (mem_omega27Band_iff.mp hp).1.pos
      rw [norm_div, norm_mul, norm_cpow_I_mul_nat hp_pos (t + ξ), mul_one, Complex.norm_natCast]
      calc ‖ψt (p : ZMod (k * N))‖ / (p : ℝ)
          ≤ 1 / (p : ℝ) := div_le_div_of_nonneg_right (ψt.norm_le_one _) (Nat.cast_nonneg _)
        _ = (p : ℝ)⁻¹ := one_div _
    exact h1.trans (le_of_lt (hV_lt1 ⟨25, by omega⟩))
  have hΦ_cont : Continuous Φ := by
    have hpow_c : ∀ m : ℕ, 0 < m → Continuous (fun ξ : ℝ => (m : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) :=
      fun m hm => by
        have heq : (fun ξ : ℝ => (m : ℂ) ^ (Complex.I * ((t + ξ : ℝ) : ℂ))) =
            fun ξ : ℝ => Complex.exp ((((t + ξ) * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) :=
          funext (fun ξ => by simpa only [Complex.ofReal_natCast] using cpow_I_mul_of_pos (Nat.cast_pos.mpr hm) (t + ξ))
        rw [heq]; fun_prop
    have hc1 : Continuous A25 := by
      dsimp only [A25]
      refine continuous_finset_sum _ (fun a' ha' => ?_)
      have ha'_pos : 0 < a' := by
        unfold omega27MarkSet25 at ha'
        rcases Finset.mem_image.mp ha' with ⟨q, hq, rfl⟩
        exact Finset.prod_pos (fun i _ => (mem_omega27Band_iff.mp (Fintype.mem_piFinset.mp hq i)).1.pos)
      exact (continuous_const.mul (hpow_c a' ha'_pos)).div_const _
    have hc2 : Continuous Ptop := by
      dsimp only [Ptop]
      refine continuous_finset_sum _ (fun p hp => ?_)
      exact (continuous_const.mul (hpow_c p (mem_omega27Band_iff.mp hp).1.pos)).div_const _
    exact hc1.mul hc2
  have hΦ_bd : ∀ ξ : ℝ, ‖Φ ξ‖ ≤ 1 := fun ξ => by
    dsimp only [Φ]; rw [norm_mul]
    exact mul_le_one₀ (hA25_bd ξ) (norm_nonneg _) (hPtop_bd ξ)
  -- Apply `re2_weighted_cs` on `Set.univ`!
  have hcs := re2_weighted_cs MeasurableSet.univ hg_int hΦ_cont zero_le_one hΦ_bd
  simp only [MeasureTheory.setIntegral_univ] at hcs
  -- Pointwise dyadic CS on `‖Φ ξ‖ ^ 2 ≤ ‖Ptop ξ‖ ^ 2 ≤ J_P * ∑_j ‖P_s(j, t + ξ)‖ ^ 2`.
  have hΦ_dyad : ∀ ξ : ℝ,
      ‖Φ ξ‖ ^ 2 ≤ (topBandDyadCount L : ℝ) *
        ∑ j ∈ Finset.range (topBandDyadCount L),
          ‖re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ)‖ ^ 2 := fun ξ => by
    have h1 : ‖Φ ξ‖ ≤ ‖Ptop ξ‖ := by
      dsimp only [Φ]; rw [norm_mul]
      calc ‖A25 ξ‖ * ‖Ptop ξ‖ ≤ 1 * ‖Ptop ξ‖ := mul_le_mul_of_nonneg_right (hA25_bd ξ) (norm_nonneg _)
        _ = ‖Ptop ξ‖ := one_mul _
    have hPeq : Ptop ξ = ∑ j ∈ Finset.range (topBandDyadCount L),
        re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ) := by
      dsimp only [Ptop]
      exact sum_topBand_eq_dyadic_sum N L hL1 _
    have h2 : ‖Ptop ξ‖ ≤ ∑ j ∈ Finset.range (topBandDyadCount L),
        ‖re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ)‖ := by
      rw [hPeq]; exact norm_sum_le _ _
    have hsq := sq_le_sq' (by linarith [norm_nonneg (Φ ξ)]) (h1.trans h2)
    have hfcs := re2_sq_sum_le_card_mul_sum_sq (Finset.range (topBandDyadCount L))
      (fun j => ‖re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ)‖)
    rw [Finset.card_range] at hfcs
    exact hsq.trans hfcs
  -- Integrate the pointwise inequality against `‖g ξ‖ = ‖G ξ‖ * Y`!
  have hint_lhs : Integrable (fun ξ : ℝ => ‖g ξ‖ * ‖Φ ξ‖ ^ 2) volume :=
    (hG_int.norm.mul_const Y).mono'
      (hg_int.norm.aestronglyMeasurable.mul (hΦ_cont.norm.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun ξ => by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _)), hg_norm ξ]
        have hsq1 : ‖Φ ξ‖ ^ 2 ≤ 1 := by
          have := sq_le_sq' (by linarith [norm_nonneg (Φ ξ)]) (hΦ_bd ξ); simpa using this
        calc (‖G ξ‖ * Y) * ‖Φ ξ‖ ^ 2 ≤ (‖G ξ‖ * Y) * 1 := mul_le_mul_of_nonneg_left hsq1 (by positivity)
          _ = ‖G ξ‖ * Y := mul_one _))
  have hint_rhs : Integrable (fun ξ : ℝ => ‖G ξ‖ *
      ∑ j ∈ Finset.range (topBandDyadCount L),
        ‖re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ)‖ ^ 2) volume := by
    have hcont_s : Continuous (fun ξ : ℝ =>
        ∑ j ∈ Finset.range (topBandDyadCount L),
          ‖re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ)‖ ^ 2) :=
      continuous_finset_sum _ (fun j _ =>
        ((continuous_re2DyadicPrimeSum N (k * N) L (topBandDyadP L j) ψt).comp
          (continuous_const.add continuous_id)).norm.pow 2)
    refine (hG_int.norm.mul_const (topBandDyadCount L : ℝ)).mono'
      (hG_int.norm.aestronglyMeasurable.mul hcont_s.aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun ξ => ?_))
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (topBandDyadCount L),
        ‖re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ)‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hsum_nn)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc (∑ j ∈ Finset.range (topBandDyadCount L),
            ‖re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ)‖ ^ 2)
        ≤ ∑ _j ∈ Finset.range (topBandDyadCount L), (1 : ℝ) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hle := re2DyadicPrimeSum_norm_le_one (q := k * N) (P := topBandDyadP L j)
            (u := t + ξ) (hV_lt1 ⟨25, by omega⟩) ψt
          have := sq_le_sq' (by linarith [norm_nonneg (re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ))]) hle
          simpa using this
      _ = (topBandDyadCount L : ℝ) := by simp
  have hint_mono :
      (∫ ξ : ℝ, ‖g ξ‖ * ‖Φ ξ‖ ^ 2) ≤
        (Y * (topBandDyadCount L : ℝ)) *
          ∫ ξ : ℝ, ‖G ξ‖ *
            ∑ j ∈ Finset.range (topBandDyadCount L),
              ‖re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ)‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono hint_lhs (hint_rhs.const_mul (Y * (topBandDyadCount L : ℝ))) (fun ξ => ?_)
    rw [hg_norm ξ]
    have h := mul_le_mul_of_nonneg_left (hΦ_dyad ξ) (mul_nonneg (norm_nonneg (G ξ)) (le_of_lt hY))
    linarith
  have hg_int_eq : (∫ ξ : ℝ, ‖g ξ‖) = (∫ ξ : ℝ, ‖G ξ‖) * Y := by
    simp_rw [hg_norm]; exact MeasureTheory.integral_mul_const Y (fun ξ => ‖G ξ‖)
  rw [hrep]
  calc ‖∫ ξ : ℝ, g ξ * Φ ξ‖ ^ 2
      ≤ (∫ ξ : ℝ, ‖g ξ‖) * (∫ ξ : ℝ, ‖g ξ‖ * ‖Φ ξ‖ ^ 2) := hcs
    _ ≤ ((∫ ξ : ℝ, ‖G ξ‖) * Y) *
        ((Y * (topBandDyadCount L : ℝ)) *
          ∫ ξ : ℝ, ‖G ξ‖ *
            ∑ j ∈ Finset.range (topBandDyadCount L),
              ‖re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ)‖ ^ 2) := by
          rw [hg_int_eq]
          exact mul_le_mul_of_nonneg_left hint_mono (mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (le_of_lt hY))
    _ = Y ^ 2 * (∫ ξ : ℝ, ‖G ξ‖) * (topBandDyadCount L : ℝ) *
          ∫ ξ : ℝ, ‖G ξ‖ *
            ∑ j ∈ Finset.range (topBandDyadCount L),
              ‖re2DyadicPrimeSum N L (k * N) ψt (topBandDyadP L j) (t + ξ)‖ ^ 2 := by ring

end MellinDyadicFactorization

/-! ## Section 3: Principal (`ψ = 1`) and Nonprincipal (`ψ ≠ 1`) Character-Sum Bounds -/

section CharacterSumBounds

/-- Principal-character (`ψ = 1`) contribution to the major-arc Parseval supremum `S_sup`,
combining `re2SA_norm_sq_le`, `re2Sseq_norm_le`, `nat_div_totient_le_two_log_add_one`, and
`re2_lemma22_principal`. -/
lemma re2_principal_term_bound (hPNT : MobiusPNTBound)
    (C_N C_X B_Mel D_T B_S : ℝ)
    (hCN : 1 ≤ C_N) (hCX : 1 ≤ C_X) (hBMel : 0 ≤ B_Mel) (hDT : 1 ≤ D_T) (hBS : 0 < B_S) :
    ∃ (C_P L₀ : ℝ), 0 ≤ C_P ∧ 2 ≤ L₀ ∧
      ∀ {N k : ℕ} [NeZero N] [NeZero k], 2 ≤ N → 1 ≤ k →
        ∀ {M N₂ Y x L B_β β_arc t : ℝ},
          L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
          0 < Y → 0 ≤ B_β →
          x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
          M * N₂ ≤ C_X * (N : ℝ) → (k : ℝ) ≤ L ^ (7 : ℝ) → |t| ≤ L ^ D_T →
          Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)) →
          ∀ {α β : ℕ → ℂ},
            InMobiusCoeffClass N M (omega27Z L) B_Mel L α →
            InCoeffClass N N₂ (omega27Z L) B_β β →
            ∀ (χ : DirichletCharacter ℂ k),
              (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
                (‖re2SA N L Y k 1 χ β_arc t‖ ^ 2 *
                  ‖re2Sseq M α (k * N) 1 t‖ ^ 2 *
                  ‖re2Sseq N₂ β (k * N) 1 t‖ ^ 2) ≤
                C_P * B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) := by
  let A' : ℝ := (B_S + 1) / 2
  have hA' : 0 < A' := by dsimp only [A']; linarith
  obtain ⟨C_pr, L_pr, hCpr_1, hLpr_2, hPr⟩ :=
    re2_lemma22_principal hPNT C_N C_X B_Mel D_T A' hCN hCX hBMel hDT hA'
  let C_P : ℝ := 64 * (2 * C_N + 16) * C_X * C_pr ^ 2
  let L₀ : ℝ := max L_pr 200
  refine ⟨C_P, L₀, by positivity, by linarith [le_max_right L_pr 200], ?_⟩
  intro N k _ _ hN2 hk1 M N₂ Y x L B_β β_arc t hL hx_exp hlogN hY hBβ hMx hN₂x hX_le hkL ht hP_disj α β hα hβ χ
  have hL200 : 200 ≤ L := (le_max_right L_pr 200).trans hL
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hx_pow : Real.exp (L / 5) ≤ x ^ ((1 : ℝ) / 5) := by
    have h1 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos L)) hx_exp (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.exp_mul] at h1; simpa [div_eq_mul_inv] using h1
  have h8 : (8 : ℝ) ≤ Real.exp (L / 5) := by
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (L / 5) := Real.exp_le_exp.mpr (by linarith)
  have hM4 : 4 ≤ M := by linarith
  have hN₂4 : 4 ≤ N₂ := by linarith
  have hM_leN : M ≤ C_X * (N : ℝ) := by
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * N₂ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ C_X * (N : ℝ) := hX_le
  -- Bound each of the four factors.
  have hSA := re2SA_norm_sq_le (k := k) hL1 hY hP_disj χ 1 β_arc t
  have hSα_lin := hPr hN2 hk1 ((le_max_left L_pr 200).trans hL) hx_exp hlogN hMx hM_leN hkL ht hα
  have hSα : ‖re2Sseq M α (k * N) 1 t‖ ^ 2 ≤ (C_pr * M * L ^ (-A')) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (re2Sseq M α (k * N) 1 t)]) hSα_lin
  have hSβ_lin := re2Sseq_norm_le (M := N₂) (by linarith) hBβ hβ.2 (1 : DirichletCharacter ℂ (k * N)) t
  have hSβ : ‖re2Sseq N₂ β (k * N) 1 t‖ ^ 2 ≤ (2 * N₂ * B_β) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (re2Sseq N₂ β (k * N) 1 t)]) hSβ_lin
  have htot : ((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ) ≤ (2 * C_N + 16) * L := by
    have h1 := nat_div_totient_le_two_log_add_one (q := k * N) (Nat.mul_pos (by omega) (by omega))
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogk : Real.log (k : ℝ) ≤ 7 * L := by
      have h2 := Real.log_le_log hk_pos hkL
      rw [Real.log_rpow hL_pos] at h2
      have h3 : Real.log L ≤ L := le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith)
      linarith
    have hlogkN : Real.log ((k * N : ℕ) : ℝ) = Real.log (k : ℝ) + Real.log (N : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (ne_of_gt hk_pos) (ne_of_gt hN_pos)]
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMN_N : (M * N₂) / (N : ℝ) ≤ C_X := (div_le_iff₀ hN_pos).mpr hX_le
  have hLpow : (L ^ (-A')) ^ 2 * L = L ^ (-B_S) := by
    rw [← Real.rpow_natCast (L ^ (-A')) 2, ← Real.rpow_mul (le_of_lt hL_pos)]
    conv_lhs => arg 2; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL_pos]
    congr 1; dsimp only [A']; push_cast; ring
  have hprod_le :
      ‖re2SA N L Y k 1 χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) 1 t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) 1 t‖ ^ 2 ≤
      (16 * Y ^ 2) * (C_pr * M * L ^ (-A')) ^ 2 * (2 * N₂ * B_β) ^ 2 :=
    mul_le_mul (mul_le_mul hSA hSα (sq_nonneg _) (by positivity)) hSβ (sq_nonneg _) (by positivity)
  have hstep1 := mul_le_mul (mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 1 / ((N : ℝ) * Y)))
    hprod_le (by positivity) (by positivity)
  have halg : (1 / ((N : ℝ) * Y)) * ((2 * C_N + 16) * L) *
      ((16 * Y ^ 2) * (C_pr * M * L ^ (-A')) ^ 2 * (2 * N₂ * B_β) ^ 2) =
      (64 * (2 * C_N + 16) * C_pr ^ 2) * ((M * N₂) / (N : ℝ)) *
        B_β ^ 2 * (M * N₂) * Y * ((L ^ (-A')) ^ 2 * L) := by
    field_simp [ne_of_gt hN_pos, ne_of_gt hY]; ring
  rw [halg, hLpow] at hstep1
  calc (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        (‖re2SA N L Y k 1 χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) 1 t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) 1 t‖ ^ 2)
      ≤ (64 * (2 * C_N + 16) * C_pr ^ 2) * ((M * N₂) / (N : ℝ)) *
          B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) := hstep1
    _ ≤ (64 * (2 * C_N + 16) * C_pr ^ 2) * C_X *
          B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) := by
        have hnn : 0 ≤ B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hMN_N (by positivity : (0 : ℝ) ≤ 64 * (2 * C_N + 16) * C_pr ^ 2)
        have h2 := mul_le_mul_of_nonneg_right h1 hnn
        linarith
    _ = C_P * B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) := by dsimp only [C_P]; ring

/-- Pointwise `(ξ, j)` bound on the nonprincipal sum `∑_{ψ ≠ 1} ‖P_s(ψ * χlift, P_j, t + ξ)‖ ^ 2 * ‖S_α ψ‖ ^ 2 * ‖S_β ψ‖ ^ 2`,
splitting into Region 1 (`re2_lemma23_orthogonality_Salpha_Sbeta`) and Region 2 (`re2_lemma23_region2_count`
+ `re2_lemma24_perron`). Completely independent of `ξ` and `j`! -/
private lemma re2_nonprincipal_pointwise_bound {N k : ℕ} [NeZero N] [NeZero k]
    {M N₂ L B_β C_X A_s C_per σ E_card : ℝ}
    (hM : 1 ≤ M) (hN₂ : 1 ≤ N₂) (hL : 2 ≤ L) (hBβ : 0 ≤ B_β)
    (hCX : 1 ≤ C_X) (hX_le : M * N₂ ≤ C_X * (N : ℝ)) (hkZ : (k : ℝ) ≤ omega27Z L)
    (hCper : 0 ≤ C_per) (_hE_nn : 0 ≤ E_card)
    (hV_lt1 : omega27BandMass N L ⟨25, by omega⟩ < 1)
    {α β : ℕ → ℂ}
    (hα : InCoeffClass N M (omega27Z L) 1 α)
    (hβ : InCoeffClass N N₂ (omega27Z L) B_β β)
    (χ : DirichletCharacter ℂ k) (P u t : ℝ)
    (hCard : ((re2ExceptionalChars N L k χ P u A_s).card : ℝ) ≤ E_card)
    (hPer : ∀ ψ : DirichletCharacter ℂ (k * N), ψ ≠ 1 →
      ‖re2Sseq M α (k * N) ψ t‖ ≤ C_per * M ^ σ * L) :
    let χlift : DirichletCharacter ℂ (k * N) :=
      DirichletCharacter.changeLevel (Nat.dvd_mul_right k N) χ
    (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (k * N))).filter (· ≠ 1),
      ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ 2 *
        (‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) ≤
      L ^ (-(2 * A_s)) * ((4 * C_X + 1) * 16 * 128 * ((k * N).totient : ℝ) *
        B_β ^ 2 * (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3) +
      E_card * ((C_per * M ^ σ * L) ^ 2 * (2 * N₂ * B_β) ^ 2) := by
  intro χlift
  let S_np := (Finset.univ : Finset (DirichletCharacter ℂ (k * N))).filter (· ≠ 1)
  let E := re2ExceptionalChars N L k χ P u A_s
  let S1 := S_np.filter (fun ψ => ψ ∉ E)
  let S2 := S_np.filter (fun ψ => ψ ∈ E)
  have hsplit :
      (∑ ψ ∈ S_np,
        ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ 2 *
          (‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) =
      (∑ ψ ∈ S2,
        ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ 2 *
          (‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) +
      (∑ ψ ∈ S1,
        ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ 2 *
          (‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) :=
    (Finset.sum_filter_add_sum_filter_not S_np (fun ψ => ψ ∈ E) _).symm
  -- Region 1 (`ψ ∉ E`): `‖P_s‖ ≤ L^(-A_s)`, then `re2_lemma23_orthogonality_Salpha_Sbeta`.
  have hR1 :
      (∑ ψ ∈ S1,
        ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ 2 *
          (‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) ≤
      L ^ (-(2 * A_s)) * ((4 * C_X + 1) * 16 * 128 * ((k * N).totient : ℝ) *
        B_β ^ 2 * (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3) := by
    have hLsq : (L ^ (-A_s)) ^ 2 = L ^ (-(2 * A_s)) := by
      rw [← Real.rpow_natCast (L ^ (-A_s)) 2, ← Real.rpow_mul (by linarith)]
      congr 1; ring
    have h1 :
        (∑ ψ ∈ S1,
          ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ 2 *
            (‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) ≤
        ∑ ψ ∈ S1,
          L ^ (-(2 * A_s)) * ‖re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t‖ ^ 2 := by
      refine Finset.sum_le_sum (fun ψ hψ => ?_)
      have hnotE : ψ ∉ E := (Finset.mem_filter.mp hψ).2
      have hle : ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ≤ L ^ (-A_s) := by
        by_contra hgt; push Not at hgt
        exact hnotE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      have hsq : ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ 2 ≤ L ^ (-(2 * A_s)) := by
        rw [← hLsq]
        exact sq_le_sq' (by linarith [norm_nonneg (re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u)]) hle
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    have h2 :
        (∑ ψ ∈ S1, L ^ (-(2 * A_s)) * ‖re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤
        L ^ (-(2 * A_s)) * ∑ ψ : DirichletCharacter ℂ (k * N),
          ‖re2Sseq M α (k * N) ψ t * re2Sseq N₂ β (k * N) ψ t‖ ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _))
        (Real.rpow_nonneg (by linarith) _)
    have horth := re2_lemma23_orthogonality_Salpha_Sbeta hM hN₂ zero_le_one hBβ hCX hX_le hkZ hα hβ t
    simp only [one_pow, mul_one] at horth
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left horth (Real.rpow_nonneg (by linarith) _)))
  -- Region 2 (`ψ ∈ E` and `ψ ≠ 1`): `‖P_s‖ ≤ 1`, Perron bound on `S_α`, trivial bound on `S_β`.
  have hR2 :
      (∑ ψ ∈ S2,
        ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ 2 *
          (‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) ≤
      E_card * ((C_per * M ^ σ * L) ^ 2 * (2 * N₂ * B_β) ^ 2) := by
    have h1 :
        (∑ ψ ∈ S2,
          ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ 2 *
            (‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)) ≤
        ∑ _ψ ∈ S2, ((C_per * M ^ σ * L) ^ 2 * (2 * N₂ * B_β) ^ 2) := by
      refine Finset.sum_le_sum (fun ψ hψ => ?_)
      have hne1 : ψ ≠ 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hψ).1).2
      have hP1 : ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ 2 ≤ 1 := by
        have hle := re2DyadicPrimeSum_norm_le_one (q := k * N) (P := P) (u := u) hV_lt1 (ψ * χlift)
        have := sq_le_sq' (by linarith [norm_nonneg (re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u)]) hle
        simpa using this
      have hα_sq : ‖re2Sseq M α (k * N) ψ t‖ ^ 2 ≤ (C_per * M ^ σ * L) ^ 2 := by
        have hnn_rhs : 0 ≤ C_per * M ^ σ * L := by positivity
        exact sq_le_sq' (by linarith [norm_nonneg (re2Sseq M α (k * N) ψ t)]) (hPer ψ hne1)
      have hβ_sq : ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2 ≤ (2 * N₂ * B_β) ^ 2 := by
        have hnn_rhs : 0 ≤ 2 * N₂ * B_β := by positivity
        exact sq_le_sq' (by linarith [norm_nonneg (re2Sseq N₂ β (k * N) ψ t)])
          (re2Sseq_norm_le (M := N₂) (by linarith) hBβ hβ.2 ψ t)
      calc ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) P u‖ ^ 2 *
              (‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)
          ≤ 1 * ((C_per * M ^ σ * L) ^ 2 * (2 * N₂ * B_β) ^ 2) :=
            mul_le_mul hP1 (mul_le_mul hα_sq hβ_sq (sq_nonneg _) (sq_nonneg _)) (by positivity) zero_le_one
        _ = (C_per * M ^ σ * L) ^ 2 * (2 * N₂ * B_β) ^ 2 := one_mul _
    have hcard_le : (S2.card : ℝ) ≤ E_card := by
      have hsub : S2 ⊆ E := fun ψ hψ => (Finset.mem_filter.mp hψ).2
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hCard
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
  rw [hsplit]
  linarith

/-- Helper algebra for Piece 1 (Region 1 exact cancellation of `φ(k * N)` and `N`) inside
`re2_nonprincipal_sum_bound`. -/
private lemma re2_nonprincipal_piece1 {N k : ℕ} (hN2 : 2 ≤ N) (hk1 : 1 ≤ k)
    {M N₂ Y L B_β C_N C_X C_psi0 B_S : ℝ}
    (_hCN : 1 ≤ C_N) (hCX : 1 ≤ C_X) (hCpsi0 : 1 ≤ C_psi0)
    (hL200 : 200 ≤ L) (hY : 0 < Y) (_hBβ : 0 ≤ B_β)
    (hM1 : 1 ≤ M) (hN₂1 : 1 ≤ N₂) (hlogN : Real.log (N : ℝ) ≤ C_N * L)
    (hlogCX : Real.log (4 * C_X + 2) ≤ L) (hkL : (k : ℝ) ≤ L ^ (7 : ℝ))
    (hX_le : M * N₂ ≤ C_X * (N : ℝ)) :
    let A_s : ℝ := (B_S + 40) / 2
    (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
      (Y ^ 2 * (1296 * C_psi0 ^ 2 * L ^ (30 : ℝ)) *
        (L ^ (-(2 * A_s)) * ((4 * C_X + 1) * 16 * 128 * ((k * N).totient : ℝ) *
          B_β ^ 2 * (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3))) ≤
    (1296 * C_psi0 ^ 2 * ((4 * C_X + 1) * 16 * 128 * (C_N + 1) ^ 3)) *
      B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) := by
  intro A_s
  have hL_pos : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hphi_pos : (0 : ℝ) < ((k * N).totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.mul_pos (by omega) (by omega)))
  have hlog_nn : 0 ≤ Real.log (4 * (M * N₂) + 2) :=
    Real.log_nonneg (by have : 1 ≤ M * N₂ := one_le_mul_of_one_le_of_one_le hM1 hN₂1; linarith)
  have hlog4 : Real.log (4 * (M * N₂) + 2) ≤ (C_N + 1) * L := by
    have h1 : 4 * (M * N₂) + 2 ≤ (4 * C_X + 2) * (N : ℝ) := by
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      linarith [hX_le, hN_ge1]
    calc Real.log (4 * (M * N₂) + 2)
        ≤ Real.log ((4 * C_X + 2) * (N : ℝ)) := Real.log_le_log (by positivity) h1
      _ = Real.log (4 * C_X + 2) + Real.log (N : ℝ) := Real.log_mul (by positivity) (ne_of_gt hN_pos)
      _ ≤ (C_N + 1) * L := by linarith
  have hlog3 : (Real.log (4 * (M * N₂) + 2)) ^ 3 ≤ (C_N + 1) ^ 3 * L ^ (3 : ℝ) := by
    have h1 := pow_le_pow_left₀ hlog_nn hlog4 3
    rw [mul_pow, ← Real.rpow_natCast L 3] at h1
    simpa using h1
  have hcancel :
      (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        (Y ^ 2 * (1296 * C_psi0 ^ 2 * L ^ (30 : ℝ)) *
          (L ^ (-(2 * A_s)) * ((4 * C_X + 1) * 16 * 128 * ((k * N).totient : ℝ) *
            B_β ^ 2 * (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3))) =
      (1296 * C_psi0 ^ 2 * ((4 * C_X + 1) * 16 * 128)) * B_β ^ 2 * (M * N₂) * Y *
        ((k : ℝ) * (Real.log (4 * (M * N₂) + 2)) ^ 3 * L ^ (30 : ℝ) * L ^ (-(2 * A_s))) := by
    push_cast; field_simp [ne_of_gt hN_pos, ne_of_gt hY, ne_of_gt hphi_pos]
  rw [hcancel]
  have hLpow : L ^ (7 : ℝ) * L ^ (3 : ℝ) * L ^ (30 : ℝ) * L ^ (-(2 * A_s)) = L ^ (-B_S) := by
    rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
    congr 1; dsimp only [A_s]; ring
  have hkl : (k : ℝ) * (Real.log (4 * (M * N₂) + 2)) ^ 3 * L ^ (30 : ℝ) * L ^ (-(2 * A_s)) ≤
      (C_N + 1) ^ 3 * L ^ (-B_S) := by
    calc (k : ℝ) * (Real.log (4 * (M * N₂) + 2)) ^ 3 * L ^ (30 : ℝ) * L ^ (-(2 * A_s))
        ≤ L ^ (7 : ℝ) * ((C_N + 1) ^ 3 * L ^ (3 : ℝ)) * L ^ (30 : ℝ) * L ^ (-(2 * A_s)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hkL hlog3 (pow_nonneg hlog_nn 3) (by positivity)) (by positivity)) (by positivity)
      _ = (C_N + 1) ^ 3 * (L ^ (7 : ℝ) * L ^ (3 : ℝ) * L ^ (30 : ℝ) * L ^ (-(2 * A_s))) := by ring
      _ = (C_N + 1) ^ 3 * L ^ (-B_S) := by rw [hLpow]
  calc (1296 * C_psi0 ^ 2 * ((4 * C_X + 1) * 16 * 128)) * B_β ^ 2 * (M * N₂) * Y *
          ((k : ℝ) * (Real.log (4 * (M * N₂) + 2)) ^ 3 * L ^ (30 : ℝ) * L ^ (-(2 * A_s)))
      ≤ (1296 * C_psi0 ^ 2 * ((4 * C_X + 1) * 16 * 128)) * B_β ^ 2 * (M * N₂) * Y *
          ((C_N + 1) ^ 3 * L ^ (-B_S)) :=
        mul_le_mul_of_nonneg_left hkl (by positivity)
    _ = (1296 * C_psi0 ^ 2 * ((4 * C_X + 1) * 16 * 128 * (C_N + 1) ^ 3)) *
          B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) := by ring

/-- Helper algebra for Piece 2 (Region 2 exponential crushing) inside `re2_nonprincipal_sum_bound`. -/
private lemma re2_nonprincipal_piece2 {N k : ℕ} (hN2 : 2 ≤ N) (hk1 : 1 ≤ k)
    {θ M N₂ Y L B_β C_N C_X C_psi0 C_per B_S : ℝ}
    (hθ1 : θ < 1) (hCN : 1 ≤ C_N) (hCX : 1 ≤ C_X) (hCpsi0 : 1 ≤ C_psi0) (hCper : 1 ≤ C_per)
    (hL200 : 200 ≤ L) (hY : 0 < Y) (_hBβ : 0 ≤ B_β)
    (hlogN : Real.log (N : ℝ) ≤ C_N * L) (hkL : (k : ℝ) ≤ L ^ (7 : ℝ))
    (hM_exp5 : Real.exp (L / 5) / 2 ≤ M) (hN₂_pos : 0 < N₂) (hX_le : M * N₂ ≤ C_X * (N : ℝ))
    (hCrush : Real.exp (-((1 - θ) / 10 * L)) ≤ L ^ (-(B_S + 33))) :
    let σ : ℝ := (1 + θ) / 2
    let c_e : ℝ := (1 - θ) / 20
    (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
      (Y ^ 2 * (1296 * C_psi0 ^ 2 * L ^ (30 : ℝ)) *
        (Real.exp (c_e * L) * ((C_per * M ^ σ * L) ^ 2 * (2 * N₂ * B_β) ^ 2))) ≤
    (1296 * C_psi0 ^ 2 * (2 * C_N + 16) * (4 * C_X * C_per ^ 2)) *
      B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) := by
  intro σ c_e
  have hL_pos : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have htot : ((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ) ≤ (2 * C_N + 16) * L := by
    have h1 := nat_div_totient_le_two_log_add_one (q := k * N) (Nat.mul_pos (by omega) (by omega))
    have hlogk : Real.log (k : ℝ) ≤ 7 * L := by
      have h2 := Real.log_le_log hk_pos hkL
      rw [Real.log_rpow hL_pos] at h2
      have h3 : Real.log L ≤ L := le_trans (Real.log_le_sub_one_of_pos hL_pos) (by linarith)
      linarith
    have hlogkN : Real.log ((k * N : ℕ) : ℝ) = Real.log (k : ℝ) + Real.log (N : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (ne_of_gt hk_pos) (ne_of_gt hN_pos)]
    linarith
  have hMN_N : (M * N₂) / (N : ℝ) ≤ C_X := (div_le_iff₀ hN_pos).mpr hX_le
  have hM_exp6 : Real.exp (L / 6) ≤ M := by
    have h2_le : (2 : ℝ) ≤ Real.exp (L / 30) := by
      calc (2 : ℝ) ≤ L / 30 + 1 := by linarith
        _ ≤ Real.exp (L / 30) := Real.add_one_le_exp _
    have h1 : 2 * Real.exp (L / 6) ≤ Real.exp (L / 5) := by
      calc 2 * Real.exp (L / 6) ≤ Real.exp (L / 30) * Real.exp (L / 6) :=
            mul_le_mul_of_nonneg_right h2_le (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L / 5) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos _) hM_exp6
  have hMpow_eq : (M ^ σ) ^ 2 = M ^ 2 * M ^ (-(1 - θ)) := by
    rw [← Real.rpow_natCast (M ^ σ) 2, ← Real.rpow_mul (le_of_lt hM_pos),
        ← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]
    congr 1; dsimp only [σ]; push_cast; ring
  have hM_neg : M ^ (-(1 - θ)) ≤ Real.exp (-((1 - θ) / 6 * L)) := by
    have h1 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) hM_exp6 (by linarith : (0 : ℝ) ≤ 1 - θ)
    rw [← Real.exp_mul] at h1
    rw [Real.rpow_neg (le_of_lt hM_pos), Real.exp_neg]
    have heq : L / 6 * (1 - θ) = (1 - θ) / 6 * L := by ring
    rw [heq] at h1
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hM_pos _) (Real.exp_pos _)).mpr h1
  have hcrush : L ^ (33 : ℝ) * (Real.exp (c_e * L) * M ^ (-(1 - θ))) ≤ L ^ (-B_S) := by
    have hexp_comb : Real.exp (c_e * L) * M ^ (-(1 - θ)) ≤ Real.exp (-((1 - θ) / 10 * L)) := by
      calc Real.exp (c_e * L) * M ^ (-(1 - θ))
          ≤ Real.exp (c_e * L) * Real.exp (-((1 - θ) / 6 * L)) :=
            mul_le_mul_of_nonneg_left hM_neg (le_of_lt (Real.exp_pos _))
        _ = Real.exp (c_e * L - (1 - θ) / 6 * L) := by rw [← Real.exp_add, ← sub_eq_add_neg]
        _ ≤ Real.exp (-((1 - θ) / 10 * L)) := Real.exp_le_exp.mpr (by
            dsimp only [c_e]
            have hcoef : (1 - θ) / 20 - (1 - θ) / 6 ≤ -((1 - θ) / 10) := by linarith
            have hmul := mul_le_mul_of_nonneg_right hcoef (le_of_lt hL_pos)
            linarith)
    calc L ^ (33 : ℝ) * (Real.exp (c_e * L) * M ^ (-(1 - θ)))
        ≤ L ^ (33 : ℝ) * Real.exp (-((1 - θ) / 10 * L)) :=
          mul_le_mul_of_nonneg_left hexp_comb (by positivity)
      _ ≤ L ^ (33 : ℝ) * L ^ (-(B_S + 33)) := mul_le_mul_of_nonneg_left hCrush (by positivity)
      _ = L ^ (-B_S) := by rw [← Real.rpow_add hL_pos]; congr 1; ring
  have hL33 : L * L ^ (30 : ℝ) * L ^ 2 = L ^ (33 : ℝ) := by
    conv_lhs => arg 1; arg 1; rw [← Real.rpow_one L]
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
    congr 1; norm_num
  have hstep1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) * Y)))
    (by positivity : (0 : ℝ) ≤ Y ^ 2 * (1296 * C_psi0 ^ 2 * L ^ (30 : ℝ)) *
      (Real.exp (c_e * L) * ((C_per * M ^ σ * L) ^ 2 * (2 * N₂ * B_β) ^ 2)))
  have hrew :
      (1 / ((N : ℝ) * Y)) * ((2 * C_N + 16) * L) *
        (Y ^ 2 * (1296 * C_psi0 ^ 2 * L ^ (30 : ℝ)) *
          (Real.exp (c_e * L) * ((C_per * M ^ σ * L) ^ 2 * (2 * N₂ * B_β) ^ 2))) =
      (1296 * C_psi0 ^ 2 * (2 * C_N + 16) * (4 * C_per ^ 2)) *
        ((M * N₂) / (N : ℝ)) * B_β ^ 2 * (M * N₂) * Y *
        ((L * L ^ (30 : ℝ) * L ^ 2) * (Real.exp (c_e * L) * M ^ (-(1 - θ)))) := by
    have hsq1 : (C_per * M ^ σ * L) ^ 2 = C_per ^ 2 * (M ^ σ) ^ 2 * L ^ 2 := by ring
    rw [hsq1, hMpow_eq]
    field_simp [ne_of_gt hN_pos, ne_of_gt hY]
    ring
  rw [hrew, hL33] at hstep1
  calc (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        (Y ^ 2 * (1296 * C_psi0 ^ 2 * L ^ (30 : ℝ)) *
          (Real.exp (c_e * L) * ((C_per * M ^ σ * L) ^ 2 * (2 * N₂ * B_β) ^ 2)))
      ≤ (1296 * C_psi0 ^ 2 * (2 * C_N + 16) * (4 * C_per ^ 2)) *
          ((M * N₂) / (N : ℝ)) * B_β ^ 2 * (M * N₂) * Y *
          (L ^ (33 : ℝ) * (Real.exp (c_e * L) * M ^ (-(1 - θ)))) := hstep1
    _ ≤ (1296 * C_psi0 ^ 2 * (2 * C_N + 16) * (4 * C_per ^ 2)) *
          C_X * B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) := by
        refine mul_le_mul ?_ hcrush (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN_N (by positivity))
            (sq_nonneg _)) (by positivity)) (le_of_lt hY)
    _ = (1296 * C_psi0 ^ 2 * (2 * C_N + 16) * (4 * C_X * C_per ^ 2)) *
          B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) := by ring

/-- Nonprincipal (`ψ ≠ 1`) contribution to the major-arc Parseval supremum `S_sup`,
combining `re2_SA_mellin_dyadic_sq_le`, `re2_nonprincipal_pointwise_bound`,
`re2_region2_card_exp_bound`, and `re2_lemma24_perron`. -/
lemma re2_nonprincipal_sum_bound {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hQRH : QRHPrimeSumInput θ)
    (C_N C_X B_Mel D_T B_S : ℝ)
    (hCN : 1 ≤ C_N) (hCX : 1 ≤ C_X) (_hBMel : 0 ≤ B_Mel) (_hDT : 1 ≤ D_T) (hBS : 0 < B_S) :
    ∃ (C_NP L₀ : ℝ), 0 ≤ C_NP ∧ 2 ≤ L₀ ∧
      ∀ {N k : ℕ} [NeZero N] [NeZero k], 2 ≤ N → 1 ≤ k →
        ∀ {M N₂ Y x L B_β β_arc t : ℝ},
          L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
          0 < Y → 0 ≤ B_β →
          x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
          M * N₂ ≤ C_X * (N : ℝ) → (k : ℝ) ≤ L ^ (7 : ℝ) →
          |β_arc| ≤ 2 * L ^ (7 : ℝ) / ((N : ℝ) * Y) → |t| ≤ L ^ D_T →
          Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)) →
          (∀ i : Fin 26, omega27BandMass N L i < 1) →
          ∀ {α β : ℕ → ℂ},
            InMobiusCoeffClass N M (omega27Z L) B_Mel L α →
            InCoeffClass N N₂ (omega27Z L) B_β β →
            ∀ (χ : DirichletCharacter ℂ k),
              (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
                (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (k * N))).filter (· ≠ 1),
                  ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 *
                    ‖re2Sseq M α (k * N) ψ t‖ ^ 2 *
                    ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤
                C_NP * B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) := by
  let σ : ℝ := (1 + θ) / 2
  have hθσ : θ < σ := by dsimp only [σ]; linarith
  have hσ1 : σ < 1 := by dsimp only [σ]; linarith
  let A_s : ℝ := (B_S + 40) / 2
  have hAs_pos : 0 < A_s := by dsimp only [A_s]; linarith
  let c_e : ℝ := (1 - θ) / 20
  have hce_pos : 0 < c_e := by dsimp only [c_e]; linarith
  obtain ⟨C_psi0, hCpsi0_1, hMellin⟩ := mellin_sep_psi0
  obtain ⟨C_per, L_per, hCper_1, _, hPer⟩ := re2_lemma24_perron hθ hθσ hσ1 hQRH C_N C_X hCN hCX
  obtain ⟨L_r2, _, hR2⟩ := re2_region2_card_exp_bound C_N C_X A_s c_e hCN hCX hAs_pos hce_pos
  obtain ⟨L_kB, _, hLkB⟩ := exists_exp_neg_rpow_le_rpow_neg (c := 1) (α := (0.001 : ℝ) + 1 / 27000)
    zero_lt_one (by norm_num) 8
  obtain ⟨L_kZ, _, hLkZ⟩ := exists_exp_neg_rpow_le_rpow_neg (c := 1) (α := (0.24 : ℝ))
    zero_lt_one (by norm_num) 8
  -- `2 * L^(max (2 * B_Mel) D_T) ≤ exp(L / 5) / 2` (for `L^(2 B_Mel) + |t| ≤ M`).
  let D_u : ℝ := max (2 * B_Mel) D_T
  obtain ⟨L_BM, _, hLBM⟩ := exists_exp_neg_rpow_le_rpow_neg (c := (1 : ℝ) / 5) (α := 1)
    (by norm_num) zero_lt_one (D_u + 2)
  -- `exp(-((1 - θ)/10) * L) ≤ L ^ (-(B_S + 33))` for Region 2 exponential crushing!
  obtain ⟨L_crush, _, hLcrush⟩ := exists_exp_neg_rpow_le_rpow_neg (c := (1 - θ) / 10) (α := 1)
    (by linarith) zero_lt_one (B_S + 33)
  let L_log : ℝ := max 200 (Real.log (4 * C_X + 2) + 20)
  let L₀ : ℝ := max (max (max L_per L_r2) (max L_kB L_kZ)) (max (max L_BM L_crush) L_log)
  have hL₀_200 : 200 ≤ L₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let C_R1 : ℝ := 1296 * C_psi0 ^ 2 * ((4 * C_X + 1) * 16 * 128 * (C_N + 1) ^ 3)
  let C_R2 : ℝ := 1296 * C_psi0 ^ 2 * (2 * C_N + 16) * (4 * C_X * C_per ^ 2)
  let C_NP : ℝ := C_R1 + C_R2
  refine ⟨C_NP, L₀, by positivity, by linarith, ?_⟩
  intro N k _ _ hN2 hk1 M N₂ Y x L B_β β_arc t hL hx_exp hlogN hY hBβ hMx hN₂x hX_le hkL hβarc ht hP_disj hV_lt1 α β hα hβ χ
  have hL200 : 200 ≤ L := hL₀_200.trans hL
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL_per : L_per ≤ L := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_r2 : L_r2 ≤ L := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_kB : L_kB ≤ L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_kZ : L_kZ ≤ L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_BM : L_BM ≤ L := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL
  have hL_crush : L_crush ≤ L := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL
  have hL_log : L_log ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  -- Basic lower/upper bounds on `M, N₂, k, Z`.
  have hx_pow : Real.exp (L / 5) ≤ x ^ ((1 : ℝ) / 5) := by
    have h1 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos L)) hx_exp (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.exp_mul] at h1; simpa [div_eq_mul_inv] using h1
  have h8 : (8 : ℝ) ≤ Real.exp (L / 5) := by
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (L / 5) := Real.exp_le_exp.mpr (by linarith)
  have hM4 : 4 ≤ M := by linarith
  have hN₂4 : 4 ≤ N₂ := by linarith
  have hM_leN : M ≤ C_X * (N : ℝ) := by
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * N₂ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ C_X * (N : ℝ) := hX_le
  have hk_band : (k : ℝ) < Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)) := by
    have h1 := hLkB L hL_kB
    rw [one_mul, Real.exp_neg, Real.rpow_neg (by linarith)] at h1
    have h2 : L ^ (8 : ℝ) ≤ Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)) :=
      (inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hL_pos 8)).mp h1
    have h3 : L ^ (7 : ℝ) < L ^ (8 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    linarith
  have hkZ : (k : ℝ) ≤ omega27Z L := by
    unfold omega27Z
    have h1 := hLkZ L hL_kZ
    rw [one_mul, Real.exp_neg, Real.rpow_neg (by linarith)] at h1
    have h2 : L ^ (8 : ℝ) ≤ Real.exp (L ^ (0.24 : ℝ)) :=
      (inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hL_pos 8)).mp h1
    have h3 : L ^ (7 : ℝ) ≤ L ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  have hBMt : L ^ (2 * B_Mel) + |t| ≤ M := by
    have h1 := hLBM L hL_BM
    rw [Real.rpow_one, Real.exp_neg, Real.rpow_neg (by linarith)] at h1
    have h2 : L ^ (D_u + 2) ≤ Real.exp ((1 : ℝ) / 5 * L) :=
      (inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hL_pos _)).mp h1
    have h3 : 4 * L ^ D_u ≤ L ^ (D_u + 2) := by
      rw [Real.rpow_add hL_pos]
      have hL2 : (4 : ℝ) ≤ L ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h1 : (2 : ℝ) ^ (2 : ℕ) ≤ L ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        linarith
      calc 4 * L ^ D_u = L ^ D_u * 4 := mul_comm _ _
        _ ≤ L ^ D_u * L ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hL2 (by positivity)
    have h4 : L ^ (2 * B_Mel) ≤ L ^ D_u := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have h5 : L ^ D_T ≤ L ^ D_u := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
    have h6 : (1 : ℝ) / 5 * L = L / 5 := by ring
    rw [h6] at h2
    linarith
  -- Obtain the Mellin kernel `G` at `Λ = N * β_arc * Y` (completely independent of `ψ`!).
  obtain ⟨G, hG_int, hG_rep, hG_bd⟩ := hMellin ((N : ℝ) * β_arc * Y)
  have hG_norm_le : ∫ ξ : ℝ, ‖G ξ‖ ≤ 9 * C_psi0 * L ^ (14 : ℝ) := by
    have hΛ : |(N : ℝ) * β_arc * Y| ≤ 2 * L ^ (7 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (N : ℝ)),
          abs_of_pos hY]
      have hmul := mul_le_mul_of_nonneg_left hβarc (by positivity : (0 : ℝ) ≤ (N : ℝ) * Y)
      have heq1 : (N : ℝ) * Y * |β_arc| = (N : ℝ) * |β_arc| * Y := by ring
      have heq2 : (N : ℝ) * Y * (2 * L ^ (7 : ℝ) / ((N : ℝ) * Y)) = 2 * L ^ (7 : ℝ) := by
        field_simp [ne_of_gt hY, (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < (N : ℝ)).ne']
      linarith
    have h1 : 1 + |(N : ℝ) * β_arc * Y| ≤ 3 * L ^ (7 : ℝ) := by
      have hL7 : (1 : ℝ) ≤ L ^ (7 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      linarith
    have hsq : (1 + |(N : ℝ) * β_arc * Y|) ^ 2 ≤ 9 * L ^ (14 : ℝ) := by
      have h2 := sq_le_sq' (by linarith [abs_nonneg ((N : ℝ) * β_arc * Y)]) h1
      have h3 : (3 * L ^ (7 : ℝ)) ^ 2 = 9 * L ^ (14 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (L ^ (7 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hL_pos)]
        norm_num
      exact h2.trans (le_of_eq h3)
    calc ∫ ξ : ℝ, ‖G ξ‖ ≤ C_psi0 * (1 + |(N : ℝ) * β_arc * Y|) ^ 2 := hG_bd
      _ ≤ C_psi0 * (9 * L ^ (14 : ℝ)) := mul_le_mul_of_nonneg_left hsq (by linarith)
      _ = 9 * C_psi0 * L ^ (14 : ℝ) := by ring
  -- Apply `re2_SA_mellin_dyadic_sq_le` to every `ψ ≠ 1`, push `∑_{ψ ≠ 1}` inside `∫ ξ`,
  -- and apply `re2_nonprincipal_pointwise_bound` uniformly in `(ξ, j)`!
  let S_np := (Finset.univ : Finset (DirichletCharacter ℂ (k * N))).filter (· ≠ 1)
  let χlift : DirichletCharacter ℂ (k * N) :=
    DirichletCharacter.changeLevel (Nat.dvd_mul_right k N) χ
  let W : DirichletCharacter ℂ (k * N) → ℝ := fun ψ =>
    ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2
  let U_pt : ℝ :=
    L ^ (-(2 * A_s)) * ((4 * C_X + 1) * 16 * 128 * ((k * N).totient : ℝ) *
      B_β ^ 2 * (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3) +
    Real.exp (c_e * L) * ((C_per * M ^ σ * L) ^ 2 * (2 * N₂ * B_β) ^ 2)
  have hlog_nn : 0 ≤ Real.log (4 * (M * N₂) + 2) :=
    Real.log_nonneg (by have : 1 ≤ M * N₂ := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith); linarith)
  have hUpt_nn : 0 ≤ U_pt := add_nonneg
    (mul_nonneg (Real.rpow_nonneg (by linarith) _) (mul_nonneg (by positivity) (pow_nonneg hlog_nn 3)))
    (by positivity)
  have hα_cls : InCoeffClass N M (omega27Z L) 1 α := hα.toInCoeffClass (by linarith)
  have hsum_np :
      (∑ ψ ∈ S_np, ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 *
          ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤
      Y ^ 2 * (∫ ξ : ℝ, ‖G ξ‖) ^ 2 * (topBandDyadCount L : ℝ) ^ 2 * U_pt := by
    have hstep1 :
        (∑ ψ ∈ S_np, ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 *
            ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤
        Y ^ 2 * (∫ ξ : ℝ, ‖G ξ‖) * (topBandDyadCount L : ℝ) *
          ∑ ψ ∈ S_np, ∫ ξ : ℝ, (‖G ξ‖ *
            ∑ j ∈ Finset.range (topBandDyadCount L),
              ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2) * W ψ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun ψ _ => ?_)
      have hSA := re2_SA_mellin_dyadic_sq_le (t := t) hL1 hY hk_band hP_disj hV_lt1 χ ψ hG_int hG_rep
      rw [mul_assoc (‖re2SA N L Y k ψ χ β_arc t‖ ^ 2)]
      have hmul := mul_le_mul_of_nonneg_right hSA (show 0 ≤ W ψ by dsimp only [W]; positivity)
      calc ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * W ψ
          ≤ (Y ^ 2 * (∫ ξ : ℝ, ‖G ξ‖) * (topBandDyadCount L : ℝ) *
              ∫ ξ : ℝ, ‖G ξ‖ * ∑ j ∈ Finset.range (topBandDyadCount L),
                ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2) * W ψ := hmul
        _ = Y ^ 2 * (∫ ξ : ℝ, ‖G ξ‖) * (topBandDyadCount L : ℝ) *
              ((∫ ξ : ℝ, ‖G ξ‖ * ∑ j ∈ Finset.range (topBandDyadCount L),
                ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2) * W ψ) := by ring
        _ = Y ^ 2 * (∫ ξ : ℝ, ‖G ξ‖) * (topBandDyadCount L : ℝ) *
              ∫ ξ : ℝ, (‖G ξ‖ * ∑ j ∈ Finset.range (topBandDyadCount L),
                ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2) * W ψ := by
              rw [← MeasureTheory.integral_mul_const]
    -- Integrability of each `ψ`-summand in `ξ`.
    have hint_ψ : ∀ ψ ∈ S_np,
        Integrable (fun ξ : ℝ => (‖G ξ‖ *
          ∑ j ∈ Finset.range (topBandDyadCount L),
            ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2) * W ψ) volume := by
      intro ψ _
      have hcont_s : Continuous (fun ξ : ℝ =>
          ∑ j ∈ Finset.range (topBandDyadCount L),
            ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2) :=
        continuous_finset_sum _ (fun j _ =>
          ((continuous_re2DyadicPrimeSum N (k * N) L (topBandDyadP L j) (ψ * χlift)).comp
            (continuous_const.add continuous_id)).norm.pow 2)
      have hW_nn : 0 ≤ W ψ := by dsimp only [W]; positivity
      refine ((hG_int.norm.mul_const (topBandDyadCount L : ℝ)).mul_const (W ψ)).mono'
        ((hG_int.norm.aestronglyMeasurable.mul hcont_s.aestronglyMeasurable).mul_const _)
        (Filter.Eventually.of_forall (fun ξ => ?_))
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (topBandDyadCount L),
          ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hsum_nn) hW_nn)]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hW_nn
      calc (∑ j ∈ Finset.range (topBandDyadCount L),
              ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2)
          ≤ ∑ _j ∈ Finset.range (topBandDyadCount L), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            have hle := re2DyadicPrimeSum_norm_le_one (q := k * N) (P := topBandDyadP L j)
              (u := t + ξ) (hV_lt1 ⟨25, by omega⟩) (ψ * χlift)
            have := sq_le_sq' (by linarith [norm_nonneg (re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ))]) hle
            simpa using this
        _ = (topBandDyadCount L : ℝ) := by simp
    -- Swap `∑ ψ` inside `∫ ξ` and apply `re2_nonprincipal_pointwise_bound` at each `(ξ, j)`.
    have hstep2 :
        (∑ ψ ∈ S_np, ∫ ξ : ℝ, (‖G ξ‖ *
            ∑ j ∈ Finset.range (topBandDyadCount L),
              ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2) * W ψ) ≤
        (∫ ξ : ℝ, ‖G ξ‖) * ((topBandDyadCount L : ℝ) * U_pt) := by
      rw [← MeasureTheory.integral_finset_sum _ hint_ψ, ← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_mono
        (MeasureTheory.integrable_finset_sum _ hint_ψ)
        (hG_int.norm.mul_const ((topBandDyadCount L : ℝ) * U_pt)) (fun ξ => ?_)
      have hrew :
          (∑ ψ ∈ S_np, (‖G ξ‖ * ∑ j ∈ Finset.range (topBandDyadCount L),
            ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2) * W ψ) =
          ‖G ξ‖ * ∑ j ∈ Finset.range (topBandDyadCount L), ∑ ψ ∈ S_np,
            ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2 * W ψ := by
        have h1 : ∀ ψ ∈ S_np, (‖G ξ‖ * ∑ j ∈ Finset.range (topBandDyadCount L),
              ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2) * W ψ =
            ‖G ξ‖ * ∑ j ∈ Finset.range (topBandDyadCount L),
              ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2 * W ψ := fun ψ _ => by
          rw [mul_assoc, Finset.sum_mul]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc (∑ j ∈ Finset.range (topBandDyadCount L), ∑ ψ ∈ S_np,
              ‖re2DyadicPrimeSum N L (k * N) (ψ * χlift) (topBandDyadP L j) (t + ξ)‖ ^ 2 * W ψ)
          ≤ ∑ _j ∈ Finset.range (topBandDyadCount L), U_pt := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hj_lt : j < topBandDyadCount L := Finset.mem_range.mp hj
            exact re2_nonprincipal_pointwise_bound (by linarith) (by linarith) (by linarith) hBβ
              hCX hX_le hkZ (by linarith) (le_of_lt (Real.exp_pos _)) (hV_lt1 ⟨25, by omega⟩)
              hα_cls hβ χ (topBandDyadP L j) (t + ξ) t
              (hR2 hN2 hk1 hL_r2 hx_exp hlogN hMx hM_leN hkL χ j hj_lt (t + ξ))
              (fun ψ hne => hPer hN2 hk1 hL_per hx_exp hlogN hMx hM_leN hkL hBMt hα ψ hne)
        _ = (topBandDyadCount L : ℝ) * U_pt := by simp
    calc (∑ ψ ∈ S_np, ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 *
            ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)
        ≤ Y ^ 2 * (∫ ξ : ℝ, ‖G ξ‖) * (topBandDyadCount L : ℝ) *
            ((∫ ξ : ℝ, ‖G ξ‖) * ((topBandDyadCount L : ℝ) * U_pt)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2
            (mul_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => norm_nonneg _))) (Nat.cast_nonneg _)))
      _ = Y ^ 2 * (∫ ξ : ℝ, ‖G ξ‖) ^ 2 * (topBandDyadCount L : ℝ) ^ 2 * U_pt := by ring
  -- Bound the prefactor `(∫ ‖G‖)^2 * (topBandDyadCount L)^2 ≤ 1296 * C_psi0^2 * L^30`.
  have hpre_bd : (∫ ξ : ℝ, ‖G ξ‖) ^ 2 * (topBandDyadCount L : ℝ) ^ 2 ≤
      1296 * C_psi0 ^ 2 * L ^ (30 : ℝ) := by
    have h1 : (∫ ξ : ℝ, ‖G ξ‖) ^ 2 ≤ (9 * C_psi0 * L ^ (14 : ℝ)) ^ 2 := by
      have hGnn : 0 ≤ ∫ ξ : ℝ, ‖G ξ‖ := integral_nonneg (f := fun ξ : ℝ => ‖G ξ‖) (fun ξ => norm_nonneg (G ξ))
      have hRnn : 0 ≤ 9 * C_psi0 * L ^ (14 : ℝ) := by positivity
      exact sq_le_sq' (by linarith) hG_norm_le
    have h2 : (topBandDyadCount L : ℝ) ^ 2 ≤ (4 * L) ^ 2 :=
      sq_le_sq' (by linarith [show (0 : ℝ) ≤ (topBandDyadCount L : ℝ) from Nat.cast_nonneg _])
        (topBandDyadCount_le (by linarith))
    have hpow : (L ^ (14 : ℝ)) ^ 2 * L ^ 2 = L ^ (30 : ℝ) := by
      rw [← Real.rpow_natCast (L ^ (14 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hL_pos),
          ← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]
      congr 1; norm_num
    calc (∫ ξ : ℝ, ‖G ξ‖) ^ 2 * (topBandDyadCount L : ℝ) ^ 2
        ≤ (9 * C_psi0 * L ^ (14 : ℝ)) ^ 2 * (4 * L) ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = 1296 * C_psi0 ^ 2 * ((L ^ (14 : ℝ)) ^ 2 * L ^ 2) := by ring
      _ = 1296 * C_psi0 ^ 2 * L ^ (30 : ℝ) := by rw [hpow]
  -- Piece 1 (Region 1): `φ(k * N)` and `N` cancel EXACTLY!
  have hPiece1 :
      (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        (Y ^ 2 * (1296 * C_psi0 ^ 2 * L ^ (30 : ℝ)) *
          (L ^ (-(2 * A_s)) * ((4 * C_X + 1) * 16 * 128 * ((k * N).totient : ℝ) *
            B_β ^ 2 * (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3))) ≤
      C_R1 * B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) :=
    re2_nonprincipal_piece1 hN2 hk1 hCN hCX hCpsi0_1 hL200 hY hBβ (by linarith) (by linarith)
      hlogN (by have h := (le_max_right (200 : ℝ) _).trans hL_log; linarith) hkL hX_le
  -- Piece 2 (Region 2): exponential saving from `M ^ (-(1 - θ))` crushes `exp(c_e * L) * L ^ 33`!
  have hPiece2 :
      (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        (Y ^ 2 * (1296 * C_psi0 ^ 2 * L ^ (30 : ℝ)) *
          (Real.exp (c_e * L) * ((C_per * M ^ σ * L) ^ 2 * (2 * N₂ * B_β) ^ 2))) ≤
      C_R2 * B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S) := by
    have hc := hLcrush L hL_crush
    rw [Real.rpow_one] at hc
    exact re2_nonprincipal_piece2 hN2 hk1 hθ1 hCN hCX hCpsi0_1 hCper_1 hL200 hY hBβ
      hlogN hkL (by linarith) (by linarith) hX_le hc
  -- Combine `hsum_np`, `hpre_bd`, `hPiece1`, and `hPiece2`!
  have hcomb1 :
      (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        (∑ ψ ∈ S_np, ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 * ‖re2Sseq M α (k * N) ψ t‖ ^ 2 *
          ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤
      (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        (Y ^ 2 * (1296 * C_psi0 ^ 2 * L ^ (30 : ℝ)) * U_pt) := by
    refine mul_le_mul_of_nonneg_left (hsum_np.trans ?_) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpre_bd (sq_nonneg Y)) hUpt_nn
    linarith
  have hdist :
      (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        (Y ^ 2 * (1296 * C_psi0 ^ 2 * L ^ (30 : ℝ)) * U_pt) =
      (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        (Y ^ 2 * (1296 * C_psi0 ^ 2 * L ^ (30 : ℝ)) *
          (L ^ (-(2 * A_s)) * ((4 * C_X + 1) * 16 * 128 * ((k * N).totient : ℝ) *
            B_β ^ 2 * (M * N₂) * (Real.log (4 * (M * N₂) + 2)) ^ 3))) +
      (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
        (Y ^ 2 * (1296 * C_psi0 ^ 2 * L ^ (30 : ℝ)) *
          (Real.exp (c_e * L) * ((C_per * M ^ σ * L) ^ 2 * (2 * N₂ * B_β) ^ 2))) := by
    dsimp only [U_pt]; ring
  rw [hdist] at hcomb1
  dsimp only [C_NP]
  linarith

end CharacterSumBounds

/-! ## Section 4: Final `(RE2)` Major-Arc Theorem & Combined `(RE1) + (RE2)` Bilinear Estimate -/

section FinalRE2Assembly

/-- **Manuscript Reflected Major-Arc Theorem `(RE2)` (`paper/main.tex` Proposition 2.5 / Theorem 1.3(`RE2`)):**
assuming `MobiusPNTBound` and `QRHPrimeSumInput θ` (`1/2 ≤ θ < 1`), for every saving exponent `A > 0`
and constants `C_N, C_X ≥ 1`, `B_Mel ≥ 0`, there exist `C_RE2 ≥ 0` and `L₀ ≥ 2` such that for all
`N ≥ 2`, `L ≥ L₀`, `x ≥ exp L`, `log N ≤ C_N * L`, every mark scale `Y > 0`, every `B_β ≥ 0`,
`M, N₂ ≥ x^(1/5)/2`, `M * N₂ ≤ C_X * N`, `α ∈ InMobiusCoeffClass N M (omega27Z L) B_Mel L`, and
`β ∈ InCoeffClass N N₂ (omega27Z L) B_β`:
`‖Q_Y_maj N M N₂ Y L α β‖ ≤ C_RE2 * B_β ^ 2 * (M * N₂) * Y * L ^ (-A)`. -/
theorem concreteOmega27_RE2_major_arc {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hPNT : MobiusPNTBound) (hQRH : QRHPrimeSumInput θ)
    (C_N C_X B_Mel A : ℝ) (hCN : 1 ≤ C_N) (hCX : 1 ≤ C_X) (hBMel : 0 ≤ B_Mel) (hA : 0 < A) :
    ∃ (C_RE2 L₀ : ℝ), 0 ≤ C_RE2 ∧ 2 ≤ L₀ ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {M N₂ Y x L B_β : ℝ},
        L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
        0 < Y → 0 ≤ B_β →
        x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
        M * N₂ ≤ C_X * (N : ℝ) →
        ∀ {α β : ℕ → ℂ},
          InMobiusCoeffClass N M (omega27Z L) B_Mel L α →
          InCoeffClass N N₂ (omega27Z L) B_β β →
          ‖Q_Y_maj N M N₂ Y L α β‖ ≤
            C_RE2 * B_β ^ 2 * (M * N₂) * Y * L ^ (-A) := by
  let D_ξ : ℝ := A + 25
  let D_T : ℝ := 3 * A + 70
  let B_S : ℝ := 5 * A + 121
  have hDT : 1 ≤ D_T := by dsimp only [D_T]; linarith
  have hBS : 0 < B_S := by dsimp only [B_S]; linarith
  obtain ⟨C_main, C_tail₁, C_tail₂, hCm1, hCt1, hCt2, hParseval⟩ := re2_lemma21_parseval C_X hCX
  obtain ⟨C_P, L_P, hCP_nn, _, hPrin⟩ :=
    re2_principal_term_bound hPNT C_N C_X B_Mel D_T B_S hCN hCX hBMel hDT hBS
  obtain ⟨C_NP, L_NP, hCNP_nn, _, hNonpr⟩ :=
    re2_nonprincipal_sum_bound hθ hθ1 hQRH C_N C_X B_Mel D_T B_S hCN hCX hBMel hDT hBS
  obtain ⟨L_mert, _, hMert⟩ := omega27Band_mertens_threshold C_N hCN
  obtain ⟨L_kB, _, hLkB⟩ := exists_exp_neg_rpow_le_rpow_neg (c := 1) (α := (0.001 : ℝ) + 1 / 27000)
    zero_lt_one (by norm_num) 8
  obtain ⟨L_kZ, _, hLkZ⟩ := exists_exp_neg_rpow_le_rpow_neg (c := 1) (α := (0.24 : ℝ))
    zero_lt_one (by norm_num) 8
  let L_log : ℝ := max 200 (Real.log (4 * C_X + 2) + 20)
  let L₀ : ℝ := max (max (max L_P L_NP) (max L_mert L_kB)) (max L_kZ L_log)
  have hL₀_200 : 200 ≤ L₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let C_RE2 : ℝ :=
    C_main * (1 + 3 * C_X) ^ 4 * (C_P + C_NP) +
    C_tail₁ * (C_N + 1) ^ 3 +
    C_tail₂ * (1 + 3 * C_X) ^ 4 * (C_N + 1) ^ 3
  refine ⟨C_RE2, L₀, by positivity, by linarith, ?_⟩
  intro N hN2 M N₂ Y x L B_β hL hx_exp hlogN hY hBβ hMx hN₂x hX_le α β hα hβ
  haveI : NeZero N := ⟨by omega⟩
  have hL200 : 200 ≤ L := hL₀_200.trans hL
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL_P : L_P ≤ L := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_NP : L_NP ≤ L := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_mert : L_mert ≤ L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_kB : L_kB ≤ L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_kZ : L_kZ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_log : L_log ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  -- Band properties from `omega27Band_mertens_threshold`.
  obtain ⟨hP_disj, _, hV_bds, _⟩ := hMert (by omega) hL_mert hlogN
  have hV_lo : ∀ i : Fin 26, (1 : ℝ) / 2 ≤ omega27BandMass N L i := fun i => (hV_bds i).1
  have hV_lt1 : ∀ i : Fin 26, omega27BandMass N L i < 1 := fun i => (hV_bds i).2
  -- Basic lower bounds on `M, N₂` and separation bounds on `L^7`.
  have hx_pow : Real.exp (L / 5) ≤ x ^ ((1 : ℝ) / 5) := by
    have h1 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos L)) hx_exp (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.exp_mul] at h1; simpa [div_eq_mul_inv] using h1
  have h8 : (8 : ℝ) ≤ Real.exp (L / 5) := by
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (L / 5) := Real.exp_le_exp.mpr (by linarith)
  have hM1 : 1 ≤ M := by linarith
  have hN₂1 : 1 ≤ N₂ := by linarith
  have hLk_band : L ^ (7 : ℝ) < Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)) := by
    have h1 := hLkB L hL_kB
    rw [one_mul, Real.exp_neg, Real.rpow_neg (by linarith)] at h1
    have h2 : L ^ (8 : ℝ) ≤ Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)) :=
      (inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hL_pos 8)).mp h1
    have h3 : L ^ (7 : ℝ) < L ^ (8 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
    linarith
  have hLk_Z : L ^ (7 : ℝ) ≤ omega27Z L := by
    unfold omega27Z
    have h1 := hLkZ L hL_kZ
    rw [one_mul, Real.exp_neg, Real.rpow_neg (by linarith)] at h1
    have h2 : L ^ (8 : ℝ) ≤ Real.exp (L ^ (0.24 : ℝ)) :=
      (inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hL_pos 8)).mp h1
    have h3 : L ^ (7 : ℝ) ≤ L ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  -- Set `T_ξ = L ^ (A + 25)`, `T_M = L ^ (3 * A + 70)`, and `S_sup = (C_P + C_NP) * B_β^2 * (M * N₂) * Y * L^(-B_S)`.
  let T_ξ : ℝ := L ^ D_ξ
  let T_M : ℝ := L ^ D_T
  let S_sup : ℝ := (C_P + C_NP) * B_β ^ 2 * (M * N₂) * Y * L ^ (-B_S)
  have hTξ_1 : 1 ≤ T_ξ := Real.one_le_rpow hL1 (by dsimp only [D_ξ]; linarith)
  have hTM_1 : 1 ≤ T_M := Real.one_le_rpow hL1 (by linarith)
  have hSsup_nn : 0 ≤ S_sup := by dsimp only [S_sup]; positivity
  -- Verify the uniform `S_sup` bound for `re2_lemma21_parseval` by splitting `ψ = 1` vs `ψ ≠ 1`!
  have hSsup :
      ∀ (k : ℕ) [NeZero k], 1 ≤ k → (k : ℝ) ≤ L ^ (7 : ℝ) →
      ∀ (χ : DirichletCharacter ℂ k) (β_arc : ℝ), |β_arc| ≤ 2 * L ^ (7 : ℝ) / ((N : ℝ) * Y) →
      ∀ t : ℝ, |t| ≤ T_M →
        (1 / ((N : ℝ) * Y)) * (((k * N : ℕ) : ℝ) / ((k * N).totient : ℝ)) *
          (∑ ψ : DirichletCharacter ℂ (k * N),
            ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 *
              ‖re2Sseq M α (k * N) ψ t‖ ^ 2 *
              ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) ≤ S_sup := by
    intro k _ hk1 hkL χ β_arc hβarc t ht
    have hsplit :
        (∑ ψ : DirichletCharacter ℂ (k * N),
          ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 *
            ‖re2Sseq M α (k * N) ψ t‖ ^ 2 *
            ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) =
        (‖re2SA N L Y k 1 χ β_arc t‖ ^ 2 *
          ‖re2Sseq M α (k * N) 1 t‖ ^ 2 *
          ‖re2Sseq N₂ β (k * N) 1 t‖ ^ 2) +
        (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (k * N))).filter (· ≠ 1),
          ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 *
            ‖re2Sseq M α (k * N) ψ t‖ ^ 2 *
            ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (DirichletCharacter ℂ (k * N)))
        (fun ψ => ψ = 1) (fun ψ => ‖re2SA N L Y k ψ χ β_arc t‖ ^ 2 *
          ‖re2Sseq M α (k * N) ψ t‖ ^ 2 * ‖re2Sseq N₂ β (k * N) ψ t‖ ^ 2)).symm
      rw [h1]
      congr 1
      have hsing : (Finset.univ : Finset (DirichletCharacter ℂ (k * N))).filter (fun ψ => ψ = 1) = {1} := by
        ext ψ; simp
      rw [hsing, Finset.sum_singleton]
    rw [hsplit, mul_add]
    have h1 := hPrin hN2 hk1 (β_arc := β_arc) hL_P hx_exp hlogN hY hBβ hMx hN₂x hX_le hkL ht hP_disj hα hβ χ
    have h2 := hNonpr hN2 hk1 hL_NP hx_exp hlogN hY hBβ hMx hN₂x hX_le hkL hβarc ht hP_disj hV_lt1 hα hβ χ
    dsimp only [S_sup]; linarith
  -- Apply `re2_lemma21_parseval`!
  have hP := hParseval hN2 (by linarith) hY hM1 hN₂1 zero_le_one hBβ hX_le hTξ_1 hTM_1
    hLk_band hLk_Z hP_disj hV_lo (hα.toInCoeffClass (by linarith)) hβ S_sup hSsup_nn hSsup
  simp only [one_pow, mul_one] at hP
  -- Bound the three RHS terms of `hP` cleanly!
  have hlog_nn : 0 ≤ Real.log (4 * (M * N₂) + 2) :=
    Real.log_nonneg (by have : 1 ≤ M * N₂ := one_le_mul_of_one_le_of_one_le hM1 hN₂1; linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog4 : Real.log (4 * (M * N₂) + 2) ≤ (C_N + 1) * L := by
    have h1 : 4 * (M * N₂) + 2 ≤ (4 * C_X + 2) * (N : ℝ) := by
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      linarith [hX_le, hN_ge1]
    have hlogC : Real.log (4 * C_X + 2) ≤ L := by
      have h := (le_max_right (200 : ℝ) _).trans hL_log; linarith
    calc Real.log (4 * (M * N₂) + 2)
        ≤ Real.log ((4 * C_X + 2) * (N : ℝ)) := Real.log_le_log (by positivity) h1
      _ = Real.log (4 * C_X + 2) + Real.log (N : ℝ) := Real.log_mul (by positivity) (ne_of_gt hN_pos)
      _ ≤ (C_N + 1) * L := by linarith
  have hlog3 : (Real.log (4 * (M * N₂) + 2)) ^ 3 ≤ (C_N + 1) ^ 3 * L ^ (3 : ℝ) := by
    have h1 := pow_le_pow_left₀ hlog_nn hlog4 3
    rw [mul_pow, ← Real.rpow_natCast L 3] at h1
    simpa using h1
  have hfac4 : (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 ≤ (1 + 3 * C_X) ^ 4 * L ^ (4 * D_ξ) := by
    have h7 : L ^ (7 : ℝ) ≤ T_ξ := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp only [D_ξ]; linarith)
    have hlin : 1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ) ≤ (1 + 3 * C_X) * T_ξ := by
      have hc := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ C_X)
      linarith [hTξ_1, hc]
    have hpow := pow_le_pow_left₀ (by positivity) hlin 4
    rw [mul_pow] at hpow
    have hT4 : T_ξ ^ 4 = L ^ (4 * D_ξ) := by
      dsimp only [T_ξ]
      rw [← Real.rpow_natCast (L ^ D_ξ) 4, ← Real.rpow_mul (le_of_lt hL_pos)]
      congr 1; ring
    rwa [hT4] at hpow
  -- Term 1 (Main):
  have hT1 :
      C_main * L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup ≤
      C_main * (1 + 3 * C_X) ^ 4 * (C_P + C_NP) * B_β ^ 2 * (M * N₂) * Y * L ^ (-A) := by
    have hLpow : L ^ (21 : ℝ) * L ^ (4 * D_ξ) * L ^ (-B_S) = L ^ (-A) := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
      congr 1; dsimp only [D_ξ, B_S]; ring
    calc C_main * L ^ (21 : ℝ) * (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * S_sup
        ≤ C_main * L ^ (21 : ℝ) * ((1 + 3 * C_X) ^ 4 * L ^ (4 * D_ξ)) * S_sup :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac4 (by positivity)) hSsup_nn
      _ = C_main * (1 + 3 * C_X) ^ 4 * (C_P + C_NP) * B_β ^ 2 * (M * N₂) * Y *
            (L ^ (21 : ℝ) * L ^ (4 * D_ξ) * L ^ (-B_S)) := by dsimp only [S_sup]; ring
      _ = C_main * (1 + 3 * C_X) ^ 4 * (C_P + C_NP) * B_β ^ 2 * (M * N₂) * Y * L ^ (-A) := by rw [hLpow]
  -- Term 2 (Tail 1):
  have hT2 :
      C_tail₁ * (M * N₂) * Y * B_β ^ 2 * L ^ (21 : ℝ) * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_ξ ≤
      C_tail₁ * (C_N + 1) ^ 3 * B_β ^ 2 * (M * N₂) * Y * L ^ (-A) := by
    have hLpow : L ^ (21 : ℝ) * L ^ (3 : ℝ) / T_ξ ≤ L ^ (-A) := by
      dsimp only [T_ξ]
      rw [← Real.rpow_add hL_pos, ← Real.rpow_sub hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp only [D_ξ]; linarith)
    calc C_tail₁ * (M * N₂) * Y * B_β ^ 2 * L ^ (21 : ℝ) * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_ξ
        ≤ C_tail₁ * (M * N₂) * Y * B_β ^ 2 * L ^ (21 : ℝ) * ((C_N + 1) ^ 3 * L ^ (3 : ℝ)) / T_ξ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 (by positivity)) (by positivity)
      _ = C_tail₁ * (C_N + 1) ^ 3 * B_β ^ 2 * (M * N₂) * Y * (L ^ (21 : ℝ) * L ^ (3 : ℝ) / T_ξ) := by ring
      _ ≤ C_tail₁ * (C_N + 1) ^ 3 * B_β ^ 2 * (M * N₂) * Y * L ^ (-A) :=
          mul_le_mul_of_nonneg_left hLpow (by positivity)
  -- Term 3 (Tail 2):
  have hT3 :
      C_tail₂ * (M * N₂) * Y * B_β ^ 2 * L ^ (28 : ℝ) *
        (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2 ≤
      C_tail₂ * (1 + 3 * C_X) ^ 4 * (C_N + 1) ^ 3 * B_β ^ 2 * (M * N₂) * Y * L ^ (-A) := by
    have hLpow : L ^ (28 : ℝ) * L ^ (4 * D_ξ) * L ^ (3 : ℝ) / T_M ^ 2 ≤ L ^ (-A) := by
      dsimp only [T_M]
      rw [← Real.rpow_natCast (L ^ D_T) 2, ← Real.rpow_mul (le_of_lt hL_pos),
          ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_sub hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp only [D_ξ, D_T]; push_cast; linarith)
    calc C_tail₂ * (M * N₂) * Y * B_β ^ 2 * L ^ (28 : ℝ) *
            (1 + C_X * (2 * L ^ (7 : ℝ) + T_ξ)) ^ 4 * (Real.log (4 * (M * N₂) + 2)) ^ 3 / T_M ^ 2
        ≤ C_tail₂ * (M * N₂) * Y * B_β ^ 2 * L ^ (28 : ℝ) *
            ((1 + 3 * C_X) ^ 4 * L ^ (4 * D_ξ)) * ((C_N + 1) ^ 3 * L ^ (3 : ℝ)) / T_M ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          have hmul := mul_le_mul hfac4 hlog3 (pow_nonneg hlog_nn 3) (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ C_tail₂ * (M * N₂) * Y * B_β ^ 2 * L ^ (28 : ℝ))
          linarith
      _ = C_tail₂ * (1 + 3 * C_X) ^ 4 * (C_N + 1) ^ 3 * B_β ^ 2 * (M * N₂) * Y *
            (L ^ (28 : ℝ) * L ^ (4 * D_ξ) * L ^ (3 : ℝ) / T_M ^ 2) := by ring
      _ ≤ C_tail₂ * (1 + 3 * C_X) ^ 4 * (C_N + 1) ^ 3 * B_β ^ 2 * (M * N₂) * Y * L ^ (-A) :=
          mul_le_mul_of_nonneg_left hLpow (by positivity)
  have hsum :
      C_main * (1 + 3 * C_X) ^ 4 * (C_P + C_NP) * B_β ^ 2 * (M * N₂) * Y * L ^ (-A) +
      C_tail₁ * (C_N + 1) ^ 3 * B_β ^ 2 * (M * N₂) * Y * L ^ (-A) +
      C_tail₂ * (1 + 3 * C_X) ^ 4 * (C_N + 1) ^ 3 * B_β ^ 2 * (M * N₂) * Y * L ^ (-A) =
      C_RE2 * B_β ^ 2 * (M * N₂) * Y * L ^ (-A) := by
    dsimp only [C_RE2]; ring
  linarith

/-- **Combined `(RE1) + (RE2)` Reflected Bilinear Estimate on `Q_Y_sgn` at `K = 26, A = 5.2`:**
combining the unconditional minor-arc theorem `concreteOmega27_RE1_minor_arc_scaled` with
`concreteOmega27_RE2_major_arc` under `MobiusPNTBound` and `QRHPrimeSumInput θ`:
`‖Q_Y_sgn N M N₂ Y L α β‖ ≤ C_RE * (max 1 B_β) ^ 4 * (M * N₂) * Y * L ^ (-5.2)`. -/
theorem concreteOmega27_RE_combined {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hPNT : MobiusPNTBound) (hQRH : QRHPrimeSumInput θ)
    (C_N C_H C_X B_Mel : ℝ) (hCN : 1 ≤ C_N) (hCH : 0 < C_H) (hCX : 1 ≤ C_X) (hBMel : 0 ≤ B_Mel) :
    ∃ (C_RE L₀ : ℝ), 0 ≤ C_RE ∧ 2 ≤ L₀ ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {M N₂ Y x L B_β : ℝ},
        L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
        0 < Y → 0 ≤ B_β →
        x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
        (N : ℝ) ≤ C_H * (M * N₂) → M * N₂ ≤ C_X * (N : ℝ) →
        ∀ {α β : ℕ → ℂ},
          InMobiusCoeffClass N M (omega27Z L) B_Mel L α →
          InCoeffClass N N₂ (omega27Z L) B_β β →
          ‖Q_Y_sgn N M N₂ Y L α β‖ ≤
            C_RE * (max 1 B_β) ^ 4 * (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by
  obtain ⟨C_RE1, L₁, hC1_nn, hL₁_2, hRE1⟩ := concreteOmega27_RE1_minor_arc_scaled C_N C_H C_X hCN hCH hCX
  obtain ⟨C_RE2, L₂, hC2_nn, _, hRE2⟩ :=
    concreteOmega27_RE2_major_arc hθ hθ1 hPNT hQRH C_N C_X B_Mel (5.2 : ℝ) hCN hCX hBMel (by norm_num)
  refine ⟨C_RE1 + C_RE2, max L₁ L₂, by linarith, hL₁_2.trans (le_max_left _ _), ?_⟩
  intro N hN2 M N₂ Y x L B_β hL hx_exp hlogN hY hBβ hMx hN₂x hN_bd hX_le α β hα hβ
  have hM_nn : 0 ≤ M := by
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L) hx_exp
    have := Real.rpow_nonneg (le_of_lt hx_pos) ((1 : ℝ) / 5)
    linarith
  let B : ℝ := max 1 B_β
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_nn : 0 ≤ B := by linarith
  have hα_B : InCoeffClass N M (omega27Z L) B α := by
    have h1 := hα.toInCoeffClass hM_nn
    exact ⟨h1.1, fun m => (h1.2 m).trans hB1⟩
  have hβ_B : InCoeffClass N N₂ (omega27Z L) B β :=
    ⟨hβ.1, fun n => (hβ.2 n).trans (le_max_right _ _)⟩
  have h1 := hRE1 hN2 ((le_max_left L₁ L₂).trans hL) hx_exp hlogN hY hB_nn hMx hN₂x hN_bd hX_le hα_B hβ_B
  have h2 := hRE2 hN2 ((le_max_right L₁ L₂).trans hL) hx_exp hlogN hY hBβ hMx hN₂x hX_le hα hβ
  have hBβ_le : B_β ^ 2 ≤ B ^ 4 := by
    have hsq : B_β ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [le_max_right (1 : ℝ) B_β]) (le_max_right _ _)
    have h24 : B ^ 2 ≤ B ^ 4 := by
      have hBsq : 1 ≤ B ^ 2 := one_le_pow₀ hB1
      nlinarith
    exact hsq.trans h24
  have hL_pos : 0 < L := by linarith [hL₁_2.trans ((le_max_left L₁ L₂).trans hL)]
  have hN₂_nn : 0 ≤ N₂ := by
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L) hx_exp
    have := Real.rpow_nonneg (le_of_lt hx_pos) ((1 : ℝ) / 5)
    linarith
  have h2' : ‖Q_Y_maj N M N₂ Y L α β‖ ≤ C_RE2 * B ^ 4 * (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by
    refine h2.trans ?_
    have hnn : 0 ≤ (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBβ_le hC2_nn) hnn
    linarith
  have htri := norm_le_norm_add_norm_sub' (Q_Y_sgn N M N₂ Y L α β) (Q_Y_maj N M N₂ Y L α β)
  dsimp only [B] at h1 h2'
  linarith

/-- **Unit-Amplitude Specialization (`B_β = 1`) of `concreteOmega27_RE_combined`:**
for `α ∈ InMobiusCoeffClass N M (omega27Z L) B_Mel L` and `β ∈ InCoeffClass N N₂ (omega27Z L) 1`:
`‖Q_Y_sgn N M N₂ Y L α β‖ ≤ C_RE * (M * N₂) * Y * L ^ (-5.2)`. -/
theorem concreteOmega27_RE_combined_unit {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hPNT : MobiusPNTBound) (hQRH : QRHPrimeSumInput θ)
    (C_N C_H C_X B_Mel : ℝ) (hCN : 1 ≤ C_N) (hCH : 0 < C_H) (hCX : 1 ≤ C_X) (hBMel : 0 ≤ B_Mel) :
    ∃ (C_RE L₀ : ℝ), 0 ≤ C_RE ∧ 2 ≤ L₀ ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {M N₂ Y x L : ℝ},
        L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
        0 < Y →
        x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
        (N : ℝ) ≤ C_H * (M * N₂) → M * N₂ ≤ C_X * (N : ℝ) →
        ∀ {α β : ℕ → ℂ},
          InMobiusCoeffClass N M (omega27Z L) B_Mel L α →
          InCoeffClass N N₂ (omega27Z L) 1 β →
          ‖Q_Y_sgn N M N₂ Y L α β‖ ≤
            C_RE * (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by
  obtain ⟨C_RE, L₀, hC_nn, hL₀_2, hRE⟩ :=
    concreteOmega27_RE_combined hθ hθ1 hPNT hQRH C_N C_H C_X B_Mel hCN hCH hCX hBMel
  refine ⟨C_RE, L₀, hC_nn, hL₀_2, ?_⟩
  intro N hN2 M N₂ Y x L hL hx_exp hlogN hY hMx hN₂x hN_bd hX_le α β hα hβ
  simpa using hRE hN2 hL hx_exp hlogN hY zero_le_one hMx hN₂x hN_bd hX_le hα hβ

end FinalRE2Assembly

end

end ConcreteOmega27RE2

#print axioms ConcreteOmega27RE2.re2_region2_card_exp_bound
#print axioms ConcreteOmega27RE2.re2_SA_mellin_integral_rep
#print axioms ConcreteOmega27RE2.re2_SA_mellin_dyadic_sq_le
#print axioms ConcreteOmega27RE2.re2_principal_term_bound
#print axioms ConcreteOmega27RE2.re2_nonprincipal_sum_bound
#print axioms ConcreteOmega27RE2.concreteOmega27_RE2_major_arc
#print axioms ConcreteOmega27RE2.concreteOmega27_RE_combined
#print axioms ConcreteOmega27RE2.concreteOmega27_RE_combined_unit
