import UnmodifiedEdgeContraction

/-!
# Discharged Proposition 4.4 at `K = 26` (`Ω(N - p) = 27`)

This module discharges ALL remaining operator-norm, Schur, geometric-kernel, punctured-band, and
parameter-budget assumptions of `LowRank.proposition44_reflected_MR_walk_bound` at the paper's
concrete `K = 26` (`Ω(N - p) = 27`, `E_mom = 5.75`, `G = 5.8`, `A₀ = 7`, `C_* = 48`) parameters:

1. **Section 1 (Unconditional Schur Parameters):** For every `0 < ρ < 1`, constructs
   `ϑ = ρ^(1/8)` and `v₀ = (ρ^(1/8) * (1 - ρ^(1/4)))⁻¹` proving `hschur` unconditionally for
   all `R ≥ 1` and `j : Fin (2 * R + 1)`.
2. **Section 2 (Geometric Kernel Row & Column Bounds):** From the determinant-fiber count
   `#{z' ∈ D.Z_box | det2 z z' = m} ≤ C_det` (automatically `C_det = 16` via
   `card_det2_eq_of_refPositionOK_le_16` when `D.Z_box` lies in a reflected position box), proves
   ALL FOUR geometric kernel bounds `hKgeom_fwd`, `hKgeom_adj`, `hKz_row`, and `hKz_col` with
   `K_geom_row = C_det * M_ψ₀^2 * M_ψ₁ * (1 + 5 * R_ψ₁ * D.Y * M_arc)`.
3. **Section 3 (Punctured-Band Measure Bounds):** From `1/2 ≤ V_i ≤ 1`,
   `∑_{p ∈ P_i} (p + 1)⁻¹ ≤ V_i`, and `4 * (2 R + 1) ≤ p_min`, automatically derives `hbp_lt`,
   `Δ_atom = 4 / p_min`, `S_band = 1 + 2 * (2 R + 1) / p_min`, `S_tot = 2 K`, and
   `B_init = S_band ^ (K * (J + 1)) ≤ exp 1`.
4. **Section 4 (Elementary Asymptotic Thresholds):** Self-contained `rpow`/`log`/`exp` threshold
   lemmas without `Filter.Tendsto` overhead.
5. **Section 5 (Concrete `K = 26` Budget Discharging):** Proves explicit large-`L` thresholds
   simultaneously discharging `hbudget` (`B₀ + B_ind + B_arc ≤ L^(-5.8)` → derives `hUnmod` via
   `symO_unmodified_contraction`), `hBO_le`, `hHigh_pref`, `hq_half`, `hHigh_budget`,
   `hEmem_budget`, and `hLow_budget` at `K = 26`, `η = 0.495`, `b = 0.498`, `γ_M = 0.996`,
   `a_min = 0.001`, `a_max = 0.002`, `A₀ = 7`, `G = 5.8`, `E_mom = 5.75`, `C_* = 48`, `β = e`.
6. **Section 6 (Discharged Proposition 4.4 & Single-Dyad `hroot_le`):** Assembles
   `proposition44_discharged_omega27`, `proposition44_discharged_omega27_refPositionOK`, and
   `operator_root_sum_discharged_omega27` feeding directly into
   `ReflectedOperatorWalkMoment.DyadOperatorData.operator_discharge_hroot_le_omega27`.
-/

namespace Goldbach.ReturnMomentHistory.Proposition44Discharged

open scoped BigOperators InnerProductSpace
open MeasureTheory
open Goldbach.ReturnMomentOperatorBounds
open Goldbach.ReturnMomentHistory
open Goldbach.ReturnMomentHistory.SlotExpansion
open Goldbach.ReturnMomentHistory.HighRank
open Goldbach.ReturnMomentHistory.FirstExcess
open Goldbach.ReturnMomentHistory.LowRank
open Goldbach.ReturnMomentHistory.UnmodifiedEdge
open ReflectedOperatorWalkMoment
open RootFiberWalk
open RootCountAndLineEquidist
open RootToIntegral2R
open Proposition45OneEdge
open Lemma31AndCor32Concrete
open GoodStateAndLatticeBox

noncomputable section

/-! ## Section 1: Unconditional Schur Parameter Construction (`hschur`) -/

section SchurParameters

/-- Unconditional Schur parameter `ϑ = ρ^(1/8) ∈ (0, 1)` for `0 < ρ < 1` (`paper/main.tex` line 654). -/
def schurTheta (ρ : ℝ) (hρ0 : 0 < ρ) : ℝˣ :=
  Units.mk0 (ρ ^ ((1 : ℝ) / 8)) (ne_of_gt (Real.rpow_pos_of_pos hρ0 _))

/-- Unconditional Schur weight base `v₀ = (ρ^(1/8) * (1 - ρ^(1/4)))⁻¹ > 1` for `0 < ρ < 1`. -/
def schurV0 (ρ : ℝ) : ℝ :=
  (ρ ^ ((1 : ℝ) / 8) * (1 - ρ ^ ((1 : ℝ) / 4)))⁻¹

lemma schurTheta_val (ρ : ℝ) (hρ0 : 0 < ρ) :
    ((schurTheta ρ hρ0 : ℝˣ) : ℝ) = ρ ^ ((1 : ℝ) / 8) := rfl

lemma schurTheta_inv_val (ρ : ℝ) (hρ0 : 0 < ρ) :
    (((schurTheta ρ hρ0)⁻¹ : ℝˣ) : ℝ) = (ρ ^ ((1 : ℝ) / 8))⁻¹ := rfl

lemma schurTheta_pos (ρ : ℝ) (hρ0 : 0 < ρ) :
    0 < ((schurTheta ρ hρ0 : ℝˣ) : ℝ) :=
  Real.rpow_pos_of_pos hρ0 _

lemma schurTheta_abs_lt_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    |((schurTheta ρ hρ0 : ℝˣ) : ℝ)| < 1 := by
  rw [schurTheta_val, abs_of_pos (Real.rpow_pos_of_pos hρ0 _)]
  exact Real.rpow_lt_one (le_of_lt hρ0) hρ1 (by norm_num)

lemma schurV0_ge_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    1 ≤ schurV0 ρ := by
  unfold schurV0
  have h1 : 0 < ρ ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hρ0 _
  have h1_lt : ρ ^ ((1 : ℝ) / 8) < 1 := Real.rpow_lt_one (le_of_lt hρ0) hρ1 (by norm_num)
  have h2_lt : ρ ^ ((1 : ℝ) / 4) < 1 := Real.rpow_lt_one (le_of_lt hρ0) hρ1 (by norm_num)
  have h2_pos : 0 < ρ ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hρ0 _
  have hprod_pos : 0 < ρ ^ ((1 : ℝ) / 8) * (1 - ρ ^ ((1 : ℝ) / 4)) := mul_pos h1 (by linarith)
  have hprod_le : ρ ^ ((1 : ℝ) / 8) * (1 - ρ ^ ((1 : ℝ) / 4)) ≤ 1 := by
    have : ρ ^ ((1 : ℝ) / 8) * (1 - ρ ^ ((1 : ℝ) / 4)) ≤ 1 * 1 :=
      mul_le_mul (le_of_lt h1_lt) (by linarith) (by linarith) zero_le_one
    linarith
  exact one_le_inv₀ hprod_pos |>.mpr hprod_le

lemma vertexMult_ge_half {R : ℕ} (hR : 1 ≤ R) (j : Fin (2 * R + 1)) :
    (1 : ℝ) / 2 ≤ vertexMult R j := by
  unfold vertexMult
  have hlt : j.1 < 2 * R + 1 := j.2
  by_cases h0 : 0 < j.1
  · by_cases h1 : j.1 < 2 * R
    · rw [if_pos h0, if_pos h1]; norm_num
    · rw [if_pos h0, if_neg h1]; norm_num
  · have h1 : j.1 < 2 * R := by omega
    rw [if_neg h0, if_pos h1]; norm_num

lemma eta'_abs_le_one {K J : ℕ} (D : DyadOperatorData K J) {R : ℕ} (j : Fin (2 * R + 1)) :
    |D.eta' R j| ≤ 1 := by
  unfold DyadOperatorData.eta'
  have h0 : 0 < D.ρ ^ vertexMult R j := Real.rpow_pos_of_pos D.hρ0 _
  have h1 : D.ρ ^ vertexMult R j ≤ 1 :=
    Real.rpow_le_one (le_of_lt D.hρ0) D.hρ1 (vertexMult_nonneg R j)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **Unconditional Schur Inequality (`hschur`):**
for any active dyad `D` with `0 < D.ρ < 1` and any `R ≥ 1`, choosing `ϑ = schurTheta D.ρ D.hρ0`
and `v₀ = schurV0 D.ρ` satisfies `|1 - D.eta' R j| * |ϑ⁻¹|^2 + |D.eta' R j| * |ϑ⁻¹| / v₀ ≤ 1`
for every step `j : Fin (2 * R + 1)`! -/
theorem schur_condition_holds {K J : ℕ} (D : DyadOperatorData K J) (hρ1 : D.ρ < 1)
    {R : ℕ} (hR : 1 ≤ R) (j : Fin (2 * R + 1)) :
    |1 - D.eta' R j| * |(((schurTheta D.ρ D.hρ0)⁻¹ : ℝˣ) : ℝ)| ^ 2 +
      |D.eta' R j| * |(((schurTheta D.ρ D.hρ0)⁻¹ : ℝˣ) : ℝ)| / schurV0 D.ρ ≤ 1 := by
  have hρ0 : 0 < D.ρ := D.hρ0
  have h18_pos : 0 < D.ρ ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hρ0 _
  have h14_pos : 0 < D.ρ ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hρ0 _
  have h14_lt : D.ρ ^ ((1 : ℝ) / 4) < 1 := Real.rpow_lt_one (le_of_lt hρ0) hρ1 (by norm_num)
  have h1m_eq : 1 - D.eta' R j = D.ρ ^ vertexMult R j := by
    unfold DyadOperatorData.eta'; ring
  have h1m_pos : 0 < 1 - D.eta' R j := by rw [h1m_eq]; exact Real.rpow_pos_of_pos hρ0 _
  have h1m_le : |1 - D.eta' R j| ≤ D.ρ ^ ((1 : ℝ) / 2) := by
    rw [abs_of_pos h1m_pos, h1m_eq]
    exact Real.rpow_le_rpow_of_exponent_ge hρ0 (le_of_lt hρ1) (vertexMult_ge_half hR j)
  have hinv_abs : |(((schurTheta D.ρ hρ0)⁻¹ : ℝˣ) : ℝ)| = (D.ρ ^ ((1 : ℝ) / 8))⁻¹ := by
    rw [schurTheta_inv_val, abs_of_pos (inv_pos.mpr h18_pos)]
  have hsq_eq : ((D.ρ ^ ((1 : ℝ) / 8))⁻¹) ^ 2 = (D.ρ ^ ((1 : ℝ) / 4))⁻¹ := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hρ0)]
    norm_num
  have hprod1 : D.ρ ^ ((1 : ℝ) / 2) * (D.ρ ^ ((1 : ℝ) / 4))⁻¹ = D.ρ ^ ((1 : ℝ) / 4) := by
    rw [mul_inv_eq_iff_eq_mul₀ (ne_of_gt h14_pos), ← Real.rpow_add hρ0]
    norm_num
  have hterm1 : |1 - D.eta' R j| * |(((schurTheta D.ρ hρ0)⁻¹ : ℝˣ) : ℝ)| ^ 2 ≤ D.ρ ^ ((1 : ℝ) / 4) := by
    calc
      |1 - D.eta' R j| * |(((schurTheta D.ρ hρ0)⁻¹ : ℝˣ) : ℝ)| ^ 2
          = |1 - D.eta' R j| * (D.ρ ^ ((1 : ℝ) / 4))⁻¹ := by rw [hinv_abs, hsq_eq]
      _ ≤ D.ρ ^ ((1 : ℝ) / 2) * (D.ρ ^ ((1 : ℝ) / 4))⁻¹ :=
          mul_le_mul_of_nonneg_right h1m_le (inv_nonneg.mpr (le_of_lt h14_pos))
      _ = D.ρ ^ ((1 : ℝ) / 4) := hprod1
  have hterm2 : |D.eta' R j| * |(((schurTheta D.ρ hρ0)⁻¹ : ℝˣ) : ℝ)| / schurV0 D.ρ ≤
      1 - D.ρ ^ ((1 : ℝ) / 4) := by
    rw [hinv_abs]
    have hv0_pos : 0 < schurV0 D.ρ := lt_of_lt_of_le zero_lt_one (schurV0_ge_one hρ0 hρ1)
    have hdiv_eq : (D.ρ ^ ((1 : ℝ) / 8))⁻¹ / schurV0 D.ρ = 1 - D.ρ ^ ((1 : ℝ) / 4) := by
      unfold schurV0
      rw [div_inv_eq_mul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt h18_pos), one_mul]
    calc
      |D.eta' R j| * (D.ρ ^ ((1 : ℝ) / 8))⁻¹ / schurV0 D.ρ
          = |D.eta' R j| * ((D.ρ ^ ((1 : ℝ) / 8))⁻¹ / schurV0 D.ρ) := by ring
      _ = |D.eta' R j| * (1 - D.ρ ^ ((1 : ℝ) / 4)) := by rw [hdiv_eq]
      _ ≤ 1 * (1 - D.ρ ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right (eta'_abs_le_one D j) (by linarith)
      _ = 1 - D.ρ ^ ((1 : ℝ) / 4) := one_mul _
  linarith

end SchurParameters

/-! ## Section 2: Geometric Kernel Row & Column Bounds (`hKgeom_fwd`, `hKgeom_adj`, `hKz_row`, `hKz_col`) -/

section GeometricKernelBounds

variable {K J : ℕ} (D : DyadOperatorData K J)

/-- When every `z ∈ D.Z_box` lies in a single reflected position box `refPositionOK` at some
`p3 ∈ box3`, every determinant fiber `det2 z z' = m` has cardinality `≤ 16`. -/
lemma det_card_le_16_of_refPositionOK
    (hZ_ref : ∃ p3 ∈ box3, ∀ z ∈ D.Z_box, refPositionOK (D.N : ℝ) D.U D.V z p3) :
    ∀ z ∈ D.Z_box, ∀ m : ℤ, ((D.Z_box.filter (fun z' => det2 z z' = m)).card : ℝ) ≤ 16 := by
  classical
  rcases hZ_ref with ⟨p3, hp3, hall⟩
  intro z hz m
  have hsub : D.Z_box.filter (fun z' => det2 z z' = m) ⊆
      D.Z_box.filter (fun z' => refPositionOK (D.N : ℝ) D.U D.V z' p3 ∧ det2 z z' = m) := by
    intro z' hz'
    have h := Finset.mem_filter.mp hz'
    exact Finset.mem_filter.mpr ⟨h.1, hall z' h.1, h.2⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (card_det2_eq_of_refPositionOK_le_16 D hp3 hz (hall z hz) m)

/-- **Unified Geometric Kernel Row & Column Bound:**
from the determinant-fiber bound `#{z' ∈ D.Z_box | det2 z z' = m} ≤ C_det` and the major-arc
split `D.K_arc n = 1_{n = 0} - K_maj n`, proves both forward (`fwd = true`) and adjoint
(`fwd = false`) `z'`-sums are bounded by `C_det * M_ψ₀^2 * M_ψ₁ * (1 + 5 * R_ψ₁ * D.Y * M_arc)`. -/
theorem geom_kernel_sum_le_of_det_card
    (K_maj : ℤ → ℝ) (hKarc_split : ∀ n : ℤ, D.K_arc n = (if n = 0 then (1 : ℝ) else 0) - K_maj n)
    {C_det R_ψ₁ M_ψ₀ M_ψ₁ M_arc : ℝ} (hCdet : 0 ≤ C_det) (hY : 1 ≤ D.Y) (hRψ₁ : 1 ≤ R_ψ₁)
    (hψ₀ : ∀ t, |D.ψ₀ t| ≤ M_ψ₀) (hψ₁ : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (hψ₁_supp : ∀ t : ℝ, R_ψ₁ < |t| → D.ψ₁ t = 0)
    (hKmaj : ∀ n : ℤ, |K_maj n| ≤ M_arc)
    (hdet : ∀ z ∈ D.Z_box, ∀ m : ℤ, ((D.Z_box.filter (fun z' => det2 z z' = m)).card : ℝ) ≤ C_det)
    (fwd : Bool) (z : {z : ℤ × ℤ // z ∈ D.Z_box}) {Dval : ℕ} (hD : D.d₀ ≤ (Dval : ℝ))
    (bval aval : ℕ) :
    ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
      (if (Dval : ℤ) ∣ (if fwd then det2 z.1 z'.1 else det2 z'.1 z.1) then
        |(D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
          D.ψ₁ ((((if fwd then det2 z.1 z'.1 else det2 z'.1 z.1) / (Dval : ℤ) : ℤ) : ℝ) / D.Y) *
          D.K_arc ((if fwd then det2 z.1 z'.1 else det2 z'.1 z.1) / (Dval : ℤ) - (bval : ℤ) + (aval : ℤ))|
       else 0) ≤
    C_det * M_ψ₀ ^ 2 * M_ψ₁ * (1 + 5 * R_ψ₁ * D.Y * M_arc) := by
  classical
  have hY_pos : 0 < D.Y := lt_of_lt_of_le zero_lt_one hY
  have hD_pos : (0 : ℝ) < (Dval : ℝ) := lt_of_lt_of_le D.hd₀_pos hD
  have hM0_nn : 0 ≤ M_ψ₀ := (abs_nonneg _).trans (hψ₀ 0)
  have hM1_nn : 0 ≤ M_ψ₁ := (abs_nonneg _).trans (hψ₁ 0)
  have hMarc_nn : 0 ≤ M_arc := (abs_nonneg _).trans (hKmaj 0)
  have hd0_le : D.d₀ / (Dval : ℝ) ≤ 1 := (div_le_one hD_pos).mpr hD
  have hψ0_sq : (D.d₀ / (Dval : ℝ)) * |D.ψ₀ ((aval : ℝ) / D.Y)| * |D.ψ₀ ((bval : ℝ) / D.Y)| ≤ M_ψ₀ ^ 2 := by
    calc
      (D.d₀ / (Dval : ℝ)) * |D.ψ₀ ((aval : ℝ) / D.Y)| * |D.ψ₀ ((bval : ℝ) / D.Y)|
          ≤ 1 * M_ψ₀ * M_ψ₀ :=
            mul_le_mul (mul_le_mul hd0_le (hψ₀ _) (abs_nonneg _) zero_le_one) (hψ₀ _) (abs_nonneg _) (by linarith)
      _ = M_ψ₀ ^ 2 := by ring
  -- Reindex from `{z' // z' ∈ D.Z_box}` to `D.Z_box`
  have hsum_box :
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        (if (Dval : ℤ) ∣ (if fwd then det2 z.1 z'.1 else det2 z'.1 z.1) then
          |(D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
            D.ψ₁ ((((if fwd then det2 z.1 z'.1 else det2 z'.1 z.1) / (Dval : ℤ) : ℤ) : ℝ) / D.Y) *
            D.K_arc ((if fwd then det2 z.1 z'.1 else det2 z'.1 z.1) / (Dval : ℤ) - (bval : ℤ) + (aval : ℤ))|
         else 0) =
      ∑ z' ∈ D.Z_box,
        (if (Dval : ℤ) ∣ (if fwd then det2 z.1 z' else det2 z' z.1) then
          |(D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
            D.ψ₁ ((((if fwd then det2 z.1 z' else det2 z' z.1) / (Dval : ℤ) : ℤ) : ℝ) / D.Y) *
            D.K_arc ((if fwd then det2 z.1 z' else det2 z' z.1) / (Dval : ℤ) - (bval : ℤ) + (aval : ℤ))|
         else 0) :=
    Finset.sum_bij (fun z' _ => z'.1) (fun z' _ => z'.2) (fun _ _ _ _ h => Subtype.ext h)
      (fun z' hz' => ⟨⟨z', hz'⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  rw [hsum_box]
  let m0 : ℤ := if fwd then (Dval : ℤ) * ((bval : ℤ) - (aval : ℤ)) else -((Dval : ℤ) * ((bval : ℤ) - (aval : ℤ)))
  have hpt : ∀ z' ∈ D.Z_box,
      (if (Dval : ℤ) ∣ (if fwd then det2 z.1 z' else det2 z' z.1) then
        |(D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
          D.ψ₁ ((((if fwd then det2 z.1 z' else det2 z' z.1) / (Dval : ℤ) : ℤ) : ℝ) / D.Y) *
          D.K_arc ((if fwd then det2 z.1 z' else det2 z' z.1) / (Dval : ℤ) - (bval : ℤ) + (aval : ℤ))|
       else 0) ≤
      (if det2 z.1 z' = m0 then M_ψ₀ ^ 2 * M_ψ₁ else 0) +
      (if (Dval : ℤ) ∣ det2 z.1 z' ∧ |((det2 z.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y then
        M_ψ₀ ^ 2 * M_ψ₁ * M_arc else 0) := by
    intro z' _
    by_cases hdvd : (Dval : ℤ) ∣ (if fwd then det2 z.1 z' else det2 z' z.1)
    · rw [if_pos hdvd]
      have hdvd_z : (Dval : ℤ) ∣ det2 z.1 z' := by
        cases fwd
        · simp only [Bool.false_eq_true, ↓reduceIte] at hdvd
          have hneg : det2 z' z.1 = -det2 z.1 z' := by unfold det2; ring
          rw [hneg, dvd_neg] at hdvd; exact hdvd
        · simpa using hdvd
      set detv : ℤ := if fwd then det2 z.1 z' else det2 z' z.1
      set t' : ℤ := detv / (Dval : ℤ)
      have hdiv_abs : |(t' : ℝ)| = |((det2 z.1 z' / (Dval : ℤ) : ℤ) : ℝ)| := by
        dsimp only [t', detv]; cases fwd
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hneg : det2 z' z.1 = -det2 z.1 z' := by unfold det2; ring
          rw [hneg, Int.neg_ediv_of_dvd hdvd_z, Int.cast_neg, abs_neg]
        · simp
      by_cases hbd : |((det2 z.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y
      · have hK_tri : |D.K_arc (t' - (bval : ℤ) + (aval : ℤ))| ≤
            (if t' - (bval : ℤ) + (aval : ℤ) = 0 then (1 : ℝ) else 0) + M_arc := by
          rw [hKarc_split]
          calc
            |(if t' - (bval : ℤ) + (aval : ℤ) = 0 then (1 : ℝ) else 0) - K_maj _|
                ≤ |(if t' - (bval : ℤ) + (aval : ℤ) = 0 then (1 : ℝ) else 0)| + |K_maj _| := abs_sub _ _
            _ ≤ (if t' - (bval : ℤ) + (aval : ℤ) = 0 then (1 : ℝ) else 0) + M_arc := by
                have habs : |(if t' - (bval : ℤ) + (aval : ℤ) = 0 then (1 : ℝ) else 0)| =
                    if t' - (bval : ℤ) + (aval : ℤ) = 0 then (1 : ℝ) else 0 := by
                  split_ifs <;> norm_num
                rw [habs]; exact add_le_add le_rfl (hKmaj _)
        have hbase : |(D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
            D.ψ₁ ((t' : ℝ) / D.Y)| ≤ M_ψ₀ ^ 2 * M_ψ₁ := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos D.hd₀_pos hD_pos)]
          exact mul_le_mul hψ0_sq (hψ₁ _) (abs_nonneg _) (sq_nonneg _)
        have hstep : |(D.d₀ / (Dval : ℝ)) * D.ψ₀ ((aval : ℝ) / D.Y) * D.ψ₀ ((bval : ℝ) / D.Y) *
            D.ψ₁ ((t' : ℝ) / D.Y) * D.K_arc (t' - (bval : ℤ) + (aval : ℤ))| ≤
            (M_ψ₀ ^ 2 * M_ψ₁) * ((if t' - (bval : ℤ) + (aval : ℤ) = 0 then (1 : ℝ) else 0) + M_arc) := by
          rw [abs_mul]
          exact mul_le_mul hbase hK_tri (abs_nonneg _) (by positivity)
        have hind_le : (M_ψ₀ ^ 2 * M_ψ₁) * (if t' - (bval : ℤ) + (aval : ℤ) = 0 then (1 : ℝ) else 0) ≤
            if det2 z.1 z' = m0 then M_ψ₀ ^ 2 * M_ψ₁ else 0 := by
          by_cases hz0 : t' - (bval : ℤ) + (aval : ℤ) = 0
          · rw [if_pos hz0, mul_one]
            have ht'_eq : t' = (bval : ℤ) - (aval : ℤ) := by linarith
            have hdetv_eq : detv = (Dval : ℤ) * ((bval : ℤ) - (aval : ℤ)) := by
              rw [← ht'_eq, Int.mul_ediv_cancel' hdvd]
            have hm0_eq : det2 z.1 z' = m0 := by
              dsimp only [m0, detv] at hdetv_eq ⊢
              cases fwd
              · simp only [Bool.false_eq_true, ↓reduceIte] at hdetv_eq ⊢
                have hneg : det2 z' z.1 = -det2 z.1 z' := by unfold det2; ring
                linarith
              · simpa using hdetv_eq
            rw [if_pos hm0_eq]
          · rw [if_neg hz0, mul_zero]; split_ifs <;> positivity
        conv_rhs => arg 2; rw [if_pos ⟨hdvd_z, hbd⟩]
        linarith
      · push Not at hbd
        have hgt : R_ψ₁ < |(t' : ℝ) / D.Y| := by
          rw [abs_div, abs_of_pos hY_pos, hdiv_abs, lt_div_iff₀ hY_pos]; exact hbd
        rw [hψ₁_supp _ hgt]
        simp only [mul_zero, zero_mul, abs_zero]
        exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
    · rw [if_neg hdvd]
      exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  have hsum1 :
      ∑ z' ∈ D.Z_box, (if det2 z.1 z' = m0 then M_ψ₀ ^ 2 * M_ψ₁ else 0) ≤
        C_det * (M_ψ₀ ^ 2 * M_ψ₁) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hdet z.1 z.2 m0) (by positivity)
  have hsum2 :
      ∑ z' ∈ D.Z_box,
        (if (Dval : ℤ) ∣ det2 z.1 z' ∧ |((det2 z.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y then
          M_ψ₀ ^ 2 * M_ψ₁ * M_arc else 0) ≤
      (5 * C_det * R_ψ₁ * D.Y) * (M_ψ₀ ^ 2 * M_ψ₁ * M_arc) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    let S := D.Z_box.filter (fun z' => (Dval : ℤ) ∣ det2 z.1 z' ∧
      |((det2 z.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y)
    let N_t : ℕ := Nat.ceil (R_ψ₁ * D.Y)
    let I_t : Finset ℤ := Finset.Icc (-(N_t : ℤ)) (N_t : ℤ)
    have hmap : ∀ z' ∈ S, det2 z.1 z' / (Dval : ℤ) ∈ I_t := by
      intro z' hz'
      have h1 : |((det2 z.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ (N_t : ℝ) :=
        (Finset.mem_filter.mp hz').2.2.trans (Nat.le_ceil _)
      have h2 : |det2 z.1 z' / (Dval : ℤ)| ≤ (N_t : ℤ) := by exact_mod_cast h1
      exact Finset.mem_Icc.mpr (abs_le.mp h2)
    have hcard_eq : (S.card : ℝ) = ∑ t' ∈ I_t, ((S.filter (fun z' => det2 z.1 z' / (Dval : ℤ) = t')).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun z' => det2 z.1 z' / (Dval : ℤ)) hmap]
      refine Finset.sum_congr rfl (fun t' _ => ?_)
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    have hfib_le : ∀ t' ∈ I_t, ((S.filter (fun z' => det2 z.1 z' / (Dval : ℤ) = t')).card : ℝ) ≤ C_det := by
      intro t' _
      have hsub : S.filter (fun z' => det2 z.1 z' / (Dval : ℤ) = t') ⊆
          D.Z_box.filter (fun z' => det2 z.1 z' = (Dval : ℤ) * t') := by
        intro z' hz'
        have h1 := Finset.mem_filter.mp hz'
        have h2 := Finset.mem_filter.mp h1.1
        exact Finset.mem_filter.mpr ⟨h2.1, by rw [← h1.2, Int.mul_ediv_cancel' h2.2.1]⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hdet z.1 z.2 ((Dval : ℤ) * t'))
    have hRY_ge1 : 1 ≤ R_ψ₁ * D.Y := by
      have := mul_le_mul hRψ₁ hY zero_le_one (by linarith); linarith
    have hIt_card : (I_t.card : ℝ) ≤ 5 * R_ψ₁ * D.Y := by
      have hcard : I_t.card = 2 * N_t + 1 := by dsimp only [I_t]; rw [Int.card_Icc]; omega
      have hNt_le : (N_t : ℝ) ≤ R_ψ₁ * D.Y + 1 := le_of_lt (Nat.ceil_lt_add_one (by linarith))
      rw [hcard]; push_cast; linarith
    calc
      (S.card : ℝ) = ∑ t' ∈ I_t, ((S.filter (fun z' => det2 z.1 z' / (Dval : ℤ) = t')).card : ℝ) := hcard_eq
      _ ≤ ∑ _t' ∈ I_t, C_det := Finset.sum_le_sum hfib_le
      _ = (I_t.card : ℝ) * C_det := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * R_ψ₁ * D.Y) * C_det := mul_le_mul_of_nonneg_right hIt_card hCdet
      _ = 5 * C_det * R_ψ₁ * D.Y := by ring
  calc
    ∑ z' ∈ D.Z_box, _ ≤
        ∑ z' ∈ D.Z_box, ((if det2 z.1 z' = m0 then M_ψ₀ ^ 2 * M_ψ₁ else 0) +
          (if (Dval : ℤ) ∣ det2 z.1 z' ∧ |((det2 z.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y then
            M_ψ₀ ^ 2 * M_ψ₁ * M_arc else 0)) := Finset.sum_le_sum hpt
    _ = (∑ z' ∈ D.Z_box, if det2 z.1 z' = m0 then M_ψ₀ ^ 2 * M_ψ₁ else 0) +
        (∑ z' ∈ D.Z_box, if (Dval : ℤ) ∣ det2 z.1 z' ∧ |((det2 z.1 z' / (Dval : ℤ) : ℤ) : ℝ)| ≤ R_ψ₁ * D.Y then
          M_ψ₀ ^ 2 * M_ψ₁ * M_arc else 0) := Finset.sum_add_distrib
    _ ≤ C_det * (M_ψ₀ ^ 2 * M_ψ₁) + (5 * C_det * R_ψ₁ * D.Y) * (M_ψ₀ ^ 2 * M_ψ₁ * M_arc) :=
        add_le_add hsum1 hsum2
    _ = C_det * M_ψ₀ ^ 2 * M_ψ₁ * (1 + 5 * R_ψ₁ * D.Y * M_arc) := by ring

/-- Discharges `hKgeom_fwd` of `LowRank.proposition44_reflected_MR_walk_bound`. -/
theorem pureGeomKernel_fwd_row_sum_le
    (K_maj : ℤ → ℝ) (hKarc_split : ∀ n : ℤ, D.K_arc n = (if n = 0 then (1 : ℝ) else 0) - K_maj n)
    {C_det R_ψ₁ M_ψ₀ M_ψ₁ M_arc : ℝ} (hCdet : 0 ≤ C_det) (hY : 1 ≤ D.Y) (hRψ₁ : 1 ≤ R_ψ₁)
    (hψ₀ : ∀ t, |D.ψ₀ t| ≤ M_ψ₀) (hψ₁ : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (hψ₁_supp : ∀ t : ℝ, R_ψ₁ < |t| → D.ψ₁ t = 0)
    (hKmaj : ∀ n : ℤ, |K_maj n| ≤ M_arc)
    (hdet : ∀ z ∈ D.Z_box, ∀ m : ℤ, ((D.Z_box.filter (fun z' => det2 z z' = m)).card : ℝ) ≤ C_det)
    (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
    (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
    (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j) :
    ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
      |D.pureGeomKernel (z, p') (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc))| ≤
    C_det * M_ψ₀ ^ 2 * M_ψ₁ * (1 + 5 * R_ψ₁ * D.Y * M_arc) := by
  classical
  have hM0_nn : 0 ≤ M_ψ₀ := (abs_nonneg _).trans (hψ₀ 0)
  have hM1_nn : 0 ≤ M_ψ₁ := (abs_nonneg _).trans (hψ₁ 0)
  have hMarc_nn : 0 ≤ M_arc := (abs_nonneg _).trans (hKmaj 0)
  by_cases hD : D.d₀ ≤ (D.D_of_list p' : ℝ)
  · have hbound := geom_kernel_sum_le_of_det_card D K_maj hKarc_split hCdet hY hRψ₁
      hψ₀ hψ₁ hψ₁_supp hKmaj hdet true z hD (D.b_of_list p')
      (D.a_of_list (replaceLastList D p' a_vec (fun i j => ha i j.castSucc)))
    refine (Finset.sum_le_sum (fun z' _ => ?_)).trans hbound
    unfold DyadOperatorData.pureGeomKernel; dsimp only; simp only [↓reduceIte]
    by_cases hc : D.EdgeCompat p' (replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) ∧
        (D.D_of_list p' : ℤ) ∣ ReflectedBlockConjugacy.det2 z.1 z'.1 ∧ D.d₀ ≤ (D.D_of_list p' : ℝ) ∧
        (D.D_of_list p' : ℝ) < 2 * D.d₀
    · rw [if_pos hc, if_pos (show (D.D_of_list p' : ℤ) ∣ det2 z.1 z'.1 from hc.2.1)]; exact le_rfl
    · rw [if_neg hc, abs_zero]
      by_cases hd : (D.D_of_list p' : ℤ) ∣ det2 z.1 z'.1
      · rw [if_pos hd]; exact abs_nonneg _
      · rw [if_neg hd]
  · have h0 : ∀ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z, p') (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc))| = 0 := by
      intro z'; unfold DyadOperatorData.pureGeomKernel; dsimp only
      rw [if_neg (fun hc => hD hc.2.2.1), abs_zero]
    rw [Finset.sum_eq_zero (fun z' _ => h0 z')]; positivity

/-- Discharges `hKgeom_adj` of `LowRank.proposition44_reflected_MR_walk_bound`. -/
theorem pureGeomKernel_adj_col_sum_le
    (K_maj : ℤ → ℝ) (hKarc_split : ∀ n : ℤ, D.K_arc n = (if n = 0 then (1 : ℝ) else 0) - K_maj n)
    {C_det R_ψ₁ M_ψ₀ M_ψ₁ M_arc : ℝ} (hCdet : 0 ≤ C_det) (hY : 1 ≤ D.Y) (hRψ₁ : 1 ≤ R_ψ₁)
    (hψ₀ : ∀ t, |D.ψ₀ t| ≤ M_ψ₀) (hψ₁ : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (hψ₁_supp : ∀ t : ℝ, R_ψ₁ < |t| → D.ψ₁ t = 0)
    (hKmaj : ∀ n : ℤ, |K_maj n| ≤ M_arc)
    (hdet : ∀ z ∈ D.Z_box, ∀ m : ℤ, ((D.Z_box.filter (fun z' => det2 z z' = m)).card : ℝ) ≤ C_det)
    (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
    (a_vec : ∀ i : Fin K, {q : ℕ // q ∈ D.P_band i})
    (ha : ∀ i : Fin K, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j) :
    ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
      |D.pureGeomKernel (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) (z, p')| ≤
    C_det * M_ψ₀ ^ 2 * M_ψ₁ * (1 + 5 * R_ψ₁ * D.Y * M_arc) := by
  classical
  have hM0_nn : 0 ≤ M_ψ₀ := (abs_nonneg _).trans (hψ₀ 0)
  have hM1_nn : 0 ≤ M_ψ₁ := (abs_nonneg _).trans (hψ₁ 0)
  have hMarc_nn : 0 ≤ M_arc := (abs_nonneg _).trans (hKmaj 0)
  let q := replaceLastList D p' a_vec (fun i j => ha i j.castSucc)
  by_cases hD : D.d₀ ≤ (D.D_of_list q : ℝ)
  · have hbound := geom_kernel_sum_le_of_det_card D K_maj hKarc_split hCdet hY hRψ₁
      hψ₀ hψ₁ hψ₁_supp hKmaj hdet false z hD (D.b_of_list q) (D.a_of_list p')
    refine (Finset.sum_le_sum (fun z' _ => ?_)).trans hbound
    unfold DyadOperatorData.pureGeomKernel; dsimp only [q]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hc : D.EdgeCompat q p' ∧ (D.D_of_list q : ℤ) ∣ ReflectedBlockConjugacy.det2 z'.1 z.1 ∧
        D.d₀ ≤ (D.D_of_list q : ℝ) ∧ (D.D_of_list q : ℝ) < 2 * D.d₀
    · rw [if_pos hc, if_pos (show (D.D_of_list q : ℤ) ∣ det2 z'.1 z.1 from hc.2.1)]; exact le_rfl
    · rw [if_neg hc, abs_zero]
      by_cases hd : (D.D_of_list q : ℤ) ∣ det2 z'.1 z.1
      · rw [if_pos hd]; exact abs_nonneg _
      · rw [if_neg hd]
  · have h0 : ∀ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z', q) (z, p')| = 0 := by
      intro z'; unfold DyadOperatorData.pureGeomKernel; dsimp only
      rw [if_neg (fun hc => hD hc.2.2.1), abs_zero]
    rw [Finset.sum_eq_zero (fun z' _ => h0 z')]; positivity

/-- Discharges `hKz_row` of `symO_unmodified_contraction`. -/
theorem Kz_row_sum_le
    (K_maj : ℤ → ℝ) (hKarc_split : ∀ n : ℤ, D.K_arc n = (if n = 0 then (1 : ℝ) else 0) - K_maj n)
    {C_det R_ψ₁ M_ψ₀ M_ψ₁ M_arc : ℝ} (hCdet : 0 ≤ C_det) (hY : 1 ≤ D.Y) (hRψ₁ : 1 ≤ R_ψ₁)
    (hψ₀ : ∀ t, |D.ψ₀ t| ≤ M_ψ₀) (hψ₁ : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (hψ₁_supp : ∀ t : ℝ, R_ψ₁ < |t| → D.ψ₁ t = 0)
    (hKmaj : ∀ n : ℤ, |K_maj n| ≤ M_arc)
    (hdet : ∀ z ∈ D.Z_box, ∀ m : ℤ, ((D.Z_box.filter (fun z' => det2 z z' = m)).card : ℝ) ≤ C_det)
    (pref : PrimePrefix D) (hD : D.d₀ ≤ (D_of_prefix D pref : ℝ))
    (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (b a : BandChoice D) :
    ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
      (if ((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 z.1 z'.1 then
        |(D.d₀ / (D_of_prefix D pref : ℝ)) * D.ψ₀ (((∏ i, (a i).1 : ℕ) : ℝ) / D.Y) *
          D.ψ₀ (((∏ i, (b i).1 : ℕ) : ℝ) / D.Y) *
          D.ψ₁ (((det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) : ℤ) : ℝ) / D.Y) *
          D.K_arc (det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) - ((∏ i, (b i).1 : ℕ) : ℤ) +
            ((∏ i, (a i).1 : ℕ) : ℤ))|
       else 0) ≤
    C_det * M_ψ₀ ^ 2 * M_ψ₁ * (1 + 5 * R_ψ₁ * D.Y * M_arc) :=
  geom_kernel_sum_le_of_det_card D K_maj hKarc_split hCdet hY hRψ₁ hψ₀ hψ₁ hψ₁_supp hKmaj hdet
    true z hD (∏ i, (b i).1) (∏ i, (a i).1)

/-- Discharges `hKz_col` of `symO_unmodified_contraction`. -/
theorem Kz_col_sum_le
    (K_maj : ℤ → ℝ) (hKarc_split : ∀ n : ℤ, D.K_arc n = (if n = 0 then (1 : ℝ) else 0) - K_maj n)
    {C_det R_ψ₁ M_ψ₀ M_ψ₁ M_arc : ℝ} (hCdet : 0 ≤ C_det) (hY : 1 ≤ D.Y) (hRψ₁ : 1 ≤ R_ψ₁)
    (hψ₀ : ∀ t, |D.ψ₀ t| ≤ M_ψ₀) (hψ₁ : ∀ t, |D.ψ₁ t| ≤ M_ψ₁)
    (hψ₁_supp : ∀ t : ℝ, R_ψ₁ < |t| → D.ψ₁ t = 0)
    (hKmaj : ∀ n : ℤ, |K_maj n| ≤ M_arc)
    (hdet : ∀ z ∈ D.Z_box, ∀ m : ℤ, ((D.Z_box.filter (fun z' => det2 z z' = m)).card : ℝ) ≤ C_det)
    (pref : PrimePrefix D) (hD : D.d₀ ≤ (D_of_prefix D pref : ℝ))
    (z' : {z : ℤ × ℤ // z ∈ D.Z_box}) (b a : BandChoice D) :
    ∑ z : {z : ℤ × ℤ // z ∈ D.Z_box},
      (if ((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 z.1 z'.1 then
        |(D.d₀ / (D_of_prefix D pref : ℝ)) * D.ψ₀ (((∏ i, (a i).1 : ℕ) : ℝ) / D.Y) *
          D.ψ₀ (((∏ i, (b i).1 : ℕ) : ℝ) / D.Y) *
          D.ψ₁ (((det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) : ℤ) : ℝ) / D.Y) *
          D.K_arc (det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) - ((∏ i, (b i).1 : ℕ) : ℤ) +
            ((∏ i, (a i).1 : ℕ) : ℤ))|
       else 0) ≤
    C_det * M_ψ₀ ^ 2 * M_ψ₁ * (1 + 5 * R_ψ₁ * D.Y * M_arc) :=
  geom_kernel_sum_le_of_det_card D K_maj hKarc_split hCdet hY hRψ₁ hψ₀ hψ₁ hψ₁_supp hKmaj hdet
    false z' hD (∏ i, (b i).1) (∏ i, (a i).1)

end GeometricKernelBounds

/-! ## Section 3: Punctured-Band Measure Bounds (`hbp_lt`, `hSband`, `hStot`, `hΔ`, `B_init`) -/

section PuncturedBandBounds

variable {K J : ℕ} (D : DyadOperatorData K J)

/-- **Automatic Punctured-Band Measure Estimates (`paper/main.tex` line 652):**
from `1/2 ≤ D.V_band i ≤ 1`, `∑_{p ∈ P_band i} (p + 1)⁻¹ ≤ D.V_band i`, and `4 (2 R + 1) ≤ p_min`,
derives `hbp_lt`, `hΔ` (`Δ_atom = 4 / p_min`), `hSband` (`S_band = 1 + 2 (2 R + 1) / p_min`),
`hStot` (`S_tot = 2 K`), and `B_init ≤ exp 1`. -/
theorem punctured_band_measure_bounds {R : ℕ} {p_min : ℝ}
    (hpmin_pos : 0 < p_min) (hpmin : ∀ p ∈ D.P_all, p_min ≤ (p : ℝ))
    (hV_lo : ∀ i : Fin K, (1 : ℝ) / 2 ≤ D.V_band i)
    (hV_hi : ∀ i : Fin K, D.V_band i ≤ 1)
    (hV_sum : ∀ i : Fin K, ∑ p ∈ D.P_band i, ((p : ℝ) + 1)⁻¹ ≤ D.V_band i)
    (hR_pmin : 4 * (2 * (R : ℝ) + 1) ≤ p_min) :
    let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
    let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
    let S_band : ℝ := 1 + 2 * (2 * (R : ℝ) + 1) / p_min
    (∀ p : D.PrimeElt, ∑ j : Fin (2 * R + 1), D.eta' R j < (p.1 : ℝ) + 1) ∧
    (∀ p : D.PrimeElt, 0 < ν p) ∧
    (∀ p : D.PrimeElt, |ν p| ≤ 4 / p_min) ∧
    (∀ i : Fin K, ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band) ∧
    (∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ 2 * (K : ℝ)) ∧
    (2 * (K : ℝ) * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1) ≤ p_min → S_band ^ (K * (J + 1)) ≤ Real.exp 1) := by
  classical
  intro bp' ν S_band
  have hη_nn : ∀ j : Fin (2 * R + 1), 0 ≤ D.eta' R j := fun j => by
    unfold DyadOperatorData.eta'
    have := Real.rpow_le_one (le_of_lt D.hρ0) D.hρ1 (vertexMult_nonneg R j); linarith
  have hη_le1 : ∀ j : Fin (2 * R + 1), D.eta' R j ≤ 1 := fun j =>
    (le_abs_self _).trans (eta'_abs_le_one D j)
  have hsum_η_nn : 0 ≤ ∑ j : Fin (2 * R + 1), D.eta' R j :=
    Finset.sum_nonneg (fun j _ => hη_nn j)
  have hsum_η_le : ∑ j : Fin (2 * R + 1), D.eta' R j ≤ 2 * (R : ℝ) + 1 := by
    calc
      ∑ j : Fin (2 * R + 1), D.eta' R j ≤ ∑ _j : Fin (2 * R + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => hη_le1 j)
      _ = ((2 * R + 1 : ℕ) : ℝ) := by simp
      _ = 2 * (R : ℝ) + 1 := by push_cast; ring
  have hbp_ge : ∀ p : D.PrimeElt, (1 : ℝ) / 2 ≤ bp' p := by
    intro p
    have hp_ge : p_min ≤ (p.1 : ℝ) := hpmin p.1 p.2
    have hp1_ge : p_min ≤ (p.1 : ℝ) + 1 := by linarith
    have hdiv_le : (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1) ≤ (2 * (R : ℝ) + 1) / p_min :=
      div_le_div₀ (by positivity) hsum_η_le hpmin_pos hp1_ge
    have hq_le : (2 * (R : ℝ) + 1) / p_min ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hpmin_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    dsimp only [bp']; linarith
  have hbp_lt : ∀ p : D.PrimeElt, ∑ j : Fin (2 * R + 1), D.eta' R j < (p.1 : ℝ) + 1 := by
    intro p
    have hp_ge : p_min ≤ (p.1 : ℝ) := hpmin p.1 p.2
    linarith
  have hν_pos : ∀ p : D.PrimeElt, 0 < ν p := by
    intro p
    have hVp : 0 < (D.V_primeUnit p : ℝ) := D.hV_band_pos (D.bandOf p)
    have hp1 : 0 < (p.1 : ℝ) + 1 := by positivity
    have hbp : 0 < bp' p := lt_of_lt_of_le (by norm_num) (hbp_ge p)
    exact inv_pos.mpr (mul_pos (mul_pos hVp hp1) hbp)
  have hΔ : ∀ p : D.PrimeElt, |ν p| ≤ 4 / p_min := by
    intro p
    rw [abs_of_pos (hν_pos p)]
    have hVp : (1 : ℝ) / 2 ≤ (D.V_primeUnit p : ℝ) := hV_lo (D.bandOf p)
    have hp1 : p_min ≤ (p.1 : ℝ) + 1 := by linarith [hpmin p.1 p.2]
    have hbp : (1 : ℝ) / 2 ≤ bp' p := hbp_ge p
    have hden_ge : p_min / 4 ≤ (D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p := by
      have h1 : (1 / 2 : ℝ) * p_min ≤ (D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) :=
        mul_le_mul hVp hp1 (le_of_lt hpmin_pos) (by linarith)
      have h2 := mul_le_mul h1 hbp (by norm_num) (by positivity)
      linarith
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < p_min / 4) hden_ge
    simpa [ν, div_eq_mul_inv] using hinv.trans (le_of_eq (by field_simp [ne_of_gt hpmin_pos]))
  have hinv_bp_le : ∀ p : D.PrimeElt, (bp' p)⁻¹ ≤ S_band := by
    intro p
    have hbp_pos : 0 < bp' p := lt_of_lt_of_le (by norm_num) (hbp_ge p)
    have hp1_ge : p_min ≤ (p.1 : ℝ) + 1 := by linarith [hpmin p.1 p.2]
    have hdiv_le : (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1) ≤ (2 * (R : ℝ) + 1) / p_min :=
      div_le_div₀ (by positivity) hsum_η_le hpmin_pos hp1_ge
    have hsub : 1 - bp' p = (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1) := by
      dsimp only [bp']; ring
    have hinv_id : (bp' p)⁻¹ = 1 + (1 - bp' p) / bp' p := by
      field_simp [ne_of_gt hbp_pos]; ring
    rw [hinv_id, hsub]
    have hq_le : ((∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)) / bp' p ≤
        2 * (2 * (R : ℝ) + 1) / p_min := by
      rw [div_le_iff₀ hbp_pos]
      calc
        (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
            ≤ (2 * (R : ℝ) + 1) / p_min := hdiv_le
        _ = (2 * (2 * (R : ℝ) + 1) / p_min) * (1 / 2) := by ring
        _ ≤ (2 * (2 * (R : ℝ) + 1) / p_min) * bp' p :=
            mul_le_mul_of_nonneg_left (hbp_ge p) (by positivity)
    dsimp only [S_band]; linarith
  have hSband : ∀ i : Fin K,
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤ S_band := by
    intro i
    have hVi_pos : 0 < D.V_band i := D.hV_band_pos i
    have hbij :
        ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| ≤
        (D.V_band i)⁻¹ * S_band * ∑ q ∈ D.P_band i, ((q : ℝ) + 1)⁻¹ := by
      have hterm : ∀ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i),
          |ν p| ≤ (D.V_band i)⁻¹ * S_band * ((p.1 : ℝ) + 1)⁻¹ := by
        intro p hp
        have hi : D.bandOf p = i := D.bandOf_eq_of_mem (Finset.mem_filter.mp hp).2
        have hVp : (D.V_primeUnit p : ℝ) = D.V_band i := by
          unfold DyadOperatorData.V_primeUnit; simp [hi]
        rw [abs_of_pos (hν_pos p)]
        dsimp only [ν]
        rw [hVp, mul_inv, mul_inv]
        have hmul := mul_le_mul_of_nonneg_left (hinv_bp_le p) (by positivity : (0 : ℝ) ≤ (D.V_band i)⁻¹ * ((p.1 : ℝ) + 1)⁻¹)
        linarith
      calc
        ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p|
            ≤ ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i),
                (D.V_band i)⁻¹ * S_band * ((p.1 : ℝ) + 1)⁻¹ := Finset.sum_le_sum hterm
        _ = (D.V_band i)⁻¹ * S_band *
              ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), ((p.1 : ℝ) + 1)⁻¹ :=
              (Finset.mul_sum ..).symm
        _ = (D.V_band i)⁻¹ * S_band * ∑ q ∈ D.P_band i, ((q : ℝ) + 1)⁻¹ := by
              congr 1
              refine Finset.sum_bij (fun p _ => p.1)
                (fun p hp => (Finset.mem_filter.mp hp).2)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun q hq => ⟨⟨q, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩)
                (fun _ _ => rfl)
    calc
      ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p|
          ≤ (D.V_band i)⁻¹ * S_band * ∑ q ∈ D.P_band i, ((q : ℝ) + 1)⁻¹ := hbij
      _ ≤ (D.V_band i)⁻¹ * S_band * D.V_band i :=
          mul_le_mul_of_nonneg_left (hV_sum i) (by dsimp [S_band]; positivity)
      _ = S_band := by field_simp [ne_of_gt hVi_pos]
  have hSband_le2 : S_band ≤ 2 := by
    dsimp only [S_band]
    have : 2 * (2 * (R : ℝ) + 1) / p_min ≤ 1 := by
      rw [div_le_one hpmin_pos]; linarith
    linarith
  have hStot : ∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p| ≤ 2 * (K : ℝ) := by
    have hfib : (∑ p : D.PrimeElt, |(D.V_primeUnit p : ℝ)| * |ν p|) =
        ∑ i : Fin K, ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => D.bandOf p = i),
          |(D.V_primeUnit p : ℝ)| * |ν p| :=
      (Finset.sum_fiberwise_of_maps_to (g := D.bandOf) (f := fun p => |(D.V_primeUnit p : ℝ)| * |ν p|)
        (fun _ _ => Finset.mem_univ _)).symm
    rw [hfib]
    calc
      ∑ i : Fin K, ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => D.bandOf p = i),
          |(D.V_primeUnit p : ℝ)| * |ν p|
          ≤ ∑ _i : Fin K, (2 : ℝ) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have hfilt_eq : (Finset.univ : Finset D.PrimeElt).filter (fun p => D.bandOf p = i) =
                (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i) := by
              ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => h ▸ D.mem_bandOf p, fun h => D.bandOf_eq_of_mem h⟩
            rw [hfilt_eq]
            calc
              ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i),
                  |(D.V_primeUnit p : ℝ)| * |ν p|
                  ≤ ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), 1 * |ν p| := by
                    refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
                    have hi : D.bandOf p = i := D.bandOf_eq_of_mem (Finset.mem_filter.mp hp).2
                    have hVp : (D.V_primeUnit p : ℝ) = D.V_band i := by
                      unfold DyadOperatorData.V_primeUnit; simp [hi]
                    rw [hVp, abs_of_pos (D.hV_band_pos i)]; exact hV_hi i
              _ = ∑ p ∈ (Finset.univ : Finset D.PrimeElt).filter (fun p => p.1 ∈ D.P_band i), |ν p| := by
                    simp
              _ ≤ S_band := hSband i
              _ ≤ 2 := hSband_le2
      _ = 2 * (K : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hBinit : 2 * (K : ℝ) * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1) ≤ p_min →
      S_band ^ (K * (J + 1)) ≤ Real.exp 1 := by
    intro hKJ
    have h1 : S_band ≤ Real.exp (2 * (2 * (R : ℝ) + 1) / p_min) := by
      dsimp only [S_band]
      linarith [Real.add_one_le_exp (2 * (2 * (R : ℝ) + 1) / p_min)]
    calc
      S_band ^ (K * (J + 1))
          ≤ (Real.exp (2 * (2 * (R : ℝ) + 1) / p_min)) ^ (K * (J + 1)) :=
            pow_le_pow_left₀ (by dsimp [S_band]; positivity) h1 _
      _ = Real.exp (((K * (J + 1) : ℕ) : ℝ) * (2 * (2 * (R : ℝ) + 1) / p_min)) := by
            rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ?_
            rw [Nat.cast_mul]
            have : (K : ℝ) * ((J + 1 : ℕ) : ℝ) * (2 * (2 * (R : ℝ) + 1) / p_min) =
                (2 * (K : ℝ) * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1)) / p_min := by ring
            rw [this, div_le_one hpmin_pos]
            exact hKJ
  exact ⟨hbp_lt, hν_pos, hΔ, hSband, hStot, hBinit⟩

end PuncturedBandBounds

/-! ## Section 4: Elementary Asymptotic Threshold Helpers -/

section AsymptoticHelpers

lemma log_le_rpow_div {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ x ^ ε / ε := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ε)
  rw [Real.log_rpow hx_pos] at h1
  rw [le_div_iff₀ hε]
  linarith

lemma exists_const_mul_rpow_le_rpow (C a b : ℝ) (_hC : 0 ≤ C) (hab : a < b) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ a ≤ L ^ b := by
  have hba : 0 < b - a := by linarith
  refine ⟨max 2 ((max 1 C) ^ ((b - a)⁻¹)), le_max_left _ _, fun L hL => ?_⟩
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < L := by linarith
  have hL_ge : (max 1 C) ^ ((b - a)⁻¹) ≤ L := le_trans (le_max_right _ _) hL
  have hC_le : C ≤ L ^ (b - a) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hL_ge (le_of_lt hba)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ max 1 C), inv_mul_cancel₀ (ne_of_gt hba),
      Real.rpow_one] at hpow
    exact (le_max_right 1 C).trans hpow
  calc
    C * L ^ a ≤ L ^ (b - a) * L ^ a := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg (le_of_lt hL_pos) a)
    _ = L ^ ((b - a) + a) := (Real.rpow_add hL_pos _ _).symm
    _ = L ^ b := by congr 1; ring

lemma exists_rpow_le_exp_rpow (A c α : ℝ) (hc : 0 < c) (hα : 0 < α) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → L ^ A ≤ Real.exp (c * L ^ α) := by
  have hA' : 0 ≤ max 0 A := le_max_left 0 A
  obtain ⟨L₀, hL₀2, hL₀⟩ := exists_const_mul_rpow_le_rpow
    (max 0 A * (α / 2)⁻¹ / c) (α / 2) α (by positivity) (by linarith)
  refine ⟨L₀, hL₀2, fun L hL => ?_⟩
  have hL2 : 2 ≤ L := le_trans hL₀2 hL
  have hL_pos : 0 < L := by linarith
  have hlog_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have h1 : Real.log L ≤ L ^ (α / 2) / (α / 2) := log_le_rpow_div (by linarith) (by linarith)
  have h2 : A * Real.log L ≤ c * L ^ α := by
    calc
      A * Real.log L ≤ max 0 A * Real.log L := mul_le_mul_of_nonneg_right (le_max_right 0 A) hlog_nn
      _ ≤ max 0 A * (L ^ (α / 2) / (α / 2)) := mul_le_mul_of_nonneg_left h1 hA'
      _ = c * ((max 0 A * (α / 2)⁻¹ / c) * L ^ (α / 2)) := by field_simp [ne_of_gt hc, ne_of_gt hα]
      _ ≤ c * L ^ α := mul_le_mul_of_nonneg_left (hL₀ L hL) (le_of_lt hc)
  rw [Real.rpow_def_of_pos hL_pos, mul_comm (Real.log L) A]
  exact Real.exp_le_exp.mpr h2

lemma exists_const_mul_rpow_mul_exp_neg_le (C A c α B : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hα : 0 < α) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ A * Real.exp (-c * L ^ α) ≤ L ^ B := by
  obtain ⟨L₁, hL₁2, hL₁⟩ := exists_const_mul_rpow_le_rpow C (A - B) (A - B + 1) hC (by linarith)
  obtain ⟨L₂, hL₂2, hL₂⟩ := exists_rpow_le_exp_rpow (A - B + 1) c α hc hα
  refine ⟨max L₁ L₂, le_trans hL₁2 (le_max_left _ _), fun L hL => ?_⟩
  have hL_pos : 0 < L := by linarith [le_trans hL₁2 (le_trans (le_max_left _ _) hL)]
  have h1 : C * L ^ (A - B) ≤ Real.exp (c * L ^ α) :=
    (hL₁ L (le_trans (le_max_left _ _) hL)).trans (hL₂ L (le_trans (le_max_right _ _) hL))
  have h2 : C * L ^ A ≤ L ^ B * Real.exp (c * L ^ α) := by
    calc
      C * L ^ A = L ^ B * (C * L ^ (A - B)) := by
        rw [mul_left_comm, ← Real.rpow_add hL_pos]; congr 2; ring
      _ ≤ L ^ B * Real.exp (c * L ^ α) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt hL_pos) B)
  have hexp_pos : 0 < Real.exp (-c * L ^ α) := Real.exp_pos _
  calc
    C * L ^ A * Real.exp (-c * L ^ α)
        ≤ (L ^ B * Real.exp (c * L ^ α)) * Real.exp (-c * L ^ α) :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt hexp_pos)
    _ = L ^ B * Real.exp (c * L ^ α + -c * L ^ α) := by rw [mul_assoc, ← Real.exp_add]
    _ = L ^ B := by simp

end AsymptoticHelpers

/-! ## Section 5: Concrete `K = 26` (`Ω(N - p) = 27`) Dyad Parameter Budget Discharging -/

section Omega27Budgets

/-- Dyad-independent scaling constants for the concrete `K = 26` (`Ω(N - p) = 27`) Proposition 4.4
regime (`paper/main.tex` lines 625–681). -/
structure Omega27ScalingConstants where
  ρ : ℝ
  hρ0 : 0 < ρ
  hρ1 : ρ < 1
  C_det : ℝ
  R_ψ₁ : ℝ
  M_ψ₀ : ℝ
  M_ψ₁ : ℝ
  C_μ : ℝ
  C_hat : ℝ
  C_arc : ℝ
  C_wI : ℝ
  C_tail : ℝ
  hCdet : 1 ≤ C_det
  hRψ₁ : 1 ≤ R_ψ₁
  hMψ₀ : 1 ≤ M_ψ₀
  hMψ₁ : 1 ≤ M_ψ₁
  hCμ : 1 ≤ C_μ
  hChat : 1 ≤ C_hat
  hCarc : 1 ≤ C_arc
  hCwI : 1 ≤ C_wI
  hCtail : 1 ≤ C_tail
  c_J : ℝ
  C_J : ℝ
  c_R : ℝ
  C_R : ℝ
  c_M : ℝ
  C_M : ℝ
  c_Y : ℝ
  C_Y : ℝ
  c_p : ℝ
  c_exc : ℝ
  hcJ : 0 < c_J
  hCJ : c_J ≤ C_J
  hcR : 0 < c_R
  hCR : c_R ≤ C_R
  hcM : 0 < c_M
  hCM : c_M ≤ C_M
  hcY : 0 < c_Y
  hCY : c_Y ≤ C_Y
  hcp : 0 < c_p
  hcexc : 0 < c_exc

/-- Paper scaling assumptions for a single active dyad `D : DyadOperatorData 26 J` at scale `L`
(`K = 26`, `η = 0.495`, `b = 0.498`, `γ_M = 0.996`, `a_min = 0.001`, `a_max = 0.002`, `A₀ = 7`). -/
structure Omega27DyadAt (P : Omega27ScalingConstants) (L : ℝ) {J : ℕ}
    (D : DyadOperatorData 26 J) (R cap : ℕ) (p_min ε_tail ε_exc : ℝ) : Prop where
  hρ_eq : D.ρ = P.ρ
  hR_ge1 : 1 ≤ R
  hR_lo : P.c_R * L ^ (0.498 : ℝ) ≤ (R : ℝ)
  hR_hi : (R : ℝ) ≤ P.C_R * L ^ (0.498 : ℝ)
  hJ_lo : P.c_J * L ^ (0.495 : ℝ) ≤ ((J + 1 : ℕ) : ℝ)
  hJ_hi : ((J + 1 : ℕ) : ℝ) ≤ P.C_J * L ^ (0.495 : ℝ)
  hcap_lo : P.c_M * L ^ (0.996 : ℝ) ≤ (cap : ℝ)
  hcap_hi : (cap : ℝ) ≤ P.C_M * L ^ (0.996 : ℝ)
  hY_lo : Real.exp (P.c_Y * L ^ (0.001 : ℝ)) ≤ D.Y
  hY_hi : D.Y ≤ Real.exp (P.C_Y * L ^ (0.002 : ℝ))
  hpmin_lo : Real.exp (P.c_p * L ^ (0.001 : ℝ)) ≤ p_min
  hpmin_all : ∀ p ∈ D.P_all, p_min ≤ (p : ℝ)
  hV_lo : ∀ i : Fin 26, (1 : ℝ) / 2 ≤ D.V_band i
  hV_hi : ∀ i : Fin 26, D.V_band i ≤ 1
  hV_sum : ∀ i : Fin 26, ∑ p ∈ D.P_band i, ((p : ℝ) + 1)⁻¹ ≤ D.V_band i
  hεtail_nn : 0 ≤ ε_tail
  hεtail_le : ε_tail ≤ P.C_tail * L ^ (-(7 : ℝ))
  hεexc_nn : 0 ≤ ε_exc
  hεexc_le : ε_exc ≤ Real.exp (-P.c_exc * L ^ (0.001 : ℝ))

/-- Concrete `K_geom_row` envelope at `A₀ = 7` (`D.Y * M_arc = P.C_arc * L^21`). -/
def omega27Kgeom (P : Omega27ScalingConstants) (L : ℝ) : ℝ :=
  P.C_det * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (1 + 5 * P.R_ψ₁ * P.C_arc * L ^ (21 : ℝ))

/-- Concrete rank cutoff `κ₀ = ⌈(220 / c_p) * (2 R + 1) * log L / L^0.001⌉` (`paper/main.tex` line 667). -/
def omega27Kappa0 (P : Omega27ScalingConstants) (L : ℝ) (R : ℕ) : ℕ :=
  Nat.ceil ((220 / P.c_p) * (2 * (R : ℝ) + 1) * Real.log L / L ^ (0.001 : ℝ))

/-- Helper 1a: basic scale inequalities (`1 ≤ Y`, `2 D_maj ≤ Y`, `4(2R+1) ≤ p_min`, `52(J+1)(2R+1) ≤ p_min`). -/
private lemma omega27_scales_threshold (P : Omega27ScalingConstants) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {L : ℝ} {J R cap : ℕ} {D : DyadOperatorData 26 J} {p_min ε_tail ε_exc : ℝ},
        L₀ ≤ L → Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        1 ≤ D.Y ∧ 2 * L ^ (7 : ℝ) ≤ D.Y ∧ 4 * (2 * (R : ℝ) + 1) ≤ p_min ∧
        2 * 26 * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1) ≤ p_min := by
  have hCJ_pos : 0 < P.C_J := lt_of_lt_of_le P.hcJ P.hCJ
  have hCR_pos : 0 < P.C_R := lt_of_lt_of_le P.hcR P.hCR
  obtain ⟨L1, hL1_2, hL1⟩ := exists_const_mul_rpow_mul_exp_neg_le 2 7 P.c_Y 0.001 0 (by norm_num) P.hcY (by norm_num)
  obtain ⟨L2, hL2_2, hL2⟩ := exists_const_mul_rpow_mul_exp_neg_le
    (4 * (3 * P.C_R)) 0.498 P.c_p 0.001 0 (by positivity) P.hcp (by norm_num)
  obtain ⟨L3, hL3_2, hL3⟩ := exists_const_mul_rpow_mul_exp_neg_le
    (52 * P.C_J * (3 * P.C_R)) 0.993 P.c_p 0.001 0 (by positivity) P.hcp (by norm_num)
  let L₀ : ℝ := max (max L1 L2) L3
  refine ⟨L₀, le_trans hL1_2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro L J R cap D p_min ε_tail ε_exc hL hD
  have hL_pos : 0 < L := by linarith [le_trans hL1_2 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL))]
  have hL_1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_2 : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_3 : L3 ≤ L := le_trans (le_max_right _ _) hL
  have hY_ge1 : 1 ≤ D.Y :=
    (Real.one_le_exp (by have := P.hcY; positivity)).trans hD.hY_lo
  have h2Dmaj_le_Y : 2 * L ^ (7 : ℝ) ≤ D.Y := by
    have h := hL1 L hL_1; rw [Real.rpow_zero] at h
    have hexp : 2 * L ^ (7 : ℝ) ≤ Real.exp (P.c_Y * L ^ (0.001 : ℝ)) := by
      calc
        2 * L ^ (7 : ℝ)
            = (2 * L ^ (7 : ℝ) * Real.exp (-P.c_Y * L ^ (0.001 : ℝ))) * Real.exp (P.c_Y * L ^ (0.001 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (P.c_Y * L ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos _))
        _ = Real.exp (P.c_Y * L ^ (0.001 : ℝ)) := one_mul _
    exact hexp.trans hD.hY_lo
  have hR_ge1_r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hD.hR_ge1
  have h2R1_le : 2 * (R : ℝ) + 1 ≤ 3 * P.C_R * L ^ (0.498 : ℝ) := by linarith [hD.hR_hi]
  have h4R_le_p : 4 * (2 * (R : ℝ) + 1) ≤ p_min := by
    have h := hL2 L hL_2; rw [Real.rpow_zero] at h
    have hexp : 4 * (3 * P.C_R) * L ^ (0.498 : ℝ) ≤ Real.exp (P.c_p * L ^ (0.001 : ℝ)) := by
      calc
        4 * (3 * P.C_R) * L ^ (0.498 : ℝ)
            = (4 * (3 * P.C_R) * L ^ (0.498 : ℝ) * Real.exp (-P.c_p * L ^ (0.001 : ℝ))) *
                Real.exp (P.c_p * L ^ (0.001 : ℝ)) := by
              rw [mul_assoc (4 * (3 * P.C_R) * L ^ (0.498 : ℝ)), ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (P.c_p * L ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos _))
        _ = Real.exp (P.c_p * L ^ (0.001 : ℝ)) := one_mul _
    exact ((by linarith : 4 * (2 * (R : ℝ) + 1) ≤ 4 * (3 * P.C_R) * L ^ (0.498 : ℝ)).trans hexp).trans hD.hpmin_lo
  have hKJ_le_p : 2 * 26 * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1) ≤ p_min := by
    have h := hL3 L hL_3; rw [Real.rpow_zero] at h
    have hmul : 2 * 26 * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1) ≤ 52 * P.C_J * (3 * P.C_R) * L ^ (0.993 : ℝ) := by
      have h1 : ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1) ≤ (P.C_J * L ^ (0.495 : ℝ)) * (3 * P.C_R * L ^ (0.498 : ℝ)) :=
        mul_le_mul hD.hJ_hi h2R1_le (by positivity) (by positivity)
      have hpow : L ^ (0.495 : ℝ) * L ^ (0.498 : ℝ) = L ^ (0.993 : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      calc
        2 * 26 * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1)
            = 52 * (((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1)) := by ring
        _ ≤ 52 * ((P.C_J * L ^ (0.495 : ℝ)) * (3 * P.C_R * L ^ (0.498 : ℝ))) := by linarith
        _ = 52 * P.C_J * (3 * P.C_R) * (L ^ (0.495 : ℝ) * L ^ (0.498 : ℝ)) := by ring
        _ = 52 * P.C_J * (3 * P.C_R) * L ^ (0.993 : ℝ) := by rw [hpow]
    have hexp : 52 * P.C_J * (3 * P.C_R) * L ^ (0.993 : ℝ) ≤ Real.exp (P.c_p * L ^ (0.001 : ℝ)) := by
      calc
        _ = (52 * P.C_J * (3 * P.C_R) * L ^ (0.993 : ℝ) * Real.exp (-P.c_p * L ^ (0.001 : ℝ))) *
              Real.exp (P.c_p * L ^ (0.001 : ℝ)) := by
              rw [mul_assoc (52 * P.C_J * (3 * P.C_R) * L ^ (0.993 : ℝ)), ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (P.c_p * L ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos _))
        _ = Real.exp (P.c_p * L ^ (0.001 : ℝ)) := one_mul _
    exact (hmul.trans hexp).trans hD.hpmin_lo
  exact ⟨hY_ge1, h2Dmaj_le_Y, h4R_le_p, hKJ_le_p⟩

/-- Helper 1b: `B₀ ≤ L ^ (-5.8) / 3`. -/
private lemma omega27_B0_threshold (P : Omega27ScalingConstants) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {L : ℝ} {J R cap : ℕ} {D : DyadOperatorData 26 J} {p_min ε_tail ε_exc : ℝ},
        L₀ ≤ L → Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        let S_band : ℝ := 1 + 2 * (2 * (R : ℝ) + 1) / p_min
        let Δ_atom : ℝ := 4 / p_min
        let D_maj : ℝ := L ^ (7 : ℝ)
        let K_geom_row : ℝ := omega27Kgeom P L
        let C_box : ℝ := 512 * 256 * P.R_ψ₁
        let G_div_Y : ℝ := (480 * C_box ^ 2 + 2) * ((1 + Real.log D.Y) / D_maj) +
          (208 * C_box) * (D.Y ^ (-(1 : ℝ) / 5) * (1 + Real.log D.Y))
        3 * P.C_μ * P.M_ψ₀ ^ 2 * (P.C_hat * G_div_Y + ε_tail * (150 * C_box ^ 2)) +
          (26 : ℝ) * K_geom_row * S_band ^ (26 - 1) * Δ_atom ≤ L ^ (-(5.8 : ℝ)) / 3 := by
  let C_box : ℝ := 512 * 256 * P.R_ψ₁
  let C_K : ℝ := P.C_det * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (1 + 5 * P.R_ψ₁ * P.C_arc)
  have hCdet_nn : 0 ≤ P.C_det := by linarith [P.hCdet]
  have hRψ₁_nn : 0 ≤ P.R_ψ₁ := by linarith [P.hRψ₁]
  have hMψ₀_nn : 0 ≤ P.M_ψ₀ := by linarith [P.hMψ₀]
  have hMψ₁_nn : 0 ≤ P.M_ψ₁ := by linarith [P.hMψ₁]
  have hCμ_nn : 0 ≤ P.C_μ := by linarith [P.hCμ]
  have hChat_nn : 0 ≤ P.C_hat := by linarith [P.hChat]
  have hCarc_nn : 0 ≤ P.C_arc := by linarith [P.hCarc]
  have hCtail_nn : 0 ≤ P.C_tail := by linarith [P.hCtail]
  have hCY_pos : 0 < P.C_Y := lt_of_lt_of_le P.hcY P.hCY
  have hCK_nn : 0 ≤ C_K := by positivity
  obtain ⟨L_sc, hLsc_2, hLsc⟩ := omega27_scales_threshold P
  obtain ⟨L4, hL4_2, hL4⟩ := exists_const_mul_rpow_mul_exp_neg_le
    (1 + P.C_Y) 0.002 (P.c_Y / 5) 0.001 (-(6.998 : ℝ))
    (by positivity) (by linarith [P.hcY]) (by norm_num)
  obtain ⟨L5, hL5_2, hL5⟩ := exists_const_mul_rpow_mul_exp_neg_le
    (26 * C_K * (2 : ℝ) ^ 25 * 4) 21 P.c_p 0.001 (-(6.998 : ℝ)) (by positivity) P.hcp (by norm_num)
  let C_B0 : ℝ := 3 * P.C_μ * P.M_ψ₀ ^ 2 *
    (P.C_hat * ((480 * C_box ^ 2 + 2) * (1 + P.C_Y) + 208 * C_box) + P.C_tail * (150 * C_box ^ 2)) + 1
  obtain ⟨L6, hL6_2, hL6⟩ := exists_const_mul_rpow_le_rpow (3 * C_B0) (-(6.998 : ℝ)) (-(5.8 : ℝ))
    (by positivity) (by norm_num)
  let L₀ : ℝ := max (max L_sc L4) (max L5 L6)
  refine ⟨L₀, le_trans hLsc_2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro L J R cap D p_min ε_tail ε_exc hL hD
  have hL_sc : L_sc ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_4 : L4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_5 : L5 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_6 : L6 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL1_ge : 1 ≤ L := by linarith [le_trans hLsc_2 hL_sc]
  have hL_pos : 0 < L := by linarith
  obtain ⟨hY_ge1, _, h4R_le_p, _⟩ := hLsc hL_sc hD
  have hpmin_pos : 0 < p_min := lt_of_lt_of_le (Real.exp_pos _) hD.hpmin_lo
  have hSband_le2 : 1 + 2 * (2 * (R : ℝ) + 1) / p_min ≤ 2 := by
    have : 2 * (2 * (R : ℝ) + 1) / p_min ≤ 1 := by rw [div_le_one hpmin_pos]; linarith
    linarith
  have hlogY_le : 1 + Real.log D.Y ≤ (1 + P.C_Y) * L ^ (0.002 : ℝ) := by
    have hlog : Real.log D.Y ≤ P.C_Y * L ^ (0.002 : ℝ) := by
      have := Real.log_le_log (lt_of_lt_of_le zero_lt_one hY_ge1) hD.hY_hi
      rwa [Real.log_exp] at this
    have h1L : (1 : ℝ) ≤ L ^ (0.002 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    linarith
  have hY_neg15 : D.Y ^ (-(1 : ℝ) / 5) ≤ Real.exp (-(P.c_Y / 5) * L ^ (0.001 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hD.hY_lo (by norm_num : -(1 : ℝ) / 5 ≤ 0)
    rw [← Real.exp_mul] at h1
    exact h1.trans (le_of_eq (congrArg Real.exp (by ring)))
  have hp_inv_le : p_min⁻¹ ≤ Real.exp (-P.c_p * L ^ (0.001 : ℝ)) := by
    calc
      p_min⁻¹ ≤ (Real.exp (P.c_p * L ^ (0.001 : ℝ)))⁻¹ := inv_anti₀ (Real.exp_pos _) hD.hpmin_lo
      _ = Real.exp (-P.c_p * L ^ (0.001 : ℝ)) := by rw [← Real.exp_neg]; ring_nf
  have hKgeom_le : omega27Kgeom P L ≤ C_K * L ^ (21 : ℝ) := by
    unfold omega27Kgeom; dsimp only [C_K]
    have h1L21 : (1 : ℝ) ≤ L ^ (21 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    have hM_nn : 0 ≤ P.C_det * P.M_ψ₀ ^ 2 * P.M_ψ₁ := by positivity
    have hinner : 1 + 5 * P.R_ψ₁ * P.C_arc * L ^ (21 : ℝ) ≤ (1 + 5 * P.R_ψ₁ * P.C_arc) * L ^ (21 : ℝ) := by
      have : (1 + 5 * P.R_ψ₁ * P.C_arc) * L ^ (21 : ℝ) = L ^ (21 : ℝ) + 5 * P.R_ψ₁ * P.C_arc * L ^ (21 : ℝ) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinner hM_nn
    exact hmul.trans (le_of_eq (by ring))
  dsimp only
  have hterm_maj : (1 + Real.log D.Y) / L ^ (7 : ℝ) ≤ (1 + P.C_Y) * L ^ (-(6.998 : ℝ)) := by
    have hpow : L ^ (0.002 : ℝ) / L ^ (7 : ℝ) = L ^ (-(6.998 : ℝ)) := by
      rw [← Real.rpow_sub hL_pos]; norm_num
    calc
      (1 + Real.log D.Y) / L ^ (7 : ℝ) ≤ ((1 + P.C_Y) * L ^ (0.002 : ℝ)) / L ^ (7 : ℝ) :=
        div_le_div_of_nonneg_right hlogY_le (Real.rpow_nonneg (le_of_lt hL_pos) _)
      _ = (1 + P.C_Y) * (L ^ (0.002 : ℝ) / L ^ (7 : ℝ)) := by ring
      _ = (1 + P.C_Y) * L ^ (-(6.998 : ℝ)) := by rw [hpow]
  have hterm_Y : D.Y ^ (-(1 : ℝ) / 5) * (1 + Real.log D.Y) ≤ L ^ (-(6.998 : ℝ)) := by
    have h1 : D.Y ^ (-(1 : ℝ) / 5) * (1 + Real.log D.Y) ≤
        ((1 + P.C_Y) * L ^ (0.002 : ℝ)) * Real.exp (-(P.c_Y / 5) * L ^ (0.001 : ℝ)) := by
      rw [mul_comm]
      exact mul_le_mul hlogY_le hY_neg15 (Real.rpow_nonneg (by linarith) _) (by positivity)
    exact h1.trans (hL4 L hL_4)
  have hterm_tail : ε_tail ≤ P.C_tail * L ^ (-(6.998 : ℝ)) :=
    hD.hεtail_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)) hCtail_nn)
  have hterm_coll :
      26 * omega27Kgeom P L * (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ (26 - 1) * (4 / p_min) ≤
      L ^ (-(6.998 : ℝ)) := by
    have h1 : (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ 25 ≤ (2 : ℝ) ^ 25 :=
      pow_le_pow_left₀ (by positivity) hSband_le2 25
    have h2 : 4 / p_min ≤ 4 * Real.exp (-P.c_p * L ^ (0.001 : ℝ)) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hp_inv_le (by norm_num)
    calc
      26 * omega27Kgeom P L * (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ 25 * (4 / p_min)
          ≤ 26 * (C_K * L ^ (21 : ℝ)) * (2 : ℝ) ^ 25 * (4 * Real.exp (-P.c_p * L ^ (0.001 : ℝ))) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hKgeom_le (by norm_num)) h1
              (by positivity) (by positivity)) h2 (by positivity) (by positivity)
      _ = (26 * C_K * (2 : ℝ) ^ 25 * 4) * L ^ (21 : ℝ) * Real.exp (-P.c_p * L ^ (0.001 : ℝ)) := by ring
      _ ≤ L ^ (-(6.998 : ℝ)) := hL5 L hL_5
  have hCbox_nn : 0 ≤ C_box := by positivity
  have hG_le :
      (480 * C_box ^ 2 + 2) * ((1 + Real.log D.Y) / L ^ (7 : ℝ)) +
        208 * C_box * (D.Y ^ (-(1 : ℝ) / 5) * (1 + Real.log D.Y)) ≤
      ((480 * C_box ^ 2 + 2) * (1 + P.C_Y) + 208 * C_box) * L ^ (-(6.998 : ℝ)) := by
    calc
      _ ≤ (480 * C_box ^ 2 + 2) * ((1 + P.C_Y) * L ^ (-(6.998 : ℝ))) +
            208 * C_box * L ^ (-(6.998 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hterm_maj (by positivity))
            (mul_le_mul_of_nonneg_left hterm_Y (by positivity))
      _ = ((480 * C_box ^ 2 + 2) * (1 + P.C_Y) + 208 * C_box) * L ^ (-(6.998 : ℝ)) := by ring
  have hcomb :
      3 * P.C_μ * P.M_ψ₀ ^ 2 *
          (P.C_hat *
              ((480 * C_box ^ 2 + 2) * ((1 + Real.log D.Y) / L ^ (7 : ℝ)) +
                208 * C_box * (D.Y ^ (-(1 : ℝ) / 5) * (1 + Real.log D.Y))) +
            ε_tail * (150 * C_box ^ 2)) +
        26 * omega27Kgeom P L * (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ (26 - 1) * (4 / p_min) ≤
      C_B0 * L ^ (-(6.998 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hG_le hChat_nn
    have h2 := mul_le_mul_of_nonneg_right hterm_tail (by positivity : (0 : ℝ) ≤ 150 * C_box ^ 2)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : (0 : ℝ) ≤ 3 * P.C_μ * P.M_ψ₀ ^ 2)
    have h4 := add_le_add h3 hterm_coll
    refine h4.trans (le_of_eq ?_)
    dsimp only [C_B0]; ring
  refine hcomb.trans ?_
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  calc
    C_B0 * L ^ (-(6.998 : ℝ)) * 3 = (3 * C_B0) * L ^ (-(6.998 : ℝ)) := by ring
    _ ≤ L ^ (-(5.8 : ℝ)) := hL6 L hL_6

/-- Helper 1c: `B_ind ≤ L ^ (-5.8) / 3`. -/
private lemma omega27_Bind_threshold (P : Omega27ScalingConstants) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {L : ℝ} {J R cap : ℕ} {D : DyadOperatorData 26 J} {p_min ε_tail ε_exc : ℝ},
        L₀ ≤ L → Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
        let v₀ : ℝ := schurV0 P.ρ
        let S_band : ℝ := 1 + 2 * (2 * (R : ℝ) + 1) / p_min
        let C_ind_0 : ℝ := 16 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * v₀ ^ 26 *
          (max 1 (1 / ((1 - |(ϑ : ℝ)|) * ((1 : ℝ) / 2)))) ^ 26 * (max 1 S_band) ^ 26
        let ε_ind : ℝ := 16 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * v₀ ^ 26 *
          (max 1 (1 / ((1 - |(ϑ : ℝ)|) * ((1 : ℝ) / 2)))) ^ 26 *
          (((cap : ℝ) / (((J + 1 : ℕ) : ℝ) ^ 26)) * (max 1 S_band) ^ 26 +
            (max 1 (cap : ℝ)) ^ 26 * P.C_wI * ε_exc)
        (4 : ℝ) ^ 26 * Real.sqrt (max C_ind_0 ε_ind * ε_ind) ≤ L ^ (-(5.8 : ℝ)) / 3 := by
  let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
  let v₀ : ℝ := schurV0 P.ρ
  have hv₀_ge : 1 ≤ v₀ := schurV0_ge_one P.hρ0 P.hρ1
  let C_V : ℝ := max 1 (1 / ((1 - |(ϑ : ℝ)|) * ((1 : ℝ) / 2)))
  have hCV_ge1 : 1 ≤ C_V := le_max_left _ _
  have hMψ₀_nn : 0 ≤ P.M_ψ₀ := by linarith [P.hMψ₀]
  have hMψ₁_nn : 0 ≤ P.M_ψ₁ := by linarith [P.hMψ₁]
  have hCwI_nn : 0 ≤ P.C_wI := by linarith [P.hCwI]
  have hCM_pos : 0 < P.C_M := lt_of_lt_of_le P.hcM P.hCM
  obtain ⟨L_sc, hLsc_2, hLsc⟩ := omega27_scales_threshold P
  obtain ⟨L7, hL7_2, hL7⟩ := exists_const_mul_rpow_mul_exp_neg_le
    ((max 1 P.C_M) ^ 26 * P.C_wI) (26 * 0.996) P.c_exc 0.001 (-(11.874 : ℝ))
    (by positivity) P.hcexc (by norm_num)
  let C_ind_pref : ℝ := 16 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * v₀ ^ 26 * C_V ^ 26
  let C_ind_C0 : ℝ := C_ind_pref * (2 : ℝ) ^ 26
  let C_ind_ε : ℝ := C_ind_pref * ((P.C_M / P.c_J ^ 26) * (2 : ℝ) ^ 26 + 1)
  have hCind_C0_nn : 0 ≤ C_ind_C0 := by positivity
  have hCind_ε_nn : 0 ≤ C_ind_ε := by have := P.hcJ; positivity
  obtain ⟨L8, hL8_2, hL8⟩ := exists_const_mul_rpow_le_rpow
    (9 * ((4 : ℝ) ^ 26) ^ 2 * max C_ind_C0 C_ind_ε * C_ind_ε) (-(11.874 : ℝ)) (-(11.6 : ℝ))
    (by positivity) (by norm_num)
  let L₀ : ℝ := max (max L_sc L7) L8
  refine ⟨L₀, le_trans hLsc_2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro L J R cap D p_min ε_tail ε_exc hL hD
  have hL_sc : L_sc ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_7 : L7 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_8 : L8 ≤ L := le_trans (le_max_right _ _) hL
  have hL1_ge : 1 ≤ L := by linarith [le_trans hLsc_2 hL_sc]
  have hL_pos : 0 < L := by linarith
  obtain ⟨_, _, h4R_le_p, _⟩ := hLsc hL_sc hD
  have hpmin_pos : 0 < p_min := lt_of_lt_of_le (Real.exp_pos _) hD.hpmin_lo
  have hSband_le2 : 1 + 2 * (2 * (R : ℝ) + 1) / p_min ≤ 2 := by
    have : 2 * (2 * (R : ℝ) + 1) / p_min ≤ 1 := by rw [div_le_one hpmin_pos]; linarith
    linarith
  have hcap_le : max 1 (cap : ℝ) ≤ max 1 P.C_M * L ^ (0.996 : ℝ) := by
    have h1L : (1 : ℝ) ≤ L ^ (0.996 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    exact max_le (by
      have := mul_le_mul (le_max_left 1 P.C_M) h1L zero_le_one (by positivity); linarith)
      (hD.hcap_hi.trans (mul_le_mul_of_nonneg_right (le_max_right 1 P.C_M) (by positivity)))
  have hcap26_le : (max 1 (cap : ℝ)) ^ 26 ≤ (max 1 P.C_M) ^ 26 * L ^ (26 * (0.996 : ℝ)) := by
    calc
      (max 1 (cap : ℝ)) ^ 26 ≤ (max 1 P.C_M * L ^ (0.996 : ℝ)) ^ 26 := pow_le_pow_left₀ (by positivity) hcap_le 26
      _ = (max 1 P.C_M) ^ 26 * (L ^ (0.996 : ℝ)) ^ 26 := mul_pow _ _ _
      _ = (max 1 P.C_M) ^ 26 * L ^ (26 * (0.996 : ℝ)) := by
            rw [← Real.rpow_natCast (L ^ (0.996 : ℝ)) 26, ← Real.rpow_mul (le_of_lt hL_pos)]
            congr 2; push_cast; ring
  dsimp only
  have hmaxS : max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ≤ 2 := max_le (by norm_num) hSband_le2
  have hC0_le : C_ind_pref * (max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min)) ^ 26 ≤ C_ind_C0 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmaxS 26) (by positivity)
  have hcapJ : (cap : ℝ) / ((J + 1 : ℕ) : ℝ) ^ 26 ≤ (P.C_M / P.c_J ^ 26) * L ^ (-(11.874 : ℝ)) := by
    have hJ26 : P.c_J ^ 26 * L ^ (26 * (0.495 : ℝ)) ≤ ((J + 1 : ℕ) : ℝ) ^ 26 := by
      calc
        P.c_J ^ 26 * L ^ (26 * (0.495 : ℝ))
            = (P.c_J * L ^ (0.495 : ℝ)) ^ 26 := by
              rw [mul_pow, ← Real.rpow_natCast (L ^ (0.495 : ℝ)) 26, ← Real.rpow_mul (le_of_lt hL_pos)]
              congr 2; push_cast; ring
        _ ≤ ((J + 1 : ℕ) : ℝ) ^ 26 := pow_le_pow_left₀ (by have := P.hcJ; positivity) hD.hJ_lo 26
    have hJ_pos : 0 < P.c_J ^ 26 * L ^ (26 * (0.495 : ℝ)) := by have := P.hcJ; positivity
    have hdiv := div_le_div₀ (by positivity) hD.hcap_hi hJ_pos hJ26
    have hpow : L ^ (0.996 : ℝ) / L ^ (26 * (0.495 : ℝ)) = L ^ (-(11.874 : ℝ)) := by
      rw [← Real.rpow_sub hL_pos]; norm_num
    calc
      (cap : ℝ) / ((J + 1 : ℕ) : ℝ) ^ 26
          ≤ (P.C_M * L ^ (0.996 : ℝ)) / (P.c_J ^ 26 * L ^ (26 * (0.495 : ℝ))) := hdiv
      _ = (P.C_M / P.c_J ^ 26) * (L ^ (0.996 : ℝ) / L ^ (26 * (0.495 : ℝ))) := by ring
      _ = (P.C_M / P.c_J ^ 26) * L ^ (-(11.874 : ℝ)) := by rw [hpow]
  have hexc_le : (max 1 (cap : ℝ)) ^ 26 * P.C_wI * ε_exc ≤ L ^ (-(11.874 : ℝ)) := by
    have h1a := mul_le_mul_of_nonneg_right hcap26_le hCwI_nn
    have h1b := mul_le_mul h1a hD.hεexc_le hD.hεexc_nn (by positivity)
    exact (h1b.trans (le_of_eq (by ring))).trans (hL7 L hL_7)
  have hε_le :
      C_ind_pref * ((cap : ℝ) / ((J + 1 : ℕ) : ℝ) ^ 26 * (max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min)) ^ 26 +
        (max 1 (cap : ℝ)) ^ 26 * P.C_wI * ε_exc) ≤ C_ind_ε * L ^ (-(11.874 : ℝ)) := by
    have h1 := mul_le_mul hcapJ (pow_le_pow_left₀ (by positivity) hmaxS 26) (by positivity)
      (by have := P.hcJ; positivity)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add h1 hexc_le) (by positivity : 0 ≤ C_ind_pref)
    exact h2.trans (le_of_eq (by dsimp only [C_ind_ε]; ring))
  have hε_le1 : C_ind_ε * L ^ (-(11.874 : ℝ)) ≤ C_ind_ε := by
    have h1 := Real.rpow_le_one_of_one_le_of_nonpos hL1_ge (by norm_num : -(11.874 : ℝ) ≤ 0)
    exact (mul_le_mul_of_nonneg_left h1 hCind_ε_nn).trans (le_of_eq (mul_one _))
  have hsq_le :
      ((4 : ℝ) ^ 26) ^ 2 *
        (max (C_ind_pref * (max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min)) ^ 26)
            (C_ind_pref * ((cap : ℝ) / ((J + 1 : ℕ) : ℝ) ^ 26 *
              (max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min)) ^ 26 + (max 1 (cap : ℝ)) ^ 26 * P.C_wI * ε_exc)) *
          (C_ind_pref * ((cap : ℝ) / ((J + 1 : ℕ) : ℝ) ^ 26 *
            (max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min)) ^ 26 + (max 1 (cap : ℝ)) ^ 26 * P.C_wI * ε_exc))) ≤
      (L ^ (-(5.8 : ℝ)) / 3) ^ 2 := by
    have hmax_le : max _ _ ≤ max C_ind_C0 C_ind_ε := max_le_max hC0_le (hε_le.trans hε_le1)
    have hprod := mul_le_mul hmax_le hε_le
      (by have := hD.hεexc_nn; positivity) (le_trans hCind_C0_nn (le_max_left _ _))
    have hpow_sq : (L ^ (-(5.8 : ℝ))) ^ 2 = L ^ (-(11.6 : ℝ)) := by
      rw [← Real.rpow_natCast (L ^ (-(5.8 : ℝ))) 2, ← Real.rpow_mul (le_of_lt hL_pos)]; norm_num
    rw [div_pow, hpow_sq, le_div_iff₀ (by norm_num : (0 : ℝ) < (3 : ℝ) ^ 2)]
    calc
      ((4 : ℝ) ^ 26) ^ 2 * (max _ _ * _) * (3 : ℝ) ^ 2
          = 9 * ((4 : ℝ) ^ 26) ^ 2 * (max _ _ * _) := by ring
      _ ≤ 9 * ((4 : ℝ) ^ 26) ^ 2 * (max C_ind_C0 C_ind_ε * (C_ind_ε * L ^ (-(11.874 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (9 * ((4 : ℝ) ^ 26) ^ 2 * max C_ind_C0 C_ind_ε * C_ind_ε) * L ^ (-(11.874 : ℝ)) := by ring
      _ ≤ L ^ (-(11.6 : ℝ)) := hL8 L hL_8
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

/-- Helper 1d: `B_arc ≤ L ^ (-5.8) / 3`. -/
private lemma omega27_Barc_threshold (P : Omega27ScalingConstants) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {L : ℝ} {J R cap : ℕ} {D : DyadOperatorData 26 J} {p_min ε_tail ε_exc : ℝ},
        L₀ ≤ L → Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
        let v₀ : ℝ := schurV0 P.ρ
        let S_band : ℝ := 1 + 2 * (2 * (R : ℝ) + 1) / p_min
        let M_arc : ℝ := P.C_arc * L ^ (21 : ℝ) / D.Y
        let C_arc_box : ℝ := max 16 P.R_ψ₁
        let C_arc_0 : ℝ := 80 * P.R_ψ₁ * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (D.Y * M_arc) * v₀ ^ 26 *
          (max 1 S_band) ^ 26
        let ε_arc : ℝ := 135 * C_arc_box ^ 2 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (D.Y * M_arc) * v₀ ^ 26 *
          (max 1 (1 / ((1 - |(ϑ : ℝ)|) * ((1 : ℝ) / 2)))) ^ 26 *
          (max 1 (cap : ℝ)) ^ 26 * (max 1 S_band) ^ 26 * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5))
        (4 : ℝ) ^ 26 * Real.sqrt (max C_arc_0 ε_arc * ε_arc) ≤ L ^ (-(5.8 : ℝ)) / 3 := by
  let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
  let v₀ : ℝ := schurV0 P.ρ
  have hv₀_ge : 1 ≤ v₀ := schurV0_ge_one P.hρ0 P.hρ1
  let C_V : ℝ := max 1 (1 / ((1 - |(ϑ : ℝ)|) * ((1 : ℝ) / 2)))
  have hCV_ge1 : 1 ≤ C_V := le_max_left _ _
  let C_arc_box : ℝ := max 16 P.R_ψ₁
  have hRψ₁_nn : 0 ≤ P.R_ψ₁ := by linarith [P.hRψ₁]
  have hMψ₀_nn : 0 ≤ P.M_ψ₀ := by linarith [P.hMψ₀]
  have hMψ₁_nn : 0 ≤ P.M_ψ₁ := by linarith [P.hMψ₁]
  have hCarc_nn : 0 ≤ P.C_arc := by linarith [P.hCarc]
  let c_min_arc : ℝ := min P.c_p (P.c_Y / 5)
  have hc_min_pos : 0 < c_min_arc := lt_min P.hcp (by linarith [P.hcY])
  let C_arc0_c : ℝ := 80 * P.R_ψ₁ * P.M_ψ₀ ^ 2 * P.M_ψ₁ * P.C_arc * v₀ ^ 26 * (2 : ℝ) ^ 26
  let C_arcε_c : ℝ := 135 * C_arc_box ^ 2 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * P.C_arc * v₀ ^ 26 * C_V ^ 26 *
    (max 1 P.C_M) ^ 26 * (2 : ℝ) ^ 26 * 2
  have hCarcε_nn : 0 ≤ C_arcε_c := by positivity
  obtain ⟨L_sc, hLsc_2, hLsc⟩ := omega27_scales_threshold P
  obtain ⟨L10, hL10_2, hL10⟩ := exists_const_mul_rpow_mul_exp_neg_le
    C_arcε_c (21 + 26 * 0.996) c_min_arc 0.001 0 hCarcε_nn hc_min_pos (by norm_num)
  obtain ⟨L11, hL11_2, hL11⟩ := exists_const_mul_rpow_mul_exp_neg_le
    (9 * ((4 : ℝ) ^ 26) ^ 2 * max C_arc0_c 1 * C_arcε_c) (21 + 21 + 26 * 0.996) c_min_arc 0.001 (-(11.6 : ℝ))
    (by positivity) hc_min_pos (by norm_num)
  let L₀ : ℝ := max (max L_sc L10) L11
  refine ⟨L₀, le_trans hLsc_2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro L J R cap D p_min ε_tail ε_exc hL hD
  have hL_sc : L_sc ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_10 : L10 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_11 : L11 ≤ L := le_trans (le_max_right _ _) hL
  have hL1_ge : 1 ≤ L := by linarith [le_trans hLsc_2 hL_sc]
  have hL_pos : 0 < L := by linarith
  obtain ⟨hY_ge1, _, h4R_le_p, _⟩ := hLsc hL_sc hD
  have hpmin_pos : 0 < p_min := lt_of_lt_of_le (Real.exp_pos _) hD.hpmin_lo
  have hSband_le2 : 1 + 2 * (2 * (R : ℝ) + 1) / p_min ≤ 2 := by
    have : 2 * (2 * (R : ℝ) + 1) / p_min ≤ 1 := by rw [div_le_one hpmin_pos]; linarith
    linarith
  have hY_neg15 : D.Y ^ (-(1 : ℝ) / 5) ≤ Real.exp (-(P.c_Y / 5) * L ^ (0.001 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hD.hY_lo (by norm_num : -(1 : ℝ) / 5 ≤ 0)
    rw [← Real.exp_mul] at h1
    exact h1.trans (le_of_eq (congrArg Real.exp (by ring)))
  have hp_inv_le : p_min⁻¹ ≤ Real.exp (-P.c_p * L ^ (0.001 : ℝ)) := by
    calc
      p_min⁻¹ ≤ (Real.exp (P.c_p * L ^ (0.001 : ℝ)))⁻¹ := inv_anti₀ (Real.exp_pos _) hD.hpmin_lo
      _ = Real.exp (-P.c_p * L ^ (0.001 : ℝ)) := by rw [← Real.exp_neg]; ring_nf
  have hcap_le : max 1 (cap : ℝ) ≤ max 1 P.C_M * L ^ (0.996 : ℝ) := by
    have h1L : (1 : ℝ) ≤ L ^ (0.996 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    exact max_le (by
      have := mul_le_mul (le_max_left 1 P.C_M) h1L zero_le_one (by positivity); linarith)
      (hD.hcap_hi.trans (mul_le_mul_of_nonneg_right (le_max_right 1 P.C_M) (by positivity)))
  have hcap26_le : (max 1 (cap : ℝ)) ^ 26 ≤ (max 1 P.C_M) ^ 26 * L ^ (26 * (0.996 : ℝ)) := by
    calc
      (max 1 (cap : ℝ)) ^ 26 ≤ (max 1 P.C_M * L ^ (0.996 : ℝ)) ^ 26 := pow_le_pow_left₀ (by positivity) hcap_le 26
      _ = (max 1 P.C_M) ^ 26 * (L ^ (0.996 : ℝ)) ^ 26 := mul_pow _ _ _
      _ = (max 1 P.C_M) ^ 26 * L ^ (26 * (0.996 : ℝ)) := by
            rw [← Real.rpow_natCast (L ^ (0.996 : ℝ)) 26, ← Real.rpow_mul (le_of_lt hL_pos)]
            congr 2; push_cast; ring
  dsimp only
  have hY_ne : D.Y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hY_ge1)
  have hY_cancel : D.Y * (P.C_arc * L ^ (21 : ℝ) / D.Y) = P.C_arc * L ^ (21 : ℝ) := by field_simp [hY_ne]
  rw [hY_cancel]
  have hmaxS : max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ≤ 2 := max_le (by norm_num) hSband_le2
  let C0_val : ℝ := 80 * P.R_ψ₁ * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (P.C_arc * L ^ (21 : ℝ)) * v₀ ^ 26 *
    (max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min)) ^ 26
  let ε_val : ℝ := 135 * C_arc_box ^ 2 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (P.C_arc * L ^ (21 : ℝ)) * v₀ ^ 26 *
    C_V ^ 26 * (max 1 (cap : ℝ)) ^ 26 * (max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min)) ^ 26 *
    (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5))
  have hC0_le : C0_val ≤ C_arc0_c * L ^ (21 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmaxS 26)
      (by positivity : 0 ≤ 80 * P.R_ψ₁ * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (P.C_arc * L ^ (21 : ℝ)) * v₀ ^ 26)
    exact h1.trans (le_of_eq (by dsimp only [C_arc0_c]; ring))
  have hsum_exp : p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5) ≤ 2 * Real.exp (-c_min_arc * L ^ (0.001 : ℝ)) := by
    have h1 : Real.exp (-P.c_p * L ^ (0.001 : ℝ)) ≤ Real.exp (-c_min_arc * L ^ (0.001 : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))
    have h2 : Real.exp (-(P.c_Y / 5) * L ^ (0.001 : ℝ)) ≤ Real.exp (-c_min_arc * L ^ (0.001 : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity))
    linarith [hp_inv_le.trans h1, hY_neg15.trans h2]
  have hε_le : ε_val ≤ C_arcε_c * L ^ (21 + 26 * (0.996 : ℝ)) * Real.exp (-c_min_arc * L ^ (0.001 : ℝ)) := by
    have hpow : L ^ (21 : ℝ) * L ^ (26 * (0.996 : ℝ)) = L ^ (21 + 26 * (0.996 : ℝ)) :=
      (Real.rpow_add hL_pos _ _).symm
    have hpref_nn : 0 ≤ 135 * C_arc_box ^ 2 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (P.C_arc * L ^ (21 : ℝ)) * v₀ ^ 26 * C_V ^ 26 := by
      positivity
    have h1 := mul_le_mul hcap26_le (pow_le_pow_left₀ (by positivity) hmaxS 26) (by positivity) (by positivity)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hpref_nn) hsum_exp (by positivity) (by positivity)
    calc
      ε_val = 135 * C_arc_box ^ 2 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (P.C_arc * L ^ (21 : ℝ)) * v₀ ^ 26 * C_V ^ 26 *
            ((max 1 (cap : ℝ)) ^ 26 * (max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min)) ^ 26) *
            (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5)) := by dsimp only [ε_val]; ring
      _ ≤ 135 * C_arc_box ^ 2 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (P.C_arc * L ^ (21 : ℝ)) * v₀ ^ 26 * C_V ^ 26 *
            ((max 1 P.C_M) ^ 26 * L ^ (26 * (0.996 : ℝ)) * (2 : ℝ) ^ 26) *
            (2 * Real.exp (-c_min_arc * L ^ (0.001 : ℝ))) := h2
      _ = C_arcε_c * (L ^ (21 : ℝ) * L ^ (26 * (0.996 : ℝ))) * Real.exp (-c_min_arc * L ^ (0.001 : ℝ)) := by
            dsimp only [C_arcε_c]; ring
      _ = C_arcε_c * L ^ (21 + 26 * (0.996 : ℝ)) * Real.exp (-c_min_arc * L ^ (0.001 : ℝ)) := by rw [hpow]
  have hε_le_L21 :
      C_arcε_c * L ^ (21 + 26 * (0.996 : ℝ)) * Real.exp (-c_min_arc * L ^ (0.001 : ℝ)) ≤ L ^ (21 : ℝ) := by
    have h10 := hL10 L hL_10; rw [Real.rpow_zero] at h10
    exact h10.trans (Real.one_le_rpow hL1_ge (by norm_num))
  have hmax_le : max C0_val ε_val ≤ max C_arc0_c 1 * L ^ (21 : ℝ) := by
    refine max_le (hC0_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      ((hε_le.trans hε_le_L21).trans ?_)
    have := mul_le_mul_of_nonneg_right (le_max_right C_arc0_c 1) (Real.rpow_nonneg (le_of_lt hL_pos) (21 : ℝ))
    rwa [one_mul] at this
  have hsq_le : ((4 : ℝ) ^ 26) ^ 2 * (max C0_val ε_val * ε_val) ≤ (L ^ (-(5.8 : ℝ)) / 3) ^ 2 := by
    have hε_nn : 0 ≤ ε_val := by dsimp only [ε_val]; positivity
    have hprod := mul_le_mul hmax_le hε_le hε_nn (by positivity)
    have hpow : L ^ (21 : ℝ) * L ^ (21 + 26 * (0.996 : ℝ)) = L ^ (21 + 21 + 26 * (0.996 : ℝ)) := by
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    have hpow_sq : (L ^ (-(5.8 : ℝ))) ^ 2 = L ^ (-(11.6 : ℝ)) := by
      rw [← Real.rpow_natCast (L ^ (-(5.8 : ℝ))) 2, ← Real.rpow_mul (le_of_lt hL_pos)]; norm_num
    rw [div_pow, hpow_sq, le_div_iff₀ (by norm_num : (0 : ℝ) < (3 : ℝ) ^ 2)]
    calc
      ((4 : ℝ) ^ 26) ^ 2 * (max C0_val ε_val * ε_val) * (3 : ℝ) ^ 2
          = 9 * ((4 : ℝ) ^ 26) ^ 2 * (max C0_val ε_val * ε_val) := by ring
      _ ≤ 9 * ((4 : ℝ) ^ 26) ^ 2 *
            ((max C_arc0_c 1 * L ^ (21 : ℝ)) *
              (C_arcε_c * L ^ (21 + 26 * (0.996 : ℝ)) * Real.exp (-c_min_arc * L ^ (0.001 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 9 * ((4 : ℝ) ^ 26) ^ 2 * max C_arc0_c 1 * C_arcε_c *
            (L ^ (21 : ℝ) * L ^ (21 + 26 * (0.996 : ℝ))) * Real.exp (-c_min_arc * L ^ (0.001 : ℝ)) := by ring
      _ = 9 * ((4 : ℝ) ^ 26) ^ 2 * max C_arc0_c 1 * C_arcε_c *
            L ^ (21 + 21 + 26 * (0.996 : ℝ)) * Real.exp (-c_min_arc * L ^ (0.001 : ℝ)) := by rw [hpow]
      _ ≤ L ^ (-(11.6 : ℝ)) := hL11 L hL_11
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

/-- **Part 1 of `K = 26` Budget Discharging (`hbudget` of `symO_unmodified_contraction`):**
there exists an explicit threshold `L₀ ≥ 2` depending only on `P` such that for all `L ≥ L₀` and
any dyad satisfying `Omega27DyadAt P L D R cap p_min ε_tail ε_exc`, the basic scale inequalities
and the full three-part contraction budget `B₀ + B_ind + B_arc ≤ L ^ (-5.8)` hold! -/
theorem omega27_unmodified_budget_threshold (P : Omega27ScalingConstants) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {L : ℝ} {J R cap : ℕ} {D : DyadOperatorData 26 J} {p_min ε_tail ε_exc : ℝ},
        L₀ ≤ L → Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
        let v₀ : ℝ := schurV0 P.ρ
        let S_band : ℝ := 1 + 2 * (2 * (R : ℝ) + 1) / p_min
        let Δ_atom : ℝ := 4 / p_min
        let D_maj : ℝ := L ^ (7 : ℝ)
        let M_arc : ℝ := P.C_arc * L ^ (21 : ℝ) / D.Y
        let K_geom_row : ℝ := omega27Kgeom P L
        let C_box : ℝ := 512 * 256 * P.R_ψ₁
        let G_div_Y : ℝ := (480 * C_box ^ 2 + 2) * ((1 + Real.log D.Y) / D_maj) +
          (208 * C_box) * (D.Y ^ (-(1 : ℝ) / 5) * (1 + Real.log D.Y))
        let B₀ : ℝ := 3 * P.C_μ * P.M_ψ₀ ^ 2 * (P.C_hat * G_div_Y + ε_tail * (150 * C_box ^ 2)) +
          (26 : ℝ) * K_geom_row * S_band ^ (26 - 1) * Δ_atom
        let C_ind_0 : ℝ := 16 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * v₀ ^ 26 *
          (max 1 (1 / ((1 - |(ϑ : ℝ)|) * ((1 : ℝ) / 2)))) ^ 26 * (max 1 S_band) ^ 26
        let ε_ind : ℝ := 16 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * v₀ ^ 26 *
          (max 1 (1 / ((1 - |(ϑ : ℝ)|) * ((1 : ℝ) / 2)))) ^ 26 *
          (((cap : ℝ) / (((J + 1 : ℕ) : ℝ) ^ 26)) * (max 1 S_band) ^ 26 +
            (max 1 (cap : ℝ)) ^ 26 * P.C_wI * ε_exc)
        let B_ind : ℝ := (4 : ℝ) ^ 26 * Real.sqrt (max C_ind_0 ε_ind * ε_ind)
        let C_arc_box : ℝ := max 16 P.R_ψ₁
        let C_arc_0 : ℝ := 80 * P.R_ψ₁ * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (D.Y * M_arc) * v₀ ^ 26 *
          (max 1 S_band) ^ 26
        let ε_arc : ℝ := 135 * C_arc_box ^ 2 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (D.Y * M_arc) * v₀ ^ 26 *
          (max 1 (1 / ((1 - |(ϑ : ℝ)|) * ((1 : ℝ) / 2)))) ^ 26 *
          (max 1 (cap : ℝ)) ^ 26 * (max 1 S_band) ^ 26 * (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5))
        let B_arc : ℝ := (4 : ℝ) ^ 26 * Real.sqrt (max C_arc_0 ε_arc * ε_arc)
        1 ≤ D.Y ∧ 2 * D_maj ≤ D.Y ∧ 4 * (2 * (R : ℝ) + 1) ≤ p_min ∧
        2 * 26 * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1) ≤ p_min ∧
        B₀ + B_ind + B_arc ≤ L ^ (-(5.8 : ℝ)) := by
  obtain ⟨L1, hL1_2, hSc⟩ := omega27_scales_threshold P
  obtain ⟨L2, _, hB0⟩ := omega27_B0_threshold P
  obtain ⟨L3, _, hBi⟩ := omega27_Bind_threshold P
  obtain ⟨L4, _, hBa⟩ := omega27_Barc_threshold P
  let L₀ : ℝ := max (max L1 L2) (max L3 L4)
  refine ⟨L₀, le_trans hL1_2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro L J R cap D p_min ε_tail ε_exc hL hD
  obtain ⟨h1, h2, h3, h4⟩ := hSc (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL) hD
  have hb0 := hB0 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL) hD
  have hbi := hBi (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL) hD
  have hba := hBa (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL) hD
  refine ⟨h1, h2, h3, h4, ?_⟩
  dsimp only at hb0 hbi hba ⊢
  linarith [hb0, hbi, hba]

/-- Lightweight standalone bound `(1 + 2(2R+1)/p_min)^(26(J+1)) ≤ exp 1`. -/
private lemma omega27_Binit_le_exp {J R : ℕ} {p_min : ℝ} (hpmin_pos : 0 < p_min)
    (hKJ_le_p : 2 * 26 * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1) ≤ p_min) :
    (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ (26 * (J + 1)) ≤ Real.exp 1 := by
  have h1 : 1 + 2 * (2 * (R : ℝ) + 1) / p_min ≤ Real.exp (2 * (2 * (R : ℝ) + 1) / p_min) := by
    linarith [Real.add_one_le_exp (2 * (2 * (R : ℝ) + 1) / p_min)]
  calc
    (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ (26 * (J + 1))
        ≤ (Real.exp (2 * (2 * (R : ℝ) + 1) / p_min)) ^ (26 * (J + 1)) :=
          pow_le_pow_left₀ (by positivity) h1 _
    _ = Real.exp (((26 * (J + 1) : ℕ) : ℝ) * (2 * (2 * (R : ℝ) + 1) / p_min)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ?_
          have heq : ((26 * (J + 1) : ℕ) : ℝ) * (2 * (2 * (R : ℝ) + 1) / p_min) =
              (2 * 26 * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1)) / p_min := by push_cast; ring
          rw [heq, div_le_one hpmin_pos]; exact hKJ_le_p

/-- Helper 2a: `hSlot_pos`, `hBO_le`, and `hHigh_pref`. -/
private lemma omega27_BO_and_high_pref_threshold (P : Omega27ScalingConstants) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {L : ℝ} {J R cap : ℕ} {D : DyadOperatorData 26 J} {p_min ε_tail ε_exc : ℝ},
        L₀ ≤ L → Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
        let v₀ : ℝ := schurV0 P.ρ
        let S_band : ℝ := 1 + 2 * (2 * (R : ℝ) + 1) / p_min
        let B_init : ℝ := S_band ^ (26 * (J + 1))
        let B_G : ℝ := Real.exp (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52)
        let B_O : ℝ := omega27Kgeom P L * (1 + v₀) ^ 26 * (max 1 (S_band + (cap : ℝ) * ((1 : ℝ) / 2)⁻¹)) ^ 26
        1 ≤ reflectedSlotCount 26 J R cap ∧
        B_O ≤ L ^ (48 : ℝ) ∧
        B_init * B_G ^ (2 * R + 1) * B_O ^ (2 * R) ≤ L ^ ((48 : ℝ) * (2 * (R : ℝ) + 1)) := by
  let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
  let v₀ : ℝ := schurV0 P.ρ
  have hv₀_ge : 1 ≤ v₀ := schurV0_ge_one P.hρ0 P.hρ1
  let B_G : ℝ := Real.exp (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52)
  let C_K : ℝ := P.C_det * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (1 + 5 * P.R_ψ₁ * P.C_arc)
  have hCdet_nn : 0 ≤ P.C_det := by linarith [P.hCdet]
  have hRψ₁_nn : 0 ≤ P.R_ψ₁ := by linarith [P.hRψ₁]
  have hMψ₀_nn : 0 ≤ P.M_ψ₀ := by linarith [P.hMψ₀]
  have hMψ₁_nn : 0 ≤ P.M_ψ₁ := by linarith [P.hMψ₁]
  have hCarc_nn : 0 ≤ P.C_arc := by linarith [P.hCarc]
  have hCM_nn : 0 ≤ P.C_M := le_of_lt (lt_of_lt_of_le P.hcM P.hCM)
  have hCK_nn : 0 ≤ C_K := by positivity
  let C_BO : ℝ := C_K * (1 + v₀) ^ 26 * (2 + 2 * P.C_M) ^ 26
  obtain ⟨L_sc, hLsc_2, hLsc⟩ := omega27_scales_threshold P
  obtain ⟨L1, _, hL1⟩ := exists_const_mul_rpow_le_rpow (B_G * C_BO) (21 + 26 * (0.996 : ℝ)) 48
    (by positivity) (by norm_num)
  obtain ⟨L2, _, hL2⟩ := exists_const_mul_rpow_le_rpow (Real.exp 1 * B_G) 0 48
    (by positivity) (by norm_num)
  let L₀ : ℝ := max (max L_sc L1) L2
  refine ⟨L₀, le_trans hLsc_2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro L J R cap D p_min ε_tail ε_exc hL hD
  have hL_sc : L_sc ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_1 : L1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_2 : L2 ≤ L := le_trans (le_max_right _ _) hL
  have hL1_ge : 1 ≤ L := by linarith [le_trans hLsc_2 hL_sc]
  have hL_pos : 0 < L := by linarith
  obtain ⟨_, _, h4R_le_p, hKJ_le_p⟩ := hLsc hL_sc hD
  have hpmin_pos : 0 < p_min := lt_of_lt_of_le (Real.exp_pos _) hD.hpmin_lo
  have hSband_le2 : 1 + 2 * (2 * (R : ℝ) + 1) / p_min ≤ 2 := by
    have : 2 * (2 * (R : ℝ) + 1) / p_min ≤ 1 := by rw [div_le_one hpmin_pos]; linarith
    linarith
  have hBinit_le : (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ (26 * (J + 1)) ≤ Real.exp 1 :=
    omega27_Binit_le_exp hpmin_pos hKJ_le_p
  have hKgeom_le : omega27Kgeom P L ≤ C_K * L ^ (21 : ℝ) := by
    unfold omega27Kgeom; dsimp only [C_K]
    have h1L21 : (1 : ℝ) ≤ L ^ (21 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    have hM_nn : 0 ≤ P.C_det * P.M_ψ₀ ^ 2 * P.M_ψ₁ := by positivity
    have hinner : 1 + 5 * P.R_ψ₁ * P.C_arc * L ^ (21 : ℝ) ≤ (1 + 5 * P.R_ψ₁ * P.C_arc) * L ^ (21 : ℝ) := by
      have : (1 + 5 * P.R_ψ₁ * P.C_arc) * L ^ (21 : ℝ) = L ^ (21 : ℝ) + 5 * P.R_ψ₁ * P.C_arc * L ^ (21 : ℝ) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hinner hM_nn).trans (le_of_eq (by ring))
  have h1L996 : (1 : ℝ) ≤ L ^ (0.996 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
  have hS_cap_le : max 1 ((1 + 2 * (2 * (R : ℝ) + 1) / p_min) + (cap : ℝ) * ((1 : ℝ) / 2)⁻¹) ≤
      (2 + 2 * P.C_M) * L ^ (0.996 : ℝ) := by
    have h1 : (1 + 2 * (2 * (R : ℝ) + 1) / p_min) + (cap : ℝ) * ((1 : ℝ) / 2)⁻¹ ≤
        (2 + 2 * P.C_M) * L ^ (0.996 : ℝ) := by
      have hcap := hD.hcap_hi
      have hdiv : (cap : ℝ) * ((1 : ℝ) / 2)⁻¹ = 2 * (cap : ℝ) := by ring
      have hmul : (2 + 2 * P.C_M) * L ^ (0.996 : ℝ) = 2 * L ^ (0.996 : ℝ) + 2 * (P.C_M * L ^ (0.996 : ℝ)) := by ring
      linarith
    exact max_le (by
      have := mul_le_mul (by linarith : (1 : ℝ) ≤ 2 + 2 * P.C_M) h1L996 zero_le_one (by positivity); linarith) h1
  let BO : ℝ := omega27Kgeom P L * (1 + v₀) ^ 26 *
    (max 1 ((1 + 2 * (2 * (R : ℝ) + 1) / p_min) + (cap : ℝ) * ((1 : ℝ) / 2)⁻¹)) ^ 26
  have hBO_c : BO ≤ C_BO * L ^ (21 + 26 * (0.996 : ℝ)) := by
    have hpow : (max 1 ((1 + 2 * (2 * (R : ℝ) + 1) / p_min) + (cap : ℝ) * ((1 : ℝ) / 2)⁻¹)) ^ 26 ≤
        (2 + 2 * P.C_M) ^ 26 * L ^ (26 * (0.996 : ℝ)) := by
      calc
        _ ≤ ((2 + 2 * P.C_M) * L ^ (0.996 : ℝ)) ^ 26 := pow_le_pow_left₀ (by positivity) hS_cap_le 26
        _ = (2 + 2 * P.C_M) ^ 26 * (L ^ (0.996 : ℝ)) ^ 26 := mul_pow _ _ _
        _ = (2 + 2 * P.C_M) ^ 26 * L ^ (26 * (0.996 : ℝ)) := by
              rw [← Real.rpow_natCast (L ^ (0.996 : ℝ)) 26, ← Real.rpow_mul (le_of_lt hL_pos)]
              congr 2; push_cast; ring
    have hadd : L ^ (21 : ℝ) * L ^ (26 * (0.996 : ℝ)) = L ^ (21 + 26 * (0.996 : ℝ)) :=
      (Real.rpow_add hL_pos _ _).symm
    calc
      BO ≤ (C_K * L ^ (21 : ℝ)) * (1 + v₀) ^ 26 * ((2 + 2 * P.C_M) ^ 26 * L ^ (26 * (0.996 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hKgeom_le (by positivity)) hpow (by positivity) (by positivity)
      _ = C_BO * (L ^ (21 : ℝ) * L ^ (26 * (0.996 : ℝ))) := by dsimp only [C_BO]; ac_rfl
      _ = C_BO * L ^ (21 + 26 * (0.996 : ℝ)) := by rw [hadd]
  have hBG_ge1 : 1 ≤ B_G := Real.one_le_exp (by positivity)
  have hBG_BO_le : B_G * BO ≤ L ^ (48 : ℝ) := by
    calc
      B_G * BO ≤ B_G * (C_BO * L ^ (21 + 26 * (0.996 : ℝ))) := mul_le_mul_of_nonneg_left hBO_c (by positivity)
      _ = (B_G * C_BO) * L ^ (21 + 26 * (0.996 : ℝ)) := (mul_assoc _ _ _).symm
      _ ≤ L ^ (48 : ℝ) := hL1 L hL_1
  have hSlot_pos : 1 ≤ reflectedSlotCount 26 J R cap := by unfold reflectedSlotCount slotCount; omega
  have hBO_nn : 0 ≤ BO := by dsimp only [BO]; unfold omega27Kgeom; positivity
  have hBO_le : BO ≤ L ^ (48 : ℝ) := by
    calc
      BO = 1 * BO := (one_mul _).symm
      _ ≤ B_G * BO := mul_le_mul_of_nonneg_right hBG_ge1 hBO_nn
      _ ≤ L ^ (48 : ℝ) := hBG_BO_le
  have hHigh_pref :
      (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ (26 * (J + 1)) * B_G ^ (2 * R + 1) * BO ^ (2 * R) ≤
      L ^ ((48 : ℝ) * (2 * (R : ℝ) + 1)) := by
    have hinit_BG : Real.exp 1 * B_G ≤ L ^ (48 : ℝ) := by
      have h2 := hL2 L hL_2; rw [Real.rpow_zero, mul_one] at h2; exact h2
    have hpow_eq : L ^ (48 : ℝ) * (L ^ (48 : ℝ)) ^ (2 * R) = L ^ ((48 : ℝ) * (2 * (R : ℝ) + 1)) := by
      rw [← Real.rpow_natCast (L ^ (48 : ℝ)) (2 * R), ← Real.rpow_mul (le_of_lt hL_pos), ← Real.rpow_add hL_pos]
      congr 1; push_cast; ring
    calc
      (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ (26 * (J + 1)) * B_G ^ (2 * R + 1) * BO ^ (2 * R)
          = ((1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ (26 * (J + 1)) * B_G) * (B_G * BO) ^ (2 * R) := by
            rw [pow_succ B_G (2 * R), mul_pow B_G BO (2 * R)]
            exact (show ∀ a b c d : ℝ, a * (b * c) * d = (a * c) * (b * d) from fun _ _ _ _ => by ring) _ _ _ _
      _ ≤ (Real.exp 1 * B_G) * (L ^ (48 : ℝ)) ^ (2 * R) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hBinit_le (by positivity))
              (pow_le_pow_left₀ (mul_nonneg (by positivity) hBO_nn) hBG_BO_le (2 * R))
              (by positivity) (by positivity)
      _ ≤ L ^ (48 : ℝ) * (L ^ (48 : ℝ)) ^ (2 * R) := mul_le_mul_of_nonneg_right hinit_BG (by positivity)
      _ = L ^ ((48 : ℝ) * (2 * (R : ℝ) + 1)) := hpow_eq
  exact ⟨hSlot_pos, hBO_le, hHigh_pref⟩

/-- Helper 2b: `hq_half` and `hHigh_budget`. -/
private lemma omega27_high_rank_threshold (P : Omega27ScalingConstants) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {L : ℝ} {J R cap : ℕ} {D : DyadOperatorData 26 J} {p_min ε_tail ε_exc : ℝ},
        L₀ ≤ L → Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
        let v₀ : ℝ := schurV0 P.ρ
        let C_con : ℝ := max 1 (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 1)
        let n : ℕ := reflectedSlotCount 26 J R cap
        (n : ℝ) ^ 2 * C_con * (4 / p_min) ≤ 1 / 2 ∧
        L ^ ((48 : ℝ) * (2 * (R : ℝ) + 1)) * ((n : ℝ) ^ 2 * C_con * (4 / p_min)) ^ omega27Kappa0 P L R ≤
          L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
  let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
  let v₀ : ℝ := schurV0 P.ρ
  let C_con : ℝ := max 1 (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 1)
  let C_n : ℝ := 26 * P.C_J + 52 * P.C_R + 3 * P.C_R * P.C_M
  let C_κ : ℝ := 220 / P.c_p
  have hCn_nn : 0 ≤ C_n := by
    have := lt_of_lt_of_le P.hcJ P.hCJ; have := lt_of_lt_of_le P.hcR P.hCR
    have := lt_of_lt_of_le P.hcM P.hCM; positivity
  obtain ⟨L3, hL3_2, hL3⟩ := exists_const_mul_rpow_le_rpow C_n 1.494 1.5 hCn_nn (by norm_num)
  obtain ⟨L4, _, hL4⟩ := exists_const_mul_rpow_mul_exp_neg_le (4 * C_con) 3 (P.c_p / 2) 0.001 0
    (by positivity) (by linarith [P.hcp]) (by norm_num)
  obtain ⟨L5, _, hL5⟩ := exists_const_mul_rpow_mul_exp_neg_le 2 0 (P.c_p / 2) 0.001 0
    (by norm_num) (by linarith [P.hcp]) (by norm_num)
  let L₀ : ℝ := max (max L3 L4) L5
  refine ⟨L₀, le_trans hL3_2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro L J R cap D p_min ε_tail ε_exc hL hD
  have hL_3 : L3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_4 : L4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_5 : L5 ≤ L := le_trans (le_max_right _ _) hL
  have hL1_ge : 1 ≤ L := by linarith [le_trans hL3_2 hL_3]
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith [le_trans hL3_2 hL_3])
  have hn_le : (reflectedSlotCount 26 J R cap : ℝ) ≤ L ^ (1.5 : ℝ) := by
    have h2R1 : 2 * (R : ℝ) + 1 ≤ 3 * P.C_R * L ^ (0.498 : ℝ) := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hD.hR_ge1
      linarith [hD.hR_hi]
    have h1 : (reflectedSlotCount 26 J R cap : ℝ) ≤ C_n * L ^ (1.494 : ℝ) := by
      unfold reflectedSlotCount slotCount; push_cast
      have hJ_le : ((J : ℝ) + 1) ≤ P.C_J * L ^ (1.494 : ℝ) := by
        have h := hD.hJ_hi; push_cast at h
        exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num))
          (by linarith [P.hcJ, P.hCJ]))
      have hR_le : (R : ℝ) ≤ P.C_R * L ^ (1.494 : ℝ) :=
        hD.hR_hi.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num))
          (by linarith [P.hcR, P.hCR]))
      have hRcap : (2 * (R : ℝ) + 1) * (cap : ℝ) ≤ 3 * P.C_R * P.C_M * L ^ (1.494 : ℝ) := by
        have hpow : L ^ (0.498 : ℝ) * L ^ (0.996 : ℝ) = L ^ (1.494 : ℝ) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        calc
          (2 * (R : ℝ) + 1) * (cap : ℝ) ≤ (3 * P.C_R * L ^ (0.498 : ℝ)) * (P.C_M * L ^ (0.996 : ℝ)) :=
            mul_le_mul h2R1 hD.hcap_hi (Nat.cast_nonneg _) (by have := lt_of_lt_of_le P.hcR P.hCR; positivity)
          _ = 3 * P.C_R * P.C_M * (L ^ (0.498 : ℝ) * L ^ (0.996 : ℝ)) := by ring
          _ = 3 * P.C_R * P.C_M * L ^ (1.494 : ℝ) := by rw [hpow]
      dsimp only [C_n]; linarith
    exact h1.trans (hL3 L hL_3)
  have hpmin_pos : 0 < p_min := lt_of_lt_of_le (Real.exp_pos _) hD.hpmin_lo
  have hq_exp :
      (reflectedSlotCount 26 J R cap : ℝ) ^ 2 * C_con * (4 / p_min) ≤
      Real.exp (-(P.c_p / 2) * L ^ (0.001 : ℝ)) := by
    have hn2 : (reflectedSlotCount 26 J R cap : ℝ) ^ 2 ≤ L ^ (3 : ℝ) := by
      calc
        _ ≤ (L ^ (1.5 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le 2
        _ = L ^ (3 : ℝ) := by rw [← Real.rpow_natCast (L ^ (1.5 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hL_pos)]; norm_num
    have hp_inv : 4 / p_min ≤ 4 * Real.exp (-P.c_p * L ^ (0.001 : ℝ)) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc
        p_min⁻¹ ≤ (Real.exp (P.c_p * L ^ (0.001 : ℝ)))⁻¹ := inv_anti₀ (Real.exp_pos _) hD.hpmin_lo
        _ = Real.exp (-P.c_p * L ^ (0.001 : ℝ)) := by rw [← Real.exp_neg]; ring_nf
    have h4 := hL4 L hL_4; rw [Real.rpow_zero] at h4
    have hexp_split : Real.exp (-P.c_p * L ^ (0.001 : ℝ)) =
        Real.exp (-(P.c_p / 2) * L ^ (0.001 : ℝ)) * Real.exp (-(P.c_p / 2) * L ^ (0.001 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (reflectedSlotCount 26 J R cap : ℝ) ^ 2 * C_con * (4 / p_min)
          ≤ L ^ (3 : ℝ) * C_con * (4 * Real.exp (-P.c_p * L ^ (0.001 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hn2 (by positivity)) hp_inv (by positivity) (by positivity)
      _ = (4 * C_con * L ^ (3 : ℝ) * Real.exp (-(P.c_p / 2) * L ^ (0.001 : ℝ))) *
            Real.exp (-(P.c_p / 2) * L ^ (0.001 : ℝ)) := by rw [hexp_split]; ring
      _ ≤ 1 * Real.exp (-(P.c_p / 2) * L ^ (0.001 : ℝ)) :=
            mul_le_mul_of_nonneg_right h4 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(P.c_p / 2) * L ^ (0.001 : ℝ)) := one_mul _
  have hq_half : (reflectedSlotCount 26 J R cap : ℝ) ^ 2 * C_con * (4 / p_min) ≤ 1 / 2 := by
    have h5 := hL5 L hL_5; rw [Real.rpow_zero, mul_one] at h5
    linarith [hq_exp]
  have hHigh_budget :
      L ^ ((48 : ℝ) * (2 * (R : ℝ) + 1)) *
        ((reflectedSlotCount 26 J R cap : ℝ) ^ 2 * C_con * (4 / p_min)) ^ omega27Kappa0 P L R ≤
      L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
    have hκ_ge : C_κ * (2 * (R : ℝ) + 1) * Real.log L / L ^ (0.001 : ℝ) ≤ (omega27Kappa0 P L R : ℝ) :=
      Nat.le_ceil _
    have hq_pow :
        ((reflectedSlotCount 26 J R cap : ℝ) ^ 2 * C_con * (4 / p_min)) ^ omega27Kappa0 P L R ≤
        L ^ (-(110 : ℝ) * (2 * (R : ℝ) + 1)) := by
      have hpmin_pos : 0 < p_min := lt_of_lt_of_le (Real.exp_pos _) hD.hpmin_lo
      calc
        _ ≤ (Real.exp (-(P.c_p / 2) * L ^ (0.001 : ℝ))) ^ omega27Kappa0 P L R :=
            pow_le_pow_left₀ (by positivity) hq_exp _
        _ = Real.exp ((omega27Kappa0 P L R : ℝ) * (-(P.c_p / 2) * L ^ (0.001 : ℝ))) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-(110 : ℝ) * (2 * (R : ℝ) + 1) * Real.log L) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 := mul_le_mul_of_nonneg_right hκ_ge (by have := P.hcp; positivity : 0 ≤ (P.c_p / 2) * L ^ (0.001 : ℝ))
            have hsimp : C_κ * (2 * (R : ℝ) + 1) * Real.log L / L ^ (0.001 : ℝ) * ((P.c_p / 2) * L ^ (0.001 : ℝ)) =
                110 * (2 * (R : ℝ) + 1) * Real.log L := by
              dsimp only [C_κ]
              have hLp : L ^ (0.001 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hL_pos _)
              field_simp [ne_of_gt P.hcp, hLp]; ring
            rw [hsimp] at h1; linarith
        _ = L ^ (-(110 : ℝ) * (2 * (R : ℝ) + 1)) := by rw [Real.rpow_def_of_pos hL_pos, mul_comm (Real.log L)]
    calc
      L ^ ((48 : ℝ) * (2 * (R : ℝ) + 1)) * _
          ≤ L ^ ((48 : ℝ) * (2 * (R : ℝ) + 1)) * L ^ (-(110 : ℝ) * (2 * (R : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hq_pow (Real.rpow_nonneg (le_of_lt hL_pos) _)
      _ = L ^ ((48 : ℝ) * (2 * (R : ℝ) + 1) + -(110 : ℝ) * (2 * (R : ℝ) + 1)) := (Real.rpow_add hL_pos _ _).symm
      _ ≤ L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by linarith)
  exact ⟨hq_half, hHigh_budget⟩

/-- Helper 2c: `hEmem_budget`. -/
private lemma omega27_emem_threshold (P : Omega27ScalingConstants) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {L : ℝ} {J R cap : ℕ} {D : DyadOperatorData 26 J} {p_min ε_tail ε_exc : ℝ},
        L₀ ≤ L → Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
        let v₀ : ℝ := schurV0 P.ρ
        let S_band : ℝ := 1 + 2 * (2 * (R : ℝ) + 1) / p_min
        let B_init : ℝ := S_band ^ (26 * (J + 1))
        let v_big : ℝ := Real.exp 1 * Real.exp 1 * v₀
        let B_G_big : ℝ := Real.exp (v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52)
        let B_O_full : ℝ := omega27Kgeom P L * (1 + v_big) ^ 26 * (max 1 (S_band + ((1 : ℝ) / 2)⁻¹)) ^ 26 *
          (2 * (4 * (26 : ℝ) * (R : ℝ)) ^ 26)
        let B_O_keep : ℝ := omega27Kgeom P L * (1 + v_big) ^ 26 *
          (max 1 (S_band + (cap : ℝ) * ((1 : ℝ) / 2)⁻¹)) ^ 26
        (4 * (R : ℝ)) * (Real.exp 1)⁻¹ ^ (cap + 1) * B_init * B_G_big ^ (2 * R + 1) *
          (max B_O_full B_O_keep) ^ (2 * R) ≤ L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
  let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
  let v₀ : ℝ := schurV0 P.ρ
  have hv₀_ge : 1 ≤ v₀ := schurV0_ge_one P.hρ0 P.hρ1
  let v_big : ℝ := Real.exp 1 * Real.exp 1 * v₀
  let B_G_big : ℝ := Real.exp (v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52)
  let C_K : ℝ := P.C_det * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (1 + 5 * P.R_ψ₁ * P.C_arc)
  have hCdet_nn : 0 ≤ P.C_det := by linarith [P.hCdet]
  have hRψ₁_nn : 0 ≤ P.R_ψ₁ := by linarith [P.hRψ₁]
  have hMψ₀_nn : 0 ≤ P.M_ψ₀ := by linarith [P.hMψ₀]
  have hMψ₁_nn : 0 ≤ P.M_ψ₁ := by linarith [P.hMψ₁]
  have hCarc_nn : 0 ≤ P.C_arc := by linarith [P.hCarc]
  have hCR_pos : 0 < P.C_R := lt_of_lt_of_le P.hcR P.hCR
  have hCM_pos : 0 < P.C_M := lt_of_lt_of_le P.hcM P.hCM
  have hCK_nn : 0 ≤ C_K := by positivity
  let C_BOfull : ℝ := C_K * (1 + v_big) ^ 26 * (4 : ℝ) ^ 26 * (2 * (104 * P.C_R) ^ 26)
  let C_BOkeep : ℝ := C_K * (1 + v_big) ^ 26 * (2 + 2 * P.C_M) ^ 26
  let C_emem : ℝ := (4 * P.C_R + 1) + 0.498 + 1 + 3 * P.C_R * (v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52) + 107.5 * P.C_R
  obtain ⟨L_sc, hLsc_2, hLsc⟩ := omega27_scales_threshold P
  obtain ⟨L6, _, hL6⟩ := exists_const_mul_rpow_le_rpow C_BOfull (21 + 26 * (0.498 : ℝ)) 48 (by positivity) (by norm_num)
  obtain ⟨L7, _, hL7⟩ := exists_const_mul_rpow_le_rpow C_BOkeep (21 + 26 * (0.996 : ℝ)) 48 (by positivity) (by norm_num)
  obtain ⟨L8, _, hL8⟩ := exists_const_mul_rpow_le_rpow (C_emem * 10 / P.c_M) 0.598 0.996
    (by have := P.hcM; positivity) (by norm_num)
  let L₀ : ℝ := max (max L_sc L6) (max L7 L8)
  refine ⟨L₀, le_trans hLsc_2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro L J R cap D p_min ε_tail ε_exc hL hD
  have hL_sc : L_sc ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_6 : L6 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_7 : L7 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_8 : L8 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL1_ge : 1 ≤ L := by linarith [le_trans hLsc_2 hL_sc]
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith [le_trans hLsc_2 hL_sc])
  obtain ⟨_, _, h4R_le_p, hKJ_le_p⟩ := hLsc hL_sc hD
  have hpmin_pos : 0 < p_min := lt_of_lt_of_le (Real.exp_pos _) hD.hpmin_lo
  have hSband_le2 : 1 + 2 * (2 * (R : ℝ) + 1) / p_min ≤ 2 := by
    have : 2 * (2 * (R : ℝ) + 1) / p_min ≤ 1 := by rw [div_le_one hpmin_pos]; linarith
    linarith
  have hBinit_le : (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ (26 * (J + 1)) ≤ Real.exp 1 :=
    omega27_Binit_le_exp hpmin_pos hKJ_le_p
  have hKgeom_le : omega27Kgeom P L ≤ C_K * L ^ (21 : ℝ) := by
    unfold omega27Kgeom; dsimp only [C_K]
    have h1L21 : (1 : ℝ) ≤ L ^ (21 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    have hM_nn : 0 ≤ P.C_det * P.M_ψ₀ ^ 2 * P.M_ψ₁ := by positivity
    have hinner : 1 + 5 * P.R_ψ₁ * P.C_arc * L ^ (21 : ℝ) ≤ (1 + 5 * P.R_ψ₁ * P.C_arc) * L ^ (21 : ℝ) := by
      have : (1 + 5 * P.R_ψ₁ * P.C_arc) * L ^ (21 : ℝ) = L ^ (21 : ℝ) + 5 * P.R_ψ₁ * P.C_arc * L ^ (21 : ℝ) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hinner hM_nn).trans (le_of_eq (by ring))
  have h1L996 : (1 : ℝ) ≤ L ^ (0.996 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
  have hS_cap_le : max 1 ((1 + 2 * (2 * (R : ℝ) + 1) / p_min) + (cap : ℝ) * ((1 : ℝ) / 2)⁻¹) ≤
      (2 + 2 * P.C_M) * L ^ (0.996 : ℝ) := by
    have h1 : (1 + 2 * (2 * (R : ℝ) + 1) / p_min) + (cap : ℝ) * ((1 : ℝ) / 2)⁻¹ ≤
        (2 + 2 * P.C_M) * L ^ (0.996 : ℝ) := by
      have hcap := hD.hcap_hi
      have hdiv : (cap : ℝ) * ((1 : ℝ) / 2)⁻¹ = 2 * (cap : ℝ) := by ring
      have hmul : (2 + 2 * P.C_M) * L ^ (0.996 : ℝ) = 2 * L ^ (0.996 : ℝ) + 2 * (P.C_M * L ^ (0.996 : ℝ)) := by ring
      linarith
    exact max_le (by
      have := mul_le_mul (by linarith : (1 : ℝ) ≤ 2 + 2 * P.C_M) h1L996 zero_le_one (by positivity); linarith) h1
  dsimp only
  let B_full : ℝ := omega27Kgeom P L * (1 + v_big) ^ 26 *
    (max 1 ((1 + 2 * (2 * (R : ℝ) + 1) / p_min) + ((1 : ℝ) / 2)⁻¹)) ^ 26 *
    (2 * (4 * (26 : ℝ) * (R : ℝ)) ^ 26)
  let B_keep : ℝ := omega27Kgeom P L * (1 + v_big) ^ 26 *
    (max 1 ((1 + 2 * (2 * (R : ℝ) + 1) / p_min) + (cap : ℝ) * ((1 : ℝ) / 2)⁻¹)) ^ 26
  have hBO_full_le : B_full ≤ L ^ (48 : ℝ) := by
    have hmax4 : max 1 ((1 + 2 * (2 * (R : ℝ) + 1) / p_min) + ((1 : ℝ) / 2)⁻¹) ≤ 4 :=
      max_le (by norm_num) (by norm_num; linarith [hSband_le2])
    have hR26 : (4 * (26 : ℝ) * (R : ℝ)) ^ 26 ≤ (104 * P.C_R) ^ 26 * L ^ (26 * (0.498 : ℝ)) := by
      calc
        (4 * (26 : ℝ) * (R : ℝ)) ^ 26
            ≤ (104 * P.C_R * L ^ (0.498 : ℝ)) ^ 26 :=
              pow_le_pow_left₀ (by positivity) (by linarith [hD.hR_hi]) 26
        _ = (104 * P.C_R) ^ 26 * (L ^ (0.498 : ℝ)) ^ 26 := mul_pow _ _ _
        _ = (104 * P.C_R) ^ 26 * L ^ (26 * (0.498 : ℝ)) := by
              rw [← Real.rpow_natCast (L ^ (0.498 : ℝ)) 26, ← Real.rpow_mul (le_of_lt hL_pos)]
              congr 2; push_cast; ring
    have hpow : L ^ (21 : ℝ) * L ^ (26 * (0.498 : ℝ)) = L ^ (21 + 26 * (0.498 : ℝ)) :=
      (Real.rpow_add hL_pos _ _).symm
    calc
      B_full ≤ (C_K * L ^ (21 : ℝ)) * (1 + v_big) ^ 26 * (4 : ℝ) ^ 26 * (2 * ((104 * P.C_R) ^ 26 * L ^ (26 * (0.498 : ℝ)))) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hKgeom_le (by positivity))
            (pow_le_pow_left₀ (by positivity) hmax4 26) (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left hR26 (by norm_num)) (by positivity) (by positivity)
      _ = C_BOfull * (L ^ (21 : ℝ) * L ^ (26 * (0.498 : ℝ))) := by
            dsimp only [C_BOfull]
            exact (show ∀ a b c d e f g : ℝ, (a * b) * c * d * (e * (f * g)) = (a * c * d * (e * f)) * (b * g)
              from fun _ _ _ _ _ _ _ => by ring) _ _ _ _ _ _ _
      _ = C_BOfull * L ^ (21 + 26 * (0.498 : ℝ)) := by rw [hpow]
      _ ≤ L ^ (48 : ℝ) := hL6 L hL_6
  have hBO_keep_le : B_keep ≤ L ^ (48 : ℝ) := by
    have hpow : (max 1 ((1 + 2 * (2 * (R : ℝ) + 1) / p_min) + (cap : ℝ) * ((1 : ℝ) / 2)⁻¹)) ^ 26 ≤
        (2 + 2 * P.C_M) ^ 26 * L ^ (26 * (0.996 : ℝ)) := by
      calc
        _ ≤ ((2 + 2 * P.C_M) * L ^ (0.996 : ℝ)) ^ 26 := pow_le_pow_left₀ (by positivity) hS_cap_le 26
        _ = (2 + 2 * P.C_M) ^ 26 * (L ^ (0.996 : ℝ)) ^ 26 := mul_pow _ _ _
        _ = (2 + 2 * P.C_M) ^ 26 * L ^ (26 * (0.996 : ℝ)) := by
              rw [← Real.rpow_natCast (L ^ (0.996 : ℝ)) 26, ← Real.rpow_mul (le_of_lt hL_pos)]
              congr 2; push_cast; ring
    have hadd : L ^ (21 : ℝ) * L ^ (26 * (0.996 : ℝ)) = L ^ (21 + 26 * (0.996 : ℝ)) :=
      (Real.rpow_add hL_pos _ _).symm
    calc
      B_keep ≤ (C_K * L ^ (21 : ℝ)) * (1 + v_big) ^ 26 * ((2 + 2 * P.C_M) ^ 26 * L ^ (26 * (0.996 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hKgeom_le (by positivity)) hpow (by positivity) (by positivity)
      _ = C_BOkeep * (L ^ (21 : ℝ) * L ^ (26 * (0.996 : ℝ))) := by dsimp only [C_BOkeep]; ac_rfl
      _ = C_BOkeep * L ^ (21 + 26 * (0.996 : ℝ)) := by rw [hadd]
      _ ≤ L ^ (48 : ℝ) := hL7 L hL_7
  have hmax_le : max B_full B_keep ≤ L ^ (48 : ℝ) := max_le hBO_full_le hBO_keep_le
  have hmax_nn : 0 ≤ max B_full B_keep := by
    refine le_trans ?_ (le_max_right _ _); dsimp only [B_keep]; unfold omega27Kgeom; positivity
  have hβ_pow : (Real.exp 1)⁻¹ ^ (cap + 1) ≤ Real.exp (-P.c_M * L ^ (0.996 : ℝ)) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_; push_cast; linarith [hD.hcap_lo]
  have h4R_exp : 4 * (R : ℝ) ≤ Real.exp ((4 * P.C_R + 1) + 0.498 * Real.log L) := by
    have h1 : 4 * P.C_R ≤ Real.exp (4 * P.C_R + 1) := by linarith [Real.add_one_le_exp (4 * P.C_R + 1)]
    calc
      4 * (R : ℝ) ≤ 4 * P.C_R * L ^ (0.498 : ℝ) := by linarith [hD.hR_hi]
      _ ≤ Real.exp (4 * P.C_R + 1) * Real.exp (0.498 * Real.log L) := by
          rw [Real.rpow_def_of_pos hL_pos, mul_comm (Real.log L)]
          exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((4 * P.C_R + 1) + 0.498 * Real.log L) := (Real.exp_add _ _).symm
  have hBGbig_pow : B_G_big ^ (2 * R + 1) =
      Real.exp (((2 * (R : ℝ) + 1) * (v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52))) := by
    dsimp only [B_G_big]; rw [← Real.exp_nat_mul]; push_cast; rfl
  have hL48_pow : (L ^ (48 : ℝ)) ^ (2 * R) = Real.exp (96 * (R : ℝ) * Real.log L) := by
    rw [← Real.rpow_natCast (L ^ (48 : ℝ)) (2 * R), ← Real.rpow_mul (le_of_lt hL_pos), Real.rpow_def_of_pos hL_pos]
    congr 1; push_cast; ring
  have hexp_sum :
      ((4 * P.C_R + 1) + 0.498 * Real.log L) + (-P.c_M * L ^ (0.996 : ℝ)) + 1 +
        (2 * (R : ℝ) + 1) * (v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52) +
        96 * (R : ℝ) * Real.log L ≤ -(2 * (R : ℝ) * (5.75 : ℝ)) * Real.log L := by
    have hlog10 : Real.log L ≤ 10 * L ^ (0.1 : ℝ) :=
      (log_le_rpow_div (by norm_num : (0 : ℝ) < 0.1) hL1_ge).trans (le_of_eq (by ring))
    have h2R1 : 2 * (R : ℝ) + 1 ≤ 3 * P.C_R * L ^ (0.498 : ℝ) := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hD.hR_ge1
      linarith [hD.hR_hi]
    have h1L598 : (1 : ℝ) ≤ L ^ (0.598 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
    have h1L498 : L ^ (0.498 : ℝ) ≤ L ^ (0.598 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)
    have h1L01 : L ^ (0.1 : ℝ) ≤ L ^ (0.598 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num)
    have hRlog : (R : ℝ) * Real.log L ≤ P.C_R * 10 * L ^ (0.598 : ℝ) := by
      have hpow : L ^ (0.498 : ℝ) * L ^ (0.1 : ℝ) = L ^ (0.598 : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      calc
        (R : ℝ) * Real.log L ≤ (P.C_R * L ^ (0.498 : ℝ)) * (10 * L ^ (0.1 : ℝ)) :=
          mul_le_mul hD.hR_hi hlog10 (le_of_lt hlogL_pos) (by positivity)
        _ = P.C_R * 10 * (L ^ (0.498 : ℝ) * L ^ (0.1 : ℝ)) := by ring
        _ = P.C_R * 10 * L ^ (0.598 : ℝ) := by rw [hpow]
    have hlhs_le :
        ((4 * P.C_R + 1) + 0.498 * Real.log L) + 1 +
          (2 * (R : ℝ) + 1) * (v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52) +
          107.5 * ((R : ℝ) * Real.log L) ≤ (C_emem * 10) * L ^ (0.598 : ℝ) := by
      have h1 : (4 * P.C_R + 1) ≤ (4 * P.C_R + 1) * 10 * L ^ (0.598 : ℝ) := by
        have hnn : 0 ≤ 4 * P.C_R + 1 := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ 10 * L ^ (0.598 : ℝ)) hnn
        linarith
      have h2 : 0.498 * Real.log L ≤ 0.498 * 10 * L ^ (0.598 : ℝ) := by linarith [hlog10, h1L01]
      have h3 : (1 : ℝ) ≤ 1 * 10 * L ^ (0.598 : ℝ) := by linarith [h1L598]
      have h4 : (2 * (R : ℝ) + 1) * (v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52) ≤
          3 * P.C_R * (v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52) * 10 * L ^ (0.598 : ℝ) := by
        have hc_nn : 0 ≤ v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52 := by positivity
        have h4a := mul_le_mul_of_nonneg_right h2R1 hc_nn
        have h4b : 0 ≤ 3 * P.C_R * (v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52) := by positivity
        have h4c := mul_le_mul_of_nonneg_left (by linarith : L ^ (0.498 : ℝ) ≤ 10 * L ^ (0.598 : ℝ)) h4b
        linarith
      have h5 : 107.5 * ((R : ℝ) * Real.log L) ≤ 107.5 * P.C_R * 10 * L ^ (0.598 : ℝ) := by linarith [hRlog]
      dsimp only [C_emem]; linarith
    have h8 := hL8 L hL_8
    have h8' : (C_emem * 10) * L ^ (0.598 : ℝ) ≤ P.c_M * L ^ (0.996 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h8 (le_of_lt P.hcM)
      have hsimp : P.c_M * (C_emem * 10 / P.c_M * L ^ (0.598 : ℝ)) = (C_emem * 10) * L ^ (0.598 : ℝ) := by
        field_simp [ne_of_gt P.hcM]
      rwa [hsimp] at this
    linarith
  calc
    (4 * (R : ℝ)) * (Real.exp 1)⁻¹ ^ (cap + 1) *
        (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ (26 * (J + 1)) * B_G_big ^ (2 * R + 1) *
        (max B_full B_keep) ^ (2 * R)
        ≤ Real.exp ((4 * P.C_R + 1) + 0.498 * Real.log L) * Real.exp (-P.c_M * L ^ (0.996 : ℝ)) *
            Real.exp 1 * Real.exp ((2 * (R : ℝ) + 1) * (v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52)) *
            Real.exp (96 * (R : ℝ) * Real.log L) := by
          rw [← hBGbig_pow, ← hL48_pow]
          refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h4R_exp hβ_pow (by positivity) (by positivity))
            hBinit_le (by positivity) (by positivity)) le_rfl (by positivity) (by positivity))
            (pow_le_pow_left₀ hmax_nn hmax_le (2 * R)) (by positivity) (by positivity)
    _ = Real.exp (((4 * P.C_R + 1) + 0.498 * Real.log L) + (-P.c_M * L ^ (0.996 : ℝ)) + 1 +
          (2 * (R : ℝ) + 1) * (v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52) + 96 * (R : ℝ) * Real.log L) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-(2 * (R : ℝ) * (5.75 : ℝ)) * Real.log L) := Real.exp_le_exp.mpr hexp_sum
    _ = L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by rw [Real.rpow_def_of_pos hL_pos, mul_comm (Real.log L)]

/-- Helper 2d: `hLow_budget`. -/
private lemma omega27_low_rank_threshold (P : Omega27ScalingConstants) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {L : ℝ} {J R cap : ℕ} {D : DyadOperatorData 26 J} {p_min ε_tail ε_exc : ℝ},
        L₀ ≤ L → Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
        let v₀ : ℝ := schurV0 P.ρ
        let B_G : ℝ := Real.exp (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52)
        let κ₀ : ℕ := omega27Kappa0 P L R
        let n : ℕ := reflectedSlotCount 26 J R cap
        B_G ^ (2 * R + 1) * (κ₀ : ℝ) * ((n : ℝ) ^ 2 * L ^ (2 * ((5.8 : ℝ) + 48))) ^ κ₀ ≤
          L ^ (2 * (R : ℝ) * ((5.8 : ℝ) - (5.75 : ℝ))) := by
  let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
  let v₀ : ℝ := schurV0 P.ρ
  have hv₀_ge : 1 ≤ v₀ := schurV0_ge_one P.hρ0 P.hρ1
  let B_G : ℝ := Real.exp (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52)
  let C_n : ℝ := 26 * P.C_J + 52 * P.C_R + 3 * P.C_R * P.C_M
  let C_κ : ℝ := 220 / P.c_p
  have hCn_nn : 0 ≤ C_n := by
    have := lt_of_lt_of_le P.hcJ P.hCJ; have := lt_of_lt_of_le P.hcR P.hCR
    have := lt_of_lt_of_le P.hcM P.hCM; positivity
  obtain ⟨L3, hL3_2, hL3⟩ := exists_const_mul_rpow_le_rpow C_n 1.494 1.5 hCn_nn (by norm_num)
  let L9 : ℝ := max 2 (Real.exp (150 * (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52)))
  obtain ⟨L10, _, hL10⟩ := exists_const_mul_rpow_le_rpow (50 / P.c_R) 0 0.498
    (by have := P.hcR; positivity) (by norm_num)
  obtain ⟨L11, _, hL11⟩ := exists_const_mul_rpow_le_rpow
    (110.6 * 6 * C_κ * 2000 / 0.03) 0.0005 0.001 (by have := P.hcp; positivity) (by norm_num)
  obtain ⟨L12, _, hL12⟩ := exists_const_mul_rpow_le_rpow
    (110.6 / (0.01 * P.c_R)) 0 0.498 (by have := P.hcR; positivity) (by norm_num)
  obtain ⟨L13, _, hL13⟩ := exists_const_mul_rpow_le_rpow
    (2 * C_κ * 3 * P.C_R * 10 + 1) 0.598 1 (by have := P.hcp; have := lt_of_lt_of_le P.hcR P.hCR; positivity) (by norm_num)
  let L₀ : ℝ := max (max (max L3 L9) (max L10 L11)) (max L12 L13)
  refine ⟨L₀, le_trans hL3_2 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro L J R cap D p_min ε_tail ε_exc hL hD
  have hL_3 : L3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL_9 : L9 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL_10 : L10 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_11 : L11 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_12 : L12 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_13 : L13 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL1_ge : 1 ≤ L := by linarith [le_trans hL3_2 hL_3]
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith [le_trans hL3_2 hL_3])
  have hn_le : (reflectedSlotCount 26 J R cap : ℝ) ≤ L ^ (1.5 : ℝ) := by
    have h2R1 : 2 * (R : ℝ) + 1 ≤ 3 * P.C_R * L ^ (0.498 : ℝ) := by
      have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hD.hR_ge1
      linarith [hD.hR_hi]
    have h1 : (reflectedSlotCount 26 J R cap : ℝ) ≤ C_n * L ^ (1.494 : ℝ) := by
      unfold reflectedSlotCount slotCount; push_cast
      have hJ_le : ((J : ℝ) + 1) ≤ P.C_J * L ^ (1.494 : ℝ) := by
        have h := hD.hJ_hi; push_cast at h
        exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num))
          (by linarith [P.hcJ, P.hCJ]))
      have hR_le : (R : ℝ) ≤ P.C_R * L ^ (1.494 : ℝ) :=
        hD.hR_hi.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1_ge (by norm_num))
          (by linarith [P.hcR, P.hCR]))
      have hRcap : (2 * (R : ℝ) + 1) * (cap : ℝ) ≤ 3 * P.C_R * P.C_M * L ^ (1.494 : ℝ) := by
        have hpow : L ^ (0.498 : ℝ) * L ^ (0.996 : ℝ) = L ^ (1.494 : ℝ) := by
          rw [← Real.rpow_add hL_pos]; norm_num
        calc
          (2 * (R : ℝ) + 1) * (cap : ℝ) ≤ (3 * P.C_R * L ^ (0.498 : ℝ)) * (P.C_M * L ^ (0.996 : ℝ)) :=
            mul_le_mul h2R1 hD.hcap_hi (Nat.cast_nonneg _) (by have := lt_of_lt_of_le P.hcR P.hCR; positivity)
          _ = 3 * P.C_R * P.C_M * (L ^ (0.498 : ℝ) * L ^ (0.996 : ℝ)) := by ring
          _ = 3 * P.C_R * P.C_M * L ^ (1.494 : ℝ) := by rw [hpow]
      dsimp only [C_n]; linarith
    exact h1.trans (hL3 L hL_3)
  dsimp only
  have hR_ge50 : (50 : ℝ) ≤ (R : ℝ) := by
    have h10 := hL10 L hL_10; rw [Real.rpow_zero, mul_one] at h10
    have h1 := mul_le_mul_of_nonneg_left h10 (le_of_lt P.hcR)
    have hsimp : P.c_R * (50 / P.c_R) = 50 := by field_simp [ne_of_gt P.hcR]
    rw [hsimp] at h1; exact h1.trans hD.hR_lo
  have hF1 : B_G ^ (2 * R + 1) ≤ L ^ (0.02 * (R : ℝ)) := by
    dsimp only [B_G]
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hL_pos]
    refine Real.exp_le_exp.mpr ?_
    have hlog_ge : 150 * (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52) ≤ Real.log L := by
      have h9 : Real.exp (150 * (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52)) ≤ L :=
        le_trans (le_max_right _ _) hL_9
      have := Real.log_le_log (Real.exp_pos _) h9; rwa [Real.log_exp] at this
    have h2R1_le3R : ((2 * R + 1 : ℕ) : ℝ) ≤ 3 * (R : ℝ) := by push_cast; linarith
    calc
      ((2 * R + 1 : ℕ) : ℝ) * (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52)
          ≤ (3 * (R : ℝ)) * (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52) :=
            mul_le_mul_of_nonneg_right h2R1_le3R (by positivity)
      _ = (0.02 * (R : ℝ)) * (150 * (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 52)) := by ring
      _ ≤ (0.02 * (R : ℝ)) * Real.log L := mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      _ = Real.log L * (0.02 * (R : ℝ)) := by ring
  have hκ_le_arg : (omega27Kappa0 P L R : ℝ) ≤ C_κ * (2 * (R : ℝ) + 1) * Real.log L / L ^ (0.001 : ℝ) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by have := P.hcp; positivity))
  have hF2 : (omega27Kappa0 P L R : ℝ) ≤ L ^ (0.02 * (R : ℝ)) := by
    have hκ_le_L : (omega27Kappa0 P L R : ℝ) ≤ L := by
      have hlog10 : Real.log L ≤ 10 * L ^ (0.1 : ℝ) :=
        (log_le_rpow_div (by norm_num : (0 : ℝ) < 0.1) hL1_ge).trans (le_of_eq (by ring))
      have h2R1 : 2 * (R : ℝ) + 1 ≤ 3 * P.C_R * L ^ (0.498 : ℝ) := by linarith [hD.hR_hi]
      have h1L001 : (1 : ℝ) ≤ L ^ (0.001 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
      have h1L598 : (1 : ℝ) ≤ L ^ (0.598 : ℝ) := Real.one_le_rpow hL1_ge (by norm_num)
      have hpow : L ^ (0.498 : ℝ) * L ^ (0.1 : ℝ) = L ^ (0.598 : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have hnum : C_κ * (2 * (R : ℝ) + 1) * Real.log L / L ^ (0.001 : ℝ) ≤
          (2 * C_κ * 3 * P.C_R * 10) * L ^ (0.598 : ℝ) := by
        have h1 : C_κ * (2 * (R : ℝ) + 1) * Real.log L / L ^ (0.001 : ℝ) ≤
            C_κ * (2 * (R : ℝ) + 1) * Real.log L := div_le_self (by have := P.hcp; positivity) h1L001
        have h2 : C_κ * (2 * (R : ℝ) + 1) * Real.log L ≤
            C_κ * (3 * P.C_R * L ^ (0.498 : ℝ)) * (10 * L ^ (0.1 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2R1 (by have := P.hcp; positivity)) hlog10
            (le_of_lt hlogL_pos) (by have := P.hcp; have := lt_of_lt_of_le P.hcR P.hCR; positivity)
        have h3 : C_κ * (3 * P.C_R * L ^ (0.498 : ℝ)) * (10 * L ^ (0.1 : ℝ)) =
            (C_κ * 3 * P.C_R * 10) * L ^ (0.598 : ℝ) := by rw [← hpow]; ring
        have h4 : (C_κ * 3 * P.C_R * 10) * L ^ (0.598 : ℝ) ≤ (2 * C_κ * 3 * P.C_R * 10) * L ^ (0.598 : ℝ) := by
          have : 0 ≤ C_κ * 3 * P.C_R * 10 * L ^ (0.598 : ℝ) := by
            have := P.hcp; have := lt_of_lt_of_le P.hcR P.hCR; positivity
          linarith
        exact (h1.trans (h2.trans (le_of_eq h3))).trans h4
      have h13 := hL13 L hL_13; rw [Real.rpow_one] at h13
      have hsum : (2 * C_κ * 3 * P.C_R * 10 + 1) * L ^ (0.598 : ℝ) =
          (2 * C_κ * 3 * P.C_R * 10) * L ^ (0.598 : ℝ) + L ^ (0.598 : ℝ) := by ring
      linarith [hκ_le_arg, hnum, h1L598, h13, hsum]
    calc
      (omega27Kappa0 P L R : ℝ) ≤ L := hκ_le_L
      _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (0.02 * (R : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by linarith)
  have hF3 :
      ((reflectedSlotCount 26 J R cap : ℝ) ^ 2 * L ^ (2 * ((5.8 : ℝ) + 48))) ^ omega27Kappa0 P L R ≤
      L ^ (0.04 * (R : ℝ)) := by
    have hbase : (reflectedSlotCount 26 J R cap : ℝ) ^ 2 * L ^ (2 * ((5.8 : ℝ) + 48)) ≤ L ^ (110.6 : ℝ) := by
      have hn2 : (reflectedSlotCount 26 J R cap : ℝ) ^ 2 ≤ L ^ (3 : ℝ) := by
        calc
          _ ≤ (L ^ (1.5 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le 2
          _ = L ^ (3 : ℝ) := by rw [← Real.rpow_natCast (L ^ (1.5 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hL_pos)]; norm_num
      calc
        _ ≤ L ^ (3 : ℝ) * L ^ (2 * ((5.8 : ℝ) + 48)) := mul_le_mul_of_nonneg_right hn2 (by positivity)
        _ = L ^ ((3 : ℝ) + 2 * ((5.8 : ℝ) + 48)) := (Real.rpow_add hL_pos _ _).symm
        _ = L ^ (110.6 : ℝ) := by norm_num
    have hexp_le : (110.6 : ℝ) * (omega27Kappa0 P L R : ℝ) ≤ 0.04 * (R : ℝ) := by
      have hlog2000 : Real.log L ≤ 2000 * L ^ (0.0005 : ℝ) :=
        (log_le_rpow_div (by norm_num : (0 : ℝ) < 0.0005) hL1_ge).trans (le_of_eq (by ring))
      have h11 := hL11 L hL_11
      have hpart1 : 110.6 * (C_κ * (2 * (R : ℝ) + 1) * Real.log L / L ^ (0.001 : ℝ)) ≤ 0.03 * (R : ℝ) := by
        have h2R1_3R : 2 * (R : ℝ) + 1 ≤ 3 * (R : ℝ) := by linarith
        have hLp : 0 < L ^ (0.001 : ℝ) := Real.rpow_pos_of_pos hL_pos _
        have hquot : 110.6 * 3 * C_κ * Real.log L / L ^ (0.001 : ℝ) ≤ 0.03 := by
          rw [div_le_iff₀ hLp]
          have h1 : 110.6 * 3 * C_κ * Real.log L ≤ 110.6 * 6 * C_κ * 2000 * L ^ (0.0005 : ℝ) := by
            have hCκ_nn : 0 ≤ C_κ := by have := P.hcp; positivity
            have ha := mul_le_mul_of_nonneg_left hlog2000 (by positivity : 0 ≤ 110.6 * 3 * C_κ)
            have hb : 0 ≤ 110.6 * 3 * C_κ * 2000 * L ^ (0.0005 : ℝ) := by positivity
            linarith
          have h2 : 110.6 * 6 * C_κ * 2000 * L ^ (0.0005 : ℝ) ≤ 0.03 * L ^ (0.001 : ℝ) := by
            have := mul_le_mul_of_nonneg_left h11 (by norm_num : (0 : ℝ) ≤ 0.03)
            have hsimp : 0.03 * (110.6 * 6 * C_κ * 2000 / 0.03 * L ^ (0.0005 : ℝ)) =
                110.6 * 6 * C_κ * 2000 * L ^ (0.0005 : ℝ) := by ring
            rwa [hsimp] at this
          exact h1.trans h2
        calc
          110.6 * (C_κ * (2 * (R : ℝ) + 1) * Real.log L / L ^ (0.001 : ℝ))
              ≤ 110.6 * (C_κ * (3 * (R : ℝ)) * Real.log L / L ^ (0.001 : ℝ)) := by
                refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2R1_3R (by have := P.hcp; positivity))
                    (le_of_lt hlogL_pos)) (le_of_lt hLp)) (by norm_num)
          _ = (110.6 * 3 * C_κ * Real.log L / L ^ (0.001 : ℝ)) * (R : ℝ) := by ring
          _ ≤ 0.03 * (R : ℝ) := mul_le_mul_of_nonneg_right hquot (Nat.cast_nonneg R)
      have hpart2 : (110.6 : ℝ) ≤ 0.01 * (R : ℝ) := by
        have h12 := hL12 L hL_12; rw [Real.rpow_zero, mul_one] at h12
        have h1 := mul_le_mul_of_nonneg_left h12 (by have := P.hcR; positivity : 0 ≤ 0.01 * P.c_R)
        have hsimp : 0.01 * P.c_R * (110.6 / (0.01 * P.c_R)) = 110.6 := by field_simp [ne_of_gt P.hcR]
        rw [hsimp] at h1
        have h2 : 0.01 * (P.c_R * L ^ (0.498 : ℝ)) ≤ 0.01 * (R : ℝ) :=
          mul_le_mul_of_nonneg_left hD.hR_lo (by norm_num)
        linarith
      linarith [hκ_le_arg, hpart1, hpart2]
    calc
      _ ≤ (L ^ (110.6 : ℝ)) ^ omega27Kappa0 P L R := pow_le_pow_left₀ (by positivity) hbase _
      _ = L ^ ((110.6 : ℝ) * (omega27Kappa0 P L R : ℝ)) := by
            rw [← Real.rpow_natCast (L ^ (110.6 : ℝ)) (omega27Kappa0 P L R), ← Real.rpow_mul (le_of_lt hL_pos)]
      _ ≤ L ^ (0.04 * (R : ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1_ge hexp_le
  calc
    B_G ^ (2 * R + 1) * (omega27Kappa0 P L R : ℝ) * _
        ≤ L ^ (0.02 * (R : ℝ)) * L ^ (0.02 * (R : ℝ)) * L ^ (0.04 * (R : ℝ)) :=
          mul_le_mul (mul_le_mul hF1 hF2 (Nat.cast_nonneg _) (by positivity)) hF3 (by positivity) (by positivity)
    _ = L ^ (0.02 * (R : ℝ) + 0.02 * (R : ℝ) + 0.04 * (R : ℝ)) := by
          rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
    _ ≤ L ^ (2 * (R : ℝ) * ((5.8 : ℝ) - (5.75 : ℝ))) := Real.rpow_le_rpow_of_exponent_le hL1_ge (by linarith)

/-- **Part 2 of `K = 26` Budget Discharging (All 7 Budgets of `LowRank.proposition44_reflected_MR_walk_bound`):**
there exists an explicit threshold `L₀ ≥ 2` depending only on `P` such that for all `L ≥ L₀` and
any dyad satisfying `Omega27DyadAt`, ALL SEVEN inequalities (`hSlot_pos`, `hBO_le`, `hHigh_pref`,
`hq_half`, `hHigh_budget`, `hEmem_budget`, `hLow_budget`) hold simultaneously at `C_star = 48`,
`β = Real.exp 1`, `κ₀ = omega27Kappa0 P L R`, `ϑ = schurTheta P.ρ P.hρ0`, `v₀ = schurV0 P.ρ`! -/
theorem omega27_lowrank_budgets_threshold (P : Omega27ScalingConstants) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {L : ℝ} {J R cap : ℕ} {D : DyadOperatorData 26 J} {p_min ε_tail ε_exc : ℝ},
        L₀ ≤ L → Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        let ϑ : ℝˣ := schurTheta P.ρ P.hρ0
        let v₀ : ℝ := schurV0 P.ρ
        let β : ℝ := Real.exp 1
        let C_star : ℝ := 48
        let S_band : ℝ := 1 + 2 * (2 * (R : ℝ) + 1) / p_min
        let S_tot : ℝ := 52
        let Δ_atom : ℝ := 4 / p_min
        let K_geom_row : ℝ := omega27Kgeom P L
        let κ₀ : ℕ := omega27Kappa0 P L R
        let n : ℕ := reflectedSlotCount 26 J R cap
        let B_init : ℝ := S_band ^ (26 * (J + 1))
        let B_G : ℝ := Real.exp (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
        let B_O : ℝ := K_geom_row * (1 + v₀) ^ 26 * (max 1 (S_band + (cap : ℝ) * ((1 : ℝ) / 2)⁻¹)) ^ 26
        let C_con : ℝ := max 1 (v₀ * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * 1)
        let v_big : ℝ := β * Real.exp 1 * v₀
        let B_G_big : ℝ := Real.exp (v_big * 1 * |((ϑ⁻¹ : ℝˣ) : ℝ)| * S_tot)
        let B_O_full : ℝ := K_geom_row * (1 + v_big) ^ 26 * (max 1 (S_band + ((1 : ℝ) / 2)⁻¹)) ^ 26 *
          (2 * (4 * (26 : ℝ) * (R : ℝ)) ^ 26)
        let B_O_keep : ℝ := K_geom_row * (1 + v_big) ^ 26 *
          (max 1 (S_band + (cap : ℝ) * ((1 : ℝ) / 2)⁻¹)) ^ 26
        1 ≤ n ∧
        B_O ≤ L ^ C_star ∧
        B_init * B_G ^ (2 * R + 1) * B_O ^ (2 * R) ≤ L ^ (C_star * (2 * (R : ℝ) + 1)) ∧
        (n : ℝ) ^ 2 * C_con * Δ_atom ≤ 1 / 2 ∧
        L ^ (C_star * (2 * (R : ℝ) + 1)) * ((n : ℝ) ^ 2 * C_con * Δ_atom) ^ κ₀ ≤
          L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) ∧
        (4 * (R : ℝ)) * β⁻¹ ^ (cap + 1) * B_init * B_G_big ^ (2 * R + 1) *
          (max B_O_full B_O_keep) ^ (2 * R) ≤ L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) ∧
        B_G ^ (2 * R + 1) * (κ₀ : ℝ) * ((n : ℝ) ^ 2 * L ^ (2 * ((5.8 : ℝ) + C_star))) ^ κ₀ ≤
          L ^ (2 * (R : ℝ) * ((5.8 : ℝ) - (5.75 : ℝ))) := by
  obtain ⟨L1, hL1_2, hBO⟩ := omega27_BO_and_high_pref_threshold P
  obtain ⟨L2, _, hHi⟩ := omega27_high_rank_threshold P
  obtain ⟨L3, _, hEm⟩ := omega27_emem_threshold P
  obtain ⟨L4, _, hLo⟩ := omega27_low_rank_threshold P
  let L₀ : ℝ := max (max L1 L2) (max L3 L4)
  refine ⟨L₀, le_trans hL1_2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro L J R cap D p_min ε_tail ε_exc hL hD
  obtain ⟨h1, h2, h3⟩ := hBO (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL) hD
  obtain ⟨h4, h5⟩ := hHi (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL) hD
  have h6 := hEm (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL) hD
  have h7 := hLo (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL) hD
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end Omega27Budgets

/-! ## Section 6: Discharged Proposition 4.4 & Single-Dyad `hroot_le` at `K = 26` (`Ω = 27`) -/

section FinalDischargedProposition44

/-- **Analytic Dyad Bundle for `symO_unmodified_contraction` at `K = 26`:**
packages the standard Schwartz/Fourier/minor-arc/good-state matching properties of the dyad's
cutoffs `ψ₀, ψ₁`, arc kernel `K_arc`, and `gd_at` (`paper/main.tex` lines 524–534 & 654–663). -/
structure Omega27DyadAnalytic (P : Omega27ScalingConstants) (L : ℝ) {J : ℕ}
    (D : DyadOperatorData 26 J) (R : ℕ) (ε_tail ε_exc : ℝ) : Prop where
  hψ₀_bd : ∀ t, |D.ψ₀ t| ≤ P.M_ψ₀
  hψ₁_bd : ∀ t, |D.ψ₁ t| ≤ P.M_ψ₁
  hψ₁_supp : ∀ t : ℝ, P.R_ψ₁ < |t| → D.ψ₁ t = 0
  hKarc_maj : ∃ K_maj : ℤ → ℝ,
    (∀ n : ℤ, D.K_arc n = (if n = 0 then (1 : ℝ) else 0) - K_maj n) ∧
    (∀ n : ℤ, |K_maj n| ≤ P.C_arc * L ^ (21 : ℝ) / D.Y)
  hμa_supp :
    let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
    let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
    ∀ a : BandChoice D, D.ψ₀ (((∏ i : Fin 26, (a i).1 : ℕ) : ℝ) / D.Y) ≠ 0 →
      (∏ i : Fin 26, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩) ≤ P.C_μ / D.Y
  hψ₁_fourier : ∃ ψ₁_hat : ℝ → ℂ,
    Integrable ψ₁_hat volume ∧
    (∀ t : ℝ, ((D.ψ₁ t : ℝ) : ℂ) = ∫ v : ℝ, ψ₁_hat v * ReturnMomentOperatorBounds.eC (v * t)) ∧
    (∫ v in {v : ℝ | |v| ≤ L ^ (7 : ℝ) / 2}, ‖ψ₁_hat v‖ ≤ P.C_hat) ∧
    (∫ v in {v : ℝ | L ^ (7 : ℝ) / 2 < |v|}, ‖ψ₁_hat v‖ ≤ ε_tail)
  hS_minor : ∃ S_minor : Set ℝ,
    MeasurableSet S_minor ∧ S_minor ⊆ Set.Icc (0 : ℝ) 1 ∧
    (∀ φ ∈ S_minor, ∀ (d : ℕ) (c : ℤ), 1 ≤ d → (d : ℝ) ≤ L ^ (7 : ℝ) →
      2 * L ^ (7 : ℝ) / D.Y < |φ - (c : ℝ) / (d : ℝ)|) ∧
    (∀ n : ℤ, ((D.K_arc n : ℝ) : ℂ) = ∫ φ in S_minor, ReturnMomentOperatorBounds.eC (φ * (n : ℝ)))
  hdet_card : ∀ z ∈ D.Z_box, ∀ m : ℤ,
    ((D.Z_box.filter (fun z' => det2 z z' = m)).card : ℝ) ≤ P.C_det
  hgood_426_pref : ∀ p3 ∈ box3, ∀ (s : D.State), D.goodStateOK p3.2.2 s →
    ∀ ℓ : ℤ, 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
      D.Y ^ (-(4 : ℝ) / 5) ≤ ReturnMomentOperatorBounds.distZ ((ℓ : ℝ) * ((D.D_of_list s.2 : ℝ) * tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2))
  hgood_426_idx : ∀ p3 ∈ box3, ∀ (s : D.State), D.goodStateOK p3.2.2 s →
    ∀ (idx : Fin 26 → Fin (J + 1)) (ℓ : ℤ), 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
      D.Y ^ (-(4 : ℝ) / 5) ≤ ReturnMomentOperatorBounds.distZ ((ℓ : ℝ) * ((D_of_idx D s.2 idx : ℝ) * tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2))
  hgd_DZ : ∀ (I : Finset (Fin 26)) (hI : I.Nonempty) (p : D.PrimeList)
      (idx : Fin 26 → Fin (J + 1))
      (q_rest : ∀ i : {i : Fin 26 // i ∈ I.erase (I.max' hI)}, {q : ℕ // q ∈ D.P_band i.1}),
    ((D_of_idx D p idx * ∏ i : {i : Fin 26 // i ∈ I.erase (I.max' hI)}, (q_rest i).1 : ℕ) : ℤ) ∈
      (D.gd_at (D.primesOf p)).DZ I
  hgd_Tf :
    let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
    let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
    ∀ (I : Finset (Fin 26)) (_hI : I.Nonempty) (p : D.PrimeList)
      (a_free : ∀ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, {q : ℕ // q ∈ D.P_band i.1}),
    ((∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, (a_free i).1 : ℕ) : ℤ) ∈
      (D.gd_at (D.primesOf p)).Tf I ∧
    (∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I},
      |ν ⟨(a_free i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (a_free i).2⟩⟩|) ≤
      P.C_wI * (D.gd_at (D.primesOf p)).wI I
        ((∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, (a_free i).1 : ℕ) : ℤ)
  hgd_δI : ∀ (I : Finset (Fin 26)) (hI : I.Nonempty) (p : D.PrimeList) (q : ℕ),
    q ∈ D.P_band (I.max' hI) → 16 / (q : ℝ) ≤ (D.gd_at (D.primesOf p)).δI I
  hgd_ηI : ∀ (I : Finset (Fin 26)) (_hI : I.Nonempty) (p : D.PrimeList),
    (D.gd_at (D.primesOf p)).ηI I ≤ ε_exc

/-- **Discharged Proposition 4.4 at `K = 26` (`Ω(N - p) = 27`, `E_mom = 5.75`, `G = 5.8`):**
Discharges `hUnmod` (from `symO_unmodified_contraction`), `hschur` (from `schur_condition_holds`),
`hKgeom_fwd`/`hKgeom_adj`/`hKz_row`/`hKz_col` (from `geom_kernel_sum_le_of_det_card`), all
punctured-band measure bounds (`punctured_band_measure_bounds`), and all seven parameter budgets
(`omega27_lowrank_budgets_threshold`), proving the pointwise local return-moment bound
`∀ p3 ∈ box3, |D.M_ref_walk R p3| ≤ (3 + b_norm_sq) * L ^ (-(2 * R * 5.75))`! -/
theorem proposition44_discharged_omega27 (P : Omega27ScalingConstants) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {L : ℝ} {J R cap : ℕ} (D : DyadOperatorData 26 J) (_ : D.PrimeElt)
        {p_min ε_tail ε_exc : ℝ},
        L₀ ≤ L →
        Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        Omega27DyadAnalytic P L D R ε_tail ε_exc →
        let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
        let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
        let b_norm_sq : ℝ := ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p
        ∀ p3 ∈ box3,
          |D.M_ref_walk R p3| ≤ (3 + b_norm_sq) * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
  obtain ⟨L1, hL1_2, hUnm_bd⟩ := omega27_unmodified_budget_threshold P
  obtain ⟨L2, hL2_2, hLR_bd⟩ := omega27_lowrank_budgets_threshold P
  refine ⟨max L1 L2, le_trans hL1_2 (le_max_left _ _), ?_⟩
  intro L J R cap D p₀ p_min ε_tail ε_exc hL hSc hAn
  have hL_1 : L1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_2 : L2 ≤ L := le_trans (le_max_right _ _) hL
  have hL_ge1 : 1 ≤ L := by linarith [le_trans hL1_2 hL_1]
  have hρ_lt : D.ρ < 1 := hSc.hρ_eq ▸ P.hρ1
  -- Extract unmodified contraction & low-rank budget inequalities
  obtain ⟨hY_ge1, h2Dmaj, h4R_p, _, hB_unmod⟩ := hUnm_bd hL_1 hSc
  obtain ⟨hSlot_pos, hBO_le, hHigh_pref, hq_half, hHigh_budget, hEmem_budget, hLow_budget⟩ := hLR_bd hL_2 hSc
  -- Extract punctured-band measure bounds
  have hpmin_pos : 0 < p_min := lt_of_lt_of_le (Real.exp_pos _) hSc.hpmin_lo
  obtain ⟨hbp_lt, hν_pos, hΔ, hSband, hStot, _⟩ :=
    punctured_band_measure_bounds D hpmin_pos hSc.hpmin_all hSc.hV_lo hSc.hV_hi hSc.hV_sum h4R_p
  -- Unpack analytic witnesses
  rcases hAn.hKarc_maj with ⟨K_maj, hKarc_split, hKmaj_bd⟩
  rcases hAn.hψ₁_fourier with ⟨ψ₁_hat, hψ₁_int, hψ₁_fourier, hψ₁_main, hψ₁_tail⟩
  rcases hAn.hS_minor with ⟨S_minor, hS_meas, hS_sub, hS_minor, hKarc_fourier⟩
  -- Unconditional Schur parameters
  let ϑ : ℝˣ := schurTheta D.ρ D.hρ0
  have hϑ_eq : ϑ = schurTheta P.ρ P.hρ0 := by
    apply Units.ext; dsimp only [ϑ, schurTheta]; simp [hSc.hρ_eq]
  have hv₀_eq : schurV0 D.ρ = schurV0 P.ρ := by simp [hSc.hρ_eq]
  have hϑ_lt : |(ϑ : ℝ)| < 1 := schurTheta_abs_lt_one D.hρ0 hρ_lt
  have hv₀_ge : 1 ≤ schurV0 P.ρ := schurV0_ge_one P.hρ0 P.hρ1
  have hschur : ∀ j : Fin (2 * R + 1),
      |1 - D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| ^ 2 + |D.eta' R j| * |((ϑ⁻¹ : ℝˣ) : ℝ)| / schurV0 P.ρ ≤ 1 := by
    intro j; rw [← hv₀_eq]; exact schur_condition_holds D hρ_lt hSc.hR_ge1 j
  -- Geometric kernel row/column bounds (all 4 discharged at once!)
  have hY_ne : D.Y ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hY_ge1)
  have hKgeom_eq : P.C_det * P.M_ψ₀ ^ 2 * P.M_ψ₁ *
      (1 + 5 * P.R_ψ₁ * D.Y * (P.C_arc * L ^ (21 : ℝ) / D.Y)) = omega27Kgeom P L := by
    unfold omega27Kgeom; field_simp [hY_ne]
  have hCdet_nn : 0 ≤ P.C_det := by linarith [P.hCdet]
  have hKgeom_nn : 0 ≤ omega27Kgeom P L := by
    unfold omega27Kgeom
    have : 0 ≤ P.M_ψ₁ := by linarith [P.hMψ₁]
    have : 0 ≤ P.R_ψ₁ := by linarith [P.hRψ₁]
    have : 0 ≤ P.C_arc := by linarith [P.hCarc]
    positivity
  have hKgeom_fwd : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
      (a_vec : ∀ i : Fin 26, {q : ℕ // q ∈ D.P_band i})
      (ha : ∀ i : Fin 26, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z, p') (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc))| ≤
          omega27Kgeom P L := fun z p' a_vec ha =>
    (pureGeomKernel_fwd_row_sum_le D K_maj hKarc_split hCdet_nn hY_ge1 P.hRψ₁
      hAn.hψ₀_bd hAn.hψ₁_bd hAn.hψ₁_supp hKmaj_bd hAn.hdet_card z p' a_vec ha).trans (le_of_eq hKgeom_eq)
  have hKgeom_adj : ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (p' : D.PrimeList)
      (a_vec : ∀ i : Fin 26, {q : ℕ // q ∈ D.P_band i})
      (ha : ∀ i : Fin 26, ∀ j : Fin (J + 1), a_vec i ≠ p'.1 i j),
      ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
        |D.pureGeomKernel (z', replaceLastList D p' a_vec (fun i j => ha i j.castSucc)) (z, p')| ≤
          omega27Kgeom P L := fun z p' a_vec ha =>
    (pureGeomKernel_adj_col_sum_le D K_maj hKarc_split hCdet_nn hY_ge1 P.hRψ₁
      hAn.hψ₀_bd hAn.hψ₁_bd hAn.hψ₁_supp hKmaj_bd hAn.hdet_card z p' a_vec ha).trans (le_of_eq hKgeom_eq)
  have hKz_row : ∀ (pref : PrimePrefix D), D.d₀ ≤ (D_of_prefix D pref : ℝ) →
      ∀ (z : {z : ℤ × ℤ // z ∈ D.Z_box}) (b a : BandChoice D),
        ∑ z' : {z : ℤ × ℤ // z ∈ D.Z_box},
          (if ((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 z.1 z'.1 then
            |(D.d₀ / (D_of_prefix D pref : ℝ)) * D.ψ₀ (((∏ i, (a i).1 : ℕ) : ℝ) / D.Y) *
              D.ψ₀ (((∏ i, (b i).1 : ℕ) : ℝ) / D.Y) *
              D.ψ₁ (((det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) : ℤ) : ℝ) / D.Y) *
              D.K_arc (det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) - ((∏ i, (b i).1 : ℕ) : ℤ) +
                ((∏ i, (a i).1 : ℕ) : ℤ))|
           else 0) ≤ omega27Kgeom P L := fun pref hD z b a =>
    (Kz_row_sum_le D K_maj hKarc_split hCdet_nn hY_ge1 P.hRψ₁
      hAn.hψ₀_bd hAn.hψ₁_bd hAn.hψ₁_supp hKmaj_bd hAn.hdet_card pref hD z b a).trans (le_of_eq hKgeom_eq)
  have hKz_col : ∀ (pref : PrimePrefix D), D.d₀ ≤ (D_of_prefix D pref : ℝ) →
      ∀ (z' : {z : ℤ × ℤ // z ∈ D.Z_box}) (b a : BandChoice D),
        ∑ z : {z : ℤ × ℤ // z ∈ D.Z_box},
          (if ((D_of_prefix D pref : ℕ) : ℤ) ∣ det2 z.1 z'.1 then
            |(D.d₀ / (D_of_prefix D pref : ℝ)) * D.ψ₀ (((∏ i, (a i).1 : ℕ) : ℝ) / D.Y) *
              D.ψ₀ (((∏ i, (b i).1 : ℕ) : ℝ) / D.Y) *
              D.ψ₁ (((det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) : ℤ) : ℝ) / D.Y) *
              D.K_arc (det2 z.1 z'.1 / (D_of_prefix D pref : ℤ) - ((∏ i, (b i).1 : ℕ) : ℤ) +
                ((∏ i, (a i).1 : ℕ) : ℤ))|
           else 0) ≤ omega27Kgeom P L := fun pref hD z' b a =>
    (Kz_col_sum_le D K_maj hKarc_split hCdet_nn hY_ge1 P.hRψ₁
      hAn.hψ₀_bd hAn.hψ₁_bd hAn.hψ₁_supp hKmaj_bd hAn.hdet_card pref hD z' b a).trans (le_of_eq hKgeom_eq)
  -- Derive `hUnmod` from `symO_unmodified_contraction`!
  have hUnmod : ∀ p3 ∈ box3,
      let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
      let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
      ∀ (k : Fin (2 * R)) (v : SymState D cap → ℂ),
        wNorm (muSym D ν) (symO D p3 ν ϑ k v) ≤ L ^ (-(5.8 : ℝ)) * wNorm (muSym D ν) v := by
    intro p3 hp3 bp' ν k v
    have hbudget' :
        let C_box : ℝ := 512 * 256 * P.R_ψ₁
        let G_div_Y : ℝ := (480 * C_box ^ 2 + 2) * ((1 + Real.log D.Y) / L ^ (7 : ℝ)) +
          (208 * C_box) * (D.Y ^ (-(1 : ℝ) / 5) * (1 + Real.log D.Y))
        let B₀ : ℝ := 3 * P.C_μ * P.M_ψ₀ ^ 2 * (P.C_hat * G_div_Y + ε_tail * (150 * C_box ^ 2)) +
          (26 : ℝ) * omega27Kgeom P L * (1 + 2 * (2 * (R : ℝ) + 1) / p_min) ^ (26 - 1) * (4 / p_min)
        let C_ind_0 : ℝ := 16 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (schurV0 P.ρ) ^ 26 *
          (max 1 (1 / ((1 - |(ϑ : ℝ)|) * ((1 : ℝ) / 2)))) ^ 26 *
          (max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min)) ^ 26
        let ε_ind : ℝ := 16 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (schurV0 P.ρ) ^ 26 *
          (max 1 (1 / ((1 - |(ϑ : ℝ)|) * ((1 : ℝ) / 2)))) ^ 26 *
          (((cap : ℝ) / (((J : ℝ) + 1) ^ 26)) * (max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min)) ^ 26 +
            (max 1 (cap : ℝ)) ^ 26 * P.C_wI * ε_exc)
        let B_ind : ℝ := (4 : ℝ) ^ 26 * Real.sqrt (max C_ind_0 ε_ind * ε_ind)
        let C_arc_box : ℝ := max 16 P.R_ψ₁
        let C_arc_0 : ℝ := 80 * P.R_ψ₁ * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (D.Y * (P.C_arc * L ^ (21 : ℝ) / D.Y)) *
          (schurV0 P.ρ) ^ 26 * (max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min)) ^ 26
        let ε_arc : ℝ := 135 * C_arc_box ^ 2 * P.M_ψ₀ ^ 2 * P.M_ψ₁ * (D.Y * (P.C_arc * L ^ (21 : ℝ) / D.Y)) *
          (schurV0 P.ρ) ^ 26 * (max 1 (1 / ((1 - |(ϑ : ℝ)|) * ((1 : ℝ) / 2)))) ^ 26 *
          (max 1 (cap : ℝ)) ^ 26 * (max 1 (1 + 2 * (2 * (R : ℝ) + 1) / p_min)) ^ 26 *
          (p_min⁻¹ + D.Y ^ (-(1 : ℝ) / 5))
        let B_arc : ℝ := (4 : ℝ) ^ 26 * Real.sqrt (max C_arc_0 ε_arc * ε_arc)
        B₀ + B_ind + B_arc ≤ L ^ (-(5.8 : ℝ)) := by
      simpa [hϑ_eq] using hB_unmod
    exact symO_unmodified_contraction D p3 hp3 ν hν_pos ϑ hϑ_lt K_maj hKarc_split
      (v₀ := schurV0 P.ρ) (V_min := (1 : ℝ) / 2) (R_ψ₁ := P.R_ψ₁) (M_ψ₀ := P.M_ψ₀) (M_ψ₁ := P.M_ψ₁)
      (M_arc := P.C_arc * L ^ (21 : ℝ) / D.Y) (D_maj := L ^ (7 : ℝ)) (C_μ := P.C_μ) (C_hat := P.C_hat)
      (ε_tail := ε_tail) (S_band := 1 + 2 * (2 * (R : ℝ) + 1) / p_min) (Δ_atom := 4 / p_min)
      (K_geom_row := omega27Kgeom P L) (C_wI := P.C_wI) (ε_exc := ε_exc) (p_min := p_min)
      (B_unmod := L ^ (-(5.8 : ℝ)))
      hY_ge1 P.hRψ₁ hv₀_ge (by norm_num) hSc.hV_lo hpmin_pos hSc.hpmin_all
      (Real.one_le_rpow hL_ge1 (by norm_num)) h2Dmaj
      (by linarith [P.hCμ]) (by linarith [P.hChat]) hSc.hεtail_nn
      (by positivity) (by positivity) hKgeom_nn (by linarith [P.hCwI]) hSc.hεexc_nn
      hAn.hψ₀_bd hAn.hψ₁_bd hAn.hψ₁_supp hKmaj_bd hAn.hμa_supp
      ψ₁_hat hψ₁_int hψ₁_fourier hψ₁_main hψ₁_tail
      S_minor hS_meas hS_sub hS_minor hKarc_fourier
      hSband hΔ hKz_row hKz_col
      (hAn.hgood_426_pref p3 hp3) (hAn.hgood_426_idx p3 hp3)
      hAn.hgd_DZ hAn.hgd_Tf hAn.hgd_δI hAn.hgd_ηI hbudget' k v
  -- Feed everything into `LowRank.proposition44_reflected_MR_walk_bound`!
  exact proposition44_reflected_MR_walk_bound D (R := R) (cap := cap) (κ₀ := omega27Kappa0 P L R)
    hSc.hR_ge1 ϑ p₀
    (L := L) (C_star := 48) (β := Real.exp 1) (v₀ := schurV0 P.ρ)
    (η_max := 1) (V_max := 1) (V_min := (1 : ℝ) / 2)
    (S_tot := 52) (S_band := 1 + 2 * (2 * (R : ℝ) + 1) / p_min) (Δ_atom := 4 / p_min)
    (K_geom_row := omega27Kgeom P L)
    hL_ge1 (by norm_num) (Real.one_lt_exp_iff.mpr zero_lt_one) hv₀_ge (le_of_lt hϑ_lt)
    hbp_lt (eta'_abs_le_one D) zero_le_one
    (fun p => by
      have hVp : (D.V_primeUnit p : ℝ) = D.V_band (D.bandOf p) := rfl
      rw [hVp, abs_of_pos (D.hV_band_pos _)]; exact hSc.hV_hi _)
    zero_le_one (by norm_num) hSc.hV_lo
    (hStot.trans (by norm_num)) (by norm_num)
    hSband (by positivity) hΔ (by positivity) hschur
    hKgeom_nn hKgeom_fwd hKgeom_adj hSlot_pos
    (by simpa [hϑ_eq] using hBO_le)
    (by simpa [hϑ_eq] using hHigh_pref)
    (by simpa [hϑ_eq] using hq_half)
    (by simpa [hϑ_eq] using hHigh_budget)
    (by simpa [hϑ_eq] using hEmem_budget)
    (by simpa [hϑ_eq] using hLow_budget)
    hUnmod

/-- **Reflected-Box Corollary (`C_det = 16` discharged automatically from `card_det2_eq_of_refPositionOK_le_16`):**
when `D.Z_box` satisfies `refPositionOK` at some `p3₀ ∈ box3`, `hdet_card` is discharged with `C_det = 16`! -/
theorem proposition44_discharged_omega27_refPositionOK (P : Omega27ScalingConstants)
    (hCdet16 : 16 ≤ P.C_det) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {L : ℝ} {J R cap : ℕ} (D : DyadOperatorData 26 J) (_ : D.PrimeElt)
        {p_min ε_tail ε_exc : ℝ},
        L₀ ≤ L →
        Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        (∃ p3₀ ∈ box3, ∀ z ∈ D.Z_box, refPositionOK (D.N : ℝ) D.U D.V z p3₀) →
        -- Same analytic bundle without `hdet_card`!
        (∀ t, |D.ψ₀ t| ≤ P.M_ψ₀) →
        (∀ t, |D.ψ₁ t| ≤ P.M_ψ₁) →
        (∀ t : ℝ, P.R_ψ₁ < |t| → D.ψ₁ t = 0) →
        (∃ K_maj : ℤ → ℝ,
          (∀ n : ℤ, D.K_arc n = (if n = 0 then (1 : ℝ) else 0) - K_maj n) ∧
          (∀ n : ℤ, |K_maj n| ≤ P.C_arc * L ^ (21 : ℝ) / D.Y)) →
        (let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
         let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
         ∀ a : BandChoice D, D.ψ₀ (((∏ i : Fin 26, (a i).1 : ℕ) : ℝ) / D.Y) ≠ 0 →
           (∏ i : Fin 26, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩) ≤ P.C_μ / D.Y) →
        (∃ ψ₁_hat : ℝ → ℂ,
          Integrable ψ₁_hat volume ∧
          (∀ t : ℝ, ((D.ψ₁ t : ℝ) : ℂ) = ∫ v : ℝ, ψ₁_hat v * ReturnMomentOperatorBounds.eC (v * t)) ∧
          (∫ v in {v : ℝ | |v| ≤ L ^ (7 : ℝ) / 2}, ‖ψ₁_hat v‖ ≤ P.C_hat) ∧
          (∫ v in {v : ℝ | L ^ (7 : ℝ) / 2 < |v|}, ‖ψ₁_hat v‖ ≤ ε_tail)) →
        (∃ S_minor : Set ℝ,
          MeasurableSet S_minor ∧ S_minor ⊆ Set.Icc (0 : ℝ) 1 ∧
          (∀ φ ∈ S_minor, ∀ (d : ℕ) (c : ℤ), 1 ≤ d → (d : ℝ) ≤ L ^ (7 : ℝ) →
            2 * L ^ (7 : ℝ) / D.Y < |φ - (c : ℝ) / (d : ℝ)|) ∧
          (∀ n : ℤ, ((D.K_arc n : ℝ) : ℂ) = ∫ φ in S_minor, ReturnMomentOperatorBounds.eC (φ * (n : ℝ)))) →
        (∀ p3 ∈ box3, ∀ (s : D.State), D.goodStateOK p3.2.2 s →
          ∀ ℓ : ℤ, 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
            D.Y ^ (-(4 : ℝ) / 5) ≤ ReturnMomentOperatorBounds.distZ ((ℓ : ℝ) * ((D.D_of_list s.2 : ℝ) * tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2))) →
        (∀ p3 ∈ box3, ∀ (s : D.State), D.goodStateOK p3.2.2 s →
          ∀ (idx : Fin 26 → Fin (J + 1)) (ℓ : ℤ), 1 ≤ |ℓ| → (|ℓ| : ℝ) < D.Y ^ ((1 : ℝ) / 5) →
            D.Y ^ (-(4 : ℝ) / 5) ≤ ReturnMomentOperatorBounds.distZ ((ℓ : ℝ) * ((D_of_idx D s.2 idx : ℝ) * tau'_ratio s.1.1 (D.w_comp s.1.1) p3.2.2))) →
        (∀ (I : Finset (Fin 26)) (hI : I.Nonempty) (p : D.PrimeList)
            (idx : Fin 26 → Fin (J + 1))
            (q_rest : ∀ i : {i : Fin 26 // i ∈ I.erase (I.max' hI)}, {q : ℕ // q ∈ D.P_band i.1}),
          ((D_of_idx D p idx * ∏ i : {i : Fin 26 // i ∈ I.erase (I.max' hI)}, (q_rest i).1 : ℕ) : ℤ) ∈
            (D.gd_at (D.primesOf p)).DZ I) →
        (let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
         let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
         ∀ (I : Finset (Fin 26)) (_hI : I.Nonempty) (p : D.PrimeList)
            (a_free : ∀ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, {q : ℕ // q ∈ D.P_band i.1}),
          ((∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, (a_free i).1 : ℕ) : ℤ) ∈
            (D.gd_at (D.primesOf p)).Tf I ∧
          (∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I},
            |ν ⟨(a_free i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (a_free i).2⟩⟩|) ≤
            P.C_wI * (D.gd_at (D.primesOf p)).wI I
              ((∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, (a_free i).1 : ℕ) : ℤ)) →
        (∀ (I : Finset (Fin 26)) (hI : I.Nonempty) (p : D.PrimeList) (q : ℕ),
          q ∈ D.P_band (I.max' hI) → 16 / (q : ℝ) ≤ (D.gd_at (D.primesOf p)).δI I) →
        (∀ (I : Finset (Fin 26)) (_hI : I.Nonempty) (p : D.PrimeList),
          (D.gd_at (D.primesOf p)).ηI I ≤ ε_exc) →
        let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
        let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
        let b_norm_sq : ℝ := ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p
        ∀ p3 ∈ box3,
          |D.M_ref_walk R p3| ≤ (3 + b_norm_sq) * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
  obtain ⟨L₀, hL₀2, hmain⟩ := proposition44_discharged_omega27 P
  refine ⟨L₀, hL₀2, ?_⟩
  intro L J R cap D p₀ p_min ε_tail ε_exc hL hSc hZ_ref hψ₀ hψ₁ hψ₁_supp hKarc_maj
    hμa_supp hψ₁_fourier hS_minor h426_pref h426_idx hgd_DZ hgd_Tf hgd_δI hgd_ηI
  have hdet : ∀ z ∈ D.Z_box, ∀ m : ℤ, ((D.Z_box.filter (fun z' => det2 z z' = m)).card : ℝ) ≤ P.C_det :=
    fun z hz m => (det_card_le_16_of_refPositionOK D hZ_ref z hz m).trans hCdet16
  exact hmain D p₀ hL hSc
    ⟨hψ₀, hψ₁, hψ₁_supp, hKarc_maj, hμa_supp, hψ₁_fourier, hS_minor, hdet,
      h426_pref, h426_idx, hgd_DZ, hgd_Tf, hgd_δI, hgd_ηI⟩

/-- **End-to-End Single-Dyad Reflected Operator Root Sum Bound (`hroot_le`) at `K = 26, E_mom = 5.75`:**
plugs `proposition44_discharged_omega27` directly into `DyadOperatorData.operator_discharge_hroot_le_omega27`
to bound the actual reflected determinant-`N` operator root sum
`∑_{P ∈ primRoots} Re (σ * ⟨u_{(1, 0)}, (A_{1, ℓ(P)} A_{1, ℓ(P)}^*)^R u_{(1, 0)}⟩)`
with ZERO remaining `hUnmod`, `hschur`, `hKgeom`, or Proposition 4.4 parameter-budget hypotheses! -/
theorem operator_root_sum_discharged_omega27 (P : Omega27ScalingConstants) (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧
      ∀ {J R cap B : ℕ} (D : DyadOperatorData 26 J) (_ : D.PrimeElt)
        {x X L p_min ε_tail ε_exc S_tot_max B_bdry_max W_env E_exp_sum E_tuple_sum : ℝ},
        L₀ ≤ L →
        Omega27DyadAt P L D R cap p_min ε_tail ε_exc →
        Omega27DyadAnalytic P L D R ε_tail ε_exc →
        1 ≤ x → 2 ≤ D.U → 2 ≤ D.V →
        x ^ ((1 : ℝ) / 5) / 2 ≤ D.U → x ^ ((1 : ℝ) / 5) / 2 ≤ D.V →
        (D.N : ℝ) ≤ C_H * D.U * D.V →
        D.U * D.V = D.d₀ * X * D.Y → 0 < X →
        0 ≤ W_env → 0 ≤ B_bdry_max → 0 ≤ E_exp_sum → 0 ≤ E_tuple_sum → 1 ≤ S_tot_max →
        (∑ γ ∈ D.consistentWalks R, |D.walkWeight γ|) ≤ W_env →
        (∀ γ ∈ D.consistentWalks R, ∀ q ∈ D.walkUp γ, walkExpH (D.walkZ γ) (vertexMult R) D.ρ q ≤ 1) →
        let M : ℕ := Nat.ceil (x ^ ((1 : ℝ) / 8000))
        (∀ γ ∈ D.consistentWalks R, ∑ q ∈ D.walkUp γ, ((2 * R + 1 : ℝ) / ((q : ℝ) + 1)) ≤ E_exp_sum) →
        (∀ γ ∈ D.consistentWalks R, ((boundaryCubes M (D.walkG γ)).card : ℝ) ≤ B_bdry_max * (M : ℝ) ^ 2) →
        (∀ γ ∈ D.consistentWalks R,
          ∑ k ∈ Finset.range (B + 1), ∑ Q ∈ (D.walkUp γ).powersetCard k,
            ((2 * R + 1 : ℝ) ^ k) * ((D.walkS0 γ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4 ≤ E_tuple_sum * S_tot_max ^ 4) →
        let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
        let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
        let b_norm_sq : ℝ := ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p
        let C_M : ℝ := 3 + b_norm_sq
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
  obtain ⟨L₁, hL₁2, hUnm⟩ := omega27_unmodified_budget_threshold P
  obtain ⟨L₂, hL₂2, hP44⟩ := proposition44_discharged_omega27 P
  -- `operator_discharge_hroot_le_omega27` has `D` as parameter, so extract its universal `C` via `root_to_integral_2R_concrete`!
  obtain ⟨C, hC_pos, hroot2int⟩ := root_to_integral_2R_concrete C_H hCH
  refine ⟨C, max L₁ L₂, hC_pos, le_trans hL₁2 (le_max_left _ _), ?_⟩
  intro J R cap B D p₀ x X L p_min ε_tail ε_exc S_tot_max B_bdry_max W_env E_exp_sum E_tuple_sum
    hL hSc hAn hx hU2 hV2 hUx hVx hN_bd hUV_eq hX_pos hWenv hBbdry hEexp hEtup hStot
    hw_sum hExp1 M hExp_sum_le hB_le hTup_le bp' ν b_norm_sq C_M hBonf hbdry hdisc primRoots
  have hL_1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL_2 : L₂ ≤ L := le_trans (le_max_right _ _) hL
  have hL_ge1 : 1 ≤ L := by linarith [le_trans hL₁2 hL_1]
  have h4R_p := (hUnm hL_1 hSc).2.2.1
  have hpmin_pos : 0 < p_min := lt_of_lt_of_le (Real.exp_pos _) hSc.hpmin_lo
  have hν_pos : ∀ p : D.PrimeElt, 0 < ν p :=
    (punctured_band_measure_bounds D hpmin_pos hSc.hpmin_all hSc.hV_lo hSc.hV_hi hSc.hV_sum h4R_p).2.1
  have hCM_nn : 0 ≤ C_M := by
    dsimp only [C_M, b_norm_sq]
    have hb_nn : 0 ≤ ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p :=
      Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun p _ => le_of_lt (hν_pos p)))
    linarith
  have hM_bd : ∀ p3 ∈ box3, |D.M_ref_walk R p3| ≤ C_M * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) :=
    hP44 D p₀ hL_2 hSc hAn
  -- Rewrite the operator root sum as `∑ uv ∈ primRoots, D.F_R_walk R uv` and apply `discharge_hroot_le_omega27`!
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
    have hFR := D.operator_FR_eq_walk_sum hSc.hR_ge1 uv.2
    dsimp only at hFR ⊢
    rw [hFR, Complex.ofReal_re]
    rfl
  rw [hsum_eq]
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
  have hM_int : IntegrableOn (D.M_ref_walk R) box3 μ3 := by
    classical
    unfold DyadOperatorData.M_ref_walk IntegrableOn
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
  exact discharge_hroot_le_omega27 (D.F_R_walk R) (D.M_ref_walk R) hUV_eq D.hd₀_pos hX_pos D.hY_pos
    hL_ge1 hCM_nn hroot_int hM_int hM_bd hBonf hbdry hdisc

end FinalDischargedProposition44

/-! ## Axiom Audit -/

#print axioms schur_condition_holds
#print axioms det_card_le_16_of_refPositionOK
#print axioms geom_kernel_sum_le_of_det_card
#print axioms pureGeomKernel_fwd_row_sum_le
#print axioms pureGeomKernel_adj_col_sum_le
#print axioms Kz_row_sum_le
#print axioms Kz_col_sum_le
#print axioms punctured_band_measure_bounds
#print axioms omega27_unmodified_budget_threshold
#print axioms omega27_lowrank_budgets_threshold
#print axioms proposition44_discharged_omega27
#print axioms proposition44_discharged_omega27_refPositionOK
#print axioms operator_root_sum_discharged_omega27

end
end Goldbach.ReturnMomentHistory.Proposition44Discharged
