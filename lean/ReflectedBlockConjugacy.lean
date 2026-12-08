import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Propositions 4.2 and 4.3: Projective Block-Diagonality, Block Size, Spectral Pairing,
Exact N-Conjugacy, Determinant-N Completion, and the J₀ Shear

This file formalizes Propositions 4.2 and 4.3 of the Ω(N - p) manuscript together with the
J₀ shear isomorphism at the start of Proposition 4.4:

1. **Proposition 4.2(1)** (`projective_block_conservation`, `coprime_of_primitive_block`):
   exact conservation of the projective class `λ(P) = P₂ P₁⁻¹ mod N` under `N ∣ det(P, Q)`,
   and automatic coprimality `(u, N) = (v, N) = 1` on physical blocks `C_λ`.
2. **Proposition 4.2(2)** (`primitive_block_card_lt_bound`, `primitive_block_card_le`):
   Astra's sharpened uniform block-size bound
   `#(Ω ∩ C_λ) ≤ 1 + 2 * W₁ * W₂ / N = 1 + 2 Δ_blk`
   proved purely algebraically by ordering positive primitive points by slope and radially
   projecting them to the top/right boundary of `[0, W₁] × [0, W₂]` (valid at every aspect
   ratio `W₁ / W₂`, improving the manuscript's `13 Δ_blk` without Minkowski's theorem).
3. **Proposition 4.2(3)** (`spectral_block_pairing_pow`, `spectral_block_pairing_rpow`,
   `weighted_spectral_block_pairing_rpow`):
   the finite-dimensional spectral pairing + Gram-trace inequality on block-diagonal operators
   for every `R ≥ 1` and constant positive state measure `σ > 0`.
4. **Proposition 4.3(1)–(4)** (`T_lam_bijection`, `det_T_lam_scale`,
   `detN_completion_independent_of_lam`, `cG_N_apply`, `cG_N_coord_bounds`,
   `cG_N_box_iff`, `hasDerivAt_tau'_ratio`, `tau'_ratio_deriv_bounds`):
   exact bijection `T_λ^+ : Ĉ_λ → {primitive z}`, determinant scaling `det(P, Q) = N det(T_λ^+ P, T_λ^+ Q)`,
   `λ̃`-independent determinant-`N` completion `G_N(u, v)`, continuous `𝒢_N(u, v, r')`
   coordinate/box bounds (`|k| ≤ 544 U V / N`, `|h| ≤ 16 + |k|`), and exact derivative
   `∂_{r'}(τ'(w)/τ'(z)) = det(z, w) / τ'(z)² ∈ [1/256, 256]`.
5. **J₀ shear isomorphism** (`J0_det`, `tau_LWW_J0_eq_tau'`, `J0_preserves_det`,
   `J0_preserves_primitive`, `slope_diff_eq_det_div`):
   exact transfer between `τ'(z) = z₁ + r' z₂` and Lü–Wang–Wu's `τ_r(ẑ) = ẑ₁ - 2 r ẑ₂`
   at `r = (1 - r') / 2 ∈ (0, 1/2]`.
-/

namespace Goldbach.ReflectedBlockConjugacy

open scoped BigOperators InnerProductSpace Matrix

/-! ### Section 1: Proposition 4.2(1)–(2) — Projective Block-Diagonality and Sharp Block Size -/

/-- 2×2 integer determinant of two lattice vectors in `ℤ × ℤ`. -/
def det2 (p q : ℤ × ℤ) : ℤ :=
  p.1 * q.2 - p.2 * q.1

/-- Physical projective block condition: primitive `(u, v)` with `v ≡ lam * u (mod N)`. -/
def InPhysBlock (N : ℕ) (lam : ℤ) (p : ℤ × ℤ) : Prop :=
  Int.gcd p.1 p.2 = 1 ∧ (N : ℤ) ∣ (p.2 - lam * p.1)

/-- Enlarged projective block condition `Ĉ_λ`: `N ∣ (v - lam * u)` and `gcd(u, (v - lam * u)/N) = 1`. -/
def InEnlargedBlock (N : ℕ) (lam : ℤ) (p : ℤ × ℤ) : Prop :=
  (N : ℤ) ∣ (p.2 - lam * p.1) ∧ Int.gcd p.1 ((p.2 - lam * p.1) / (N : ℤ)) = 1

/-- Automatic coprimality `(u, N) = (v, N) = 1` for primitive `(u, v)` in `C_λ` when `(λ, N) = 1`. -/
theorem coprime_of_primitive_block {N : ℕ} {lam : ℤ} {p : ℤ × ℤ}
    (hlam : Int.gcd lam N = 1) (hp : InPhysBlock N lam p) :
    Int.gcd p.1 N = 1 ∧ Int.gcd p.2 N = 1 := by
  rcases hp with ⟨hprim, hdvd⟩
  rcases hdvd with ⟨w, hw⟩
  have hv : p.2 = lam * p.1 + (N : ℤ) * w := by omega
  have huN : Int.gcd p.1 N = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hprim]
    apply Nat.dvd_gcd
    · exact Nat.gcd_dvd_left _ _
    · have hd1 : ((Int.gcd p.1 N : ℕ) : ℤ) ∣ p.1 := Int.gcd_dvd_left p.1 (N : ℤ)
      have hdN : ((Int.gcd p.1 N : ℕ) : ℤ) ∣ (N : ℤ) := Int.gcd_dvd_right p.1 (N : ℤ)
      have hdv : ((Int.gcd p.1 N : ℕ) : ℤ) ∣ p.2 := by
        rw [hv]
        exact dvd_add (dvd_mul_of_dvd_right hd1 lam) (dvd_mul_of_dvd_left hdN w)
      exact Int.natCast_dvd.mp hdv
  have hvN : Int.gcd p.2 N = 1 := by
    apply Nat.eq_one_of_dvd_one
    have hd_all : Int.gcd p.2 N ∣ Int.gcd (lam * p.1) N := by
      apply Nat.dvd_gcd
      · have hd2 : ((Int.gcd p.2 N : ℕ) : ℤ) ∣ p.2 := Int.gcd_dvd_left p.2 (N : ℤ)
        have hdN : ((Int.gcd p.2 N : ℕ) : ℤ) ∣ (N : ℤ) := Int.gcd_dvd_right p.2 (N : ℤ)
        have hdl : ((Int.gcd p.2 N : ℕ) : ℤ) ∣ lam * p.1 := by
          have : lam * p.1 = p.2 - (N : ℤ) * w := by omega
          rw [this]
          exact dvd_sub hd2 (dvd_mul_of_dvd_left hdN w)
        exact Int.natCast_dvd.mp hdl
      · exact Nat.gcd_dvd_right _ _
    have hcop_prod : Int.gcd (lam * p.1) N = 1 := by
      have h1 : Nat.Coprime lam.natAbs N := by simpa [Int.gcd] using hlam
      have h2 : Nat.Coprime p.1.natAbs N := by simpa [Int.gcd] using huN
      simpa [Int.gcd, Int.natAbs_mul] using h1.mul_left h2
    rwa [hcop_prod] at hd_all
  exact ⟨huN, hvN⟩

/-- **Proposition 4.2(1) (Exact projective block-diagonality):**
if `N ∣ det(P, Q)` and `(P₁, N) = 1`, then `P₂ ≡ lam * P₁ (mod N)` implies `Q₂ ≡ lam * Q₁ (mod N)`. -/
theorem projective_block_conservation {N : ℕ} {lam : ℤ} {p q : ℤ × ℤ}
    (hpN : Int.gcd p.1 N = 1) (hdet : (N : ℤ) ∣ det2 p q)
    (hp : (N : ℤ) ∣ (p.2 - lam * p.1)) :
    (N : ℤ) ∣ (q.2 - lam * q.1) := by
  have hmul : (N : ℤ) ∣ p.1 * (q.2 - lam * q.1) := by
    have hid : p.1 * (q.2 - lam * q.1) = det2 p q + (p.2 - lam * p.1) * q.1 := by
      unfold det2; ring
    rw [hid]
    exact dvd_add hdet (dvd_mul_of_dvd_left hp q.1)
  have hcop : IsCoprime (N : ℤ) p.1 := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact hpN
  exact hcop.dvd_of_dvd_mul_left hmul

/-- Equivalent `ZMod N` statement of Proposition 4.2(1):
if `p.1` and `q.1` are units in `ZMod N` and `N ∣ det(p, q)`, then `p.2 * p.1⁻¹ = q.2 * q.1⁻¹`. -/
theorem projective_class_eq_zmod {N : ℕ} {p q : ℤ × ℤ}
    (hp : IsUnit (p.1 : ZMod N)) (hq : IsUnit (q.1 : ZMod N))
    (hdet : (N : ℤ) ∣ det2 p q) :
    (p.2 : ZMod N) * ((hp.unit⁻¹ : (ZMod N)ˣ) : ZMod N) =
      (q.2 : ZMod N) * ((hq.unit⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  have hdet0 : (p.1 : ZMod N) * (q.2 : ZMod N) - (p.2 : ZMod N) * (q.1 : ZMod N) = 0 := by
    have hcast : ((det2 p q : ℤ) : ZMod N) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (det2 p q) N).mpr hdet
    simpa [det2] using hcast
  have heq : (p.1 : ZMod N) * (q.2 : ZMod N) = (p.2 : ZMod N) * (q.1 : ZMod N) :=
    sub_eq_zero.mp hdet0
  have h1 := congrArg (fun x : ZMod N =>
      x * ((hp.unit⁻¹ : (ZMod N)ˣ) : ZMod N) * ((hq.unit⁻¹ : (ZMod N)ˣ) : ZMod N)) heq
  dsimp only at h1
  have hpu : (p.1 : ZMod N) * ((hp.unit⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := hp.mul_val_inv
  have hqu : (q.1 : ZMod N) * ((hq.unit⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := hq.mul_val_inv
  calc
    (p.2 : ZMod N) * ((hp.unit⁻¹ : (ZMod N)ˣ) : ZMod N)
        = (p.2 : ZMod N) * ((hp.unit⁻¹ : (ZMod N)ˣ) : ZMod N) * 1 := by ring
    _ = (p.2 : ZMod N) * ((hp.unit⁻¹ : (ZMod N)ˣ) : ZMod N) *
          ((q.1 : ZMod N) * ((hq.unit⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
        rw [hqu]
    _ = ((p.2 : ZMod N) * (q.1 : ZMod N)) * ((hp.unit⁻¹ : (ZMod N)ˣ) : ZMod N) *
          ((hq.unit⁻¹ : (ZMod N)ˣ) : ZMod N) := by
        ring
    _ = ((p.1 : ZMod N) * (q.2 : ZMod N)) * ((hp.unit⁻¹ : (ZMod N)ˣ) : ZMod N) *
          ((hq.unit⁻¹ : (ZMod N)ˣ) : ZMod N) := by
        rw [← h1]
    _ = ((p.1 : ZMod N) * ((hp.unit⁻¹ : (ZMod N)ˣ) : ZMod N)) *
          ((q.2 : ZMod N) * ((hq.unit⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
        ring
    _ = (q.2 : ZMod N) * ((hq.unit⁻¹ : (ZMod N)ˣ) : ZMod N) := by rw [hpu, one_mul]

/-- Distinct positive primitive lattice vectors have distinct rational slopes `v / u`. -/
private lemma slope_injOn_primitive {S : Finset (ℤ × ℤ)}
    (hpos : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2)
    (hprim : ∀ p ∈ S, Int.gcd p.1 p.2 = 1) :
    Set.InjOn (fun p : ℤ × ℤ => (p.2 : ℚ) / (p.1 : ℚ)) (S : Set (ℤ × ℤ)) := by
  intro p hp q hq hsl
  dsimp only at hsl
  obtain ⟨hp1, hp2⟩ := hpos p hp
  obtain ⟨hq1, hq2⟩ := hpos q hq
  have hp1q : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hp1)
  have hq1q : (q.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hq1)
  have hmulq : (p.2 : ℚ) * (q.1 : ℚ) = (q.2 : ℚ) * (p.1 : ℚ) := by
    field_simp at hsl
    linarith
  have hmulz : p.2 * q.1 = q.2 * p.1 := by exact_mod_cast hmulq
  have hcop_p : Nat.Coprime p.1.natAbs p.2.natAbs := hprim p hp
  have hcop_q : Nat.Coprime q.1.natAbs q.2.natAbs := hprim q hq
  have hmuln : p.2.natAbs * q.1.natAbs = q.2.natAbs * p.1.natAbs := by
    have := congrArg Int.natAbs hmulz
    simpa [Int.natAbs_mul] using this
  have hd1 : p.1.natAbs ∣ q.1.natAbs := by
    apply hcop_p.dvd_of_dvd_mul_left
    exact ⟨q.2.natAbs, by linarith⟩
  have hd2 : q.1.natAbs ∣ p.1.natAbs := by
    apply hcop_q.dvd_of_dvd_mul_left
    exact ⟨p.2.natAbs, by linarith⟩
  have heq1n : p.1.natAbs = q.1.natAbs := Nat.dvd_antisymm hd1 hd2
  have hp1n_pos : 0 < p.1.natAbs := Int.natAbs_pos.mpr (ne_of_gt hp1)
  have heq2n : p.2.natAbs = q.2.natAbs := by
    rw [heq1n] at hmuln
    exact Nat.eq_of_mul_eq_mul_right (heq1n ▸ hp1n_pos) hmuln
  have hp1eq : p.1 = q.1 := by
    have h1 := Int.natAbs_of_nonneg (le_of_lt hp1)
    have h2 := Int.natAbs_of_nonneg (le_of_lt hq1)
    omega
  have hp2eq : p.2 = q.2 := by
    have h1 := Int.natAbs_of_nonneg (le_of_lt hp2)
    have h2 := Int.natAbs_of_nonneg (le_of_lt hq2)
    omega
  exact Prod.ext hp1eq hp2eq

/-- **Proposition 4.2(2) (Sharp uniform block-size bound — strict determinant form):**
for any `N ≥ 1`, any rectangle `(0, W₁] × (0, W₂]` of arbitrary aspect ratio, and any finite set `S`
of positive primitive lattice points with `v ≡ lam * u (mod N)`, either `S` is empty or
`(S.card - 1) * N < 2 * W₁ * W₂`.

The proof orders `S` by slope, radially scales each point `P_k` to the top/right boundary point
`Q_k = min(W₁/u_k, W₂/v_k) P_k`, and bounds `det(P_k, P_{k+1}) ≤ det(Q_k, Q_{k+1}) ≤ s(k+1) - s(k)`
for the boundary parameter `s(k) = W₁ Y_k + W₂ (W₁ - X_k) ∈ (0, 2 W₁ W₂)`, telescoping with zero
measure theory. -/
theorem primitive_block_card_lt_bound {N : ℕ} (hN : 0 < N) (lam : ℤ)
    {W₁ W₂ : ℝ} (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (S : Finset (ℤ × ℤ))
    (hpos : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2)
    (hbox : ∀ p ∈ S, (p.1 : ℝ) ≤ W₁ ∧ (p.2 : ℝ) ≤ W₂)
    (hprim : ∀ p ∈ S, Int.gcd p.1 p.2 = 1)
    (hblk : ∀ p ∈ S, (N : ℤ) ∣ (p.2 - lam * p.1)) :
    S.card = 0 ∨ ((S.card - 1 : ℕ) : ℝ) * (N : ℝ) < 2 * W₁ * W₂ := by
  classical
  by_cases h0 : S.card = 0
  · exact Or.inl h0
  right
  let slope : ℤ × ℤ → ℚ := fun p => (p.2 : ℚ) / (p.1 : ℚ)
  have hinj : Set.InjOn slope (S : Set (ℤ × ℤ)) := slope_injOn_primitive hpos hprim
  let T : Finset ℚ := S.image slope
  have hTcard : T.card = S.card := Finset.card_image_of_injOn hinj
  let m : ℕ := S.card
  have hm_pos : 0 < m := Nat.pos_of_ne_zero h0
  let ord : Fin m ≃o ↥T := T.orderIsoOfFin hTcard
  have hex : ∀ k : Fin m, ∃ p ∈ S, slope p = (ord k).1 := fun k =>
    Finset.mem_image.mp (ord k).2
  let P : Fin m → ℤ × ℤ := fun k => Classical.choose (hex k)
  have hP_mem : ∀ k, P k ∈ S := fun k => (Classical.choose_spec (hex k)).1
  have hP_slope : ∀ k, slope (P k) = (ord k).1 := fun k => (Classical.choose_spec (hex k)).2
  let u : Fin m → ℝ := fun k => ((P k).1 : ℝ)
  let v : Fin m → ℝ := fun k => ((P k).2 : ℝ)
  have hu_pos : ∀ k, 0 < u k := fun k => Int.cast_pos.mpr (hpos (P k) (hP_mem k)).1
  have hv_pos : ∀ k, 0 < v k := fun k => Int.cast_pos.mpr (hpos (P k) (hP_mem k)).2
  have hu_le : ∀ k, u k ≤ W₁ := fun k => (hbox (P k) (hP_mem k)).1
  have hv_le : ∀ k, v k ≤ W₂ := fun k => (hbox (P k) (hP_mem k)).2
  -- Radial projection Q_k = (X_k, Y_k) onto the top/right boundary of [0, W₁] × [0, W₂]
  let μ : Fin m → ℝ := fun k => min (W₁ / u k) (W₂ / v k)
  let X : Fin m → ℝ := fun k => μ k * u k
  let Y : Fin m → ℝ := fun k => μ k * v k
  let bparam : Fin m → ℝ := fun k => W₁ * Y k + W₂ * (W₁ - X k)
  have hμ_ge : ∀ k, 1 ≤ μ k := fun k =>
    le_min ((one_le_div (hu_pos k)).mpr (hu_le k)) ((one_le_div (hv_pos k)).mpr (hv_le k))
  have hX_pos : ∀ k, 0 < X k := fun k => mul_pos (lt_of_lt_of_le zero_lt_one (hμ_ge k)) (hu_pos k)
  have hY_pos : ∀ k, 0 < Y k := fun k => mul_pos (lt_of_lt_of_le zero_lt_one (hμ_ge k)) (hv_pos k)
  have hX_le : ∀ k, X k ≤ W₁ := fun k => by
    dsimp only [X, μ]
    calc
      min (W₁ / u k) (W₂ / v k) * u k ≤ (W₁ / u k) * u k :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt (hu_pos k))
      _ = W₁ := div_mul_cancel₀ W₁ (ne_of_gt (hu_pos k))
  have hY_le : ∀ k, Y k ≤ W₂ := fun k => by
    dsimp only [Y, μ]
    calc
      min (W₁ / u k) (W₂ / v k) * v k ≤ (W₂ / v k) * v k :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt (hv_pos k))
      _ = W₂ := div_mul_cancel₀ W₂ (ne_of_gt (hv_pos k))
  have hbdry : ∀ k, X k = W₁ ∨ Y k = W₂ := fun k => by
    dsimp only [X, Y, μ]
    rcases le_total (W₁ / u k) (W₂ / v k) with hle | hle
    · left
      rw [min_eq_left hle, div_mul_cancel₀ W₁ (ne_of_gt (hu_pos k))]
    · right
      rw [min_eq_right hle, div_mul_cancel₀ W₂ (ne_of_gt (hv_pos k))]
  -- Step inequality for each consecutive pair
  have hstep : ∀ (j : ℕ) (hj : j < m - 1),
      (N : ℝ) ≤ bparam ⟨j + 1, by omega⟩ - bparam ⟨j, by omega⟩ := by
    intro j hj
    let k : Fin m := ⟨j, by omega⟩
    let k' : Fin m := ⟨j + 1, by omega⟩
    have hlt_ord : (ord k).1 < (ord k').1 := ord.strictMono (show k < k' by simp [k, k', Fin.lt_def])
    have hlt_slope : slope (P k) < slope (P k') := by rwa [hP_slope k, hP_slope k']
    have hp1_pos : (0 : ℚ) < ((P k).1 : ℚ) := Int.cast_pos.mpr (hpos (P k) (hP_mem k)).1
    have hq1_pos : (0 : ℚ) < ((P k').1 : ℚ) := Int.cast_pos.mpr (hpos (P k') (hP_mem k')).1
    have hdet_q : (0 : ℚ) < ((P k).1 : ℚ) * ((P k').2 : ℚ) - ((P k).2 : ℚ) * ((P k').1 : ℚ) := by
      dsimp only [slope] at hlt_slope
      rw [div_lt_div_iff₀ hp1_pos hq1_pos] at hlt_slope
      linarith
    have hdet_pos : 0 < det2 (P k) (P k') := by
      unfold det2
      exact_mod_cast hdet_q
    have hdet_dvd : (N : ℤ) ∣ det2 (P k) (P k') := by
      have hid : det2 (P k) (P k') =
          (P k).1 * ((P k').2 - lam * (P k').1) - ((P k).2 - lam * (P k).1) * (P k').1 := by
        unfold det2; ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right (hblk (P k') (hP_mem k')) _)
        (dvd_mul_of_dvd_left (hblk (P k) (hP_mem k)) _)
    have hdet_ge_z : (N : ℤ) ≤ det2 (P k) (P k') := Int.le_of_dvd hdet_pos hdet_dvd
    have hdet_ge : (N : ℝ) ≤ u k * v k' - v k * u k' := by
      have hcast : ((N : ℤ) : ℝ) ≤ ((det2 (P k) (P k') : ℤ) : ℝ) := by exact_mod_cast hdet_ge_z
      simpa [det2, u, v] using hcast
    have hdet_pos_r : 0 < u k * v k' - v k * u k' :=
      lt_of_lt_of_le (Nat.cast_pos.mpr hN) hdet_ge
    have hdet_Q_ge : u k * v k' - v k * u k' ≤ X k * Y k' - Y k * X k' := by
      have hfac : X k * Y k' - Y k * X k' = (μ k * μ k') * (u k * v k' - v k * u k') := by
        dsimp only [X, Y]; ring
      rw [hfac]
      have hμμ : 1 ≤ μ k * μ k' := by nlinarith [hμ_ge k, hμ_ge k']
      nlinarith
    have hdet_Q_pos : 0 < X k * Y k' - Y k * X k' := lt_of_lt_of_le hdet_pos_r hdet_Q_ge
    have hdet_Q_le : X k * Y k' - Y k * X k' ≤ bparam k' - bparam k := by
      dsimp only [bparam]
      have hXk := hX_le k
      have hYk := hY_le k
      have hXk' := hX_le k'
      have hYk' := hY_le k'
      rcases hbdry k with h1 | h1 <;> rcases hbdry k' with h2 | h2
      · rw [h1, h2]; linarith
      · rw [h1, h2]; nlinarith
      · rw [h1, h2] at hdet_Q_pos; nlinarith [hX_pos k, hY_pos k', hW₁, hW₂]
      · rw [h1, h2]; linarith
    exact le_trans hdet_ge (le_trans hdet_Q_ge hdet_Q_le)
  -- Telescope over j ∈ range (m - 1)
  let f : ℕ → ℝ := fun j => if hj : j < m then bparam ⟨j, hj⟩ else 0
  have hsum_le : ((m - 1 : ℕ) : ℝ) * (N : ℝ) ≤ f (m - 1) - f 0 := by
    calc
      ((m - 1 : ℕ) : ℝ) * (N : ℝ)
          = ∑ _j ∈ Finset.range (m - 1), (N : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (m - 1), (f (j + 1) - f j) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj' : j < m - 1 := Finset.mem_range.mp hj
            have h1 : j + 1 < m := by omega
            have h2 : j < m := by omega
            simp only [f, dif_pos h1, dif_pos h2]
            exact hstep j hj'
      _ = f (m - 1) - f 0 := Finset.sum_range_sub f (m - 1)
  have hf0_pos : 0 < f 0 := by
    simp only [f, dif_pos hm_pos, bparam]
    have h1 : 0 < W₁ * Y ⟨0, hm_pos⟩ := mul_pos hW₁ (hY_pos ⟨0, hm_pos⟩)
    have h2 : 0 ≤ W₂ * (W₁ - X ⟨0, hm_pos⟩) := mul_nonneg (le_of_lt hW₂) (sub_nonneg.mpr (hX_le _))
    linarith
  have hf_last_lt : f (m - 1) < 2 * W₁ * W₂ := by
    have hlt : m - 1 < m := by omega
    simp only [f, dif_pos hlt, bparam]
    have h1 : W₁ * Y ⟨m - 1, hlt⟩ ≤ W₁ * W₂ := mul_le_mul_of_nonneg_left (hY_le _) (le_of_lt hW₁)
    have h2 : W₂ * (W₁ - X ⟨m - 1, hlt⟩) < W₂ * W₁ := by
      have := hX_pos ⟨m - 1, hlt⟩
      nlinarith
    linarith
  exact lt_of_le_of_lt hsum_le (by linarith)

/-- **Proposition 4.2(2) (Sharp uniform block-size bound — `1 + 2 Δ_blk` form):**
`#(Ω ∩ C_λ) ≤ 1 + 2 * (W₁ * W₂ / N)` uniformly over all `λ` and all aspect ratios `W₁ / W₂`. -/
theorem primitive_block_card_le {N : ℕ} (hN : 0 < N) (lam : ℤ)
    {W₁ W₂ : ℝ} (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (S : Finset (ℤ × ℤ))
    (hpos : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2)
    (hbox : ∀ p ∈ S, (p.1 : ℝ) ≤ W₁ ∧ (p.2 : ℝ) ≤ W₂)
    (hprim : ∀ p ∈ S, Int.gcd p.1 p.2 = 1)
    (hblk : ∀ p ∈ S, (N : ℤ) ∣ (p.2 - lam * p.1)) :
    (S.card : ℝ) ≤ 1 + 2 * (W₁ * W₂ / (N : ℝ)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hΔ : 0 ≤ W₁ * W₂ / (N : ℝ) := div_nonneg (mul_nonneg (le_of_lt hW₁) (le_of_lt hW₂)) (le_of_lt hNr)
  by_cases h0 : S.card = 0
  · rw [h0]; simp; linarith
  · have hlt := (primitive_block_card_lt_bound hN lam hW₁ hW₂ S hpos hbox hprim hblk).resolve_left h0
    have hpos_card : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr h0
    have hsub : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub hpos_card, Nat.cast_one]
    rw [hsub] at hlt
    have hdiv : (S.card : ℝ) - 1 < (2 * W₁ * W₂) / (N : ℝ) := (lt_div_iff₀ hNr).mpr hlt
    have heq : (2 * W₁ * W₂) / (N : ℝ) = 2 * (W₁ * W₂ / (N : ℝ)) := by ring
    linarith

/-! ### Section 2: Proposition 4.2(3) — Spectral Gram-Trace Pairing Bound -/

/-- Spectral decomposition of `H = A ∘ₗ A*` on a finite-dimensional Euclidean space `ℂ^S`:
for every `R : ℕ`, `(⟪v, (A ∘ₗ A*)^R v⟫).re = ∑ i, (μ i)^R * ‖⟪e_i, v⟫‖²` with `μ i ≥ 0`. -/
private lemma spectral_moment_re {S : Type*} [Fintype S] [DecidableEq S]
    (A : EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S) :
    ∃ (n : ℕ) (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ S)) (μ : Fin n → ℝ),
      (∀ i, 0 ≤ μ i) ∧
      (∀ (v : EuclideanSpace ℂ S) (R : ℕ),
        (⟪v, ((A ∘ₗ LinearMap.adjoint A) ^ R) v⟫_ℂ).re = ∑ i, (μ i) ^ R * ‖⟪b i, v⟫_ℂ‖ ^ 2) ∧
      (∀ v : EuclideanSpace ℂ S, ‖v‖ ^ 2 = ∑ i, ‖⟪b i, v⟫_ℂ‖ ^ 2) := by
  let H : EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S := A ∘ₗ LinearMap.adjoint A
  have hH_symm : H.IsSymmetric := by
    intro x y
    change ⟪A (LinearMap.adjoint A x), y⟫_ℂ = ⟪x, A (LinearMap.adjoint A y)⟫_ℂ
    rw [← LinearMap.adjoint_inner_right A, LinearMap.adjoint_inner_left A]
  let n : ℕ := Fintype.card S
  have hn : Module.finrank ℂ (EuclideanSpace ℂ S) = n := finrank_euclideanSpace
  let b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ S) := hH_symm.eigenvectorBasis hn
  let μ : Fin n → ℝ := hH_symm.eigenvalues hn
  have hH_b : ∀ i, H (b i) = (μ i : ℂ) • b i := fun i => hH_symm.apply_eigenvectorBasis hn i
  have hH_pow_b : ∀ (R : ℕ) (i : Fin n), (H ^ R) (b i) = ((μ i : ℂ) ^ R) • b i := by
    intro R
    induction R with
    | zero =>
        intro i
        simp
    | succ r ih =>
        intro i
        rw [pow_succ']
        change H ((H ^ r) (b i)) = _
        rw [ih i, map_smul, hH_b i, smul_smul, pow_succ]
  have hb_orth : ∀ i j, ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hμ_nonneg : ∀ i, 0 ≤ μ i := by
    intro i
    have h1 : ⟪b i, H (b i)⟫_ℂ = (μ i : ℂ) := by
      rw [hH_b i, inner_smul_right, hb_orth i i, if_pos rfl, mul_one]
    have h2 : ⟪b i, H (b i)⟫_ℂ = ⟪LinearMap.adjoint A (b i), LinearMap.adjoint A (b i)⟫_ℂ := by
      change ⟪b i, A (LinearMap.adjoint A (b i))⟫_ℂ = _
      rw [LinearMap.adjoint_inner_left A]
    have h3 : (μ i : ℂ) = ((‖LinearMap.adjoint A (b i)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← h1, h2, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    have hre := congrArg Complex.re h3
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    positivity
  have hnorm_sq : ∀ v : EuclideanSpace ℂ S, ‖v‖ ^ 2 = ∑ i, ‖⟪b i, v⟫_ℂ‖ ^ 2 := by
    intro v
    have h := b.sum_sq_norm_inner_right v
    exact h.symm
  have hmom : ∀ (v : EuclideanSpace ℂ S) (R : ℕ),
      (⟪v, (H ^ R) v⟫_ℂ).re = ∑ i, (μ i) ^ R * ‖⟪b i, v⟫_ℂ‖ ^ 2 := by
    intro v R
    have hv : v = ∑ i, ⟪b i, v⟫_ℂ • b i := (b.sum_repr' v).symm
    have hHv : (H ^ R) v = ∑ i, (⟪b i, v⟫_ℂ * (μ i : ℂ) ^ R) • b i := by
      conv_lhs => rw [hv]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hH_pow_b R i, smul_smul]
    have hinner : ⟪v, (H ^ R) v⟫_ℂ = ∑ i, ((μ i : ℂ) ^ R) * (starRingEnd ℂ ⟪b i, v⟫_ℂ * ⟪b i, v⟫_ℂ) := by
      calc
        ⟪v, (H ^ R) v⟫_ℂ
            = ⟪∑ i, ⟪b i, v⟫_ℂ • b i, ∑ i, (⟪b i, v⟫_ℂ * (μ i : ℂ) ^ R) • b i⟫_ℂ := by
                rw [← hv, ← hHv]
        _ = ∑ i, ((μ i : ℂ) ^ R) * (starRingEnd ℂ ⟪b i, v⟫_ℂ * ⟪b i, v⟫_ℂ) := by
              rw [sum_inner]
              apply Finset.sum_congr rfl
              intro i _
              rw [inner_sum, Finset.sum_eq_single i]
              · rw [inner_smul_left, inner_smul_right, hb_orth i i, if_pos rfl, mul_one]
                change starRingEnd ℂ ⟪b i, v⟫_ℂ * (⟪b i, v⟫_ℂ * (μ i : ℂ) ^ R) = _
                ring
              · intro j _ hji
                rw [inner_smul_left, inner_smul_right, hb_orth i j, if_neg (Ne.symm hji),
                  mul_zero, mul_zero]
              · intro hi
                exact (hi (Finset.mem_univ i)).elim
    rw [hinner, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hmul : starRingEnd ℂ ⟪b i, v⟫_ℂ * ⟪b i, v⟫_ℂ = ((‖⟪b i, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hmul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact ⟨n, b, μ, hμ_nonneg, hmom, hnorm_sq⟩

/-- Weighted discrete Jensen inequality `(∑ c_i μ_i)^R ≤ (∑ c_i)^(R-1) (∑ c_i μ_i^R)`
for `c_i ≥ 0`, `μ_i ≥ 0`, and `R ≥ 1`. -/
private lemma weighted_jensen_pow {ι : Type*} (s : Finset ι) (c μ : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hμ : ∀ i ∈ s, 0 ≤ μ i) {R : ℕ} (hR : 1 ≤ R) :
    (∑ i ∈ s, c i * μ i) ^ R ≤ (∑ i ∈ s, c i) ^ (R - 1) * (∑ i ∈ s, c i * (μ i) ^ R) := by
  let W : ℝ := ∑ i ∈ s, c i
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg hc
  by_cases hW0 : W = 0
  · have hc0 : ∀ i ∈ s, c i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hc).mp hW0
    have hlhs : ∑ i ∈ s, c i * μ i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hc0 i hi, zero_mul]
    rw [hlhs, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg hW_nonneg _)
      (Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (pow_nonneg (hμ i hi) R))
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nonneg (Ne.symm hW0)
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ R) := convexOn_pow R
    have hsum_w : ∑ i ∈ s, c i / W = 1 := by
      rw [← Finset.sum_div, div_self hW0]
    have hj := hconv.map_sum_le (t := s) (w := fun i => c i / W) (p := μ)
      (fun i hi => div_nonneg (hc i hi) (le_of_lt hW_pos))
      hsum_w
      (fun i hi => hμ i hi)
    simp only [smul_eq_mul] at hj
    have h1 : (∑ i ∈ s, c i / W * μ i) = (∑ i ∈ s, c i * μ i) / W := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h2 : (∑ i ∈ s, c i / W * (μ i) ^ R) = (∑ i ∈ s, c i * (μ i) ^ R) / W := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, h2, div_pow] at hj
    have hWR_pos : 0 < W ^ R := pow_pos hW_pos R
    have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hWR_pos)
    have hpow_split : W ^ R = W ^ (R - 1) * W := by
      conv_lhs => rw [← Nat.sub_add_cancel hR, pow_succ]
    rw [mul_div_cancel₀ _ (ne_of_gt hWR_pos)] at hmul
    calc
      (∑ i ∈ s, c i * μ i) ^ R
          ≤ W ^ R * ((∑ i ∈ s, c i * (μ i) ^ R) / W) := hmul
      _ = W ^ (R - 1) * (W * ((∑ i ∈ s, c i * (μ i) ^ R) / W)) := by
          rw [hpow_split]; ring
      _ = W ^ (R - 1) * (∑ i ∈ s, c i * (μ i) ^ R) := by
          rw [mul_div_cancel₀ _ hW0]

/-- **Proposition 4.2(3) (Spectral Gram-trace pairing bound — integer-power form):**
for any finite family of block operators `A_λ` on finite-dimensional Hilbert spaces, with
`f_λ = ∑_{P ∈ V_λ} coeff_λ(P) • u_λ(P)`, `|V_λ| ≤ B_max`, and `‖coeff_λ(P)‖ ≤ M_sup`,
we have for every `R ≥ 1`:
`‖∑_λ ⟪f_λ, A_λ f_λ⟫‖^(2R) ≤ (∑_λ ‖f_λ‖²)^(2R - 1) * (B_max * M_sup² * ∑_λ ∑_{P ∈ V_λ} Re ⟪u_λ(P), (A_λ A_λ*)^R u_λ(P)⟫)`. -/
theorem spectral_block_pairing_pow
    {Λ : Type*} [Fintype Λ]
    {S : Λ → Type*} [∀ l, Fintype (S l)] [∀ l, DecidableEq (S l)]
    {Vtx : Λ → Type*}
    (A : ∀ l, EuclideanSpace ℂ (S l) →ₗ[ℂ] EuclideanSpace ℂ (S l))
    (V : ∀ l, Finset (Vtx l))
    (coeff : ∀ l, Vtx l → ℂ)
    (u : ∀ l, Vtx l → EuclideanSpace ℂ (S l))
    (B_max M_sup : ℝ)
    (hVcard : ∀ l, ((V l).card : ℝ) ≤ B_max)
    (hM : ∀ l, ∀ P ∈ V l, ‖coeff l P‖ ≤ M_sup)
    {R : ℕ} (hR : 1 ≤ R) :
    let f : ∀ l, EuclideanSpace ℂ (S l) := fun l => ∑ P ∈ V l, coeff l P • u l P
    ‖∑ l, ⟪f l, A l (f l)⟫_ℂ‖ ^ (2 * R) ≤
      (∑ l, ‖f l‖ ^ 2) ^ (2 * R - 1) *
        (B_max * M_sup ^ 2 *
          ∑ l, ∑ P ∈ V l, (⟪u l P, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (u l P)⟫_ℂ).re) := by
  classical
  intro f
  -- Extract spectral data for H_l = A_l ∘ A_l* on each block l
  have hspec := fun l => spectral_moment_re (A l)
  let n : Λ → ℕ := fun l => Classical.choose (hspec l)
  let b : ∀ l, OrthonormalBasis (Fin (n l)) ℂ (EuclideanSpace ℂ (S l)) :=
    fun l => Classical.choose (Classical.choose_spec (hspec l))
  let μ : ∀ l, Fin (n l) → ℝ :=
    fun l => Classical.choose (Classical.choose_spec (Classical.choose_spec (hspec l)))
  have hspec_prop : ∀ l,
      (∀ i, 0 ≤ μ l i) ∧
      (∀ (v : EuclideanSpace ℂ (S l)) (k : ℕ),
        (⟪v, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ k) v⟫_ℂ).re =
          ∑ i, (μ l i) ^ k * ‖⟪b l i, v⟫_ℂ‖ ^ 2) ∧
      (∀ v : EuclideanSpace ℂ (S l), ‖v‖ ^ 2 = ∑ i, ‖⟪b l i, v⟫_ℂ‖ ^ 2) :=
    fun l => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hspec l)))
  -- Step 1: Cauchy-Schwarz across blocks
  have hcs :
      ‖∑ l, ⟪f l, A l (f l)⟫_ℂ‖ ^ 2 ≤
        (∑ l, ‖LinearMap.adjoint (A l) (f l)‖ ^ 2) * (∑ l, ‖f l‖ ^ 2) := by
    have htri : ‖∑ l, ⟪f l, A l (f l)⟫_ℂ‖ ≤
        ∑ l, ‖LinearMap.adjoint (A l) (f l)‖ * ‖f l‖ := by
      calc
        ‖∑ l, ⟪f l, A l (f l)⟫_ℂ‖
            ≤ ∑ l, ‖⟪f l, A l (f l)⟫_ℂ‖ := norm_sum_le _ _
        _ = ∑ l, ‖⟪LinearMap.adjoint (A l) (f l), f l⟫_ℂ‖ := by
            apply Finset.sum_congr rfl
            intro l _
            rw [LinearMap.adjoint_inner_left]
        _ ≤ ∑ l, ‖LinearMap.adjoint (A l) (f l)‖ * ‖f l‖ := by
            apply Finset.sum_le_sum
            intro l _
            exact norm_inner_le_norm _ _
    have hsq := sq_le_sq' (by linarith [norm_nonneg (∑ l, ⟪f l, A l (f l)⟫_ℂ)]) htri
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun l => ‖LinearMap.adjoint (A l) (f l)‖) (fun l => ‖f l‖))
  -- Identify ‖A_l* f_l‖² = Re ⟪f_l, H_l f_l⟫
  have hnorm_adj : ∀ l,
      ‖LinearMap.adjoint (A l) (f l)‖ ^ 2 = ∑ i, (μ l i) * ‖⟪b l i, f l⟫_ℂ‖ ^ 2 := by
    intro l
    have h1 : ((‖LinearMap.adjoint (A l) (f l)‖ ^ 2 : ℝ) : ℂ) =
        ⟪f l, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ 1) (f l)⟫_ℂ := by
      rw [pow_one]
      change _ = ⟪f l, A l (LinearMap.adjoint (A l) (f l))⟫_ℂ
      rw [← LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    have hre := congrArg Complex.re h1
    simp only [Complex.ofReal_re] at hre
    rw [hre, (hspec_prop l).2.1 (f l) 1]
    simp only [pow_one]
  -- Step 2: Weighted Jensen on Sigma (fun l => Fin (n l))
  have hjensen :
      (∑ l, ‖LinearMap.adjoint (A l) (f l)‖ ^ 2) ^ R ≤
        (∑ l, ‖f l‖ ^ 2) ^ (R - 1) *
          (∑ l, (⟪f l, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (f l)⟫_ℂ).re) := by
    have hL : (∑ l, ‖LinearMap.adjoint (A l) (f l)‖ ^ 2) =
        ∑ x : Sigma (fun l => Fin (n l)), ‖⟪b x.1 x.2, f x.1⟫_ℂ‖ ^ 2 * μ x.1 x.2 := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro l _
      rw [hnorm_adj l]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hW : (∑ l, ‖f l‖ ^ 2) =
        ∑ x : Sigma (fun l => Fin (n l)), ‖⟪b x.1 x.2, f x.1⟫_ℂ‖ ^ 2 := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro l _
      exact (hspec_prop l).2.2 (f l)
    have hRsum : (∑ l, (⟪f l, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (f l)⟫_ℂ).re) =
        ∑ x : Sigma (fun l => Fin (n l)), ‖⟪b x.1 x.2, f x.1⟫_ℂ‖ ^ 2 * (μ x.1 x.2) ^ R := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro l _
      rw [(hspec_prop l).2.1 (f l) R]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hL, hW, hRsum]
    exact weighted_jensen_pow Finset.univ
      (fun x : Sigma (fun l => Fin (n l)) => ‖⟪b x.1 x.2, f x.1⟫_ℂ‖ ^ 2)
      (fun x : Sigma (fun l => Fin (n l)) => μ x.1 x.2)
      (fun _ _ => sq_nonneg _)
      (fun x _ => (hspec_prop x.1).1 x.2)
      hR
  -- Step 3: Per-block Gram-trace bound via the same eigenbasis
  have hgram : ∀ l,
      (⟪f l, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (f l)⟫_ℂ).re ≤
        B_max * M_sup ^ 2 *
          ∑ P ∈ V l, (⟪u l P, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (u l P)⟫_ℂ).re := by
    intro l
    rw [(hspec_prop l).2.1 (f l) R]
    have hcoeff_sq : ∑ P ∈ V l, ‖coeff l P‖ ^ 2 ≤ B_max * M_sup ^ 2 := by
      calc
        ∑ P ∈ V l, ‖coeff l P‖ ^ 2
            ≤ ∑ _P ∈ V l, M_sup ^ 2 := by
              apply Finset.sum_le_sum
              intro P hP
              exact pow_le_pow_left₀ (norm_nonneg _) (hM l P hP) 2
        _ = ((V l).card : ℝ) * M_sup ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ B_max * M_sup ^ 2 := mul_le_mul_of_nonneg_right (hVcard l) (sq_nonneg M_sup)
    have hinner_cs : ∀ i,
        ‖⟪b l i, f l⟫_ℂ‖ ^ 2 ≤
          (B_max * M_sup ^ 2) * ∑ P ∈ V l, ‖⟪b l i, u l P⟫_ℂ‖ ^ 2 := by
      intro i
      have hexp : ⟪b l i, f l⟫_ℂ = ∑ P ∈ V l, coeff l P * ⟪b l i, u l P⟫_ℂ := by
        dsimp only [f]
        rw [inner_sum]
        apply Finset.sum_congr rfl
        intro P _
        rw [inner_smul_right]
      have htri : ‖⟪b l i, f l⟫_ℂ‖ ≤ ∑ P ∈ V l, ‖coeff l P‖ * ‖⟪b l i, u l P⟫_ℂ‖ := by
        rw [hexp]
        calc
          ‖∑ P ∈ V l, coeff l P * ⟪b l i, u l P⟫_ℂ‖
              ≤ ∑ P ∈ V l, ‖coeff l P * ⟪b l i, u l P⟫_ℂ‖ := norm_sum_le _ _
          _ = ∑ P ∈ V l, ‖coeff l P‖ * ‖⟪b l i, u l P⟫_ℂ‖ := by
              apply Finset.sum_congr rfl; intro P _; exact norm_mul _ _
      have hsq := sq_le_sq' (by linarith [norm_nonneg ⟪b l i, f l⟫_ℂ]) htri
      calc
        ‖⟪b l i, f l⟫_ℂ‖ ^ 2
            ≤ (∑ P ∈ V l, ‖coeff l P‖ * ‖⟪b l i, u l P⟫_ℂ‖) ^ 2 := hsq
        _ ≤ (∑ P ∈ V l, ‖coeff l P‖ ^ 2) * (∑ P ∈ V l, ‖⟪b l i, u l P⟫_ℂ‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq (V l) (fun P => ‖coeff l P‖) (fun P => ‖⟪b l i, u l P⟫_ℂ‖)
        _ ≤ (B_max * M_sup ^ 2) * ∑ P ∈ V l, ‖⟪b l i, u l P⟫_ℂ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc
      ∑ i, (μ l i) ^ R * ‖⟪b l i, f l⟫_ℂ‖ ^ 2
          ≤ ∑ i, (μ l i) ^ R * ((B_max * M_sup ^ 2) * ∑ P ∈ V l, ‖⟪b l i, u l P⟫_ℂ‖ ^ 2) := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_left (hinner_cs i) (pow_nonneg ((hspec_prop l).1 i) R)
      _ = (B_max * M_sup ^ 2) * ∑ i, ∑ P ∈ V l, (μ l i) ^ R * ‖⟪b l i, u l P⟫_ℂ‖ ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [← mul_assoc, mul_comm ((μ l i) ^ R), mul_assoc, Finset.mul_sum]
      _ = (B_max * M_sup ^ 2) * ∑ P ∈ V l, ∑ i, (μ l i) ^ R * ‖⟪b l i, u l P⟫_ℂ‖ ^ 2 := by
            rw [Finset.sum_comm]
      _ = B_max * M_sup ^ 2 *
            ∑ P ∈ V l, (⟪u l P, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (u l P)⟫_ℂ).re := by
            congr 1
            apply Finset.sum_congr rfl
            intro P _
            exact ((hspec_prop l).2.1 (u l P) R).symm
  -- Step 4: Combine Steps 1, 2, 3
  have hfn_nonneg : 0 ≤ ∑ l, ‖f l‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpow_cs :
      ‖∑ l, ⟪f l, A l (f l)⟫_ℂ‖ ^ (2 * R) ≤
        (∑ l, ‖LinearMap.adjoint (A l) (f l)‖ ^ 2) ^ R * (∑ l, ‖f l‖ ^ 2) ^ R := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) hcs R
  have hpow_comb : (∑ l, ‖f l‖ ^ 2) ^ (R - 1) * (∑ l, ‖f l‖ ^ 2) ^ R =
      (∑ l, ‖f l‖ ^ 2) ^ (2 * R - 1) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    ‖∑ l, ⟪f l, A l (f l)⟫_ℂ‖ ^ (2 * R)
        ≤ (∑ l, ‖LinearMap.adjoint (A l) (f l)‖ ^ 2) ^ R * (∑ l, ‖f l‖ ^ 2) ^ R := hpow_cs
    _ ≤ ((∑ l, ‖f l‖ ^ 2) ^ (R - 1) *
          ∑ l, (⟪f l, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (f l)⟫_ℂ).re) *
          (∑ l, ‖f l‖ ^ 2) ^ R :=
        mul_le_mul_of_nonneg_right hjensen (pow_nonneg hfn_nonneg R)
    _ = (∑ l, ‖f l‖ ^ 2) ^ (2 * R - 1) *
          ∑ l, (⟪f l, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (f l)⟫_ℂ).re := by
        rw [← hpow_comb]; ring
    _ ≤ (∑ l, ‖f l‖ ^ 2) ^ (2 * R - 1) *
          (∑ l, B_max * M_sup ^ 2 *
            ∑ P ∈ V l, (⟪u l P, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (u l P)⟫_ℂ).re) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hgram l) (pow_nonneg hfn_nonneg _)
    _ = (∑ l, ‖f l‖ ^ 2) ^ (2 * R - 1) *
          (B_max * M_sup ^ 2 *
            ∑ l, ∑ P ∈ V l, (⟪u l P, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (u l P)⟫_ℂ).re) := by
        rw [← Finset.mul_sum]

/-- **Proposition 4.2(3) (Spectral Gram-trace pairing bound — fractional-exponent form, eq. (4.7)):**
taking the `1 / (2R)`-th root of `spectral_block_pairing_pow`, with constant positive state measure
`σ > 0` (`⟪x, y⟫_σ = σ * ⟪x, y⟫`, `‖f‖_σ = √(σ * ∑_l ‖f_l‖²)`). -/
theorem weighted_spectral_block_pairing_rpow
    {Λ : Type*} [Fintype Λ]
    {S : Λ → Type*} [∀ l, Fintype (S l)] [∀ l, DecidableEq (S l)]
    {Vtx : Λ → Type*}
    (A : ∀ l, EuclideanSpace ℂ (S l) →ₗ[ℂ] EuclideanSpace ℂ (S l))
    (V : ∀ l, Finset (Vtx l))
    (coeff : ∀ l, Vtx l → ℂ)
    (u : ∀ l, Vtx l → EuclideanSpace ℂ (S l))
    (σ B_max M_sup : ℝ) (hσ : 0 < σ) (hB_nonneg : 0 ≤ B_max)
    (hVcard : ∀ l, ((V l).card : ℝ) ≤ B_max)
    (hM : ∀ l, ∀ P ∈ V l, ‖coeff l P‖ ≤ M_sup)
    {R : ℕ} (hR : 1 ≤ R) :
    let f : ∀ l, EuclideanSpace ℂ (S l) := fun l => ∑ P ∈ V l, coeff l P • u l P
    let normF : ℝ := Real.sqrt (σ * ∑ l, ‖f l‖ ^ 2)
    let traceSum : ℝ :=
      ∑ l, ∑ P ∈ V l, σ * (⟪u l P, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (u l P)⟫_ℂ).re
    ‖σ * ∑ l, ⟪f l, A l (f l)⟫_ℂ‖ ≤
      normF ^ (2 - 1 / (R : ℝ)) * (B_max * M_sup ^ 2 * traceSum) ^ (1 / (2 * (R : ℝ))) := by
  intro f normF traceSum
  have hpow := spectral_block_pairing_pow A V coeff u B_max M_sup hVcard hM hR
  dsimp only at hpow
  have h2R_pos : (0 : ℝ) < (2 * (R : ℝ)) := by positivity
  have h2R_ne : (2 * (R : ℝ)) ≠ 0 := ne_of_gt h2R_pos
  have hfn_nonneg : 0 ≤ ∑ l, ‖f l‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htr_nonneg : 0 ≤ ∑ l, ∑ P ∈ V l,
      (⟪u l P, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (u l P)⟫_ℂ).re := by
    apply Finset.sum_nonneg
    intro l _
    apply Finset.sum_nonneg
    intro P _
    obtain ⟨n, b, μ, hμ, hmom, _⟩ := spectral_moment_re (A l)
    rw [hmom (u l P) R]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (hμ i) R) (sq_nonneg _)
  have hscaled_pow :
      ‖σ * ∑ l, ⟪f l, A l (f l)⟫_ℂ‖ ^ (2 * R) ≤
        (σ * ∑ l, ‖f l‖ ^ 2) ^ (2 * R - 1) * (B_max * M_sup ^ 2 * traceSum) := by
    have hnorm_mul : ‖(σ : ℂ) * ∑ l, ⟪f l, A l (f l)⟫_ℂ‖ = σ * ‖∑ l, ⟪f l, A l (f l)⟫_ℂ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hσ)]
    rw [hnorm_mul, mul_pow]
    have htr_eq : traceSum =
        σ * ∑ l, ∑ P ∈ V l, (⟪u l P, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (u l P)⟫_ℂ).re := by
      dsimp only [traceSum]
      simp_rw [← Finset.mul_sum]
    rw [htr_eq, mul_pow]
    have hσ_pow : σ ^ (2 * R) = σ ^ (2 * R - 1) * σ := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2 * R by omega), pow_succ]
    calc
      σ ^ (2 * R) * ‖∑ l, ⟪f l, A l (f l)⟫_ℂ‖ ^ (2 * R)
          ≤ σ ^ (2 * R) * ((∑ l, ‖f l‖ ^ 2) ^ (2 * R - 1) *
              (B_max * M_sup ^ 2 *
                ∑ l, ∑ P ∈ V l, (⟪u l P, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (u l P)⟫_ℂ).re)) :=
            mul_le_mul_of_nonneg_left hpow (pow_nonneg (le_of_lt hσ) _)
      _ = σ ^ (2 * R - 1) * (∑ l, ‖f l‖ ^ 2) ^ (2 * R - 1) *
            (B_max * M_sup ^ 2 *
              (σ * ∑ l, ∑ P ∈ V l, (⟪u l P, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (u l P)⟫_ℂ).re)) := by
            rw [hσ_pow]; ring
  have htrS_nonneg : 0 ≤ traceSum := by
    dsimp only [traceSum]
    rw [show (∑ l, ∑ P ∈ V l, σ * (⟪u l P, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (u l P)⟫_ℂ).re) =
        σ * ∑ l, ∑ P ∈ V l, (⟪u l P, ((A l ∘ₗ LinearMap.adjoint (A l)) ^ R) (u l P)⟫_ℂ).re by
      simp_rw [← Finset.mul_sum]]
    exact mul_nonneg (le_of_lt hσ) htr_nonneg
  have hrpow := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hscaled_pow (inv_nonneg.mpr (le_of_lt h2R_pos))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_mul, Nat.cast_ofNat,
    mul_inv_cancel₀ h2R_ne, Real.rpow_one] at hrpow
  rw [Real.mul_rpow (pow_nonneg (mul_nonneg (le_of_lt hσ) hfn_nonneg) _)
      (mul_nonneg (mul_nonneg hB_nonneg (sq_nonneg M_sup)) htrS_nonneg)] at hrpow
  have hfirst : ((σ * ∑ l, ‖f l‖ ^ 2) ^ (2 * R - 1)) ^ (2 * (R : ℝ))⁻¹ =
      normF ^ (2 - 1 / (R : ℝ)) := by
    dsimp only [normF]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (le_of_lt hσ) hfn_nonneg),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (le_of_lt hσ) hfn_nonneg)]
    congr 1
    rw [Nat.cast_sub (show 1 ≤ 2 * R by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hRne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [hfirst, one_div] at hrpow
  simpa only [one_div] using hrpow

/-! ### Section 3: Proposition 4.3 — Exact `N`-Conjugacy `T_λ^+`, `λ̃`-Independent `G_N`, and Continuous `𝒢_N` -/

/-- Exact `N`-conjugacy `T_λ^+(u, v) = (u, (v - lam * u) / N)` on integer lattice vectors. -/
def T_lam_plus (N : ℕ) (lam : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1, (p.2 - lam * p.1) / (N : ℤ))

/-- Inverse map `(T_λ^+)⁻¹(u, w) = (u, lam * u + N * w)`. -/
def T_lam_inv (N : ℕ) (lam : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (z.1, lam * z.1 + (N : ℤ) * z.2)

/-- Physical block vectors are automatically in the enlarged block `Ĉ_λ`. -/
theorem physBlock_subset_enlargedBlock {N : ℕ} (hN : 0 < N) {lam : ℤ} {p : ℤ × ℤ}
    (hp : InPhysBlock N lam p) : InEnlargedBlock N lam p := by
  rcases hp with ⟨hprim, hdvd⟩
  refine ⟨hdvd, ?_⟩
  rcases hdvd with ⟨w, hw⟩
  have hdiv : (p.2 - lam * p.1) / (N : ℤ) = w := by
    rw [hw, Int.mul_ediv_cancel_left _ (by positivity)]
  rw [hdiv]
  apply Nat.eq_one_of_dvd_one
  rw [← hprim]
  apply Nat.dvd_gcd
  · exact Nat.gcd_dvd_left _ _
  · have hd1 : ((Int.gcd p.1 w : ℕ) : ℤ) ∣ p.1 := Int.gcd_dvd_left p.1 w
    have hdw : ((Int.gcd p.1 w : ℕ) : ℤ) ∣ w := Int.gcd_dvd_right p.1 w
    have hdv : ((Int.gcd p.1 w : ℕ) : ℤ) ∣ p.2 := by
      have : p.2 = lam * p.1 + (N : ℤ) * w := by omega
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hd1 lam) (dvd_mul_of_dvd_right hdw (N : ℤ))
    exact Int.natCast_dvd.mp hdv

/-- **Proposition 4.3(1) (Exact bijection onto all primitive vectors):**
`T_λ^+` maps `Ĉ_λ` bijectively onto `{z ∈ ℤ² : gcd(z₁, z₂) = 1}`, with inverse `T_λ⁻¹`. -/
theorem T_lam_bijection {N : ℕ} (hN : 0 < N) (lam : ℤ) :
    (∀ p, InEnlargedBlock N lam p →
      Int.gcd (T_lam_plus N lam p).1 (T_lam_plus N lam p).2 = 1 ∧
        T_lam_inv N lam (T_lam_plus N lam p) = p) ∧
    (∀ z, Int.gcd z.1 z.2 = 1 →
      InEnlargedBlock N lam (T_lam_inv N lam z) ∧
        T_lam_plus N lam (T_lam_inv N lam z) = z) := by
  have hN0 : (N : ℤ) ≠ 0 := by positivity
  constructor
  · intro p ⟨hdvd, hprim⟩
    rcases hdvd with ⟨w, hw⟩
    have hdiv : (p.2 - lam * p.1) / (N : ℤ) = w := by
      rw [hw, Int.mul_ediv_cancel_left _ hN0]
    refine ⟨hprim, ?_⟩
    ext
    · rfl
    · dsimp only [T_lam_plus, T_lam_inv]
      rw [hdiv]
      omega
  · intro z hz
    have hsub : (T_lam_inv N lam z).2 - lam * (T_lam_inv N lam z).1 = (N : ℤ) * z.2 := by
      dsimp only [T_lam_inv]; ring
    have hdiv : ((T_lam_inv N lam z).2 - lam * (T_lam_inv N lam z).1) / (N : ℤ) = z.2 := by
      rw [hsub, Int.mul_ediv_cancel_left _ hN0]
    refine ⟨⟨⟨z.2, hsub⟩, ?_⟩, ?_⟩
    · rw [hdiv]
      exact hz
    · ext
      · rfl
      · dsimp only [T_lam_plus]
        exact hdiv

/-- **Proposition 4.3(2) (Exact determinant scaling and first-coordinate preservation):**
for `P, Q ∈ Ĉ_λ`, `T_λ^+` preserves first coordinates and scales determinants by `1 / N`:
`det(P, Q) = N * det(T_λ^+ P, T_λ^+ Q)`. -/
theorem det_T_lam_scale {N : ℕ} (hN : 0 < N) (lam : ℤ) {p q : ℤ × ℤ}
    (hp : (N : ℤ) ∣ (p.2 - lam * p.1)) (hq : (N : ℤ) ∣ (q.2 - lam * q.1)) :
    (T_lam_plus N lam p).1 = p.1 ∧
    det2 p q = (N : ℤ) * det2 (T_lam_plus N lam p) (T_lam_plus N lam q) := by
  have hN0 : (N : ℤ) ≠ 0 := by positivity
  rcases hp with ⟨wp, hwp⟩
  rcases hq with ⟨wq, hwq⟩
  have hdp : (p.2 - lam * p.1) / (N : ℤ) = wp := by
    rw [hwp, Int.mul_ediv_cancel_left _ hN0]
  have hdq : (q.2 - lam * q.1) / (N : ℤ) = wq := by
    rw [hwq, Int.mul_ediv_cancel_left _ hN0]
  refine ⟨rfl, ?_⟩
  dsimp only [det2, T_lam_plus]
  rw [hdp, hdq]
  have hp2 : p.2 = lam * p.1 + (N : ℤ) * wp := by omega
  have hq2 : q.2 = lam * q.1 + (N : ℤ) * wq := by omega
  rw [hp2, hq2]
  ring

/-- **Proposition 4.3(2) (Operator conjugacy):**
pulling back a finite-dimensional operator along any bijection `e : α ≃ β` preserves all
inner products, norms, and `R`-th return moments `⟨u_P, (A A*)^R u_P⟩` identically. -/
theorem operator_conjugacy_return_moment {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (A₁ : EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ β)
    (v : EuclideanSpace ℂ β) (R : ℕ) :
    let U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ β :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
    let A_N : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α :=
      U.symm.toLinearMap ∘ₗ A₁ ∘ₗ U.toLinearMap
    ⟪U.symm v, ((A_N ∘ₗ LinearMap.adjoint A_N) ^ R) (U.symm v)⟫_ℂ =
      ⟪v, ((A₁ ∘ₗ LinearMap.adjoint A₁) ^ R) v⟫_ℂ := by
  intro U A_N
  have hU_adj : LinearMap.adjoint U.toLinearMap = U.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [LinearMap.adjoint_inner_right]
    change ⟪U y, x⟫_ℂ = ⟪y, U.symm x⟫_ℂ
    simpa [U.apply_symm_apply] using (U.inner_map_map y (U.symm x))
  have hUsym_adj : LinearMap.adjoint U.symm.toLinearMap = U.toLinearMap := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [LinearMap.adjoint_inner_right]
    change ⟪U.symm y, x⟫_ℂ = ⟪y, U x⟫_ℂ
    simpa [U.symm_apply_apply] using (U.symm.inner_map_map y (U x))
  have hA_adj : LinearMap.adjoint A_N = U.symm.toLinearMap ∘ₗ LinearMap.adjoint A₁ ∘ₗ U.toLinearMap := by
    dsimp only [A_N]
    rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, hU_adj, hUsym_adj, LinearMap.comp_assoc]
  have hH_conj : A_N ∘ₗ LinearMap.adjoint A_N =
      U.symm.toLinearMap ∘ₗ (A₁ ∘ₗ LinearMap.adjoint A₁) ∘ₗ U.toLinearMap := by
    rw [hA_adj]
    ext x
    simp [A_N]
  have hH_pow : ∀ k : ℕ, (A_N ∘ₗ LinearMap.adjoint A_N) ^ k =
      U.symm.toLinearMap ∘ₗ ((A₁ ∘ₗ LinearMap.adjoint A₁) ^ k) ∘ₗ U.toLinearMap := by
    intro k
    induction k with
    | zero =>
        ext x
        simp
    | succ k ih =>
        rw [pow_succ, pow_succ, ih, hH_conj]
        ext x
        simp
  rw [hH_pow R]
  change ⟪U.symm v, U.symm (((A₁ ∘ₗ LinearMap.adjoint A₁) ^ R) (U (U.symm v)))⟫_ℂ = _
  rw [U.apply_symm_apply, U.symm.inner_map_map]

/-- **Proposition 4.3(3) (`λ̃`-independent determinant-`N` completion `G_N(u, v)`, eq. (4.8)):**
given `g = !![u, c; v, d] ∈ SL₂(ℤ)` with `u > 0`, `0 ≤ c < u`, and `v - lam * u = N * w`,
putting `q₀ = (N * c) / u`, `c' = (N * c) % u`, `d' = d - lam * c - q₀ * w`, and
`g'' = !![u, c'; w, d']` yields:
1. `g'' ∈ SL₂(ℤ)` (`det g'' = 1`),
2. `0 ≤ c' < u` and `u ∣ (v * c' + N)` (so `c' v ≡ -N (mod u)`),
3. `(T_λ^+)⁻¹ g'' = !![u, c'; v, (v * c' + N)/u]` is completely independent of `lam` and has
   determinant `N`,
4. `c' / u = Int.fract (N * (c / u))` (so `r_{T_λ^+ P} = {N r_P}`). -/
theorem detN_completion_independent_of_lam {N : ℕ} (lam u v c d w : ℤ)
    (hu : 0 < u) (hdet : u * d - v * c = 1)
    (hw : v - lam * u = (N : ℤ) * w) :
    let q₀ : ℤ := ((N : ℤ) * c) / u
    let c' : ℤ := ((N : ℤ) * c) % u
    let d' : ℤ := d - lam * c - q₀ * w
    let g'' : Matrix (Fin 2) (Fin 2) ℤ := !![u, c'; w, d']
    let Tinv : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; lam, (N : ℤ)]
    let d'' : ℤ := (v * c' + (N : ℤ)) / u
    let G_N : Matrix (Fin 2) (Fin 2) ℤ := !![u, c'; v, d'']
    g''.det = 1 ∧
    (0 ≤ c' ∧ c' < u) ∧
    u ∣ (v * c' + (N : ℤ)) ∧
    Tinv * g'' = G_N ∧
    G_N.det = (N : ℤ) ∧
    (c' : ℝ) / (u : ℝ) = Int.fract ((N : ℝ) * ((c : ℝ) / (u : ℝ))) := by
  intro q₀ c' d' g'' Tinv d'' G_N
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hdivmod : q₀ * u + c' = (N : ℤ) * c := by
    dsimp only [q₀, c']
    linarith [Int.mul_ediv_add_emod ((N : ℤ) * c) u]
  have hc'_range : 0 ≤ c' ∧ c' < u :=
    ⟨Int.emod_nonneg _ hu0, Int.emod_lt_of_pos _ hu⟩
  have hv_eq : v = lam * u + (N : ℤ) * w := by omega
  have hdet_g'' : g''.det = 1 := by
    dsimp only [g'', d']
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : u * (d - lam * c - q₀ * w) - c' * w =
        u * d - (lam * u + (N : ℤ) * w) * c + ((N : ℤ) * c - (q₀ * u + c')) * w := by ring
    rw [h1, hdivmod, ← hv_eq]
    linarith
  have hdvd_d'' : u ∣ (v * c' + (N : ℤ)) := by
    refine ⟨lam * c' + (N : ℤ) * d', ?_⟩
    have hdet1 : u * d' - w * c' = 1 := by
      rw [Matrix.det_fin_two] at hdet_g''
      simp only [g'', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one] at hdet_g''
      linarith
    rw [hv_eq]
    nlinarith
  have hd''_eq : d'' = lam * c' + (N : ℤ) * d' := by
    dsimp only [d'']
    have hmul : v * c' + (N : ℤ) = u * (lam * c' + (N : ℤ) * d') := by
      have hdet1 : u * d' - w * c' = 1 := by
        rw [Matrix.det_fin_two] at hdet_g''
        simp only [g'', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one] at hdet_g''
        linarith
      rw [hv_eq]
      nlinarith
    rw [hmul, Int.mul_ediv_cancel_left _ hu0]
  have hmat : Tinv * g'' = G_N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Tinv, g'', G_N, Matrix.mul_apply, Fin.sum_univ_two, hv_eq, hd''_eq]
  have hdet_GN : G_N.det = (N : ℤ) := by
    rw [← hmat, Matrix.det_mul, hdet_g'', mul_one]
    rw [Matrix.det_fin_two]
    simp [Tinv]
  have hfract : (c' : ℝ) / (u : ℝ) = Int.fract ((N : ℝ) * ((c : ℝ) / (u : ℝ))) := by
    have hur : (0 : ℝ) < (u : ℝ) := Int.cast_pos.mpr hu
    have hur0 : (u : ℝ) ≠ 0 := ne_of_gt hur
    have harg : (N : ℝ) * ((c : ℝ) / (u : ℝ)) = (q₀ : ℝ) + (c' : ℝ) / (u : ℝ) := by
      have hcast : ((q₀ * u + c' : ℤ) : ℝ) = (((N : ℤ) * c : ℤ) : ℝ) := by exact_mod_cast hdivmod
      push_cast at hcast
      field_simp
      linarith
    rw [harg, Int.fract_intCast_add]
    symm
    exact Int.fract_eq_self.mpr ⟨div_nonneg (by exact_mod_cast hc'_range.1) (le_of_lt hur),
      (div_lt_one hur).mpr (by exact_mod_cast hc'_range.2)⟩
  exact ⟨hdet_g'', hc'_range, hdvd_d'', hmat, hdet_GN, hfract⟩

/-- Continuous determinant-`N` matrix `𝒢_N(u, v, r')` from Proposition 4.3(4), eq. (4.9). -/
noncomputable def cG_N (N u v r' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u, u * r'; v, v * r' + N / u]

/-- Linear form `τ'(z) = h + r' k` for `z = (h, k) ∈ ℤ²`. -/
def tau' (r' : ℝ) (z : ℤ × ℤ) : ℝ :=
  (z.1 : ℝ) + r' * (z.2 : ℝ)

/-- **Proposition 4.3(4a):** `det 𝒢_N(u, v, r') = N` and `𝒢_N(u, v, r') z = (u τ'(z), v τ'(z) + N k / u)`. -/
theorem cG_N_det_and_apply (N u v r' : ℝ) (hu : u ≠ 0) (z : ℤ × ℤ) :
    (cG_N N u v r').det = N ∧
    (cG_N N u v r' *ᵥ ![(z.1 : ℝ), (z.2 : ℝ)]) 0 = u * tau' r' z ∧
    (cG_N N u v r' *ᵥ ![(z.1 : ℝ), (z.2 : ℝ)]) 1 = v * tau' r' z + N * (z.2 : ℝ) / u := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [cG_N, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · simp only [cG_N, tau', Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [cG_N, tau', Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **Proposition 4.3(4b) (Coordinate bounds in `Ω = [U, 16 U] × [V, 2 V]`):**
if `u ∈ [U, 16 U]`, `v ∈ [V, 2 V]`, `r' ∈ [0, 1]`, and `𝒢_N(u, v, r') z ∈ Ω`, then
`τ'(z) ∈ [1/16, 16]`, `|z₂| ≤ 544 U V / N`, and `|z₁| ≤ 16 + |z₂|`. -/
theorem cG_N_coord_bounds {N U V u v r' : ℝ} {z : ℤ × ℤ}
    (hN : 0 < N) (hU : 0 < U) (hV : 0 < V)
    (hu : U ≤ u ∧ u ≤ 16 * U) (hv : V ≤ v ∧ v ≤ 2 * V)
    (hr' : 0 ≤ r' ∧ r' ≤ 1)
    (huz : U ≤ u * tau' r' z ∧ u * tau' r' z ≤ 16 * U)
    (hvz : V ≤ v * tau' r' z + N * (z.2 : ℝ) / u ∧ v * tau' r' z + N * (z.2 : ℝ) / u ≤ 2 * V) :
    (1 / 16 ≤ tau' r' z ∧ tau' r' z ≤ 16) ∧
    |(z.2 : ℝ)| ≤ 544 * U * V / N ∧
    |(z.1 : ℝ)| ≤ 16 + |(z.2 : ℝ)| := by
  have hu_pos : 0 < u := lt_of_lt_of_le hU hu.1
  have htau_lo : 1 / 16 ≤ tau' r' z := by nlinarith
  have htau_hi : tau' r' z ≤ 16 := by nlinarith
  have hNk_abs : |N * (z.2 : ℝ) / u| ≤ 34 * V := by
    rw [abs_le]
    constructor <;> nlinarith
  have hk_abs : |(z.2 : ℝ)| ≤ 544 * U * V / N := by
    have h1 : |N * (z.2 : ℝ) / u| = N * |(z.2 : ℝ)| / u := by
      rw [abs_div, abs_mul, abs_of_pos hN, abs_of_pos hu_pos]
    rw [h1, div_le_iff₀ hu_pos] at hNk_abs
    rw [le_div_iff₀ hN]
    nlinarith
  have hh_abs : |(z.1 : ℝ)| ≤ 16 + |(z.2 : ℝ)| := by
    have htri : |(z.1 : ℝ)| ≤ |tau' r' z| + |r' * (z.2 : ℝ)| := by
      have : (z.1 : ℝ) = tau' r' z - r' * (z.2 : ℝ) := by unfold tau'; ring
      rw [this]
      exact abs_sub _ _
    have htau_abs : |tau' r' z| ≤ 16 := by
      rw [abs_of_nonneg (by linarith)]
      exact htau_hi
    have hrk : |r' * (z.2 : ℝ)| ≤ |(z.2 : ℝ)| := by
      rw [abs_mul, abs_of_nonneg hr'.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hr'.2
    linarith
  exact ⟨⟨htau_lo, htau_hi⟩, hk_abs, hh_abs⟩

/-- **Proposition 4.3(4c) (Exact box equivalence, eq. (4.11)):**
for `(u, v) = (U s, V t₀)` with `U, V, s, τ'(z) > 0`, `𝒢_N(U s, V t₀, r') z ∈ [U, 16 U] × [V, 2 V]`
holds iff `s ∈ [1/τ', 16/τ']` and `t₀ ∈ [1/τ' - Nk/(UV s τ'), 2/τ' - Nk/(UV s τ')]`. -/
theorem cG_N_box_iff {N U V s t₀ r' : ℝ} {z : ℤ × ℤ}
    (hU : 0 < U) (hV : 0 < V) (hs : 0 < s) (htau : 0 < tau' r' z) :
    ((U ≤ (U * s) * tau' r' z ∧ (U * s) * tau' r' z ≤ 16 * U) ∧
     (V ≤ (V * t₀) * tau' r' z + N * (z.2 : ℝ) / (U * s) ∧
      (V * t₀) * tau' r' z + N * (z.2 : ℝ) / (U * s) ≤ 2 * V)) ↔
    ((1 / tau' r' z ≤ s ∧ s ≤ 16 / tau' r' z) ∧
     (1 / tau' r' z - N * (z.2 : ℝ) / (U * V * s * tau' r' z) ≤ t₀ ∧
      t₀ ≤ 2 / tau' r' z - N * (z.2 : ℝ) / (U * V * s * tau' r' z))) := by
  have hUs : 0 < U * s := mul_pos hU hs
  have hUVs : 0 < U * V * s := mul_pos (mul_pos hU hV) hs
  have hVtau : 0 < V * tau' r' z := mul_pos hV htau
  constructor
  · rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [div_le_iff₀ htau]; nlinarith
    · rw [le_div_iff₀ htau]; nlinarith
    · have h1 : (1 / tau' r' z - N * (z.2 : ℝ) / (U * V * s * tau' r' z)) * (V * tau' r' z) =
          V - N * (z.2 : ℝ) / (U * s) := by field_simp
      nlinarith
    · have h2 : (2 / tau' r' z - N * (z.2 : ℝ) / (U * V * s * tau' r' z)) * (V * tau' r' z) =
          2 * V - N * (z.2 : ℝ) / (U * s) := by field_simp
      nlinarith
  · rintro ⟨⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [div_le_iff₀ htau] at hs1; nlinarith
    · rw [le_div_iff₀ htau] at hs2; nlinarith
    · have h1 : (1 / tau' r' z - N * (z.2 : ℝ) / (U * V * s * tau' r' z)) * (V * tau' r' z) =
          V - N * (z.2 : ℝ) / (U * s) := by field_simp
      nlinarith
    · have h2 : (2 / tau' r' z - N * (z.2 : ℝ) / (U * V * s * tau' r' z)) * (V * tau' r' z) =
          2 * V - N * (z.2 : ℝ) / (U * s) := by field_simp
      nlinarith

/-- **Proposition 4.3(4d) (Exact quotient derivative, eq. (4.12)):**
`∂_{r'}(τ'(w) / τ'(z)) = det(z, w) / τ'(z)²` whenever `τ'(z) ≠ 0`. -/
theorem hasDerivAt_tau'_ratio (z w : ℤ × ℤ) (r' : ℝ) (hz : tau' r' z ≠ 0) :
    HasDerivAt (fun r => tau' r w / tau' r z)
      (((det2 z w : ℤ) : ℝ) / (tau' r' z) ^ 2) r' := by
  have hw_deriv : HasDerivAt (fun r => tau' r w) (w.2 : ℝ) r' := by
    unfold tau'
    simpa using ((hasDerivAt_id r').mul_const (w.2 : ℝ)).const_add (w.1 : ℝ)
  have hz_deriv : HasDerivAt (fun r => tau' r z) (z.2 : ℝ) r' := by
    unfold tau'
    simpa using ((hasDerivAt_id r').mul_const (z.2 : ℝ)).const_add (z.1 : ℝ)
  have hdiv := hw_deriv.div hz_deriv hz
  convert hdiv using 1
  unfold tau' det2
  push_cast
  ring

/-- Numerical bounds in eq. (4.12): for unimodular complement `det(z, w) = 1`,
`1/256 ≤ 1/τ'(z)² ≤ 256` on `τ'(z) ∈ [1/16, 16]` and `1/τ'(z)² ≤ 1024` on `τ'(z) ≥ 1/32`. -/
theorem tau'_ratio_deriv_bounds (r' : ℝ) (z w : ℤ × ℤ) (hdet : det2 z w = 1) :
    (1 / 16 ≤ tau' r' z ∧ tau' r' z ≤ 16 →
      1 / 256 ≤ ((det2 z w : ℤ) : ℝ) / (tau' r' z) ^ 2 ∧
        ((det2 z w : ℤ) : ℝ) / (tau' r' z) ^ 2 ≤ 256) ∧
    (1 / 32 ≤ tau' r' z →
      ((det2 z w : ℤ) : ℝ) / (tau' r' z) ^ 2 ≤ 1024) := by
  rw [hdet]
  push_cast
  constructor
  · rintro ⟨hlo, hhi⟩
    have hsq_pos : 0 < (tau' r' z) ^ 2 := by nlinarith
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hsq_pos]; nlinarith
    · rw [div_le_iff₀ hsq_pos]; nlinarith
  · intro hlo
    have hsq_pos : 0 < (tau' r' z) ^ 2 := by nlinarith
    rw [div_le_iff₀ hsq_pos]; nlinarith

/-! ### Section 4: The `J₀` Shear Isomorphism (Start of Proposition 4.4) -/

/-- The unimodular shear `J₀ = !![1, 1; 0, 1] ∈ SL₂(ℤ)`. -/
def J0 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

/-- Action of `J₀` on `ℤ × ℤ`: `(z₁, z₂) ↦ (z₁ + z₂, z₂)`. -/
def J0_apply (z : ℤ × ℤ) : ℤ × ℤ := (z.1 + z.2, z.2)

/-- Inverse action of `J₀` on `ℤ × ℤ`: `(ẑ₁, ẑ₂) ↦ (ẑ₁ - ẑ₂, ẑ₂)`. -/
def J0_inv (z : ℤ × ℤ) : ℤ × ℤ := (z.1 - z.2, z.2)

/-- Lü–Wang–Wu's linear form `τ_r(ẑ) = ẑ₁ - 2 r ẑ₂`. -/
def tau_LWW (r : ℝ) (z : ℤ × ℤ) : ℝ := (z.1 : ℝ) - 2 * r * (z.2 : ℝ)

/-- **Exact `J₀` shear properties:**
`det J₀ = 1`, `J₀` fixes `(1, 0)`, is an involution-free bijection with inverse `J0_inv`,
preserves determinants and primitivity, maps `r' ∈ [0, 1)` to `r = (1 - r') / 2 ∈ (0, 1/2]`,
and satisfies `τ_r(J₀ z) = τ'(z)` identically for all `z ∈ ℤ²`. -/
theorem J0_shear_properties :
    J0.det = 1 ∧
    J0_apply (1, 0) = (1, 0) ∧
    (∀ z, J0_inv (J0_apply z) = z ∧ J0_apply (J0_inv z) = z) ∧
    (∀ z z', det2 (J0_apply z) (J0_apply z') = det2 z z') ∧
    (∀ z, Int.gcd (J0_apply z).1 (J0_apply z).2 = Int.gcd z.1 z.2) ∧
    (∀ r' : ℝ, 0 ≤ r' ∧ r' < 1 → 0 < (1 - r') / 2 ∧ (1 - r') / 2 ≤ 1 / 2) ∧
    (∀ (r' : ℝ) (z : ℤ × ℤ), tau_LWW ((1 - r') / 2) (J0_apply z) = tau' r' z) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]; simp [J0]
  · intro z; exact ⟨Prod.ext (by dsimp [J0_apply, J0_inv]; ring) rfl,
      Prod.ext (by dsimp [J0_apply, J0_inv]; ring) rfl⟩
  · intro z z'; dsimp [det2, J0_apply]; ring
  · intro z
    exact Int.gcd_add_self_left z.2 z.1
  · intro r' ⟨h0, h1⟩; constructor <;> linarith
  · intro r' z; dsimp [tau_LWW, tau', J0_apply]; push_cast; ring

/-- `J₀` induces a bijection on projective lines modulo `p` (preserves colinearity mod `p`
and nonvanishing mod `p`). -/
theorem J0_preserves_lines_mod (p : ℕ) (z w : ℤ × ℤ) :
    ((p : ℤ) ∣ det2 (J0_apply z) (J0_apply w) ↔ (p : ℤ) ∣ det2 z w) ∧
    (((p : ℤ) ∣ (J0_apply z).1 ∧ (p : ℤ) ∣ (J0_apply z).2) ↔
      ((p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2)) := by
  constructor
  · have h : det2 (J0_apply z) (J0_apply w) = det2 z w := by dsimp [det2, J0_apply]; ring
    rw [h]
  · dsimp only [J0_apply]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using dvd_sub h1 h2, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨dvd_add h1 h2, h2⟩

/-- Direct coordinate slope identity `z'₂/τ'(z') - z₂/τ'(z) = det(z, z') / (τ'(z) τ'(z'))`. -/
theorem slope_diff_eq_det_div (r' : ℝ) (z z' : ℤ × ℤ)
    (hz : tau' r' z ≠ 0) (hz' : tau' r' z' ≠ 0) :
    (z'.2 : ℝ) / tau' r' z' - (z.2 : ℝ) / tau' r' z =
      ((det2 z z' : ℤ) : ℝ) / (tau' r' z * tau' r' z') := by
  field_simp
  unfold tau' det2
  push_cast
  ring

#print axioms coprime_of_primitive_block
#print axioms projective_block_conservation
#print axioms projective_class_eq_zmod
#print axioms primitive_block_card_lt_bound
#print axioms primitive_block_card_le
#print axioms spectral_block_pairing_pow
#print axioms weighted_spectral_block_pairing_rpow
#print axioms physBlock_subset_enlargedBlock
#print axioms T_lam_bijection
#print axioms det_T_lam_scale
#print axioms operator_conjugacy_return_moment
#print axioms detN_completion_independent_of_lam
#print axioms cG_N_det_and_apply
#print axioms cG_N_coord_bounds
#print axioms cG_N_box_iff
#print axioms hasDerivAt_tau'_ratio
#print axioms tau'_ratio_deriv_bounds
#print axioms J0_shear_properties
#print axioms J0_preserves_lines_mod
#print axioms slope_diff_eq_det_div

end Goldbach.ReflectedBlockConjugacy
