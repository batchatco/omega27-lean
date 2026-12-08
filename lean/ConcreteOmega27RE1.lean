import ConcreteOmega27WalkEnvelopes

/-!
# Concrete Minor-Arc `(RE1)` Instantiation at `K = 26` (`Ω(N - p) = 27`, `A = 5.2`)

This module instantiates `RootToIntegral2R.conservative_minor_arc_RE1_omega27_concrete` on the
manuscript's concrete `K = 26` dyad family (`paper/main.tex` §§4.1–4.5, lines 476–817),
uniformly over all dyad indices `k ∈ omega27Dyads L`:

1. **Section 1 — Concrete Dyad Family, Coverage, Scales, and Block-Size Bounds:**
   - `omega27Dyads L := Finset.Icc 0 ⌊52 * L^(0.495 + (0.001 + 26/27000)) / log 2⌋`
     with `d₀ k = 2^k`, `U_of k = d₀ k * Y * M`, `V_of k = N₂`, `X = M * N₂`.
   - `omega27Dyads_card_le`: `#(omega27Dyads L) ≤ 80 * L^(0.495 + (0.001 + 26/27000))`.
   - `omega27Dyads_covers_D`: every shared band-prime product `D` has a unique `k ∈ omega27Dyads L`
     with `d₀ k ≤ D < 2 * d₀ k`.
   - `omega27Dyad_scales`: uniform positivity, `d₀ k ≤ exp(52 L^0.497)`, `U_of k * V_of k = d₀ k * X * Y`,
     `2 ≤ U_of k`, `x^(1/5)/2 ≤ U_of k`, and `N ≤ C_H * U_of k * V_of k`.
   - `omega27Dyad_block_size_rpow_le`: uniform `(1 + 2 * (16 * U_of k) * (2 * V_of k) / N)^(1/(2R)) ≤ 3`
     (pure constant `C_Δ = 3`).

2. **Section 2 — Uniform `b_norm_sq ≤ 3` (`C_M = 6`), `F_R ≥ 0`, and Uniform Root-to-Integral Package:**
   - `inner_mul_adjoint_pow_re_nonneg`: elementary PSD positivity `0 ≤ Re ⟨v, (T T*)^R v⟩`.
   - `concreteOmega27Dyad_F_R_walk_nonneg`: `0 ≤ D.F_R_walk R uv` for every `uv ∈ primRoots`.
   - `concreteOmega27Dyad_b_norm_sq_le_three`: uniform `b_norm_sq ≤ 3`, so `C_M = 3 + b_norm_sq ≤ 6`
     independently of the dyad `k`, `N`, `L`, `X`, `Y`.
   - `concreteOmega27Dyad_uniform_root_package`: supplies ALL SIX root-to-integral and local-moment
     hypotheses (`hroot_int`, `hM_int`, `hM_bd`, `hBonf_le`, `hbdry_le`, `hdisc_le`) of
     `RootToIntegral2R.conservative_minor_arc_RE1_omega27_concrete` uniformly across all
     `k ∈ omega27Dyads L` with `C_M = 6`, directly from `ConcreteOmega27Dyad` and
     `ConcreteOmega27WalkEnvelopes`.

3. **Section 3 — Concrete One-Edge Endpoint Estimates (`Proposition 4.5(2)` Instantiated):**
   - Concrete compatible prime-edge lists `concreteEdgeLists N L d₀`, weights `concreteEdgeWeight`,
     boxes `concreteEdgeTbox Y`, `concreteEdgeHbox N U V`, and direct/adjoint weighted failing-root
     sums `concreteOneEdgeDirectSum` and `concreteOneEdgeAdjointSum`.
   - `concreteGoodStateData_badSet_volume_le_amin`: sharp `a_min = 0.001 + 1/27000` exceptional-set
     measure bound matching `Proposition45OneEdge.proposition45_one_edge_omega27`.
   - `concreteGoodStateData_boundaryBudget_le`: concrete `GoodStateData.boundaryBudget ≤ exp(390 L^0.497)`.
   - `concreteOmega27_oneEdge_per_dyad_bound` & `concreteOmega27_oneEdge_dyad_sum_bound`:
     discharge ALL hypotheses of `Proposition45OneEdge.oneEdge_weighted_root_sum_bound` and
     `Proposition45OneEdge.proposition45_one_edge_omega27` uniformly over `omega27Dyads L`.

4. **Section 4 — Endpoint Norm Bound (`Proposition 4.1(3)`), Block Spectral Pairing, and Concrete `RE1`:**
   - `concreteEndpoint_norm_le`: proves `σ * ∑_{p} ∑_{P₁ ∈ [U, 16 U], g(p) ∣ P₁} ∑_{P₂ ∈ [V, 2 V]} ‖f P‖² ≤ 32 * d₀ * X * Y`
     (`C_f = 6`).
   - `mem_primRoots_of_box_prim`: every primitive integer point in `[U, 16 U] × [V, 2 V]` lies in `primRoots`,
     yielding `(eq:enlarge-roots)` from disjoint physical blocks `Ω ∩ C_λ`.
   - `concreteOmega27_minor_arc_RE1_instantiated`: direct instantiation of
     `RootToIntegral2R.conservative_minor_arc_RE1_omega27_concrete` on `omega27Dyads L`.
   - `concreteOmega27_block_operator_RE1`: full physical block-operator minor-arc dyad sum combining
     `ReflectedBlockConjugacy.weighted_spectral_block_pairing_rpow`, `primitive_block_card_le`,
     `Proposition45OneEdge.operator_split_and_adjoint`, and `concreteOmega27_minor_arc_RE1_instantiated`.
-/

namespace ConcreteOmega27RE1

open scoped BigOperators InnerProductSpace
open Finset Real MeasureTheory
open ConcreteOmega27AnalyticIngredients
open ConcreteOmega27Dyad
open ConcreteOmega27WalkEnvelopes
open Goldbach.ReturnMomentOperatorBounds hiding det2 distZ
open Goldbach.ReturnMomentHistory
open Goldbach.ReturnMomentHistory.SlotExpansion
open Goldbach.ReturnMomentHistory.HighRank
open Goldbach.ReturnMomentHistory.FirstExcess
open Goldbach.ReturnMomentHistory.LowRank
open Goldbach.ReturnMomentHistory.UnmodifiedEdge
open Goldbach.ReturnMomentHistory.Proposition44Discharged
open ReflectedOperatorWalkMoment
open RootFiberWalk
open RootCountAndLineEquidist
open RootToIntegral2R
open Proposition45OneEdge
open Lemma31AndCor32Concrete
open GoodStateAndLatticeBox
open Goldbach.ReflectedBlockConjugacy
open ConservativeMinorArcAssembly

noncomputable section

/-! ## Section 1: Concrete Dyad Family, Coverage, Scales, and Block-Size Bounds -/

section ConcreteDyadFamily

/-- Exact `K = 26` smallest and largest band exponents from `paper/main.tex` Table 1. -/
lemma omega27BandExp_ge_amin (i : Fin 26) :
    (0.001 : ℝ) + 1 / 27000 ≤ omega27BandExp i := by
  unfold omega27BandExp
  have hi : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.1 + 1 by omega)
  linarith

lemma omega27BandExp_le_amax (i : Fin 26) :
    omega27BandExp i ≤ (0.001 : ℝ) + 26 / 27000 := by
  unfold omega27BandExp
  have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ 26 := by exact_mod_cast (show i.1 + 1 ≤ 26 by omega)
  linarith

/-- Upper exponent `⌊52 * L^(η + a_max) / log 2⌋` for the concrete dyad family `d₀ = 2^k`. -/
def omega27DyadTop (L : ℝ) : ℤ :=
  ⌊(52 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000))) / Real.log 2⌋

/-- Concrete dyad index set `D_dyads = {0, 1, ..., omega27DyadTop L}` (`d₀(k) = 2^k`). -/
def omega27Dyads (L : ℝ) : Finset ℤ :=
  Finset.Icc 0 (omega27DyadTop L)

/-- Dyadic scale `d₀(k) = 2^k`. -/
def dyadD0 (k : ℤ) : ℝ := (2 : ℝ) ^ k

/-- Concrete box width `U(k) = d₀(k) * Y * M` (`paper/main.tex` line 478). -/
def dyadU (M Y : ℝ) (k : ℤ) : ℝ := dyadD0 k * Y * M

/-- Concrete box height `V(k) = N₂` (`paper/main.tex` line 478). -/
def dyadV (N₂ : ℝ) (_k : ℤ) : ℝ := N₂

lemma dyadD0_pos (k : ℤ) : 0 < dyadD0 k := by unfold dyadD0; exact zpow_pos (by norm_num) k

lemma dyadU_pos {M Y : ℝ} (hM : 0 < M) (hY : 0 < Y) (k : ℤ) : 0 < dyadU M Y k :=
  mul_pos (mul_pos (dyadD0_pos k) hY) hM

lemma dyadV_pos {N₂ : ℝ} (hN₂ : 0 < N₂) (k : ℤ) : 0 < dyadV N₂ k := hN₂

lemma omega27DyadTop_nonneg {L : ℝ} (hL : 1 ≤ L) : 0 ≤ omega27DyadTop L := by
  unfold omega27DyadTop
  exact Int.floor_nonneg.mpr (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
    (le_of_lt (Real.log_pos (by norm_num))))

/-- **Dyad-Count Bound (`C_d = 80`):**
for all `L ≥ 1`, `#(omega27Dyads L) ≤ 80 * L ^ (0.495 + (0.001 + 26 / 27000))`. -/
theorem omega27Dyads_card_le {L : ℝ} (hL : 1 ≤ L) :
    ((omega27Dyads L).card : ℝ) ≤ 80 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)) := by
  unfold omega27Dyads
  have htop_nn : 0 ≤ omega27DyadTop L := omega27DyadTop_nonneg hL
  have hcard : ((Finset.Icc (0 : ℤ) (omega27DyadTop L)).card : ℝ) = (omega27DyadTop L : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnn : 0 ≤ omega27DyadTop L + 1 - 0 := by omega
    have hcast : ((omega27DyadTop L + 1 - 0).toNat : ℤ) = omega27DyadTop L + 1 := by
      rw [Int.toNat_of_nonneg hnn]; ring
    have hcast_r : (((omega27DyadTop L + 1 - 0).toNat : ℕ) : ℝ) = ((omega27DyadTop L + 1 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, hcast]
    rw [hcast_r]; push_cast; ring
  rw [hcard]
  have hfl : (omega27DyadTop L : ℝ) ≤
      (52 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000))) / Real.log 2 :=
    Int.floor_le _
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1L : 1 ≤ L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)) := Real.one_le_rpow hL (by norm_num)
  have hdiv : (52 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000))) / Real.log 2 ≤
      79 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)) := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  linarith

/-- **Exact Dyadic Coverage of Every Shared Band-Prime Product `D`:**
for any `L ≥ 1` and any choice of `J = ⌊L^0.495⌋` primes in each band `omega27Band N L i`,
their product `D` satisfies `1 ≤ D ≤ exp(52 * L^(0.495 + a_max))` and therefore falls into a
unique dyad `[d₀ k, 2 * d₀ k)` with `k ∈ omega27Dyads L`. -/
theorem omega27Dyads_covers_D {N : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (q : Fin 26 → Fin (concreteJ L) → ℕ)
    (hq : ∀ i j, q i j ∈ omega27Band N L i) :
    let D : ℕ := ∏ i : Fin 26, ∏ j : Fin (concreteJ L), q i j
    ∃! k : ℤ, k ∈ omega27Dyads L ∧ dyadD0 k ≤ (D : ℝ) ∧ (D : ℝ) < 2 * dyadD0 k := by
  intro D
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hD_pos : 1 ≤ D := by
    dsimp only [D]
    exact Nat.succ_le_of_lt (Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ =>
      (mem_omega27Band_iff.mp (hq i j)).1.pos)))
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := by linarith
  have hD_le : (D : ℝ) ≤ Real.exp (52 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000))) := by
    dsimp only [D]; push_cast
    have hband : ∀ i : Fin 26,
        (∏ j : Fin (concreteJ L), (q i j : ℝ)) ≤
          Real.exp (2 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000))) := by
      intro i
      have hp_le : ∀ j : Fin (concreteJ L),
          (q i j : ℝ) ≤ Real.exp (2 * L ^ ((0.001 : ℝ) + 26 / 27000)) := by
        intro j
        exact (mem_omega27Band_iff.mp (hq i j)).2.2.2.trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL (omega27BandExp_le_amax i)) (by norm_num)))
      calc
        ∏ j : Fin (concreteJ L), (q i j : ℝ)
            ≤ ∏ _j : Fin (concreteJ L), Real.exp (2 * L ^ ((0.001 : ℝ) + 26 / 27000)) :=
              Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => hp_le j)
        _ = Real.exp ((concreteJ L : ℝ) * (2 * L ^ ((0.001 : ℝ) + 26 / 27000))) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        _ ≤ Real.exp (2 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000))) := by
              refine Real.exp_le_exp.mpr ?_
              have hJ : (concreteJ L : ℝ) ≤ L ^ (0.495 : ℝ) :=
                Nat.floor_le (Real.rpow_nonneg (le_of_lt hL0) _)
              calc
                (concreteJ L : ℝ) * (2 * L ^ ((0.001 : ℝ) + 26 / 27000))
                    ≤ L ^ (0.495 : ℝ) * (2 * L ^ ((0.001 : ℝ) + 26 / 27000)) :=
                      mul_le_mul_of_nonneg_right hJ (by positivity)
                _ = 2 * (L ^ (0.495 : ℝ) * L ^ ((0.001 : ℝ) + 26 / 27000)) := by ring
                _ = 2 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)) := by rw [← Real.rpow_add hL0]
    calc
      ∏ i : Fin 26, ∏ j : Fin (concreteJ L), (q i j : ℝ)
          ≤ ∏ _i : Fin 26, Real.exp (2 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000))) :=
            Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
              (fun i _ => hband i)
      _ = Real.exp (52 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            congr 1; norm_num; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let k0 : ℤ := ⌊Real.log (D : ℝ) / Real.log 2⌋
  have hk0_nn : 0 ≤ k0 := Int.floor_nonneg.mpr (div_nonneg (Real.log_nonneg hD_ge1) (le_of_lt hlog2_pos))
  have hk0_top : k0 ≤ omega27DyadTop L := by
    unfold omega27DyadTop
    refine Int.floor_mono (div_le_div_of_nonneg_right ?_ (le_of_lt hlog2_pos))
    calc
      Real.log (D : ℝ) ≤ Real.log (Real.exp (52 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)))) :=
        Real.log_le_log hD_pos_r hD_le
      _ = 52 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)) := Real.log_exp _
  have hpow_eq : ∀ k : ℤ, dyadD0 k = Real.exp ((k : ℝ) * Real.log 2) := by
    intro k
    unfold dyadD0
    rw [← Real.rpow_intCast (2 : ℝ) k, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hk0_lo : dyadD0 k0 ≤ (D : ℝ) := by
    rw [hpow_eq, ← Real.exp_log hD_pos_r]
    refine Real.exp_le_exp.mpr ?_
    exact (le_div_iff₀ hlog2_pos).mp (Int.floor_le _)
  have hk0_hi : (D : ℝ) < 2 * dyadD0 k0 := by
    have h2 : 2 * dyadD0 k0 = Real.exp (((k0 : ℝ) + 1) * Real.log 2) := by
      rw [hpow_eq, add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h2, ← Real.exp_log hD_pos_r]
    refine Real.exp_lt_exp.mpr ?_
    exact (div_lt_iff₀ hlog2_pos).mp (Int.lt_floor_add_one _)
  refine ⟨k0, ⟨Finset.mem_Icc.mpr ⟨hk0_nn, hk0_top⟩, hk0_lo, hk0_hi⟩, ?_⟩
  intro k ⟨_, hk_lo, hk_hi⟩
  have hlt1 : (k : ℝ) < (k0 : ℝ) + 1 := by
    have h1 : Real.exp ((k : ℝ) * Real.log 2) < Real.exp (((k0 : ℝ) + 1) * Real.log 2) := by
      have h2 : 2 * dyadD0 k0 = Real.exp (((k0 : ℝ) + 1) * Real.log 2) := by
        rw [hpow_eq, add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [← hpow_eq, ← h2]; exact lt_of_le_of_lt hk_lo hk0_hi
    exact lt_of_mul_lt_mul_right (Real.exp_lt_exp.mp h1) (le_of_lt hlog2_pos)
  have hlt2 : (k0 : ℝ) < (k : ℝ) + 1 := by
    have h1 : Real.exp ((k0 : ℝ) * Real.log 2) < Real.exp (((k : ℝ) + 1) * Real.log 2) := by
      have h2 : 2 * dyadD0 k = Real.exp (((k : ℝ) + 1) * Real.log 2) := by
        rw [hpow_eq, add_mul, one_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [← hpow_eq, ← h2]; exact lt_of_le_of_lt hk0_lo hk_hi
    exact lt_of_mul_lt_mul_right (Real.exp_lt_exp.mp h1) (le_of_lt hlog2_pos)
  have h1z : k < k0 + 1 := by exact_mod_cast hlt1
  have h2z : k0 < k + 1 := by exact_mod_cast hlt2
  omega

/-- **Uniform Scale Properties Across `omega27Dyads L`:**
for every `k ∈ omega27Dyads L`, `d₀ k ∈ [1, exp(52 L^0.497)]`, `U k * V k = d₀ k * X * Y`,
`U k ≥ max(2, x^(1/5)/2)`, `V k ≥ max(2, x^(1/5)/2)`, and `N ≤ C_H * U k * V k`. -/
lemma omega27Dyad_scales {N : ℕ} {M N₂ Y x L C_H : ℝ}
    (hL : 1 ≤ L) (hY1 : 1 ≤ Y)
    (hM2 : 2 ≤ M) (hN₂2 : 2 ≤ N₂)
    (hMx : x ^ ((1 : ℝ) / 5) / 2 ≤ M) (hN₂x : x ^ ((1 : ℝ) / 5) / 2 ≤ N₂)
    (hN_bd : (N : ℝ) ≤ C_H * (M * N₂)) (hCH : 0 < C_H)
    {k : ℤ} (hk : k ∈ omega27Dyads L) :
    1 ≤ dyadD0 k ∧
    0 < dyadD0 k ∧
    dyadD0 k ≤ Real.exp (52 * L ^ (0.497 : ℝ)) ∧
    0 < dyadU M Y k ∧
    0 < dyadV N₂ k ∧
    dyadU M Y k * dyadV N₂ k = dyadD0 k * (M * N₂) * Y ∧
    2 ≤ dyadU M Y k ∧
    2 ≤ dyadV N₂ k ∧
    x ^ ((1 : ℝ) / 5) / 2 ≤ dyadU M Y k ∧
    x ^ ((1 : ℝ) / 5) / 2 ≤ dyadV N₂ k ∧
    (N : ℝ) ≤ C_H * dyadU M Y k * dyadV N₂ k := by
  rcases Finset.mem_Icc.mp hk with ⟨hk0, hk_top⟩
  have hd0_ge1 : 1 ≤ dyadD0 k := by
    unfold dyadD0
    have h1 : (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by norm_num
    rw [h1]; exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk0
  have hd0_pos : 0 < dyadD0 k := by linarith
  have hd0_le : dyadD0 k ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
    unfold dyadD0
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [← Real.rpow_intCast (2 : ℝ) k, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [hpow]
    refine Real.exp_le_exp.mpr ?_
    have hk_r : (k : ℝ) ≤ (omega27DyadTop L : ℝ) := by exact_mod_cast hk_top
    have htop_le : (omega27DyadTop L : ℝ) ≤
        (52 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000))) / Real.log 2 := Int.floor_le _
    have hmul : (k : ℝ) * Real.log 2 ≤ 52 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)) :=
      (le_div_iff₀ hlog2_pos).mp (hk_r.trans htop_le)
    have hexp_le : L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)) ≤ L ^ (0.497 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    linarith
  have hd0Y_ge1 : 1 ≤ dyadD0 k * Y := by nlinarith
  have hU_geM : M ≤ dyadU M Y k := by unfold dyadU; nlinarith
  have hU_pos : 0 < dyadU M Y k := by linarith
  have hV_pos : 0 < dyadV N₂ k := by unfold dyadV; linarith
  have hUV : dyadU M Y k * dyadV N₂ k = dyadD0 k * (M * N₂) * Y := by unfold dyadU dyadV; ring
  have hN_UV : (N : ℝ) ≤ C_H * dyadU M Y k * dyadV N₂ k := by
    have hMN_nn : 0 ≤ M * N₂ := by positivity
    calc
      (N : ℝ) ≤ C_H * (M * N₂) := hN_bd
      _ ≤ C_H * (dyadD0 k * (M * N₂) * Y) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hCH)
            have h2 : dyadD0 k * (M * N₂) * Y = (dyadD0 k * Y) * (M * N₂) := by ring
            rw [h2]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hd0Y_ge1 hMN_nn
      _ = C_H * dyadU M Y k * dyadV N₂ k := by unfold dyadU dyadV; ring
  exact ⟨hd0_ge1, hd0_pos, hd0_le, hU_pos, hV_pos, hUV, by linarith, hN₂2,
    le_trans hMx hU_geM, hN₂x, hN_UV⟩

/-- **Uniform Block-Size `1/(2R)`-Root Bound (`C_Δ = 3`):**
uniformly across every dyad `k ∈ omega27Dyads L`, both the sharpened `1 + 2 Δ_blk` bound
from `ReflectedBlockConjugacy.primitive_block_card_le` and the manuscript's `13 Δ_blk` bound
have `(2R)`-th root at most `3` for all sufficiently large `L`. -/
theorem omega27Dyad_block_size_rpow_le (C_X : ℝ) (hCX : 1 ≤ C_X) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N : ℕ} {M N₂ Y L : ℝ},
        1 ≤ N → L₀ ≤ L → 1 ≤ Y → Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)) →
        0 < M → 0 < N₂ → M * N₂ ≤ C_X * (N : ℝ) →
        ∀ k ∈ omega27Dyads L,
          (1 + 2 * ((16 * dyadU M Y k) * (2 * dyadV N₂ k) / (N : ℝ))) ^
              ((1 : ℝ) / (2 * (concreteR L : ℝ))) ≤ 3 ∧
          (13 * (32 * dyadD0 k * Y * (M * N₂) / (N : ℝ))) ^
              ((1 : ℝ) / (2 * (concreteR L : ℝ))) ≤ 3 := by
  -- Need `416 * C_X ≤ exp(L^0.497)` and `105 * L^0.497 ≤ L^0.498`.
  let L1 : ℝ := (416 * C_X) ^ (3 : ℕ)
  obtain ⟨L2, hL2_2, hL2⟩ :=
    exists_const_mul_rpow_le_rpow 105 0.497 0.498 (by norm_num) (by norm_num)
  let L₀ : ℝ := max L1 L2
  refine ⟨L₀, le_trans hL2_2 (le_max_right _ _), ?_⟩
  intro N M N₂ Y L hN hL hY1 hY_hi hM hN₂ hX_le k hk
  have hL1 : L1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2' : L2 ≤ L := le_trans (le_max_right _ _) hL
  have hL_ge2 : 2 ≤ L := le_trans hL2_2 hL2'
  have hL_ge1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h416_le : 416 * C_X ≤ L ^ (0.497 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hL1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    dsimp only [L1] at hpow
    rw [← Real.rpow_natCast (416 * C_X) 3, ← Real.rpow_mul (by positivity)] at hpow
    have h3 : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
    rw [h3, Real.rpow_one] at hpow
    exact hpow.trans (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num))
  have h416_exp : 416 * C_X ≤ Real.exp (L ^ (0.497 : ℝ)) :=
    h416_le.trans (by linarith [Real.add_one_le_exp (L ^ (0.497 : ℝ))])
  have hd0_pos : 0 < dyadD0 k := by
    unfold dyadD0; exact zpow_pos (by norm_num) k
  have hd0_ge1 : 1 ≤ dyadD0 k := by
    unfold dyadD0
    have h1 : (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by norm_num
    rw [h1]; exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Icc.mp hk).1
  have hd0_le : dyadD0 k ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
    unfold dyadD0
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [← Real.rpow_intCast (2 : ℝ) k, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [hpow]
    refine Real.exp_le_exp.mpr ?_
    have hk_r : (k : ℝ) ≤ (omega27DyadTop L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have htop_le : (omega27DyadTop L : ℝ) ≤
        (52 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000))) / Real.log 2 := Int.floor_le _
    have hmul : (k : ℝ) * Real.log 2 ≤ 52 * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)) :=
      (le_div_iff₀ hlog2_pos).mp (hk_r.trans htop_le)
    have hexp_le : L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)) ≤ L ^ (0.497 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
    linarith
  have hL002_le : L ^ (0.002 : ℝ) ≤ L ^ (0.497 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
  have hY_le : Y ≤ Real.exp (52 * L ^ (0.497 : ℝ)) :=
    hY_hi.trans (Real.exp_le_exp.mpr (by linarith))
  have hMN_div : (M * N₂) / (N : ℝ) ≤ C_X := (div_le_iff₀ hN_pos).mpr hX_le
  have hB_exp : ∀ B : ℝ, 0 ≤ B → B ≤ Real.exp (105 * L ^ (0.497 : ℝ)) →
      B ^ ((1 : ℝ) / (2 * (concreteR L : ℝ))) ≤ 3 := by
    intro B hB_nn hB_le
    have hR_ge : L ^ (0.498 : ℝ) ≤ 2 * (concreteR L : ℝ) := by
      have hceil : L ^ (0.498 : ℝ) / 2 ≤ (concreteR L : ℝ) := Nat.le_ceil _
      linarith
    have h2R_pos : 0 < 2 * (concreteR L : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hL0 _) hR_ge
    calc
      B ^ ((1 : ℝ) / (2 * (concreteR L : ℝ)))
          ≤ (Real.exp (105 * L ^ (0.497 : ℝ))) ^ ((1 : ℝ) / (2 * (concreteR L : ℝ))) :=
            Real.rpow_le_rpow hB_nn hB_le (by positivity)
      _ = Real.exp ((105 * L ^ (0.497 : ℝ)) / (2 * (concreteR L : ℝ))) := by
            rw [← Real.exp_mul]; congr 1; ring
      _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ?_
            rw [div_le_one h2R_pos]
            exact (hL2 L hL2').trans hR_ge
      _ ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans_le (by norm_num))
  have hprod_le : (416 * C_X) * (dyadD0 k * Y) ≤ Real.exp (105 * L ^ (0.497 : ℝ)) := by
    calc
      (416 * C_X) * (dyadD0 k * Y)
          ≤ Real.exp (L ^ (0.497 : ℝ)) * (Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ))) :=
            mul_le_mul h416_exp (mul_le_mul hd0_le hY_le (by linarith) (le_of_lt (Real.exp_pos _)))
              (by positivity) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (105 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hUV : dyadU M Y k * dyadV N₂ k = dyadD0 k * (M * N₂) * Y := by unfold dyadU dyadV; ring
  have hU_nn : 0 ≤ dyadU M Y k := le_of_lt (dyadU_pos hM (by linarith) k)
  have hV_nn : 0 ≤ dyadV N₂ k := le_of_lt (dyadV_pos hN₂ k)
  constructor
  · apply hB_exp _ (by positivity)
    have h1 : 1 + 2 * ((16 * dyadU M Y k) * (2 * dyadV N₂ k) / (N : ℝ)) =
        1 + 64 * (dyadD0 k * Y) * ((M * N₂) / (N : ℝ)) := by
      have : (16 * dyadU M Y k) * (2 * dyadV N₂ k) = 32 * (dyadU M Y k * dyadV N₂ k) := by ring
      rw [this, hUV]; ring
    rw [h1]
    have h2 : 1 + 64 * (dyadD0 k * Y) * ((M * N₂) / (N : ℝ)) ≤ (416 * C_X) * (dyadD0 k * Y) := by
      have h64 : 64 * (dyadD0 k * Y) * ((M * N₂) / (N : ℝ)) ≤ 64 * (dyadD0 k * Y) * C_X :=
        mul_le_mul_of_nonneg_left hMN_div (by positivity)
      have h1d : (1 : ℝ) ≤ dyadD0 k * Y := by nlinarith
      nlinarith
    exact h2.trans hprod_le
  · apply hB_exp _ (by positivity)
    have h1 : 13 * (32 * dyadD0 k * Y * (M * N₂) / (N : ℝ)) =
        416 * (dyadD0 k * Y) * ((M * N₂) / (N : ℝ)) := by ring
    rw [h1]
    have h2 : 416 * (dyadD0 k * Y) * ((M * N₂) / (N : ℝ)) ≤ (416 * C_X) * (dyadD0 k * Y) := by
      have := mul_le_mul_of_nonneg_left hMN_div (show 0 ≤ 416 * (dyadD0 k * Y) by positivity)
      linarith
    exact h2.trans hprod_le

end ConcreteDyadFamily

/-! ## Section 2: Uniform `b_norm_sq ≤ 3` (`C_M = 6`), `F_R ≥ 0`, and Uniform Root-to-Integral Package -/

section UniformRootPackage

/-- Helper: exact sum of normalized band reciprocals over `piFinset` equals `1`. -/
private lemma sum_piFinset_band_inv_eq_one {N : ℕ} {L : ℝ} (m : ℕ)
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) :
    ∑ f ∈ Fintype.piFinset (fun i : Fin 26 => Fintype.piFinset (fun _ : Fin m => omega27Band N L i)),
      ∏ i : Fin 26, ∏ j : Fin m, (omega27BandMass N L i * (f i j : ℝ))⁻¹ = 1 := by
  rw [← Finset.prod_univ_sum (t := fun i : Fin 26 => Fintype.piFinset (fun _ : Fin m => omega27Band N L i))
    (f := fun i g => ∏ j : Fin m, (omega27BandMass N L i * (g j : ℝ))⁻¹)]
  refine Finset.prod_eq_one (fun i _ => ?_)
  rw [← Finset.prod_univ_sum (t := fun _ : Fin m => omega27Band N L i)
    (f := fun _ q => (omega27BandMass N L i * (q : ℝ))⁻¹)]
  refine Finset.prod_eq_one (fun _ _ => ?_)
  have h1 : (∑ q ∈ omega27Band N L i, (omega27BandMass N L i * (q : ℝ))⁻¹) =
      (omega27BandMass N L i)⁻¹ * ∑ q ∈ omega27Band N L i, (q : ℝ)⁻¹ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun q _ => by rw [mul_inv])
  rw [h1]; change (omega27BandMass N L i)⁻¹ * omega27BandMass N L i = 1
  exact inv_mul_cancel₀ (ne_of_gt (hV_pos i))

/-- Elementary PSD positivity: for any linear operator `T` on a finite-dimensional complex
Euclidean space and any `R : ℕ`, `0 ≤ Re ⟪v, ((T ∘ₗ T*)^R) v⟫`. -/
lemma inner_mul_adjoint_pow_re_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (T : EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S)
    (v : EuclideanSpace ℂ S) (R : ℕ) :
    0 ≤ (⟪v, ((T ∘ₗ LinearMap.adjoint T) ^ R) v⟫_ℂ).re := by
  let H : EuclideanSpace ℂ S →ₗ[ℂ] EuclideanSpace ℂ S := T ∘ₗ LinearMap.adjoint T
  have hH_symm : ∀ x y : EuclideanSpace ℂ S, ⟪x, H y⟫_ℂ = ⟪H x, y⟫_ℂ := by
    intro x y
    change ⟪x, T (LinearMap.adjoint T y)⟫_ℂ = ⟪T (LinearMap.adjoint T x), y⟫_ℂ
    rw [← LinearMap.adjoint_inner_left T, LinearMap.adjoint_inner_right T]
  have hH_pow_symm : ∀ (m : ℕ) (x y : EuclideanSpace ℂ S), ⟪x, (H ^ m) y⟫_ℂ = ⟪(H ^ m) x, y⟫_ℂ := by
    intro m
    induction m with
    | zero => intro x y; simp
    | succ m ih =>
      intro x y
      have h1 : (H ^ (m + 1)) y = H ((H ^ m) y) := by rw [pow_succ']; rfl
      have h2 : (H ^ (m + 1)) x = (H ^ m) (H x) := by rw [pow_succ]; rfl
      rw [h1, hH_symm, ih, ← h2]
  rcases Nat.even_or_odd' R with ⟨m, rfl | rfl⟩
  · have h2m : (H ^ (2 * m)) v = (H ^ m) ((H ^ m) v) := by
      have : H ^ (2 * m) = H ^ m * H ^ m := by rw [← pow_add, two_mul]
      rw [this]; rfl
    change 0 ≤ (⟪v, (H ^ (2 * m)) v⟫_ℂ).re
    rw [h2m, hH_pow_symm m]
    have hsq : ⟪(H ^ m) v, (H ^ m) v⟫_ℂ = ((‖(H ^ m) v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hsq, Complex.ofReal_re]
    exact sq_nonneg _
  · have h2m1 : (H ^ (2 * m + 1)) v = (H ^ m) (T (LinearMap.adjoint T ((H ^ m) v))) := by
      have h1 : H ^ (2 * m + 1) = H ^ m * H * H ^ m := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      rw [h1]; rfl
    change 0 ≤ (⟪v, (H ^ (2 * m + 1)) v⟫_ℂ).re
    rw [h2m1, hH_pow_symm m, ← LinearMap.adjoint_inner_left T]
    have hsq : ⟪(LinearMap.adjoint T) ((H ^ m) v), (LinearMap.adjoint T) ((H ^ m) v)⟫_ℂ =
        ((‖(LinearMap.adjoint T) ((H ^ m) v)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hsq, Complex.ofReal_re]
    exact sq_nonneg _

/-- For every `R ≥ 1` and every primitive root `uv ∈ primRoots`, `0 ≤ D.F_R_walk R uv`
(via `ReflectedOperatorWalkMoment.operator_FR_eq_walk_sum` and PSD positivity of `(A A*)^R`). -/
theorem concreteOmega27Dyad_F_R_walk_nonneg {K J : ℕ} (D : DyadOperatorData K J)
    {R : ℕ} (hR : 1 ≤ R) {uv : ℕ × ℕ}
    (huv : uv ∈ cor32RootSet D.U D.V (D.N : ℤ) 1 (fun _ => (1, 0))
      (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)) :
    0 ≤ D.F_R_walk R uv := by
  have hFR := D.operator_FR_eq_walk_sum hR huv
  let huc := (Finset.mem_filter.mp huv).2.2.2
  let hu : 1 ≤ uv.1 := Classical.choose huc
  let hcop : Nat.Coprime uv.1 uv.2 := Classical.choose (Classical.choose_spec huc)
  let p3 : ℝ × ℝ × ℝ := ((uv.1 : ℝ) / D.U, (uv.2 : ℝ) / D.V, (detH_c (D.N : ℤ) hu hcop : ℝ) / (uv.1 : ℝ))
  let ℓ_P : D.LineTuple := fun p : D.PrimeElt => rowLineOf p.1 uv.1 (detH_c (D.N : ℤ) hu hcop)
  have hre : D.F_R_walk R uv =
      (D.σ : ℝ) * (⟪rootVector D.rootFiber,
        (((D.A_op p3 ℓ_P).toEuclideanLin ∘ₗ (D.A_op p3 ℓ_P).toEuclideanLin.adjoint) ^ R)
          (rootVector D.rootFiber)⟫_ℂ).re := by
    have h1 := congrArg Complex.re hFR
    unfold DyadOperatorData.F_R_walk
    simpa [p3, ℓ_P, hu, hcop, huc, Complex.ofReal_re, Complex.mul_re] using h1.symm
  rw [hre]
  exact mul_nonneg (le_of_lt D.σ_pos) (inner_mul_adjoint_pow_re_nonneg _ _ R)

/-- **Uniform Root-Fiber Norm Bound (`b_norm_sq ≤ 3`, hence `C_M = 3 + b_norm_sq ≤ 6`):**
uniformly over all dyads `(U, V, d₀, Y)` and all sufficiently large `L`, the initial-vector
squared norm `b_norm_sq` of `concreteOmega27Dyad` is at most `3`. -/
theorem concreteOmega27Dyad_b_norm_sq_le_three (C_N : ℝ) (hCN : 1 ≤ C_N) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {U V d₀ Y L : ℝ}
        (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀) (hY : 0 < Y)
        (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
        (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i),
        L₀ ≤ L → Real.log (N : ℝ) ≤ C_N * L →
        let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
        let R := concreteR L
        let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
        let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
        (∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p) ≤ 3 := by
  obtain ⟨L_mert, hLm_2, hMert⟩ := omega27Band_mertens_threshold C_N hCN
  -- Need `416 * L^0.993 ≤ exp(L^0.001)` (since `52 * (J+1) * (2R+1) ≤ 52 * (2 L^0.495) * (4 L^0.498) = 416 L^0.993`).
  obtain ⟨L_exp, _, hLexp⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le 416 0.993 1 0.001 0 (by norm_num) (by norm_num) (by norm_num)
  let L₀ : ℝ := max L_mert L_exp
  refine ⟨L₀, le_trans hLm_2 (le_max_left _ _), ?_⟩
  intro N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos hL hlogN
  dsimp only
  have hL_mert : L_mert ≤ L := le_trans (le_max_left _ _) hL
  have hL_exp : L_exp ≤ L := le_trans (le_max_right _ _) hL
  have hL_ge2 : 2 ≤ L := le_trans hLm_2 hL_mert
  have hL_ge1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨_, hp_ge, _, _⟩ := hMert hN hL_mert hlogN
  let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
  let R := concreteR L
  let J := concreteJ L
  let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
  let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
  have hR_ge1 : 1 ≤ R :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos hL0 _) (by norm_num)))
  have h2R1_le : (2 * (R : ℝ) + 1) ≤ 4 * L ^ (0.498 : ℝ) := by
    have h1L : 1 ≤ L ^ (0.498 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    have hceil_lt := Nat.ceil_lt_add_one
      (div_nonneg (Real.rpow_nonneg (le_of_lt hL0) (0.498 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2))
    change 2 * (Nat.ceil (L ^ (0.498 : ℝ) / 2) : ℝ) + 1 ≤ 4 * L ^ (0.498 : ℝ)
    linarith
  have hJ1_le : ((J + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ) := by
    have h1L : 1 ≤ L ^ (0.495 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    change ((Nat.floor (L ^ (0.495 : ℝ)) + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ)
    push_cast; linarith [Nat.floor_le (Real.rpow_nonneg (le_of_lt hL0) (0.495 : ℝ))]
  have h416_le : 416 * L ^ (0.993 : ℝ) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
    have h1 := hLexp L hL_exp; rw [Real.rpow_zero] at h1
    calc
      416 * L ^ (0.993 : ℝ)
          = (416 * L ^ (0.993 : ℝ) * Real.exp (-1 * L ^ (0.001 : ℝ))) * Real.exp (L ^ (0.001 : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ 1 * Real.exp (L ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (L ^ (0.001 : ℝ)) := one_mul _
  have hprod_JR : 52 * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
    have h1 : 52 * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1) ≤ 52 * (2 * L ^ (0.495 : ℝ)) * (4 * L ^ (0.498 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hJ1_le (by norm_num)) h2R1_le (by positivity) (by positivity)
    have h2 : 52 * (2 * L ^ (0.495 : ℝ)) * (4 * L ^ (0.498 : ℝ)) = 416 * L ^ (0.993 : ℝ) := by
      have hp : L ^ (0.495 : ℝ) * L ^ (0.498 : ℝ) = L ^ (0.993 : ℝ) := by
        rw [← Real.rpow_add hL0]; norm_num
      linarith
    linarith
  let δ : ℝ := (2 * (R : ℝ) + 1) / Real.exp (L ^ (0.001 : ℝ))
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [div_le_iff₀ (Real.exp_pos _)]
    have hJ1_ge : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos J
    nlinarith
  have hsum_eta : ∑ j : Fin (2 * R + 1), D.eta' R j ≤ 2 * (R : ℝ) + 1 := by
    calc
      ∑ j : Fin (2 * R + 1), D.eta' R j ≤ ∑ _j : Fin (2 * R + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => by
          unfold DyadOperatorData.eta'; linarith [Real.rpow_nonneg (le_of_lt D.hρ0) (vertexMult R j)])
      _ = 2 * (R : ℝ) + 1 := by simp
  -- Step 1: pointwise bound `ν p ≤ (1 - δ)⁻¹ * (V_band i * p.1)⁻¹` for `p.1 ∈ omega27Band N L i`.
  have hν_le : ∀ (i : Fin 26) (p : D.PrimeElt), p.1 ∈ omega27Band N L i →
      0 ≤ ν p ∧ ν p ≤ (1 - δ)⁻¹ * (omega27BandMass N L i * (p.1 : ℝ))⁻¹ := by
    intro i p hpi
    have hVp : D.V_primeUnit p = omega27BandMass N L i := by
      change D.V_band (D.bandOf p) = omega27BandMass N L i
      have hbi : D.bandOf p = i := by
        by_contra hne
        have hp_b : p.1 ∈ D.P_band (D.bandOf p) := D.mem_bandOf p
        exact Finset.disjoint_left.mp (hP_disj hne) hp_b hpi
      rw [hbi]; rfl
    have hp_ge_exp : Real.exp (L ^ (0.001 : ℝ)) ≤ (p.1 : ℝ) := hp_ge i p.1 hpi
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hp_ge_exp
    have hp1_pos : (0 : ℝ) < (p.1 : ℝ) + 1 := by linarith
    have hbp_ge : ((p.1 : ℝ) + 1) * bp' p ≥ (p.1 : ℝ) * (1 - δ) := by
      have h1 : ((p.1 : ℝ) + 1) * bp' p = (p.1 : ℝ) + 1 - ∑ j : Fin (2 * R + 1), D.eta' R j := by
        dsimp only [bp']; field_simp [ne_of_gt hp1_pos]
      rw [h1]
      have h2 : (p.1 : ℝ) * δ ≥ 2 * (R : ℝ) + 1 := by
        dsimp only [δ]
        rw [mul_div_assoc', ge_iff_le, le_div_iff₀ (Real.exp_pos _), mul_comm (2 * (R : ℝ) + 1)]
        exact mul_le_mul_of_nonneg_right hp_ge_exp (by positivity)
      linarith
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hden_ge : omega27BandMass N L i * (p.1 : ℝ) * (1 - δ) ≤
        (D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p := by
      rw [hVp, mul_assoc (omega27BandMass N L i), mul_assoc (omega27BandMass N L i)]
      exact mul_le_mul_of_nonneg_left hbp_ge (le_of_lt (hV_pos i))
    have hden_pos : 0 < omega27BandMass N L i * (p.1 : ℝ) * (1 - δ) := by
      exact mul_pos (mul_pos (hV_pos i) hp_pos) h1δ_pos
    have hinv := inv_anti₀ hden_pos hden_ge
    refine ⟨le_of_lt (inv_pos.mpr (lt_of_lt_of_le hden_pos hden_ge)), ?_⟩
    calc
      ν p = ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹ := rfl
      _ ≤ (omega27BandMass N L i * (p.1 : ℝ) * (1 - δ))⁻¹ := hinv
      _ = (1 - δ)⁻¹ * (omega27BandMass N L i * (p.1 : ℝ))⁻¹ := by rw [mul_inv]; ring
  -- Step 2: rewrite `∏ p ∈ stateList D s, ν p` as double product over `(i, j)`.
  have hprod_state : ∀ s ∈ D.rootFiber,
      ∏ p ∈ stateList D s, ν p ≤
        (1 - δ)⁻¹ ^ (26 * (J + 1)) *
          ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * ((s.2.1 i j).1 : ℝ))⁻¹ := by
    intro s _
    -- Bijection `(i, j) ↦ ⟨(s.2.1 i j).1, _⟩` onto `stateList D s`!
    let f_emb : Fin 26 × Fin (J + 1) → D.PrimeElt := fun ij =>
      ⟨(s.2.1 ij.1 ij.2).1, Finset.mem_biUnion.mpr ⟨ij.1, Finset.mem_univ _, (s.2.1 ij.1 ij.2).2⟩⟩
    have hf_bij : ∏ p ∈ stateList D s, ν p = ∏ ij : Fin 26 × Fin (J + 1), ν (f_emb ij) := by
      symm
      refine Finset.prod_bij (fun ij _ => f_emb ij) ?_ ?_ ?_ ?_
      · intro ij _
        simp only [stateList, Finset.mem_filter, Finset.mem_univ, true_and, f_emb,
          DyadOperatorData.primesOf, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨ij.1, ij.2, rfl⟩
      · intro ij₁ _ ij₂ _ h
        have hval : (s.2.1 ij₁.1 ij₁.2).1 = (s.2.1 ij₂.1 ij₂.2).1 := congrArg Subtype.val h
        have hi : ij₁.1 = ij₂.1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj hne) (s.2.1 ij₁.1 ij₁.2).2 (hval ▸ (s.2.1 ij₂.1 ij₂.2).2)
        cases ij₁ with | mk i₁ j₁ =>
        cases ij₂ with | mk i₂ j₂ =>
        dsimp only at hi hval
        subst hi
        have hj : j₁ = j₂ := s.2.2 i₁ (Subtype.ext hval)
        subst hj; rfl
      · intro p hp
        simp only [stateList, Finset.mem_filter, Finset.mem_univ, true_and,
          DyadOperatorData.primesOf, Finset.mem_biUnion, Finset.mem_image] at hp
        rcases hp with ⟨i, j, hval⟩
        exact ⟨(i, j), Finset.mem_univ _, Subtype.ext hval⟩
      · intro _ _; rfl
    rw [hf_bij, Fintype.prod_prod_type]
    calc
      ∏ i : Fin 26, ∏ j : Fin (J + 1), ν (f_emb (i, j))
          ≤ ∏ i : Fin 26, ∏ j : Fin (J + 1),
              ((1 - δ)⁻¹ * (omega27BandMass N L i * ((s.2.1 i j).1 : ℝ))⁻¹) :=
            Finset.prod_le_prod (fun i _ => Finset.prod_nonneg (fun j _ =>
                (hν_le i (f_emb (i, j)) (s.2.1 i j).2).1))
              (fun i _ => Finset.prod_le_prod (fun j _ => (hν_le i (f_emb (i, j)) (s.2.1 i j).2).1)
                (fun j _ => (hν_le i (f_emb (i, j)) (s.2.1 i j).2).2))
      _ = (1 - δ)⁻¹ ^ (26 * (J + 1)) *
            ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * ((s.2.1 i j).1 : ℝ))⁻¹ := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [← pow_mul, mul_comm (J + 1) 26]
  -- Step 3: sum over `s ∈ D.rootFiber` (at most all tuples in `∀ i, Fin (J+1) → omega27Band N L i`).
  have hsum_tuples :
      (∑ s ∈ D.rootFiber,
        ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * ((s.2.1 i j).1 : ℝ))⁻¹) ≤ 1 := by
    let emb : D.State → (∀ i : Fin 26, Fin (J + 1) → ℕ) := fun s i j => (s.2.1 i j).1
    let fullSet : Finset (∀ i : Fin 26, Fin (J + 1) → ℕ) :=
      Fintype.piFinset (fun i : Fin 26 => Fintype.piFinset (fun _ : Fin (J + 1) => omega27Band N L i))
    have hinj : Set.InjOn emb (D.rootFiber : Set D.State) := by
      intro s₁ hs₁ s₂ hs₂ h
      have hz₁ : s₁.1.1 = (1, 0) := (Finset.mem_filter.mp hs₁).2
      have hz₂ : s₂.1.1 = (1, 0) := (Finset.mem_filter.mp hs₂).2
      have hz : s₁.1 = s₂.1 := Subtype.ext (hz₁.trans hz₂.symm)
      have hp : s₁.2 = s₂.2 := by
        apply Subtype.ext; funext i j
        exact Subtype.ext (congrFun (congrFun h i) j)
      exact Prod.ext hz hp
    have hsub : D.rootFiber.image emb ⊆ fullSet := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨s, _, rfl⟩
      rw [Fintype.mem_piFinset]; intro i
      rw [Fintype.mem_piFinset]; intro j
      exact (s.2.1 i j).2
    have hsum_full :
        (∑ f ∈ fullSet, ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * (f i j : ℝ))⁻¹) = 1 :=
      sum_piFinset_band_inv_eq_one (J + 1) hV_pos
    calc
      ∑ s ∈ D.rootFiber, ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * ((s.2.1 i j).1 : ℝ))⁻¹
          = ∑ f ∈ D.rootFiber.image emb,
              ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * (f i j : ℝ))⁻¹ := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ f ∈ fullSet,
              ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * (f i j : ℝ))⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
              Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ =>
                inv_nonneg.mpr (mul_nonneg (le_of_lt (hV_pos i)) (Nat.cast_nonneg _)))))
      _ = 1 := hsum_full
  -- Step 4: `(1 - δ)⁻¹ ^ (26 * (J + 1)) ≤ exp(52 * (J + 1) * δ) ≤ exp 1 ≤ 3`.
  have h1δ_le : (1 - δ)⁻¹ ^ (26 * (J + 1)) ≤ 3 := by
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hinv_le : (1 - δ)⁻¹ ≤ Real.exp (2 * δ) := by
      have h1 : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
        rw [inv_le_iff_one_le_mul₀ h1δ_pos]
        nlinarith
      exact h1.trans (by linarith [Real.add_one_le_exp (2 * δ)])
    calc
      (1 - δ)⁻¹ ^ (26 * (J + 1))
          ≤ (Real.exp (2 * δ)) ^ (26 * (J + 1)) := pow_le_pow_left₀ (by positivity) hinv_le _
      _ = Real.exp (((26 * (J + 1) : ℕ) : ℝ) * (2 * δ)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ?_
            dsimp only [δ]
            have hrew : ((26 * (J + 1) : ℕ) : ℝ) * (2 * ((2 * (R : ℝ) + 1) / Real.exp (L ^ (0.001 : ℝ)))) =
                (52 * ((J + 1 : ℕ) : ℝ) * (2 * (R : ℝ) + 1)) / Real.exp (L ^ (0.001 : ℝ)) := by
              push_cast; ring
            rw [hrew, div_le_one (Real.exp_pos _)]
            exact hprod_JR
      _ ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans_le (by norm_num))
  calc
    ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p
        ≤ ∑ s ∈ D.rootFiber,
            (1 - δ)⁻¹ ^ (26 * (J + 1)) *
              ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * ((s.2.1 i j).1 : ℝ))⁻¹ :=
          Finset.sum_le_sum hprod_state
    _ = (1 - δ)⁻¹ ^ (26 * (J + 1)) *
          ∑ s ∈ D.rootFiber,
            ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * ((s.2.1 i j).1 : ℝ))⁻¹ := by
          rw [← Finset.mul_sum]
    _ ≤ (1 - δ)⁻¹ ^ (26 * (J + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hsum_tuples (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
    _ = (1 - δ)⁻¹ ^ (26 * (J + 1)) := mul_one _
    _ ≤ 3 := h1δ_le

/-- **Uniform Root-to-Integral & Local-Moment Package Across ALL Dyads `k ∈ omega27Dyads L` (`C_M = 6`):**
Simultaneously supplies ALL SIX root-sum hypotheses (`hroot_int`, `hM_int`, `hM_bd`, `hBonf_le`,
`hbdry_le`, `hdisc_le`) of `RootToIntegral2R.conservative_minor_arc_RE1_omega27_concrete`
uniformly across every dyad `k ∈ omega27Dyads L`, using the pure constant `C_M = 6` and the
actual `ConcreteOmega27Dyad` + `ConcreteOmega27WalkEnvelopes` theorems! -/
theorem concreteOmega27Dyad_uniform_root_package (C_N C_H C_X : ℝ)
    (hCN : 1 ≤ C_N) (hCH : 0 < C_H) (hCX : 1 ≤ C_X) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {M N₂ Y x L : ℝ},
        L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
        Real.exp (26 * L ^ (0.001 : ℝ)) / 4 ≤ Y →
        Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)) →
        (hM2 : 2 ≤ M) → (hN₂2 : 2 ≤ N₂) →
        x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
        (N : ℝ) ≤ C_H * (M * N₂) → M * N₂ ≤ C_X * (N : ℝ) →
        ∃ (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
          (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y)
          (E_Bonf E_bdry E_disc : ℤ → ℝ),
          ∀ k ∈ omega27Dyads L,
            let d₀ := dyadD0 k
            let U := dyadU M Y k
            let V := dyadV N₂ k
            let D := concreteOmega27Dyad N hN U V d₀ Y L
              (dyadU_pos (by linarith : 0 < M) hY k) (dyadV_pos (by linarith : 0 < N₂) k) (dyadD0_pos k) hY hP_disj hV_pos
            let R := concreteR L
            let primRoots := cor32RootSet U V (N : ℤ) 1 (fun _ => (1, 0))
              (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)
            0 ≤ ∑ uv ∈ primRoots, D.F_R_walk R uv ∧
            |(∑ uv ∈ primRoots, D.F_R_walk R uv) / (U * V) -
              (1 / (Real.pi ^ 2 / 6)) * (∫ p in box3, D.M_ref_walk R p ∂μ3)| ≤
              E_Bonf k + E_bdry k + E_disc k ∧
            IntegrableOn (D.M_ref_walk R) box3 μ3 ∧
            (∀ p ∈ box3, |D.M_ref_walk R p| ≤ 6 * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ)))) ∧
            E_Bonf k ≤ 6 * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) ∧
            E_bdry k ≤ 6 * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) ∧
            E_disc k ≤ 6 * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
  obtain ⟨L_p44, hLp44_2, hP44⟩ := concreteOmega27Dyad_proposition44 C_N hCN
  obtain ⟨L_mert, _, hMert⟩ := omega27Band_mertens_threshold C_N hCN
  obtain ⟨L_bnorm, _, hBnorm⟩ := concreteOmega27Dyad_b_norm_sq_le_three C_N hCN
  obtain ⟨C_disc, hCdisc_pos, hroot2int⟩ := root_to_integral_2R_concrete C_H hCH
  obtain ⟨L_W, _, hW⟩ := concreteOmega27Dyad_walkWeight_sum_le C_X hCX
  obtain ⟨L_B, _, hB⟩ := concreteOmega27Dyad_boundaryCubes_le C_H C_X hCH hCX
  obtain ⟨L_T, _, hT⟩ := concreteOmega27Dyad_tuple_sum_le
  obtain ⟨L_bud, _, hBud⟩ := concreteOmega27Dyad_final_budgets C_N C_disc hCN hCdisc_pos
  obtain ⟨L_4R, _, hL4R⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le 24 0.498 1 0.001 0 (by norm_num) (by norm_num) (by norm_num)
  let L_4 : ℝ := max L_4R ((3 : ℝ) ^ (1000 : ℕ))
  let L₀ : ℝ := max (max (max L_p44 L_mert) (max L_bnorm L_W)) (max (max L_B L_T) (max L_bud L_4))
  have hL₀_2 : 2 ≤ L₀ :=
    le_trans hLp44_2 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨L₀, hL₀_2, ?_⟩
  intro N hN M N₂ Y x L hL hx_exp hlogN hY_lo hY_hi hM2 hN₂2 hMx hN₂x hN_bd hX_le
  have hL_p44 : L_p44 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL_mert : L_mert ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL_bnorm : L_bnorm ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_W : L_W ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_B : L_B ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL_T : L_T ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL_bud : L_bud ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_4 : L_4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_4R : L_4R ≤ L := le_trans (le_max_left _ _) hL_4
  have hL_3pow : (3 : ℝ) ^ (1000 : ℕ) ≤ L := le_trans (le_max_right _ _) hL_4
  have hY_lo_25 : Real.exp (25 * L ^ (0.001 : ℝ)) ≤ Y := by
    have h3 : (3 : ℝ) ≤ L ^ (0.001 : ℝ) := by
      have hpow := Real.rpow_le_rpow (by positivity) hL_3pow (by norm_num : (0 : ℝ) ≤ 0.001)
      rw [← Real.rpow_natCast (3 : ℝ) 1000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at hpow
      have h1 : ((1000 : ℕ) : ℝ) * (0.001 : ℝ) = 1 := by norm_num
      rw [h1, Real.rpow_one] at hpow; exact hpow
    have h4 : (4 : ℝ) ≤ Real.exp (L ^ (0.001 : ℝ)) := by linarith only [h3, Real.add_one_le_exp (L ^ (0.001 : ℝ))]
    have hstep : Real.exp (25 * L ^ (0.001 : ℝ)) ≤ Real.exp (26 * L ^ (0.001 : ℝ)) / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      calc
        Real.exp (25 * L ^ (0.001 : ℝ)) * 4
            ≤ Real.exp (25 * L ^ (0.001 : ℝ)) * Real.exp (L ^ (0.001 : ℝ)) :=
              mul_le_mul_of_nonneg_left h4 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (26 * L ^ (0.001 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    exact hstep.trans hY_lo
  have hL_ge2 : 2 ≤ L := le_trans hL₀_2 hL
  have hL_ge1 : 1 ≤ L := le_trans (by norm_num) hL_ge2
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp (le_of_lt hL0)).trans hx_exp
  have hY1 : 1 ≤ Y := by
    have h4 : 4 ≤ Real.exp (26 * L ^ (0.001 : ℝ)) := by
      have h1L := Real.one_le_rpow hL_ge1 (by norm_num : (0 : ℝ) ≤ 0.001)
      linarith only [h1L, Real.add_one_le_exp (26 * L ^ (0.001 : ℝ))]
    linarith only [h4, hY_lo]
  have hY : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  obtain ⟨hP_disj, hp_ge, hmass, _⟩ := hMert hN hL_mert hlogN
  have hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i := fun i => lt_of_lt_of_le (by norm_num) (hmass i).1
  have hR_ge1 : 1 ≤ concreteR L :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos hL0 _) (by norm_num)))
  have h4R_p : 4 * (2 * (concreteR L : ℝ) + 1) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
    have h1 := hL4R L hL_4R; rw [Real.rpow_zero] at h1
    have hRhi : (concreteR L : ℝ) ≤ 2 * L ^ (0.498 : ℝ) := by
      have h1L : 1 ≤ L ^ (0.498 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
      have hceil_lt := Nat.ceil_lt_add_one
        (div_nonneg (Real.rpow_nonneg (le_of_lt hL0) (0.498 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2))
      change (Nat.ceil (L ^ (0.498 : ℝ) / 2) : ℝ) ≤ 2 * L ^ (0.498 : ℝ)
      linarith only [h1L, hceil_lt]
    have hR1 : (1 : ℝ) ≤ (concreteR L : ℝ) := by exact_mod_cast hR_ge1
    have h2R1 : 4 * (2 * (concreteR L : ℝ) + 1) ≤ 24 * L ^ (0.498 : ℝ) := by linarith only [hRhi, hR1]
    have hexp : 24 * L ^ (0.498 : ℝ) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
      calc
        24 * L ^ (0.498 : ℝ)
            = (24 * L ^ (0.498 : ℝ) * Real.exp (-1 * L ^ (0.001 : ℝ))) * Real.exp (L ^ (0.001 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (L ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L ^ (0.001 : ℝ)) := one_mul _
    exact h2R1.trans hexp
  -- Uniform error functions `E_Bonf, E_bdry, E_disc` (constant in `k`!).
  let R := concreteR L
  let B := concreteB L
  let W_env : ℝ := Real.exp (1212 * L ^ (0.995 : ℝ))
  let E_exp_sum : ℝ := 26 * (2 * (R : ℝ) + 1)
  let B_bdry_max : ℝ := Real.exp (400 * L ^ (0.497 : ℝ))
  let E_tuple_sum : ℝ := Real.exp (7 * L ^ (0.998 : ℝ))
  let S_tot_max : ℝ := Real.exp (628 * L ^ (0.998 : ℝ))
  let E_Bonf_val : ℝ := W_env * (30 / (Real.pi ^ 2 / 6)) * (E_exp_sum ^ B / (B.factorial : ℝ))
  let E_bdry_val : ℝ := W_env * (B_bdry_max / (Real.pi ^ 2 / 6)) * Real.exp E_exp_sum * x ^ (-(1 : ℝ) / 8000)
  let E_disc_val : ℝ := W_env * (150 * C_disc * E_tuple_sum * S_tot_max ^ 4 * (N.divisors.card : ℝ)) *
    x ^ (-(47 : ℝ) / 8000)
  have hBuds := hBud hN hL_bud hx_exp hlogN (by norm_num : (3 : ℝ) ≤ 6)
  refine ⟨hP_disj, hV_pos, hY, (fun _ => E_Bonf_val), (fun _ => E_bdry_val), (fun _ => E_disc_val), ?_⟩
  intro k hk
  have hsc := omega27Dyad_scales hL_ge1 hY1 hM2 hN₂2 hMx hN₂x hN_bd hCH hk
  rcases hsc with ⟨_, hd0_pos, hd0_le, hU_pos, hV_pos', hUV_eq, hU2, hV2, hUx, hVx, hN_UV⟩
  dsimp only
  let D := concreteOmega27Dyad N hN (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L hU_pos hV_pos' hd0_pos hY hP_disj hV_pos
  let primRoots := cor32RootSet (dyadU M Y k) (dyadV N₂ k) (N : ℤ) 1 (fun _ => (1, 0))
    (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)
  have hX_pos : 0 < M * N₂ := by positivity
  -- (1) Nonnegativity of `∑ uv ∈ primRoots, D.F_R_walk R uv`
  have hFR_nn : 0 ≤ ∑ uv ∈ primRoots, D.F_R_walk R uv :=
    Finset.sum_nonneg (fun uv huv => concreteOmega27Dyad_F_R_walk_nonneg D hR_ge1 huv)
  -- (2) Walk-envelope bounds on `D`
  have hw_sum := hW hN hU_pos hV_pos' hd0_pos hY hP_disj hV_pos hL_W hY_lo_25 hY_hi hd0_le hUV_eq hX_pos hX_le
    (fun i => (hmass i).1)
  have hExp1 := concreteOmega27Dyad_walkExpH_le_one hN hU_pos hV_pos' hd0_pos hY hP_disj hV_pos hp_ge h4R_p
  have hExp_sum_le := concreteOmega27Dyad_exp_sum_le hN hU_pos hV_pos' hd0_pos hY hP_disj hV_pos
    (fun i => le_of_lt (hmass i).2) R
  have hB_le := hB hN hU_pos hV_pos' hd0_pos hY hP_disj hV_pos hL_B hx_exp hY1 hY_hi hd0_le hN_UV hUV_eq hX_pos hX_le
  have hTup_le := hT hN hU_pos hV_pos' hd0_pos hY hP_disj hV_pos hL_T
  -- (3) Root-to-integral bound
  have hroot_int := hroot2int (D.consistentWalks R) (B := B)
    D.walkWeight D.walkDListed D.walkS0 D.walkZ (fun _ => vertexMult R) D.walkLine0 D.walkG D.walkUp
    hx_ge1 hU2 hV2 hUx hVx D.hN_pos hN_UV D.hρ0 D.hρ1
    (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)) (by positivity)
    (le_of_lt (Real.exp_pos _)) (Real.one_le_exp (by positivity))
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
  -- (4) Integrability of `D.M_ref_walk R` on `box3`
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
  -- (5) Uniform local moment bound with `C_M = 3 + b_norm_sq ≤ 6`
  have hM_bd : ∀ p ∈ box3, |D.M_ref_walk R p| ≤ 6 * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
    obtain ⟨hP_disj', hV_pos'', hY', hM_p44⟩ := hP44 hN hU_pos hV_pos' hd0_pos hL_p44 hlogN hY_lo hY_hi
    have hbnorm := hBnorm hN hU_pos hV_pos' hd0_pos hY hP_disj hV_pos hL_bnorm hlogN
    intro p hp
    have h1 := hM_p44 p hp
    have hCM_le : (3 : ℝ) + (∑ s ∈ D.rootFiber, ∏ q ∈ stateList D s,
        ((D.V_primeUnit q : ℝ) * ((q.1 : ℝ) + 1) *
          (1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((q.1 : ℝ) + 1)))⁻¹) ≤ 6 := by
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hCM_le (Real.rpow_nonneg (le_of_lt hL0) _))
  exact ⟨hFR_nn, hroot_int, hM_int, hM_bd, hBuds.1, hBuds.2.1, hBuds.2.2⟩

end UniformRootPackage

/-! ## Section 3: Concrete One-Edge Endpoint Estimates (`Proposition 4.5(2)` Instantiated) -/

section ConcreteOneEdge

/-- **Sharp `a_min = 0.001 + 1/27000` Exceptional-Measure Bound:**
strengthens `ConcreteOmega27Dyad.concreteGoodStateData_badSet_volume_le` by retaining the exact
`L ^ (0.001 + 1 / 27000) ≤ L_star` lower bound for every nonempty subset `I ⊆ Fin 26`. -/
theorem concreteGoodStateData_badSet_volume_le_amin :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N J : ℕ} {L Y : ℝ}
        (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
        (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
        (hY : 0 < Y), L₀ ≤ L → ((J + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ) →
        ∀ (S : Finset ℕ), (∀ i : Fin 26, (S ∩ omega27Band N L i).card ≤ J + 1) →
        volume (concreteGoodStateData N L Y hP_disj hV_pos hY S).badSet ≤
          ENNReal.ofReal
            (2 * ((J + 1 : ℝ) ^ 26) * Y ^ (-(1 : ℝ) / 2) +
              ((2 ^ 26 - 1 : ℕ) : ℝ) * Real.exp (-(L ^ ((0.001 : ℝ) + 1 / 27000)) / 2)) := by
  let L₁ : ℝ := (33 : ℝ) ^ (27000 : ℕ)
  let L₂ : ℝ := (416800 : ℝ) ^ (2000 : ℕ)
  let L₀ : ℝ := max L₁ L₂
  have hL₀_2 : 2 ≤ L₀ := by
    have h1 : (2 : ℝ) ≤ (33 : ℝ) ^ (27000 : ℕ) :=
      (by norm_num : (2 : ℝ) ≤ 33 ^ 1).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact h1.trans (le_max_left _ _)
  refine ⟨L₀, hL₀_2, ?_⟩
  intro N J L Y hP_disj hV_pos hY hL hJ S hS_card
  have hL_ge1 : 1 ≤ L := by linarith [le_trans hL₀_2 hL]
  have hL_pos : 0 < L := by linarith
  have hL_geL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hL_geL2 : L₂ ≤ L := le_trans (le_max_right _ _) hL
  have h33 : (33 : ℝ) ≤ L ^ ((1 : ℝ) / 27000) := by
    have hr := Real.rpow_le_rpow (by positivity) hL_geL1 (by norm_num : (0 : ℝ) ≤ 1 / 27000)
    dsimp only [L₁] at hr
    rw [← Real.rpow_natCast (33 : ℝ) 27000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 33)] at hr
    norm_num at hr; exact hr
  have h416800 : (416800 : ℝ) ≤ L ^ (0.0005 : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity) hL_geL2 (by norm_num : (0 : ℝ) ≤ 0.0005)
    dsimp only [L₂] at hr
    rw [← Real.rpow_natCast (416800 : ℝ) 2000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 416800)] at hr
    have h1 : ((2000 : ℕ) : ℝ) * (0.0005 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one] at hr; exact hr
  have hB0 :
      volume {r ∈ Set.Ico (0 : ℝ) 1 |
        ∃ D ∈ (concreteGoodStateData N L Y hP_disj hV_pos hY S).Dset,
          ∃ ℓ ∈ Finset.Icc (1 : ℤ) ((concreteGoodStateData N L Y hP_disj hV_pos hY S).Lmax : ℤ),
            GoodStateAndLatticeBox.distZ (((ℓ * D : ℤ) : ℝ) * r) ≤
              (concreteGoodStateData N L Y hP_disj hV_pos hY S).ε₀} ≤
        ENNReal.ofReal (2 * ((J + 1 : ℝ) ^ 26) * Y ^ (-(1 : ℝ) / 2)) := by
    have hDcard : ((concreteDset N L S).card : ℝ) ≤ ((J + 1 : ℝ) ^ 26) := by
      exact_mod_cast concreteDset_card_le N L S hS_card
    have hLmax : ((Nat.floor (Y ^ ((1 : ℝ) / 5)) : ℕ) : ℝ) ≤ Y ^ ((1 : ℝ) / 5) :=
      Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hY _))
    exact volume_bad_428_bound (concreteDset N L S) (concreteDset_ne_zero N L S) J 26
      (Nat.floor (Y ^ ((1 : ℝ) / 5))) hY hDcard hLmax
  have hBI : ∀ I ∈ (Finset.univ : Finset (Finset (Fin 26))).erase ∅,
      volume {r ∈ Set.Ico (0 : ℝ) 1 |
        ENNReal.ofReal ((concreteGoodStateData N L Y hP_disj hV_pos hY S).ηI I) ≤
          FI_ennreal ((concreteGoodStateData N L Y hP_disj hV_pos hY S).DZ I)
            ((concreteGoodStateData N L Y hP_disj hV_pos hY S).Tf I)
            ((concreteGoodStateData N L Y hP_disj hV_pos hY S).wI I)
            ((concreteGoodStateData N L Y hP_disj hV_pos hY S).δI I) r} ≤
        ENNReal.ofReal (Real.exp (-(L ^ ((0.001 : ℝ) + 1 / 27000)) / 2)) := by
    intro I hI_mem
    have hI : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI_mem).1
    let gd := concreteGoodStateData N L Y hP_disj hV_pos hY S
    have hmark := volume_bad_427_le (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.hδI I) (gd.hηI I)
      (gd.hTf0 I) (gd.hw_nn I) (gd.hw_sum I)
    refine hmark.trans (ENNReal.ofReal_le_ofReal ?_)
    let i_star : Fin 26 := I.max' hI
    let L_star : ℝ := L ^ omega27BandExp i_star
    let u : ℕ → ℝ := fun k => L ^ ((0.001 : ℝ) + ((k + 1 : ℕ) : ℝ) / 27000)
    let S_prev : ℝ := ∑ k ∈ Finset.range i_star.1, u k
    have hLstar_eq : L_star = u i_star.1 := rfl
    have hDZ_card : ((gd.DZ I).card : ℝ) ≤ ((J + 1 : ℝ) ^ 26) * Real.exp (2 * S_prev) := by
      have hDZ_def : gd.DZ I = concreteDZ N L S I := rfl
      rw [hDZ_def]; unfold concreteDZ; rw [dif_pos hI]
      let I_rest : Finset (Fin 26) := I.erase i_star
      have hcard_nat :
          (((concreteDset N L S ×ˢ
            Fintype.piFinset (fun i : {i : Fin 26 // i ∈ I_rest} => omega27Band N L i.1)).image
            (fun p => p.1 * ((∏ i : {i : Fin 26 // i ∈ I_rest}, p.2 i : ℕ) : ℤ))).card : ℝ) ≤
          ((concreteDset N L S).card : ℝ) *
            ∏ i : {i : Fin 26 // i ∈ I_rest}, ((omega27Band N L i.1).card : ℝ) := by
        have h1 : (((concreteDset N L S ×ˢ
            Fintype.piFinset (fun i : {i : Fin 26 // i ∈ I_rest} => omega27Band N L i.1)).image
            (fun p => p.1 * ((∏ i : {i : Fin 26 // i ∈ I_rest}, p.2 i : ℕ) : ℤ))).card) ≤
            (concreteDset N L S).card *
              ∏ i : {i : Fin 26 // i ∈ I_rest}, (omega27Band N L i.1).card :=
          Finset.card_image_le.trans (by rw [Finset.card_product, Fintype.card_piFinset])
        exact_mod_cast h1
      have hband_card : ∀ i : Fin 26, ((omega27Band N L i).card : ℝ) ≤ Real.exp (2 * L ^ omega27BandExp i) := by
        intro i
        have hsub : omega27Band N L i ⊆ Finset.Ioc 0 ⌊Real.exp (2 * L ^ omega27BandExp i)⌋₊ := by
          intro p hp
          have hm := mem_omega27Band_iff.mp hp
          exact Finset.mem_Ioc.mpr ⟨hm.1.pos, Nat.le_floor hm.2.2.2⟩
        have h1 : (omega27Band N L i).card ≤ ⌊Real.exp (2 * L ^ omega27BandExp i)⌋₊ :=
          (Finset.card_le_card hsub).trans (by simp)
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (le_of_lt (Real.exp_pos _)))
      have hprod_le :
          (∏ i : {i : Fin 26 // i ∈ I_rest}, ((omega27Band N L i.1).card : ℝ)) ≤ Real.exp (2 * S_prev) := by
        have h1 : (∏ i : {i : Fin 26 // i ∈ I_rest}, ((omega27Band N L i.1).card : ℝ)) ≤
            ∏ i : {i : Fin 26 // i ∈ I_rest}, Real.exp (2 * L ^ omega27BandExp i.1) :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hband_card i.1)
        rw [← Real.exp_sum] at h1
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have hsum_eq : (∑ i : {i : Fin 26 // i ∈ I_rest}, 2 * L ^ omega27BandExp i.1) =
            2 * ∑ i ∈ I_rest, u i.1 := by
          rw [Finset.mul_sum]; exact Finset.sum_attach I_rest (fun i => 2 * L ^ omega27BandExp i)
        rw [hsum_eq]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have himg_sub : I_rest.image Fin.val ⊆ Finset.range i_star.1 := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          rcases Finset.mem_erase.mp hi with ⟨hne, hiI⟩
          exact Finset.mem_range.mpr (Fin.lt_def.mp (lt_of_le_of_ne (Finset.le_max' I i hiI) hne))
        calc
          ∑ i ∈ I_rest, u i.1 = ∑ k ∈ I_rest.image Fin.val, u k :=
            (Finset.sum_image (fun _ _ _ _ h => Fin.ext h)).symm
          _ ≤ ∑ k ∈ Finset.range i_star.1, u k :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => Real.rpow_nonneg (le_of_lt hL_pos) _)
      have hD_le : ((concreteDset N L S).card : ℝ) ≤ ((J + 1 : ℝ) ^ 26) := by
        exact_mod_cast concreteDset_card_le N L S hS_card
      exact hcard_nat.trans (mul_le_mul hD_le hprod_le (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity))
    have h4S : 4 * S_prev ≤ L_star / 8 := by
      have hstep : ∀ k < i_star.1, (33 : ℝ) * u k ≤ u (k + 1) := by
        intro k _
        dsimp only [u]
        have hadd : ((0.001 : ℝ) + ((k + 1 : ℕ) : ℝ) / 27000) + (1 : ℝ) / 27000 =
            (0.001 : ℝ) + ((k + 1 + 1 : ℕ) : ℝ) / 27000 := by push_cast; ring
        calc
          (33 : ℝ) * L ^ ((0.001 : ℝ) + ((k + 1 : ℕ) : ℝ) / 27000)
              ≤ L ^ ((1 : ℝ) / 27000) * L ^ ((0.001 : ℝ) + ((k + 1 : ℕ) : ℝ) / 27000) :=
                mul_le_mul_of_nonneg_right h33 (Real.rpow_nonneg (le_of_lt hL_pos) _)
          _ = L ^ (((0.001 : ℝ) + ((k + 1 : ℕ) : ℝ) / 27000) + (1 : ℝ) / 27000) := by
                rw [mul_comm, ← Real.rpow_add hL_pos]
          _ = L ^ ((0.001 : ℝ) + ((k + 1 + 1 : ℕ) : ℝ) / 27000) := by rw [hadd]
      have hkey : ∀ n ≤ i_star.1, (32 : ℝ) * (∑ k ∈ Finset.range n, u k) ≤ u n - u 0 := by
        intro n hn
        induction n with
        | zero => simp
        | succ m ih =>
          have ihm := ih (Nat.le_of_succ_le hn)
          have hsm := hstep m (Nat.lt_of_succ_le hn)
          rw [Finset.sum_range_succ]; linarith
      have hk := hkey i_star.1 le_rfl
      have hu0 : 0 ≤ u 0 := Real.rpow_nonneg (le_of_lt hL_pos) _
      rw [hLstar_eq]; linarith
    have hlog_bd : Real.log 200 + 2 * Real.log ((J + 1 : ℝ) ^ 26) ≤ L_star / 8 := by
      have hJ_pos : (0 : ℝ) < (J + 1 : ℝ) := by positivity
      have hlogJ : Real.log ((J + 1 : ℝ) ^ 26) ≤ 26 * (Real.log 2 + 0.495 * Real.log L) := by
        rw [Real.log_pow]
        have h1 : Real.log (J + 1 : ℝ) ≤ Real.log (2 * L ^ (0.495 : ℝ)) :=
          Real.log_le_log hJ_pos (by exact_mod_cast hJ)
        rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hL_pos _)),
            Real.log_rpow hL_pos] at h1
        linarith
      have hlogL : Real.log L ≤ 2000 * L ^ (0.0005 : ℝ) :=
        (log_le_rpow_div (by norm_num : (0 : ℝ) < 0.0005) hL_ge1).trans (le_of_eq (by ring))
      have hlog200 : Real.log 200 ≤ 10 := by
        have h1 : (200 : ℝ) ≤ Real.exp 10 := by
          have htay := Real.pow_div_factorial_le_exp (10 : ℝ) (by norm_num) 4
          have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
          rw [hfac] at htay; linarith
        exact (Real.log_le_log (by norm_num) h1).trans (le_of_eq (Real.log_exp 10))
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h1L0005 : (1 : ℝ) ≤ L ^ (0.0005 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
      have hL001 : (L ^ (0.0005 : ℝ)) * (L ^ (0.0005 : ℝ)) = L ^ (0.001 : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have hL001_le_Lstar : L ^ (0.001 : ℝ) ≤ L_star :=
        Real.rpow_le_rpow_of_exponent_le hL_ge1 (le_of_lt (omega27BandExp_bounds i_star).1)
      have h52100 : 52100 * L ^ (0.0005 : ℝ) ≤ L ^ (0.001 : ℝ) / 8 := by
        have h1 : 8 * 52100 * L ^ (0.0005 : ℝ) ≤ L ^ (0.0005 : ℝ) * L ^ (0.0005 : ℝ) := by
          have : (8 * 52100 : ℝ) = 416800 := by norm_num
          rw [this]; exact mul_le_mul_of_nonneg_right h416800 (Real.rpow_nonneg (le_of_lt hL_pos) _)
        rw [hL001] at h1; linarith
      linarith
    have hdelta_eq : gd.δI I = 100 * Real.exp (-L_star) := by
      change concreteDeltaI L I = _; unfold concreteDeltaI; rw [dif_pos hI]
    have heta_eq : gd.ηI I = Real.exp (-L_star / 4) := by
      change concreteEtaI L I = _; unfold concreteEtaI; rw [dif_pos hI]
    rw [hdelta_eq, heta_eq]
    have hmon :
        2 * (100 * Real.exp (-L_star)) * ((gd.DZ I).card : ℝ) ^ 2 / Real.exp (-L_star / 4) ≤
          2 * (100 * Real.exp (-L_star)) * (((J + 1 : ℝ) ^ 26) * Real.exp (2 * S_prev)) ^ 2 /
            Real.exp (-L_star / 4) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hDZ_card 2) (by positivity))
        (le_of_lt (Real.exp_pos _))
    have hexp_bd := good_state_430_exponent_bound (C_I := (J + 1 : ℝ) ^ 26) (L_star := L_star)
      (S_prev := S_prev) (by positivity) (by linarith)
    have hLstar_ge_amin : L ^ ((0.001 : ℝ) + 1 / 27000) ≤ L_star :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (omega27BandExp_ge_amin i_star)
    exact hmon.trans (hexp_bd.trans (Real.exp_le_exp.mpr (by linarith)))
  exact good_state_431_total_bound 26 _ _ (by positivity) (le_of_lt (Real.exp_pos _)) hB0 hBI

/-- Helper: `(4.26)` first term of `GoodStateData.boundaryBudget` is `≤ 5000 * exp(157 * L^0.497)`. -/
private lemma concreteGoodStateData_boundaryBudget_term1_le {N : ℕ} {L Y : ℝ}
    (hL1 : 1 ≤ L) (hY : 0 < Y) (hY1 : 1 ≤ Y) (hY_hi : Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (S : Finset ℕ)
    (hDcard : ((concreteDset N L S).card : ℝ) ≤ Real.exp (L ^ (0.497 : ℝ)))
    (hD_abs : ∀ d ∈ concreteDset N L S, |(d : ℝ)| ≤ Real.exp (52 * L ^ (0.497 : ℝ))) :
    let gd := concreteGoodStateData N L Y hP_disj hV_pos hY S
    ((∑ d ∈ gd.Dset, ∑ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
        4 * (Nat.ceil (|((ℓ * d : ℤ) : ℝ)| + 2 * gd.ε₀) + 3) : ℕ) : ℝ) ≤
      5000 * Real.exp (157 * L ^ (0.497 : ℝ)) := by
  intro gd
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL002_le : L ^ (0.002 : ℝ) ≤ L ^ (0.497 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hLmax_le : (gd.Lmax : ℝ) ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
    change ((Nat.floor (Y ^ ((1 : ℝ) / 5)) : ℕ) : ℝ) ≤ _
    calc
      ((Nat.floor (Y ^ ((1 : ℝ) / 5)) : ℕ) : ℝ) ≤ Y ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      _ = Y := Real.rpow_one Y
      _ ≤ Real.exp (52 * L ^ (0.002 : ℝ)) := hY_hi
      _ ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hε0_le : gd.ε₀ ≤ 1 := by
    change Y ^ (-(7 : ℝ) / 10) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos hY1 (by norm_num)
  have hpt : ∀ d ∈ gd.Dset, ∀ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
      (4 * ((Nat.ceil (|(((ℓ * d : ℤ) : ℝ))| + 2 * gd.ε₀) : ℝ) + 3)) ≤
        5000 * Real.exp (104 * L ^ (0.497 : ℝ)) := by
    intro d hd ℓ hℓ
    have hℓ_abs : |(ℓ : ℝ)| ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
      rcases Finset.mem_Icc.mp hℓ with ⟨h1, h2⟩
      have h1r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h1
      have h2r : (ℓ : ℝ) ≤ (gd.Lmax : ℝ) := by exact_mod_cast h2
      rw [abs_of_nonneg (by linarith)]; exact h2r.trans hLmax_le
    have hprod_abs : |(((ℓ * d : ℤ) : ℝ))| ≤ Real.exp (104 * L ^ (0.497 : ℝ)) := by
      rw [Int.cast_mul, abs_mul]
      calc
        |(ℓ : ℝ)| * |(d : ℝ)| ≤ Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ)) :=
          mul_le_mul hℓ_abs (hD_abs d hd) (abs_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (104 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hceil_lt := Nat.ceil_lt_add_one
      (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) gd.hε₀) :
        0 ≤ |(((ℓ * d : ℤ) : ℝ))| + 2 * gd.ε₀)
    have h1_le : (1 : ℝ) ≤ Real.exp (104 * L ^ (0.497 : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)))
    linarith
  have hcard_Icc : ((Finset.Icc (1 : ℤ) (gd.Lmax : ℤ)).card : ℝ) = (gd.Lmax : ℝ) := by
    rw [Int.card_Icc]; have : ((gd.Lmax : ℤ) + 1 - 1).toNat = gd.Lmax := by omega
    rw [this]
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  calc
    ∑ d ∈ gd.Dset, ∑ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
        (4 * ((Nat.ceil (|(((ℓ * d : ℤ) : ℝ))| + 2 * gd.ε₀) : ℝ) + 3))
        ≤ ∑ _d ∈ gd.Dset, ∑ _ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
            (5000 * Real.exp (104 * L ^ (0.497 : ℝ))) :=
          Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun ℓ hℓ => hpt d hd ℓ hℓ))
    _ = (gd.Dset.card : ℝ) * (gd.Lmax : ℝ) * (5000 * Real.exp (104 * L ^ (0.497 : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hcard_Icc]; ring
    _ ≤ (Real.exp (L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ))) *
          (5000 * Real.exp (104 * L ^ (0.497 : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hDcard hLmax_le (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
            (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _)))
    _ = 5000 * Real.exp (157 * L ^ (0.497 : ℝ)) := by
          have h1 : Real.exp (L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ)) *
              Real.exp (104 * L ^ (0.497 : ℝ)) = Real.exp (157 * L ^ (0.497 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [← h1]; ring

/-- Helper: `(4.27)` single-subset `I` term of `GoodStateData.boundaryBudget` is
`≤ 10000 * exp(314 * L^0.497)`. -/
private lemma concreteGoodStateData_boundaryBudget_term2_I_le {N : ℕ} {L Y : ℝ}
    (hL1 : 1 ≤ L) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (S : Finset ℕ)
    (hDcard : ((concreteDset N L S).card : ℝ) ≤ Real.exp (L ^ (0.497 : ℝ)))
    (hD_abs : ∀ d ∈ concreteDset N L S, |(d : ℝ)| ≤ Real.exp (52 * L ^ (0.497 : ℝ)))
    (I : Finset (Fin 26)) :
    let gd := concreteGoodStateData N L Y hP_disj hV_pos hY S
    ((∑ t ∈ gd.Tf I, ∑ p2 ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2),
        4 * (Nat.ceil (|(((p2.1 - p2.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) + 3) : ℕ) : ℝ) ≤
      10000 * Real.exp (314 * L ^ (0.497 : ℝ)) := by
  intro gd
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL002_le : L ^ (0.002 : ℝ) ≤ L ^ (0.497 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hTf_card : ((gd.Tf I).card : ℝ) ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
    change ((concreteTf N L I).card : ℝ) ≤ _
    unfold concreteTf
    have hcard_le : ((Finset.univ : Finset (Fin 26)) \ I).card ≤ 26 :=
      (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    have h1 : (((Fintype.piFinset (fun i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I} =>
        omega27Band N L i.1)).image
        (fun a => ((∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, a i : ℕ) : ℤ))).card : ℝ) ≤
        ∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, ((omega27Band N L i.1).card : ℝ) := by
      have hn : ((Fintype.piFinset (fun i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I} =>
          omega27Band N L i.1)).image
          (fun a => ((∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, a i : ℕ) : ℤ))).card ≤
          ∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, (omega27Band N L i.1).card :=
        Finset.card_image_le.trans (le_of_eq (Fintype.card_piFinset _))
      exact_mod_cast hn
    calc
      _ ≤ ∏ _i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, Real.exp (2 * L ^ (0.002 : ℝ)) :=
            h1.trans (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
              (fun i _ => (omega27Band_prime_and_card_le hL1 i.1).2))
      _ = Real.exp ((((Finset.univ : Finset (Fin 26)) \ I).card : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
      _ ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hcr : (((Finset.univ : Finset (Fin 26)) \ I).card : ℝ) ≤ 26 := by exact_mod_cast hcard_le
            have hmul := mul_le_mul hcr (by linarith : 2 * L ^ (0.002 : ℝ) ≤ 2 * L ^ (0.497 : ℝ))
              (by positivity) (by norm_num)
            linarith
  have hTf_abs : ∀ t ∈ gd.Tf I, |(t : ℝ)| ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
    intro t ht
    change t ∈ concreteTf N L I at ht
    rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    have hcard_le : ((Finset.univ : Finset (Fin 26)) \ I).card ≤ 26 :=
      (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    push_cast
    calc
      _ ≤ ∏ _i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, Real.exp (2 * L ^ (0.002 : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
              (fun i _ => (omega27Band_prime_and_card_le hL1 i.1).1 _ ((Fintype.mem_piFinset.mp ha) i))
      _ = Real.exp ((((Finset.univ : Finset (Fin 26)) \ I).card : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
      _ ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hcr : (((Finset.univ : Finset (Fin 26)) \ I).card : ℝ) ≤ 26 := by exact_mod_cast hcard_le
            have h1 := mul_le_mul hcr (by linarith : 2 * L ^ (0.002 : ℝ) ≤ 2 * L ^ (0.497 : ℝ))
              (by positivity) (by norm_num)
            linarith
  have hDZ_card : ((gd.DZ I).card : ℝ) ≤ Real.exp (53 * L ^ (0.497 : ℝ)) := by
    change ((concreteDZ N L S I).card : ℝ) ≤ _
    unfold concreteDZ
    split_ifs with hI
    · let I_rest := I.erase (I.max' hI)
      have hcard_le : I_rest.card ≤ 26 := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
      have h1 : (((concreteDset N L S ×ˢ
          Fintype.piFinset (fun i : {i : Fin 26 // i ∈ I_rest} => omega27Band N L i.1)).image
            (fun p => p.1 * ((∏ i : {i : Fin 26 // i ∈ I_rest}, p.2 i : ℕ) : ℤ))).card : ℝ) ≤
          ((concreteDset N L S).card : ℝ) *
            ∏ i : {i : Fin 26 // i ∈ I_rest}, ((omega27Band N L i.1).card : ℝ) := by
        have hn : ((concreteDset N L S ×ˢ
            Fintype.piFinset (fun i : {i : Fin 26 // i ∈ I_rest} => omega27Band N L i.1)).image
              (fun p => p.1 * ((∏ i : {i : Fin 26 // i ∈ I_rest}, p.2 i : ℕ) : ℤ))).card ≤
            (concreteDset N L S).card * ∏ i : {i : Fin 26 // i ∈ I_rest}, (omega27Band N L i.1).card :=
          Finset.card_image_le.trans (by rw [Finset.card_product, Fintype.card_piFinset])
        exact_mod_cast hn
      have h2 : ∏ i : {i : Fin 26 // i ∈ I_rest}, ((omega27Band N L i.1).card : ℝ) ≤
          Real.exp (52 * L ^ (0.497 : ℝ)) := by
        calc
          _ ≤ ∏ _i : {i : Fin 26 // i ∈ I_rest}, Real.exp (2 * L ^ (0.002 : ℝ)) :=
                Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
                  (fun i _ => (omega27Band_prime_and_card_le hL1 i.1).2)
          _ = Real.exp ((I_rest.card : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
          _ ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_
                have hcr : (I_rest.card : ℝ) ≤ 26 := by exact_mod_cast hcard_le
                have hmul := mul_le_mul hcr (by linarith : 2 * L ^ (0.002 : ℝ) ≤ 2 * L ^ (0.497 : ℝ))
                  (by positivity) (by norm_num)
                linarith
      calc
        _ ≤ Real.exp (L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ)) :=
              h1.trans (mul_le_mul hDcard h2 (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (le_of_lt (Real.exp_pos _)))
        _ = Real.exp (53 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    · simp; positivity
  have hDZ_abs : ∀ d ∈ gd.DZ I, |(d : ℝ)| ≤ Real.exp (104 * L ^ (0.497 : ℝ)) := by
    intro d hd
    change d ∈ concreteDZ N L S I at hd
    unfold concreteDZ at hd
    split_ifs at hd with hI
    · let I_rest := I.erase (I.max' hI)
      rcases Finset.mem_image.mp hd with ⟨⟨d0, qv⟩, hmem, rfl⟩
      rcases Finset.mem_product.mp hmem with ⟨hd0, hqv⟩
      dsimp only
      have habs_q : |((∏ i : {i : Fin 26 // i ∈ I_rest}, qv i : ℕ) : ℝ)| =
          ((∏ i : {i : Fin 26 // i ∈ I_rest}, qv i : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [Int.cast_mul, Int.cast_natCast, abs_mul, habs_q]
      have hcard_le : I_rest.card ≤ 26 := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
      have hq_le : ((∏ i : {i : Fin 26 // i ∈ I_rest}, qv i : ℕ) : ℝ) ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
        push_cast
        calc
          _ ≤ ∏ _i : {i : Fin 26 // i ∈ I_rest}, Real.exp (2 * L ^ (0.002 : ℝ)) :=
                Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
                  (fun i _ => (omega27Band_prime_and_card_le hL1 i.1).1 _ ((Fintype.mem_piFinset.mp hqv) i))
          _ = Real.exp ((I_rest.card : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← Real.exp_nat_mul]
          _ ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_
                have hcr : (I_rest.card : ℝ) ≤ 26 := by exact_mod_cast hcard_le
                have hmul := mul_le_mul hcr (by linarith : 2 * L ^ (0.002 : ℝ) ≤ 2 * L ^ (0.497 : ℝ))
                  (by positivity) (by norm_num)
                linarith
      calc
        |(d0 : ℝ)| * ((∏ i : {i : Fin 26 // i ∈ I_rest}, qv i : ℕ) : ℝ)
            ≤ Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ)) :=
              mul_le_mul (hD_abs d0 hd0) hq_le (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (104 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    · simp at hd
  have hδ_le : gd.δI I ≤ 100 := by
    change concreteDeltaI L I ≤ 100
    unfold concreteDeltaI; split_ifs with hI
    · have hle1 : Real.exp (-(L ^ omega27BandExp (I.max' hI))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Real.rpow_nonneg (le_of_lt hL0) (omega27BandExp (I.max' hI))])
      linarith
    · norm_num
  have hpt : ∀ t ∈ gd.Tf I, ∀ p2 ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2),
      (4 * ((Nat.ceil (|(((p2.1 - p2.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) : ℝ) + 3)) ≤
        10000 * Real.exp (156 * L ^ (0.497 : ℝ)) := by
    intro t ht p2 hp2
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp2).1 with ⟨h1, h2⟩
    have hdiff : |(p2.1 : ℝ) - (p2.2 : ℝ)| ≤ 2 * Real.exp (104 * L ^ (0.497 : ℝ)) :=
      (abs_sub _ _).trans (by linarith [hDZ_abs p2.1 h1, hDZ_abs p2.2 h2])
    have hprod_abs : |(((p2.1 - p2.2) * t : ℤ) : ℝ)| ≤ 2 * Real.exp (156 * L ^ (0.497 : ℝ)) := by
      rw [Int.cast_mul, Int.cast_sub, abs_mul]
      calc
        |(p2.1 : ℝ) - (p2.2 : ℝ)| * |(t : ℝ)|
            ≤ (2 * Real.exp (104 * L ^ (0.497 : ℝ))) * Real.exp (52 * L ^ (0.497 : ℝ)) :=
              mul_le_mul hdiff (hTf_abs t ht) (abs_nonneg _) (by positivity)
        _ = 2 * Real.exp (156 * L ^ (0.497 : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hceil_lt := Nat.ceil_lt_add_one
      (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (gd.hδI I)) :
        0 ≤ |(((p2.1 - p2.2) * t : ℤ) : ℝ)| + 2 * gd.δI I)
    have h1_le : (1 : ℝ) ≤ Real.exp (156 * L ^ (0.497 : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)))
    linarith
  have hfilt_card : (((gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2)).card : ℝ) ≤
      Real.exp (106 * L ^ (0.497 : ℝ)) := by
    have h1 : (((gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2)).card : ℝ) ≤ ((gd.DZ I).card : ℝ) ^ 2 := by
      have hn : ((gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2)).card ≤ (gd.DZ I).card * (gd.DZ I).card :=
        (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_product _ _))
      rw [sq]; exact_mod_cast hn
    calc
      _ ≤ (Real.exp (53 * L ^ (0.497 : ℝ))) ^ 2 := h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hDZ_card 2)
      _ = Real.exp (106 * L ^ (0.497 : ℝ)) := by rw [sq, ← Real.exp_add]; congr 1; ring
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  calc
    ∑ t ∈ gd.Tf I, ∑ p2 ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2),
        (4 * ((Nat.ceil (|(((p2.1 - p2.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) : ℝ) + 3))
        ≤ ∑ _t ∈ gd.Tf I, ∑ _p2 ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2),
            (10000 * Real.exp (156 * L ^ (0.497 : ℝ))) :=
          Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun p2 hp2 => hpt t ht p2 hp2))
    _ = ((gd.Tf I).card : ℝ) * (((gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2)).card : ℝ) *
          (10000 * Real.exp (156 * L ^ (0.497 : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (106 * L ^ (0.497 : ℝ))) *
          (10000 * Real.exp (156 * L ^ (0.497 : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hTf_card hfilt_card (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
            (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _)))
    _ = 10000 * Real.exp (314 * L ^ (0.497 : ℝ)) := by
          have h1 : Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (106 * L ^ (0.497 : ℝ)) *
              Real.exp (156 * L ^ (0.497 : ℝ)) = Real.exp (314 * L ^ (0.497 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [← h1]; ring

/-- Concrete `GoodStateData.boundaryBudget` upper bound `≤ exp(390 * L^0.497)`. -/
lemma concreteGoodStateData_boundaryBudget_le {N : ℕ} {L Y : ℝ}
    (hL1 : 1 ≤ L) (hY : 0 < Y) (hY1 : 1 ≤ Y) (hY_hi : Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (hBig : (2 : ℝ) ^ 26 * 200000 ≤ L ^ (0.497 : ℝ))
    (hJ26 : ((concreteJ L + 1 : ℕ) : ℝ) ^ 26 ≤ Real.exp (L ^ (0.497 : ℝ)))
    (S : Finset ℕ) (hS_card : ∀ i : Fin 26, (S ∩ omega27Band N L i).card ≤ concreteJ L + 1) :
    ((concreteGoodStateData N L Y hP_disj hV_pos hY S).boundaryBudget : ℝ) ≤
      Real.exp (390 * L ^ (0.497 : ℝ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hDcard : ((concreteDset N L S).card : ℝ) ≤ Real.exp (L ^ (0.497 : ℝ)) :=
    (by exact_mod_cast concreteDset_card_le N L S hS_card :
      ((concreteDset N L S).card : ℝ) ≤ ((concreteJ L + 1 : ℕ) : ℝ) ^ 26).trans hJ26
  have hD_abs : ∀ d ∈ concreteDset N L S, |(d : ℝ)| ≤ Real.exp (52 * L ^ (0.497 : ℝ)) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨choice, hch, rfl⟩
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    have hband : ∀ i : Fin 26,
        ((∏ q ∈ (S ∩ omega27Band N L i).erase (choice i), q : ℕ) : ℝ) ≤ Real.exp (2 * L ^ (0.497 : ℝ)) := by
      intro i
      have hcard_er : ((S ∩ omega27Band N L i).erase (choice i)).card ≤ concreteJ L := by
        have hmem : choice i ∈ S ∩ omega27Band N L i := (Fintype.mem_piFinset.mp hch) i
        have h1 := Finset.card_erase_of_mem hmem
        have h2 := hS_card i; omega
      push_cast
      calc
        ∏ q ∈ (S ∩ omega27Band N L i).erase (choice i), (q : ℝ)
            ≤ ∏ _q ∈ (S ∩ omega27Band N L i).erase (choice i), Real.exp (2 * L ^ (0.002 : ℝ)) :=
              Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
                (fun q hq => (omega27Band_prime_and_card_le hL1 i).1 q (Finset.mem_inter.mp (Finset.mem_erase.mp hq).2).2)
        _ = Real.exp ((((S ∩ omega27Band N L i).erase (choice i)).card : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
              rw [Finset.prod_const, ← Real.exp_nat_mul]
        _ ≤ Real.exp (2 * L ^ (0.497 : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hJ : (concreteJ L : ℝ) ≤ L ^ (0.495 : ℝ) :=
                Nat.floor_le (Real.rpow_nonneg (le_of_lt hL0) _)
              have hcr : (((S ∩ omega27Band N L i).erase (choice i)).card : ℝ) ≤ L ^ (0.495 : ℝ) :=
                (by exact_mod_cast hcard_er : _ ≤ (concreteJ L : ℝ)).trans hJ
              have hpow : L ^ (0.495 : ℝ) * L ^ (0.002 : ℝ) = L ^ (0.497 : ℝ) := by
                rw [← Real.rpow_add hL0]; norm_num
              calc
                _ ≤ L ^ (0.495 : ℝ) * (2 * L ^ (0.002 : ℝ)) := mul_le_mul_of_nonneg_right hcr (by positivity)
                _ = 2 * L ^ (0.497 : ℝ) := by rw [← hpow]; ring
    rw [Nat.cast_prod]
    calc
      ∏ i : Fin 26, ((∏ q ∈ (S ∩ omega27Band N L i).erase (choice i), q : ℕ) : ℝ)
          ≤ ∏ _i : Fin 26, Real.exp (2 * L ^ (0.497 : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hband i)
      _ = Real.exp (52 * L ^ (0.497 : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; congr 1; norm_num; ring
  let gd := concreteGoodStateData N L Y hP_disj hV_pos hY S
  have ht1 := concreteGoodStateData_boundaryBudget_term1_le hL1 hY hY1 hY_hi hP_disj hV_pos S hDcard hD_abs
  have ht2 :
      ((∑ I ∈ (Finset.univ : Finset (Finset (Fin 26))).erase ∅,
        ∑ t ∈ gd.Tf I, ∑ p2 ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p2 => p2.1 ≠ p2.2),
          4 * (Nat.ceil (|(((p2.1 - p2.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) + 3) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ 26 * (10000 * Real.exp (314 * L ^ (0.497 : ℝ))) := by
    rw [Nat.cast_sum]
    have hcard_er : (((Finset.univ : Finset (Finset (Fin 26))).erase ∅).card : ℝ) ≤ (2 : ℝ) ^ 26 := by
      have h1 : ((Finset.univ : Finset (Finset (Fin 26))).erase ∅).card ≤ 2 ^ 26 := by
        calc
          _ ≤ (Finset.univ : Finset (Finset (Fin 26))).card := Finset.card_le_card (Finset.erase_subset _ _)
          _ = 2 ^ 26 := by simp
      exact_mod_cast h1
    calc
      _ ≤ ∑ _I ∈ (Finset.univ : Finset (Finset (Fin 26))).erase ∅, (10000 * Real.exp (314 * L ^ (0.497 : ℝ))) :=
            Finset.sum_le_sum (fun I _ =>
              concreteGoodStateData_boundaryBudget_term2_I_le hL1 hY hP_disj hV_pos S hDcard hD_abs I)
      _ = (((Finset.univ : Finset (Finset (Fin 26))).erase ∅).card : ℝ) *
            (10000 * Real.exp (314 * L ^ (0.497 : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ 26 * (10000 * Real.exp (314 * L ^ (0.497 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_er (by positivity)
  have hsum_cast : (gd.boundaryBudget : ℝ) ≤
      5000 * Real.exp (157 * L ^ (0.497 : ℝ)) + (2 : ℝ) ^ 26 * (10000 * Real.exp (314 * L ^ (0.497 : ℝ))) := by
    unfold GoodStateData.boundaryBudget; rw [Nat.cast_add]; linarith
  have hexp_157 : Real.exp (157 * L ^ (0.497 : ℝ)) ≤ Real.exp (314 * L ^ (0.497 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)])
  have hconst_le : 5000 + (2 : ℝ) ^ 26 * 10000 ≤ Real.exp (L ^ (0.497 : ℝ)) := by
    have h1 : 5000 + (2 : ℝ) ^ 26 * 10000 ≤ L ^ (0.497 : ℝ) := by linarith
    exact h1.trans (by linarith [Real.add_one_le_exp (L ^ (0.497 : ℝ))])
  calc
    (gd.boundaryBudget : ℝ)
        ≤ (5000 + (2 : ℝ) ^ 26 * 10000) * Real.exp (314 * L ^ (0.497 : ℝ)) := by nlinarith
    _ ≤ Real.exp (L ^ (0.497 : ℝ)) * Real.exp (314 * L ^ (0.497 : ℝ)) :=
          mul_le_mul_of_nonneg_right hconst_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (315 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (390 * L ^ (0.497 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)])

/-- Concrete compatible prime-edge choice: for each band `i ∈ Fin 26`, an ordered `(J + 2)`-tuple
of distinct primes `(q_0, ..., q_{J-1}, q_J, q_{J+1})` in `omega27Band N L i`, where
`q_0, ..., q_{J-1}` form the shared divisor `D`, `q_J` forms `b`, and `q_{J+1}` forms `a`. -/
def ConcreteEdgeList (N : ℕ) (L : ℝ) (J : ℕ) : Type :=
  { q : Fin 26 → Fin (J + 2) → ℕ // ∀ i : Fin 26, (∀ j, q i j ∈ omega27Band N L i) ∧ Function.Injective (q i) }

noncomputable instance concreteEdgeListFintype (N : ℕ) (L : ℝ) (J : ℕ) :
    Fintype (ConcreteEdgeList N L J) := by
  classical
  let big : Finset (Fin 26 → Fin (J + 2) → ℕ) :=
    Fintype.piFinset (fun i : Fin 26 => Fintype.piFinset (fun _ : Fin (J + 2) => omega27Band N L i))
  exact
    { elems := Finset.subtype
        (fun q : Fin 26 → Fin (J + 2) → ℕ =>
          ∀ i : Fin 26, (∀ j, q i j ∈ omega27Band N L i) ∧ Function.Injective (q i)) big
      complete := fun x => by
        have hx : x.1 ∈ big := by
          simp only [big, Fintype.mem_piFinset]
          exact fun i j => (x.2 i).1 j
        exact Finset.mem_subtype.mpr hx }

/-- Shared prime product `D(ℓ) = ∏_{i, j < J} q_{i, j}`. -/
def edgeD {N : ℕ} {L : ℝ} {J : ℕ} (ℓ : ConcreteEdgeList N L J) : ℕ :=
  ∏ i : Fin 26, ∏ j : Fin J, ℓ.1 i ⟨j.1, by omega⟩

/-- Departing prime product `b(ℓ) = ∏_i q_{i, J}`. -/
def edgeB {N : ℕ} {L : ℝ} {J : ℕ} (ℓ : ConcreteEdgeList N L J) : ℕ :=
  ∏ i : Fin 26, ℓ.1 i ⟨J, by omega⟩

/-- Entering prime product `a(ℓ) = ∏_i q_{i, J + 1}`. -/
def edgeA {N : ℕ} {L : ℝ} {J : ℕ} (ℓ : ConcreteEdgeList N L J) : ℕ :=
  ∏ i : Fin 26, ℓ.1 i ⟨J + 1, by omega⟩

/-- Unordered root prime set `{q_{i, j} : i : Fin 26, 0 ≤ j ≤ J}` of an edge list. -/
def edgeRootPrimes {N : ℕ} {L : ℝ} {J : ℕ} (ℓ : ConcreteEdgeList N L J) : Finset ℕ :=
  Finset.univ.biUnion (fun i : Fin 26 => Finset.univ.image (fun j : Fin (J + 1) => ℓ.1 i ⟨j.1, by omega⟩))

/-- Concrete dyadic edge list set `d₀ ≤ D(ℓ) < 2 * d₀`. -/
def concreteEdgeLists (N : ℕ) (L d₀ : ℝ) : Finset (ConcreteEdgeList N L (concreteJ L)) := by
  classical
  exact (Finset.univ : Finset (ConcreteEdgeList N L (concreteJ L))).filter
    (fun ℓ => d₀ ≤ (edgeD ℓ : ℝ) ∧ (edgeD ℓ : ℝ) < 2 * d₀)

/-- Concrete dyadic edge weight `(d₀ / D(ℓ)) * ∏_i (V_i^N)^{-(J + 2)}` (`paper/main.tex` line 701). -/
def concreteEdgeWeight (N : ℕ) (L d₀ : ℝ) (ℓ : ConcreteEdgeList N L (concreteJ L)) : ℝ :=
  (d₀ / (edgeD ℓ : ℝ)) * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 2)

/-- Concrete `t'`-box `[-⌊5 Y⌋, ⌊5 Y⌋]` supporting `concretePsi1 (t' / Y)` (`R_ψ₁ = 5`). -/
def concreteEdgeTbox (Y : ℝ) : Finset ℤ :=
  Finset.Icc (-(Nat.floor (5 * Y) : ℤ)) (Nat.floor (5 * Y) : ℤ)

/-- Concrete `h`-box `[-⌊544 U V / N⌋ - 16, ⌊544 U V / N⌋ + 16]` containing all feasible targets. -/
def concreteEdgeHbox (N : ℕ) (U V : ℝ) : Finset ℤ :=
  Finset.Icc (-((Nat.floor (544 * U * V / (N : ℝ)) : ℤ) + 16))
    ((Nat.floor (544 * U * V / (N : ℝ)) : ℤ) + 16)

/-- General concrete one-edge weighted failing-root sum (normalized by `U * V = d₀ * X * Y`)
appearing on the LHS of `Proposition45OneEdge.oneEdge_weighted_root_sum_bound`. -/
def concreteOneEdgeWeightedSum (N : ℕ) (U V d₀ Y L : ℝ)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y)
    (ψ₁ : ℝ → ℝ) (shift_of : ConcreteEdgeList N L (concreteJ L) → ℤ) : ℝ :=
  ∑ ℓ ∈ concreteEdgeLists N L d₀, concreteEdgeWeight N L d₀ ℓ *
    ∑ t' ∈ concreteEdgeTbox Y,
      ∑ h ∈ (concreteEdgeHbox N U V).filter (fun h => Nat.Coprime h.natAbs ((edgeD ℓ : ℤ) * t').natAbs),
        (|ψ₁ ((t' : ℝ) / Y)| *
          ((if t' = shift_of ℓ then (1 : ℝ) else 0) + |concreteKmaj L Y (t' - shift_of ℓ)|)) *
        (((oneEdgeFailRoots U V N (edgeD ℓ) (edgeA ℓ) (edgeB ℓ) h ((edgeD ℓ : ℤ) * t')
          (concreteGoodStateData N L Y hP_disj hV_pos hY (edgeRootPrimes ℓ))).card : ℝ) / (U * V))

/-- Concrete direct one-edge failing-root sum (`ψ₁(t'/Y)`, shift `b - a`). -/
def concreteOneEdgeDirectSum (N : ℕ) (U V d₀ Y L : ℝ)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y) : ℝ :=
  concreteOneEdgeWeightedSum N U V d₀ Y L hP_disj hV_pos hY concretePsi1
    (fun ℓ => (edgeB ℓ : ℤ) - (edgeA ℓ : ℤ))

/-- Concrete adjoint one-edge failing-root sum (`ψ₁(-t'/Y)`, rerooted at `Q` so `b_ℓ` is the root
prime product and `a_ℓ` is the target prime product, giving shift `b_ℓ - a_ℓ`). -/
def concreteOneEdgeAdjointSum (N : ℕ) (U V d₀ Y L : ℝ)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y) : ℝ :=
  concreteOneEdgeWeightedSum N U V d₀ Y L hP_disj hV_pos hY (fun t => concretePsi1 (-t))
    (fun ℓ => (edgeB ℓ : ℤ) - (edgeA ℓ : ℤ))

/-- Helper: `edgeD ℓ * edgeA ℓ * edgeB ℓ = ∏ i : Fin 26, ∏ j : Fin (J + 2), ℓ.1 i j`,
together with its squarefreeness, coprimality to `N`, and exact prime-factor product. -/
private lemma concreteEdgeList_prod_props {N J : ℕ} {L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (ℓ : ConcreteEdgeList N L J) :
    edgeD ℓ * edgeA ℓ * edgeB ℓ = ∏ i : Fin 26, ∏ j : Fin (J + 2), ℓ.1 i j ∧
    Squarefree (edgeD ℓ * edgeA ℓ * edgeB ℓ) ∧
    Nat.Coprime (edgeD ℓ * edgeA ℓ * edgeB ℓ) N ∧
    (∏ p ∈ (edgeD ℓ * edgeA ℓ * edgeB ℓ).primeFactors, ((p : ℝ) + 1)) =
      ∏ i : Fin 26, ∏ j : Fin (J + 2), ((ℓ.1 i j : ℝ) + 1) := by
  have heq : edgeD ℓ * edgeA ℓ * edgeB ℓ = ∏ i : Fin 26, ∏ j : Fin (J + 2), ℓ.1 i j := by
    unfold edgeD edgeA edgeB
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have h0 : (∏ j : Fin J, ℓ.1 i ⟨j.1, by omega⟩) = ∏ j : Fin J, ℓ.1 i j.castSucc.castSucc :=
      Finset.prod_congr rfl (fun j _ => by congr 1)
    have h1 : ℓ.1 i ⟨J, by omega⟩ = ℓ.1 i (Fin.last J).castSucc := by congr 1
    have h2 : ℓ.1 i ⟨J + 1, by omega⟩ = ℓ.1 i (Fin.last (J + 1)) := by congr 1
    rw [h0, h1, h2]; ring
  let g : Fin 26 × Fin (J + 2) → ℕ := fun ij => ℓ.1 ij.1 ij.2
  have hg_inj : Function.Injective g := by
    intro ij₁ ij₂ h
    have hval : ℓ.1 ij₁.1 ij₁.2 = ℓ.1 ij₂.1 ij₂.2 := h
    have hi : ij₁.1 = ij₂.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (hP_disj hne) ((ℓ.2 ij₁.1).1 ij₁.2) (hval ▸ (ℓ.2 ij₂.1).1 ij₂.2)
    cases ij₁ with | mk i₁ j₁ =>
    cases ij₂ with | mk i₂ j₂ =>
    dsimp only at hi hval; subst hi
    have hj : j₁ = j₂ := (ℓ.2 i₁).2 hval
    subst hj; rfl
  have hg_prime : ∀ ij, Nat.Prime (g ij) := fun ij => (mem_omega27Band_iff.mp ((ℓ.2 ij.1).1 ij.2)).1
  have hg_cop : ∀ ij, Nat.Coprime (g ij) N := fun ij =>
    (hg_prime ij).coprime_iff_not_dvd.mpr (mem_omega27Band_iff.mp ((ℓ.2 ij.1).1 ij.2)).2.1
  let S : Finset ℕ := (Finset.univ : Finset (Fin 26 × Fin (J + 2))).image g
  have hprod_S : edgeD ℓ * edgeA ℓ * edgeB ℓ = ∏ p ∈ S, p := by
    rw [heq]
    change ∏ i : Fin 26, ∏ j : Fin (J + 2), g (i, j) = ∏ p ∈ S, p
    rw [← Fintype.prod_prod_type]
    symm
    exact Finset.prod_image (fun x _ y _ h => hg_inj h)
  have hS_prime : ∀ p ∈ S, Nat.Prime p := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨ij, _, rfl⟩; exact hg_prime ij
  have hsq : Squarefree (edgeD ℓ * edgeA ℓ * edgeB ℓ) := by
    rw [hprod_S]
    have hsq_aux : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) → Squarefree (∏ p ∈ T, p) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hps ih =>
        intro hT
        rw [Finset.prod_insert hps]
        have hp : Nat.Prime p := hT p (Finset.mem_insert_self p s)
        have hs : Squarefree (∏ q ∈ s, q) := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
        have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right (fun q hq =>
            (Nat.coprime_primes hp (hT q (Finset.mem_insert_of_mem hq))).mpr (fun h => hps (h ▸ hq)))
        exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hs⟩
    exact hsq_aux S hS_prime
  have hcopN : Nat.Coprime (edgeD ℓ * edgeA ℓ * edgeB ℓ) N := by
    rw [heq]
    exact Nat.Coprime.prod_left (fun i _ => Nat.Coprime.prod_left (fun j _ => hg_cop (i, j)))
  have hpf_eq : (edgeD ℓ * edgeA ℓ * edgeB ℓ).primeFactors = S := by
    rw [hprod_S]
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      rcases Prime.exists_mem_finset_dvd hp.prime hdvd with ⟨q, hqS, hpq⟩
      have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS_prime q hqS)).mp hpq
      rwa [hqp]
    · intro hpS
      refine ⟨hS_prime p hpS, Finset.dvd_prod_of_mem _ hpS,
        ne_of_gt (Finset.prod_pos (fun q hq => (hS_prime q hq).pos))⟩
  have hpf_prod : (∏ p ∈ (edgeD ℓ * edgeA ℓ * edgeB ℓ).primeFactors, ((p : ℝ) + 1)) =
      ∏ i : Fin 26, ∏ j : Fin (J + 2), ((ℓ.1 i j : ℝ) + 1) := by
    rw [hpf_eq, Finset.prod_image (fun x _ y _ h => hg_inj h), Fintype.prod_prod_type]
  exact ⟨heq, hsq, hcopN, hpf_prod⟩

/-- Helper: concrete edge-list product and reciprocal-weight envelopes. -/
private lemma concreteEdgeLists_prod_and_recip {N : ℕ} {d₀ L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (hd0_pos : 0 < d₀) (hL_ge1 : 1 ≤ L) (hJ2_le : ((concreteJ L + 2 : ℕ) : ℝ) ≤ 3 * L ^ (0.495 : ℝ)) :
    (∀ ℓ ∈ concreteEdgeLists N L d₀, ((edgeD ℓ * edgeA ℓ * edgeB ℓ : ℕ) : ℝ) ≤ Real.exp (156 * L ^ (0.497 : ℝ))) ∧
    (∑ ℓ ∈ concreteEdgeLists N L d₀,
      concreteEdgeWeight N L d₀ ℓ / ∏ p ∈ (edgeD ℓ * edgeA ℓ * edgeB ℓ).primeFactors, ((p : ℝ) + 1) ≤ 1) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hSle : ∀ ℓ ∈ concreteEdgeLists N L d₀, ((edgeD ℓ * edgeA ℓ * edgeB ℓ : ℕ) : ℝ) ≤ Real.exp (156 * L ^ (0.497 : ℝ)) := by
    intro ℓ _
    rw [(concreteEdgeList_prod_props hP_disj ℓ).1]; push_cast
    have hband : ∀ i : Fin 26, (∏ j : Fin (concreteJ L + 2), (ℓ.1 i j : ℝ)) ≤ Real.exp (6 * L ^ (0.497 : ℝ)) := by
      intro i
      calc
        _ ≤ ∏ _j : Fin (concreteJ L + 2), Real.exp (2 * L ^ (0.002 : ℝ)) :=
              Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
                (fun j _ => (omega27Band_prime_and_card_le hL_ge1 i).1 _ ((ℓ.2 i).1 j))
        _ = Real.exp (((concreteJ L + 2 : ℕ) : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        _ ≤ Real.exp (6 * L ^ (0.497 : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hp : L ^ (0.495 : ℝ) * L ^ (0.002 : ℝ) = L ^ (0.497 : ℝ) := by
                rw [← Real.rpow_add hL0]; norm_num
              calc
                _ ≤ (3 * L ^ (0.495 : ℝ)) * (2 * L ^ (0.002 : ℝ)) := mul_le_mul_of_nonneg_right hJ2_le (by positivity)
                _ = 6 * L ^ (0.497 : ℝ) := by rw [← hp]; ring
    calc
      _ ≤ ∏ _i : Fin 26, Real.exp (6 * L ^ (0.497 : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (fun i _ => hband i)
      _ = Real.exp (156 * L ^ (0.497 : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; congr 1; norm_num; ring
  have hrecip : ∑ ℓ ∈ concreteEdgeLists N L d₀,
      concreteEdgeWeight N L d₀ ℓ / ∏ p ∈ (edgeD ℓ * edgeA ℓ * edgeB ℓ).primeFactors, ((p : ℝ) + 1) ≤ 1 := by
    have hVprod_nn : 0 ≤ ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 2) :=
      Finset.prod_nonneg (fun i _ => pow_nonneg (inv_nonneg.mpr (le_of_lt (hV_pos i))) _)
    have hterm : ∀ ℓ ∈ concreteEdgeLists N L d₀,
        concreteEdgeWeight N L d₀ ℓ / ∏ p ∈ (edgeD ℓ * edgeA ℓ * edgeB ℓ).primeFactors, ((p : ℝ) + 1) ≤
          ∏ i : Fin 26, ∏ j : Fin (concreteJ L + 2), (omega27BandMass N L i * (ℓ.1 i j : ℝ))⁻¹ := by
      intro ℓ hℓ
      have hd_ge : d₀ ≤ (edgeD ℓ : ℝ) := (Finset.mem_filter.mp hℓ).2.1
      have hd_pos : (0 : ℝ) < (edgeD ℓ : ℝ) := lt_of_lt_of_le hd0_pos hd_ge
      have hd_div : d₀ / (edgeD ℓ : ℝ) ≤ 1 := (div_le_one hd_pos).mpr hd_ge
      rw [(concreteEdgeList_prod_props hP_disj ℓ).2.2.2]
      have hden_ge : (∏ i : Fin 26, ∏ j : Fin (concreteJ L + 2), (ℓ.1 i j : ℝ)) ≤
          ∏ i : Fin 26, ∏ j : Fin (concreteJ L + 2), ((ℓ.1 i j : ℝ) + 1) :=
        Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
          (fun i _ => Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j _ => by linarith))
      have hden_pos : 0 < ∏ i : Fin 26, ∏ j : Fin (concreteJ L + 2), (ℓ.1 i j : ℝ) :=
        Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => by
          exact_mod_cast (mem_omega27Band_iff.mp ((ℓ.2 i).1 j)).1.pos))
      unfold concreteEdgeWeight
      calc
        ((d₀ / (edgeD ℓ : ℝ)) * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 2)) /
            ∏ i : Fin 26, ∏ j : Fin (concreteJ L + 2), ((ℓ.1 i j : ℝ) + 1)
            ≤ (1 * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 2)) /
                ∏ i : Fin 26, ∏ j : Fin (concreteJ L + 2), (ℓ.1 i j : ℝ) :=
              div_le_div₀ (mul_nonneg zero_le_one hVprod_nn)
                (mul_le_mul_of_nonneg_right hd_div hVprod_nn) hden_pos hden_ge
        _ = ∏ i : Fin 26, ∏ j : Fin (concreteJ L + 2), (omega27BandMass N L i * (ℓ.1 i j : ℝ))⁻¹ := by
              rw [one_mul, div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl (fun i _ => ?_)
              rw [← Finset.prod_inv_distrib,
                show (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 2) =
                  ∏ _j : Fin (concreteJ L + 2), (omega27BandMass N L i)⁻¹ by simp]
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl (fun j _ => by rw [mul_inv])
    let fullSet : Finset (∀ i : Fin 26, Fin (concreteJ L + 2) → ℕ) :=
      Fintype.piFinset (fun i : Fin 26 => Fintype.piFinset (fun _ : Fin (concreteJ L + 2) => omega27Band N L i))
    have hinj : Set.InjOn (Subtype.val : ConcreteEdgeList N L (concreteJ L) → _)
        (concreteEdgeLists N L d₀ : Set (ConcreteEdgeList N L (concreteJ L))) :=
      fun _ _ _ _ h => Subtype.ext h
    have hsub : (concreteEdgeLists N L d₀).image Subtype.val ⊆ fullSet := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨ℓ, _, rfl⟩
      rw [Fintype.mem_piFinset]; intro i; rw [Fintype.mem_piFinset]; intro j; exact (ℓ.2 i).1 j
    calc
      _ ≤ ∑ ℓ ∈ concreteEdgeLists N L d₀,
            ∏ i : Fin 26, ∏ j : Fin (concreteJ L + 2), (omega27BandMass N L i * (ℓ.1 i j : ℝ))⁻¹ :=
            Finset.sum_le_sum hterm
      _ = ∑ f ∈ (concreteEdgeLists N L d₀).image Subtype.val,
            ∏ i : Fin 26, ∏ j : Fin (concreteJ L + 2), (omega27BandMass N L i * (f i j : ℝ))⁻¹ := by
            rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]; rfl
      _ ≤ ∑ f ∈ fullSet,
            ∏ i : Fin 26, ∏ j : Fin (concreteJ L + 2), (omega27BandMass N L i * (f i j : ℝ))⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
              Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ =>
                inv_nonneg.mpr (mul_nonneg (le_of_lt (hV_pos i)) (Nat.cast_nonneg _)))))
      _ = 1 := sum_piFinset_band_inv_eq_one (concreteJ L + 2) hV_pos
  exact ⟨hSle, hrecip⟩

/-- Helper: concrete edge-list total weight envelope `∑ w_list ≤ exp(240 * L^0.497)`. -/
private lemma concreteEdgeLists_weight_sum_le {N : ℕ} {d₀ L : ℝ}
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (hmass : ∀ i : Fin 26, 1 / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1)
    (hd0_pos : 0 < d₀) (hL_ge1 : 1 ≤ L) (hJ2_le : ((concreteJ L + 2 : ℕ) : ℝ) ≤ 3 * L ^ (0.495 : ℝ)) :
    ∑ ℓ ∈ concreteEdgeLists N L d₀, concreteEdgeWeight N L d₀ ℓ ≤ Real.exp (240 * L ^ (0.497 : ℝ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hterm : ∀ ℓ ∈ concreteEdgeLists N L d₀,
      concreteEdgeWeight N L d₀ ℓ ≤ Real.exp (78 * L ^ (0.497 : ℝ)) := by
    intro ℓ hℓ
    have hd_ge : d₀ ≤ (edgeD ℓ : ℝ) := (Finset.mem_filter.mp hℓ).2.1
    have hd_div : d₀ / (edgeD ℓ : ℝ) ≤ 1 := (div_le_one (lt_of_lt_of_le hd0_pos hd_ge)).mpr hd_ge
    have hVinv : ∀ i : Fin 26, (omega27BandMass N L i)⁻¹ ≤ 2 := fun i => by
      rw [inv_le_comm₀ (hV_pos i) (by norm_num : (0 : ℝ) < 2)]
      simpa only [one_div] using (hmass i).1
    have h2e : (2 : ℝ) ≤ Real.exp (L ^ (0.002 : ℝ)) := by
      have := Real.one_le_rpow hL_ge1 (by norm_num : (0 : ℝ) ≤ 0.002)
      linarith [Real.add_one_le_exp (L ^ (0.002 : ℝ))]
    unfold concreteEdgeWeight
    calc
      (d₀ / (edgeD ℓ : ℝ)) * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 2)
          ≤ 1 * ∏ _i : Fin 26, (2 : ℝ) ^ (concreteJ L + 2) :=
            mul_le_mul hd_div (Finset.prod_le_prod (fun i _ => pow_nonneg (inv_nonneg.mpr (le_of_lt (hV_pos i))) _)
              (fun i _ => pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt (hV_pos i))) (hVinv i) _))
              (Finset.prod_nonneg (fun i _ => pow_nonneg (inv_nonneg.mpr (le_of_lt (hV_pos i))) _)) zero_le_one
      _ ≤ ∏ _i : Fin 26, (Real.exp (L ^ (0.002 : ℝ))) ^ (concreteJ L + 2) := by
            rw [one_mul]
            exact Finset.prod_le_prod (fun _ _ => pow_nonneg (by norm_num) _)
              (fun _ _ => pow_le_pow_left₀ (by norm_num) h2e _)
      _ = Real.exp (26 * ((concreteJ L + 2 : ℕ) : ℝ) * L ^ (0.002 : ℝ)) := by
            simp only [← Real.exp_nat_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1; push_cast; ring
      _ ≤ Real.exp (78 * L ^ (0.497 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hp : L ^ (0.495 : ℝ) * L ^ (0.002 : ℝ) = L ^ (0.497 : ℝ) := by
              rw [← Real.rpow_add hL0]; norm_num
            calc
              _ ≤ 26 * (3 * L ^ (0.495 : ℝ)) * L ^ (0.002 : ℝ) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ2_le (by norm_num)) (by positivity)
              _ = 78 * L ^ (0.497 : ℝ) := by rw [← hp]; ring
  have hcard_L : ((concreteEdgeLists N L d₀).card : ℝ) ≤ Real.exp (156 * L ^ (0.497 : ℝ)) := by
    let fullSet : Finset (∀ i : Fin 26, Fin (concreteJ L + 2) → ℕ) :=
      Fintype.piFinset (fun i : Fin 26 => Fintype.piFinset (fun _ : Fin (concreteJ L + 2) => omega27Band N L i))
    have hinj : Set.InjOn (Subtype.val : ConcreteEdgeList N L (concreteJ L) → _)
        (concreteEdgeLists N L d₀ : Set (ConcreteEdgeList N L (concreteJ L))) :=
      fun _ _ _ _ h => Subtype.ext h
    have hsub : (concreteEdgeLists N L d₀).image Subtype.val ⊆ fullSet := by
      intro f hf; rcases Finset.mem_image.mp hf with ⟨ℓ, _, rfl⟩
      rw [Fintype.mem_piFinset]; intro i; rw [Fintype.mem_piFinset]; intro j; exact (ℓ.2 i).1 j
    have hcn : (concreteEdgeLists N L d₀).card ≤ ∏ i : Fin 26, (omega27Band N L i).card ^ (concreteJ L + 2) := by
      calc
        (concreteEdgeLists N L d₀).card = ((concreteEdgeLists N L d₀).image Subtype.val).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ fullSet.card := Finset.card_le_card hsub
        _ = ∏ i : Fin 26, (omega27Band N L i).card ^ (concreteJ L + 2) := by
          dsimp only [fullSet]; rw [Fintype.card_piFinset]
          refine Finset.prod_congr rfl (fun i _ => by rw [Fintype.card_piFinset]; simp)
    have hcr : ((concreteEdgeLists N L d₀).card : ℝ) ≤
        ∏ i : Fin 26, ((omega27Band N L i).card : ℝ) ^ (concreteJ L + 2) := by exact_mod_cast hcn
    calc
      ((concreteEdgeLists N L d₀).card : ℝ)
          ≤ ∏ _i : Fin 26, (Real.exp (2 * L ^ (0.002 : ℝ))) ^ (concreteJ L + 2) :=
            hcr.trans (Finset.prod_le_prod (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
              (fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (omega27Band_prime_and_card_le hL_ge1 i).2 _))
      _ = Real.exp (26 * ((concreteJ L + 2 : ℕ) : ℝ) * (2 * L ^ (0.002 : ℝ))) := by
            simp only [← Real.exp_nat_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1; push_cast; ring
      _ ≤ Real.exp (156 * L ^ (0.497 : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hp : L ^ (0.495 : ℝ) * L ^ (0.002 : ℝ) = L ^ (0.497 : ℝ) := by
              rw [← Real.rpow_add hL0]; norm_num
            calc
              _ ≤ 26 * (3 * L ^ (0.495 : ℝ)) * (2 * L ^ (0.002 : ℝ)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ2_le (by norm_num)) (by positivity)
              _ = 156 * L ^ (0.497 : ℝ) := by rw [← hp]; ring
  calc
    ∑ ℓ ∈ concreteEdgeLists N L d₀, concreteEdgeWeight N L d₀ ℓ
        ≤ ∑ _ℓ ∈ concreteEdgeLists N L d₀, Real.exp (78 * L ^ (0.497 : ℝ)) := Finset.sum_le_sum hterm
    _ = ((concreteEdgeLists N L d₀).card : ℝ) * Real.exp (78 * L ^ (0.497 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (156 * L ^ (0.497 : ℝ)) * Real.exp (78 * L ^ (0.497 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_L (le_of_lt (Real.exp_pos _))
    _ = Real.exp (234 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (240 * L ^ (0.497 : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)])

/-- Helper: cardinalities of `concreteEdgeTbox Y` and `concreteEdgeHbox N U V`. -/
private lemma concreteEdgeBoxes_cards {N : ℕ} (hN : 1 ≤ N) {U V d₀ X Y L C_X : ℝ}
    (hL_ge1 : 1 ≤ L) (hU_pos : 0 < U) (hV_pos : 0 < V)
    (hY : 0 < Y) (hY1 : 1 ≤ Y) (hY_hi : Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)))
    (hd0_pos : 0 < d₀) (hd0_le : d₀ ≤ Real.exp (52 * L ^ (0.497 : ℝ)))
    (hUV_eq : U * V = d₀ * X * Y) (hX_le : X ≤ C_X * (N : ℝ))
    (h544_CX : 544 * C_X ≤ L ^ (0.497 : ℝ)) (hCX : 1 ≤ C_X) :
    ((concreteEdgeTbox Y).card : ℝ) ≤ Real.exp (54 * L ^ (0.497 : ℝ)) ∧
    ((concreteEdgeHbox N U V).card : ℝ) ≤ Real.exp (107 * L ^ (0.497 : ℝ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hL002_le : L ^ (0.002 : ℝ) ≤ L ^ (0.497 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
  have hTcard : ((concreteEdgeTbox Y).card : ℝ) ≤ Real.exp (54 * L ^ (0.497 : ℝ)) := by
    unfold concreteEdgeTbox
    rw [Int.card_Icc]
    have hnn : 0 ≤ (Nat.floor (5 * Y) : ℤ) + 1 - -(Nat.floor (5 * Y) : ℤ) := by omega
    have hcast : (((Nat.floor (5 * Y) : ℤ) + 1 - -(Nat.floor (5 * Y) : ℤ)).toNat : ℤ) =
        2 * (Nat.floor (5 * Y) : ℤ) + 1 := by rw [Int.toNat_of_nonneg hnn]; ring
    have hcr : ((((Nat.floor (5 * Y) : ℤ) + 1 - -(Nat.floor (5 * Y) : ℤ)).toNat : ℕ) : ℝ) =
        2 * ((Nat.floor (5 * Y) : ℕ) : ℝ) + 1 := by
      rw [← Int.cast_natCast, hcast]; push_cast; ring
    rw [hcr]
    have h1 : 2 * ((Nat.floor (5 * Y) : ℕ) : ℝ) + 1 ≤ 11 * Y := by
      have := Nat.floor_le (show 0 ≤ 5 * Y by positivity); linarith
    have h11 : (11 : ℝ) ≤ Real.exp (2 * L ^ (0.497 : ℝ)) := by
      have h1 : 544 ≤ L ^ (0.497 : ℝ) := by nlinarith only [h544_CX, hCX]
      linarith only [h1, Real.add_one_le_exp (2 * L ^ (0.497 : ℝ))]
    calc
      2 * ((Nat.floor (5 * Y) : ℕ) : ℝ) + 1 ≤ 11 * Y := h1
      _ ≤ Real.exp (2 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ)) :=
            mul_le_mul h11 (hY_hi.trans (Real.exp_le_exp.mpr (by linarith))) (by linarith) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (54 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hHcard : ((concreteEdgeHbox N U V).card : ℝ) ≤ Real.exp (107 * L ^ (0.497 : ℝ)) := by
    have hKmax_le : ((Nat.floor (544 * U * V / (N : ℝ)) : ℕ) : ℝ) ≤ Real.exp (105 * L ^ (0.497 : ℝ)) := by
      have h544_exp : 544 * C_X ≤ Real.exp (L ^ (0.497 : ℝ)) :=
        h544_CX.trans (by linarith [Real.add_one_le_exp (L ^ (0.497 : ℝ))])
      have hXN : X / (N : ℝ) ≤ C_X := (div_le_iff₀ hN_pos).mpr hX_le
      calc
        ((Nat.floor (544 * U * V / (N : ℝ)) : ℕ) : ℝ)
            ≤ 544 * U * V / (N : ℝ) := Nat.floor_le (by positivity)
        _ = 544 * (X / (N : ℝ)) * (d₀ * Y) := by rw [mul_assoc 544 U V, hUV_eq]; ring
        _ ≤ (544 * C_X) * (Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.002 : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hXN (by norm_num))
                (mul_le_mul hd0_le hY_hi (le_of_lt hY) (le_of_lt (Real.exp_pos _)))
                (by positivity) (by positivity)
        _ ≤ Real.exp (L ^ (0.497 : ℝ)) * (Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ))) :=
              mul_le_mul h544_exp (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)))
                (by positivity) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (105 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    unfold concreteEdgeHbox
    rw [Int.card_Icc]
    set K := Nat.floor (544 * U * V / (N : ℝ))
    have hnn : 0 ≤ ((K : ℤ) + 16) + 1 - -((K : ℤ) + 16) := by omega
    have hcast : ((((K : ℤ) + 16) + 1 - -((K : ℤ) + 16)).toNat : ℤ) = 2 * (K : ℤ) + 33 := by
      rw [Int.toNat_of_nonneg hnn]; ring
    have hcr : (((((K : ℤ) + 16) + 1 - -((K : ℤ) + 16)).toNat : ℕ) : ℝ) = 2 * (K : ℝ) + 33 := by
      rw [← Int.cast_natCast, hcast]; push_cast; ring
    rw [hcr]
    have h35 : (35 : ℝ) ≤ Real.exp (2 * L ^ (0.497 : ℝ)) := by linarith [Real.add_one_le_exp (2 * L ^ (0.497 : ℝ))]
    have h1e : (1 : ℝ) ≤ Real.exp (105 * L ^ (0.497 : ℝ)) := Real.one_le_exp (by positivity)
    calc
      2 * (K : ℝ) + 33 ≤ 35 * Real.exp (105 * L ^ (0.497 : ℝ)) := by linarith
      _ ≤ Real.exp (2 * L ^ (0.497 : ℝ)) * Real.exp (105 * L ^ (0.497 : ℝ)) :=
            mul_le_mul_of_nonneg_right h35 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (107 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  exact ⟨hTcard, hHcard⟩

/-- Helper: bounds the root-prime band count, `|D * t'|`, small-slope ratio `|D * t'| / M ≤ 1/32`,
and cube-tiling boundary envelope `B_env := exp(395 * L^0.497)` for every edge list `ℓ` and
`t' ∈ concreteEdgeTbox Y`. -/
private lemma concreteEdge_Dt_and_Benv_le {N : ℕ} {U V d₀ x Y L C_H : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (hL_ge1 : 1 ≤ L) (hY : 0 < Y) (hY1 : 1 ≤ Y) (hY_hi : Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)))
    (hx_exp : Real.exp L ≤ x) (hCH : 0 < C_H)
    (hd0_le : d₀ ≤ Real.exp (52 * L ^ (0.497 : ℝ)))
    (hU_pos : 0 < U) (hV_pos' : 0 < V) (hN_UV : (N : ℝ) ≤ C_H * U * V)
    (h100_le : 100 ≤ L ^ (0.497 : ℝ))
    (hBig_le : (2 : ℝ) ^ 26 * 200000 + 20000 * (C_H + 20) ≤ L ^ (0.497 : ℝ))
    (hL002_le : L ^ (0.002 : ℝ) ≤ L ^ (0.497 : ℝ))
    (h107 : 107 * L ^ (0.497 : ℝ) ≤ L / 8000)
    (hJ26_le : ((concreteJ L + 1 : ℕ) : ℝ) ^ 26 ≤ Real.exp (L ^ (0.497 : ℝ))) :
    (∀ ℓ : ConcreteEdgeList N L (concreteJ L), ∀ i : Fin 26,
      (edgeRootPrimes ℓ ∩ omega27Band N L i).card ≤ concreteJ L + 1) ∧
    (∀ ℓ ∈ concreteEdgeLists N L d₀, ∀ t' ∈ concreteEdgeTbox Y,
      |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| / (Nat.ceil (x ^ ((1 : ℝ) / 8000)) : ℝ) ≤ 1 / 32) ∧
    (∀ ℓ ∈ concreteEdgeLists N L d₀, ∀ t' ∈ concreteEdgeTbox Y,
      128 * (16 * |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| + 18) +
      1920 * (18 + 2 * |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| +
        (N : ℝ) * |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| / (U * V)) +
      15 * ((concreteGoodStateData N L Y hP_disj hV_pos hY (edgeRootPrimes ℓ)).boundaryBudget : ℝ) ≤
        Real.exp (395 * L ^ (0.497 : ℝ))) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hL497_nn : 0 ≤ L ^ (0.497 : ℝ) := Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)
  have hS_card : ∀ ℓ : ConcreteEdgeList N L (concreteJ L),
      ∀ i : Fin 26, (edgeRootPrimes ℓ ∩ omega27Band N L i).card ≤ concreteJ L + 1 := by
    intro ℓ i
    have hsub : edgeRootPrimes ℓ ∩ omega27Band N L i ⊆
        Finset.univ.image (fun j : Fin (concreteJ L + 1) => ℓ.1 i ⟨j.1, by omega⟩) := by
      intro q hq
      rcases Finset.mem_inter.mp hq with ⟨hq1, hq2⟩
      rcases Finset.mem_biUnion.mp hq1 with ⟨i', _, hqi'⟩
      rcases Finset.mem_image.mp hqi' with ⟨j, _, rfl⟩
      have hii' : i' = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj hne) ((ℓ.2 i').1 ⟨j.1, by omega⟩) hq2
      subst hii'
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hDt_le : ∀ ℓ ∈ concreteEdgeLists N L d₀, ∀ t' ∈ concreteEdgeTbox Y,
      |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| ≤ Real.exp (106 * L ^ (0.497 : ℝ)) := by
    intro ℓ hℓ t' ht'
    have hD_lt : (edgeD ℓ : ℝ) ≤ 2 * Real.exp (52 * L ^ (0.497 : ℝ)) := by
      linarith only [(Finset.mem_filter.mp hℓ).2.2, hd0_le]
    have ht_abs : |(t' : ℝ)| ≤ 5 * Real.exp (52 * L ^ (0.497 : ℝ)) := by
      rcases Finset.mem_Icc.mp ht' with ⟨hlo, hhi⟩
      have h1 : |(t' : ℝ)| ≤ ((Nat.floor (5 * Y) : ℕ) : ℝ) := by
        have : |t'| ≤ (Nat.floor (5 * Y) : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
        exact_mod_cast this
      calc
        |(t' : ℝ)| ≤ 5 * Y := h1.trans (Nat.floor_le (by positivity))
        _ ≤ 5 * Real.exp (52 * L ^ (0.002 : ℝ)) := mul_le_mul_of_nonneg_left hY_hi (by norm_num)
        _ ≤ 5 * Real.exp (52 * L ^ (0.497 : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hL002_le])) (by norm_num)
    have h10_le : (10 : ℝ) ≤ Real.exp (2 * L ^ (0.497 : ℝ)) := by
      linarith only [Real.add_one_le_exp (2 * L ^ (0.497 : ℝ)), h100_le]
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      (edgeD ℓ : ℝ) * |(t' : ℝ)|
          ≤ (2 * Real.exp (52 * L ^ (0.497 : ℝ))) * (5 * Real.exp (52 * L ^ (0.497 : ℝ))) :=
            mul_le_mul hD_lt ht_abs (abs_nonneg _) (by positivity)
      _ = 10 * (Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ))) := by ring
      _ ≤ Real.exp (2 * L ^ (0.497 : ℝ)) * (Real.exp (52 * L ^ (0.497 : ℝ)) * Real.exp (52 * L ^ (0.497 : ℝ))) :=
            mul_le_mul_of_nonneg_right h10_le (by positivity)
      _ = Real.exp (106 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsmall : ∀ ℓ ∈ concreteEdgeLists N L d₀, ∀ t' ∈ concreteEdgeTbox Y,
      |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| / (Nat.ceil (x ^ ((1 : ℝ) / 8000)) : ℝ) ≤ 1 / 32 := by
    intro ℓ hℓ t' ht'
    have hM_ge : Real.exp (L / 8000) ≤ (Nat.ceil (x ^ ((1 : ℝ) / 8000)) : ℝ) := by
      calc
        Real.exp (L / 8000) = (Real.exp L) ^ ((1 : ℝ) / 8000) := by rw [← Real.exp_mul]; congr 1; ring
        _ ≤ x ^ ((1 : ℝ) / 8000) := Real.rpow_le_rpow (le_of_lt (Real.exp_pos L)) hx_exp (by norm_num)
        _ ≤ (Nat.ceil (x ^ ((1 : ℝ) / 8000)) : ℝ) := Nat.le_ceil _
    have hM_pos : (0 : ℝ) < (Nat.ceil (x ^ ((1 : ℝ) / 8000)) : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hM_ge
    rw [div_le_iff₀ hM_pos]
    have h32_le : (32 : ℝ) * Real.exp (106 * L ^ (0.497 : ℝ)) ≤ Real.exp (L / 8000) := by
      have h32e : (32 : ℝ) ≤ Real.exp (L ^ (0.497 : ℝ)) := by
        linarith only [Real.add_one_le_exp (L ^ (0.497 : ℝ)), h100_le]
      calc
        (32 : ℝ) * Real.exp (106 * L ^ (0.497 : ℝ))
            ≤ Real.exp (L ^ (0.497 : ℝ)) * Real.exp (106 * L ^ (0.497 : ℝ)) :=
              mul_le_mul_of_nonneg_right h32e (le_of_lt (Real.exp_pos _))
        _ = Real.exp (107 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (L / 8000) := Real.exp_le_exp.mpr h107
    have h1 := hDt_le ℓ hℓ t' ht'
    linarith only [h1, h32_le, hM_ge]
  have hBenv_le : ∀ ℓ ∈ concreteEdgeLists N L d₀, ∀ t' ∈ concreteEdgeTbox Y,
      128 * (16 * |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| + 18) +
      1920 * (18 + 2 * |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| +
        (N : ℝ) * |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| / (U * V)) +
      15 * ((concreteGoodStateData N L Y hP_disj hV_pos hY (edgeRootPrimes ℓ)).boundaryBudget : ℝ) ≤
        Real.exp (395 * L ^ (0.497 : ℝ)) := by
    intro ℓ hℓ t' ht'
    have hN_div_UV : (N : ℝ) / (U * V) ≤ C_H :=
      (div_le_iff₀ (mul_pos hU_pos hV_pos')).mpr (by rw [← mul_assoc]; exact hN_UV)
    have hdt := hDt_le ℓ hℓ t' ht'
    have hterm_N : (N : ℝ) * |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| / (U * V) ≤
        C_H * Real.exp (106 * L ^ (0.497 : ℝ)) := by
      rw [mul_div_right_comm]
      exact mul_le_mul hN_div_UV hdt (abs_nonneg _) (le_of_lt hCH)
    have h106_le : Real.exp (106 * L ^ (0.497 : ℝ)) ≤ Real.exp (390 * L ^ (0.497 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith only [hL497_nn])
    have hterm_N' : (N : ℝ) * |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| / (U * V) ≤
        C_H * Real.exp (390 * L ^ (0.497 : ℝ)) :=
      hterm_N.trans (mul_le_mul_of_nonneg_left h106_le (le_of_lt hCH))
    have hbud := concreteGoodStateData_boundaryBudget_le hL_ge1 hY hY1 hY_hi hP_disj hV_pos
      (by linarith only [hBig_le, hCH]) hJ26_le (edgeRootPrimes ℓ) (hS_card ℓ)
    have h1_le : (1 : ℝ) ≤ Real.exp (390 * L ^ (0.497 : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by norm_num) hL497_nn)
    have hcoef_le : 128 * 34 + 1920 * (20 + C_H) + 15 ≤ Real.exp (L ^ (0.497 : ℝ)) := by
      have h1 : 128 * 34 + 1920 * (20 + C_H) + 15 ≤ L ^ (0.497 : ℝ) := by linarith only [hBig_le, hCH]
      exact h1.trans (by linarith only [Real.add_one_le_exp (L ^ (0.497 : ℝ))])
    have hcomb :
        128 * (16 * |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| + 18) +
        1920 * (18 + 2 * |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| +
          (N : ℝ) * |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| / (U * V)) +
        15 * ((concreteGoodStateData N L Y hP_disj hV_pos hY (edgeRootPrimes ℓ)).boundaryBudget : ℝ) ≤
        (128 * 34 + 1920 * (20 + C_H) + 15) * Real.exp (390 * L ^ (0.497 : ℝ)) := by
      have hdt' : |(((edgeD ℓ : ℤ) * t' : ℤ) : ℝ)| ≤ Real.exp (390 * L ^ (0.497 : ℝ)) := hdt.trans h106_le
      linarith only [hdt', hbud, hterm_N', h1_le]
    calc
      _ ≤ (128 * 34 + 1920 * (20 + C_H) + 15) * Real.exp (390 * L ^ (0.497 : ℝ)) := hcomb
      _ ≤ Real.exp (L ^ (0.497 : ℝ)) * Real.exp (390 * L ^ (0.497 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (391 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (395 * L ^ (0.497 : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith only [hL497_nn])
  exact ⟨hS_card, hsmall, hBenv_le⟩

/-- Helper: per-dyad, per-window bound for `concreteOneEdgeWeightedSum` given the scalar dyad and
parameter envelopes. Factored out of `concreteOmega27_oneEdge_per_dyad_bound` to keep proof
elaboration well within the default heartbeat budget. -/
private lemma concreteOneEdgeWeightedSum_le {N : ℕ} {U V d₀ x Y L C C_H : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (hL_ge1 : 1 ≤ L) (hY : 0 < Y) (hY1 : 1 ≤ Y) (hY_hi : Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)))
    (hx_ge1 : 1 ≤ x) (hx_exp : Real.exp L ≤ x) (hN : 1 ≤ N) (hCH : 0 < C_H)
    (hd0_pos : 0 < d₀) (hd0_le : d₀ ≤ Real.exp (52 * L ^ (0.497 : ℝ)))
    (hU_pos : 0 < U) (hV_pos' : 0 < V)
    (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) (hUx : x ^ ((1 : ℝ) / 5) / 2 ≤ U) (hVx : x ^ ((1 : ℝ) / 5) / 2 ≤ V)
    (hN_UV : (N : ℝ) ≤ C_H * U * V)
    (h100_le : 100 ≤ L ^ (0.497 : ℝ))
    (hBig_le : (2 : ℝ) ^ 26 * 200000 + 20000 * (C_H + 20) ≤ L ^ (0.497 : ℝ))
    (hL002_le : L ^ (0.002 : ℝ) ≤ L ^ (0.497 : ℝ))
    (h107 : 107 * L ^ (0.497 : ℝ) ≤ L / 8000)
    (hJ2_le : ((concreteJ L + 2 : ℕ) : ℝ) ≤ 3 * L ^ (0.495 : ℝ))
    (hJ26_le : ((concreteJ L + 1 : ℕ) : ℝ) ^ 26 ≤ Real.exp (L ^ (0.497 : ℝ)))
    (hY_term : 2 * ((concreteJ L + 1 : ℝ) ^ 26) * Y ^ (-(1 : ℝ) / 2) ≤
      Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)))
    (hVol_S : ∀ S : Finset ℕ, (∀ i : Fin 26, (S ∩ omega27Band N L i).card ≤ concreteJ L + 1) →
      volume (concreteGoodStateData N L Y hP_disj hV_pos hY S).badSet ≤
        ENNReal.ofReal (2 * ((concreteJ L + 1 : ℝ) ^ 26) * Y ^ (-(1 : ℝ) / 2) +
          ((2 ^ 26 - 1 : ℕ) : ℝ) * Real.exp (-(L ^ ((0.001 : ℝ) + 1 / 27000)) / 2)))
    (hone : ∀ (Lists : Finset (ConcreteEdgeList N L (concreteJ L)))
      (D_of a_of b_of : ConcreteEdgeList N L (concreteJ L) → ℕ)
      (w_list : ConcreteEdgeList N L (concreteJ L) → ℝ)
      (shift_of : ConcreteEdgeList N L (concreteJ L) → ℤ)
      (gd_of : ConcreteEdgeList N L (concreteJ L) → Proposition45OneEdge.GoodStateData 26)
      {x U V Y R_ψ₁ M_ψ₁ M_arc E_meas B_env S_max : ℝ} {N : ℕ}
      (ψ₁ : ℝ → ℝ) (W₁ : ℤ → ℝ) (Tbox Hbox : Finset ℤ),
      1 ≤ x → 2 ≤ U → 2 ≤ V → x ^ ((1 : ℝ) / 5) / 2 ≤ U → x ^ ((1 : ℝ) / 5) / 2 ≤ V →
      1 ≤ N → (N : ℝ) ≤ C_H * U * V →
      0 ≤ M_ψ₁ → 0 ≤ M_arc → 0 ≤ E_meas → 0 ≤ B_env → 1 ≤ S_max →
      (∀ t, |ψ₁ t| ≤ M_ψ₁) → (∀ w, 0 ≤ W₁ w ∧ W₁ w ≤ M_arc) →
      Tbox ⊆ Finset.Icc (-(Nat.floor (R_ψ₁ * Y) : ℤ)) (Nat.floor (R_ψ₁ * Y) : ℤ) →
      (∀ ℓ ∈ Lists, 0 ≤ w_list ℓ) →
      (∀ ℓ ∈ Lists, Squarefree (D_of ℓ * a_of ℓ * b_of ℓ)) →
      (∀ ℓ ∈ Lists, Nat.Coprime (D_of ℓ * a_of ℓ * b_of ℓ) N) →
      (∀ ℓ ∈ Lists, ((D_of ℓ * a_of ℓ * b_of ℓ : ℕ) : ℝ) ≤ S_max) →
      (∑ ℓ ∈ Lists, w_list ℓ / ∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1) ≤ 1) →
      (∀ ℓ ∈ Lists, (volume (gd_of ℓ).badSet).toReal ≤ E_meas) →
      (∀ ℓ ∈ Lists, ∀ t' ∈ Tbox,
        |(((D_of ℓ : ℤ) * t' : ℤ) : ℝ)| / (Nat.ceil (x ^ ((1 : ℝ) / 8000)) : ℝ) ≤ 1 / 32) →
      (∀ ℓ ∈ Lists, ∀ t' ∈ Tbox,
        128 * (16 * |(((D_of ℓ : ℤ) * t' : ℤ) : ℝ)| + 18) +
        1920 * (18 + 2 * |(((D_of ℓ : ℤ) * t' : ℤ) : ℝ)| +
          (N : ℝ) * |(((D_of ℓ : ℤ) * t' : ℤ) : ℝ)| / (U * V)) +
        15 * ((gd_of ℓ).boundaryBudget : ℝ) ≤ B_env) →
      ∑ ℓ ∈ Lists, w_list ℓ *
        ∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
          (|ψ₁ ((t' : ℝ) / Y)| * ((if t' = shift_of ℓ then (1 : ℝ) else 0) + W₁ (t' - shift_of ℓ))) *
            (((Proposition45OneEdge.oneEdgeFailRoots U V N (D_of ℓ) (a_of ℓ) (b_of ℓ) h ((D_of ℓ : ℤ) * t') (gd_of ℓ)).card : ℝ) / (U * V)) ≤
      (15 / (Real.pi ^ 2 / 6)) * (16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc)) * E_meas +
      ((B_env / (Real.pi ^ 2 / 6)) * ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc)))) *
        x ^ (-(1 : ℝ) / 8000) +
      (150 * C * S_max ^ 4 * (N.divisors.card : ℝ) *
        ((∑ ℓ ∈ Lists, w_list ℓ) * (Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc)))) *
        x ^ (-(47 : ℝ) / 8000))
    (ψ₁ : ℝ → ℝ) (shift_of : ConcreteEdgeList N L (concreteJ L) → ℤ)
    (hψ1 : ∀ t, |ψ₁ t| ≤ 1) :
    concreteOneEdgeWeightedSum N U V d₀ Y L hP_disj hV_pos hY ψ₁ shift_of ≤
      (15 / (Real.pi ^ 2 / 6)) *
        (16 * 1 * (1 + (2 * (Nat.floor (5 * Y) : ℝ) + 1) * (8 * L ^ (21 : ℝ) / Y))) *
        ((2 : ℝ) ^ 27 * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000))) +
      ((Real.exp (395 * L ^ (0.497 : ℝ)) / (Real.pi ^ 2 / 6)) *
        (((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ) * (1 * (1 + 8 * L ^ (21 : ℝ) / Y)))) *
        x ^ (-(1 : ℝ) / 8000) +
      (150 * C * (Real.exp (156 * L ^ (0.497 : ℝ))) ^ 4 * (N.divisors.card : ℝ) *
        ((∑ ℓ ∈ concreteEdgeLists N L d₀, concreteEdgeWeight N L d₀ ℓ) *
          ((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ) * (1 * (1 + 8 * L ^ (21 : ℝ) / Y)))) *
        x ^ (-(47 : ℝ) / 8000) := by
  have hEmeas_nn : 0 ≤ (2 : ℝ) ^ 27 * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) := by positivity
  have hMarc_nn : 0 ≤ 8 * L ^ (21 : ℝ) / Y := by positivity
  have hSmax_ge1 : 1 ≤ Real.exp (156 * L ^ (0.497 : ℝ)) := Real.one_le_exp (by positivity)
  obtain ⟨hSle, hrecip⟩ :=
    concreteEdgeLists_prod_and_recip hP_disj hV_pos hd0_pos hL_ge1 hJ2_le
  obtain ⟨hS_card, hsmall, hBenv_le⟩ :=
    concreteEdge_Dt_and_Benv_le hP_disj hV_pos hL_ge1 hY hY1 hY_hi hx_exp hCH hd0_le
      hU_pos hV_pos' hN_UV h100_le hBig_le hL002_le h107 hJ26_le
  have hvol_le : ∀ ℓ ∈ concreteEdgeLists N L d₀,
      (volume (concreteGoodStateData N L Y hP_disj hV_pos hY (edgeRootPrimes ℓ)).badSet).toReal ≤
        (2 : ℝ) ^ 27 * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) := by
    intro ℓ _
    have hv := hVol_S (edgeRootPrimes ℓ) (hS_card ℓ)
    have hrhs_le :
        2 * ((concreteJ L + 1 : ℝ) ^ 26) * Y ^ (-(1 : ℝ) / 2) +
          ((2 ^ 26 - 1 : ℕ) : ℝ) * Real.exp (-(L ^ ((0.001 : ℝ) + 1 / 27000)) / 2) ≤
        (2 : ℝ) ^ 27 * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) := by
      have hrew : -(L ^ ((0.001 : ℝ) + 1 / 27000)) / 2 = -(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000) := by ring
      rw [hrew]
      have h226 : ((2 ^ 26 - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 26 := by norm_num
      have he_pos : 0 ≤ Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) := le_of_lt (Real.exp_pos _)
      have h226e := mul_le_mul_of_nonneg_right h226 he_pos
      linarith only [hY_term, h226e]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans
      (by rw [ENNReal.toReal_ofReal (by positivity)]; exact hrhs_le)
  unfold concreteOneEdgeWeightedSum
  exact hone (concreteEdgeLists N L d₀) edgeD edgeA edgeB (concreteEdgeWeight N L d₀)
    shift_of (fun ℓ => concreteGoodStateData N L Y hP_disj hV_pos hY (edgeRootPrimes ℓ))
    (x := x) (U := U) (V := V) (Y := Y) (R_ψ₁ := 5) (M_ψ₁ := 1) (M_arc := 8 * L ^ (21 : ℝ) / Y)
    (E_meas := (2 : ℝ) ^ 27 * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)))
    (B_env := Real.exp (395 * L ^ (0.497 : ℝ))) (S_max := Real.exp (156 * L ^ (0.497 : ℝ))) (N := N)
    ψ₁ (fun w => |concreteKmaj L Y w|) (concreteEdgeTbox Y) (concreteEdgeHbox N U V)
    hx_ge1 hU2 hV2 hUx hVx hN hN_UV (by norm_num) hMarc_nn hEmeas_nn (le_of_lt (Real.exp_pos _)) hSmax_ge1
    hψ1 (fun w => ⟨abs_nonneg _, concreteKmaj_abs_le hL_ge1 hY w⟩)
    (Finset.Subset.refl _)
    (fun ℓ _ => by
      unfold concreteEdgeWeight
      exact mul_nonneg (div_nonneg (le_of_lt hd0_pos) (Nat.cast_nonneg _))
        (Finset.prod_nonneg (fun i _ => pow_nonneg (inv_nonneg.mpr (le_of_lt (hV_pos i))) _)))
    (fun ℓ _ => (concreteEdgeList_prod_props hP_disj ℓ).2.1)
    (fun ℓ _ => (concreteEdgeList_prod_props hP_disj ℓ).2.2.1)
    hSle hrecip hvol_le hsmall hBenv_le

/-- Helper: simplifies the three raw terms of `concreteOneEdgeWeightedSum_le` into the clean
per-dyad envelopes. -/
private lemma concreteOneEdge_raw_rhs_le {N : ℕ} {U V d₀ x X Y L C C_X C_τ : ℝ}
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (hmass : ∀ i : Fin 26, 1 / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1)
    (hL_ge1 : 1 ≤ L) (hY : 0 < Y) (hY1 : 1 ≤ Y) (hY_hi : Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)))
    (hx_ge1 : 1 ≤ x) (hN : 1 ≤ N) (hCX : 1 ≤ C_X) (hCτ_pos : 0 < C_τ) (hC : 0 ≤ C)
    (hd0_pos : 0 < d₀) (hd0_le : d₀ ≤ Real.exp (52 * L ^ (0.497 : ℝ)))
    (hU_pos : 0 < U) (hV_pos' : 0 < V) (hUV_eq : U * V = d₀ * X * Y) (hX_le : X ≤ C_X * (N : ℝ))
    (h544_CX : 544 * C_X ≤ L ^ (0.497 : ℝ))
    (hJ2_le : ((concreteJ L + 2 : ℕ) : ℝ) ≤ 3 * L ^ (0.495 : ℝ))
    (htau_le : (N.divisors.card : ℝ) ≤ C_τ * Real.exp (L / 1000))
    (hMarc_le1 : 8 * L ^ (21 : ℝ) / Y ≤ 1) :
    (15 / (Real.pi ^ 2 / 6)) *
        (16 * 1 * (1 + (2 * (Nat.floor (5 * Y) : ℝ) + 1) * (8 * L ^ (21 : ℝ) / Y))) *
        ((2 : ℝ) ^ 27 * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000))) +
      ((Real.exp (395 * L ^ (0.497 : ℝ)) / (Real.pi ^ 2 / 6)) *
        (((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ) * (1 * (1 + 8 * L ^ (21 : ℝ) / Y)))) *
        x ^ (-(1 : ℝ) / 8000) +
      (150 * C * (Real.exp (156 * L ^ (0.497 : ℝ))) ^ 4 * (N.divisors.card : ℝ) *
        ((∑ ℓ ∈ concreteEdgeLists N L d₀, concreteEdgeWeight N L d₀ ℓ) *
          ((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ) * (1 * (1 + 8 * L ^ (21 : ℝ) / Y)))) *
        x ^ (-(47 : ℝ) / 8000) ≤
      ((15 / (Real.pi ^ 2 / 6)) * (16 * 100) * (2 : ℝ) ^ 27) * L ^ (21 : ℝ) *
        Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) +
      (2 / (Real.pi ^ 2 / 6)) * Real.exp (600 * L ^ (0.497 : ℝ)) * x ^ (-(1 : ℝ) / 8000) +
      (300 * C) * (C_τ * Real.exp (1050 * L ^ (0.497 : ℝ) + L / 1000)) * x ^ (-(47 : ℝ) / 8000) := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
  have hL497_nn : 0 ≤ L ^ (0.497 : ℝ) := Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)
  have hMarc_nn : 0 ≤ 8 * L ^ (21 : ℝ) / Y := by positivity
  have hw_sum_le := concreteEdgeLists_weight_sum_le hV_pos hmass hd0_pos hL_ge1 hJ2_le
  obtain ⟨hTcard, hHcard⟩ :=
    concreteEdgeBoxes_cards hN hL_ge1 hU_pos hV_pos' hY hY1 hY_hi hd0_pos hd0_le hUV_eq hX_le h544_CX hCX
  have hterm1 :
      (15 / (Real.pi ^ 2 / 6)) *
        (16 * 1 * (1 + (2 * (Nat.floor (5 * Y) : ℝ) + 1) * (8 * L ^ (21 : ℝ) / Y))) *
        ((2 : ℝ) ^ 27 * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000))) ≤
      ((15 / (Real.pi ^ 2 / 6)) * (16 * 100) * (2 : ℝ) ^ 27) * L ^ (21 : ℝ) *
        Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) := by
    have h1L21 : (1 : ℝ) ≤ L ^ (21 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    have hfl : (Nat.floor (5 * Y) : ℝ) ≤ 5 * Y := Nat.floor_le (by positivity)
    have hmid : 1 + (2 * (Nat.floor (5 * Y) : ℝ) + 1) * (8 * L ^ (21 : ℝ) / Y) ≤ 100 * L ^ (21 : ℝ) := by
      have hmul : (2 * (Nat.floor (5 * Y) : ℝ) + 1) * (8 * L ^ (21 : ℝ) / Y) ≤
          (10 * Y + 1) * (8 * L ^ (21 : ℝ) / Y) :=
        mul_le_mul_of_nonneg_right (by linarith only [hfl]) hMarc_nn
      have hY_simp : (10 * Y + 1) * (8 * L ^ (21 : ℝ) / Y) = 80 * L ^ (21 : ℝ) + 8 * L ^ (21 : ℝ) / Y := by
        field_simp [ne_of_gt hY]; ring
      have hdiv_le : 8 * L ^ (21 : ℝ) / Y ≤ 8 * L ^ (21 : ℝ) := div_le_self (by positivity) hY1
      linarith only [hmul, hY_simp, hdiv_le, h1L21]
    have hpi : 0 ≤ 15 / (Real.pi ^ 2 / 6) := by positivity
    calc
      (15 / (Real.pi ^ 2 / 6)) *
          (16 * 1 * (1 + (2 * (Nat.floor (5 * Y) : ℝ) + 1) * (8 * L ^ (21 : ℝ) / Y))) *
          ((2 : ℝ) ^ 27 * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)))
          ≤ (15 / (Real.pi ^ 2 / 6)) * (16 * 1 * (100 * L ^ (21 : ℝ))) *
              ((2 : ℝ) ^ 27 * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by norm_num)) hpi)
              (by positivity)
      _ = ((15 / (Real.pi ^ 2 / 6)) * (16 * 100) * (2 : ℝ) ^ 27) * L ^ (21 : ℝ) *
            Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) := by ring
  have hterm2 :
      ((Real.exp (395 * L ^ (0.497 : ℝ)) / (Real.pi ^ 2 / 6)) *
        (((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ) * (1 * (1 + 8 * L ^ (21 : ℝ) / Y)))) *
        x ^ (-(1 : ℝ) / 8000) ≤
      (2 / (Real.pi ^ 2 / 6)) * Real.exp (600 * L ^ (0.497 : ℝ)) * x ^ (-(1 : ℝ) / 8000) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hx_pos) _)
    have h1M : 1 * (1 + 8 * L ^ (21 : ℝ) / Y) ≤ 2 := by linarith only [hMarc_le1]
    have hprod : Real.exp (395 * L ^ (0.497 : ℝ)) *
        (((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ)) ≤
        Real.exp (600 * L ^ (0.497 : ℝ)) := by
      calc
        Real.exp (395 * L ^ (0.497 : ℝ)) *
            (((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ))
            ≤ Real.exp (395 * L ^ (0.497 : ℝ)) * (Real.exp (54 * L ^ (0.497 : ℝ)) * Real.exp (107 * L ^ (0.497 : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hTcard hHcard (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
                (le_of_lt (Real.exp_pos _))
        _ = Real.exp (556 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (600 * L ^ (0.497 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hL497_nn])
    have hrew : (Real.exp (395 * L ^ (0.497 : ℝ)) / (Real.pi ^ 2 / 6)) *
        (((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ) * (1 * (1 + 8 * L ^ (21 : ℝ) / Y))) =
        (1 / (Real.pi ^ 2 / 6)) *
          (Real.exp (395 * L ^ (0.497 : ℝ)) * (((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ))) *
          (1 * (1 + 8 * L ^ (21 : ℝ) / Y)) := by ring
    rw [hrew]
    have hpi : 0 ≤ 1 / (Real.pi ^ 2 / 6) := by positivity
    calc
      _ ≤ (1 / (Real.pi ^ 2 / 6)) * Real.exp (600 * L ^ (0.497 : ℝ)) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod hpi) h1M (by positivity) (by positivity)
      _ = (2 / (Real.pi ^ 2 / 6)) * Real.exp (600 * L ^ (0.497 : ℝ)) := by ring
  have hterm3 :
      (150 * C * (Real.exp (156 * L ^ (0.497 : ℝ))) ^ 4 * (N.divisors.card : ℝ) *
        ((∑ ℓ ∈ concreteEdgeLists N L d₀, concreteEdgeWeight N L d₀ ℓ) *
          ((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ) * (1 * (1 + 8 * L ^ (21 : ℝ) / Y)))) *
        x ^ (-(47 : ℝ) / 8000) ≤
      (300 * C) * (C_τ * Real.exp (1050 * L ^ (0.497 : ℝ) + L / 1000)) * x ^ (-(47 : ℝ) / 8000) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hx_pos) _)
    have hS4 : (Real.exp (156 * L ^ (0.497 : ℝ))) ^ 4 = Real.exp (624 * L ^ (0.497 : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h1M : 1 * (1 + 8 * L ^ (21 : ℝ) / Y) ≤ 2 := by linarith only [hMarc_le1]
    have hprod : (Real.exp (156 * L ^ (0.497 : ℝ))) ^ 4 * (N.divisors.card : ℝ) *
        ((∑ ℓ ∈ concreteEdgeLists N L d₀, concreteEdgeWeight N L d₀ ℓ) *
          ((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ)) ≤
        C_τ * Real.exp (1050 * L ^ (0.497 : ℝ) + L / 1000) := by
      rw [hS4]
      have hsum_nn : 0 ≤ ∑ ℓ ∈ concreteEdgeLists N L d₀, concreteEdgeWeight N L d₀ ℓ :=
        Finset.sum_nonneg (fun ℓ _ => by
          unfold concreteEdgeWeight
          exact mul_nonneg (div_nonneg (le_of_lt hd0_pos) (Nat.cast_nonneg _))
            (Finset.prod_nonneg (fun i _ => pow_nonneg (inv_nonneg.mpr (le_of_lt (hV_pos i))) _)))
      have htail :
          (∑ ℓ ∈ concreteEdgeLists N L d₀, concreteEdgeWeight N L d₀ ℓ) *
            ((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ) ≤
          Real.exp (401 * L ^ (0.497 : ℝ)) := by
        calc
          _ ≤ Real.exp (240 * L ^ (0.497 : ℝ)) * Real.exp (54 * L ^ (0.497 : ℝ)) * Real.exp (107 * L ^ (0.497 : ℝ)) :=
                mul_le_mul (mul_le_mul hw_sum_le hTcard (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
                  hHcard (Nat.cast_nonneg _) (by positivity)
          _ = Real.exp (401 * L ^ (0.497 : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc
        Real.exp (624 * L ^ (0.497 : ℝ)) * (N.divisors.card : ℝ) *
            ((∑ ℓ ∈ concreteEdgeLists N L d₀, concreteEdgeWeight N L d₀ ℓ) *
              ((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ))
            ≤ (Real.exp (624 * L ^ (0.497 : ℝ)) * (C_τ * Real.exp (L / 1000))) * Real.exp (401 * L ^ (0.497 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left htau_le (le_of_lt (Real.exp_pos _)))
                htail (by positivity) (by positivity)
        _ = C_τ * (Real.exp (624 * L ^ (0.497 : ℝ)) * Real.exp (401 * L ^ (0.497 : ℝ)) * Real.exp (L / 1000)) := by ring
        _ = C_τ * Real.exp (1025 * L ^ (0.497 : ℝ) + L / 1000) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ C_τ * Real.exp (1050 * L ^ (0.497 : ℝ) + L / 1000) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hL497_nn])) (le_of_lt hCτ_pos)
    have hrew : 150 * C * (Real.exp (156 * L ^ (0.497 : ℝ))) ^ 4 * (N.divisors.card : ℝ) *
        ((∑ ℓ ∈ concreteEdgeLists N L d₀, concreteEdgeWeight N L d₀ ℓ) *
          ((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ) * (1 * (1 + 8 * L ^ (21 : ℝ) / Y))) =
        (150 * C) * ((Real.exp (156 * L ^ (0.497 : ℝ))) ^ 4 * (N.divisors.card : ℝ) *
          ((∑ ℓ ∈ concreteEdgeLists N L d₀, concreteEdgeWeight N L d₀ ℓ) *
            ((concreteEdgeTbox Y).card : ℝ) * ((concreteEdgeHbox N U V).card : ℝ))) * (1 * (1 + 8 * L ^ (21 : ℝ) / Y)) := by ring
    rw [hrew]
    calc
      _ ≤ (150 * C) * (C_τ * Real.exp (1050 * L ^ (0.497 : ℝ) + L / 1000)) * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity)) h1M (by positivity) (by positivity)
      _ = (300 * C) * (C_τ * Real.exp (1050 * L ^ (0.497 : ℝ) + L / 1000)) := by ring
  exact add_le_add (add_le_add hterm1 hterm2) hterm3

/-- **Concrete Per-Dyad One-Edge Failing-Root Estimate (Direct & Adjoint):**
Discharges ALL hypotheses of `Proposition45OneEdge.oneEdge_weighted_root_sum_bound` uniformly
over every dyad `k ∈ omega27Dyads L`, for BOTH `concreteOneEdgeDirectSum` and
`concreteOneEdgeAdjointSum`, separating the exact three sources:
1. good-state measure `C_meas * L^21 * exp(-(1/2) * L^(0.001 + 1/27000))`,
2. boundary volume `C_bnd * S_bnd * x^(-1/8000)`,
3. arithmetic discrepancy `C_disc * S_disc * x^(-47/8000)`. -/
theorem concreteOmega27_oneEdge_per_dyad_bound (C_N C_H C_X : ℝ)
    (hCN : 1 ≤ C_N) (hCH : 0 < C_H) (hCX : 1 ≤ C_X) :
    ∃ (C_meas C_bnd C_disc C_τ L₀ : ℝ),
      0 ≤ C_meas ∧ 0 ≤ C_bnd ∧ 0 ≤ C_disc ∧ 0 < C_τ ∧ 2 ≤ L₀ ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {M N₂ Y x L : ℝ}
        (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
        (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y),
        L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
        Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) / 4 ≤ Y →
        Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)) →
        2 ≤ M → 2 ≤ N₂ →
        x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
        (N : ℝ) ≤ C_H * (M * N₂) → M * N₂ ≤ C_X * (N : ℝ) →
        let S_bnd : ℝ := Real.exp (600 * L ^ (0.497 : ℝ))
        let S_disc : ℝ := C_τ * Real.exp (1050 * L ^ (0.497 : ℝ) + L / 1000)
        ∀ k ∈ omega27Dyads L,
          concreteOneEdgeDirectSum N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L hP_disj hV_pos hY ≤
            C_meas * L ^ (21 : ℝ) * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) +
            C_bnd * S_bnd * x ^ (-(1 : ℝ) / 8000) +
            C_disc * S_disc * x ^ (-(47 : ℝ) / 8000) ∧
          concreteOneEdgeAdjointSum N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L hP_disj hV_pos hY ≤
            C_meas * L ^ (21 : ℝ) * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) +
            C_bnd * S_bnd * x ^ (-(1 : ℝ) / 8000) +
            C_disc * S_disc * x ^ (-(47 : ℝ) / 8000) := by
  obtain ⟨C, hC_pos, hone⟩ := oneEdge_weighted_root_sum_bound C_H hCH
  obtain ⟨L_mert, hLm_2, hMert⟩ := omega27Band_mertens_threshold C_N hCN
  obtain ⟨L_vol, hLvol_2, hVol⟩ := concreteGoodStateData_badSet_volume_le_amin
  have hε_pos : 0 < 1 / (1000 * C_N) := by positivity
  obtain ⟨C_τ, hCτ_pos, hdiv_bd⟩ := divisor_card_le_rpow hε_pos
  -- Thresholds for elementary exponential absorptions:
  -- (1) `8000 * 160 * L^0.497 ≤ L` (for `|D * t'| / M ≤ 1/32` and `32 * exp(105 L^0.497) ≤ exp(L/8000)`),
  obtain ⟨L1, _, hL1⟩ := exists_const_mul_rpow_le_rpow (8000 * 160) 0.497 1 (by norm_num) (by norm_num)
  -- (2) `2 * (2 * L^0.495)^26 * 2 ≤ exp(12 * L^0.001)` (for `Y^(-1/2)` term in `E_meas`),
  obtain ⟨L2, _, hL2⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le (4 * (2 : ℝ) ^ 26) (26 * 0.495) 12 0.001 0 (by positivity) (by norm_num) (by norm_num)
  -- (3) `(2 * L^0.495)^26 ≤ exp(L^0.497)` (for `concreteGoodStateData_boundaryBudget_le`),
  obtain ⟨L3, _, hL3⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le ((2 : ℝ) ^ 26) (26 * 0.495) 1 0.497 0 (by positivity) (by norm_num) (by norm_num)
  -- (4) `8 * L^21 ≤ exp(L^0.001)` (for `M_arc ≤ 1`),
  obtain ⟨L4, _, hL4⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le 8 21 1 0.001 0 (by positivity) (by norm_num) (by norm_num)
  -- (5) `L^0.497 ≥ max(100, 544 * C_X, 2^26 * 200000 + 20000 * (C_H + 20))`
  let A_c : ℝ := max (max 100 (544 * C_X)) ((2 : ℝ) ^ 26 * 200000 + 20000 * (C_H + 20))
  let L5 : ℝ := A_c ^ (3 : ℕ)
  -- Explicit nonnegative constants:
  let C_meas : ℝ := (15 / (Real.pi ^ 2 / 6)) * (16 * 100) * (2 : ℝ) ^ 27
  let C_bnd : ℝ := 2 / (Real.pi ^ 2 / 6)
  let C_disc : ℝ := 300 * C
  let L₀ : ℝ := max (max (max L_mert L_vol) (max L1 L2)) (max (max L3 L4) L5)
  have hL₀_2 : 2 ≤ L₀ :=
    le_trans hLm_2 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨C_meas, C_bnd, C_disc, C_τ, L₀, by positivity, by positivity, by positivity, hCτ_pos, hL₀_2, ?_⟩
  intro N hN M N₂ Y x L hP_disj hV_pos hY hL hx_exp hlogN hY_lo hY_hi hM2 hN₂2 hMx hN₂x hN_bd hX_le
  dsimp only
  have hL_mert : L_mert ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL_vol : L_vol ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL_1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_2 : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_3 : L3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL_4 : L4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL_5 : L5 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL_ge2 : 2 ≤ L := le_trans hL₀_2 hL
  have hL_ge1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp (le_of_lt hL0)).trans hx_exp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hA_le : A_c ≤ L ^ (0.497 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hL_5 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    dsimp only [L5] at hpow
    rw [← Real.rpow_natCast A_c 3, ← Real.rpow_mul (by positivity)] at hpow
    have h3 : ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 := by norm_num
    rw [h3, Real.rpow_one] at hpow
    exact hpow.trans (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num))
  have h100_le : 100 ≤ L ^ (0.497 : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hA_le
  have h544_CX : 544 * C_X ≤ L ^ (0.497 : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hA_le
  have hBig_le : (2 : ℝ) ^ 26 * 200000 + 20000 * (C_H + 20) ≤ L ^ (0.497 : ℝ) := (le_max_right _ _).trans hA_le
  have hL002_le : L ^ (0.002 : ℝ) ≤ L ^ (0.497 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
  have hamin_ge : L ^ (0.001 : ℝ) ≤ L ^ ((0.001 : ℝ) + 1 / 27000) :=
    Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
  have hY1 : 1 ≤ Y := by
    have h1 : 4 ≤ Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) := by
      have := Real.one_le_rpow hL_ge1 (by norm_num : (0 : ℝ) ≤ 0.001 + 1 / 27000)
      linarith [Real.add_one_le_exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000))]
    linarith
  -- Band mass lower bound `1/2 ≤ V_i^N` from Mertens.
  obtain ⟨_, _, hmass, _⟩ := hMert hN hL_mert hlogN
  -- Divisor bound `τ(N) ≤ C_τ * exp(L / 1000)`.
  have htau_le : (N.divisors.card : ℝ) ≤ C_τ * Real.exp (L / 1000) := by
    calc
      (N.divisors.card : ℝ) ≤ C_τ * (N : ℝ) ^ (1 / (1000 * C_N)) := hdiv_bd hN
      _ = C_τ * Real.exp ((1 / (1000 * C_N)) * Real.log (N : ℝ)) := by
            rw [Real.rpow_def_of_pos hN_pos]; congr 2; ring
      _ ≤ C_τ * Real.exp (L / 1000) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hCτ_pos)
            have h1 := mul_le_mul_of_nonneg_left hlogN (le_of_lt hε_pos)
            have h2 : 1 / (1000 * C_N) * (C_N * L) = L / 1000 := by
              field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one hCN)]
            linarith
  -- Bound `J + 1 ≤ 2 * L^0.495`, `J + 2 ≤ 3 * L^0.495`, and `(J + 1)^26 ≤ exp(L^0.497)`.
  have hJ1_le : ((concreteJ L + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ) := by
    have h1L : 1 ≤ L ^ (0.495 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    change ((Nat.floor (L ^ (0.495 : ℝ)) + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ)
    push_cast; linarith [Nat.floor_le (Real.rpow_nonneg (le_of_lt hL0) (0.495 : ℝ))]
  have hJ2_le : ((concreteJ L + 2 : ℕ) : ℝ) ≤ 3 * L ^ (0.495 : ℝ) := by
    have h1L : 1 ≤ L ^ (0.495 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    have h1 : ((concreteJ L + 2 : ℕ) : ℝ) = ((concreteJ L + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith
  have hJ26_le : ((concreteJ L + 1 : ℕ) : ℝ) ^ 26 ≤ Real.exp (L ^ (0.497 : ℝ)) := by
    have h := hL3 L hL_3; rw [Real.rpow_zero] at h
    have hexp : (2 : ℝ) ^ 26 * L ^ (26 * 0.495 : ℝ) ≤ Real.exp (L ^ (0.497 : ℝ)) := by
      calc
        _ = ((2 : ℝ) ^ 26 * L ^ (26 * 0.495 : ℝ) * Real.exp (-1 * L ^ (0.497 : ℝ))) * Real.exp (L ^ (0.497 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (L ^ (0.497 : ℝ)) := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L ^ (0.497 : ℝ)) := one_mul _
    calc
      ((concreteJ L + 1 : ℕ) : ℝ) ^ 26 ≤ (2 * L ^ (0.495 : ℝ)) ^ 26 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ1_le 26
      _ = (2 : ℝ) ^ 26 * L ^ (26 * 0.495 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast (L ^ (0.495 : ℝ)) 26, ← Real.rpow_mul (le_of_lt hL0)]
            congr 2; norm_num
      _ ≤ Real.exp (L ^ (0.497 : ℝ)) := hexp
  -- Bound the `Y^(-1/2)` contribution inside `E_meas`.
  have hY_term : 2 * ((concreteJ L + 1 : ℝ) ^ 26) * Y ^ (-(1 : ℝ) / 2) ≤
      Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) := by
    have hY_inv : Y ^ (-(1 : ℝ) / 2) ≤ 2 * Real.exp (-13 * L ^ ((0.001 : ℝ) + 1 / 27000)) := by
      have h1 : (Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) / 4) ^ (-(1 : ℝ) / 2) =
          2 * Real.exp (-13 * L ^ ((0.001 : ℝ) + 1 / 27000)) := by
        rw [Real.div_rpow (le_of_lt (Real.exp_pos _)) (by norm_num : (0 : ℝ) ≤ 4), ← Real.exp_mul]
        have h4 : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [h4]; ring_nf
      rw [← h1]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hY_lo (by norm_num)
    have h4J : 4 * ((concreteJ L + 1 : ℝ) ^ 26) ≤ Real.exp (12 * L ^ ((0.001 : ℝ) + 1 / 27000)) := by
      have h := hL2 L hL_2; rw [Real.rpow_zero] at h
      have h26 : 4 * ((concreteJ L + 1 : ℝ) ^ 26) ≤ 4 * (2 : ℝ) ^ 26 * L ^ (26 * 0.495 : ℝ) := by
        have h1 : ((concreteJ L + 1 : ℝ) ^ 26) ≤ (2 * L ^ (0.495 : ℝ)) ^ 26 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hJ1_le) 26
        have h2 : (2 * L ^ (0.495 : ℝ)) ^ 26 = (2 : ℝ) ^ 26 * L ^ (26 * 0.495 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (L ^ (0.495 : ℝ)) 26, ← Real.rpow_mul (le_of_lt hL0)]
          congr 2; norm_num
        linarith
      calc
        4 * ((concreteJ L + 1 : ℝ) ^ 26)
            ≤ 4 * (2 : ℝ) ^ 26 * L ^ (26 * 0.495 : ℝ) := h26
        _ = (4 * (2 : ℝ) ^ 26 * L ^ (26 * 0.495 : ℝ) * Real.exp (-12 * L ^ (0.001 : ℝ))) *
              Real.exp (12 * L ^ (0.001 : ℝ)) := by
              rw [mul_assoc (4 * (2 : ℝ) ^ 26 * L ^ (26 * 0.495 : ℝ)), ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (12 * L ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos _))
        _ = Real.exp (12 * L ^ (0.001 : ℝ)) := one_mul _
        _ ≤ Real.exp (12 * L ^ ((0.001 : ℝ) + 1 / 27000)) := Real.exp_le_exp.mpr (by linarith)
    calc
      2 * ((concreteJ L + 1 : ℝ) ^ 26) * Y ^ (-(1 : ℝ) / 2)
          ≤ 2 * ((concreteJ L + 1 : ℝ) ^ 26) * (2 * Real.exp (-13 * L ^ ((0.001 : ℝ) + 1 / 27000))) :=
            mul_le_mul_of_nonneg_left hY_inv (by positivity)
      _ = (4 * ((concreteJ L + 1 : ℝ) ^ 26)) * Real.exp (-13 * L ^ ((0.001 : ℝ) + 1 / 27000)) := by ring
      _ ≤ Real.exp (12 * L ^ ((0.001 : ℝ) + 1 / 27000)) * Real.exp (-13 * L ^ ((0.001 : ℝ) + 1 / 27000)) :=
            mul_le_mul_of_nonneg_right h4J (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) :=
            Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg (le_of_lt hL0) ((0.001 : ℝ) + 1 / 27000)])
  -- Major-arc amplitude `8 * L^21 / Y ≤ 1`.
  have hMarc_le1 : 8 * L ^ (21 : ℝ) / Y ≤ 1 := by
    rw [div_le_one hY]
    have h := hL4 L hL_4; rw [Real.rpow_zero] at h
    have h8L : 8 * L ^ (21 : ℝ) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
      calc
        _ = (8 * L ^ (21 : ℝ) * Real.exp (-1 * L ^ (0.001 : ℝ))) * Real.exp (L ^ (0.001 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (L ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L ^ (0.001 : ℝ)) := one_mul _
    have hexp_le : Real.exp (L ^ (0.001 : ℝ)) ≤ Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) / 4 := by
      have h4_le : (4 : ℝ) ≤ Real.exp (25 * L ^ ((0.001 : ℝ) + 1 / 27000)) := by
        have := Real.one_le_rpow hL_ge1 (by norm_num : (0 : ℝ) ≤ 0.001 + 1 / 27000)
        linarith [Real.add_one_le_exp (25 * L ^ ((0.001 : ℝ) + 1 / 27000))]
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      calc
        Real.exp (L ^ (0.001 : ℝ)) * 4
            ≤ Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)) * Real.exp (25 * L ^ ((0.001 : ℝ) + 1 / 27000)) :=
              mul_le_mul (Real.exp_le_exp.mpr hamin_ge) h4_le (by norm_num) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) := by rw [← Real.exp_add]; congr 1; ring
    exact h8L.trans (hexp_le.trans hY_lo)
  have h107 : 107 * L ^ (0.497 : ℝ) ≤ L / 8000 := by
    have h := hL1 L hL_1; rw [Real.rpow_one] at h; linarith
  have hVol_S := hVol hP_disj hV_pos hY hL_vol hJ1_le
  intro k hk
  rcases omega27Dyad_scales hL_ge1 hY1 hM2 hN₂2 hMx hN₂x hN_bd hCH hk with
    ⟨_, hd0_pos, hd0_le, hU_pos, hV_pos', hUV_eq, hU2, hV2, hUx, hVx, hN_UV⟩
  have hrhs := concreteOneEdge_raw_rhs_le hV_pos hmass hL_ge1 hY hY1 hY_hi hx_ge1 hN hCX hCτ_pos
    (le_of_lt hC_pos) hd0_pos hd0_le hU_pos hV_pos' hUV_eq hX_le h544_CX hJ2_le htau_le hMarc_le1
  exact ⟨(concreteOneEdgeWeightedSum_le hP_disj hV_pos hL_ge1 hY hY1 hY_hi hx_ge1 hx_exp hN
      hCH hd0_pos hd0_le hU_pos hV_pos' hU2 hV2 hUx hVx hN_UV
      h100_le hBig_le hL002_le h107 hJ2_le hJ26_le hY_term
      hVol_S (fun Lists D_of a_of b_of w_list shift_of gd_of => hone Lists D_of a_of b_of w_list shift_of gd_of)
      concretePsi1 (fun ℓ => (edgeB ℓ : ℤ) - (edgeA ℓ : ℤ)) concretePsi1_abs_le_one).trans hrhs,
    (concreteOneEdgeWeightedSum_le hP_disj hV_pos hL_ge1 hY hY1 hY_hi hx_ge1 hx_exp hN
      hCH hd0_pos hd0_le hU_pos hV_pos' hU2 hV2 hUx hVx hN_UV
      h100_le hBig_le hL002_le h107 hJ2_le hJ26_le hY_term
      hVol_S (fun Lists D_of a_of b_of w_list shift_of gd_of => hone Lists D_of a_of b_of w_list shift_of gd_of)
      (fun t => concretePsi1 (-t)) (fun ℓ => (edgeB ℓ : ℤ) - (edgeA ℓ : ℤ))
      (fun t => concretePsi1_abs_le_one (-t))).trans hrhs⟩

/-- **Concrete Dyad-Summed One-Edge Bound (`Proposition 4.5(2)` Discharged on `omega27Dyads L`):**
Discharges ALL hypotheses of `Proposition45OneEdge.proposition45_one_edge_omega27` (including
asymptotic domination `hdom_meas`, `hdom_bnd`, `hdom_disc` and dyad count `C_d = 80`) to prove
`∑ k ∈ omega27Dyads L, diff_TA k / dyadD0 k ≤ C_one * X * Y * L^(-(5.2 : ℝ) - 1)` for any
per-dyad difference split into direct and adjoint terms bounded by `concreteOneEdgeDirectSum`
and `concreteOneEdgeAdjointSum`! -/
theorem concreteOmega27_oneEdge_dyad_sum_bound (C_N C_H C_X : ℝ)
    (hCN : 1 ≤ C_N) (hCH : 0 < C_H) (hCX : 1 ≤ C_X) :
    ∃ (C_one L₀ : ℝ), 0 ≤ C_one ∧ 2 ≤ L₀ ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {M N₂ Y x L : ℝ}
        (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
        (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y),
        L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
        Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) / 4 ≤ Y →
        Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)) →
        2 ≤ M → 2 ≤ N₂ →
        x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
        (N : ℝ) ≤ C_H * (M * N₂) → M * N₂ ≤ C_X * (N : ℝ) →
        ∀ (diff_TA direct_abs adjoint_abs : ℤ → ℝ),
          (∀ k ∈ omega27Dyads L, diff_TA k ≤ direct_abs k + adjoint_abs k) →
          (∀ k ∈ omega27Dyads L,
            direct_abs k / (dyadD0 k * (M * N₂) * Y) ≤
              concreteOneEdgeDirectSum N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L hP_disj hV_pos hY) →
          (∀ k ∈ omega27Dyads L,
            adjoint_abs k / (dyadD0 k * (M * N₂) * Y) ≤
              concreteOneEdgeAdjointSum N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L hP_disj hV_pos hY) →
          ∑ k ∈ omega27Dyads L, diff_TA k / dyadD0 k ≤
            C_one * (M * N₂) * Y * L ^ (-(5.2 : ℝ) - 1) := by
  obtain ⟨C_meas, C_bnd, C_disc, C_τ, L_pd, hCm, hCb, hCd, hCτ, hLpd_2, hPerDyad⟩ :=
    concreteOmega27_oneEdge_per_dyad_bound C_N C_H C_X hCN hCH hCX
  -- Domination thresholds:
  -- (1) `L^21 * exp(-(1/2) * L^(0.001 + 1/27000)) ≤ L^(-7.2)` i.e. `L^28.2 * exp(-(1/2) * L^(0.001 + 1/27000)) ≤ 1`,
  obtain ⟨L_d1, _, hLd1⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le 1 28.2 (1 / 2) ((0.001 : ℝ) + 1 / 27000) 0 (by norm_num) (by norm_num) (by norm_num)
  -- (2) `exp(600 * L^0.497) * exp(-L / 8000) ≤ L^(-7.2)`: need `600 * L^0.497 + 8 * L^0.497 ≤ L / 8000` (since `7.2 log L ≤ 8 L^0.497`),
  obtain ⟨L_d2, _, hLd2⟩ := exists_const_mul_rpow_le_rpow (8000 * 650) 0.497 1 (by norm_num) (by norm_num)
  -- (3) `C_τ * exp(1050 * L^0.497 + L / 1000) * exp(-47 L / 8000) ≤ L^(-7.2)`:
  --     need `C_τ + 1100 * L^0.497 ≤ 39 * L / 8000`,
  let K_τ : ℝ := max 1 C_τ
  obtain ⟨L_d3, _, hLd3⟩ :=
    exists_const_mul_rpow_le_rpow (8000 / 39 * (K_τ + 1100)) 0.497 1 (by positivity) (by norm_num)
  let C_one : ℝ := 2 * 80 * (C_meas + C_bnd + C_disc)
  let L₀ : ℝ := max (max L_pd L_d1) (max L_d2 L_d3)
  have hL₀_2 : 2 ≤ L₀ := le_trans hLpd_2 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C_one, L₀, by positivity, hL₀_2, ?_⟩
  intro N hN M N₂ Y x L hP_disj hV_pos hY hL hx_exp hlogN hY_lo hY_hi hM2 hN₂2 hMx hN₂x hN_bd hX_le
    diff_TA direct_abs adjoint_abs hsplit hdir hadj
  have hL_pd : L_pd ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_d1 : L_d1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_d2 : L_d2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_d3 : L_d3 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL_ge2 : 2 ≤ L := le_trans hL₀_2 hL
  have hL_ge1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L) hx_exp
  have hPD := hPerDyad hN hP_disj hV_pos hY hL_pd hx_exp hlogN hY_lo hY_hi hM2 hN₂2 hMx hN₂x hN_bd hX_le
  -- Discharge the 3 asymptotic domination inequalities `hdom_meas`, `hdom_bnd`, `hdom_disc`:
  have hlogL_le : 7.2 * Real.log L ≤ 50 * L ^ (0.497 : ℝ) := by
    have h1 := log_le_rpow_div (by norm_num : (0 : ℝ) < 0.497) hL_ge1
    have h2 : L ^ (0.497 : ℝ) / 0.497 ≤ 3 * L ^ (0.497 : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.497)]; nlinarith [Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)]
    linarith [Real.rpow_nonneg (le_of_lt hL0) (0.497 : ℝ)]
  have hdom_meas : L ^ (21 : ℝ) * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) ≤ L ^ (-(5.2 : ℝ) - 2) := by
    have h1 := hLd1 L hL_d1; rw [one_mul, Real.rpow_zero] at h1
    have hpow_pos : 0 < L ^ (7.2 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have h2 : L ^ (21 : ℝ) * L ^ (7.2 : ℝ) = L ^ (28.2 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
    have hneg : L ^ (-(5.2 : ℝ) - 2) = 1 / L ^ (7.2 : ℝ) := by
      rw [show -(5.2 : ℝ) - 2 = -(7.2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hL0), one_div]
    rw [hneg, le_div_iff₀ hpow_pos]
    calc
      (L ^ (21 : ℝ) * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000))) * L ^ (7.2 : ℝ)
          = (L ^ (21 : ℝ) * L ^ (7.2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) := by ring
      _ = L ^ (28.2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * L ^ ((0.001 : ℝ) + 1 / 27000)) := by rw [h2]
      _ ≤ 1 := by simpa [neg_mul] using h1
  have hdom_bnd : Real.exp (600 * L ^ (0.497 : ℝ)) * x ^ (-(1 : ℝ) / 8000) ≤ L ^ (-(5.2 : ℝ) - 2) := by
    have hx_neg : x ^ (-(1 : ℝ) / 8000) ≤ Real.exp (-L / 8000) := by
      have h1 : (Real.exp L) ^ (-(1 : ℝ) / 8000) = Real.exp (-L / 8000) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [← h1]
      exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos L) hx_exp (by norm_num)
    have hrhs : L ^ (-(5.2 : ℝ) - 2) = Real.exp (-7.2 * Real.log L) := by
      rw [Real.rpow_def_of_pos hL0]; congr 1; ring
    rw [hrhs]
    calc
      Real.exp (600 * L ^ (0.497 : ℝ)) * x ^ (-(1 : ℝ) / 8000)
          ≤ Real.exp (600 * L ^ (0.497 : ℝ)) * Real.exp (-L / 8000) :=
            mul_le_mul_of_nonneg_left hx_neg (le_of_lt (Real.exp_pos _))
      _ = Real.exp (600 * L ^ (0.497 : ℝ) - L / 8000) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-7.2 * Real.log L) := by
            refine Real.exp_le_exp.mpr ?_
            have h := hLd2 L hL_d2; rw [Real.rpow_one] at h
            linarith
  have hdom_disc :
      (C_τ * Real.exp (1050 * L ^ (0.497 : ℝ) + L / 1000)) * x ^ (-(47 : ℝ) / 8000) ≤ L ^ (-(5.2 : ℝ) - 2) := by
    have hx_neg : x ^ (-(47 : ℝ) / 8000) ≤ Real.exp (-47 * L / 8000) := by
      have h1 : (Real.exp L) ^ (-(47 : ℝ) / 8000) = Real.exp (-47 * L / 8000) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [← h1]
      exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos L) hx_exp (by norm_num)
    have hCτ_exp : C_τ ≤ Real.exp (K_τ * L ^ (0.497 : ℝ)) := by
      have h1 : C_τ ≤ K_τ * L ^ (0.497 : ℝ) := by
        have h1L : 1 ≤ L ^ (0.497 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
        have hCK : C_τ ≤ K_τ := le_max_right _ _
        have hKnn : 0 ≤ K_τ := by positivity
        nlinarith
      exact h1.trans (by linarith [Real.add_one_le_exp (K_τ * L ^ (0.497 : ℝ))])
    have hrhs : L ^ (-(5.2 : ℝ) - 2) = Real.exp (-7.2 * Real.log L) := by
      rw [Real.rpow_def_of_pos hL0]; congr 1; ring
    rw [hrhs]
    calc
      (C_τ * Real.exp (1050 * L ^ (0.497 : ℝ) + L / 1000)) * x ^ (-(47 : ℝ) / 8000)
          ≤ (Real.exp (K_τ * L ^ (0.497 : ℝ)) * Real.exp (1050 * L ^ (0.497 : ℝ) + L / 1000)) *
              Real.exp (-47 * L / 8000) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hCτ_exp (le_of_lt (Real.exp_pos _)))
              hx_neg (Real.rpow_nonneg (le_of_lt hx_pos) _) (by positivity)
      _ = Real.exp ((K_τ + 1050) * L ^ (0.497 : ℝ) - 39 * L / 8000) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-7.2 * Real.log L) := by
            refine Real.exp_le_exp.mpr ?_
            have h := hLd3 L hL_d3; rw [Real.rpow_one] at h
            linarith
  exact proposition45_one_edge_omega27 (omega27Dyads L) dyadD0 diff_TA direct_abs adjoint_abs
    (x := x) (X := M * N₂) (Y := Y) (L := L)
    (C_d := 80) (C_meas := C_meas) (C_bnd := C_bnd) (C_disc := C_disc)
    (S_bnd := Real.exp (600 * L ^ (0.497 : ℝ)))
    (S_disc := C_τ * Real.exp (1050 * L ^ (0.497 : ℝ) + L / 1000))
    (c_min := 1 / 2)
    (by positivity) hY hL_ge1 (by norm_num) hCm hCb hCd
    (omega27Dyads_card_le hL_ge1)
    (fun k _ => by unfold dyadD0; exact zpow_pos (by norm_num) k)
    hsplit
    (fun k hk => (hdir k hk).trans (hPD k hk).1)
    (fun k hk => (hadj k hk).trans (hPD k hk).2)
    hdom_meas hdom_bnd hdom_disc

end ConcreteOneEdge

/-! ## Section 4: Endpoint Norm (`Prop 4.1(3)`), Block Pairing, and Concrete `RE1` Instantiation -/

section ConcreteRE1Assembly

/-- Concrete ordered `(J + 1)`-tuple of band primes per band (`paper/main.tex` line 521). -/
def ConcreteRootList (N : ℕ) (L : ℝ) (J : ℕ) : Type :=
  { q : Fin 26 → Fin (J + 1) → ℕ // ∀ i : Fin 26, (∀ j, q i j ∈ omega27Band N L i) ∧ Function.Injective (q i) }

noncomputable instance concreteRootListFintype (N : ℕ) (L : ℝ) (J : ℕ) :
    Fintype (ConcreteRootList N L J) := by
  classical
  let big : Finset (Fin 26 → Fin (J + 1) → ℕ) :=
    Fintype.piFinset (fun i : Fin 26 => Fintype.piFinset (fun _ : Fin (J + 1) => omega27Band N L i))
  exact
    { elems := Finset.subtype
        (fun q : Fin 26 → Fin (J + 1) → ℕ =>
          ∀ i : Fin 26, (∀ j, q i j ∈ omega27Band N L i) ∧ Function.Injective (q i)) big
      complete := fun x => by
        have hx : x.1 ∈ big := by
          simp only [big, Fintype.mem_piFinset]
          exact fun i j => (x.2 i).1 j
        exact Finset.mem_subtype.mpr hx }

/-- Product `g(p) = ∏_{i, j} p_{i, j}` of all `26 * (J + 1)` primes in a root list. -/
def rootListProd {N : ℕ} {L : ℝ} {J : ℕ} (p : ConcreteRootList N L J) : ℕ :=
  ∏ i : Fin 26, ∏ j : Fin (J + 1), p.1 i j

/-- **Proposition 4.1(3) (`paper/main.tex` line 511) — Concrete Endpoint `ℓ²`-Norm Bound (`C_f = 6`):**
For any complex endpoint function `f : ℕ × ℕ → ℂ` with `‖f (u, v)‖ ≤ 1`, its `σ`-weighted
squared norm over all marked physical box states `(u, v, p)` with `u ∈ [U, 16 U]`, `v ∈ [V, 2 V]`,
and `g(p) ∣ u` is at most `32 * U * V`, giving `√(...) ≤ 6 * (U * V)^(1/2)`. -/
theorem concreteEndpoint_norm_le {N J : ℕ} {U V L : ℝ}
    (hU : 0 < U) (hV : 0 < V)
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (f : ℕ × ℕ → ℂ) (hf : ∀ uv, ‖f uv‖ ≤ 1) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (J + 1)
    let boxU : Finset ℕ := Finset.Icc 1 (Nat.floor (16 * U))
    let boxV : Finset ℕ := Finset.Icc 1 (Nat.floor (2 * V))
    σ * ∑ p : ConcreteRootList N L J,
      ∑ u ∈ boxU.filter (fun u => rootListProd p ∣ u),
        ∑ v ∈ boxV, ‖f (u, v)‖ ^ 2 ≤ 32 * U * V ∧
    Real.sqrt (σ * ∑ p : ConcreteRootList N L J,
      ∑ u ∈ boxU.filter (fun u => rootListProd p ∣ u),
        ∑ v ∈ boxV, ‖f (u, v)‖ ^ 2) ≤ 6 * (U * V) ^ ((1 : ℝ) / 2) := by
  intro σ boxU boxV
  have hσ_pos : 0 < σ := Finset.prod_pos (fun i _ => pow_pos (inv_pos.mpr (hV_pos i)) _)
  have hVcard : (boxV.card : ℝ) ≤ 2 * V := by
    have h1 : boxV.card = Nat.floor (2 * V) := by dsimp only [boxV]; simp
    rw [h1]; exact Nat.floor_le (by positivity)
  have hUcard : ∀ p : ConcreteRootList N L J,
      ((boxU.filter (fun u => rootListProd p ∣ u)).card : ℝ) ≤ 16 * U / (rootListProd p : ℝ) := by
    intro p
    have hg_pos : 0 < rootListProd p :=
      Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => (mem_omega27Band_iff.mp ((p.2 i).1 j)).1.pos))
    have hg_pos_r : (0 : ℝ) < (rootListProd p : ℝ) := by exact_mod_cast hg_pos
    have hsub : boxU.filter (fun u => rootListProd p ∣ u) ⊆
        (Finset.Icc 1 (Nat.floor (16 * U) / rootListProd p)).image (fun m => rootListProd p * m) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_box, m, rfl⟩
      rcases Finset.mem_Icc.mp hu_box with ⟨h1, h2⟩
      have hm1 : 1 ≤ m := by
        by_contra h0; push Not at h0
        have : m = 0 := by omega
        subst this; simp at h1
      have hm2 : m ≤ Nat.floor (16 * U) / rootListProd p := (Nat.le_div_iff_mul_le hg_pos).mpr (by linarith)
      exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩, rfl⟩
    have hcn : (boxU.filter (fun u => rootListProd p ∣ u)).card ≤ Nat.floor (16 * U) / rootListProd p := by
      calc
        (boxU.filter (fun u => rootListProd p ∣ u)).card
            ≤ ((Finset.Icc 1 (Nat.floor (16 * U) / rootListProd p)).image (fun m => rootListProd p * m)).card :=
              Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (Nat.floor (16 * U) / rootListProd p)).card := Finset.card_image_le
        _ = Nat.floor (16 * U) / rootListProd p := by simp
    have hcr : ((boxU.filter (fun u => rootListProd p ∣ u)).card : ℝ) ≤
        ((Nat.floor (16 * U) / rootListProd p : ℕ) : ℝ) := by exact_mod_cast hcn
    calc
      ((boxU.filter (fun u => rootListProd p ∣ u)).card : ℝ)
          ≤ ((Nat.floor (16 * U) / rootListProd p : ℕ) : ℝ) := hcr
      _ ≤ (Nat.floor (16 * U) : ℝ) / (rootListProd p : ℝ) := Nat.cast_div_le
      _ ≤ (16 * U) / (rootListProd p : ℝ) :=
            div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (le_of_lt hg_pos_r)
  have hinner : ∀ p : ConcreteRootList N L J,
      ∑ u ∈ boxU.filter (fun u => rootListProd p ∣ u), ∑ v ∈ boxV, ‖f (u, v)‖ ^ 2 ≤
        (32 * U * V) / (rootListProd p : ℝ) := by
    intro p
    have h1 : ∀ u ∈ boxU.filter (fun u => rootListProd p ∣ u),
        ∑ v ∈ boxV, ‖f (u, v)‖ ^ 2 ≤ 2 * V := by
      intro u _
      calc
        ∑ v ∈ boxV, ‖f (u, v)‖ ^ 2 ≤ ∑ _v ∈ boxV, (1 : ℝ) :=
          Finset.sum_le_sum (fun v _ => by
            have := hf (u, v); have := norm_nonneg (f (u, v)); nlinarith)
        _ = (boxV.card : ℝ) := by simp
        _ ≤ 2 * V := hVcard
    calc
      ∑ u ∈ boxU.filter (fun u => rootListProd p ∣ u), ∑ v ∈ boxV, ‖f (u, v)‖ ^ 2
          ≤ ∑ _u ∈ boxU.filter (fun u => rootListProd p ∣ u), (2 * V) := Finset.sum_le_sum h1
      _ = ((boxU.filter (fun u => rootListProd p ∣ u)).card : ℝ) * (2 * V) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * U / (rootListProd p : ℝ)) * (2 * V) := mul_le_mul_of_nonneg_right (hUcard p) (by positivity)
      _ = (32 * U * V) / (rootListProd p : ℝ) := by ring
  have hsum_recip : σ * ∑ p : ConcreteRootList N L J, (rootListProd p : ℝ)⁻¹ ≤ 1 := by
    let fullSet : Finset (∀ i : Fin 26, Fin (J + 1) → ℕ) :=
      Fintype.piFinset (fun i : Fin 26 => Fintype.piFinset (fun _ : Fin (J + 1) => omega27Band N L i))
    have hinj : Set.InjOn (Subtype.val : ConcreteRootList N L J → _)
        ((Finset.univ : Finset (ConcreteRootList N L J)) : Set (ConcreteRootList N L J)) :=
      fun _ _ _ _ h => Subtype.ext h
    have hsub : (Finset.univ : Finset (ConcreteRootList N L J)).image Subtype.val ⊆ fullSet := by
      intro q hq; rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
      rw [Fintype.mem_piFinset]; intro i; rw [Fintype.mem_piFinset]; intro j; exact (p.2 i).1 j
    have hrew : ∀ p : ConcreteRootList N L J,
        σ * (rootListProd p : ℝ)⁻¹ =
          ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * (p.1 i j : ℝ))⁻¹ := by
      intro p
      dsimp only [σ, rootListProd]; push_cast
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← Finset.prod_inv_distrib,
        show (omega27BandMass N L i)⁻¹ ^ (J + 1) =
          ∏ _j : Fin (J + 1), (omega27BandMass N L i)⁻¹ by simp]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => by rw [mul_inv])
    have hsum_full :
        (∑ q ∈ fullSet, ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * (q i j : ℝ))⁻¹) = 1 :=
      sum_piFinset_band_inv_eq_one (J + 1) hV_pos
    calc
      σ * ∑ p : ConcreteRootList N L J, (rootListProd p : ℝ)⁻¹
          = ∑ p : ConcreteRootList N L J, σ * (rootListProd p : ℝ)⁻¹ := Finset.mul_sum _ _ _
      _ = ∑ p : ConcreteRootList N L J,
            ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * (p.1 i j : ℝ))⁻¹ :=
          Finset.sum_congr rfl (fun p _ => hrew p)
      _ = ∑ q ∈ (Finset.univ : Finset (ConcreteRootList N L J)).image Subtype.val,
            ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * (q i j : ℝ))⁻¹ := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]; rfl
      _ ≤ ∑ q ∈ fullSet,
            ∏ i : Fin 26, ∏ j : Fin (J + 1), (omega27BandMass N L i * (q i j : ℝ))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
            Finset.prod_nonneg (fun i _ => Finset.prod_nonneg (fun j _ =>
              inv_nonneg.mpr (mul_nonneg (le_of_lt (hV_pos i)) (Nat.cast_nonneg _)))))
      _ = 1 := hsum_full
  have hsq_bd :
      σ * ∑ p : ConcreteRootList N L J,
        ∑ u ∈ boxU.filter (fun u => rootListProd p ∣ u),
          ∑ v ∈ boxV, ‖f (u, v)‖ ^ 2 ≤ 32 * U * V := by
    calc
      σ * ∑ p : ConcreteRootList N L J,
          ∑ u ∈ boxU.filter (fun u => rootListProd p ∣ u), ∑ v ∈ boxV, ‖f (u, v)‖ ^ 2
          ≤ σ * ∑ p : ConcreteRootList N L J, (32 * U * V) / (rootListProd p : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p _ => hinner p)) (le_of_lt hσ_pos)
      _ = (32 * U * V) * (σ * ∑ p : ConcreteRootList N L J, (rootListProd p : ℝ)⁻¹) := by
            simp_rw [div_eq_mul_inv, ← Finset.mul_sum]; ring
      _ ≤ (32 * U * V) * 1 := mul_le_mul_of_nonneg_left hsum_recip (by positivity)
      _ = 32 * U * V := mul_one _
  refine ⟨hsq_bd, ?_⟩
  calc
    Real.sqrt (σ * ∑ p : ConcreteRootList N L J,
      ∑ u ∈ boxU.filter (fun u => rootListProd p ∣ u),
        ∑ v ∈ boxV, ‖f (u, v)‖ ^ 2)
        ≤ Real.sqrt (32 * U * V) := Real.sqrt_le_sqrt hsq_bd
    _ ≤ Real.sqrt (36 * (U * V)) := Real.sqrt_le_sqrt (by nlinarith)
    _ = Real.sqrt 36 * Real.sqrt (U * V) := Real.sqrt_mul (by norm_num) (U * V)
    _ = 6 * (U * V) ^ ((1 : ℝ) / 2) := by
          rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow]

/-- **Enlargement Membership (`paper/main.tex` eq. `(eq:enlarge-roots)`):**
Every primitive integer point `(u, v) ∈ [U, 16 U] × [V, 2 V]` belongs to `cor32RootSet U V N 1 ...`
(since `detH_c N hu hcop / u ∈ [0, 1)` automatically!). -/
lemma mem_primRoots_of_box_prim {N : ℕ} {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    {uv : ℕ × ℕ} (hu_lo : U ≤ (uv.1 : ℝ)) (hu_hi : (uv.1 : ℝ) ≤ 16 * U)
    (hv_lo : V ≤ (uv.2 : ℝ)) (hv_hi : (uv.2 : ℝ) ≤ 2 * V)
    (hu1 : 1 ≤ uv.1) (hv1 : 1 ≤ uv.2) (hcop : Nat.Coprime uv.1 uv.2) :
    uv ∈ cor32RootSet U V (N : ℤ) 1 (fun _ => (1, 0))
      (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1) := by
  unfold cor32RootSet
  rw [Finset.mem_filter]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, Nat.le_floor hu_hi⟩,
      Finset.mem_Icc.mpr ⟨hv1, Nat.le_floor (by linarith)⟩⟩
  · exact ⟨(one_le_div hU).mpr hu_lo, (div_le_iff₀ hU).mpr hu_hi⟩
  · exact ⟨(one_le_div hV).mpr hv_lo, (div_le_iff₀ hV).mpr hv_hi⟩
  · refine ⟨hu1, hcop, ?_, ?_⟩
    · have hspec := detHCompletion_spec (N : ℤ) hu1 hcop
      have hc0 : (0 : ℝ) ≤ (detH_c (N : ℤ) hu1 hcop : ℝ) := by exact_mod_cast hspec.1
      have hcu : (detH_c (N : ℤ) hu1 hcop : ℝ) < (uv.1 : ℝ) := by exact_mod_cast hspec.2.1
      have hu_pos : (0 : ℝ) < (uv.1 : ℝ) := by exact_mod_cast hu1
      exact ⟨div_nonneg hc0 (le_of_lt hu_pos), (div_lt_one hu_pos).mpr hcu⟩
    · intro p hp; simp at hp

/-- **Concrete Minor-Arc `(RE1)` Instantiation on `omega27Dyads L` (`K = 26`, `A = 5.2`):**
Directly instantiates `RootToIntegral2R.conservative_minor_arc_RE1_omega27_concrete` on the
paper's concrete dyad family `omega27Dyads L` (`d₀ k = 2^k`, `U_of k = d₀ k * Y * M`, `V_of k = N₂`,
`X = M * N₂`), discharging uniformly over ALL `k ∈ omega27Dyads L`:
- dyad count `C_d = 80` and scale identities (`omega27Dyads_card_le`, `omega27Dyad_scales`),
- all 6 root-to-integral / local-moment / budget hypotheses with `C_M = 6`
  (`concreteOmega27Dyad_uniform_root_package`, built from `ConcreteOmega27Dyad` and
  `ConcreteOmega27WalkEnvelopes`), and
- the full Proposition 4.5(2) dyad-summed one-edge bound (`concreteOmega27_oneEdge_dyad_sum_bound`). -/
theorem concreteOmega27_minor_arc_RE1_instantiated (C_N C_H C_X C_Δ C_f : ℝ)
    (hCN : 1 ≤ C_N) (hCH : 0 < C_H) (hCX : 1 ≤ C_X) (hCΔ : 0 ≤ C_Δ) (hCf : 0 ≤ C_f) :
    ∃ (C_tot L₀ : ℝ), 0 ≤ C_tot ∧ 2 ≤ L₀ ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {M N₂ Y x L : ℝ},
        L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
        Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) / 4 ≤ Y →
        Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)) →
        (hM2 : 2 ≤ M) → (hN₂2 : 2 ≤ N₂) →
        x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
        (N : ℝ) ≤ C_H * (M * N₂) → M * N₂ ≤ C_X * (N : ℝ) →
        ∃ (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
          (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y),
          ∀ (pair_T pair_A diff_TA direct_abs adjoint_abs norm_f sup_f : ℤ → ℝ),
            (∀ k ∈ omega27Dyads L, pair_T k ≤ pair_A k + diff_TA k) →
            (∀ k ∈ omega27Dyads L, diff_TA k ≤ direct_abs k + adjoint_abs k) →
            (∀ k ∈ omega27Dyads L, 0 ≤ norm_f k) →
            (∀ k ∈ omega27Dyads L, 0 ≤ sup_f k) →
            (∀ k ∈ omega27Dyads L, norm_f k ≤ C_f * (dyadD0 k * (M * N₂) * Y) ^ ((1 : ℝ) / 2)) →
            (∀ k ∈ omega27Dyads L, sup_f k ≤ 1) →
            (∀ k ∈ omega27Dyads L,
              let D := concreteOmega27Dyad N hN (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L
                (dyadU_pos (by linarith : 0 < M) hY k) (dyadV_pos (by linarith : 0 < N₂) k) (dyadD0_pos k) hY hP_disj hV_pos
              let primRoots := cor32RootSet (dyadU M Y k) (dyadV N₂ k) (N : ℤ) 1 (fun _ => (1, 0))
                (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)
              pair_A k ≤ C_Δ * (sup_f k) ^ ((1 : ℝ) / (concreteR L : ℝ)) *
                (norm_f k) ^ (2 - (1 : ℝ) / (concreteR L : ℝ)) *
                (∑ uv ∈ primRoots, D.F_R_walk (concreteR L) uv) ^ ((1 : ℝ) / (2 * (concreteR L : ℝ)))) →
            (∀ k ∈ omega27Dyads L,
              direct_abs k / (dyadD0 k * (M * N₂) * Y) ≤
                concreteOneEdgeDirectSum N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L hP_disj hV_pos hY) →
            (∀ k ∈ omega27Dyads L,
              adjoint_abs k / (dyadD0 k * (M * N₂) * Y) ≤
                concreteOneEdgeAdjointSum N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L hP_disj hV_pos hY) →
            ∑ k ∈ omega27Dyads L, pair_T k / dyadD0 k ≤
              C_tot * (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by
  obtain ⟨L_rt, hLrt_2, hRootPkg⟩ := concreteOmega27Dyad_uniform_root_package C_N C_H C_X hCN hCH hCX
  obtain ⟨C_one, L_oe, hCone_nn, hLoe_2, hOneEdge⟩ :=
    concreteOmega27_oneEdge_dyad_sum_bound C_N C_H C_X hCN hCH hCX
  let C_F : ℝ := (15 / (Real.pi ^ 2 / 6) + 3) * 6
  let C_tot : ℝ := 80 * C_Δ * (max 1 C_f) ^ (2 : ℕ) * (max 1 C_F) + C_one
  let L₀ : ℝ := max L_rt L_oe
  have hL₀_2 : 2 ≤ L₀ := le_trans hLrt_2 (le_max_left _ _)
  refine ⟨C_tot, L₀, by positivity, hL₀_2, ?_⟩
  intro N hN M N₂ Y x L hL hx_exp hlogN hY_lo hY_hi hM2 hN₂2 hMx hN₂x hN_bd hX_le
  have hL_rt : L_rt ≤ L := le_trans (le_max_left _ _) hL
  have hL_oe : L_oe ≤ L := le_trans (le_max_right _ _) hL
  have hL_ge2 : 2 ≤ L := le_trans hL₀_2 hL
  have hL_ge1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hY_lo_001 : Real.exp (26 * L ^ (0.001 : ℝ)) / 4 ≤ Y := by
    have h1 : L ^ (0.001 : ℝ) ≤ L ^ ((0.001 : ℝ) + 1 / 27000) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
    have h2 : Real.exp (26 * L ^ (0.001 : ℝ)) / 4 ≤ Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) / 4 :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    exact h2.trans hY_lo
  obtain ⟨hP_disj, hV_pos, hY, E_Bonf, E_bdry, E_disc, hPkg⟩ :=
    hRootPkg hN hL_rt hx_exp hlogN hY_lo_001 hY_hi hM2 hN₂2 hMx hN₂x hN_bd hX_le
  refine ⟨hP_disj, hV_pos, hY, ?_⟩
  intro pair_T pair_A diff_TA direct_abs adjoint_abs norm_f sup_f
    htri_TA hsplit hnorm_nn hsup_nn hnorm_le hsup_le hspec hdir hadj
  have hR_ge1 : 1 ≤ concreteR L :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos hL0 _) (by norm_num)))
  have hY1 : 1 ≤ Y := by
    have h4 : 4 ≤ Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) := by
      have := Real.one_le_rpow hL_ge1 (by norm_num : (0 : ℝ) ≤ 0.001 + 1 / 27000)
      linarith [Real.add_one_le_exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000))]
    linarith
  -- Define `F_R` and `M_ref` globally on `ℤ` (supported on `omega27Dyads L`).
  let primRootsFn : ℤ → Finset (ℕ × ℕ) := fun k =>
    cor32RootSet (dyadU M Y k) (dyadV N₂ k) (N : ℤ) 1 (fun _ => (1, 0))
      (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)
  let F_R_fn : ℤ → ℕ × ℕ → ℝ := fun k uv =>
    if hk : k ∈ omega27Dyads L then
      have hsc := omega27Dyad_scales hL_ge1 hY1 hM2 hN₂2 hMx hN₂x hN_bd hCH hk
      (concreteOmega27Dyad N hN (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L
        hsc.2.2.2.1 hsc.2.2.2.2.1 hsc.2.1 hY hP_disj hV_pos).F_R_walk (concreteR L) uv
    else 0
  let M_ref_fn : ℤ → ℝ × ℝ × ℝ → ℝ := fun k p =>
    if hk : k ∈ omega27Dyads L then
      have hsc := omega27Dyad_scales hL_ge1 hY1 hM2 hN₂2 hMx hN₂x hN_bd hCH hk
      (concreteOmega27Dyad N hN (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L
        hsc.2.2.2.1 hsc.2.2.2.2.1 hsc.2.1 hY hP_disj hV_pos).M_ref_walk (concreteR L) p
    else 0
  have hone_bd := hOneEdge hN hP_disj hV_pos hY hL_oe hx_exp hlogN hY_lo hY_hi hM2 hN₂2 hMx hN₂x hN_bd hX_le
    diff_TA direct_abs adjoint_abs hsplit hdir hadj
  have hRE1 := conservative_minor_arc_RE1_omega27_concrete (omega27Dyads L)
    dyadD0 (dyadU M Y) (dyadV N₂) pair_T pair_A diff_TA norm_f sup_f
    primRootsFn F_R_fn M_ref_fn E_Bonf E_bdry E_disc
    (X := M * N₂) (Y := Y) (L := L)
    (C_Δ := C_Δ) (C_f := C_f) (C_M := 6) (C_d := 80) (C_one := C_one) (R := concreteR L)
    (by positivity) hY hL_ge1 hR_ge1 hCΔ hCf (by norm_num) (by norm_num) hCone_nn
    (omega27Dyads_card_le hL_ge1)
    (fun k _ => by unfold dyadD0; exact zpow_pos (by norm_num) k)
    (fun k _ => by unfold dyadU dyadV; ring)
    htri_TA hnorm_nn hsup_nn
    (fun k hk => by
      have hp := (hPkg k hk).1
      simpa only [F_R_fn, dif_pos hk, primRootsFn] using hp)
    (fun k hk => by
      have hs := hspec k hk
      simpa only [F_R_fn, dif_pos hk, primRootsFn] using hs)
    hnorm_le hsup_le
    (fun k hk => by
      have hp := (hPkg k hk).2.1
      simpa only [F_R_fn, M_ref_fn, dif_pos hk, primRootsFn] using hp)
    (fun k hk => by
      have hp := (hPkg k hk).2.2.1
      simpa only [M_ref_fn, dif_pos hk] using hp)
    (fun k hk => by
      have hp := (hPkg k hk).2.2.2.1
      simpa only [M_ref_fn, dif_pos hk] using hp)
    (fun k hk => (hPkg k hk).2.2.2.2.1)
    (fun k hk => (hPkg k hk).2.2.2.2.2.1)
    (fun k hk => (hPkg k hk).2.2.2.2.2.2)
    hone_bd
  -- Bound the `R`-dependent constant by the `R`-independent constant `C_tot`!
  have hR_pos : (0 : ℝ) < (concreteR L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR_ge1)
  have hR_ge1_r : (1 : ℝ) ≤ (concreteR L : ℝ) := by exact_mod_cast hR_ge1
  have hCf_pow : C_f ^ (2 - (1 : ℝ) / (concreteR L : ℝ)) ≤ (max 1 C_f) ^ (2 : ℕ) := by
    have h1 : 0 ≤ 2 - (1 : ℝ) / (concreteR L : ℝ) := by
      have : (1 : ℝ) / (concreteR L : ℝ) ≤ 1 := (div_le_one hR_pos).mpr hR_ge1_r
      linarith
    have h2 : 2 - (1 : ℝ) / (concreteR L : ℝ) ≤ 2 := by linarith [div_nonneg zero_le_one (le_of_lt hR_pos)]
    calc
      C_f ^ (2 - (1 : ℝ) / (concreteR L : ℝ))
          ≤ (max 1 C_f) ^ (2 - (1 : ℝ) / (concreteR L : ℝ)) :=
            Real.rpow_le_rpow hCf (le_max_right _ _) h1
      _ ≤ (max 1 C_f) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) h2
      _ = (max 1 C_f) ^ (2 : ℕ) := Real.rpow_natCast _ 2
  have hCF_pow : C_F ^ ((1 : ℝ) / (2 * (concreteR L : ℝ))) ≤ max 1 C_F := by
    have hCF_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
    have h1 : (1 : ℝ) / (2 * (concreteR L : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc
      C_F ^ ((1 : ℝ) / (2 * (concreteR L : ℝ)))
          ≤ (max 1 C_F) ^ ((1 : ℝ) / (2 * (concreteR L : ℝ))) :=
            Real.rpow_le_rpow hCF_nn (le_max_right _ _) (by positivity)
      _ ≤ (max 1 C_F) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) h1
      _ = max 1 C_F := Real.rpow_one _
  have hconst_le :
      80 * C_Δ * C_f ^ (2 - (1 : ℝ) / (concreteR L : ℝ)) *
        ((15 / (Real.pi ^ 2 / 6) + 3) * 6) ^ ((1 : ℝ) / (2 * (concreteR L : ℝ))) + C_one ≤ C_tot := by
    dsimp only [C_tot, C_F] at hCF_pow ⊢
    have h1 : 80 * C_Δ * C_f ^ (2 - (1 : ℝ) / (concreteR L : ℝ)) ≤ 80 * C_Δ * (max 1 C_f) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left hCf_pow (by positivity)
    have h2 : 80 * C_Δ * C_f ^ (2 - (1 : ℝ) / (concreteR L : ℝ)) *
        ((15 / (Real.pi ^ 2 / 6) + 3) * 6) ^ ((1 : ℝ) / (2 * (concreteR L : ℝ))) ≤
        80 * C_Δ * (max 1 C_f) ^ (2 : ℕ) * max 1 ((15 / (Real.pi ^ 2 / 6) + 3) * 6) :=
      mul_le_mul h1 hCF_pow (Real.rpow_nonneg (by positivity) _) (by positivity)
    linarith
  have hXY_L_nn : 0 ≤ (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by positivity
  calc
    ∑ k ∈ omega27Dyads L, pair_T k / dyadD0 k
        ≤ (80 * C_Δ * C_f ^ (2 - (1 : ℝ) / (concreteR L : ℝ)) *
            ((15 / (Real.pi ^ 2 / 6) + 3) * 6) ^ ((1 : ℝ) / (2 * (concreteR L : ℝ))) + C_one) *
          (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := hRE1
    _ = (80 * C_Δ * C_f ^ (2 - (1 : ℝ) / (concreteR L : ℝ)) *
            ((15 / (Real.pi ^ 2 / 6) + 3) * 6) ^ ((1 : ℝ) / (2 * (concreteR L : ℝ))) + C_one) *
          ((M * N₂) * Y * L ^ (-(5.2 : ℝ))) := by ring
    _ ≤ C_tot * ((M * N₂) * Y * L ^ (-(5.2 : ℝ))) := mul_le_mul_of_nonneg_right hconst_le hXY_L_nn
    _ = C_tot * (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by ring

/-- **Full Block-Operator Minor-Arc `(RE1)` Assembly on `omega27Dyads L` (`C_Δ = 3`, `C_M = 6`, `C_d = 80`):**
Connects a concrete family of physical projective-block operators `(T_λ, S_λ, Π_λ)` on
`Ω ∩ C_λ` (`λ : (ZMod N)ˣ`) across all dyads `k ∈ omega27Dyads L` directly to:
1. `ReflectedBlockConjugacy.primitive_block_card_le` + `omega27Dyad_block_size_rpow_le` (`C_Δ = 3`),
2. `ReflectedBlockConjugacy.weighted_spectral_block_pairing_rpow` + `(eq:enlarge-roots)`
   (`mem_primRoots_of_box_prim` + pairwise disjointness of `C_λ`),
3. `Proposition45OneEdge.operator_split_and_adjoint` (`T = A + ((1-Π) K + Π K (1-Π))`),
4. `concreteOmega27_minor_arc_RE1_instantiated` (all concrete walk-envelope, root-to-integral,
   local-moment, budget, and Proposition 4.5(2) one-edge bounds discharged!),
yielding the complete dyad-summed bound
`∑ k ∈ omega27Dyads L, ‖σ * ∑ λ, ⟪f_k λ, T_k λ (f_k λ)⟫_ℂ‖ / dyadD0 k ≤ C_tot * X * Y * L^(-(5.2 : ℝ))`! -/
theorem concreteOmega27_block_operator_RE1 (C_N C_H C_X C_f : ℝ)
    (hCN : 1 ≤ C_N) (hCH : 0 < C_H) (hCX : 1 ≤ C_X) (hCf : 0 ≤ C_f) :
    ∃ (C_tot L₀ : ℝ), 0 ≤ C_tot ∧ 2 ≤ L₀ ∧
      ∀ {N : ℕ} [NeZero N] {M N₂ Y x L : ℝ},
        L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
        Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) / 4 ≤ Y →
        Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)) →
        (hM2 : 2 ≤ M) → (hN₂2 : 2 ≤ N₂) →
        x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
        (N : ℝ) ≤ C_H * (M * N₂) → M * N₂ ≤ C_X * (N : ℝ) →
        ∃ (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
          (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y),
          let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
          ∀ {S : ℤ → (ZMod N)ˣ → Type*}
            [∀ k l, Fintype (S k l)] [∀ k l, DecidableEq (S k l)]
            (T_op S_op P_op : ∀ k l, EuclideanSpace ℂ (S k l) →ₗ[ℂ] EuclideanSpace ℂ (S k l))
            (V_blk : ℤ → (ZMod N)ˣ → Finset (ℕ × ℕ))
            (coeff : ℤ → (ZMod N)ˣ → ℕ × ℕ → ℂ)
            (u : ∀ k l, ℕ × ℕ → EuclideanSpace ℂ (S k l)),
            -- Self-adjointness of `S_op`, `P_op`, and `S_op`-invariance of `f_k l`:
            (∀ k ∈ omega27Dyads L, ∀ l, LinearMap.adjoint (S_op k l) = S_op k l) →
            (∀ k ∈ omega27Dyads L, ∀ l, LinearMap.adjoint (P_op k l) = P_op k l) →
            (∀ k ∈ omega27Dyads L, ∀ l,
              S_op k l (∑ P ∈ V_blk k l, coeff k l P • u k l P) = ∑ P ∈ V_blk k l, coeff k l P • u k l P) →
            -- Physical projective block `V_blk k l ⊆ Ω_k ∩ C_l` (with `(u, N) = 1`):
            (∀ k ∈ omega27Dyads L, ∀ l, ∀ P ∈ V_blk k l,
              dyadU M Y k ≤ (P.1 : ℝ) ∧ (P.1 : ℝ) ≤ 16 * dyadU M Y k ∧
              dyadV N₂ k ≤ (P.2 : ℝ) ∧ (P.2 : ℝ) ≤ 2 * dyadV N₂ k ∧
              1 ≤ P.1 ∧ 1 ≤ P.2 ∧ Nat.Coprime P.1 P.2 ∧ Nat.Coprime P.1 N ∧
              ((P.2 : ℤ) : ZMod N) = (l : ZMod N) * ((P.1 : ℤ) : ZMod N)) →
            -- Endpoint bounds (`‖coeff‖ ≤ 1`, `‖f_k‖_σ ≤ C_f * (d₀ k * X * Y)^(1/2)`):
            (∀ k ∈ omega27Dyads L, ∀ l, ∀ P ∈ V_blk k l, ‖coeff k l P‖ ≤ 1) →
            (∀ k ∈ omega27Dyads L,
              Real.sqrt (σ * ∑ l : (ZMod N)ˣ, ‖∑ P ∈ V_blk k l, coeff k l P • u k l P‖ ^ 2) ≤
                C_f * (dyadD0 k * (M * N₂) * Y) ^ ((1 : ℝ) / 2)) →
            -- Conjugacy comparison (`A_λ` return moment ≤ reflected local `D_k.F_R_walk R P`):
            (∀ k ∈ omega27Dyads L,
              let D := concreteOmega27Dyad N (NeZero.pos N) (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L
                (dyadU_pos (by linarith : 0 < M) hY k) (dyadV_pos (by linarith : 0 < N₂) k) (dyadD0_pos k) hY hP_disj hV_pos
              ∀ l, ∀ P ∈ V_blk k l,
                let A_op := P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l
                σ * (⟪u k l P, ((A_op ∘ₗ LinearMap.adjoint A_op) ^ concreteR L) (u k l P)⟫_ℂ).re ≤
                  D.F_R_walk (concreteR L) P) →
            -- Concrete one-edge direct & adjoint excluded-endpoint bounds:
            (∀ k ∈ omega27Dyads L,
              (∑ l : (ZMod N)ˣ,
                let f_l := ∑ P ∈ V_blk k l, coeff k l P • u k l P
                let K_l := S_op k l ∘ₗ T_op k l ∘ₗ S_op k l
                σ * ‖⟪(1 - P_op k l) f_l, K_l f_l⟫_ℂ‖) / (dyadD0 k * (M * N₂) * Y) ≤
              concreteOneEdgeDirectSum N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L hP_disj hV_pos hY) →
            (∀ k ∈ omega27Dyads L,
              (∑ l : (ZMod N)ˣ,
                let f_l := ∑ P ∈ V_blk k l, coeff k l P • u k l P
                let K_l := S_op k l ∘ₗ T_op k l ∘ₗ S_op k l
                σ * ‖⟪(1 - P_op k l) f_l, (LinearMap.adjoint K_l) (P_op k l f_l)⟫_ℂ‖) /
                  (dyadD0 k * (M * N₂) * Y) ≤
              concreteOneEdgeAdjointSum N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L hP_disj hV_pos hY) →
            ∑ k ∈ omega27Dyads L,
              ‖(σ : ℂ) * ∑ l : (ZMod N)ˣ,
                ⟪∑ P ∈ V_blk k l, coeff k l P • u k l P,
                  T_op k l (∑ P ∈ V_blk k l, coeff k l P • u k l P)⟫_ℂ‖ / dyadD0 k ≤
              C_tot * (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by
  obtain ⟨C_tot, L_re1, hCtot_nn, hLre1_2, hRE1⟩ :=
    concreteOmega27_minor_arc_RE1_instantiated C_N C_H C_X 3 C_f hCN hCH hCX (by norm_num) hCf
  obtain ⟨L_blk, _, hBlk⟩ := omega27Dyad_block_size_rpow_le C_X hCX
  let L₀ : ℝ := max L_re1 L_blk
  refine ⟨C_tot, L₀, hCtot_nn, le_trans hLre1_2 (le_max_left _ _), ?_⟩
  intro N _ M N₂ Y x L hL hx_exp hlogN hY_lo hY_hi hM2 hN₂2 hMx hN₂x hN_bd hX_le
  have hN : 1 ≤ N := NeZero.pos N
  have hL_re1 : L_re1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_blk : L_blk ≤ L := le_trans (le_max_right _ _) hL
  have hL_ge2 : 2 ≤ L := le_trans hLre1_2 hL_re1
  have hL_ge1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hY1 : 1 ≤ Y := by
    have h4 : 4 ≤ Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) := by
      have := Real.one_le_rpow hL_ge1 (by norm_num : (0 : ℝ) ≤ 0.001 + 1 / 27000)
      linarith [Real.add_one_le_exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000))]
    linarith
  have hR_ge1 : 1 ≤ concreteR L :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos hL0 _) (by norm_num)))
  obtain ⟨hP_disj, hV_pos, hY, hInst⟩ :=
    hRE1 hN hL_re1 hx_exp hlogN hY_lo hY_hi hM2 hN₂2 hMx hN₂x hN_bd hX_le
  refine ⟨hP_disj, hV_pos, hY, ?_⟩
  dsimp only
  intro S _ _ T_op S_op P_op V_blk coeff u hS_sa hP_sa hSf hV_prop hcoeff hnorm_bd hconj hdir_op hadj_op
  let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
  have hσ_pos : 0 < σ := Finset.prod_pos (fun i _ => pow_pos (inv_pos.mpr (hV_pos i)) _)
  let pair_T : ℤ → ℝ := fun k =>
    ‖(σ : ℂ) * ∑ l : (ZMod N)ˣ,
      ⟪∑ P ∈ V_blk k l, coeff k l P • u k l P,
        T_op k l (∑ P ∈ V_blk k l, coeff k l P • u k l P)⟫_ℂ‖
  let pair_A : ℤ → ℝ := fun k =>
    ‖(σ : ℂ) * ∑ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ V_blk k l, coeff k l P • u k l P
      let A_l := P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l
      ⟪f_l, A_l f_l⟫_ℂ‖
  let direct_abs : ℤ → ℝ := fun k =>
    ∑ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ V_blk k l, coeff k l P • u k l P
      let K_l := S_op k l ∘ₗ T_op k l ∘ₗ S_op k l
      σ * ‖⟪(1 - P_op k l) f_l, K_l f_l⟫_ℂ‖
  let adjoint_abs : ℤ → ℝ := fun k =>
    ∑ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ V_blk k l, coeff k l P • u k l P
      let K_l := S_op k l ∘ₗ T_op k l ∘ₗ S_op k l
      σ * ‖⟪(1 - P_op k l) f_l, (LinearMap.adjoint K_l) (P_op k l f_l)⟫_ℂ‖
  let diff_TA : ℤ → ℝ := fun k => direct_abs k + adjoint_abs k
  let norm_f : ℤ → ℝ := fun k =>
    Real.sqrt (σ * ∑ l : (ZMod N)ˣ, ‖∑ P ∈ V_blk k l, coeff k l P • u k l P‖ ^ 2)
  let sup_f : ℤ → ℝ := fun _ => 1
  -- (1) Triangle inequality `pair_T k ≤ pair_A k + diff_TA k` via `operator_split_and_adjoint`!
  have htri_TA : ∀ k ∈ omega27Dyads L, pair_T k ≤ pair_A k + diff_TA k := by
    intro k hk
    dsimp only [pair_T, pair_A, diff_TA, direct_abs, adjoint_abs]
    have hdiff_le :
        ‖(σ : ℂ) * (∑ l : (ZMod N)ˣ,
            ⟪∑ P ∈ V_blk k l, coeff k l P • u k l P,
              T_op k l (∑ P ∈ V_blk k l, coeff k l P • u k l P)⟫_ℂ) -
          (σ : ℂ) * (∑ l : (ZMod N)ˣ,
            ⟪∑ P ∈ V_blk k l, coeff k l P • u k l P,
              (P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l)
                (∑ P ∈ V_blk k l, coeff k l P • u k l P)⟫_ℂ)‖ ≤
          (∑ l : (ZMod N)ˣ, σ * ‖⟪(1 - P_op k l) (∑ P ∈ V_blk k l, coeff k l P • u k l P),
            (S_op k l ∘ₗ T_op k l ∘ₗ S_op k l) (∑ P ∈ V_blk k l, coeff k l P • u k l P)⟫_ℂ‖) +
          (∑ l : (ZMod N)ˣ, σ * ‖⟪(1 - P_op k l) (∑ P ∈ V_blk k l, coeff k l P • u k l P),
            (LinearMap.adjoint (S_op k l ∘ₗ T_op k l ∘ₗ S_op k l))
              (P_op k l (∑ P ∈ V_blk k l, coeff k l P • u k l P))⟫_ℂ‖) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hσ_pos)]
      rw [← Finset.sum_add_distrib]
      calc
        σ * ‖∑ l : (ZMod N)ˣ, _‖
            ≤ σ * ∑ l : (ZMod N)ˣ, ‖⟪∑ P ∈ V_blk k l, coeff k l P • u k l P,
                T_op k l (∑ P ∈ V_blk k l, coeff k l P • u k l P)⟫_ℂ -
              ⟪∑ P ∈ V_blk k l, coeff k l P • u k l P,
                (P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l)
                  (∑ P ∈ V_blk k l, coeff k l P • u k l P)⟫_ℂ‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (le_of_lt hσ_pos)
        _ = ∑ l : (ZMod N)ˣ, σ * ‖_‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ l : (ZMod N)ˣ, (σ * _ + σ * _) := by
              refine Finset.sum_le_sum (fun l _ => ?_)
              have hsp := (operator_split_and_adjoint (T_op k l) (S_op k l) (P_op k l)
                (∑ P ∈ V_blk k l, coeff k l P • u k l P) (hS_sa k hk l) (hSf k hk l) (hP_sa k hk l)).2.2
              have hassoc : P_op k l ∘ₗ (S_op k l ∘ₗ T_op k l ∘ₗ S_op k l) ∘ₗ P_op k l =
                  P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l := by
                ext v; rfl
              rw [hassoc] at hsp
              have hmul := mul_le_mul_of_nonneg_left hsp (le_of_lt hσ_pos)
              linarith
    have htri := norm_le_norm_add_norm_sub'
      ((σ : ℂ) * ∑ l : (ZMod N)ˣ,
        ⟪∑ P ∈ V_blk k l, coeff k l P • u k l P, T_op k l (∑ P ∈ V_blk k l, coeff k l P • u k l P)⟫_ℂ)
      ((σ : ℂ) * ∑ l : (ZMod N)ˣ,
        ⟪∑ P ∈ V_blk k l, coeff k l P • u k l P,
          (P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l)
            (∑ P ∈ V_blk k l, coeff k l P • u k l P)⟫_ℂ)
    linarith
  -- (2) Spectral pairing `hspec` with `C_Δ = 3` via `weighted_spectral_block_pairing_rpow` +
  --     `primitive_block_card_le` + `omega27Dyad_block_size_rpow_le` + `(eq:enlarge-roots)`!
  have hspec : ∀ k ∈ omega27Dyads L,
      let D := concreteOmega27Dyad N hN (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L
        (dyadU_pos (by linarith : 0 < M) hY k) (dyadV_pos (by linarith : 0 < N₂) k) (dyadD0_pos k) hY hP_disj hV_pos
      let primRoots := cor32RootSet (dyadU M Y k) (dyadV N₂ k) (N : ℤ) 1 (fun _ => (1, 0))
        (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)
      pair_A k ≤ 3 * (sup_f k) ^ ((1 : ℝ) / (concreteR L : ℝ)) *
        (norm_f k) ^ (2 - (1 : ℝ) / (concreteR L : ℝ)) *
        (∑ uv ∈ primRoots, D.F_R_walk (concreteR L) uv) ^ ((1 : ℝ) / (2 * (concreteR L : ℝ))) := by
    intro k hk
    have hsc := omega27Dyad_scales hL_ge1 hY1 hM2 hN₂2 hMx hN₂x hN_bd hCH hk
    rcases hsc with ⟨_, hd0_pos, _, hU_pos, hV_pos', _, _, _, _, _, _⟩
    dsimp only [pair_A, norm_f, sup_f]
    let D := concreteOmega27Dyad N hN (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L
      hU_pos hV_pos' hd0_pos hY hP_disj hV_pos
    let primRoots := cor32RootSet (dyadU M Y k) (dyadV N₂ k) (N : ℤ) 1 (fun _ => (1, 0))
      (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)
    let B_max : ℝ := 1 + 2 * ((16 * dyadU M Y k) * (2 * dyadV N₂ k) / (N : ℝ))
    have hBmax_nn : 0 ≤ B_max := by dsimp only [B_max]; positivity
    -- Block cardinality bound `#(V_blk k l) ≤ B_max` via `primitive_block_card_le`!
    have hVcard : ∀ l : (ZMod N)ˣ, ((V_blk k l).card : ℝ) ≤ B_max := by
      intro l
      let lam : ℤ := ((l : ZMod N).val : ℤ)
      let emb : ℕ × ℕ → ℤ × ℤ := fun P => ((P.1 : ℤ), (P.2 : ℤ))
      have hinj : Set.InjOn emb (V_blk k l : Set (ℕ × ℕ)) := fun P _ Q _ h => by
        cases P; cases Q; simp only [emb, Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
      rw [← Finset.card_image_of_injOn hinj]
      refine primitive_block_card_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) lam
        (by positivity) (by positivity) ((V_blk k l).image emb) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
        have hpr := hV_prop k hk l P hP
        exact ⟨Int.natCast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hpr.2.2.2.2.1),
          Int.natCast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hpr.2.2.2.2.2.1)⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
        have hpr := hV_prop k hk l P hP
        exact ⟨by simpa [emb] using hpr.2.1, by simpa [emb] using hpr.2.2.2.1⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
        have hpr := hV_prop k hk l P hP
        simpa [emb, Int.gcd] using hpr.2.2.2.2.2.2.1
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩
        have hpr := hV_prop k hk l P hP
        have hzmod : (((P.2 : ℤ) - lam * (P.1 : ℤ) : ℤ) : ZMod N) = 0 := by
          push_cast
          have hlam : (lam : ZMod N) = (l : ZMod N) := by
            dsimp only [lam]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          have hEq := hpr.2.2.2.2.2.2.2.2
          simp only [Int.cast_natCast] at hEq
          rw [hlam, hEq, sub_self]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hzmod
    -- Apply `weighted_spectral_block_pairing_rpow` with `M_sup = 1`!
    have hpair := weighted_spectral_block_pairing_rpow
      (fun l => P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l)
      (V_blk k) (coeff k) (u k) σ B_max 1 hσ_pos hBmax_nn hVcard (hcoeff k hk) hR_ge1
    dsimp only at hpair
    -- Enlarge trace sum `(eq:enlarge-roots)`: `V_blk k l` are pairwise disjoint subsets of `primRoots`!
    have hdisj : Pairwise (fun l₁ l₂ : (ZMod N)ˣ => Disjoint (V_blk k l₁) (V_blk k l₂)) := by
      intro l₁ l₂ hne
      rw [Finset.disjoint_left]
      intro P hP1 hP2
      have h1 := hV_prop k hk l₁ P hP1
      have h2 := hV_prop k hk l₂ P hP2
      have hunit : IsUnit ((P.1 : ℤ) : ZMod N) := by
        rw [Int.cast_natCast]
        exact (ZMod.isUnit_iff_coprime P.1 N).mpr h1.2.2.2.2.2.2.2.1
      have heq : (l₁ : ZMod N) * ((P.1 : ℤ) : ZMod N) = (l₂ : ZMod N) * ((P.1 : ℤ) : ZMod N) :=
        h1.2.2.2.2.2.2.2.2.symm.trans h2.2.2.2.2.2.2.2.2
      have hval : (l₁ : ZMod N) = (l₂ : ZMod N) := hunit.mul_right_cancel heq
      exact hne (Units.ext hval)
    have hsub : Finset.univ.biUnion (V_blk k) ⊆ primRoots := by
      intro P hP
      rcases Finset.mem_biUnion.mp hP with ⟨l, _, hPl⟩
      have hpr := hV_prop k hk l P hPl
      exact mem_primRoots_of_box_prim hU_pos hV_pos' hpr.1 hpr.2.1 hpr.2.2.1 hpr.2.2.2.1
        hpr.2.2.2.2.1 hpr.2.2.2.2.2.1 hpr.2.2.2.2.2.2.1
    have htr_le :
        (∑ l : (ZMod N)ˣ, ∑ P ∈ V_blk k l,
          σ * (⟪u k l P, (((P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l) ∘ₗ
            LinearMap.adjoint (P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l)) ^ concreteR L)
            (u k l P)⟫_ℂ).re) ≤
        ∑ uv ∈ primRoots, D.F_R_walk (concreteR L) uv := by
      calc
        _ ≤ ∑ l : (ZMod N)ˣ, ∑ P ∈ V_blk k l, D.F_R_walk (concreteR L) P :=
              Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun P hP => hconj k hk l P hP))
        _ = ∑ P ∈ Finset.univ.biUnion (V_blk k), D.F_R_walk (concreteR L) P :=
              (Finset.sum_biUnion (fun l₁ _ l₂ _ hne => hdisj hne)).symm
        _ ≤ ∑ uv ∈ primRoots, D.F_R_walk (concreteR L) uv :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun uv huv _ =>
                concreteOmega27Dyad_F_R_walk_nonneg D hR_ge1 huv)
    have htr_nn : 0 ≤ ∑ l : (ZMod N)ˣ, ∑ P ∈ V_blk k l,
        σ * (⟪u k l P, (((P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l) ∘ₗ
          LinearMap.adjoint (P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l)) ^ concreteR L)
          (u k l P)⟫_ℂ).re :=
      Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun P _ =>
        mul_nonneg (le_of_lt hσ_pos) (inner_mul_adjoint_pow_re_nonneg _ _ _)))
    have hB_rpow : B_max ^ ((1 : ℝ) / (2 * (concreteR L : ℝ))) ≤ 3 :=
      (hBlk hN hL_blk hY1 hY_hi (by linarith) (by linarith) hX_le k hk).1
    have h1_rpow : (1 : ℝ) ^ ((1 : ℝ) / (concreteR L : ℝ)) = 1 := Real.one_rpow _
    rw [h1_rpow, mul_one]
    calc
      ‖(σ : ℂ) * ∑ l : (ZMod N)ˣ,
          ⟪∑ P ∈ V_blk k l, coeff k l P • u k l P,
            (P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l)
              (∑ P ∈ V_blk k l, coeff k l P • u k l P)⟫_ℂ‖
          ≤ (Real.sqrt (σ * ∑ l : (ZMod N)ˣ, ‖∑ P ∈ V_blk k l, coeff k l P • u k l P‖ ^ 2)) ^
              (2 - 1 / (concreteR L : ℝ)) *
            (B_max * 1 ^ 2 * (∑ l : (ZMod N)ˣ, ∑ P ∈ V_blk k l,
              σ * (⟪u k l P, (((P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l) ∘ₗ
                LinearMap.adjoint (P_op k l ∘ₗ S_op k l ∘ₗ T_op k l ∘ₗ S_op k l ∘ₗ P_op k l)) ^ concreteR L)
                (u k l P)⟫_ℂ).re)) ^ (1 / (2 * (concreteR L : ℝ))) := hpair
      _ ≤ (Real.sqrt (σ * ∑ l : (ZMod N)ˣ, ‖∑ P ∈ V_blk k l, coeff k l P • u k l P‖ ^ 2)) ^
              (2 - 1 / (concreteR L : ℝ)) *
            (B_max * (∑ uv ∈ primRoots, D.F_R_walk (concreteR L) uv)) ^ (1 / (2 * (concreteR L : ℝ))) := by
            rw [one_pow, mul_one]
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
            exact Real.rpow_le_rpow (mul_nonneg hBmax_nn htr_nn)
              (mul_le_mul_of_nonneg_left htr_le hBmax_nn) (by positivity)
      _ = B_max ^ (1 / (2 * (concreteR L : ℝ))) *
            (Real.sqrt (σ * ∑ l : (ZMod N)ˣ, ‖∑ P ∈ V_blk k l, coeff k l P • u k l P‖ ^ 2)) ^
              (2 - 1 / (concreteR L : ℝ)) *
            (∑ uv ∈ primRoots, D.F_R_walk (concreteR L) uv) ^ (1 / (2 * (concreteR L : ℝ))) := by
            rw [Real.mul_rpow hBmax_nn (le_trans htr_nn htr_le)]; ring
      _ ≤ 3 * (Real.sqrt (σ * ∑ l : (ZMod N)ˣ, ‖∑ P ∈ V_blk k l, coeff k l P • u k l P‖ ^ 2)) ^
              (2 - 1 / (concreteR L : ℝ)) *
            (∑ uv ∈ primRoots, D.F_R_walk (concreteR L) uv) ^ (1 / (2 * (concreteR L : ℝ))) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hB_rpow (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
              (Real.rpow_nonneg (le_trans htr_nn htr_le) _)
  exact hInst pair_T pair_A diff_TA direct_abs adjoint_abs norm_f sup_f
    htri_TA (fun _ _ => le_rfl)
    (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => zero_le_one)
    hnorm_bd (fun _ _ => le_rfl) hspec hdir_op hadj_op

end ConcreteRE1Assembly

/-! ## Section 5: Axiom Audit -/

#print axioms omega27Dyads_card_le
#print axioms omega27Dyads_covers_D
#print axioms omega27Dyad_block_size_rpow_le
#print axioms concreteOmega27Dyad_F_R_walk_nonneg
#print axioms concreteOmega27Dyad_b_norm_sq_le_three
#print axioms concreteOmega27Dyad_uniform_root_package
#print axioms concreteGoodStateData_badSet_volume_le_amin
#print axioms concreteOmega27_oneEdge_per_dyad_bound
#print axioms concreteOmega27_oneEdge_dyad_sum_bound
#print axioms concreteEndpoint_norm_le
#print axioms concreteOmega27_minor_arc_RE1_instantiated
#print axioms concreteOmega27_block_operator_RE1

end
end ConcreteOmega27RE1
