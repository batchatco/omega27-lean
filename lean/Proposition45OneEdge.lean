import OneEdgeLineCount
import GoodStateAndLatticeBox
import ReflectedBlockConjugacy
import ConservativeMinorArcAssembly

/-!
# Proposition 4.5(2): Reflected One-Edge Excluded-Endpoint Removal at `K = 26, A = 5.2`

Starting from `OneEdgeLineCount` (fixed-list application of concrete Corollary 3.2),
this file formalizes:

1. **Shared 3D Cube-Tiling Root-to-Integral Engine (`cube_tiling_cor32_root_to_integral`):**
   Tiles `[1, 16] × [1, 2] × [0, 1)` by `15 * M^3` cubes of side `1 / M` and compares the
   concrete `cor32RootSet` root count restricted to any measurable region `G` against its
   normalized 3D Lebesgue volume, tracking the **boundary volume error** `|Q_∂| / M^3` and
   the **arithmetic discrepancy error** `15 M^3 · C · S^4 · τ(|H|) · min(U, V)^(-1/32)`
   explicitly and separately.

2. **Concrete Boundary-Cube Count Lemmas (Zero Calculus):**
   - `boundaryCubes_refPosition_le`: counts boundary cubes for both reflected position
     cutoffs `𝒢_N(U s, V t₀, r') z ∈ [U, 16 U] × [V, 2 V]` via direct Lipschitz oscillation
     and monotone step-size bounds.
   - `boundaryCubes_distZ_mono_le`: counts boundary `r'`-slices for `‖m · φ(r')‖ ≤ ε` along
     any continuous strictly increasing map `φ` (handles both `φ(r') = r'` at the root in
     Prop 4.5(2) and `φ(r') = τ'(w_j)/τ'(z_j)` at every walk vertex in the `2R`-step formula).
   - `boundaryCubes_goodState_le`: bounds boundary cubes of the actual LWW `(4.26)–(4.27)`
     failing good-state set `E(p)` directly in terms of its concrete frequency list.

3. **Concrete Proposition 4.5(2) at `K = 26, A = 5.2`:**
   - `operator_split_and_adjoint`: exact operator difference identity `(eq:38-split)` and
     adjoint rerooting conjugation (`main.tex` line 741).
   - `oneEdge_failing_roots_bound`: applies `OneEdgeLineCount.edgeRoots_eq` + the cube-tiling
     engine to the actual failing-root set with both reflected position cutoffs and `E(p)`.
   - `card_h_of_tau'_in_interval_le_16` & `oneEdge_W0_W1_inner_bound`: exact `≤ 16` count for
     `h` per `t'` and evaluation of the `W₀` and `W₁` weights.
   - `oneEdge_error_exponents_omega27`: explicit verification of the `x^(-1/8000)` boundary
     volume exponent and the `x^(-47/8000)` arithmetic discrepancy exponent (`3/8000 - 1/160 = -47/8000`).
   - `proposition45_one_edge_omega27`: combines direct + adjoint endpoints and sums over dyads
     `d₀` to obtain the stated `O(X Y L^(-A-1))` bound at `K = 26, A = 5.2`.
-/

noncomputable section

open scoped BigOperators InnerProductSpace
open Real MeasureTheory
open RootCountAndLineEquidist Lemma31AndCor32Concrete OneEdgeLineCount
open GoodStateAndLatticeBox Goldbach.ReflectedBlockConjugacy ConservativeMinorArcAssembly

namespace Proposition45OneEdge

/-!
## Section 1: 3D Cube-Tiling Engine on `[1, 16] × [1, 2] × [0, 1)`
-/

/-- 3D Lebesgue measure on `ℝ × ℝ × ℝ`. -/
abbrev μ3 : Measure (ℝ × ℝ × ℝ) := volume.prod (volume.prod volume)

/-- The geometric root box `[1, 16] × [1, 2] × [0, 1)` in `(s, t₀, r')`. -/
def box3 : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (1 : ℝ) 16 ×ˢ (Set.Icc (1 : ℝ) 2 ×ˢ Set.Ico (0 : ℝ) 1)

lemma box3_measurableSet : MeasurableSet box3 :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Ico)

lemma μ3_box3 : μ3 box3 = ENNReal.ofReal 15 := by
  unfold μ3 box3
  rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, Real.volume_Ico]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; norm_num

/-- Index type for the `15 * M^3` cubes tiling `[1, 16] × [1, 2] × [0, 1)` with side `1 / M`. -/
abbrev CubeIdx (M : ℕ) := Fin (15 * M) × Fin M × Fin M

def cubeSlo (M : ℕ) (i : Fin (15 * M)) : ℝ := 1 + (i.val : ℝ) / (M : ℝ)
def cubeShi (M : ℕ) (i : Fin (15 * M)) : ℝ := 1 + ((i.val + 1 : ℕ) : ℝ) / (M : ℝ)
def cubeTlo (M : ℕ) (j : Fin M) : ℝ := 1 + (j.val : ℝ) / (M : ℝ)
def cubeThi (M : ℕ) (j : Fin M) : ℝ := 1 + ((j.val + 1 : ℕ) : ℝ) / (M : ℝ)
def cubeRlo (M : ℕ) (k : Fin M) : ℝ := (k.val : ℝ) / (M : ℝ)
def cubeRhi (M : ℕ) (k : Fin M) : ℝ := ((k.val + 1 : ℕ) : ℝ) / (M : ℝ)

/-- Disjoint slice predicates covering `[1, 16]`, `[1, 2]`, and `[0, 1)` with zero missed endpoints. -/
def inSliceS (M : ℕ) (i : Fin (15 * M)) (s : ℝ) : Prop :=
  cubeSlo M i ≤ s ∧ (if i.val + 1 = 15 * M then s ≤ cubeShi M i else s < cubeShi M i)

def inSliceT (M : ℕ) (j : Fin M) (t₀ : ℝ) : Prop :=
  cubeTlo M j ≤ t₀ ∧ (if j.val + 1 = M then t₀ ≤ cubeThi M j else t₀ < cubeThi M j)

def inSliceR (M : ℕ) (k : Fin M) (r' : ℝ) : Prop :=
  cubeRlo M k ≤ r' ∧ r' < cubeRhi M k

instance (M : ℕ) (i : Fin (15 * M)) : DecidablePred (inSliceS M i) := fun _ => Classical.dec _
instance (M : ℕ) (j : Fin M) : DecidablePred (inSliceT M j) := fun _ => Classical.dec _
instance (M : ℕ) (k : Fin M) : DecidablePred (inSliceR M k) := fun _ => Classical.dec _

/-- The 3D subset of `ℝ × ℝ × ℝ` corresponding to cube `c : CubeIdx M`. -/
def cubeSet (M : ℕ) (c : CubeIdx M) : Set (ℝ × ℝ × ℝ) :=
  {s | inSliceS M c.1 s} ×ˢ ({t₀ | inSliceT M c.2.1 t₀} ×ˢ {r' | inSliceR M c.2.2 r'})

lemma cubeS_bounds {M : ℕ} (hM : 1 ≤ M) (i : Fin (15 * M)) :
    1 ≤ cubeSlo M i ∧ cubeSlo M i ≤ cubeShi M i ∧ cubeShi M i ≤ 16 ∧
    cubeShi M i - cubeSlo M i = 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  dsimp only [cubeSlo, cubeShi]
  have h1 : 0 ≤ (i.val : ℝ) / (M : ℝ) := by positivity
  have h2 : (i.val : ℝ) / (M : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) / (M : ℝ) :=
    div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hM_pos)
  have h3 : ((i.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 15 := by
    rw [div_le_iff₀ hM_pos]
    have hi : i.val + 1 ≤ 15 * M := i.isLt
    have hir : ((i.val + 1 : ℕ) : ℝ) ≤ 15 * (M : ℝ) := by exact_mod_cast hi
    linarith
  have hdiff : 1 + ((i.val + 1 : ℕ) : ℝ) / (M : ℝ) - (1 + (i.val : ℝ) / (M : ℝ)) = 1 / (M : ℝ) := by
    push_cast; ring
  exact ⟨by linarith, by linarith, by linarith, hdiff⟩

lemma cubeT_bounds {M : ℕ} (hM : 1 ≤ M) (j : Fin M) :
    1 ≤ cubeTlo M j ∧ cubeTlo M j ≤ cubeThi M j ∧ cubeThi M j ≤ 2 ∧
    cubeThi M j - cubeTlo M j = 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  dsimp only [cubeTlo, cubeThi]
  have h1 : 0 ≤ (j.val : ℝ) / (M : ℝ) := by positivity
  have h2 : (j.val : ℝ) / (M : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / (M : ℝ) :=
    div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hM_pos)
  have h3 : ((j.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]
    exact_mod_cast (show j.val + 1 ≤ M from j.isLt)
  have hdiff : 1 + ((j.val + 1 : ℕ) : ℝ) / (M : ℝ) - (1 + (j.val : ℝ) / (M : ℝ)) = 1 / (M : ℝ) := by
    push_cast; ring
  exact ⟨by linarith, by linarith, by linarith, hdiff⟩

lemma cubeR_bounds {M : ℕ} (hM : 1 ≤ M) (k : Fin M) :
    0 ≤ cubeRlo M k ∧ cubeRlo M k ≤ cubeRhi M k ∧ cubeRhi M k ≤ 1 ∧
    cubeRhi M k - cubeRlo M k = 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  dsimp only [cubeRlo, cubeRhi]
  have h1 : 0 ≤ (k.val : ℝ) / (M : ℝ) := by positivity
  have h2 : (k.val : ℝ) / (M : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) / (M : ℝ) :=
    div_le_div_of_nonneg_right (by push_cast; linarith) (le_of_lt hM_pos)
  have h3 : ((k.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]
    exact_mod_cast (show k.val + 1 ≤ M from k.isLt)
  have hdiff : ((k.val + 1 : ℕ) : ℝ) / (M : ℝ) - (k.val : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
    push_cast; ring
  exact ⟨h1, h2, h3, hdiff⟩

lemma inSliceS_open_closed {M : ℕ} (i : Fin (15 * M)) :
    (∀ t, cubeSlo M i < t → t < cubeShi M i → inSliceS M i t) ∧
    (∀ t, inSliceS M i t → cubeSlo M i ≤ t ∧ t ≤ cubeShi M i) := by
  constructor
  · intro t h1 h2
    refine ⟨le_of_lt h1, ?_⟩
    split_ifs <;> linarith
  · intro t ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    split_ifs at h2 <;> linarith

lemma inSliceT_open_closed {M : ℕ} (j : Fin M) :
    (∀ t, cubeTlo M j < t → t < cubeThi M j → inSliceT M j t) ∧
    (∀ t, inSliceT M j t → cubeTlo M j ≤ t ∧ t ≤ cubeThi M j) := by
  constructor
  · intro t h1 h2
    refine ⟨le_of_lt h1, ?_⟩
    split_ifs <;> linarith
  · intro t ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    split_ifs at h2 <;> linarith

lemma inSliceR_open_closed {M : ℕ} (k : Fin M) :
    (∀ t, cubeRlo M k < t → t < cubeRhi M k → inSliceR M k t) ∧
    (∀ t, inSliceR M k t → cubeRlo M k ≤ t ∧ t ≤ cubeRhi M k) :=
  ⟨fun _ h1 h2 => ⟨le_of_lt h1, h2⟩, fun _ ⟨h1, h2⟩ => ⟨h1, le_of_lt h2⟩⟩

lemma cubeSet_measurableSet (M : ℕ) (c : CubeIdx M) : MeasurableSet (cubeSet M c) := by
  unfold cubeSet
  have h1 : {s | inSliceS M c.1 s} =
      if c.1.val + 1 = 15 * M then Set.Icc (cubeSlo M c.1) (cubeShi M c.1)
      else Set.Ico (cubeSlo M c.1) (cubeShi M c.1) := by
    ext s; unfold inSliceS; split_ifs <;> rfl
  have h2 : {t₀ | inSliceT M c.2.1 t₀} =
      if c.2.1.val + 1 = M then Set.Icc (cubeTlo M c.2.1) (cubeThi M c.2.1)
      else Set.Ico (cubeTlo M c.2.1) (cubeThi M c.2.1) := by
    ext t₀; unfold inSliceT; split_ifs <;> rfl
  have h3 : {r' | inSliceR M c.2.2 r'} = Set.Ico (cubeRlo M c.2.2) (cubeRhi M c.2.2) := rfl
  rw [h1, h2, h3]
  refine MeasurableSet.prod ?_ (MeasurableSet.prod ?_ measurableSet_Ico)
  · split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
  · split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]

lemma μ3_cubeSet {M : ℕ} (hM : 1 ≤ M) (c : CubeIdx M) :
    μ3 (cubeSet M c) = ENNReal.ofReal (1 / (M : ℝ) ^ 3) := by
  unfold μ3 cubeSet
  rw [Measure.prod_prod, Measure.prod_prod]
  have hs : volume {s | inSliceS M c.1 s} = ENNReal.ofReal (1 / (M : ℝ)) := by
    have h1 : {s | inSliceS M c.1 s} =
        if c.1.val + 1 = 15 * M then Set.Icc (cubeSlo M c.1) (cubeShi M c.1)
        else Set.Ico (cubeSlo M c.1) (cubeShi M c.1) := by
      ext s; unfold inSliceS; split_ifs <;> rfl
    rw [h1]
    split_ifs <;> [rw [Real.volume_Icc]; rw [Real.volume_Ico]] <;> rw [(cubeS_bounds hM c.1).2.2.2]
  have ht : volume {t₀ | inSliceT M c.2.1 t₀} = ENNReal.ofReal (1 / (M : ℝ)) := by
    have h2 : {t₀ | inSliceT M c.2.1 t₀} =
        if c.2.1.val + 1 = M then Set.Icc (cubeTlo M c.2.1) (cubeThi M c.2.1)
        else Set.Ico (cubeTlo M c.2.1) (cubeThi M c.2.1) := by
      ext t₀; unfold inSliceT; split_ifs <;> rfl
    rw [h2]
    split_ifs <;> [rw [Real.volume_Icc]; rw [Real.volume_Ico]] <;> rw [(cubeT_bounds hM c.2.1).2.2.2]
  have hr : volume {r' | inSliceR M c.2.2 r'} = ENNReal.ofReal (1 / (M : ℝ)) := by
    change volume (Set.Ico (cubeRlo M c.2.2) (cubeRhi M c.2.2)) = _
    rw [Real.volume_Ico, (cubeR_bounds hM c.2.2).2.2.2]
  rw [hs, ht, hr, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Exact disjoint partition of `box3` by `cubeSet M c` (`c : CubeIdx M`). -/
lemma box3_partition {M : ℕ} (hM : 1 ≤ M) :
    (∀ p, p ∈ box3 ↔ ∃! c : CubeIdx M, p ∈ cubeSet M c) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  -- Helper for closed `[1, 1 + K]` tiled by `K * M` slices of width `1 / M`.
  have hclosed : ∀ (K : ℕ) (hK : 1 ≤ K) (x : ℝ),
      (1 ≤ x ∧ x ≤ 1 + (K : ℝ)) ↔
        ∃! i : Fin (K * M),
          1 + (i.val : ℝ) / (M : ℝ) ≤ x ∧
          (if i.val + 1 = K * M then x ≤ 1 + ((i.val + 1 : ℕ) : ℝ) / (M : ℝ)
           else x < 1 + ((i.val + 1 : ℕ) : ℝ) / (M : ℝ)) := by
    intro K hK x
    constructor
    · rintro ⟨hx1, hxK⟩
      have hKM : 1 ≤ K * M := Nat.mul_pos hK hM
      set idx : ℕ := min (K * M - 1) (Nat.floor ((x - 1) * (M : ℝ)))
      have hidx_lt : idx < K * M := by dsimp only [idx]; omega
      refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
      · constructor
        · have hle : (idx : ℝ) ≤ (x - 1) * (M : ℝ) :=
            le_trans (by exact_mod_cast min_le_right _ _) (Nat.floor_le (by nlinarith))
          have := (div_le_iff₀ hM_pos).mpr hle
          linarith
        · split_ifs with htop
          · dsimp only at htop ⊢
            have htop' : ((idx + 1 : ℕ) : ℝ) = ((K * M : ℕ) : ℝ) := by exact_mod_cast htop
            rw [htop', Nat.cast_mul, mul_div_cancel_right₀ _ (ne_of_gt hM_pos)]
            exact hxK
          · dsimp only at htop ⊢
            have hfl_lt : Nat.floor ((x - 1) * (M : ℝ)) < K * M - 1 := by
              by_contra hge
              have : idx = K * M - 1 := min_eq_left (by omega)
              omega
            have hidx_eq : idx = Nat.floor ((x - 1) * (M : ℝ)) := min_eq_right (by omega)
            rw [hidx_eq]
            have hlt : (x - 1) * (M : ℝ) < ((Nat.floor ((x - 1) * (M : ℝ)) + 1 : ℕ) : ℝ) := by
              push_cast; exact Nat.lt_floor_add_one _
            have := (lt_div_iff₀ hM_pos).mpr hlt
            linarith
      · intro i' ⟨h1, h2⟩
        apply Fin.ext
        dsimp only
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · -- `i'.val < idx`, so `i'.val + 1 ≠ K * M` and `x < 1 + (i'.val + 1)/M ≤ 1 + idx/M ≤ x`!
          have hnot : i'.val + 1 ≠ K * M := by omega
          rw [if_neg hnot] at h2
          have hle1 : ((i'.val + 1 : ℕ) : ℝ) ≤ (idx : ℝ) := by exact_mod_cast (show i'.val + 1 ≤ idx by omega)
          have hle2 : (idx : ℝ) ≤ (x - 1) * (M : ℝ) :=
            le_trans (by exact_mod_cast min_le_right _ _) (Nat.floor_le (by nlinarith))
          have hle3 : ((i'.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ x - 1 := (div_le_iff₀ hM_pos).mpr (le_trans hle1 hle2)
          linarith
        · -- `idx < i'.val`, so `idx + 1 ≠ K * M` and `x < 1 + (idx + 1)/M ≤ 1 + i'.val/M ≤ x`!
          have hnot : idx + 1 ≠ K * M := by omega
          have hfl_lt : Nat.floor ((x - 1) * (M : ℝ)) < K * M - 1 := by
            by_contra hge
            have : idx = K * M - 1 := min_eq_left (by omega)
            omega
          have hidx_eq : idx = Nat.floor ((x - 1) * (M : ℝ)) := min_eq_right (by omega)
          have hlt : (x - 1) * (M : ℝ) < ((idx + 1 : ℕ) : ℝ) := by
            rw [hidx_eq]; push_cast; exact Nat.lt_floor_add_one _
          have hle1 : ((idx + 1 : ℕ) : ℝ) ≤ (i'.val : ℝ) := by exact_mod_cast (show idx + 1 ≤ i'.val by omega)
          have hlt2 : x - 1 < (i'.val : ℝ) / (M : ℝ) := (lt_div_iff₀ hM_pos).mpr (lt_of_lt_of_le hlt hle1)
          linarith
    · rintro ⟨i, ⟨h1, h2⟩, _⟩
      have hhi : x ≤ 1 + ((i.val + 1 : ℕ) : ℝ) / (M : ℝ) := by split_ifs at h2 <;> linarith
      have hge1 : 1 ≤ x := by
        have h0 : 0 ≤ (i.val : ℝ) / (M : ℝ) := by positivity
        linarith
      have hleK : ((i.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (K : ℝ) := by
        rw [div_le_iff₀ hM_pos]
        have hlt : ((i.val + 1 : ℕ) : ℝ) ≤ ((K * M : ℕ) : ℝ) := by exact_mod_cast i.isLt
        rw [Nat.cast_mul] at hlt
        exact hlt
      exact ⟨hge1, by linarith⟩
  -- Helper for half-open `[0, 1)` tiled by `M` slices.
  have hhalf : ∀ r' : ℝ, (0 ≤ r' ∧ r' < 1) ↔ ∃! k : Fin M, inSliceR M k r' := by
    intro r'
    constructor
    · rintro ⟨hr0, hr1⟩
      have hltM : Nat.floor (r' * (M : ℝ)) < M :=
        (Nat.floor_lt (by positivity)).mpr (by nlinarith)
      refine ⟨⟨Nat.floor (r' * (M : ℝ)), hltM⟩, ?_, ?_⟩
      · unfold inSliceR cubeRlo cubeRhi
        constructor
        · exact (div_le_iff₀ hM_pos).mpr (Nat.floor_le (by positivity))
        · exact (lt_div_iff₀ hM_pos).mpr (by push_cast; exact Nat.lt_floor_add_one _)
      · intro k' ⟨h1, h2⟩
        apply Fin.ext
        unfold cubeRlo at h1
        unfold cubeRhi at h2
        have hle : (k'.val : ℝ) ≤ r' * (M : ℝ) := (div_le_iff₀ hM_pos).mp h1
        have hlt : r' * (M : ℝ) < (k'.val : ℝ) + 1 := by
          have := (lt_div_iff₀ hM_pos).mp h2; push_cast at this; exact this
        exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hle, hlt⟩ |> Eq.symm
    · rintro ⟨k, ⟨h1, h2⟩, _⟩
      have hb := cubeR_bounds hM k
      exact ⟨le_trans hb.1 h1, lt_of_lt_of_le h2 hb.2.2.1⟩
  intro ⟨s, t₀, r'⟩
  have hs := hclosed 15 (by norm_num) s
  have ht0 := hclosed 1 le_rfl t₀
  have ht : (1 ≤ t₀ ∧ t₀ ≤ 2) ↔ ∃! j : Fin M, inSliceT M j t₀ := by
    have h12 : (1 + ((1 : ℕ) : ℝ)) = 2 := by norm_num
    rw [← h12, ht0]
    constructor
    · rintro ⟨j, hj, hju⟩
      refine ⟨j.cast (one_mul M), ?_, ?_⟩
      · simpa [inSliceT, cubeTlo, cubeThi] using hj
      · intro j' hj'
        have hcast := hju (j'.cast (one_mul M).symm) (by simpa [inSliceT, cubeTlo, cubeThi] using hj')
        exact Fin.ext (by simpa using congrArg Fin.val hcast)
    · rintro ⟨j, hj, hju⟩
      refine ⟨j.cast (one_mul M).symm, ?_, ?_⟩
      · simpa [inSliceT, cubeTlo, cubeThi] using hj
      · intro j' hj'
        have hcast := hju (j'.cast (one_mul M)) (by simpa [inSliceT, cubeTlo, cubeThi] using hj')
        exact Fin.ext (by simpa using congrArg Fin.val hcast)
  have hr := hhalf r'
  have hbox_iff : (s, t₀, r') ∈ box3 ↔
      (1 ≤ s ∧ s ≤ 1 + ((15 : ℕ) : ℝ)) ∧ (1 ≤ t₀ ∧ t₀ ≤ 2) ∧ (0 ≤ r' ∧ r' < 1) := by
    simp only [box3, Set.mem_prod, Set.mem_Icc, Set.mem_Ico]; norm_num
  rw [hbox_iff, hs, ht, hr]
  constructor
  · rintro ⟨⟨i, hi, hi_u⟩, ⟨j, hj, hj_u⟩, ⟨k, hk, hk_u⟩⟩
    refine ⟨(i, j, k), ⟨hi, hj, hk⟩, ?_⟩
    rintro ⟨i', j', k'⟩ ⟨hi', hj', hk'⟩
    exact Prod.ext (hi_u i' hi') (Prod.ext (hj_u j' hj') (hk_u k' hk'))
  · rintro ⟨⟨i, j, k⟩, ⟨hi, hj, hk⟩, hu⟩
    refine ⟨⟨i, hi, fun i' hi' => congrArg Prod.fst (hu (i', j, k) ⟨hi', hj, hk⟩)⟩,
      ⟨j, hj, fun j' hj' => congrArg (fun c => c.2.1) (hu (i, j', k) ⟨hi, hj', hk⟩)⟩,
      ⟨k, hk, fun k' hk' => congrArg (fun c => c.2.2) (hu (i, j, k') ⟨hi, hj, hk'⟩)⟩⟩

lemma cubeSet_pairwiseDisjoint {M : ℕ} (hM : 1 ≤ M) :
    Set.PairwiseDisjoint (Finset.univ : Finset (CubeIdx M)) (cubeSet M) := by
  intro c₁ _ c₂ _ hne
  change Disjoint (cubeSet M c₁) (cubeSet M c₂)
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have hp_box : p ∈ box3 := by
    have h1 := cubeS_bounds hM c₁.1
    have h2 := cubeT_bounds hM c₁.2.1
    have h3 := cubeR_bounds hM c₁.2.2
    have h1' := (inSliceS_open_closed c₁.1).2 p.1 hp₁.1
    have h2' := (inSliceT_open_closed c₁.2.1).2 p.2.1 hp₁.2.1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨le_trans h3.1 hp₁.2.2.1, lt_of_lt_of_le hp₁.2.2.2 h3.2.2.1⟩⟩
  obtain ⟨c, _, hc_u⟩ := (box3_partition hM p).mp hp_box
  exact hne ((hc_u c₁ hp₁).trans (hc_u c₂ hp₂).symm)

lemma box3_eq_biUnion_cubeSet {M : ℕ} (hM : 1 ≤ M) :
    box3 = ⋃ c ∈ (Finset.univ : Finset (CubeIdx M)), cubeSet M c := by
  ext p
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
  constructor
  · intro hp
    obtain ⟨c, hc, _⟩ := (box3_partition hM p).mp hp
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    have h1 := cubeS_bounds hM c.1
    have h2 := cubeT_bounds hM c.2.1
    have h3 := cubeR_bounds hM c.2.2
    have h1' := (inSliceS_open_closed c.1).2 p.1 hc.1
    have h2' := (inSliceT_open_closed c.2.1).2 p.2.1 hc.2.1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨le_trans h3.1 hc.2.2.1, lt_of_lt_of_le hc.2.2.2 h3.2.2.1⟩⟩

/-- Boundary cubes of a region predicate `G : ℝ × ℝ × ℝ → Prop` on the `15 M^3` tiling. -/
def boundaryCubes (M : ℕ) (G : ℝ × ℝ × ℝ → Prop) : Finset (CubeIdx M) := by
  classical
  exact Finset.univ.filter fun c =>
    (∃ p ∈ cubeSet M c, G p) ∧ (∃ p ∈ cubeSet M c, ¬ G p)

/-- Interior-included cubes where `G` holds everywhere on the cube. -/
def includedCubes (M : ℕ) (G : ℝ × ℝ × ℝ → Prop) : Finset (CubeIdx M) := by
  classical
  exact Finset.univ.filter fun c => ∀ p ∈ cubeSet M c, G p

/-- Interior-excluded cubes where `G` fails everywhere on the cube. -/
def excludedCubes (M : ℕ) (G : ℝ × ℝ × ℝ → Prop) : Finset (CubeIdx M) := by
  classical
  exact Finset.univ.filter fun c => ∀ p ∈ cubeSet M c, ¬ G p

/-- Concrete `cor32RootSet` restricted to `box3` and an additional geometric/good-state predicate `G`. -/
def cor32RegionRoots (U V : ℝ) (H : ℤ) (S : ℕ) (line : ℕ → ℤ × ℤ)
    (G : ℝ × ℝ × ℝ → Prop) : Finset (ℕ × ℕ) := by
  classical
  exact (cor32RootSet U V H S line (· ∈ Set.Icc (1 : ℝ) 16)
      (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)).filter fun uv =>
    ∃ (hu : 1 ≤ uv.1) (hcop : Nat.Coprime uv.1 uv.2),
      G ((uv.1 : ℝ) / U, (uv.2 : ℝ) / V, (detH_c H hu hcop : ℝ) / (uv.1 : ℝ))

/-- **Shared Cube-Tiling Root-to-Integral Theorem:**
Directly invokes `Lemma31AndCor32Concrete.cor32_concrete` on each of the `15 * M^3` cubes
of side `1 / M` tiling `[1, 16] × [1, 2] × [0, 1)`, tracking the **boundary volume error**
and the **arithmetic discrepancy error** separately. -/
theorem cube_tiling_cor32_root_to_integral (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {U V : ℝ} {H : ℤ} {S M : ℕ} [NeZero S] {line : ℕ → ℤ × ℤ}
        (G : ℝ × ℝ × ℝ → Prop),
        2 ≤ U → 2 ≤ V → 1 ≤ M → H ≠ 0 → (H.natAbs : ℝ) ≤ C_H * U * V →
        Squarefree S → Nat.Coprime S H.natAbs →
        (∀ p ∈ S.primeFactors, ((line p).1 : ZMod p) ≠ 0 ∨ ((line p).2 : ZMod p) ≠ 0) →
        MeasurableSet {p : ℝ × ℝ × ℝ | G p} →
        |((cor32RegionRoots U V H S line G).card : ℝ) / (U * V) -
            (μ3 (box3 ∩ {p | G p})).toReal /
              ((Real.pi ^ 2 / 6) * ∏ p ∈ S.primeFactors, ((p : ℝ) + 1))| ≤
          ((boundaryCubes M G).card : ℝ) /
            ((M : ℝ) ^ 3 * ((Real.pi ^ 2 / 6) * ∏ p ∈ S.primeFactors, ((p : ℝ) + 1))) +
          15 * (M : ℝ) ^ 3 * C * (S : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) *
            (min U V) ^ (-(1 : ℝ) / 32) := by
  classical
  obtain ⟨C, hC_pos, hcor32⟩ := cor32_concrete C_H hCH
  refine ⟨C, hC_pos, ?_⟩
  intro U V H S M _ line G hU2 hV2 hM1 hH_ne hH_bd hS_sqf hSH hline_nz hG_meas
  have hU_pos : 0 < U := by linarith
  have hV_pos : 0 < V := by linarith
  have hUV_pos : 0 < U * V := mul_pos hU_pos hV_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  set D_den : ℝ := (Real.pi ^ 2 / 6) * ∏ p ∈ S.primeFactors, ((p : ℝ) + 1)
  have hD_pos : 0 < D_den := by
    dsimp only [D_den]
    refine mul_pos (by positivity) (Finset.prod_pos (fun p hp => by
      have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; linarith))
  set E_disc : ℝ := C * (S : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32)
  have hE_nn : 0 ≤ E_disc := by
    dsimp only [E_disc]
    have hmin_nn : 0 ≤ min U V := le_min (le_of_lt hU_pos) (le_of_lt hV_pos)
    exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hC_pos) (by positivity))
      (Nat.cast_nonneg _)) (Real.rpow_nonneg hmin_nn _)
  -- Helper: assign every `(u, v) ∈ cor32RegionRoots` to its unique cube `c : CubeIdx M`.
  let R_all := cor32RootSet U V H S line (· ∈ Set.Icc (1 : ℝ) 16)
      (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)
  let R_reg := cor32RegionRoots U V H S line G
  let ptOf : ℕ × ℕ → ℝ × ℝ × ℝ := fun uv =>
    if h : 1 ≤ uv.1 ∧ Nat.Coprime uv.1 uv.2 then
      ((uv.1 : ℝ) / U, (uv.2 : ℝ) / V, (detH_c H h.1 h.2 : ℝ) / (uv.1 : ℝ))
    else (1, 1, 0)
  have hpt_box : ∀ uv ∈ R_all, ptOf uv ∈ box3 := by
    intro uv huv
    rcases Finset.mem_filter.mp huv with ⟨_, h1, h2, hu, hcop, h3, _⟩
    dsimp only [ptOf]; rw [dif_pos ⟨hu, hcop⟩]
    exact ⟨h1, h2, h3⟩
  let cubeOfPt : ℝ × ℝ × ℝ → CubeIdx M := fun p =>
    if hp : p ∈ box3 then Classical.choose ((box3_partition hM1 p).mp hp)
    else (⟨0, by omega⟩, ⟨0, hM1⟩, ⟨0, hM1⟩)
  have hcubeOfPt_mem : ∀ p, p ∈ box3 → p ∈ cubeSet M (cubeOfPt p) := by
    intro p hp
    dsimp only [cubeOfPt]; rw [dif_pos hp]
    exact (Classical.choose_spec ((box3_partition hM1 p).mp hp)).1
  have hcubeOfPt_eq : ∀ p c, p ∈ cubeSet M c → cubeOfPt p = c := by
    intro p c hpc
    have hp : p ∈ box3 := by
      rw [box3_eq_biUnion_cubeSet hM1]
      exact Set.mem_biUnion (Finset.mem_univ c) hpc
    dsimp only [cubeOfPt]; rw [dif_pos hp]
    exact ((Classical.choose_spec ((box3_partition hM1 p).mp hp)).2 c hpc).symm
  -- Partition `R_reg` by `c = cubeOfPt (ptOf uv)`.
  have hR_part : (R_reg.card : ℝ) / (U * V) =
      ∑ c : CubeIdx M,
        (((R_reg.filter (fun uv => cubeOfPt (ptOf uv) = c)).card : ℝ) / (U * V)) := by
    rw [← Finset.sum_div]
    congr 1
    have hnat := Finset.card_eq_sum_card_fiberwise (f := fun uv => cubeOfPt (ptOf uv))
      (s := R_reg) (t := (Finset.univ : Finset (CubeIdx M))) (fun _ _ => Finset.mem_univ _)
    exact_mod_cast hnat
  -- Partition `μ3 (box3 ∩ {G})` over `c : CubeIdx M`.
  have hV_part : (μ3 (box3 ∩ {p | G p})).toReal / D_den =
      ∑ c : CubeIdx M, ((μ3 (cubeSet M c ∩ {p | G p})).toReal / D_den) := by
    rw [← Finset.sum_div]
    congr 1
    have hdecomp : box3 ∩ {p | G p} = ⋃ c ∈ (Finset.univ : Finset (CubeIdx M)), (cubeSet M c ∩ {p | G p}) := by
      rw [box3_eq_biUnion_cubeSet hM1, Set.iUnion₂_inter]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (CubeIdx M))
        (fun c => cubeSet M c ∩ {p | G p}) :=
      (cubeSet_pairwiseDisjoint hM1).mono (fun _ => Set.inter_subset_left)
    have hfin : ∀ c ∈ (Finset.univ : Finset (CubeIdx M)), μ3 (cubeSet M c ∩ {p | G p}) ≠ ⊤ := by
      intro c _
      refine ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) ?_)
      rw [μ3_cubeSet hM1 c]; exact ENNReal.ofReal_lt_top
    rw [hdecomp, measure_biUnion_finset hdisj (fun c _ => (cubeSet_measurableSet M c).inter hG_meas),
      ENNReal.toReal_sum hfin]
  -- Cube root set `cor32RootSet` on cube `c` matches `R_all.filter (cubeOfPt (ptOf uv) = c)`!
  let cubeBox (c : CubeIdx M) :=
    cor32RootSet U V H S line (inSliceS M c.1) (inSliceT M c.2.1) (inSliceR M c.2.2)
  have hcubeBox_eq : ∀ c : CubeIdx M,
      R_all.filter (fun uv => cubeOfPt (ptOf uv) = c) = cubeBox c := by
    intro c
    ext uv
    simp only [R_all, cubeBox, cor32RootSet, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hprod, h1, h2, hu, hcop, h3, hlines⟩, hc⟩
      have hpm : ptOf uv ∈ cubeSet M c := by
        rw [← hc]
        exact hcubeOfPt_mem _ (by dsimp only [ptOf]; rw [dif_pos ⟨hu, hcop⟩]; exact ⟨h1, h2, h3⟩)
      dsimp only [ptOf] at hpm; rw [dif_pos ⟨hu, hcop⟩] at hpm
      exact ⟨hprod, hpm.1, hpm.2.1, hu, hcop, hpm.2.2, hlines⟩
    · rintro ⟨hprod, h1, h2, hu, hcop, h3, hlines⟩
      have hpm : ptOf uv ∈ cubeSet M c := by
        dsimp only [ptOf]; rw [dif_pos ⟨hu, hcop⟩]; exact ⟨h1, h2, h3⟩
      have hbox : ptOf uv ∈ box3 := by
        rw [box3_eq_biUnion_cubeSet hM1]; exact Set.mem_biUnion (Finset.mem_univ c) hpm
      dsimp only [ptOf] at hbox; rw [dif_pos ⟨hu, hcop⟩] at hbox
      exact ⟨⟨hprod, hbox.1, hbox.2.1, hu, hcop, hbox.2.2, hlines⟩, hcubeOfPt_eq _ c hpm⟩
  -- Corollary 3.2 applied directly to each cube `c`!
  have hcubeBox_cor32 : ∀ c : CubeIdx M,
      |((cubeBox c).card : ℝ) / (U * V) - (1 / (M : ℝ) ^ 3) / D_den| ≤ E_disc := by
    intro c
    have hs := cubeS_bounds hM1 c.1
    have ht := cubeT_bounds hM1 c.2.1
    have hr := cubeR_bounds hM1 c.2.2
    have h1 := hcor32 (U := U) (V := V) (H := H) (S := S) (line := line)
      hU2 hV2 hH_ne hH_bd hS_sqf hSH hline_nz
      hs.1 hs.2.1 hs.2.2.1 ht.1 ht.2.1 (by linarith [ht.2.2.1]) hr.1 hr.2.1 hr.2.2.1
      (inSliceS_open_closed c.1).1 (inSliceS_open_closed c.1).2
      (inSliceT_open_closed c.2.1).1 (inSliceT_open_closed c.2.1).2
      (inSliceR_open_closed c.2.2).1 (inSliceR_open_closed c.2.2).2
    have hvol : U * V * (cubeShi M c.1 - cubeSlo M c.1) * (cubeThi M c.2.1 - cubeTlo M c.2.1) *
        (cubeRhi M c.2.2 - cubeRlo M c.2.2) / D_den =
        (U * V) * ((1 / (M : ℝ) ^ 3) / D_den) := by
      rw [hs.2.2.2, ht.2.2.2, hr.2.2.2]; ring
    have hdiv : |((cubeBox c).card : ℝ) - (U * V) * ((1 / (M : ℝ) ^ 3) / D_den)| / (U * V) ≤
        (C * U * V * (S : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32)) / (U * V) :=
      div_le_div_of_nonneg_right (by simpa [cubeBox, D_den, hvol] using h1) (le_of_lt hUV_pos)
    have hlhs : |((cubeBox c).card : ℝ) - (U * V) * ((1 / (M : ℝ) ^ 3) / D_den)| / (U * V) =
        |((cubeBox c).card : ℝ) / (U * V) - (1 / (M : ℝ) ^ 3) / D_den| := by
      calc
        |((cubeBox c).card : ℝ) - (U * V) * ((1 / (M : ℝ) ^ 3) / D_den)| / (U * V)
            = |((cubeBox c).card : ℝ) - (U * V) * ((1 / (M : ℝ) ^ 3) / D_den)| / |U * V| := by
              rw [abs_of_pos hUV_pos]
        _ = |(((cubeBox c).card : ℝ) - (U * V) * ((1 / (M : ℝ) ^ 3) / D_den)) / (U * V)| :=
              (abs_div _ _).symm
        _ = |((cubeBox c).card : ℝ) / (U * V) - (1 / (M : ℝ) ^ 3) / D_den| := by
              rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hUV_pos)]
    have hrhs : (C * U * V * (S : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32)) / (U * V) =
        E_disc := by
      dsimp only [E_disc]; field_simp [ne_of_gt hU_pos, ne_of_gt hV_pos]
    rwa [hlhs, hrhs] at hdiv
  -- Per-cube discrepancy bound: `≤ (if c ∈ boundaryCubes M G then 1/(M^3 * D_den) else 0) + E_disc`!
  have hper_cube : ∀ c : CubeIdx M,
      |(((R_reg.filter (fun uv => cubeOfPt (ptOf uv) = c)).card : ℝ) / (U * V)) -
          (μ3 (cubeSet M c ∩ {p | G p})).toReal / D_den| ≤
        (if c ∈ boundaryCubes M G then 1 / ((M : ℝ) ^ 3 * D_den) else 0) + E_disc := by
    intro c
    by_cases hin : ∀ p ∈ cubeSet M c, G p
    · -- Included cube: `R_reg ∩ Q_c = cubeBox c` and `Q_c ∩ G = Q_c`!
      have hfilt : R_reg.filter (fun uv => cubeOfPt (ptOf uv) = c) = cubeBox c := by
        rw [← hcubeBox_eq c]
        ext uv
        simp only [R_reg, cor32RegionRoots, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hR, _⟩, hc⟩; exact ⟨hR, hc⟩
        · rintro ⟨hR, hc⟩
          refine ⟨⟨hR, ?_⟩, hc⟩
          rcases Finset.mem_filter.mp hR with ⟨_, _, _, hu, hcop, _, _⟩
          have hpm : ptOf uv ∈ cubeSet M c := by rw [← hc]; exact hcubeOfPt_mem _ (hpt_box uv hR)
          dsimp only [ptOf] at hpm; rw [dif_pos ⟨hu, hcop⟩] at hpm
          exact ⟨hu, hcop, hin _ hpm⟩
      have hinter : cubeSet M c ∩ {p | G p} = cubeSet M c := Set.inter_eq_left.mpr hin
      have hnb : c ∉ boundaryCubes M G := by
        simp only [boundaryCubes, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists, not_not]
        intro _; exact hin
      rw [hfilt, hinter, μ3_cubeSet hM1 c, ENNReal.toReal_ofReal (by positivity), if_neg hnb, zero_add]
      exact hcubeBox_cor32 c
    · by_cases hout : ∀ p ∈ cubeSet M c, ¬ G p
      · -- Excluded cube: both count and volume are `0`!
        have hfilt : R_reg.filter (fun uv => cubeOfPt (ptOf uv) = c) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro uv huv hc
          rcases Finset.mem_filter.mp huv with ⟨hR, hu, hcop, hG⟩
          have hpm : ptOf uv ∈ cubeSet M c := by rw [← hc]; exact hcubeOfPt_mem _ (hpt_box uv hR)
          dsimp only [ptOf] at hpm; rw [dif_pos ⟨hu, hcop⟩] at hpm
          exact hout _ hpm hG
        have hinter : cubeSet M c ∩ {p | G p} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr (fun p ⟨hp1, hp2⟩ => hout p hp1 hp2)
        have hnb : c ∉ boundaryCubes M G := by
          simp only [boundaryCubes, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]
          intro h; exfalso; rcases h with ⟨p, hp, hG⟩; exact hout p hp hG
        rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div, hinter, measure_empty,
          ENNReal.toReal_zero, zero_div, sub_self, abs_zero, if_neg hnb, zero_add]
        exact hE_nn
      · -- Boundary cube: count ∈ [0, (cubeBox c).card], volume ∈ [0, 1/M^3]!
        have hbd : c ∈ boundaryCubes M G := by
          simp only [boundaryCubes, Finset.mem_filter, Finset.mem_univ, true_and]
          push Not at hin hout
          exact ⟨hout, hin⟩
        rw [if_pos hbd]
        have hcnt_le : ((R_reg.filter (fun uv => cubeOfPt (ptOf uv) = c)).card : ℝ) / (U * V) ≤
            (1 / (M : ℝ) ^ 3) / D_den + E_disc := by
          have hsub : R_reg.filter (fun uv => cubeOfPt (ptOf uv) = c) ⊆ cubeBox c := by
            rw [← hcubeBox_eq c]
            intro uv huv
            rcases Finset.mem_filter.mp huv with ⟨hreg, hc⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hreg).1, hc⟩
          have hle1 : ((R_reg.filter (fun uv => cubeOfPt (ptOf uv) = c)).card : ℝ) / (U * V) ≤
              ((cubeBox c).card : ℝ) / (U * V) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (le_of_lt hUV_pos)
          have hle2 := (abs_le.mp (hcubeBox_cor32 c)).2
          linarith
        have hvol_le : (μ3 (cubeSet M c ∩ {p | G p})).toReal / D_den ≤ (1 / (M : ℝ) ^ 3) / D_den := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hD_pos)
          have hm : μ3 (cubeSet M c ∩ {p | G p}) ≤ μ3 (cubeSet M c) :=
            measure_mono Set.inter_subset_left
          rw [μ3_cubeSet hM1 c] at hm
          have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
          rwa [ENNReal.toReal_ofReal (by positivity)] at hto
        have hcnt_nn : 0 ≤ ((R_reg.filter (fun uv => cubeOfPt (ptOf uv) = c)).card : ℝ) / (U * V) := by positivity
        have hvol_nn : 0 ≤ (μ3 (cubeSet M c ∩ {p | G p})).toReal / D_den :=
          div_nonneg ENNReal.toReal_nonneg (le_of_lt hD_pos)
        have hdiv_eq : (1 / (M : ℝ) ^ 3) / D_den = 1 / ((M : ℝ) ^ 3 * D_den) := by rw [div_div]
        rw [abs_le]
        constructor <;> linarith
  -- Sum over all `15 * M^3` cubes!
  rw [hR_part, hV_part, ← Finset.sum_sub_distrib]
  have hcard_univ : ((Finset.univ : Finset (CubeIdx M)).card : ℝ) = 15 * (M : ℝ) ^ 3 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring
  calc
    |∑ c : CubeIdx M,
        (((R_reg.filter (fun uv => cubeOfPt (ptOf uv) = c)).card : ℝ) / (U * V) -
          (μ3 (cubeSet M c ∩ {p | G p})).toReal / D_den)|
        ≤ ∑ c : CubeIdx M,
            |(((R_reg.filter (fun uv => cubeOfPt (ptOf uv) = c)).card : ℝ) / (U * V)) -
              (μ3 (cubeSet M c ∩ {p | G p})).toReal / D_den| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : CubeIdx M, ((if c ∈ boundaryCubes M G then 1 / ((M : ℝ) ^ 3 * D_den) else 0) + E_disc) :=
          Finset.sum_le_sum (fun c _ => hper_cube c)
    _ = (∑ c : CubeIdx M, if c ∈ boundaryCubes M G then 1 / ((M : ℝ) ^ 3 * D_den) else 0) +
          ∑ _c : CubeIdx M, E_disc := Finset.sum_add_distrib
    _ = ((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D_den) + 15 * (M : ℝ) ^ 3 * E_disc := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, hcard_univ]
          ring
    _ = ((boundaryCubes M G).card : ℝ) /
          ((M : ℝ) ^ 3 * ((Real.pi ^ 2 / 6) * ∏ p ∈ S.primeFactors, ((p : ℝ) + 1))) +
        15 * (M : ℝ) ^ 3 * C * (S : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) *
          (min U V) ^ (-(1 : ℝ) / 32) := by
          dsimp only [D_den, E_disc]; ring

/-!
## Section 2: Concrete Boundary-Cube Bounds (Position Cutoffs & Good-State Sets)
-/

lemma boundaryCubes_and_subset (M : ℕ) (G₁ G₂ : ℝ × ℝ × ℝ → Prop) :
    boundaryCubes M (fun p => G₁ p ∧ G₂ p) ⊆ boundaryCubes M G₁ ∪ boundaryCubes M G₂ := by
  classical
  intro c hc
  rcases Finset.mem_filter.mp hc with ⟨_, ⟨p₁, hp₁, h1, h2⟩, ⟨p₂, hp₂, hnot⟩⟩
  rw [Finset.mem_union]
  by_cases h1' : G₁ p₂
  · right
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p₁, hp₁, h2⟩, ⟨p₂, hp₂, fun h2' => hnot ⟨h1', h2'⟩⟩⟩
  · left
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h1'⟩⟩

lemma boundaryCubes_not_eq (M : ℕ) (G : ℝ × ℝ × ℝ → Prop) :
    boundaryCubes M (fun p => ¬ G p) = boundaryCubes M G := by
  classical
  ext c
  simp only [boundaryCubes, Finset.mem_filter, Finset.mem_univ, true_and, not_not, and_comm]

lemma boundaryCubes_forall_subset {α : Type*} (M : ℕ) (A : Finset α)
    (G : α → ℝ × ℝ × ℝ → Prop) :
    boundaryCubes M (fun p => ∀ a ∈ A, G a p) ⊆ A.biUnion (fun a => boundaryCubes M (G a)) := by
  classical
  intro c hc
  rcases Finset.mem_filter.mp hc with ⟨_, ⟨p₁, hp₁, hall⟩, ⟨p₂, hp₂, hnot⟩⟩
  have hex : ∃ a ∈ A, ¬ G a p₂ := by
    by_contra h
    exact hnot (fun a ha => by_contra (fun hna => h ⟨a, ha, hna⟩))
  rcases hex with ⟨a, ha, hna⟩
  rw [Finset.mem_biUnion]
  exact ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p₁, hp₁, hall a ha⟩, ⟨p₂, hp₂, hna⟩⟩⟩

lemma boundaryCubes_exists_subset {α : Type*} (M : ℕ) (A : Finset α)
    (G : α → ℝ × ℝ × ℝ → Prop) :
    boundaryCubes M (fun p => ∃ a ∈ A, G a p) ⊆ A.biUnion (fun a => boundaryCubes M (G a)) := by
  classical
  intro c hc
  rcases Finset.mem_filter.mp hc with ⟨_, ⟨p₁, hp₁, a, ha, hGa⟩, ⟨p₂, hp₂, hnot⟩⟩
  rw [Finset.mem_biUnion]
  exact ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p₁, hp₁, hGa⟩,
    ⟨p₂, hp₂, fun h2 => hnot ⟨a, ha, h2⟩⟩⟩⟩

/-- Step-counting lemma: if `f : Fin K → ℝ` steps up by at least `δ > 0` per index, then at most
`⌊2 * L / δ⌋₊ + 1` indices satisfy `|f i| ≤ L` (for `L ≥ 0`). -/
lemma card_abs_le_of_step {K : ℕ} {f : Fin K → ℝ} {δ L : ℝ}
    (hδ : 0 < δ)
    (hstep : ∀ i j : Fin K, i.val ≤ j.val → δ * ((j.val - i.val : ℕ) : ℝ) ≤ f j - f i) :
    ((Finset.univ : Finset (Fin K)).filter (fun i => |f i| ≤ L)).card ≤
      Nat.floor (2 * L / δ) + 1 := by
  set S := (Finset.univ : Finset (Fin K)).filter (fun i => |f i| ≤ L)
  by_cases hne : S.Nonempty
  · let imgs := S.image Fin.val
    have himgs_ne : imgs.Nonempty := hne.image Fin.val
    set lo := imgs.min' himgs_ne
    set hi := imgs.max' himgs_ne
    obtain ⟨i_lo, hi_lo_mem, hi_lo_eq⟩ := Finset.mem_image.mp (Finset.min'_mem imgs himgs_ne)
    obtain ⟨i_hi, hi_hi_mem, hi_hi_eq⟩ := Finset.mem_image.mp (Finset.max'_mem imgs himgs_ne)
    have hlo_le_hi : i_lo.val ≤ i_hi.val := by
      rw [hi_lo_eq, hi_hi_eq]; exact Finset.min'_le imgs _ (Finset.max'_mem imgs himgs_ne)
    have hgap : δ * ((i_hi.val - i_lo.val : ℕ) : ℝ) ≤ 2 * L := by
      have h1 := hstep i_lo i_hi hlo_le_hi
      have h2 := abs_le.mp (Finset.mem_filter.mp hi_lo_mem).2
      have h3 := abs_le.mp (Finset.mem_filter.mp hi_hi_mem).2
      linarith
    have hdiff_le : i_hi.val - i_lo.val ≤ Nat.floor (2 * L / δ) :=
      Nat.le_floor ((le_div_iff₀ hδ).mpr (by linarith))
    have hsub : imgs ⊆ Finset.Icc lo hi := fun x hx =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le imgs x hx, Finset.le_max' imgs x hx⟩
    have hcard_eq : S.card = imgs.card :=
      (Finset.card_image_of_injective S Fin.val_injective).symm
    calc
      S.card = imgs.card := hcard_eq
      _ ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsub
      _ = hi - lo + 1 := by rw [Nat.card_Icc]; omega
      _ = i_hi.val - i_lo.val + 1 := by rw [hi_lo_eq, hi_hi_eq]
      _ ≤ Nat.floor (2 * L / δ) + 1 := Nat.add_le_add_right hdiff_le 1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Reflected position cutoff `𝒢_N(U s, V t₀, r') z ∈ [U, 16 U] × [V, 2 V]` from Proposition 4.3(4). -/
def refPositionOK (N U V : ℝ) (z : ℤ × ℤ) (p : ℝ × ℝ × ℝ) : Prop :=
  (U ≤ (U * p.1) * tau' p.2.2 z ∧ (U * p.1) * tau' p.2.2 z ≤ 16 * U) ∧
  (V ≤ (V * p.2.1) * tau' p.2.2 z + N * (z.2 : ℝ) / (U * p.1) ∧
   (V * p.2.1) * tau' p.2.2 z + N * (z.2 : ℝ) / (U * p.1) ≤ 2 * V)

lemma refPositionOK_measurableSet (N U V : ℝ) (z : ℤ × ℤ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | refPositionOK N U V z p} := by
  have htau : Measurable (fun p : ℝ × ℝ × ℝ => tau' p.2.2 z) := by
    unfold tau'
    exact measurable_const.add (measurable_snd.comp measurable_snd |>.mul_const _)
  have hf1 : Measurable (fun p : ℝ × ℝ × ℝ => (U * p.1) * tau' p.2.2 z) :=
    (measurable_const.mul measurable_fst).mul htau
  have hf2 : Measurable (fun p : ℝ × ℝ × ℝ => (V * p.2.1) * tau' p.2.2 z + N * (z.2 : ℝ) / (U * p.1)) :=
    ((measurable_const.mul (measurable_fst.comp measurable_snd)).mul htau).add
      (measurable_const.div (measurable_const.mul measurable_fst))
  exact ((measurableSet_le measurable_const hf1).inter (measurableSet_le hf1 measurable_const)).inter
    ((measurableSet_le measurable_const hf2).inter (measurableSet_le hf2 measurable_const))

set_option maxHeartbeats 400000 in
/-- **Concrete Boundary-Cube Count for Reflected Position Cutoffs:**
For any `z = (h, k) ∈ ℤ²` with `|k| / M ≤ 1 / 32`, the number of boundary cubes of
`refPositionOK N U V z` in the `15 M^3` tiling is at most
`(128 * (16 * |k| + 18) + 1920 * (18 + 2 * |k| + N * |k| / (U * V))) * M^2`. -/
theorem boundaryCubes_refPosition_le {N U V : ℝ} {M : ℕ} (hN : 0 < N) (hU : 0 < U) (hV : 0 < V)
    (hM : 1 ≤ M) (z : ℤ × ℤ) (hz_small : |(z.2 : ℝ)| / (M : ℝ) ≤ 1 / 32) :
    ((boundaryCubes M (refPositionOK N U V z)).card : ℝ) ≤
      (128 * (16 * |(z.2 : ℝ)| + 18) +
       1920 * (18 + 2 * |(z.2 : ℝ)| + N * |(z.2 : ℝ)| / (U * V))) * (M : ℝ) ^ 2 := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hUV_pos : 0 < U * V := mul_pos hU hV
  -- On any cube `c` touching a feasible point `p*`, `tau' r' z ∈ [1/32, 17]` throughout `cubeSet M c`!
  have htau_cube : ∀ c : CubeIdx M, (∃ p ∈ cubeSet M c, refPositionOK N U V z p) →
      (1 / 32 ≤ tau' (cubeRlo M c.2.2) z ∧ tau' (cubeRlo M c.2.2) z ≤ 17) ∧
      ∀ p ∈ cubeSet M c, 1 / 32 ≤ tau' p.2.2 z ∧ tau' p.2.2 z ≤ 17 := by
    intro c ⟨pstar, hpstar, hok⟩
    have hs := cubeS_bounds hM c.1
    have ht := cubeT_bounds hM c.2.1
    have hr := cubeR_bounds hM c.2.2
    have hs' := (inSliceS_open_closed c.1).2 pstar.1 hpstar.1
    have ht' := (inSliceT_open_closed c.2.1).2 pstar.2.1 hpstar.2.1
    have hbd := cG_N_coord_bounds hN hU hV
      ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
      ⟨le_trans hr.1 hpstar.2.2.1, le_trans (le_of_lt hpstar.2.2.2) hr.2.2.1⟩
      hok.1 hok.2
    have hstep : ∀ r' : ℝ, cubeRlo M c.2.2 ≤ r' → r' ≤ cubeRhi M c.2.2 →
        1 / 32 ≤ tau' r' z ∧ tau' r' z ≤ 17 := by
      intro r' hr1 hr2
      have hdiff : |tau' r' z - tau' pstar.2.2 z| ≤ |(z.2 : ℝ)| / (M : ℝ) := by
        have hid : tau' r' z - tau' pstar.2.2 z = (r' - pstar.2.2) * (z.2 : ℝ) := by unfold tau'; ring
        rw [hid, abs_mul]
        have hdr : |r' - pstar.2.2| ≤ 1 / (M : ℝ) := by
          rw [abs_le]; constructor <;> linarith [hpstar.2.2.1, hpstar.2.2.2, hr.2.2.2]
        calc
          |r' - pstar.2.2| * |(z.2 : ℝ)| ≤ (1 / (M : ℝ)) * |(z.2 : ℝ)| :=
            mul_le_mul_of_nonneg_right hdr (abs_nonneg _)
          _ = |(z.2 : ℝ)| / (M : ℝ) := by ring
      have hd := abs_le.mp (le_trans hdiff hz_small)
      exact ⟨by linarith [hbd.1.1], by linarith [hbd.1.2]⟩
    exact ⟨hstep _ le_rfl hr.2.1, fun p hp => hstep p.2.2 hp.2.2.1 (le_of_lt hp.2.2.2)⟩
  -- Define the 4 normalized boundary-condition sets on `CubeIdx M`!
  set L1 : ℝ := 16 * |(z.2 : ℝ)| + 17
  set L2 : ℝ := 17 + 2 * |(z.2 : ℝ)| + N * |(z.2 : ℝ)| / (U * V)
  have hL1_nn : 0 ≤ L1 := by dsimp only [L1]; positivity
  have hL2_nn : 0 ≤ L2 := by dsimp only [L2]; positivity
  let B1 (C_end : ℝ) : Finset (CubeIdx M) := Finset.univ.filter fun c =>
    1 / 32 ≤ tau' (cubeRlo M c.2.2) z ∧
    |cubeSlo M c.1 * tau' (cubeRlo M c.2.2) z - C_end| ≤ L1 / (M : ℝ)
  let B2 (C_end : ℝ) : Finset (CubeIdx M) := Finset.univ.filter fun c =>
    1 / 32 ≤ tau' (cubeRlo M c.2.2) z ∧
    |cubeTlo M c.2.1 * tau' (cubeRlo M c.2.2) z +
      N * (z.2 : ℝ) / (U * V * cubeSlo M c.1) - C_end| ≤ L2 / (M : ℝ)
  -- Show `boundaryCubes M (refPositionOK N U V z) ⊆ B1 1 ∪ B1 16 ∪ B2 1 ∪ B2 2`!
  have hsub : boundaryCubes M (refPositionOK N U V z) ⊆ B1 1 ∪ B1 16 ∪ (B2 1 ∪ B2 2) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨_, hex1, hex2⟩
    obtain ⟨p₁, hp₁, hok₁⟩ := hex1
    obtain ⟨p₂, hp₂, hnok₂⟩ := hex2
    have htc := htau_cube c ⟨p₁, hp₁, hok₁⟩
    have hs := cubeS_bounds hM c.1
    have ht := cubeT_bounds hM c.2.1
    have hr := cubeR_bounds hM c.2.2
    -- Oscillation of `s * tau'` on `cubeSet M c` from `(cubeSlo, cubeRlo)` is `≤ L1 / M`.
    have hosc1 : ∀ p ∈ cubeSet M c,
        |p.1 * tau' p.2.2 z - cubeSlo M c.1 * tau' (cubeRlo M c.2.2) z| ≤ L1 / (M : ℝ) := by
      intro p hp
      have hs' := (inSliceS_open_closed c.1).2 p.1 hp.1
      have htau_p := htc.2 p hp
      have hid : p.1 * tau' p.2.2 z - cubeSlo M c.1 * tau' (cubeRlo M c.2.2) z =
          (p.1 - cubeSlo M c.1) * tau' p.2.2 z + cubeSlo M c.1 * ((p.2.2 - cubeRlo M c.2.2) * (z.2 : ℝ)) := by
        unfold tau'; ring
      rw [hid]
      have hds : |p.1 - cubeSlo M c.1| ≤ 1 / (M : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hs.2.2.2]
      have hdr : |p.2.2 - cubeRlo M c.2.2| ≤ 1 / (M : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hp.2.2.1, hp.2.2.2, hr.2.2.2]
      have h1 : |(p.1 - cubeSlo M c.1) * tau' p.2.2 z| ≤ 17 / (M : ℝ) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ tau' p.2.2 z by linarith [htau_p.1])]
        calc
          |p.1 - cubeSlo M c.1| * tau' p.2.2 z ≤ (1 / (M : ℝ)) * 17 :=
            mul_le_mul hds htau_p.2 (by linarith [htau_p.1]) (by positivity)
          _ = 17 / (M : ℝ) := by ring
      have h2 : |cubeSlo M c.1 * ((p.2.2 - cubeRlo M c.2.2) * (z.2 : ℝ))| ≤ 16 * |(z.2 : ℝ)| / (M : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.1])]
        have hs16 : cubeSlo M c.1 ≤ 16 := le_trans hs.2.1 hs.2.2.1
        calc
          cubeSlo M c.1 * (|p.2.2 - cubeRlo M c.2.2| * |(z.2 : ℝ)|)
              ≤ 16 * ((1 / (M : ℝ)) * |(z.2 : ℝ)|) :=
            mul_le_mul hs16 (mul_le_mul_of_nonneg_right hdr (abs_nonneg _)) (by positivity) (by norm_num)
          _ = 16 * |(z.2 : ℝ)| / (M : ℝ) := by ring
      calc
        |(p.1 - cubeSlo M c.1) * tau' p.2.2 z + cubeSlo M c.1 * ((p.2.2 - cubeRlo M c.2.2) * (z.2 : ℝ))|
            ≤ |(p.1 - cubeSlo M c.1) * tau' p.2.2 z| +
              |cubeSlo M c.1 * ((p.2.2 - cubeRlo M c.2.2) * (z.2 : ℝ))| := abs_add_le _ _
        _ ≤ 17 / (M : ℝ) + 16 * |(z.2 : ℝ)| / (M : ℝ) := add_le_add h1 h2
        _ = L1 / (M : ℝ) := by dsimp only [L1]; ring
    -- Oscillation of `t₀ * tau' + N*k/(UV*s)` on `cubeSet M c` from `(cubeSlo, cubeTlo, cubeRlo)` is `≤ L2 / M`.
    have hosc2 : ∀ p ∈ cubeSet M c,
        |(p.2.1 * tau' p.2.2 z + N * (z.2 : ℝ) / (U * V * p.1)) -
          (cubeTlo M c.2.1 * tau' (cubeRlo M c.2.2) z + N * (z.2 : ℝ) / (U * V * cubeSlo M c.1))| ≤
          L2 / (M : ℝ) := by
      intro p hp
      have hs' := (inSliceS_open_closed c.1).2 p.1 hp.1
      have ht' := (inSliceT_open_closed c.2.1).2 p.2.1 hp.2.1
      have htau_p := htc.2 p hp
      have hdt : |p.2.1 - cubeTlo M c.2.1| ≤ 1 / (M : ℝ) := by
        rw [abs_le]; constructor <;> linarith [ht.2.2.2]
      have hdr : |p.2.2 - cubeRlo M c.2.2| ≤ 1 / (M : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hp.2.2.1, hp.2.2.2, hr.2.2.2]
      have hds : |p.1 - cubeSlo M c.1| ≤ 1 / (M : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hs.2.2.2]
      have hp1_ge1 : 1 ≤ p.1 := le_trans hs.1 hs'.1
      have hinv : |1 / p.1 - 1 / cubeSlo M c.1| ≤ 1 / (M : ℝ) := by
        have hne1 : p.1 ≠ 0 := by linarith
        have hne2 : cubeSlo M c.1 ≠ 0 := by linarith [hs.1]
        have hid : 1 / p.1 - 1 / cubeSlo M c.1 = (cubeSlo M c.1 - p.1) / (p.1 * cubeSlo M c.1) := by
          field_simp [hne1, hne2]
        rw [hid, abs_div, abs_sub_comm, abs_of_pos (show 0 < p.1 * cubeSlo M c.1 by nlinarith [hs.1])]
        have hprod1 : 1 ≤ p.1 * cubeSlo M c.1 := by nlinarith [hs.1]
        calc
          |p.1 - cubeSlo M c.1| / (p.1 * cubeSlo M c.1)
              ≤ (1 / (M : ℝ)) / 1 := div_le_div₀ (by positivity) hds zero_lt_one hprod1
          _ = 1 / (M : ℝ) := div_one _
      have h1 : |(p.2.1 - cubeTlo M c.2.1) * tau' p.2.2 z| ≤ 17 / (M : ℝ) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ tau' p.2.2 z by linarith [htau_p.1])]
        calc
          |p.2.1 - cubeTlo M c.2.1| * tau' p.2.2 z ≤ (1 / (M : ℝ)) * 17 :=
            mul_le_mul hdt htau_p.2 (by linarith [htau_p.1]) (by positivity)
          _ = 17 / (M : ℝ) := by ring
      have h2 : |cubeTlo M c.2.1 * ((p.2.2 - cubeRlo M c.2.2) * (z.2 : ℝ))| ≤ 2 * |(z.2 : ℝ)| / (M : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.1])]
        have ht2 : cubeTlo M c.2.1 ≤ 2 := le_trans ht.2.1 ht.2.2.1
        calc
          cubeTlo M c.2.1 * (|p.2.2 - cubeRlo M c.2.2| * |(z.2 : ℝ)|)
              ≤ 2 * ((1 / (M : ℝ)) * |(z.2 : ℝ)|) :=
            mul_le_mul ht2 (mul_le_mul_of_nonneg_right hdr (abs_nonneg _)) (by positivity) (by norm_num)
          _ = 2 * |(z.2 : ℝ)| / (M : ℝ) := by ring
      have h3 : |N * (z.2 : ℝ) / (U * V * p.1) - N * (z.2 : ℝ) / (U * V * cubeSlo M c.1)| ≤
          (N * |(z.2 : ℝ)| / (U * V)) / (M : ℝ) := by
        have hid : N * (z.2 : ℝ) / (U * V * p.1) - N * (z.2 : ℝ) / (U * V * cubeSlo M c.1) =
            (N * (z.2 : ℝ) / (U * V)) * (1 / p.1 - 1 / cubeSlo M c.1) := by ring
        rw [hid, abs_mul, abs_div, abs_mul, abs_of_pos hN, abs_of_pos hUV_pos]
        calc
          (N * |(z.2 : ℝ)| / (U * V)) * |1 / p.1 - 1 / cubeSlo M c.1|
              ≤ (N * |(z.2 : ℝ)| / (U * V)) * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (N * |(z.2 : ℝ)| / (U * V)) / (M : ℝ) := by ring
      have hid_all : (p.2.1 * tau' p.2.2 z + N * (z.2 : ℝ) / (U * V * p.1)) -
            (cubeTlo M c.2.1 * tau' (cubeRlo M c.2.2) z + N * (z.2 : ℝ) / (U * V * cubeSlo M c.1)) =
          ((p.2.1 - cubeTlo M c.2.1) * tau' p.2.2 z + cubeTlo M c.2.1 * ((p.2.2 - cubeRlo M c.2.2) * (z.2 : ℝ))) +
          (N * (z.2 : ℝ) / (U * V * p.1) - N * (z.2 : ℝ) / (U * V * cubeSlo M c.1)) := by
        unfold tau'; ring
      rw [hid_all]
      calc
        |((p.2.1 - cubeTlo M c.2.1) * tau' p.2.2 z + cubeTlo M c.2.1 * ((p.2.2 - cubeRlo M c.2.2) * (z.2 : ℝ))) +
          (N * (z.2 : ℝ) / (U * V * p.1) - N * (z.2 : ℝ) / (U * V * cubeSlo M c.1))|
            ≤ |(p.2.1 - cubeTlo M c.2.1) * tau' p.2.2 z + cubeTlo M c.2.1 * ((p.2.2 - cubeRlo M c.2.2) * (z.2 : ℝ))| +
              |N * (z.2 : ℝ) / (U * V * p.1) - N * (z.2 : ℝ) / (U * V * cubeSlo M c.1)| := abs_add_le _ _
        _ ≤ (|(p.2.1 - cubeTlo M c.2.1) * tau' p.2.2 z| +
              |cubeTlo M c.2.1 * ((p.2.2 - cubeRlo M c.2.2) * (z.2 : ℝ))|) +
              |N * (z.2 : ℝ) / (U * V * p.1) - N * (z.2 : ℝ) / (U * V * cubeSlo M c.1)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (17 / (M : ℝ) + 2 * |(z.2 : ℝ)| / (M : ℝ)) + (N * |(z.2 : ℝ)| / (U * V)) / (M : ℝ) :=
            add_le_add (add_le_add h1 h2) h3
        _ = L2 / (M : ℝ) := by dsimp only [L2]; ring
    -- Normalized inequalities at `p₁` (all 4 hold) and `p₂` (at least one fails)!
    have hnorm : ∀ p : ℝ × ℝ × ℝ, refPositionOK N U V z p ↔
        (1 ≤ p.1 * tau' p.2.2 z ∧ p.1 * tau' p.2.2 z ≤ 16) ∧
        (1 ≤ p.2.1 * tau' p.2.2 z + N * (z.2 : ℝ) / (U * V * p.1) ∧
         p.2.1 * tau' p.2.2 z + N * (z.2 : ℝ) / (U * V * p.1) ≤ 2) := by
      intro p
      unfold refPositionOK
      have hV1 : (V * p.2.1) * tau' p.2.2 z + N * (z.2 : ℝ) / (U * p.1) =
          V * (p.2.1 * tau' p.2.2 z + N * (z.2 : ℝ) / (U * V * p.1)) := by
        field_simp [ne_of_gt hV]
      have hU1 : (U * p.1) * tau' p.2.2 z = U * (p.1 * tau' p.2.2 z) := by ring
      rw [hU1, hV1]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨c1, d1⟩⟩
        exact ⟨⟨le_of_mul_le_mul_left (by rwa [mul_one]) hU,
                le_of_mul_le_mul_left (by linarith [b]) hU⟩,
               ⟨le_of_mul_le_mul_left (by rwa [mul_one]) hV,
                le_of_mul_le_mul_left (by linarith [d1]) hV⟩⟩
      · rintro ⟨⟨a, b⟩, ⟨c1, d1⟩⟩
        exact ⟨⟨by have := mul_le_mul_of_nonneg_left a (le_of_lt hU); linarith,
                by have := mul_le_mul_of_nonneg_left b (le_of_lt hU); linarith⟩,
               ⟨by have := mul_le_mul_of_nonneg_left c1 (le_of_lt hV); linarith,
                by have := mul_le_mul_of_nonneg_left d1 (le_of_lt hV); linarith⟩⟩
    have hn1 := (hnorm p₁).mp hok₁
    have hn2 : ¬ ((1 ≤ p₂.1 * tau' p₂.2.2 z ∧ p₂.1 * tau' p₂.2.2 z ≤ 16) ∧
        (1 ≤ p₂.2.1 * tau' p₂.2.2 z + N * (z.2 : ℝ) / (U * V * p₂.1) ∧
         p₂.2.1 * tau' p₂.2.2 z + N * (z.2 : ℝ) / (U * V * p₂.1) ≤ 2)) :=
      fun h => hnok₂ ((hnorm p₂).mpr h)
    have ho1_1 := abs_le.mp (hosc1 p₁ hp₁)
    have ho1_2 := abs_le.mp (hosc1 p₂ hp₂)
    have ho2_1 := abs_le.mp (hosc2 p₁ hp₁)
    have ho2_2 := abs_le.mp (hosc2 p₂ hp₂)
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
    by_cases h1a : 1 ≤ p₂.1 * tau' p₂.2.2 z
    · by_cases h1b : p₂.1 * tau' p₂.2.2 z ≤ 16
      · by_cases h2a : 1 ≤ p₂.2.1 * tau' p₂.2.2 z + N * (z.2 : ℝ) / (U * V * p₂.1)
        · have h2b : ¬ p₂.2.1 * tau' p₂.2.2 z + N * (z.2 : ℝ) / (U * V * p₂.1) ≤ 2 :=
            fun h => hn2 ⟨⟨h1a, h1b⟩, ⟨h2a, h⟩⟩
          right; right
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc.1.1,
            abs_le.mpr ⟨by linarith [h2b, ho2_2.1], by linarith [hn1.2.2, ho2_1.2]⟩⟩
        · right; left
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc.1.1,
            abs_le.mpr ⟨by linarith [hn1.2.1, ho2_1.1], by linarith [h2a, ho2_2.2]⟩⟩
      · left; right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc.1.1,
          abs_le.mpr ⟨by linarith [h1b, ho1_2.1], by linarith [hn1.1.2, ho1_1.2]⟩⟩
    · left; left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc.1.1,
        abs_le.mpr ⟨by linarith [hn1.1.1, ho1_1.1], by linarith [h1a, ho1_2.2]⟩⟩
  -- Bound `|(B1 C_end)|` by `64 * (16*|k| + 18) * M^2` using `card_abs_le_of_step` on `i`!
  have hB1_le : ∀ C_end : ℝ, ((B1 C_end).card : ℝ) ≤ 64 * (16 * |(z.2 : ℝ)| + 18) * (M : ℝ) ^ 2 := by
    intro C_end
    have hsum : (B1 C_end).card = ∑ jk : Fin M × Fin M,
        ((Finset.univ : Finset (Fin (15 * M))).filter (fun i =>
          1 / 32 ≤ tau' (cubeRlo M jk.2) z ∧
          |cubeSlo M i * tau' (cubeRlo M jk.2) z - C_end| ≤ L1 / (M : ℝ))).card := by
      dsimp only [B1]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hfib : ∀ jk : Fin M × Fin M,
        (((Finset.univ : Finset (Fin (15 * M))).filter (fun i =>
          1 / 32 ≤ tau' (cubeRlo M jk.2) z ∧
          |cubeSlo M i * tau' (cubeRlo M jk.2) z - C_end| ≤ L1 / (M : ℝ))).card : ℝ) ≤
        64 * (16 * |(z.2 : ℝ)| + 18) := by
      intro ⟨j, k⟩
      by_cases hτ : 1 / 32 ≤ tau' (cubeRlo M k) z
      · have hfilt_eq : (Finset.univ : Finset (Fin (15 * M))).filter (fun i =>
            1 / 32 ≤ tau' (cubeRlo M k) z ∧ |cubeSlo M i * tau' (cubeRlo M k) z - C_end| ≤ L1 / (M : ℝ)) =
            (Finset.univ : Finset (Fin (15 * M))).filter (fun i =>
              |cubeSlo M i * tau' (cubeRlo M k) z - C_end| ≤ L1 / (M : ℝ)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨hτ, h⟩⟩
        rw [hfilt_eq]
        have hcnt := card_abs_le_of_step
          (f := fun i : Fin (15 * M) => cubeSlo M i * tau' (cubeRlo M k) z - C_end)
          (δ := 1 / (32 * (M : ℝ))) (L := L1 / (M : ℝ)) (by positivity) (by
            intro i₁ i₂ hle
            have hdiff : (cubeSlo M i₂ * tau' (cubeRlo M k) z - C_end) -
                (cubeSlo M i₁ * tau' (cubeRlo M k) z - C_end) =
                (((i₂.val - i₁.val : ℕ) : ℝ) / (M : ℝ)) * tau' (cubeRlo M k) z := by
              unfold cubeSlo
              have hsub : ((i₂.val - i₁.val : ℕ) : ℝ) = (i₂.val : ℝ) - (i₁.val : ℝ) := by
                have := Nat.sub_add_cancel hle
                have hcast : ((i₂.val - i₁.val : ℕ) : ℝ) + (i₁.val : ℝ) = (i₂.val : ℝ) := by exact_mod_cast this
                linarith
              rw [hsub]; ring
            rw [hdiff]
            have hmul := mul_le_mul_of_nonneg_left hτ (show 0 ≤ ((i₂.val - i₁.val : ℕ) : ℝ) / (M : ℝ) by positivity)
            have heq_l : (((i₂.val - i₁.val : ℕ) : ℝ) / (M : ℝ)) * (1 / 32) =
                1 / (32 * (M : ℝ)) * ((i₂.val - i₁.val : ℕ) : ℝ) := by ring
            linarith)
        have hfl : (Nat.floor (2 * (L1 / (M : ℝ)) / (1 / (32 * (M : ℝ)))) : ℝ) ≤ 64 * L1 := by
          have hsimp : 2 * (L1 / (M : ℝ)) / (1 / (32 * (M : ℝ))) = 64 * L1 := by
            field_simp [ne_of_gt hM_pos]; ring
          rw [hsimp]; exact Nat.floor_le (by positivity)
        have hcnt_r : (((Finset.univ : Finset (Fin (15 * M))).filter (fun i =>
            |cubeSlo M i * tau' (cubeRlo M k) z - C_end| ≤ L1 / (M : ℝ))).card : ℝ) ≤
            (Nat.floor (2 * (L1 / (M : ℝ)) / (1 / (32 * (M : ℝ)))) : ℝ) + 1 := by exact_mod_cast hcnt
        dsimp only [L1] at hfl; linarith
      · have hemp : (Finset.univ : Finset (Fin (15 * M))).filter (fun i =>
            1 / 32 ≤ tau' (cubeRlo M k) z ∧ |cubeSlo M i * tau' (cubeRlo M k) z - C_end| ≤ L1 / (M : ℝ)) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact fun h => hτ h.1
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    rw [hsum, Nat.cast_sum]
    calc
      ∑ jk : Fin M × Fin M, _ ≤ ∑ _jk : Fin M × Fin M, (64 * (16 * |(z.2 : ℝ)| + 18)) :=
        Finset.sum_le_sum (fun jk _ => hfib jk)
      _ = 64 * (16 * |(z.2 : ℝ)| + 18) * (M : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  -- Bound `|(B2 C_end)|` by `960 * (18 + 2*|k| + N*|k|/(U*V)) * M^2` using `card_abs_le_of_step` on `j`!
  have hB2_le : ∀ C_end : ℝ,
      ((B2 C_end).card : ℝ) ≤ 960 * (18 + 2 * |(z.2 : ℝ)| + N * |(z.2 : ℝ)| / (U * V)) * (M : ℝ) ^ 2 := by
    intro C_end
    have hsum : (B2 C_end).card = ∑ ik : Fin (15 * M) × Fin M,
        ((Finset.univ : Finset (Fin M)).filter (fun j =>
          1 / 32 ≤ tau' (cubeRlo M ik.2) z ∧
          |cubeTlo M j * tau' (cubeRlo M ik.2) z +
            N * (z.2 : ℝ) / (U * V * cubeSlo M ik.1) - C_end| ≤ L2 / (M : ℝ))).card := by
      dsimp only [B2]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hfib : ∀ ik : Fin (15 * M) × Fin M,
        (((Finset.univ : Finset (Fin M)).filter (fun j =>
          1 / 32 ≤ tau' (cubeRlo M ik.2) z ∧
          |cubeTlo M j * tau' (cubeRlo M ik.2) z +
            N * (z.2 : ℝ) / (U * V * cubeSlo M ik.1) - C_end| ≤ L2 / (M : ℝ))).card : ℝ) ≤
        64 * (18 + 2 * |(z.2 : ℝ)| + N * |(z.2 : ℝ)| / (U * V)) := by
      intro ⟨i, k⟩
      by_cases hτ : 1 / 32 ≤ tau' (cubeRlo M k) z
      · have hfilt_eq : (Finset.univ : Finset (Fin M)).filter (fun j =>
            1 / 32 ≤ tau' (cubeRlo M k) z ∧
            |cubeTlo M j * tau' (cubeRlo M k) z + N * (z.2 : ℝ) / (U * V * cubeSlo M i) - C_end| ≤ L2 / (M : ℝ)) =
            (Finset.univ : Finset (Fin M)).filter (fun j =>
              |cubeTlo M j * tau' (cubeRlo M k) z + N * (z.2 : ℝ) / (U * V * cubeSlo M i) - C_end| ≤ L2 / (M : ℝ)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨hτ, h⟩⟩
        rw [hfilt_eq]
        have hcnt := card_abs_le_of_step
          (f := fun j : Fin M => cubeTlo M j * tau' (cubeRlo M k) z + N * (z.2 : ℝ) / (U * V * cubeSlo M i) - C_end)
          (δ := 1 / (32 * (M : ℝ))) (L := L2 / (M : ℝ)) (by positivity) (by
            intro j₁ j₂ hle
            have hdiff : (cubeTlo M j₂ * tau' (cubeRlo M k) z + N * (z.2 : ℝ) / (U * V * cubeSlo M i) - C_end) -
                (cubeTlo M j₁ * tau' (cubeRlo M k) z + N * (z.2 : ℝ) / (U * V * cubeSlo M i) - C_end) =
                (((j₂.val - j₁.val : ℕ) : ℝ) / (M : ℝ)) * tau' (cubeRlo M k) z := by
              unfold cubeTlo
              have hsub : ((j₂.val - j₁.val : ℕ) : ℝ) = (j₂.val : ℝ) - (j₁.val : ℝ) := by
                have := Nat.sub_add_cancel hle
                have hcast : ((j₂.val - j₁.val : ℕ) : ℝ) + (j₁.val : ℝ) = (j₂.val : ℝ) := by exact_mod_cast this
                linarith
              rw [hsub]; ring
            rw [hdiff]
            have hmul := mul_le_mul_of_nonneg_left hτ (show 0 ≤ ((j₂.val - j₁.val : ℕ) : ℝ) / (M : ℝ) by positivity)
            have heq_l : (((j₂.val - j₁.val : ℕ) : ℝ) / (M : ℝ)) * (1 / 32) =
                1 / (32 * (M : ℝ)) * ((j₂.val - j₁.val : ℕ) : ℝ) := by ring
            linarith)
        have hfl : (Nat.floor (2 * (L2 / (M : ℝ)) / (1 / (32 * (M : ℝ)))) : ℝ) ≤ 64 * L2 := by
          have hsimp : 2 * (L2 / (M : ℝ)) / (1 / (32 * (M : ℝ))) = 64 * L2 := by
            field_simp [ne_of_gt hM_pos]; ring
          rw [hsimp]; exact Nat.floor_le (by positivity)
        have hcnt_r : (((Finset.univ : Finset (Fin M)).filter (fun j =>
            |cubeTlo M j * tau' (cubeRlo M k) z + N * (z.2 : ℝ) / (U * V * cubeSlo M i) - C_end| ≤ L2 / (M : ℝ))).card : ℝ) ≤
            (Nat.floor (2 * (L2 / (M : ℝ)) / (1 / (32 * (M : ℝ)))) : ℝ) + 1 := by exact_mod_cast hcnt
        dsimp only [L2] at hfl; linarith
      · have hemp : (Finset.univ : Finset (Fin M)).filter (fun j =>
            1 / 32 ≤ tau' (cubeRlo M k) z ∧
            |cubeTlo M j * tau' (cubeRlo M k) z + N * (z.2 : ℝ) / (U * V * cubeSlo M i) - C_end| ≤ L2 / (M : ℝ)) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact fun h => hτ h.1
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    rw [hsum, Nat.cast_sum]
    calc
      ∑ ik : Fin (15 * M) × Fin M, _
          ≤ ∑ _ik : Fin (15 * M) × Fin M, (64 * (18 + 2 * |(z.2 : ℝ)| + N * |(z.2 : ℝ)| / (U * V))) :=
        Finset.sum_le_sum (fun ik _ => hfib ik)
      _ = 960 * (18 + 2 * |(z.2 : ℝ)| + N * |(z.2 : ℝ)| / (U * V)) * (M : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  -- Combine all 4 union pieces!
  have hcard_u : (boundaryCubes M (refPositionOK N U V z)).card ≤
      (B1 1).card + (B1 16).card + ((B2 1).card + (B2 2).card) := by
    calc
      (boundaryCubes M (refPositionOK N U V z)).card
          ≤ (B1 1 ∪ B1 16 ∪ (B2 1 ∪ B2 2)).card := Finset.card_le_card hsub
      _ ≤ (B1 1 ∪ B1 16).card + (B2 1 ∪ B2 2).card := Finset.card_union_le _ _
      _ ≤ ((B1 1).card + (B1 16).card) + ((B2 1).card + (B2 2).card) :=
            Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
  have hcard_r : ((boundaryCubes M (refPositionOK N U V z)).card : ℝ) ≤
      ((B1 1).card : ℝ) + ((B1 16).card : ℝ) + (((B2 1).card : ℝ) + ((B2 2).card : ℝ)) := by
    exact_mod_cast hcard_u
  linarith [hB1_le 1, hB1_le 16, hB2_le 1, hB2_le 2]

open Classical in
/-- **General Monotone-Crossing Boundary-Slice Lemma:**
Let `φ : ℝ → ℝ` be continuous and strictly increasing on `[0, 1]` with total variation
`φ 1 - φ 0 ≤ Lφ`. Then for any nonzero integer `m : ℤ` and threshold `ε ≥ 0`, the number of
grid slices `k : Fin M` that are boundary slices for `distZ ((m : ℝ) * φ r') ≤ ε` is at most
`4 * (Nat.ceil (Lφ * |m| + 2 * ε) + 3)` (hence at most `60 * (⌈Lφ * |m| + 2 ε⌉ + 3) * M^2`
boundary cubes in the 3D tiling!). -/
theorem boundarySlices_distZ_mono_le {M : ℕ} (hM : 1 ≤ M) {φ : ℝ → ℝ} {Lφ : ℝ}
    (hcont : ContinuousOn φ (Set.Icc 0 1))
    (hmono : StrictMonoOn φ (Set.Icc 0 1)) (hvar : φ 1 - φ 0 ≤ Lφ)
    {m : ℤ} (hm : m ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Finset.univ : Finset (Fin M)).filter (fun k =>
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), distZ ((m : ℝ) * φ r) ≤ ε) ∧
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), ¬ distZ ((m : ℝ) * φ r) ≤ ε))).card ≤
      4 * (Nat.ceil (Lφ * |(m : ℝ)| + 2 * ε) + 3) := by
  classical
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hm_r : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  -- Continuous function `g r := distZ (m * φ r)` on `[0, 1]`.
  -- Actually `distZ x = |x - round x|` is continuous everywhere!
  have hdistZ_cont : Continuous distZ := by
    -- `distZ x = inf_{n : ℤ} |x - n|`, or prove directly via `|distZ x - distZ y| ≤ |x - y|`!
    refine Metric.continuous_iff.mpr (fun x δ hδ => ⟨δ, hδ, fun y hxy => ?_⟩)
    rw [Real.dist_eq] at hxy ⊢
    have h1 : distZ y ≤ distZ x + |y - x| := by
      have hle := distZ_le_abs_sub_int y (round x)
      have htri : |y - (round x : ℝ)| ≤ |y - x| + |x - (round x : ℝ)| := by
        have : y - (round x : ℝ) = (y - x) + (x - (round x : ℝ)) := by ring
        rw [this]; exact abs_add_le _ _
      unfold distZ at *; linarith
    have h2 : distZ x ≤ distZ y + |y - x| := by
      have hle := distZ_le_abs_sub_int x (round y)
      have htri : |x - (round y : ℝ)| ≤ |x - y| + |y - (round y : ℝ)| := by
        have : x - (round y : ℝ) = (x - y) + (y - (round y : ℝ)) := by ring
        rw [this]; exact abs_add_le _ _
      rw [abs_sub_comm x y] at htri
      unfold distZ at *; linarith
    rw [abs_lt]; constructor <;> linarith
  -- Range of `m * φ` on `[0, 1]` lies inside `[A_lo, A_hi]` of length `≤ Lφ * |m|`.
  set A_lo : ℝ := min ((m : ℝ) * φ 0) ((m : ℝ) * φ 1)
  set A_hi : ℝ := max ((m : ℝ) * φ 0) ((m : ℝ) * φ 1)
  have hrange : ∀ r ∈ Set.Icc (0 : ℝ) 1, A_lo ≤ (m : ℝ) * φ r ∧ (m : ℝ) * φ r ≤ A_hi := by
    intro r hr
    have h0r : φ 0 ≤ φ r := hmono.monotoneOn (by simp) hr hr.1
    have hr1 : φ r ≤ φ 1 := hmono.monotoneOn hr (by simp) hr.2
    rcases le_or_gt (0 : ℝ) (m : ℝ) with hm_pos | hm_neg
    · have h1 := mul_le_mul_of_nonneg_left h0r hm_pos
      have h2 := mul_le_mul_of_nonneg_left hr1 hm_pos
      exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
    · have h1 := mul_le_mul_of_nonpos_left hr1 (le_of_lt hm_neg)
      have h2 := mul_le_mul_of_nonpos_left h0r (le_of_lt hm_neg)
      exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
  have hAlen : A_hi - A_lo ≤ Lφ * |(m : ℝ)| := by
    have hdiff : A_hi - A_lo = |(m : ℝ) * φ 1 - (m : ℝ) * φ 0| := by
      dsimp only [A_hi, A_lo]; rw [max_sub_min_eq_abs, abs_sub_comm]
    rw [hdiff, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hmono.monotoneOn (by simp) (by simp) (by norm_num)))]
    have := mul_le_mul_of_nonneg_left hvar (abs_nonneg (m : ℝ))
    linarith
  -- Every boundary slice `k` contains a point `r* ∈ [k/M, (k+1)/M]` with `distZ (m * φ r*) = ε`,
  -- i.e. `m * φ r* = n + sgn * ε` for some `(n, sgn)` in a finite set of size `≤ 2 * (⌈Lφ*|m| + 2ε⌉ + 3)`.
  set n_lo : ℤ := ⌊A_lo - ε⌋
  set n_hi : ℤ := ⌈A_hi + ε⌉
  set Targets : Finset (ℤ × Bool) := Finset.Icc n_lo n_hi ×ˢ {false, true}
  let valOf : ℤ × Bool → ℝ := fun p => (p.1 : ℝ) + if p.2 then ε else -ε
  -- For each target `t ∈ Targets`, AT MOST TWO slices `k : Fin M` can contain a solution `r* ∈ [k/M, (k+1)/M]`
  -- of `m * φ r* = valOf t` (because `m * φ` is injective on `[0, 1]`)!
  have hhit_le2 : ∀ t ∈ Targets,
      ((Finset.univ : Finset (Fin M)).filter (fun k =>
        ∃ r ∈ Set.Icc (cubeRlo M k) (cubeRhi M k), (m : ℝ) * φ r = valOf t)).card ≤ 2 := by
    intro t _
    set S_t := (Finset.univ : Finset (Fin M)).filter (fun k =>
      ∃ r ∈ Set.Icc (cubeRlo M k) (cubeRhi M k), (m : ℝ) * φ r = valOf t)
    by_cases hne : S_t.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hne
      obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := (Finset.mem_filter.mp hk₀).2
      have hr₀_01 : r₀ ∈ Set.Icc (0 : ℝ) 1 := by
        have hb := cubeR_bounds hM k₀
        exact ⟨le_trans hb.1 hr₀_mem.1, le_trans hr₀_mem.2 hb.2.2.1⟩
      -- Every `k ∈ S_t` must satisfy `r₀ ∈ [k/M, (k+1)/M]`, so `k.val ∈ {⌊M r₀⌋ - 1, ⌊M r₀⌋}`!
      have hsub_k : S_t.image Fin.val ⊆ {Nat.floor ((M : ℝ) * r₀) - 1, Nat.floor ((M : ℝ) * r₀)} := by
        intro kv hkv
        rcases Finset.mem_image.mp hkv with ⟨k, hk, rfl⟩
        obtain ⟨r, hr_mem, hr_eq⟩ := (Finset.mem_filter.mp hk).2
        have hr_01 : r ∈ Set.Icc (0 : ℝ) 1 := by
          have hb := cubeR_bounds hM k
          exact ⟨le_trans hb.1 hr_mem.1, le_trans hr_mem.2 hb.2.2.1⟩
        have hφ_eq : φ r = φ r₀ := mul_left_cancel₀ hm_r (hr_eq.trans hr₀_eq.symm)
        have hr_eq_r₀ : r = r₀ := hmono.injOn hr_01 hr₀_01 hφ_eq
        rw [hr_eq_r₀] at hr_mem
        unfold cubeRlo cubeRhi at hr_mem
        have h1 : (k.val : ℝ) ≤ (M : ℝ) * r₀ := by
          have := (div_le_iff₀ hM_pos).mp hr_mem.1; linarith
        have h2 : (M : ℝ) * r₀ ≤ ((k.val + 1 : ℕ) : ℝ) := by
          have := (le_div_iff₀ hM_pos).mp hr_mem.2; linarith
        have hf1 : k.val ≤ Nat.floor ((M : ℝ) * r₀) := Nat.le_floor h1
        have hf2 : Nat.floor ((M : ℝ) * r₀) ≤ k.val + 1 := by
          have : ((Nat.floor ((M : ℝ) * r₀) : ℕ) : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) :=
            le_trans (Nat.floor_le (mul_nonneg (le_of_lt hM_pos) hr₀_01.1)) h2
          exact_mod_cast this
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc
        S_t.card = (S_t.image Fin.val).card := (Finset.card_image_of_injective S_t Fin.val_injective).symm
        _ ≤ ({Nat.floor ((M : ℝ) * r₀) - 1, Nat.floor ((M : ℝ) * r₀)} : Finset ℕ).card :=
              Finset.card_le_card hsub_k
        _ ≤ 2 := Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le 2
  -- Every boundary slice `k` lands in the biUnion over `t ∈ Targets`!
  have hsub_u : (Finset.univ : Finset (Fin M)).filter (fun k =>
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), distZ ((m : ℝ) * φ r) ≤ ε) ∧
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), ¬ distZ ((m : ℝ) * φ r) ≤ ε)) ⊆
      Targets.biUnion (fun t => (Finset.univ : Finset (Fin M)).filter (fun k =>
        ∃ r ∈ Set.Icc (cubeRlo M k) (cubeRhi M k), (m : ℝ) * φ r = valOf t)) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, ⟨r₁, hr₁, hle⟩, ⟨r₂, hr₂, hgt⟩⟩
    push Not at hgt
    have hb := cubeR_bounds hM k
    have hsub01 : Set.Icc (min r₁ r₂) (max r₁ r₂) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro r hr
      exact ⟨le_trans hb.1 (le_trans (le_min hr₁.1 hr₂.1) hr.1),
        le_trans hr.2 (le_trans (max_le (le_of_lt hr₁.2) (le_of_lt hr₂.2)) hb.2.2.1)⟩
    have hg_cont : ContinuousOn (fun r => distZ ((m : ℝ) * φ r)) (Set.Icc (min r₁ r₂) (max r₁ r₂)) :=
      hdistZ_cont.comp_continuousOn ((continuousOn_const.mul (hcont.mono hsub01)))
    have hex_rstar : ∃ rstar ∈ Set.Icc (min r₁ r₂) (max r₁ r₂), distZ ((m : ℝ) * φ rstar) = ε := by
      rcases le_total r₁ r₂ with h12 | h21
      · have hmem : ε ∈ Set.Icc (distZ ((m : ℝ) * φ r₁)) (distZ ((m : ℝ) * φ r₂)) := ⟨hle, le_of_lt hgt⟩
        rw [min_eq_left h12, max_eq_right h12] at hg_cont ⊢
        exact intermediate_value_Icc h12 hg_cont hmem
      · have hmem : ε ∈ Set.Icc (distZ ((m : ℝ) * φ r₁)) (distZ ((m : ℝ) * φ r₂)) := ⟨hle, le_of_lt hgt⟩
        rw [min_eq_right h21, max_eq_left h21] at hg_cont ⊢
        exact intermediate_value_Icc' h21 hg_cont hmem
    obtain ⟨rstar, hrstar_mem, hrstar_eq⟩ := hex_rstar
    have hrstar_cube : rstar ∈ Set.Icc (cubeRlo M k) (cubeRhi M k) :=
      ⟨le_trans (le_min hr₁.1 hr₂.1) hrstar_mem.1,
       le_trans hrstar_mem.2 (max_le (le_of_lt hr₁.2) (le_of_lt hr₂.2))⟩
    have hrstar_bd := hrange rstar (hsub01 hrstar_mem)
    set n : ℤ := round ((m : ℝ) * φ rstar)
    have hcases : (m : ℝ) * φ rstar = (n : ℝ) + ε ∨ (m : ℝ) * φ rstar = (n : ℝ) - ε := by
      have habs : |(m : ℝ) * φ rstar - (n : ℝ)| = ε := hrstar_eq
      rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
      · left; linarith
      · right; linarith
    have hn_mem : n ∈ Finset.Icc n_lo n_hi := by
      rw [Finset.mem_Icc]
      have h1 : A_lo - ε ≤ (n : ℝ) := by rcases hcases with h | h <;> linarith
      have h2 : (n : ℝ) ≤ A_hi + ε := by rcases hcases with h | h <;> linarith
      exact ⟨Int.cast_le.mp (le_trans (Int.floor_le (A_lo - ε)) h1),
        Int.cast_le.mp (le_trans h2 (Int.le_ceil _))⟩
    rw [Finset.mem_biUnion]
    rcases hcases with hpos | hneg
    · exact ⟨(n, true), Finset.mem_product.mpr ⟨hn_mem, by simp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rstar, hrstar_cube, by simpa [valOf] using hpos⟩⟩
    · exact ⟨(n, false), Finset.mem_product.mpr ⟨hn_mem, by simp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rstar, hrstar_cube, by simp [valOf]; linarith⟩⟩
  -- Bound `Targets.card ≤ 2 * (⌈Lφ * |m| + 2 ε⌉ + 3)`.
  have hT_card : Targets.card ≤ 2 * (Nat.ceil (Lφ * |(m : ℝ)| + 2 * ε) + 3) := by
    have hcard_Icc : (Finset.Icc n_lo n_hi).card ≤ Nat.ceil (Lφ * |(m : ℝ)| + 2 * ε) + 3 := by
      rw [Int.card_Icc]
      have h1 : (A_lo - ε) - 1 < (n_lo : ℝ) := by linarith [Int.lt_floor_add_one (A_lo - ε)]
      have h2 : (n_hi : ℝ) < (A_hi + ε) + 1 := Int.ceil_lt_add_one (A_hi + ε)
      have h3 : (n_hi : ℝ) - (n_lo : ℝ) < (Lφ * |(m : ℝ)| + 2 * ε) + 2 := by linarith
      have h4 : (n_hi : ℝ) - (n_lo : ℝ) < (Nat.ceil (Lφ * |(m : ℝ)| + 2 * ε) : ℝ) + 2 :=
        lt_of_lt_of_le h3 (add_le_add (Nat.le_ceil _) le_rfl)
      have h5 : n_hi - n_lo < (Nat.ceil (Lφ * |(m : ℝ)| + 2 * ε) : ℤ) + 2 := by exact_mod_cast h4
      omega
    have h2 : ({false, true} : Finset Bool).card = 2 := by decide
    dsimp only [Targets]
    rw [Finset.card_product, h2]
    omega
  calc
    ((Finset.univ : Finset (Fin M)).filter (fun k =>
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), distZ ((m : ℝ) * φ r) ≤ ε) ∧
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), ¬ distZ ((m : ℝ) * φ r) ≤ ε))).card
        ≤ (Targets.biUnion (fun t => (Finset.univ : Finset (Fin M)).filter (fun k =>
            ∃ r ∈ Set.Icc (cubeRlo M k) (cubeRhi M k), (m : ℝ) * φ r = valOf t))).card :=
          Finset.card_le_card hsub_u
    _ ≤ ∑ t ∈ Targets, ((Finset.univ : Finset (Fin M)).filter (fun k =>
            ∃ r ∈ Set.Icc (cubeRlo M k) (cubeRhi M k), (m : ℝ) * φ r = valOf t)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Targets, 2 := Finset.sum_le_sum hhit_le2
    _ = Targets.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * (Nat.ceil (Lφ * |(m : ℝ)| + 2 * ε) + 3) * 2 := Nat.mul_le_mul_right 2 hT_card
    _ = 4 * (Nat.ceil (Lφ * |(m : ℝ)| + 2 * ε) + 3) := by ring

open Classical in
/-- Lifting a 1D `r'`-slice boundary bound to the 3D `15 M^3` cube tiling:
every `r'`-slice contains `15 * M^2` cubes `(i, j, k)`. -/
lemma boundaryCubes_of_rPred_card_eq (M : ℕ) (P : ℝ → Prop) :
    (boundaryCubes M (fun p => P p.2.2)).card =
      15 * M * M * ((Finset.univ : Finset (Fin M)).filter (fun k =>
        (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), P r) ∧
        (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), ¬ P r))).card := by
  classical
  have hM0 : M = 0 ∨ 1 ≤ M := by omega
  rcases hM0 with rfl | hM1
  · simp [boundaryCubes]
  have hcube_ne : ∀ c : CubeIdx M,
      ((∃ p ∈ cubeSet M c, P p.2.2) ∧ (∃ p ∈ cubeSet M c, ¬ P p.2.2)) ↔
      ((∃ r ∈ Set.Ico (cubeRlo M c.2.2) (cubeRhi M c.2.2), P r) ∧
       (∃ r ∈ Set.Ico (cubeRlo M c.2.2) (cubeRhi M c.2.2), ¬ P r)) := by
    intro c
    have hs := cubeS_bounds hM1 c.1
    have ht := cubeT_bounds hM1 c.2.1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hs_in : inSliceS M c.1 (cubeSlo M c.1) := by
      refine ⟨le_rfl, ?_⟩
      have hlt : cubeSlo M c.1 < cubeShi M c.1 := by linarith [hs.2.2.2, div_pos zero_lt_one hM_pos]
      split_ifs <;> linarith
    have ht_in : inSliceT M c.2.1 (cubeTlo M c.2.1) := by
      refine ⟨le_rfl, ?_⟩
      have hlt : cubeTlo M c.2.1 < cubeThi M c.2.1 := by linarith [ht.2.2.2, div_pos zero_lt_one hM_pos]
      split_ifs <;> linarith
    constructor
    · rintro ⟨⟨p₁, hp₁, hP1⟩, ⟨p₂, hp₂, hP2⟩⟩
      exact ⟨⟨p₁.2.2, hp₁.2.2, hP1⟩, ⟨p₂.2.2, hp₂.2.2, hP2⟩⟩
    · rintro ⟨⟨r₁, hr₁, hP1⟩, ⟨r₂, hr₂, hP2⟩⟩
      exact ⟨⟨(cubeSlo M c.1, cubeTlo M c.2.1, r₁), ⟨hs_in, ht_in, hr₁⟩, hP1⟩,
        ⟨(cubeSlo M c.1, cubeTlo M c.2.1, r₂), ⟨hs_in, ht_in, hr₂⟩, hP2⟩⟩
  have hfilt : boundaryCubes M (fun p => P p.2.2) =
      (Finset.univ : Finset (Fin (15 * M))) ×ˢ
      ((Finset.univ : Finset (Fin M)) ×ˢ
        ((Finset.univ : Finset (Fin M)).filter (fun k =>
          (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), P r) ∧
          (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), ¬ P r)))) := by
    ext ⟨i, j, k⟩
    simp only [boundaryCubes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact hcube_ne (i, j, k)
  rw [hfilt, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]
  ring

/-- Concrete LWW `(4.26)–(4.27)` failing good-state data for a fixed prime list `p`:
packages the exact `(4.26)` bad set `B₀` and the `2^K - 1` `(4.27)` bad sets `B_I`
from `GoodStateAndLatticeBox`. -/
structure GoodStateData (K : ℕ) where
  Dset : Finset ℤ
  hD0 : ∀ D ∈ Dset, D ≠ 0
  Lmax : ℕ
  ε₀ : ℝ
  hε₀ : 0 ≤ ε₀
  DZ : Finset (Fin K) → Finset ℤ
  Tf : Finset (Fin K) → Finset ℤ
  hTf0 : ∀ I, ∀ t ∈ Tf I, t ≠ 0
  wI : Finset (Fin K) → ℤ → ℝ
  hw_nn : ∀ I, ∀ t ∈ Tf I, 0 ≤ wI I t
  hw_sum : ∀ I, ∑ t ∈ Tf I, wI I t ≤ 1
  δI : Finset (Fin K) → ℝ
  hδI : ∀ I, 0 ≤ δI I
  ηI : Finset (Fin K) → ℝ
  hηI : ∀ I, 0 < ηI I

/-- The actual failing-root set `E(p) ⊆ [0, 1)` for LWW `(4.26)–(4.27)`. -/
def GoodStateData.badSet {K : ℕ} (gd : GoodStateData K) : Set ℝ :=
  {r ∈ Set.Ico (0 : ℝ) 1 |
    ∃ D ∈ gd.Dset, ∃ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
      distZ (((ℓ * D : ℤ) : ℝ) * r) ≤ gd.ε₀} ∪
  ⋃ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
    {r ∈ Set.Ico (0 : ℝ) 1 |
      ENNReal.ofReal (gd.ηI I) ≤ FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) r}

lemma GoodStateData.badSet_measurableSet {K : ℕ} (gd : GoodStateData K) :
    MeasurableSet gd.badSet := by
  unfold GoodStateData.badSet
  have h1 : MeasurableSet {r ∈ Set.Ico (0 : ℝ) 1 |
      ∃ D ∈ gd.Dset, ∃ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
        distZ (((ℓ * D : ℤ) : ℝ) * r) ≤ gd.ε₀} := by
    have heq : {r ∈ Set.Ico (0 : ℝ) 1 |
        ∃ D ∈ gd.Dset, ∃ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
          distZ (((ℓ * D : ℤ) : ℝ) * r) ≤ gd.ε₀} =
        ⋃ p ∈ gd.Dset ×ˢ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
          {r ∈ Set.Ico (0 : ℝ) 1 | distZ (((p.2 * p.1 : ℤ) : ℝ) * r) ≤ gd.ε₀} := by
      ext r
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_product, Prod.exists]
      constructor
      · rintro ⟨hr, D, hD, ℓ, hℓ, hdist⟩; exact ⟨D, ℓ, ⟨hD, hℓ⟩, hr, hdist⟩
      · rintro ⟨D, ℓ, ⟨hD, hℓ⟩, hr, hdist⟩; exact ⟨hr, D, hD, ℓ, hℓ, hdist⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ (fun p _ => smallDistSet_mul_measurableSet (p.2 * p.1) gd.ε₀)
  have h2 : MeasurableSet (⋃ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
      {r ∈ Set.Ico (0 : ℝ) 1 |
        ENNReal.ofReal (gd.ηI I) ≤ FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) r}) := by
    refine Finset.measurableSet_biUnion _ (fun I _ => ?_)
    exact measurableSet_Ico.inter (measurableSet_le measurable_const (FI_ennreal_measurable _ _ _ _))
  exact h1.union h2

/-- Explicit frequency-endpoint budget for the boundary slices of `gd.badSet`. -/
def GoodStateData.boundaryBudget {K : ℕ} (gd : GoodStateData K) : ℕ :=
  (∑ D ∈ gd.Dset, ∑ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
    4 * (Nat.ceil (|((ℓ * D : ℤ) : ℝ)| + 2 * gd.ε₀) + 3)) +
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
    ∑ t ∈ gd.Tf I, ∑ p ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2),
      4 * (Nat.ceil (|(((p.1 - p.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) + 3)

/-- **Concrete Boundary-Cube Bound for LWW `(4.26)–(4.27)` Failing Good-State Set `E(p)`:**
The number of boundary cubes of `p.2.2 ∈ gd.badSet` in the `15 M^3` tiling is at most
`15 * gd.boundaryBudget * M^2`! -/
theorem boundaryCubes_goodState_le {K M : ℕ} (hM : 1 ≤ M) (gd : GoodStateData K) :
    ((boundaryCubes M (fun p => p.2.2 ∈ gd.badSet)).card : ℝ) ≤
      15 * (gd.boundaryBudget : ℝ) * (M : ℝ) ^ 2 := by
  classical
  rw [boundaryCubes_of_rPred_card_eq M (fun r => r ∈ gd.badSet)]
  -- Helper: boundary slices for a single `distZ (m * r) ≤ ε` on `Ico 0 1`!
  have hsingle : ∀ (m : ℤ), m ≠ 0 → ∀ ε : ℝ, 0 ≤ ε →
      ((Finset.univ : Finset (Fin M)).filter (fun k =>
        (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), distZ ((m : ℝ) * r) ≤ ε) ∧
        (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), ¬ distZ ((m : ℝ) * r) ≤ ε))).card ≤
      4 * (Nat.ceil (|(m : ℝ)| + 2 * ε) + 3) := by
    intro m hm ε hε
    have h := boundarySlices_distZ_mono_le hM (φ := id) (Lφ := 1)
      continuousOn_id (fun _ _ _ _ hlt => hlt) (by norm_num) hm hε
    simpa [one_mul] using h
  -- Note: for `r ∈ Ico (cubeRlo M k) (cubeRhi M k)`, automatically `r ∈ Ico 0 1`!
  have hsub01 : ∀ (k : Fin M) {r : ℝ}, r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k) → r ∈ Set.Ico (0 : ℝ) 1 := by
    intro k r hr
    have hb := cubeR_bounds hM k
    exact ⟨le_trans hb.1 hr.1, lt_of_lt_of_le hr.2 hb.2.2.1⟩
  let bSlice (P : ℝ → Prop) : Finset (Fin M) :=
    (Finset.univ : Finset (Fin M)).filter fun k =>
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), P r) ∧
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), ¬ P r)
  -- Split `gd.badSet = B₀ ∪ ⋃_I B_I`.
  let B₀ : ℝ → Prop := fun r =>
    ∃ D ∈ gd.Dset, ∃ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ), distZ (((ℓ * D : ℤ) : ℝ) * r) ≤ gd.ε₀
  let BI (I : Finset (Fin K)) : ℝ → Prop := fun r =>
    ENNReal.ofReal (gd.ηI I) ≤ FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) r
  have hbad_sub : bSlice (fun r => r ∈ gd.badSet) ⊆
      bSlice B₀ ∪ ((Finset.univ : Finset (Finset (Fin K))).erase ∅).biUnion (fun I => bSlice (BI I)) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, ⟨r₁, hr₁, hmem1⟩, ⟨r₂, hr₂, hnmem2⟩⟩
    have hr₂_01 := hsub01 k hr₂
    rw [Finset.mem_union, Finset.mem_biUnion]
    rcases hmem1 with h0 | hU
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r₁, hr₁, h0.2⟩, ⟨r₂, hr₂, ?_⟩⟩
      intro h0'; exact hnmem2 (Or.inl ⟨hr₂_01, h0'⟩)
    · rw [Set.mem_iUnion₂] at hU
      rcases hU with ⟨I, hI, hI1⟩
      right
      refine ⟨I, hI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r₁, hr₁, hI1.2⟩, ⟨r₂, hr₂, ?_⟩⟩⟩
      intro hI2; exact hnmem2 (Or.inr (Set.mem_iUnion₂.mpr ⟨I, hI, hr₂_01, hI2⟩))
  -- Bound `(bSlice B₀).card`
  have hB0_card : (bSlice B₀).card ≤
      ∑ D ∈ gd.Dset, ∑ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
        4 * (Nat.ceil (|((ℓ * D : ℤ) : ℝ)| + 2 * gd.ε₀) + 3) := by
    have hsub0 : bSlice B₀ ⊆ gd.Dset.biUnion (fun D =>
        (Finset.Icc (1 : ℤ) (gd.Lmax : ℤ)).biUnion (fun ℓ =>
          bSlice (fun r => distZ (((ℓ * D : ℤ) : ℝ) * r) ≤ gd.ε₀))) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, ⟨r₁, hr₁, D, hD, ℓ, hℓ, hd1⟩, ⟨r₂, hr₂, hnot2⟩⟩
      rw [Finset.mem_biUnion]
      refine ⟨D, hD, Finset.mem_biUnion.mpr ⟨ℓ, hℓ, ?_⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r₁, hr₁, hd1⟩,
        ⟨r₂, hr₂, fun hd2 => hnot2 ⟨D, hD, ℓ, hℓ, hd2⟩⟩⟩
    calc
      (bSlice B₀).card
          ≤ (gd.Dset.biUnion (fun D =>
              (Finset.Icc (1 : ℤ) (gd.Lmax : ℤ)).biUnion (fun ℓ =>
                bSlice (fun r => distZ (((ℓ * D : ℤ) : ℝ) * r) ≤ gd.ε₀)))).card :=
            Finset.card_le_card hsub0
      _ ≤ ∑ D ∈ gd.Dset, ((Finset.Icc (1 : ℤ) (gd.Lmax : ℤ)).biUnion (fun ℓ =>
            bSlice (fun r => distZ (((ℓ * D : ℤ) : ℝ) * r) ≤ gd.ε₀))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ D ∈ gd.Dset, ∑ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
            (bSlice (fun r => distZ (((ℓ * D : ℤ) : ℝ) * r) ≤ gd.ε₀)).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ D ∈ gd.Dset, ∑ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
            4 * (Nat.ceil (|((ℓ * D : ℤ) : ℝ)| + 2 * gd.ε₀) + 3) := by
            refine Finset.sum_le_sum (fun D hD => Finset.sum_le_sum (fun ℓ hℓ => ?_))
            have hℓ_ne : ℓ ≠ 0 := by rw [Finset.mem_Icc] at hℓ; omega
            exact hsingle (ℓ * D) (mul_ne_zero hℓ_ne (gd.hD0 D hD)) gd.ε₀ gd.hε₀
  -- Bound `(bSlice (BI I)).card`: if `FI_ennreal` changes across `[r₁, r₂]`, some `(t, d₁, d₂)` flips!
  have hBI_card : ∀ I : Finset (Fin K),
      (bSlice (BI I)).card ≤
        ∑ t ∈ gd.Tf I, ∑ p ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2),
          4 * (Nat.ceil (|(((p.1 - p.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) + 3) := by
    intro I
    have hsubI : bSlice (BI I) ⊆ (gd.Tf I).biUnion (fun t =>
        ((gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2)).biUnion (fun p =>
          bSlice (fun r => distZ ((((p.1 - p.2) * t : ℤ) : ℝ) * r) ≤ gd.δI I))) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, ⟨r₁, hr₁, hge1⟩, ⟨r₂, hr₂, hlt2⟩⟩
      -- `FI_ennreal` at `r₁` ≠ `FI_ennreal` at `r₂`, so some `t ∈ Tf I` has different indicator!
      have hne_sum : FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) r₁ ≠
          FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) r₂ := by
        dsimp only [BI] at hge1 hlt2
        exact fun heq => hlt2 (heq ▸ hge1)
      have hex_t : ∃ t ∈ gd.Tf I,
          (r₁ ∈ badPairSet (gd.DZ I) t (gd.δI I) ∧ r₂ ∉ badPairSet (gd.DZ I) t (gd.δI I)) ∨
          (r₂ ∈ badPairSet (gd.DZ I) t (gd.δI I) ∧ r₁ ∉ badPairSet (gd.DZ I) t (gd.δI I)) := by
        by_contra hall
        push Not at hall
        apply hne_sum
        unfold FI_ennreal
        refine Finset.sum_congr rfl (fun t ht => ?_)
        have hiff : r₁ ∈ badPairSet (gd.DZ I) t (gd.δI I) ↔ r₂ ∈ badPairSet (gd.DZ I) t (gd.δI I) :=
          ⟨(hall t ht).1, (hall t ht).2⟩
        by_cases h1 : r₁ ∈ badPairSet (gd.DZ I) t (gd.δI I)
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]
        · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)]
      rcases hex_t with ⟨t, ht, ⟨hb1, hnb2⟩ | ⟨hb2, hnb1⟩⟩
      · rcases hb1 with ⟨_, d₁, hd₁, d₂, hd₂, hne, hdist1⟩
        rw [Finset.mem_biUnion]
        refine ⟨t, ht, Finset.mem_biUnion.mpr ⟨(d₁, d₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd₁, hd₂⟩, hne⟩, ?_⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r₁, hr₁, hdist1⟩, ⟨r₂, hr₂, ?_⟩⟩
        intro hdist2; exact hnb2 ⟨hsub01 k hr₂, d₁, hd₁, d₂, hd₂, hne, hdist2⟩
      · rcases hb2 with ⟨_, d₁, hd₁, d₂, hd₂, hne, hdist2⟩
        rw [Finset.mem_biUnion]
        refine ⟨t, ht, Finset.mem_biUnion.mpr ⟨(d₁, d₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd₁, hd₂⟩, hne⟩, ?_⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r₂, hr₂, hdist2⟩, ⟨r₁, hr₁, ?_⟩⟩
        intro hdist1; exact hnb1 ⟨hsub01 k hr₁, d₁, hd₁, d₂, hd₂, hne, hdist1⟩
    calc
      (bSlice (BI I)).card
          ≤ ((gd.Tf I).biUnion (fun t =>
              ((gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2)).biUnion (fun p =>
                bSlice (fun r => distZ ((((p.1 - p.2) * t : ℤ) : ℝ) * r) ≤ gd.δI I)))).card :=
            Finset.card_le_card hsubI
      _ ≤ ∑ t ∈ gd.Tf I, (((gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2)).biUnion (fun p =>
            bSlice (fun r => distZ ((((p.1 - p.2) * t : ℤ) : ℝ) * r) ≤ gd.δI I))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ t ∈ gd.Tf I, ∑ p ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2),
            (bSlice (fun r => distZ ((((p.1 - p.2) * t : ℤ) : ℝ) * r) ≤ gd.δI I)).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ t ∈ gd.Tf I, ∑ p ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2),
            4 * (Nat.ceil (|(((p.1 - p.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) + 3) := by
            refine Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun p hp => ?_))
            have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            exact hsingle ((p.1 - p.2) * t) (mul_ne_zero (sub_ne_zero.mpr hne) (gd.hTf0 I t ht))
              (gd.δI I) (gd.hδI I)
  have htot : (bSlice (fun r => r ∈ gd.badSet)).card ≤ gd.boundaryBudget := by
    unfold GoodStateData.boundaryBudget
    calc
      (bSlice (fun r => r ∈ gd.badSet)).card
          ≤ (bSlice B₀ ∪ ((Finset.univ : Finset (Finset (Fin K))).erase ∅).biUnion (fun I => bSlice (BI I))).card :=
            Finset.card_le_card hbad_sub
      _ ≤ (bSlice B₀).card + (((Finset.univ : Finset (Finset (Fin K))).erase ∅).biUnion (fun I => bSlice (BI I))).card :=
            Finset.card_union_le _ _
      _ ≤ (bSlice B₀).card + ∑ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅, (bSlice (BI I)).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ _ := Nat.add_le_add hB0_card (Finset.sum_le_sum (fun I _ => hBI_card I))
  have htot_r : ((bSlice (fun r => r ∈ gd.badSet)).card : ℝ) ≤ (gd.boundaryBudget : ℝ) := by
    exact_mod_cast htot
  push_cast
  calc
    15 * (M : ℝ) * (M : ℝ) * ((bSlice (fun r => r ∈ gd.badSet)).card : ℝ)
        ≤ 15 * (M : ℝ) * (M : ℝ) * (gd.boundaryBudget : ℝ) :=
      mul_le_mul_of_nonneg_left htot_r (by positivity)
    _ = 15 * (gd.boundaryBudget : ℝ) * (M : ℝ) ^ 2 := by ring

/-- Exact Lebesgue measure bound on `gd.badSet` via `GoodStateAndLatticeBox.good_state_431_total_bound`. -/
theorem volume_goodState_badSet_le {K : ℕ} (gd : GoodStateData K) {E₀ Bmax : ℝ}
    (hE₀ : 0 ≤ E₀) (hBmax : 0 ≤ Bmax)
    (h0 : 2 * (gd.Dset.card : ℝ) * (gd.Lmax : ℝ) * gd.ε₀ ≤ E₀)
    (hI : ∀ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
      2 * gd.δI I * ((gd.DZ I).card : ℝ) ^ 2 / gd.ηI I ≤ Bmax) :
    (volume gd.badSet).toReal ≤ E₀ + ((2 ^ K - 1 : ℕ) : ℝ) * Bmax := by
  have hvol : volume gd.badSet ≤ ENNReal.ofReal (E₀ + ((2 ^ K - 1 : ℕ) : ℝ) * Bmax) := by
    refine good_state_431_total_bound K _ _ hE₀ hBmax ?_ ?_
    · exact le_trans (volume_bad_426_le gd.Dset gd.hD0 gd.Lmax gd.hε₀) (ENNReal.ofReal_le_ofReal h0)
    · intro I hI_mem
      exact le_trans (volume_bad_427_le (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.hδI I) (gd.hηI I)
        (gd.hTf0 I) (gd.hw_nn I) (gd.hw_sum I)) (ENNReal.ofReal_le_ofReal (hI I hI_mem))
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-!
## Section 3: Concrete One-Edge Failing-Root Count & Proposition 4.5(2) at `K = 26, A = 5.2`
-/

/-- **Exact Operator Split and Adjoint Rerooting Identity (`paper/main.tex`, eq. `(eq:38-split)` & line 741):**
For any finite weighted inner product `⟨g₁, g₂⟩ = ∑ s, σ s * conj(g₁ s) * g₂ s` on `Fintype α`,
self-adjoint `S` with `S f = f`, self-adjoint `Π` with `Π S = S Π`, `K_op = S T S`, and
`A_op = Π K_op Π`:
1. `⟪f, T f⟫ - ⟪f, A_op f⟫ = ⟪(1 - Π) f, K_op f⟫ + ⟪Π f, K_op (1 - Π) f⟫`,
2. `‖⟪Π f, K_op (1 - Π) f⟫‖ = ‖⟪(1 - Π) f, K_op^* (Π f)⟫‖`,
3. `‖⟪f, T f⟫ - ⟪f, A_op f⟫‖ ≤ ‖⟪(1 - Π) f, K_op f⟫‖ + ‖⟪(1 - Π) f, K_op^* (Π f)⟫‖`. -/
theorem operator_split_and_adjoint {α : Type*} [Fintype α]
    (T S P : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α)
    (f : EuclideanSpace ℂ α)
    (hS_sa : LinearMap.adjoint S = S)
    (hSf : S f = f)
    (hP_sa : LinearMap.adjoint P = P) :
    let K_op := S ∘ₗ T ∘ₗ S
    let A_op := P ∘ₗ K_op ∘ₗ P
    ⟪f, T f⟫_ℂ - ⟪f, A_op f⟫_ℂ =
      ⟪(1 - P) f, K_op f⟫_ℂ + ⟪P f, K_op ((1 - P) f)⟫_ℂ ∧
    ‖⟪P f, K_op ((1 - P) f)⟫_ℂ‖ = ‖⟪(1 - P) f, (LinearMap.adjoint K_op) (P f)⟫_ℂ‖ ∧
    ‖⟪f, T f⟫_ℂ - ⟪f, A_op f⟫_ℂ‖ ≤
      ‖⟪(1 - P) f, K_op f⟫_ℂ‖ + ‖⟪(1 - P) f, (LinearMap.adjoint K_op) (P f)⟫_ℂ‖ := by
  intro K_op A_op
  have hKf : ⟪f, T f⟫_ℂ = ⟪f, K_op f⟫_ℂ := by
    dsimp only [K_op]
    change ⟪f, T f⟫_ℂ = ⟪f, S (T (S f))⟫_ℂ
    have h1 := LinearMap.adjoint_inner_right S f (T (S f))
    rw [hS_sa] at h1
    rw [h1, hSf]
  have hAf : ⟪f, A_op f⟫_ℂ = ⟪P f, K_op (P f)⟫_ℂ := by
    dsimp only [A_op]
    change ⟪f, P (K_op (P f))⟫_ℂ = ⟪P f, K_op (P f)⟫_ℂ
    have h1 := LinearMap.adjoint_inner_right P f (K_op (P f))
    rw [hP_sa] at h1
    exact h1
  have hsplit : ⟪f, T f⟫_ℂ - ⟪f, A_op f⟫_ℂ =
      ⟪(1 - P) f, K_op f⟫_ℂ + ⟪P f, K_op ((1 - P) f)⟫_ℂ := by
    rw [hKf, hAf]
    have h1 : (1 - P) f = f - P f := by simp
    rw [h1, inner_sub_left, map_sub, inner_sub_right]
    ring
  have hadj : ⟪P f, K_op ((1 - P) f)⟫_ℂ =
      starRingEnd ℂ ⟪(1 - P) f, (LinearMap.adjoint K_op) (P f)⟫_ℂ := by
    rw [LinearMap.adjoint_inner_right K_op ((1 - P) f) (P f), inner_conj_symm]
  have hnorm_adj : ‖⟪P f, K_op ((1 - P) f)⟫_ℂ‖ =
      ‖⟪(1 - P) f, (LinearMap.adjoint K_op) (P f)⟫_ℂ‖ := by
    rw [hadj, RCLike.norm_conj]
  refine ⟨hsplit, hnorm_adj, ?_⟩
  rw [hsplit, ← hnorm_adj]
  exact norm_add_le _ _

/-- **Concrete One-Edge Failing-Root Set:**
All primitive roots `(u, v) ∈ edgeRoots U V N D a b h k [1,16] [1,2] [0,1)` that ALSO satisfy
the reflected target position cutoff `𝒢_N(u, v, c'/u)(h, k) ∈ [U, 16 U] × [V, 2 V]` AND fail
the LWW `(4.26)–(4.27)` good-state tests (`c'/u ∈ gd.badSet`). -/
def oneEdgeFailRoots {K : ℕ} (U V : ℝ) (N : ℕ) (D a b : ℕ) (h k : ℤ)
    (gd : GoodStateData K) : Finset (ℕ × ℕ) := by
  classical
  exact (edgeRoots U V (N : ℤ) D a b h k (· ∈ Set.Icc (1 : ℝ) 16)
      (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)).filter fun uv =>
    ∃ (hu : 1 ≤ uv.1) (hcop : Nat.Coprime uv.1 uv.2),
      refPositionOK (N : ℝ) U V (h, k) ((uv.1 : ℝ) / U, (uv.2 : ℝ) / V, (detH_c (N : ℤ) hu hcop : ℝ) / (uv.1 : ℝ)) ∧
      ((detH_c (N : ℤ) hu hcop : ℝ) / (uv.1 : ℝ)) ∈ gd.badSet

/-- **Concrete Fixed-List One-Edge Failing-Root Estimate (Proposition 4.5(2), `main.tex` lines 723–731):**
Combines `OneEdgeLineCount.edgeRoots_eq`, `cube_tiling_cor32_root_to_integral`,
`boundaryCubes_refPosition_le`, and `boundaryCubes_goodState_le` to bound
`|oneEdgeFailRoots| / (U * V)` with BOTH reflected position cutoffs and the actual failing
good-state set `gd.badSet`, keeping the **boundary volume error** and the **arithmetic
discrepancy error** explicitly separated! -/
theorem oneEdge_failing_roots_bound (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : ℕ} {U V : ℝ} {N D a b M : ℕ} {h k : ℤ} (gd : GoodStateData K),
        2 ≤ U → 2 ≤ V → 1 ≤ M → 1 ≤ N → (N : ℝ) ≤ C_H * U * V →
        Squarefree (D * a * b) → Nat.Coprime (D * a * b) N →
        Nat.Coprime h.natAbs k.natAbs →
        |(k : ℝ)| / (M : ℝ) ≤ 1 / 32 →
        ((oneEdgeFailRoots U V N D a b h k gd).card : ℝ) / (U * V) ≤
          (if (D : ℤ) ∣ k then
            (μ3 (box3 ∩ {p | refPositionOK (N : ℝ) U V (h, k) p ∧ p.2.2 ∈ gd.badSet})).toReal /
              ((Real.pi ^ 2 / 6) * ∏ p ∈ (D * a * b).primeFactors, ((p : ℝ) + 1))
          else 0) +
          (128 * (16 * |(k : ℝ)| + 18) +
           1920 * (18 + 2 * |(k : ℝ)| + (N : ℝ) * |(k : ℝ)| / (U * V)) +
           15 * (gd.boundaryBudget : ℝ)) /
            ((M : ℝ) * ((Real.pi ^ 2 / 6) * ∏ p ∈ (D * a * b).primeFactors, ((p : ℝ) + 1))) +
          15 * (M : ℝ) ^ 3 * C * ((D * a * b : ℕ) : ℝ) ^ 4 * (N.divisors.card : ℝ) *
            (min U V) ^ (-(1 : ℝ) / 32) := by
  classical
  obtain ⟨C, hC_pos, htiling⟩ := cube_tiling_cor32_root_to_integral C_H hCH
  refine ⟨C, hC_pos, ?_⟩
  intro K U V N D a b M h k gd hU2 hV2 hM1 hN1 hN_bd hsq hSN hprim hk_small
  have hU_pos : 0 < U := by linarith
  have hV_pos : 0 < V := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  haveI : NeZero (D * a * b) := ⟨hsq.ne_zero⟩
  set D_den : ℝ := (Real.pi ^ 2 / 6) * ∏ p ∈ (D * a * b).primeFactors, ((p : ℝ) + 1)
  have hD_pos : 0 < D_den := mul_pos (by positivity) (Finset.prod_pos (fun p _ => by positivity))
  by_cases hDk : (D : ℤ) ∣ k
  · -- Compatible direction `D ∣ k`: `oneEdgeFailRoots = cor32RegionRoots` at `S = D*a*b`!
    have hset_eq : oneEdgeFailRoots U V N D a b h k gd =
        cor32RegionRoots U V (N : ℤ) (D * a * b) (prescribedLine D b h k)
          (fun p => refPositionOK (N : ℝ) U V (h, k) p ∧ p.2.2 ∈ gd.badSet) := by
      unfold oneEdgeFailRoots cor32RegionRoots
      rw [edgeRoots_eq U V (N : ℤ) D a b h k _ _ _ hsq (by simpa using hSN), if_pos hDk]
      ext uv
      simp only [Finset.mem_filter]
    have hnonzero : ∀ p ∈ (D * a * b).primeFactors,
        ((prescribedLine D b h k p).1 : ZMod p) ≠ 0 ∨ ((prescribedLine D b h k p).2 : ZMod p) ≠ 0 := by
      intro p hp
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      by_cases hold : p ∣ D * b
      · simp [prescribedLine, hold]
      · simp only [prescribedLine, hold, if_false]
        by_cases hh : (h : ZMod p) = 0
        · right
          intro hk0
          have hph := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd h p).mp hh)
          have hpk := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk0)
          exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
            (hprim.coprime_dvd_left hph)) hpk
        · exact Or.inl hh
    have hG_meas : MeasurableSet {p : ℝ × ℝ × ℝ | refPositionOK (N : ℝ) U V (h, k) p ∧ p.2.2 ∈ gd.badSet} :=
      (refPositionOK_measurableSet (N : ℝ) U V (h, k)).inter
        (gd.badSet_measurableSet.preimage (measurable_snd.comp measurable_snd))
    have hbd := htiling (U := U) (V := V) (H := (N : ℤ)) (S := D * a * b) (M := M)
      (line := prescribedLine D b h k)
      (fun p => refPositionOK (N : ℝ) U V (h, k) p ∧ p.2.2 ∈ gd.badSet)
      hU2 hV2 hM1 (by exact_mod_cast Nat.ne_of_gt hN1) (by simpa using hN_bd)
      hsq (by simpa using hSN) hnonzero hG_meas
    have hle_tiling := (abs_le.mp hbd).2
    -- Bound `#(boundaryCubes M (refPositionOK ∧ badSet))` using union of the two concrete bounds!
    have hB_card : ((boundaryCubes M (fun p => refPositionOK (N : ℝ) U V (h, k) p ∧ p.2.2 ∈ gd.badSet)).card : ℝ) ≤
        (128 * (16 * |(k : ℝ)| + 18) +
         1920 * (18 + 2 * |(k : ℝ)| + (N : ℝ) * |(k : ℝ)| / (U * V)) +
         15 * (gd.boundaryBudget : ℝ)) * (M : ℝ) ^ 2 := by
      have hsub := boundaryCubes_and_subset M (refPositionOK (N : ℝ) U V (h, k)) (fun p => p.2.2 ∈ gd.badSet)
      have hcu : (boundaryCubes M (fun p => refPositionOK (N : ℝ) U V (h, k) p ∧ p.2.2 ∈ gd.badSet)).card ≤
          (boundaryCubes M (refPositionOK (N : ℝ) U V (h, k))).card +
          (boundaryCubes M (fun p => p.2.2 ∈ gd.badSet)).card :=
        le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hcr : ((boundaryCubes M (fun p => refPositionOK (N : ℝ) U V (h, k) p ∧ p.2.2 ∈ gd.badSet)).card : ℝ) ≤
          ((boundaryCubes M (refPositionOK (N : ℝ) U V (h, k))).card : ℝ) +
          ((boundaryCubes M (fun p => p.2.2 ∈ gd.badSet)).card : ℝ) := by exact_mod_cast hcu
      have h1 := boundaryCubes_refPosition_le hN_pos hU_pos hV_pos hM1 (h, k) hk_small
      have h2 := boundaryCubes_goodState_le hM1 gd
      linarith
    have hB_div :
        ((boundaryCubes M (fun p => refPositionOK (N : ℝ) U V (h, k) p ∧ p.2.2 ∈ gd.badSet)).card : ℝ) /
          ((M : ℝ) ^ 3 * D_den) ≤
        (128 * (16 * |(k : ℝ)| + 18) +
         1920 * (18 + 2 * |(k : ℝ)| + (N : ℝ) * |(k : ℝ)| / (U * V)) +
         15 * (gd.boundaryBudget : ℝ)) / ((M : ℝ) * D_den) := by
      have h1 := div_le_div_of_nonneg_right hB_card (show 0 ≤ (M : ℝ) ^ 3 * D_den by positivity)
      have h2 : (128 * (16 * |(k : ℝ)| + 18) +
          1920 * (18 + 2 * |(k : ℝ)| + (N : ℝ) * |(k : ℝ)| / (U * V)) +
          15 * (gd.boundaryBudget : ℝ)) * (M : ℝ) ^ 2 / ((M : ℝ) ^ 3 * D_den) =
          (128 * (16 * |(k : ℝ)| + 18) +
          1920 * (18 + 2 * |(k : ℝ)| + (N : ℝ) * |(k : ℝ)| / (U * V)) +
          15 * (gd.boundaryBudget : ℝ)) / ((M : ℝ) * D_den) := by
        field_simp [ne_of_gt hM_pos, ne_of_gt hD_pos]
      linarith
    rw [hset_eq, if_pos hDk]
    simp only [Int.natAbs_natCast] at hle_tiling
    dsimp only [D_den] at hB_div
    linarith [hle_tiling, hB_div]
  · -- Incompatible direction `¬ D ∣ k`: `oneEdgeFailRoots = ∅`!
    have hemp : oneEdgeFailRoots U V N D a b h k gd = ∅ := by
      unfold oneEdgeFailRoots
      rw [edgeRoots_eq U V (N : ℤ) D a b h k _ _ _ hsq (by simpa using hSN), if_neg hDk]
      simp
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div, if_neg hDk, zero_add]
    have hmin_nn : 0 ≤ min U V := le_min (le_of_lt hU_pos) (le_of_lt hV_pos)
    have hterm1 : 0 ≤ (128 * (16 * |(k : ℝ)| + 18) +
        1920 * (18 + 2 * |(k : ℝ)| + (N : ℝ) * |(k : ℝ)| / (U * V)) +
        15 * (gd.boundaryBudget : ℝ)) / ((M : ℝ) * D_den) := by positivity
    have hterm2 : 0 ≤ 15 * (M : ℝ) ^ 3 * C * ((D * a * b : ℕ) : ℝ) ^ 4 * (N.divisors.card : ℝ) *
        (min U V) ^ (-(1 : ℝ) / 32) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hmin_nn _)
    linarith

/-- **The Exact `≤ 16` Count for `h` (`paper/main.tex` line 732):**
For any fixed `r' ∈ ℝ` and `k ∈ ℤ`, at most `16` integers `h : ℤ` satisfy
`1 / 16 ≤ h + r' * k ≤ 16`. -/
theorem card_h_of_tau'_in_interval_le_16 (r' : ℝ) (k : ℤ) (Hbox : Finset ℤ) :
    (Hbox.filter (fun h => 1 / 16 ≤ tau' r' (h, k) ∧ tau' r' (h, k) ≤ 16)).card ≤ 16 := by
  set S := Hbox.filter (fun h => 1 / 16 ≤ tau' r' (h, k) ∧ tau' r' (h, k) ≤ 16)
  by_cases hne : S.Nonempty
  · set hmin := S.min' hne
    set hmax := S.max' hne
    have h1 := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    have h2 := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    unfold tau' at h1 h2
    have hdiff_r : (hmax : ℝ) - (hmin : ℝ) ≤ 16 - 1 / 16 := by linarith
    have hdiff_lt : (hmax : ℝ) - (hmin : ℝ) < 16 := by linarith
    have hdiff_z : hmax - hmin < 16 := by exact_mod_cast hdiff_lt
    have hsub : S ⊆ Finset.Icc hmin hmax := fun x hx =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
    calc
      S.card ≤ (Finset.Icc hmin hmax).card := Finset.card_le_card hsub
      _ = (hmax + 1 - hmin).toNat := Int.card_Icc hmin hmax
      _ ≤ 16 := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le 16

open Classical in
/-- **Inner `W₀` and `W₁` Integral Bound (`paper/main.tex` lines 729–733):**
At any fixed `(s, t₀, r') ∈ box3`, summing `|ψ₁(t'/Y)| * (W₀(t' - shift) + W₁(t' - shift))`
over feasible pairs `(h, t')` with `refPositionOK N U V (h, D * t') (s, t₀, r')` and
`|t'| ≤ R_ψ₁ * Y` is bounded by `16 * M_ψ₁ * (1 + (2 * ⌊R_ψ₁ * Y⌋₊ + 1) * M_arc)`. -/
theorem oneEdge_W0_W1_pointwise_bound {N U V Y R_ψ₁ M_ψ₁ M_arc : ℝ} {D : ℕ}
    (hN : 0 < N) (hU : 0 < U) (hV : 0 < V) (hM_ψ₁ : 0 ≤ M_ψ₁) (hM_arc : 0 ≤ M_arc)
    (ψ₁ : ℝ → ℝ) (W₁ : ℤ → ℝ) (shift : ℤ)
    (hψ₁_bd : ∀ t, |ψ₁ t| ≤ M_ψ₁)
    (hW₁_bd : ∀ w, 0 ≤ W₁ w ∧ W₁ w ≤ M_arc)
    (Tbox Hbox : Finset ℤ)
    (hT_sub : Tbox ⊆ Finset.Icc (-(Nat.floor (R_ψ₁ * Y) : ℤ)) (Nat.floor (R_ψ₁ * Y) : ℤ))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ box3) :
    ∑ t' ∈ Tbox, ∑ _h ∈ Hbox.filter (fun h => refPositionOK N U V (h, (D : ℤ) * t') p),
        |ψ₁ ((t' : ℝ) / Y)| * ((if t' = shift then (1 : ℝ) else 0) + W₁ (t' - shift)) ≤
      16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc) := by
  have hinner_card : ∀ t' : ℤ,
      ((Hbox.filter (fun h => refPositionOK N U V (h, (D : ℤ) * t') p)).card : ℝ) ≤ 16 := by
    intro t'
    have hsub : Hbox.filter (fun h => refPositionOK N U V (h, (D : ℤ) * t') p) ⊆
        Hbox.filter (fun h => 1 / 16 ≤ tau' p.2.2 (h, (D : ℤ) * t') ∧
          tau' p.2.2 (h, (D : ℤ) * t') ≤ 16) := by
      intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hH, hok⟩
      have hbd := cG_N_coord_bounds hN hU hV
        ⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩
        ⟨by nlinarith [hp.2.1.1], by nlinarith [hp.2.1.2]⟩
        ⟨hp.2.2.1, le_of_lt hp.2.2.2⟩ hok.1 hok.2
      exact Finset.mem_filter.mpr ⟨hH, hbd.1⟩
    exact_mod_cast le_trans (Finset.card_le_card hsub) (card_h_of_tau'_in_interval_le_16 p.2.2 ((D : ℤ) * t') Hbox)
  have hT_card : (Tbox.card : ℝ) ≤ 2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1 := by
    have h1 := Finset.card_le_card hT_sub
    have h2 : (Finset.Icc (-(Nat.floor (R_ψ₁ * Y) : ℤ)) (Nat.floor (R_ψ₁ * Y) : ℤ)).card =
        2 * Nat.floor (R_ψ₁ * Y) + 1 := by
      rw [Int.card_Icc]; omega
    rw [h2] at h1
    exact_mod_cast h1
  have hstep : ∀ t' ∈ Tbox,
      ∑ _h ∈ Hbox.filter (fun h => refPositionOK N U V (h, (D : ℤ) * t') p),
          |ψ₁ ((t' : ℝ) / Y)| * ((if t' = shift then (1 : ℝ) else 0) + W₁ (t' - shift)) ≤
        16 * M_ψ₁ * ((if t' = shift then (1 : ℝ) else 0) + M_arc) := by
    intro t' _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hW_nn : 0 ≤ (if t' = shift then (1 : ℝ) else 0) + W₁ (t' - shift) := by
      have := (hW₁_bd (t' - shift)).1; split_ifs <;> linarith
    have hW_le : (if t' = shift then (1 : ℝ) else 0) + W₁ (t' - shift) ≤
        (if t' = shift then (1 : ℝ) else 0) + M_arc :=
      add_le_add le_rfl (hW₁_bd (t' - shift)).2
    have hprod_le : |ψ₁ ((t' : ℝ) / Y)| * ((if t' = shift then (1 : ℝ) else 0) + W₁ (t' - shift)) ≤
        M_ψ₁ * ((if t' = shift then (1 : ℝ) else 0) + M_arc) :=
      mul_le_mul (hψ₁_bd _) hW_le hW_nn hM_ψ₁
    have hmul := mul_le_mul (hinner_card t') hprod_le (mul_nonneg (abs_nonneg _) hW_nn) (by norm_num)
    linarith
  have hsum_ind : ∑ t' ∈ Tbox, (if t' = shift then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  calc
    ∑ t' ∈ Tbox, ∑ _h ∈ Hbox.filter (fun h => refPositionOK N U V (h, (D : ℤ) * t') p),
        |ψ₁ ((t' : ℝ) / Y)| * ((if t' = shift then (1 : ℝ) else 0) + W₁ (t' - shift))
        ≤ ∑ t' ∈ Tbox, (16 * M_ψ₁ * ((if t' = shift then (1 : ℝ) else 0) + M_arc)) :=
          Finset.sum_le_sum hstep
    _ = 16 * M_ψ₁ * ((∑ t' ∈ Tbox, (if t' = shift then (1 : ℝ) else 0)) + (Tbox.card : ℝ) * M_arc) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact add_le_add hsum_ind (mul_le_mul_of_nonneg_right hT_card hM_arc)

/-- **Explicit Separation of `x^(-1/8000)` Boundary Volume and `x^(-47/8000)` Arithmetic Discrepancy:**
With cube resolution `M = Nat.ceil (x^(1/8000))` and `min U V ≥ x^(1/5) / 2` (`x ≥ 1`):
1. Exact arithmetic identity `3/8000 - (1/5) * (1/32) = -47/8000`,
2. Boundary volume factor: `1 / M ≤ x^(-1/8000)`,
3. Arithmetic discrepancy factor: `M^3 * (min U V)^(-1/32) ≤ 10 * x^(-47/8000)`. -/
theorem oneEdge_error_exponents_omega27 {x U V : ℝ} (hx : 1 ≤ x)
    (hU : x ^ ((1 : ℝ) / 5) / 2 ≤ U) (hV : x ^ ((1 : ℝ) / 5) / 2 ≤ V) :
    let M : ℕ := Nat.ceil (x ^ ((1 : ℝ) / 8000))
    ((3 : ℝ) / 8000 - ((1 : ℝ) / 5) * ((1 : ℝ) / 32) = -(47 : ℝ) / 8000) ∧
    (1 ≤ M) ∧
    (1 / (M : ℝ) ≤ x ^ (-(1 : ℝ) / 8000)) ∧
    ((M : ℝ) ^ 3 * (min U V) ^ (-(1 : ℝ) / 32) ≤ 10 * x ^ (-(47 : ℝ) / 8000)) := by
  intro M
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx1_ge : 1 ≤ x ^ ((1 : ℝ) / 8000) := Real.one_le_rpow hx (by norm_num)
  have hM_ge1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.le_ceil (x ^ ((1 : ℝ) / 8000))
    dsimp only [M] at h0; rw [h0, Nat.cast_zero] at this; linarith)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
  have hM_ge : x ^ ((1 : ℝ) / 8000) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 8000) := by
    have h1 : (M : ℝ) < x ^ ((1 : ℝ) / 8000) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hinv_le : 1 / (M : ℝ) ≤ x ^ (-(1 : ℝ) / 8000) := by
    rw [show -(1 : ℝ) / 8000 = -((1 : ℝ) / 8000) by ring, Real.rpow_neg (le_of_lt hx_pos),
      one_div]
    exact inv_anti₀ (by positivity) hM_ge
  have hW_ge : x ^ ((1 : ℝ) / 5) / 2 ≤ min U V := le_min hU hV
  have hW_pos : 0 < x ^ ((1 : ℝ) / 5) / 2 := by positivity
  have hW_rpow : (min U V) ^ (-(1 : ℝ) / 32) ≤ 2 ^ ((1 : ℝ) / 32) * x ^ (-(50 : ℝ) / 8000) := by
    have h1 : (min U V) ^ (-(1 : ℝ) / 32) ≤ (x ^ ((1 : ℝ) / 5) / 2) ^ (-(1 : ℝ) / 32) := by
      rw [show -(1 : ℝ) / 32 = -((1 : ℝ) / 32) by ring,
        Real.rpow_neg (le_trans (le_of_lt hW_pos) hW_ge), Real.rpow_neg (le_of_lt hW_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hW_pos _)
        (Real.rpow_le_rpow (le_of_lt hW_pos) hW_ge (by norm_num))
    have h2 : (x ^ ((1 : ℝ) / 5) / 2) ^ (-(1 : ℝ) / 32) = 2 ^ ((1 : ℝ) / 32) * x ^ (-(50 : ℝ) / 8000) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (le_of_lt hx_pos)]
      rw [show -(-(1 : ℝ) / 32) = (1 : ℝ) / 32 by ring,
        show ((1 : ℝ) / 5) * (-(1 : ℝ) / 32) = -(50 : ℝ) / 8000 by norm_num, mul_comm]
    linarith
  have hM3_le : (M : ℝ) ^ 3 ≤ 8 * x ^ ((3 : ℝ) / 8000) := by
    calc
      (M : ℝ) ^ (3 : ℕ) ≤ (2 * x ^ ((1 : ℝ) / 8000)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt hM_pos) hM_le 3
      _ = 8 * (x ^ ((1 : ℝ) / 8000)) ^ (3 : ℕ) := by ring
      _ = 8 * x ^ ((3 : ℝ) / 8000) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (le_of_lt hx_pos)]; norm_num
  have h2_32 : (2 : ℝ) ^ ((1 : ℝ) / 32) ≤ 5 / 4 := by
    have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 32)) ^ (32 : ℕ) ≤ ((5 : ℝ) / 4) ^ (32 : ℕ) := by
      rw [← Real.rpow_natCast _ 32, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    by_contra hlt
    push Not at hlt
    have hgt : ((5 : ℝ) / 4) ^ (32 : ℕ) < ((2 : ℝ) ^ ((1 : ℝ) / 32)) ^ (32 : ℕ) :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hdisc : (M : ℝ) ^ 3 * (min U V) ^ (-(1 : ℝ) / 32) ≤ 10 * x ^ (-(47 : ℝ) / 8000) := by
    calc
      (M : ℝ) ^ 3 * (min U V) ^ (-(1 : ℝ) / 32)
          ≤ (8 * x ^ ((3 : ℝ) / 8000)) * (2 ^ ((1 : ℝ) / 32) * x ^ (-(50 : ℝ) / 8000)) :=
        mul_le_mul hM3_le hW_rpow (Real.rpow_nonneg (le_trans (le_of_lt hW_pos) hW_ge) _) (by positivity)
      _ = (8 * 2 ^ ((1 : ℝ) / 32)) * (x ^ ((3 : ℝ) / 8000) * x ^ (-(50 : ℝ) / 8000)) := by ring
      _ = (8 * 2 ^ ((1 : ℝ) / 32)) * x ^ (-(47 : ℝ) / 8000) := by
        rw [← Real.rpow_add hx_pos]; congr 2; norm_num
      _ ≤ 10 * x ^ (-(47 : ℝ) / 8000) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  exact ⟨by norm_num, hM_ge1, hinv_le, hdisc⟩

/-- **Concrete Weighted One-Edge Failing-Root Sum Bound (`paper/main.tex`, lines 721–737):**
Sums the concrete `oneEdgeFailRoots` count over all compatible prime lists `ℓ ∈ Lists` and
feasible targets `(h, t') ∈ Hbox × Tbox` weighted by `w_list(ℓ) * |ψ₁(t'/Y)| * (W₀ + W₁)`,
integrates over `box3` via `μ3`, and derives the **exact 3-term separated bound**:
- good-state measure integral term `(15 / (π²/6)) * 16 * M_ψ₁ * (1 + (2 ⌊R_ψ₁ Y⌋ + 1) M_arc) * meas(E)`,
- boundary volume term `x^(-1/8000)` times the explicit boundary-slope + frequency-endpoint envelope,
- arithmetic discrepancy term `x^(-47/8000)` times the explicit `150 * C * S^4 * τ(N)` envelope! -/
theorem oneEdge_weighted_root_sum_bound (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : ℕ} {ιL : Type*} (Lists : Finset ιL)
        (D_of a_of b_of : ιL → ℕ) (w_list : ιL → ℝ) (shift_of : ιL → ℤ)
        (gd_of : ιL → GoodStateData K)
        {x U V Y R_ψ₁ M_ψ₁ M_arc E_meas B_env S_max : ℝ} {N : ℕ}
        (ψ₁ : ℝ → ℝ) (W₁ : ℤ → ℝ) (Tbox Hbox : Finset ℤ),
        1 ≤ x → 2 ≤ U → 2 ≤ V → x ^ ((1 : ℝ) / 5) / 2 ≤ U → x ^ ((1 : ℝ) / 5) / 2 ≤ V →
        1 ≤ N → (N : ℝ) ≤ C_H * U * V →
        0 ≤ M_ψ₁ → 0 ≤ M_arc → 0 ≤ E_meas → 0 ≤ B_env → 1 ≤ S_max →
        (∀ t, |ψ₁ t| ≤ M_ψ₁) → (∀ w, 0 ≤ W₁ w ∧ W₁ w ≤ M_arc) →
        Tbox ⊆ Finset.Icc (-(Nat.floor (R_ψ₁ * Y) : ℤ)) (Nat.floor (R_ψ₁ * Y) : ℤ) →
        -- List hypotheses: compatible squarefree moduli coprime to `N`, normalized reciprocal weight `≤ 1`
        (∀ ℓ ∈ Lists, 0 ≤ w_list ℓ) →
        (∀ ℓ ∈ Lists, Squarefree (D_of ℓ * a_of ℓ * b_of ℓ)) →
        (∀ ℓ ∈ Lists, Nat.Coprime (D_of ℓ * a_of ℓ * b_of ℓ) N) →
        (∀ ℓ ∈ Lists, ((D_of ℓ * a_of ℓ * b_of ℓ : ℕ) : ℝ) ≤ S_max) →
        (∑ ℓ ∈ Lists, w_list ℓ / ∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1) ≤ 1) →
        -- Good-state measure & cube-tiling slope/frequency envelopes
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
              (((oneEdgeFailRoots U V N (D_of ℓ) (a_of ℓ) (b_of ℓ) h ((D_of ℓ : ℤ) * t') (gd_of ℓ)).card : ℝ) / (U * V)) ≤
        (15 / (Real.pi ^ 2 / 6)) * (16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc)) * E_meas +
        ((B_env / (Real.pi ^ 2 / 6)) * ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc)))) *
          x ^ (-(1 : ℝ) / 8000) +
        (150 * C * S_max ^ 4 * (N.divisors.card : ℝ) *
          ((∑ ℓ ∈ Lists, w_list ℓ) * (Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc)))) *
          x ^ (-(47 : ℝ) / 8000) := by
  classical
  obtain ⟨C, hC_pos, hfail⟩ := oneEdge_failing_roots_bound C_H hCH
  refine ⟨C, hC_pos, ?_⟩
  intro K ιL Lists D_of a_of b_of w_list shift_of gd_of
    x U V Y R_ψ₁ M_ψ₁ M_arc E_meas B_env S_max N ψ₁ W₁ Tbox Hbox
    hx hU2 hV2 hUx hVx hN1 hN_bd hMψ hMarc hEmeas hBenv hSmax
    hψ_bd hW_bd hTsub hw_nn hsq hSN hSle hrecip hvol_le hsmall hBenv_le
  obtain ⟨_, hM1, hinvM, hM3W⟩ := oneEdge_error_exponents_omega27 hx hUx hVx
  set M : ℕ := Nat.ceil (x ^ ((1 : ℝ) / 8000))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hU_pos : 0 < U := by linarith
  have hV_pos : 0 < V := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hpi_pos : 0 < Real.pi ^ 2 / 6 := by positivity
  -- Helper: weight `W_ht ℓ t' := |ψ₁(t'/Y)| * (W₀ + W₁)` is nonnegative and `≤ M_ψ₁ * (1 + M_arc)`.
  let W_ht (ℓ : ιL) (t' : ℤ) : ℝ :=
    |ψ₁ ((t' : ℝ) / Y)| * ((if t' = shift_of ℓ then (1 : ℝ) else 0) + W₁ (t' - shift_of ℓ))
  have hW_ht_nn : ∀ ℓ t', 0 ≤ W_ht ℓ t' := by
    intro ℓ t'; dsimp only [W_ht]
    apply mul_nonneg (abs_nonneg _)
    have := (hW_bd (t' - shift_of ℓ)).1; split_ifs <;> linarith
  have hW_ht_le : ∀ ℓ t', W_ht ℓ t' ≤ M_ψ₁ * (1 + M_arc) := by
    intro ℓ t'; dsimp only [W_ht]
    have h1 : (if t' = shift_of ℓ then (1 : ℝ) else 0) + W₁ (t' - shift_of ℓ) ≤ 1 + M_arc := by
      have := (hW_bd (t' - shift_of ℓ)).2; split_ifs <;> linarith
    have hnn : 0 ≤ (if t' = shift_of ℓ then (1 : ℝ) else 0) + W₁ (t' - shift_of ℓ) := by
      have := (hW_bd (t' - shift_of ℓ)).1; split_ifs <;> linarith
    exact mul_le_mul (hψ_bd _) h1 hnn hMψ
  -- For each `ℓ ∈ Lists`, integrate the pointwise 16-count bound over `box3 ∩ {p | p.2.2 ∈ badSet}`!
  have hlist_int : ∀ ℓ ∈ Lists,
      ∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
        W_ht ℓ t' * (μ3 (box3 ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p ∧
          p.2.2 ∈ (gd_of ℓ).badSet})).toReal ≤
      15 * (16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc)) * E_meas := by
    intro ℓ hℓ
    set E_set : Set (ℝ × ℝ × ℝ) := box3 ∩ {p | p.2.2 ∈ (gd_of ℓ).badSet}
    have hE_meas : MeasurableSet E_set :=
      box3_measurableSet.inter ((gd_of ℓ).badSet_measurableSet.preimage (measurable_snd.comp measurable_snd))
    -- Express each `toReal` volume as `∫⁻ p in E_set, indicator` and swap the finite sum inside `∫⁻`!
    have hto_lint : ∀ (t' : ℤ) (h : ℤ),
        ENNReal.ofReal (W_ht ℓ t' * (μ3 (box3 ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p ∧
          p.2.2 ∈ (gd_of ℓ).badSet})).toReal) =
        ∫⁻ p in E_set, ({p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p}).indicator
          (fun _ => ENNReal.ofReal (W_ht ℓ t')) p ∂μ3 := by
      intro t' h
      have hsub : box3 ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p ∧ p.2.2 ∈ (gd_of ℓ).badSet} =
          E_set ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p} := by
        ext p; simp only [E_set, Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
      have hfin : μ3 (E_set ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p}) ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt (measure_mono (Set.inter_subset_left.trans Set.inter_subset_left)) ?_)
        rw [μ3_box3]; exact ENNReal.ofReal_lt_top
      rw [hsub, ENNReal.ofReal_mul (hW_ht_nn ℓ t'), ENNReal.ofReal_toReal hfin,
        lintegral_indicator (refPositionOK_measurableSet (N : ℝ) U V (h, (D_of ℓ : ℤ) * t')),
        lintegral_const, Measure.restrict_apply_univ,
        Measure.restrict_apply (refPositionOK_measurableSet (N : ℝ) U V (h, (D_of ℓ : ℤ) * t')),
        Set.inter_comm]
    -- Bound the integrand pointwise on `E_set` via `oneEdge_W0_W1_pointwise_bound`!
    set B_pt : ℝ := 16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc)
    have hB_pt_nn : 0 ≤ B_pt := by dsimp only [B_pt]; positivity
    have hE_vol : μ3 E_set ≤ ENNReal.ofReal (15 * E_meas) := by
      have hsub_prod : E_set ⊆ Set.Icc (1 : ℝ) 16 ×ˢ (Set.Icc (1 : ℝ) 2 ×ˢ (gd_of ℓ).badSet) := by
        rintro ⟨s, t₀, r'⟩ ⟨⟨hs, ht, _⟩, hr⟩
        exact ⟨hs, ht, hr⟩
      have hbad_sub : (gd_of ℓ).badSet ⊆ Set.Ico (0 : ℝ) 1 := by
        rintro r (h0 | hU)
        · exact h0.1
        · rw [Set.mem_iUnion₂] at hU; rcases hU with ⟨_, _, hr, _⟩; exact hr
      have hbad_fin : volume (gd_of ℓ).badSet ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono hbad_sub)
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top))
      calc
        μ3 E_set ≤ μ3 (Set.Icc (1 : ℝ) 16 ×ˢ (Set.Icc (1 : ℝ) 2 ×ˢ (gd_of ℓ).badSet)) :=
          measure_mono hsub_prod
        _ = ENNReal.ofReal 15 * volume (gd_of ℓ).badSet := by
          unfold μ3; rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
            ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
          congr 2; norm_num
        _ = ENNReal.ofReal 15 * ENNReal.ofReal (volume (gd_of ℓ).badSet).toReal := by
          rw [ENNReal.ofReal_toReal hbad_fin]
        _ ≤ ENNReal.ofReal 15 * ENNReal.ofReal E_meas :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hvol_le ℓ hℓ))
        _ = ENNReal.ofReal (15 * E_meas) := (ENNReal.ofReal_mul (by norm_num)).symm
    have hsum_enn :
        ENNReal.ofReal (∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
          W_ht ℓ t' * (μ3 (box3 ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p ∧
            p.2.2 ∈ (gd_of ℓ).badSet})).toReal) ≤
        ENNReal.ofReal (15 * B_pt * E_meas) := by
      have hlhs_eq :
          ENNReal.ofReal (∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
            W_ht ℓ t' * (μ3 (box3 ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p ∧
              p.2.2 ∈ (gd_of ℓ).badSet})).toReal) =
          ∫⁻ p in E_set, (∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
            ({p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p}).indicator
              (fun _ => ENNReal.ofReal (W_ht ℓ t')) p) ∂μ3 := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun t' _ => Finset.sum_nonneg (fun h _ =>
          mul_nonneg (hW_ht_nn ℓ t') ENNReal.toReal_nonneg)),
          lintegral_finset_sum Tbox (fun t' _ => Finset.measurable_sum _ (fun h _ =>
            measurable_const.indicator (refPositionOK_measurableSet _ _ _ _)))]
        refine Finset.sum_congr rfl (fun t' _ => ?_)
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (hW_ht_nn ℓ t') ENNReal.toReal_nonneg),
          lintegral_finset_sum _ (fun h _ => measurable_const.indicator (refPositionOK_measurableSet _ _ _ _))]
        refine Finset.sum_congr rfl (fun h _ => hto_lint t' h)
      rw [hlhs_eq]
      have hpw : ∀ p ∈ E_set,
          (∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
            ({p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p}).indicator
              (fun _ => ENNReal.ofReal (W_ht ℓ t')) p) ≤ ENNReal.ofReal B_pt := by
        intro p hp
        have hinner_eq : ∀ t' ∈ Tbox,
            (∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
              ({p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p}).indicator
                (fun _ => ENNReal.ofReal (W_ht ℓ t')) p) ≤
            ENNReal.ofReal (∑ h ∈ Hbox.filter (fun h => refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p),
              W_ht ℓ t') := by
          intro t' _
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hW_ht_nn ℓ t')]
          have hsub_h : (Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs)).filter
              (fun h => refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p) ⊆
              Hbox.filter (fun h => refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p) := by
            intro h hh; rcases Finset.mem_filter.mp hh with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
          calc
            ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
                ({p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p}).indicator
                  (fun _ => ENNReal.ofReal (W_ht ℓ t')) p
                = ∑ h ∈ (Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs)).filter
                    (fun h => refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p),
                    ENNReal.ofReal (W_ht ℓ t') := by
                  symm
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl (fun h _ => ?_)
                  by_cases hok : refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p
                  · rw [if_pos hok, Set.indicator_of_mem (Set.mem_setOf.mpr hok)]
                  · rw [if_neg hok, Set.indicator_of_notMem (show p ∉ {q | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') q} from hok)]
            _ ≤ ∑ _h ∈ Hbox.filter (fun h => refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p),
                  ENNReal.ofReal (W_ht ℓ t') :=
                  Finset.sum_le_sum_of_subset hsub_h
        calc
          ∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
              ({p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p}).indicator
                (fun _ => ENNReal.ofReal (W_ht ℓ t')) p
              ≤ ∑ t' ∈ Tbox, ENNReal.ofReal
                  (∑ h ∈ Hbox.filter (fun h => refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p), W_ht ℓ t') :=
                Finset.sum_le_sum hinner_eq
          _ = ENNReal.ofReal (∑ t' ∈ Tbox,
                  ∑ h ∈ Hbox.filter (fun h => refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p), W_ht ℓ t') :=
                (ENNReal.ofReal_sum_of_nonneg (fun t' _ => Finset.sum_nonneg (fun _ _ => hW_ht_nn ℓ t'))).symm
          _ ≤ ENNReal.ofReal B_pt :=
                ENNReal.ofReal_le_ofReal (oneEdge_W0_W1_pointwise_bound hN_pos hU_pos hV_pos hMψ hMarc
                  ψ₁ W₁ (shift_of ℓ) hψ_bd hW_bd Tbox Hbox hTsub hp.1)
      have hlint_le :
          ∫⁻ p in E_set, (∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
              ({p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p}).indicator
                (fun _ => ENNReal.ofReal (W_ht ℓ t')) p) ∂μ3 ≤
          ∫⁻ _p in E_set, ENNReal.ofReal B_pt ∂μ3 := by
        refine setLIntegral_mono_ae ?_ ?_
        · exact measurable_const.aemeasurable
        · filter_upwards with p hp; exact hpw p hp
      calc
        ∫⁻ p in E_set, (∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
            ({p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p}).indicator
              (fun _ => ENNReal.ofReal (W_ht ℓ t')) p) ∂μ3
            ≤ ENNReal.ofReal B_pt * μ3 E_set := by
              refine le_trans hlint_le ?_; rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal B_pt * ENNReal.ofReal (15 * E_meas) := mul_le_mul' le_rfl hE_vol
        _ = ENNReal.ofReal (15 * B_pt * E_meas) := by
              rw [← ENNReal.ofReal_mul hB_pt_nn]; congr 1; ring
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_enn
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun t' _ => Finset.sum_nonneg (fun h _ =>
      mul_nonneg (hW_ht_nn ℓ t') ENNReal.toReal_nonneg))),
      ENNReal.toReal_ofReal (by positivity)] at hto
    exact hto
  -- Apply `oneEdge_failing_roots_bound` to every `(ℓ, t', h)` and sum the 3 separated terms!
  have hper_list : ∀ ℓ ∈ Lists,
      ∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
        W_ht ℓ t' * (((oneEdgeFailRoots U V N (D_of ℓ) (a_of ℓ) (b_of ℓ) h
          ((D_of ℓ : ℤ) * t') (gd_of ℓ)).card : ℝ) / (U * V)) ≤
      (15 * (16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc)) * E_meas) /
        ((Real.pi ^ 2 / 6) * ∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1)) +
      ((B_env / (Real.pi ^ 2 / 6)) * ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc))) *
        x ^ (-(1 : ℝ) / 8000)) / (∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1)) +
      150 * C * S_max ^ 4 * (N.divisors.card : ℝ) *
        ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc))) * x ^ (-(47 : ℝ) / 8000) := by
    intro ℓ hℓ
    set P_ℓ : ℝ := ∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1)
    have hP_pos : 0 < P_ℓ := Finset.prod_pos (fun p _ => by positivity)
    have hterm : ∀ t' ∈ Tbox, ∀ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
        W_ht ℓ t' * (((oneEdgeFailRoots U V N (D_of ℓ) (a_of ℓ) (b_of ℓ) h
          ((D_of ℓ : ℤ) * t') (gd_of ℓ)).card : ℝ) / (U * V)) ≤
        W_ht ℓ t' * (μ3 (box3 ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p ∧
          p.2.2 ∈ (gd_of ℓ).badSet})).toReal / ((Real.pi ^ 2 / 6) * P_ℓ) +
        (M_ψ₁ * (1 + M_arc)) * ((B_env / (Real.pi ^ 2 / 6)) * x ^ (-(1 : ℝ) / 8000) / P_ℓ) +
        (M_ψ₁ * (1 + M_arc)) * (150 * C * S_max ^ 4 * (N.divisors.card : ℝ) * x ^ (-(47 : ℝ) / 8000)) := by
      intro t' ht' h hh
      have hprim := (Finset.mem_filter.mp hh).2
      have h1 := hfail (gd_of ℓ) hU2 hV2 hM1 hN1 hN_bd (hsq ℓ hℓ) (hSN ℓ hℓ) hprim (hsmall ℓ hℓ t' ht')
      rw [if_pos (dvd_mul_right (D_of ℓ : ℤ) t')] at h1
      have hB_le : (128 * (16 * |(((D_of ℓ : ℤ) * t' : ℤ) : ℝ)| + 18) +
          1920 * (18 + 2 * |(((D_of ℓ : ℤ) * t' : ℤ) : ℝ)| +
            (N : ℝ) * |(((D_of ℓ : ℤ) * t' : ℤ) : ℝ)| / (U * V)) +
          15 * ((gd_of ℓ).boundaryBudget : ℝ)) / ((M : ℝ) * ((Real.pi ^ 2 / 6) * P_ℓ)) ≤
          (B_env / (Real.pi ^ 2 / 6)) * x ^ (-(1 : ℝ) / 8000) / P_ℓ := by
        calc
          _ ≤ B_env / ((M : ℝ) * ((Real.pi ^ 2 / 6) * P_ℓ)) :=
            div_le_div_of_nonneg_right (hBenv_le ℓ hℓ t' ht') (by positivity)
          _ = (B_env / (Real.pi ^ 2 / 6)) * (1 / (M : ℝ)) / P_ℓ := by
            field_simp [ne_of_gt hM_pos, ne_of_gt hpi_pos, ne_of_gt hP_pos]
          _ ≤ (B_env / (Real.pi ^ 2 / 6)) * x ^ (-(1 : ℝ) / 8000) / P_ℓ := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hP_pos)
            exact mul_le_mul_of_nonneg_left hinvM (by positivity)
      have hA_le : 15 * (M : ℝ) ^ 3 * C * ((D_of ℓ * a_of ℓ * b_of ℓ : ℕ) : ℝ) ^ 4 *
          (N.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) ≤
          150 * C * S_max ^ 4 * (N.divisors.card : ℝ) * x ^ (-(47 : ℝ) / 8000) := by
        have hS4 : ((D_of ℓ * a_of ℓ * b_of ℓ : ℕ) : ℝ) ^ 4 ≤ S_max ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hSle ℓ hℓ) 4
        have hre : 15 * (M : ℝ) ^ 3 * C * ((D_of ℓ * a_of ℓ * b_of ℓ : ℕ) : ℝ) ^ 4 *
            (N.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) =
            (15 * C * (N.divisors.card : ℝ)) * ((D_of ℓ * a_of ℓ * b_of ℓ : ℕ) : ℝ) ^ 4 *
              ((M : ℝ) ^ 3 * (min U V) ^ (-(1 : ℝ) / 32)) := by ring
        rw [hre]
        calc
          _ ≤ (15 * C * (N.divisors.card : ℝ)) * S_max ^ 4 * (10 * x ^ (-(47 : ℝ) / 8000)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hS4 (by positivity)) hM3W ?_ (by positivity)
            exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_min (le_of_lt hU_pos) (le_of_lt hV_pos)) _)
          _ = 150 * C * S_max ^ 4 * (N.divisors.card : ℝ) * x ^ (-(47 : ℝ) / 8000) := by ring
      have hle_all :
          ((oneEdgeFailRoots U V N (D_of ℓ) (a_of ℓ) (b_of ℓ) h
            ((D_of ℓ : ℤ) * t') (gd_of ℓ)).card : ℝ) / (U * V) ≤
          (μ3 (box3 ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p ∧
            p.2.2 ∈ (gd_of ℓ).badSet})).toReal / ((Real.pi ^ 2 / 6) * P_ℓ) +
          (B_env / (Real.pi ^ 2 / 6)) * x ^ (-(1 : ℝ) / 8000) / P_ℓ +
          150 * C * S_max ^ 4 * (N.divisors.card : ℝ) * x ^ (-(47 : ℝ) / 8000) := by
        linarith [h1, hB_le, hA_le]
      have hmul1 := mul_le_mul_of_nonneg_left hle_all (hW_ht_nn ℓ t')
      have hmul2 := mul_le_mul_of_nonneg_right (hW_ht_le ℓ t')
        (show 0 ≤ (B_env / (Real.pi ^ 2 / 6)) * x ^ (-(1 : ℝ) / 8000) / P_ℓ by positivity)
      have hmul3 := mul_le_mul_of_nonneg_right (hW_ht_le ℓ t')
        (show 0 ≤ 150 * C * S_max ^ 4 * (N.divisors.card : ℝ) * x ^ (-(47 : ℝ) / 8000) by positivity)
      have hre1 : W_ht ℓ t' * ((μ3 (box3 ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p ∧
          p.2.2 ∈ (gd_of ℓ).badSet})).toReal / ((Real.pi ^ 2 / 6) * P_ℓ)) =
          W_ht ℓ t' * (μ3 (box3 ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p ∧
          p.2.2 ∈ (gd_of ℓ).badSet})).toReal / ((Real.pi ^ 2 / 6) * P_ℓ) := by ring
      linarith [hmul1, hmul2, hmul3, hre1]
    have hcard_h : ∀ t' : ℤ,
        ((Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs)).card : ℝ) ≤
        (Hbox.card : ℝ) := fun _ => by exact_mod_cast Finset.card_filter_le _ _
    have hconst_sum : ∀ c : ℝ, 0 ≤ c →
        ∑ t' ∈ Tbox, ∑ _h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs), c ≤
        (Tbox.card : ℝ) * (Hbox.card : ℝ) * c := by
      intro c hc
      calc
        ∑ t' ∈ Tbox, ∑ _h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs), c
            = ∑ t' ∈ Tbox, ((Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs)).card : ℝ) * c := by
              refine Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ ∑ _t' ∈ Tbox, (Hbox.card : ℝ) * c :=
              Finset.sum_le_sum (fun t' _ => mul_le_mul_of_nonneg_right (hcard_h t') hc)
        _ = (Tbox.card : ℝ) * (Hbox.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    calc
      ∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
          W_ht ℓ t' * (((oneEdgeFailRoots U V N (D_of ℓ) (a_of ℓ) (b_of ℓ) h
            ((D_of ℓ : ℤ) * t') (gd_of ℓ)).card : ℝ) / (U * V))
          ≤ ∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
              (W_ht ℓ t' * (μ3 (box3 ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p ∧
                p.2.2 ∈ (gd_of ℓ).badSet})).toReal / ((Real.pi ^ 2 / 6) * P_ℓ) +
              (M_ψ₁ * (1 + M_arc)) * ((B_env / (Real.pi ^ 2 / 6)) * x ^ (-(1 : ℝ) / 8000) / P_ℓ) +
              (M_ψ₁ * (1 + M_arc)) * (150 * C * S_max ^ 4 * (N.divisors.card : ℝ) * x ^ (-(47 : ℝ) / 8000))) :=
            Finset.sum_le_sum (fun t' ht' => Finset.sum_le_sum (fun h hh => hterm t' ht' h hh))
      _ = (∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
              W_ht ℓ t' * (μ3 (box3 ∩ {p | refPositionOK (N : ℝ) U V (h, (D_of ℓ : ℤ) * t') p ∧
                p.2.2 ∈ (gd_of ℓ).badSet})).toReal) / ((Real.pi ^ 2 / 6) * P_ℓ) +
          (∑ t' ∈ Tbox, ∑ _h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
              (M_ψ₁ * (1 + M_arc)) * ((B_env / (Real.pi ^ 2 / 6)) * x ^ (-(1 : ℝ) / 8000) / P_ℓ)) +
          (∑ t' ∈ Tbox, ∑ _h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
              (M_ψ₁ * (1 + M_arc)) * (150 * C * S_max ^ 4 * (N.divisors.card : ℝ) * x ^ (-(47 : ℝ) / 8000))) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
      _ ≤ (15 * (16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc)) * E_meas) /
            ((Real.pi ^ 2 / 6) * P_ℓ) +
          ((Tbox.card : ℝ) * (Hbox.card : ℝ) *
            ((M_ψ₁ * (1 + M_arc)) * ((B_env / (Real.pi ^ 2 / 6)) * x ^ (-(1 : ℝ) / 8000) / P_ℓ))) +
          ((Tbox.card : ℝ) * (Hbox.card : ℝ) *
            ((M_ψ₁ * (1 + M_arc)) * (150 * C * S_max ^ 4 * (N.divisors.card : ℝ) * x ^ (-(47 : ℝ) / 8000)))) :=
            add_le_add (add_le_add (div_le_div_of_nonneg_right (hlist_int ℓ hℓ) (by positivity))
              (hconst_sum _ (by positivity))) (hconst_sum _ (by positivity))
      _ = _ := by ring
  -- Sum over `ℓ ∈ Lists` weighted by `w_list ℓ`, using `hrecip` on the integral and boundary terms!
  calc
    ∑ ℓ ∈ Lists, w_list ℓ *
        ∑ t' ∈ Tbox, ∑ h ∈ Hbox.filter (fun h => Nat.Coprime h.natAbs ((D_of ℓ : ℤ) * t').natAbs),
          W_ht ℓ t' * (((oneEdgeFailRoots U V N (D_of ℓ) (a_of ℓ) (b_of ℓ) h
            ((D_of ℓ : ℤ) * t') (gd_of ℓ)).card : ℝ) / (U * V))
        ≤ ∑ ℓ ∈ Lists, w_list ℓ *
            ((15 * (16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc)) * E_meas) /
              ((Real.pi ^ 2 / 6) * ∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1)) +
            ((B_env / (Real.pi ^ 2 / 6)) * ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc))) *
              x ^ (-(1 : ℝ) / 8000)) / (∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1)) +
            150 * C * S_max ^ 4 * (N.divisors.card : ℝ) *
              ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc))) * x ^ (-(47 : ℝ) / 8000)) :=
          Finset.sum_le_sum (fun ℓ hℓ => mul_le_mul_of_nonneg_left (hper_list ℓ hℓ) (hw_nn ℓ hℓ))
    _ = ((15 / (Real.pi ^ 2 / 6)) * (16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc)) * E_meas) *
          (∑ ℓ ∈ Lists, w_list ℓ / ∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1)) +
        ((B_env / (Real.pi ^ 2 / 6)) * ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc))) *
          x ^ (-(1 : ℝ) / 8000)) *
          (∑ ℓ ∈ Lists, w_list ℓ / ∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1)) +
        (150 * C * S_max ^ 4 * (N.divisors.card : ℝ) *
          ((∑ ℓ ∈ Lists, w_list ℓ) * (Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc)))) *
          x ^ (-(47 : ℝ) / 8000) := by
          have h1 : ∀ ℓ : ιL,
              w_list ℓ *
                ((15 * (16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc)) * E_meas) /
                  ((Real.pi ^ 2 / 6) * ∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1)) +
                ((B_env / (Real.pi ^ 2 / 6)) * ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc))) *
                  x ^ (-(1 : ℝ) / 8000)) / (∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1)) +
                150 * C * S_max ^ 4 * (N.divisors.card : ℝ) *
                  ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc))) * x ^ (-(47 : ℝ) / 8000)) =
              ((15 / (Real.pi ^ 2 / 6)) * (16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc)) * E_meas) *
                (w_list ℓ / ∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1)) +
              ((B_env / (Real.pi ^ 2 / 6)) * ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc))) *
                x ^ (-(1 : ℝ) / 8000)) *
                (w_list ℓ / ∏ p ∈ (D_of ℓ * a_of ℓ * b_of ℓ).primeFactors, ((p : ℝ) + 1)) +
              w_list ℓ * (150 * C * S_max ^ 4 * (N.divisors.card : ℝ) *
                ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc))) * x ^ (-(47 : ℝ) / 8000)) := by
            intro ℓ; ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          ring
    _ ≤ (15 / (Real.pi ^ 2 / 6)) * (16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc)) * E_meas +
        ((B_env / (Real.pi ^ 2 / 6)) * ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc)))) *
          x ^ (-(1 : ℝ) / 8000) +
        (150 * C * S_max ^ 4 * (N.divisors.card : ℝ) *
          ((∑ ℓ ∈ Lists, w_list ℓ) * (Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc)))) *
          x ^ (-(47 : ℝ) / 8000) := by
          have h1 := mul_le_of_le_one_right
            (show 0 ≤ (15 / (Real.pi ^ 2 / 6)) * (16 * M_ψ₁ * (1 + (2 * (Nat.floor (R_ψ₁ * Y) : ℝ) + 1) * M_arc)) * E_meas by positivity)
            hrecip
          have h2 := mul_le_of_le_one_right
            (show 0 ≤ (B_env / (Real.pi ^ 2 / 6)) * ((Tbox.card : ℝ) * (Hbox.card : ℝ) * (M_ψ₁ * (1 + M_arc))) *
              x ^ (-(1 : ℝ) / 8000) by positivity)
            hrecip
          linarith

/-- **Proposition 4.5(2) Full Dyadic Assembly at `K = 26, A = 5.2` (`paper/main.tex`, eq. `(eq:one-edge-bound)`):**
Combines:
- exact operator split + adjoint rerooting (`operator_split_and_adjoint`),
- the concrete failing-root integral + boundary volume (`x^(-1/8000 + o(1))`) + arithmetic
  discrepancy (`x^(-47/8000 + o(1))`) bounds on both the direct and adjoint endpoints, and
- summation over the `#D_dyads ≤ C_d * L^(η + a_max)` dyads (`η + a_max = 0.495 + 0.001 + 26/27000 < 1`)
to prove the stated `O(X Y L^(-A - 1)) = O(X Y L^(-6.2))` bound! -/
theorem proposition45_one_edge_omega27 {ι : Type*} (D_dyads : Finset ι)
    (d₀ : ι → ℝ) (diff_abs direct_abs adjoint_abs : ι → ℝ)
    {x X Y L C_d C_meas C_bnd C_disc S_bnd S_disc c_min : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hL : 1 ≤ L)
    (hC_d : 0 ≤ C_d) (hC_meas : 0 ≤ C_meas) (hC_bnd : 0 ≤ C_bnd) (hC_disc : 0 ≤ C_disc)
    -- Certified `K = 26, A = 5.2` Table 1 parameters:
    -- `A = 5.2, C = 0, A_0 = 7, η = 0.495, a_min = 0.001 + 1/27000, a_max = 0.001 + 26/27000`.
    (hdyad_card : (D_dyads.card : ℝ) ≤ C_d * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)))
    (hd₀_pos : ∀ i ∈ D_dyads, 0 < d₀ i)
    -- Operator split + adjoint conjugation (from `operator_split_and_adjoint`):
    (hsplit : ∀ i ∈ D_dyads, diff_abs i ≤ direct_abs i + adjoint_abs i)
    -- Per-dyad one-edge bounds (both direct and adjoint endpoints) separating the 3 sources:
    -- (1) good-state measure `L^(3 A_0) * exp(-c_min * L^(a_min))`,
    -- (2) boundary volume `S_bnd * x^(-1/8000)`,
    -- (3) arithmetic discrepancy `S_disc * x^(-47/8000)`.
    (hdirect : ∀ i ∈ D_dyads,
      direct_abs i / (d₀ i * X * Y) ≤
        C_meas * L ^ (21 : ℝ) * Real.exp (-c_min * L ^ ((0.001 : ℝ) + 1 / 27000)) +
        C_bnd * S_bnd * x ^ (-(1 : ℝ) / 8000) +
        C_disc * S_disc * x ^ (-(47 : ℝ) / 8000))
    (hadjoint : ∀ i ∈ D_dyads,
      adjoint_abs i / (d₀ i * X * Y) ≤
        C_meas * L ^ (21 : ℝ) * Real.exp (-c_min * L ^ ((0.001 : ℝ) + 1 / 27000)) +
        C_bnd * S_bnd * x ^ (-(1 : ℝ) / 8000) +
        C_disc * S_disc * x ^ (-(47 : ℝ) / 8000))
    -- Asymptotic domination at large `x` (`L = log x`): each of the 3 separated terms is `≤ L^(-A - 2) = L^(-7.2)`:
    (hdom_meas : L ^ (21 : ℝ) * Real.exp (-c_min * L ^ ((0.001 : ℝ) + 1 / 27000)) ≤ L ^ (-(5.2 : ℝ) - 2))
    (hdom_bnd : S_bnd * x ^ (-(1 : ℝ) / 8000) ≤ L ^ (-(5.2 : ℝ) - 2))
    (hdom_disc : S_disc * x ^ (-(47 : ℝ) / 8000) ≤ L ^ (-(5.2 : ℝ) - 2)) :
    ∑ i ∈ D_dyads, diff_abs i / d₀ i ≤
      (2 * C_d * (C_meas + C_bnd + C_disc)) * X * Y * L ^ (-(5.2 : ℝ) - 1) := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hXY_pos : 0 < X * Y := mul_pos hX hY
  have hηa_le1 : (0.495 : ℝ) + (0.001 + 26 / 27000) ≤ 1 := by norm_num
  have hper_dyad : ∀ i ∈ D_dyads,
      diff_abs i / d₀ i ≤
        2 * (C_meas + C_bnd + C_disc) * X * Y * L ^ (-(5.2 : ℝ) - 2) := by
    intro i hi
    have hdi : 0 < d₀ i := hd₀_pos i hi
    have hcomb :
        C_meas * L ^ (21 : ℝ) * Real.exp (-c_min * L ^ ((0.001 : ℝ) + 1 / 27000)) +
        C_bnd * S_bnd * x ^ (-(1 : ℝ) / 8000) +
        C_disc * S_disc * x ^ (-(47 : ℝ) / 8000) ≤
        (C_meas + C_bnd + C_disc) * L ^ (-(5.2 : ℝ) - 2) := by
      have h1 := mul_le_mul_of_nonneg_left hdom_meas hC_meas
      have h2 := mul_le_mul_of_nonneg_left hdom_bnd hC_bnd
      have h3 := mul_le_mul_of_nonneg_left hdom_disc hC_disc
      linarith
    have hd1 : direct_abs i / (d₀ i * X * Y) ≤ (C_meas + C_bnd + C_disc) * L ^ (-(5.2 : ℝ) - 2) :=
      le_trans (hdirect i hi) hcomb
    have hd2 : adjoint_abs i / (d₀ i * X * Y) ≤ (C_meas + C_bnd + C_disc) * L ^ (-(5.2 : ℝ) - 2) :=
      le_trans (hadjoint i hi) hcomb
    have hdiv_pos : 0 < d₀ i * X * Y := mul_pos (mul_pos hdi hX) hY
    have hsum_le : diff_abs i / (d₀ i * X * Y) ≤ 2 * (C_meas + C_bnd + C_disc) * L ^ (-(5.2 : ℝ) - 2) := by
      calc
        diff_abs i / (d₀ i * X * Y)
            ≤ (direct_abs i + adjoint_abs i) / (d₀ i * X * Y) :=
          div_le_div_of_nonneg_right (hsplit i hi) (le_of_lt hdiv_pos)
        _ = direct_abs i / (d₀ i * X * Y) + adjoint_abs i / (d₀ i * X * Y) := add_div _ _ _
        _ ≤ 2 * (C_meas + C_bnd + C_disc) * L ^ (-(5.2 : ℝ) - 2) := by linarith
    have hmul := (div_le_iff₀ hdiv_pos).mp hsum_le
    rw [div_le_iff₀ hdi]
    linarith
  have hL_pow : L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)) * L ^ (-(5.2 : ℝ) - 2) ≤
      L ^ (-(5.2 : ℝ) - 1) := by
    rw [← Real.rpow_add hL_pos]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  calc
    ∑ i ∈ D_dyads, diff_abs i / d₀ i
        ≤ ∑ _i ∈ D_dyads, (2 * (C_meas + C_bnd + C_disc) * X * Y * L ^ (-(5.2 : ℝ) - 2)) :=
          Finset.sum_le_sum hper_dyad
    _ = (D_dyads.card : ℝ) * (2 * (C_meas + C_bnd + C_disc) * X * Y * L ^ (-(5.2 : ℝ) - 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_d * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000))) *
          (2 * (C_meas + C_bnd + C_disc) * X * Y * L ^ (-(5.2 : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_right hdyad_card (by positivity)
    _ = (2 * C_d * (C_meas + C_bnd + C_disc)) * X * Y *
          (L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)) * L ^ (-(5.2 : ℝ) - 2)) := by ring
    _ ≤ (2 * C_d * (C_meas + C_bnd + C_disc)) * X * Y * L ^ (-(5.2 : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hL_pow (by positivity)

end Proposition45OneEdge

/-!
## Axiom audit
-/
#print axioms Proposition45OneEdge.cube_tiling_cor32_root_to_integral
#print axioms Proposition45OneEdge.boundaryCubes_refPosition_le
#print axioms Proposition45OneEdge.boundarySlices_distZ_mono_le
#print axioms Proposition45OneEdge.boundaryCubes_goodState_le
#print axioms Proposition45OneEdge.volume_goodState_badSet_le
#print axioms Proposition45OneEdge.operator_split_and_adjoint
#print axioms Proposition45OneEdge.oneEdge_failing_roots_bound
#print axioms Proposition45OneEdge.card_h_of_tau'_in_interval_le_16
#print axioms Proposition45OneEdge.oneEdge_W0_W1_pointwise_bound
#print axioms Proposition45OneEdge.oneEdge_error_exponents_omega27
#print axioms Proposition45OneEdge.oneEdge_weighted_root_sum_bound
#print axioms Proposition45OneEdge.proposition45_one_edge_omega27
