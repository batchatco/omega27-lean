import Proposition45OneEdge

/-!
# Full `2R`-Step Root-to-Integral Formula (`paper/main.tex` eq. `(eq:root-integral)`, line 751)
and Discharging `hroot_le` at `K = 26, A = 5.2` (`Ω(N - p) = 27`)

Starting from `Proposition45OneEdge` (shared 3D cube-tiling Corollary 3.2 engine, reflected
position boundary bounds, monotone `distZ` boundary slice bounds, and Proposition 4.5(2)),
this file formalizes:

1. **Section 1: Multi-Vertex (`2R + 1`) Reflected Position & Good-State Boundary Volume:**
   - Exact algebraic slope-difference identity for `φ_j(r') = τ'(r', w_j) / τ'(r', z_j)`
     confirming continuity, strict monotonicity, and Lipschitz constant `≤ 1024` on the
     feasible subinterval `{r' ∈ [0, 1] | 1/32 ≤ τ'(r', z_j)}`, linked to
     `ReflectedBlockConjugacy.hasDerivAt_tau'_ratio` and `tau'_ratio_deriv_bounds`.
   - Subinterval monotone `distZ` boundary-slice bound (`boundarySlices_distZ_mono_subinterval_le`)
     by linearly extending `φ` outside `[a, b]` and invoking
     `Proposition45OneEdge.boundarySlices_distZ_mono_le`.
   - Concrete `2R + 1`-vertex walk region `walkRegion` (all `2R + 1` reflected position cutoffs
     `𝒢_N(U s, V t₀, r') z_j ∈ Ω` and all `2R + 1` LWW `(4.26)–(4.27)` good-state tests at
     `φ_j(r')`), its measurability, and its explicit `O(M^2)` boundary-cube count
     (`boundaryCubes_walk_region_le`).

2. **Section 2: Unlisted Prime Damping `H_p(ℓ_p)` and Exact Bonferroni Expansion into
   Concrete `cor32RegionRoots`:**
   - Concrete unlisted damping factor `H_p(u, c') = 1 - ρ^{∑_{j=0}^{2R} c_j 1_{ℓ_p = [z_j]_p}}`.
   - Exact disjoint-line decomposition `walkH_eq_sum_reps` over distinct mod-`p` projective
     line representatives `walkReps z p`, proving `0 ≤ H_p ≤ 1` and
     `𝔼[H_p] ≤ (2R + 1) / (p + 1)`.
   - Exact subset-product Corollary 3.2 equidistribution (`walk_subset_prod_cor32`) at
     squarefree modulus `S_Q = S₀ * ∏_{q ∈ Q} q` (`(S_Q, N) = 1`), separating boundary volume
     and arithmetic discrepancy.
   - Single-walk `2R`-step root-to-integral theorem (`walk_root_to_integral_2R_single`) using
     `ConservativeMinorArcAssembly.bonferroni_prod_sub_partial_le` at degree `B` and
     `elemSymm_le_pow_div_factorial`, keeping the **Bonferroni tail**, **boundary volume**,
     and **arithmetic discrepancy** explicitly separated.

3. **Section 3: Full `2R`-Step Root-to-Integral Formula (`paper/main.tex` line 751):**
   - `root_to_integral_2R_concrete`: sums `walk_root_to_integral_2R_single` over all ordered
     walks `γ ∈ Walks` (with arbitrary real walk weights `w_γ` and listed damping `d_γ ∈ [0, 1]`),
     yielding `|(1/(UV)) ∑_{P ∈ Ω ∩ ℤ², prim} F_R(P) - (1/(π²/6)) ∫_{box3} M_R^{ref} dμ3|`
     bounded by explicit separated **Bonferroni tail `exp(-c L^{γ_B})`**,
     **boundary volume `x^{-1/8000 + o(1)}`**, and **arithmetic discrepancy `x^{-47/8000 + o(1)}`**.

4. **Section 4: Discharging `hroot_le` and Closing `(RE1)` at `K = 26, A = 5.2`:**
   - `discharge_hroot_le_omega27`: combines `root_to_integral_2R_concrete` with the pointwise
     local return-moment bound `|M_R^{ref}(p)| ≤ C_M · L^{-2 R E_mom}` to **prove `hroot_le`**
     for the actual arithmetic root sum `∑_{P ∈ Ω ∩ ℤ², prim} F_R(P)`.
   - `conservative_minor_arc_RE1_omega27_concrete`: feeds `discharge_hroot_le_omega27` directly
     into `ConservativeMinorArcAssembly.conservative_spectral_pairing_dyad_sum` (discharging
     `hroot_le`) and combines with `Proposition45OneEdge.proposition45_one_edge_omega27` to
     prove the complete concrete minor-arc bound `O(X Y L^{-5.2})` at `K = 26, A = 5.2`.
-/

noncomputable section

open scoped BigOperators InnerProductSpace
open Real MeasureTheory
open RootCountAndLineEquidist Lemma31AndCor32Concrete OneEdgeLineCount
open GoodStateAndLatticeBox Goldbach.ReflectedBlockConjugacy ConservativeMinorArcAssembly
open Proposition45OneEdge

namespace RootToIntegral2R

/-!
## Section 1: Multi-Vertex (`2R + 1`) Reflected Position & Good-State Boundary Volume
-/

/-- The good-state ratio `φ(r') = τ'(r', w) / τ'(r', z)` at vertex `z` with unimodular
complement `w` (`det2 z w = 1`). At `z = (1, 0), w = (0, 1)`, this equals `r'`. -/
def tau'_ratio (z w : ℤ × ℤ) (r' : ℝ) : ℝ :=
  tau' r' w / tau' r' z

/-- Exact algebraic difference identity for `tau'_ratio`:
`τ'(r₂, w)/τ'(r₂, z) - τ'(r₁, w)/τ'(r₁, z) = (r₂ - r₁) * det2 z w / (τ'(r₁, z) * τ'(r₂, z))`. -/
lemma tau'_ratio_sub_eq (z w : ℤ × ℤ) {r₁ r₂ : ℝ}
    (h1 : tau' r₁ z ≠ 0) (h2 : tau' r₂ z ≠ 0) :
    tau'_ratio z w r₂ - tau'_ratio z w r₁ =
      (r₂ - r₁) * ((det2 z w : ℤ) : ℝ) / (tau' r₁ z * tau' r₂ z) := by
  unfold tau'_ratio tau' det2
  have h1' : (z.1 : ℝ) + r₁ * (z.2 : ℝ) ≠ 0 := h1
  have h2' : (z.1 : ℝ) + r₂ * (z.2 : ℝ) ≠ 0 := h2
  rw [div_sub_div _ _ h2' h1']
  push_cast
  have hden : ((z.1 : ℝ) + r₂ * (z.2 : ℝ)) * ((z.1 : ℝ) + r₁ * (z.2 : ℝ)) =
      ((z.1 : ℝ) + r₁ * (z.2 : ℝ)) * ((z.1 : ℝ) + r₂ * (z.2 : ℝ)) := mul_comm _ _
  rw [hden]
  congr 1
  ring

/-- On any interval `[a, b]` where `τ'(r', z) ≥ 1/32` and `det2 z w = 1`, `tau'_ratio z w` is
continuous, strictly increasing, satisfies the exact derivative formula `1 / τ'(r', z)² ∈ (0, 1024]`,
and has total variation `tau'_ratio z w b - tau'_ratio z w a ≤ 1024 * (b - a)`. -/
theorem tau'_ratio_strictMono_and_lip (z w : ℤ × ℤ) (hdet : det2 z w = 1)
    {a b : ℝ} (hab : a ≤ b)
    (hτ : ∀ r ∈ Set.Icc a b, 1 / 32 ≤ tau' r z) :
    ContinuousOn (tau'_ratio z w) (Set.Icc a b) ∧
    StrictMonoOn (tau'_ratio z w) (Set.Icc a b) ∧
    tau'_ratio z w b - tau'_ratio z w a ≤ 1024 * (b - a) ∧
    (∀ r ∈ Set.Icc a b,
      HasDerivAt (tau'_ratio z w) (((det2 z w : ℤ) : ℝ) / (tau' r z) ^ 2) r ∧
      ((det2 z w : ℤ) : ℝ) / (tau' r z) ^ 2 ≤ 1024) := by
  have hnz : ∀ r ∈ Set.Icc a b, tau' r z ≠ 0 := fun r hr => by linarith [hτ r hr]
  have hcont_tau : ∀ v : ℤ × ℤ, ContinuousOn (fun r => tau' r v) (Set.Icc a b) := fun v => by
    unfold tau'
    exact continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  refine ⟨(hcont_tau w).div (hcont_tau z) hnz, ?_, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hlt
    have hdiff := tau'_ratio_sub_eq z w (hnz r₁ hr₁) (hnz r₂ hr₂)
    rw [hdet] at hdiff
    push_cast at hdiff
    have hpos : 0 < (r₂ - r₁) * 1 / (tau' r₁ z * tau' r₂ z) := by
      have hsub : 0 < r₂ - r₁ := sub_pos.mpr hlt
      have h1 : 0 < tau' r₁ z := by linarith [hτ r₁ hr₁]
      have h2 : 0 < tau' r₂ z := by linarith [hτ r₂ hr₂]
      positivity
    linarith
  · have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    have hdiff := tau'_ratio_sub_eq z w (hnz a ha_mem) (hnz b hb_mem)
    rw [hdet] at hdiff
    push_cast at hdiff
    rw [hdiff, mul_one]
    have h1 : 1 / 32 ≤ tau' a z := hτ a ha_mem
    have h2 : 1 / 32 ≤ tau' b z := hτ b hb_mem
    have hprod_ge : 1 / 1024 ≤ tau' a z * tau' b z := by nlinarith
    have hprod_pos : 0 < tau' a z * tau' b z := by linarith
    rw [div_le_iff₀ hprod_pos]
    nlinarith
  · intro r hr
    exact ⟨hasDerivAt_tau'_ratio z w r (hnz r hr),
      (tau'_ratio_deriv_bounds r z w hdet).2 (hτ r hr)⟩

/-- Since `r' ↦ τ'(r', z) = z₁ + r' z₂` is affine, the feasible set `{r' ∈ [0, 1] | 1/32 ≤ τ'(r', z)}`
is either empty or a closed subinterval `Set.Icc a b` with `0 ≤ a ≤ b ≤ 1`. -/
lemma tau'_ge_subinterval (z : ℤ × ℤ) :
    ({r ∈ Set.Icc (0 : ℝ) 1 | 1 / 32 ≤ tau' r z} = ∅) ∨
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
      {r ∈ Set.Icc (0 : ℝ) 1 | 1 / 32 ≤ tau' r z} = Set.Icc a b := by
  by_cases hk0 : (z.2 : ℝ) = 0
  · by_cases h1 : (1 : ℝ) / 32 ≤ (z.1 : ℝ)
    · right
      refine ⟨0, 1, le_rfl, zero_le_one, le_rfl, ?_⟩
      ext r; simp only [Set.mem_setOf_eq, Set.mem_Icc, tau', hk0, mul_zero, add_zero]
      exact ⟨fun h => h.1, fun h => ⟨h, h1⟩⟩
    · left
      ext r; simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
        tau', hk0, mul_zero, add_zero]
      exact fun h => h1 h.2
  · rcases lt_or_gt_of_ne hk0 with hk_neg | hk_pos
    · -- Decreasing affine function: `1/32 ≤ z₁ + r z₂ ↔ r ≤ (z₁ - 1/32) / (-z₂)`.
      set r_hi : ℝ := min 1 (((z.1 : ℝ) - 1 / 32) / (-(z.2 : ℝ)))
      by_cases h0 : 0 ≤ r_hi
      · right
        refine ⟨0, r_hi, le_rfl, h0, min_le_left _ _, ?_⟩
        ext r; simp only [Set.mem_setOf_eq, Set.mem_Icc, tau']
        have hneg_pos : 0 < -(z.2 : ℝ) := by linarith
        constructor
        · rintro ⟨⟨hr0, hr1⟩, hτ⟩
          refine ⟨hr0, le_min hr1 ((le_div_iff₀ hneg_pos).mpr (by linarith))⟩
        · rintro ⟨hr0, hrr⟩
          have hr1 : r ≤ 1 := le_trans hrr (min_le_left _ _)
          have hr2 : r ≤ ((z.1 : ℝ) - 1 / 32) / (-(z.2 : ℝ)) := le_trans hrr (min_le_right _ _)
          have hmul := (le_div_iff₀ hneg_pos).mp hr2
          exact ⟨⟨hr0, hr1⟩, by linarith⟩
      · left
        ext r; simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, tau']
        rintro ⟨⟨hr0, hr1⟩, hτ⟩
        have hneg_pos : 0 < -(z.2 : ℝ) := by linarith
        have hr2 : r ≤ ((z.1 : ℝ) - 1 / 32) / (-(z.2 : ℝ)) :=
          (le_div_iff₀ hneg_pos).mpr (by linarith)
        exact h0 (le_trans hr0 (le_min hr1 hr2))
    · -- Increasing affine function: `1/32 ≤ z₁ + r z₂ ↔ (1/32 - z₁) / z₂ ≤ r`.
      set r_lo : ℝ := max 0 ((1 / 32 - (z.1 : ℝ)) / (z.2 : ℝ))
      by_cases h1 : r_lo ≤ 1
      · right
        refine ⟨r_lo, 1, le_max_left _ _, h1, le_rfl, ?_⟩
        ext r; simp only [Set.mem_setOf_eq, Set.mem_Icc, tau']
        constructor
        · rintro ⟨⟨hr0, hr1⟩, hτ⟩
          refine ⟨max_le hr0 ((div_le_iff₀ hk_pos).mpr (by linarith)), hr1⟩
        · rintro ⟨hrr, hr1⟩
          have hr0 : 0 ≤ r := le_trans (le_max_left _ _) hrr
          have hr2 : (1 / 32 - (z.1 : ℝ)) / (z.2 : ℝ) ≤ r := le_trans (le_max_right _ _) hrr
          have hmul := (div_le_iff₀ hk_pos).mp hr2
          exact ⟨⟨hr0, hr1⟩, by linarith⟩
      · left
        ext r; simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, tau']
        rintro ⟨⟨hr0, hr1⟩, hτ⟩
        have hr2 : (1 / 32 - (z.1 : ℝ)) / (z.2 : ℝ) ≤ r :=
          (div_le_iff₀ hk_pos).mpr (by linarith)
        exact h1 (le_trans (max_le hr0 hr2) hr1)

/-- `distZ` is 1-periodic: shifting by any integer leaves `distZ` unchanged. -/
lemma distZ_add_int (x : ℝ) (k : ℤ) : distZ (x + (k : ℝ)) = distZ x := by
  apply le_antisymm
  · have h1 := distZ_le_abs_sub_int (x + (k : ℝ)) (round x + k)
    have h2 : x + (k : ℝ) - ((round x + k : ℤ) : ℝ) = x - (round x : ℝ) := by push_cast; ring
    rwa [h2] at h1
  · have h1 := distZ_le_abs_sub_int x (round (x + (k : ℝ)) - k)
    have h2 : x - ((round (x + (k : ℝ)) - k : ℤ) : ℝ) = (x + (k : ℝ)) - (round (x + (k : ℝ)) : ℝ) := by
      push_cast; ring
    rwa [h2] at h1

/-- For any integer frequency `m` and real `x`, `distZ (m * Int.fract x) = distZ (m * x)`. -/
lemma distZ_mul_fract (m : ℤ) (x : ℝ) :
    distZ ((m : ℝ) * Int.fract x) = distZ ((m : ℝ) * x) := by
  have hx : (m : ℝ) * x = (m : ℝ) * Int.fract x + ((m * ⌊x⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [hx, distZ_add_int]

open Classical in
/-- Boundary `r'`-slices of a closed interval `Set.Icc a b` (`0 ≤ a ≤ b ≤ 1`) are at most `2`
(at most one slice containing `a` and one slice containing `b`). -/
lemma boundarySlices_Icc_le {M : ℕ} (hM : 1 ≤ M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ((Finset.univ : Finset (Fin M)).filter (fun k =>
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), r ∈ Set.Icc a b) ∧
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), r ∉ Set.Icc a b))).card ≤ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set S := (Finset.univ : Finset (Fin M)).filter (fun k =>
    (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), r ∈ Set.Icc a b) ∧
    (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), r ∉ Set.Icc a b))
  have hsub : S.image Fin.val ⊆ {Nat.floor ((M : ℝ) * a), Nat.floor ((M : ℝ) * b)} := by
    intro kv hkv
    rcases Finset.mem_image.mp hkv with ⟨k, hk, rfl⟩
    rcases (Finset.mem_filter.mp hk).2 with ⟨⟨r₁, hr₁, h1ab⟩, ⟨r₂, hr₂, h2nab⟩⟩
    have h2or : r₂ < a ∨ b < r₂ := by
      by_contra h
      push Not at h
      exact h2nab h
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h2or with hlt_a | hgt_b
    · left
      have hlo : cubeRlo M k < a := lt_of_le_of_lt hr₂.1 hlt_a
      have hhi : a < cubeRhi M k := lt_of_le_of_lt h1ab.1 hr₁.2
      unfold cubeRlo at hlo; unfold cubeRhi at hhi
      have h1 : (k.val : ℝ) < (M : ℝ) * a := by
        have := (div_lt_iff₀ hM_pos).mp hlo; linarith
      have h2 : (M : ℝ) * a < ((k.val + 1 : ℕ) : ℝ) := by
        have := (lt_div_iff₀ hM_pos).mp hhi; linarith
      have hf1 : k.val ≤ Nat.floor ((M : ℝ) * a) := Nat.le_floor (le_of_lt h1)
      have hf2 : Nat.floor ((M : ℝ) * a) < k.val + 1 := by
        have : ((Nat.floor ((M : ℝ) * a) : ℕ) : ℝ) < ((k.val + 1 : ℕ) : ℝ) :=
          lt_of_le_of_lt (Nat.floor_le (mul_nonneg (le_of_lt hM_pos) ha)) h2
        exact_mod_cast this
      omega
    · right
      have hlo : cubeRlo M k ≤ b := le_trans hr₁.1 h1ab.2
      have hhi : b < cubeRhi M k := lt_trans hgt_b hr₂.2
      unfold cubeRlo at hlo; unfold cubeRhi at hhi
      have h1 : (k.val : ℝ) ≤ (M : ℝ) * b := by
        have := (div_le_iff₀ hM_pos).mp hlo; linarith
      have h2 : (M : ℝ) * b < ((k.val + 1 : ℕ) : ℝ) := by
        have := (lt_div_iff₀ hM_pos).mp hhi; linarith
      have hf1 : k.val ≤ Nat.floor ((M : ℝ) * b) := Nat.le_floor h1
      have hf2 : Nat.floor ((M : ℝ) * b) < k.val + 1 := by
        have : ((Nat.floor ((M : ℝ) * b) : ℕ) : ℝ) < ((k.val + 1 : ℕ) : ℝ) :=
          lt_of_le_of_lt (Nat.floor_le (mul_nonneg (le_of_lt hM_pos) (le_trans ha hab))) h2
        exact_mod_cast this
      omega
  have _ := hb
  calc
    S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
    _ ≤ ({Nat.floor ((M : ℝ) * a), Nat.floor ((M : ℝ) * b)} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

open Classical in
/-- **Subinterval Monotone `distZ` Boundary-Slice Bound:**
For any subinterval `[a, b] ⊆ [0, 1]`, any continuous strictly increasing `φ` on `[a, b]` with
`φ b - φ a ≤ Lφ`, any nonzero integer frequency `m ≠ 0`, and any `ε ≥ 0`, extending `φ` linearly
with slope `1` outside `[a, b]` and invoking `Proposition45OneEdge.boundarySlices_distZ_mono_le`
proves that at most `4 * (⌈(Lφ + 1) * |m| + 2 ε⌉ + 3) + 2` slices of `[0, 1)` are boundary
slices of `{r' ∈ [a, b] | ‖m · φ(r')‖ ≤ ε}`. -/
theorem boundarySlices_distZ_mono_subinterval_le {M : ℕ} (hM : 1 ≤ M)
    {a b Lφ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (φ : ℝ → ℝ) (hcont : ContinuousOn φ (Set.Icc a b))
    (hmono : StrictMonoOn φ (Set.Icc a b)) (hvar : φ b - φ a ≤ Lφ)
    {m : ℤ} (hm : m ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Finset.univ : Finset (Fin M)).filter (fun k =>
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), r ∈ Set.Icc a b ∧ distZ ((m : ℝ) * φ r) ≤ ε) ∧
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), ¬ (r ∈ Set.Icc a b ∧ distZ ((m : ℝ) * φ r) ≤ ε)))).card ≤
      4 * (Nat.ceil ((Lφ + 1) * |(m : ℝ)| + 2 * ε) + 3) + 2 := by
  -- Extend `φ` continuously and strictly monotonically from `[a, b]` to `[0, 1]` with slope `1` outside `[a, b]`.
  let φext : ℝ → ℝ := fun r =>
    if r < a then φ a + (r - a)
    else if r ≤ b then φ r
    else φ b + (r - b)
  have hφext_eq : ∀ r ∈ Set.Icc a b, φext r = φ r := by
    intro r ⟨hra, hrb⟩
    dsimp only [φext]
    rw [if_neg (not_lt.mpr hra), if_pos hrb]
  have hφext_cont : ContinuousOn φext (Set.Icc 0 1) := by
    -- Express `φext r = φ (max a (min b r)) + (r - max a (min b r))`, which is manifestly continuous!
    have heq : ∀ r : ℝ, φext r = φ (max a (min b r)) + (r - max a (min b r)) := by
      intro r
      dsimp only [φext]
      by_cases h1 : r < a
      · have hmin : min b r = r := min_eq_right (le_trans (le_of_lt h1) hab)
        have hmax : max a r = a := max_eq_left (le_of_lt h1)
        rw [if_pos h1, hmin, hmax]
      · push Not at h1
        rw [if_neg (not_lt.mpr h1)]
        by_cases h2 : r ≤ b
        · have hmin : min b r = r := min_eq_right h2
          have hmax : max a r = r := max_eq_right h1
          rw [if_pos h2, hmin, hmax]; ring
        · push Not at h2
          have hmin : min b r = b := min_eq_left (le_of_lt h2)
          have hmax : max a b = b := max_eq_right hab
          rw [if_neg (not_le.mpr h2), hmin, hmax]
    have hclamp_cont : Continuous (fun r : ℝ => max a (min b r)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_maps : Set.MapsTo (fun r : ℝ => max a (min b r)) (Set.Icc (0 : ℝ) 1) (Set.Icc a b) := by
      intro r _
      exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hcomp : ContinuousOn (fun r : ℝ => φ (max a (min b r))) (Set.Icc 0 1) :=
      hcont.comp hclamp_cont.continuousOn hclamp_maps
    have hlin : ContinuousOn (fun r : ℝ => r - max a (min b r)) (Set.Icc 0 1) :=
      continuousOn_id.sub hclamp_cont.continuousOn
    exact (hcomp.add hlin).congr (fun r _ => heq r)
  have hφext_mono : StrictMonoOn φext (Set.Icc 0 1) := by
    intro x _ y _ hxy
    dsimp only [φext]
    by_cases hx1 : x < a <;> by_cases hy1 : y < a
    · rw [if_pos hx1, if_pos hy1]; linarith
    · push Not at hy1
      rw [if_pos hx1, if_neg (not_lt.mpr hy1)]
      by_cases hy2 : y ≤ b
      · rw [if_pos hy2]
        have hle : φ a ≤ φ y := hmono.monotoneOn ⟨le_rfl, hab⟩ ⟨hy1, hy2⟩ hy1
        linarith
      · push Not at hy2
        rw [if_neg (not_le.mpr hy2)]
        have hle : φ a ≤ φ b := hmono.monotoneOn ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
        linarith
    · linarith
    · push Not at hx1 hy1
      rw [if_neg (not_lt.mpr hx1), if_neg (not_lt.mpr hy1)]
      by_cases hx2 : x ≤ b <;> by_cases hy2 : y ≤ b
      · rw [if_pos hx2, if_pos hy2]
        exact hmono ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ hxy
      · push Not at hy2
        rw [if_pos hx2, if_neg (not_le.mpr hy2)]
        have hle : φ x ≤ φ b := hmono.monotoneOn ⟨hx1, hx2⟩ ⟨hab, le_rfl⟩ hx2
        linarith
      · linarith
      · push Not at hx2 hy2
        rw [if_neg (not_le.mpr hx2), if_neg (not_le.mpr hy2)]; linarith
  have hφext_var : φext 1 - φext 0 ≤ Lφ + 1 := by
    have h0 : φext 0 = φ a - a := by
      dsimp only [φext]
      by_cases ha0 : (0 : ℝ) < a
      · rw [if_pos ha0]; ring
      · have hae : a = 0 := le_antisymm (not_lt.mp ha0) ha
        rw [if_neg ha0, if_pos (by linarith), hae]; ring
    have h1 : φext 1 = φ b + (1 - b) := by
      dsimp only [φext]
      rw [if_neg (by linarith)]
      by_cases hb1 : (1 : ℝ) ≤ b
      · have hbe : b = 1 := le_antisymm hb hb1
        rw [if_pos hb1, hbe]; ring
      · rw [if_neg hb1]
    rw [h0, h1]; linarith
  -- Split boundary slices into slices crossing `[a, b]` plus boundary slices of `distZ (m * φext r) ≤ ε`!
  set B_joint := (Finset.univ : Finset (Fin M)).filter (fun k =>
    (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), r ∈ Set.Icc a b ∧ distZ ((m : ℝ) * φ r) ≤ ε) ∧
    (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), ¬ (r ∈ Set.Icc a b ∧ distZ ((m : ℝ) * φ r) ≤ ε)))
  set B_int := (Finset.univ : Finset (Fin M)).filter (fun k =>
    (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), r ∈ Set.Icc a b) ∧
    (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), r ∉ Set.Icc a b))
  set B_ext := (Finset.univ : Finset (Fin M)).filter (fun k =>
    (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), distZ ((m : ℝ) * φext r) ≤ ε) ∧
    (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), ¬ distZ ((m : ℝ) * φext r) ≤ ε))
  have hsub : B_joint ⊆ B_ext ∪ B_int := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨⟨r₁, hr₁, h1ab, h1d⟩, ⟨r₂, hr₂, h2n⟩⟩
    rw [Finset.mem_union]
    by_cases h2ab : r₂ ∈ Set.Icc a b
    · left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r₁, hr₁, ?_⟩, ⟨r₂, hr₂, ?_⟩⟩
      · rwa [hφext_eq r₁ h1ab]
      · rw [hφext_eq r₂ h2ab]; exact fun hd => h2n ⟨h2ab, hd⟩
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r₁, hr₁, h1ab⟩, ⟨r₂, hr₂, h2ab⟩⟩
  have h1 := boundarySlices_distZ_mono_le hM hφext_cont hφext_mono hφext_var hm hε
  have h2 := boundarySlices_Icc_le hM ha hab hb
  calc
    B_joint.card ≤ (B_ext ∪ B_int).card := Finset.card_le_card hsub
    _ ≤ B_ext.card + B_int.card := Finset.card_union_le _ _
    _ ≤ 4 * (Nat.ceil ((Lφ + 1) * |(m : ℝ)| + 2 * ε) + 3) + 2 := Nat.add_le_add h1 h2

/-- Concrete boundary-slice budget for LWW `(4.26)–(4.27)` good-state tests composed with a
Lipschitz `≤ 1024` ratio map `φ_j(r') = τ'(r', w_j) / τ'(r', z_j)` on `{r' ∈ [0, 1] | 1/32 ≤ τ'(r', z_j)}`. -/
def walkBoundaryBudget {K : ℕ} (gd : GoodStateData K) : ℕ :=
  (∑ D ∈ gd.Dset, ∑ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
    (4 * (Nat.ceil (1025 * |(((ℓ * D : ℤ) : ℝ))| + 2 * gd.ε₀) + 3) + 2)) +
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
    ∑ t ∈ gd.Tf I, ∑ p ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2),
      (4 * (Nat.ceil (1025 * |(((p.1 - p.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) + 3) + 2) + 2

/-- Boundary-cube bound for the good-state test `1/32 ≤ τ'(r', z) ∧ Int.fract (τ'(r', w)/τ'(r', z)) ∉ gd.badSet`
at a single walk vertex `z` with unimodular complement `w` (`det2 z w = 1`). -/
theorem boundaryCubes_tau'_ratio_goodState_le {K M : ℕ} (hM : 1 ≤ M)
    (z w : ℤ × ℤ) (hdet : det2 z w = 1) (gd : GoodStateData K) :
    ((boundaryCubes M (fun p =>
      1 / 32 ≤ tau' p.2.2 z ∧ Int.fract (tau'_ratio z w p.2.2) ∉ gd.badSet)).card : ℝ) ≤
      15 * (walkBoundaryBudget gd : ℝ) * (M : ℝ) ^ 2 := by
  classical
  let P : ℝ → Prop := fun r => 1 / 32 ≤ tau' r z ∧ Int.fract (tau'_ratio z w r) ∉ gd.badSet
  rw [boundaryCubes_of_rPred_card_eq M P]
  let bSlice (Q : ℝ → Prop) : Finset (Fin M) :=
    (Finset.univ : Finset (Fin M)).filter (fun k =>
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), Q r) ∧
      (∃ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), ¬ Q r))
  -- Split on whether `{r ∈ [0, 1] | 1/32 ≤ τ'(r, z)}` is empty or a closed interval `[a, b]`.
  rcases tau'_ge_subinterval z with hemp | ⟨a, b, ha, hab, hb, hIcc⟩
  · -- Empty feasible set: zero boundary slices!
    have hzero : (bSlice P).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ ⟨⟨r, hr, hτ, _⟩, _⟩
      have hb_k := cubeR_bounds hM k
      have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hb_k.1 hr.1, le_trans (le_of_lt hr.2) hb_k.2.2.1⟩
      have hmem : r ∈ ({r ∈ Set.Icc (0 : ℝ) 1 | 1 / 32 ≤ tau' r z} : Set ℝ) := ⟨hr01, hτ⟩
      rw [hemp] at hmem; exact hmem
    rw [hzero, mul_zero, Nat.cast_zero]; positivity
  · -- Nonempty feasible interval `[a, b] ⊆ [0, 1]`.
    have hτ_ab : ∀ r ∈ Set.Icc a b, 1 / 32 ≤ tau' r z := fun r hr => by
      have : r ∈ ({r ∈ Set.Icc (0 : ℝ) 1 | 1 / 32 ≤ tau' r z} : Set ℝ) := by rw [hIcc]; exact hr
      exact this.2
    have hφ_props := tau'_ratio_strictMono_and_lip z w hdet hab hτ_ab
    have hvar : tau'_ratio z w b - tau'_ratio z w a ≤ 1024 := by
      have hba : b - a ≤ 1 := by linarith
      nlinarith [hφ_props.2.2.1]
    have hsub01 : ∀ k : Fin M, ∀ r ∈ Set.Ico (cubeRlo M k) (cubeRhi M k), r ∈ Set.Icc (0 : ℝ) 1 := by
      intro k r hr
      have hb_k := cubeR_bounds hM k
      exact ⟨le_trans hb_k.1 hr.1, le_trans (le_of_lt hr.2) hb_k.2.2.1⟩
    have hτ_iff_ab : ∀ r ∈ Set.Icc (0 : ℝ) 1, (1 / 32 ≤ tau' r z) ↔ r ∈ Set.Icc a b := by
      intro r hr
      have hmem : r ∈ ({r ∈ Set.Icc (0 : ℝ) 1 | 1 / 32 ≤ tau' r z} : Set ℝ) ↔ r ∈ Set.Icc a b := by
        rw [hIcc]
      exact ⟨fun h => hmem.mp ⟨hr, h⟩, fun h => (hmem.mpr h).2⟩
    -- Single-frequency helper on `[a, b]`.
    have hsingle : ∀ (m : ℤ) (hm : m ≠ 0) (ε : ℝ) (hε : 0 ≤ ε),
        (bSlice (fun r => r ∈ Set.Icc a b ∧ distZ ((m : ℝ) * tau'_ratio z w r) ≤ ε)).card ≤
          4 * (Nat.ceil (1025 * |(m : ℝ)| + 2 * ε) + 3) + 2 := by
      intro m hm ε hε
      have h := boundarySlices_distZ_mono_subinterval_le hM ha hab hb (tau'_ratio z w)
        hφ_props.1 hφ_props.2.1 hvar hm hε
      simpa [bSlice, show (1024 : ℝ) + 1 = 1025 by norm_num] using h
    -- Decompose `bSlice P ⊆ bSlice (· ∈ Icc a b) ∪ bSlice (r ∈ Icc a b ∧ Int.fract (φ r) ∈ gd.badSet)`.
    let B₀ : ℝ → Prop := fun r =>
      r ∈ Set.Icc a b ∧ ∃ D ∈ gd.Dset, ∃ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
        distZ (((ℓ * D : ℤ) : ℝ) * tau'_ratio z w r) ≤ gd.ε₀
    let BI (I : Finset (Fin K)) : ℝ → Prop := fun r =>
      r ∈ Set.Icc a b ∧
        ENNReal.ofReal (gd.ηI I) ≤
          FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) (Int.fract (tau'_ratio z w r))
    have hP_sub : bSlice P ⊆ bSlice (· ∈ Set.Icc a b) ∪
        (bSlice B₀ ∪ ((Finset.univ : Finset (Finset (Fin K))).erase ∅).biUnion (fun I => bSlice (BI I))) := by
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨⟨r₁, hr₁, hτ1, hnb1⟩, ⟨r₂, hr₂, hn2⟩⟩
      have h1ab : r₁ ∈ Set.Icc a b := (hτ_iff_ab r₁ (hsub01 k r₁ hr₁)).mp hτ1
      rw [Finset.mem_union]
      by_cases h2ab : r₂ ∈ Set.Icc a b
      · right
        have hτ2 : 1 / 32 ≤ tau' r₂ z := (hτ_iff_ab r₂ (hsub01 k r₂ hr₂)).mpr h2ab
        have hbad2 : Int.fract (tau'_ratio z w r₂) ∈ gd.badSet := by
          by_contra hnb2; exact hn2 ⟨hτ2, hnb2⟩
        rw [Finset.mem_union]
        rcases hbad2 with ⟨_, D, hD, ℓ, hℓ, hdist⟩ | hU
        · left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨r₂, hr₂, h2ab, D, hD, ℓ, hℓ, by rwa [← distZ_mul_fract]⟩,
            ⟨r₁, hr₁, fun h1 => hnb1 (Or.inl ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩)⟩⟩
          rcases h1.2 with ⟨D', hD', ℓ', hℓ', hdist'⟩
          exact ⟨D', hD', ℓ', hℓ', by rwa [distZ_mul_fract]⟩
        · right
          rw [Set.mem_iUnion₂] at hU
          rcases hU with ⟨I, hI, _, hFI⟩
          rw [Finset.mem_biUnion]
          refine ⟨I, hI, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r₂, hr₂, h2ab, hFI⟩, ⟨r₁, hr₁, ?_⟩⟩⟩
          intro h1
          exact hnb1 (Or.inr (Set.mem_iUnion₂.mpr ⟨I, hI, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, h1.2⟩))
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r₁, hr₁, h1ab⟩, ⟨r₂, hr₂, h2ab⟩⟩
    -- Bound `(bSlice B₀).card`
    have hB0_card : (bSlice B₀).card ≤
        ∑ D ∈ gd.Dset, ∑ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
          (4 * (Nat.ceil (1025 * |(((ℓ * D : ℤ) : ℝ))| + 2 * gd.ε₀) + 3) + 2) := by
      have hsub0 : bSlice B₀ ⊆ gd.Dset.biUnion (fun D =>
          (Finset.Icc (1 : ℤ) (gd.Lmax : ℤ)).biUnion (fun ℓ =>
            bSlice (fun r => r ∈ Set.Icc a b ∧ distZ (((ℓ * D : ℤ) : ℝ) * tau'_ratio z w r) ≤ gd.ε₀))) := by
        intro k hk
        rcases (Finset.mem_filter.mp hk).2 with ⟨⟨r₁, hr₁, h1ab, D, hD, ℓ, hℓ, hdist⟩, ⟨r₂, hr₂, hn2⟩⟩
        rw [Finset.mem_biUnion]
        refine ⟨D, hD, Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨r₁, hr₁, h1ab, hdist⟩, ⟨r₂, hr₂, fun h2 => hn2 ⟨h2.1, D, hD, ℓ, hℓ, h2.2⟩⟩⟩⟩⟩
      calc
        (bSlice B₀).card
            ≤ (gd.Dset.biUnion (fun D => (Finset.Icc (1 : ℤ) (gd.Lmax : ℤ)).biUnion (fun ℓ =>
                bSlice (fun r => r ∈ Set.Icc a b ∧ distZ (((ℓ * D : ℤ) : ℝ) * tau'_ratio z w r) ≤ gd.ε₀)))).card :=
              Finset.card_le_card hsub0
        _ ≤ ∑ D ∈ gd.Dset, ((Finset.Icc (1 : ℤ) (gd.Lmax : ℤ)).biUnion (fun ℓ =>
              bSlice (fun r => r ∈ Set.Icc a b ∧ distZ (((ℓ * D : ℤ) : ℝ) * tau'_ratio z w r) ≤ gd.ε₀))).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ D ∈ gd.Dset, ∑ ℓ ∈ Finset.Icc (1 : ℤ) (gd.Lmax : ℤ),
              (bSlice (fun r => r ∈ Set.Icc a b ∧ distZ (((ℓ * D : ℤ) : ℝ) * tau'_ratio z w r) ≤ gd.ε₀)).card :=
              Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
        _ ≤ _ := by
              refine Finset.sum_le_sum (fun D hD => Finset.sum_le_sum (fun ℓ hℓ => ?_))
              have hℓ0 : ℓ ≠ 0 := by have := (Finset.mem_Icc.mp hℓ).1; omega
              exact hsingle (ℓ * D) (mul_ne_zero hℓ0 (gd.hD0 D hD)) gd.ε₀ gd.hε₀
    -- Bound `(bSlice (BI I)).card`
    have hBI_card : ∀ I : Finset (Fin K), (bSlice (BI I)).card ≤
        ∑ t ∈ gd.Tf I, ∑ p ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2),
          (4 * (Nat.ceil (1025 * |(((p.1 - p.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) + 3) + 2) := by
      intro I
      have hsubI : bSlice (BI I) ⊆ (gd.Tf I).biUnion (fun t =>
          ((gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2)).biUnion (fun p =>
            bSlice (fun r => r ∈ Set.Icc a b ∧ distZ ((((p.1 - p.2) * t : ℤ) : ℝ) * tau'_ratio z w r) ≤ gd.δI I))) := by
        intro k hk
        rcases (Finset.mem_filter.mp hk).2 with ⟨⟨r₁, hr₁, h1ab, hge1⟩, ⟨r₂, hr₂, hn2⟩⟩
        by_cases h2ab : r₂ ∈ Set.Icc a b
        · have hlt2 : ¬ ENNReal.ofReal (gd.ηI I) ≤
              FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) (Int.fract (tau'_ratio z w r₂)) :=
            fun h => hn2 ⟨h2ab, h⟩
          have hne_sum : FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) (Int.fract (tau'_ratio z w r₁)) ≠
              FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) (Int.fract (tau'_ratio z w r₂)) :=
            fun heq => hlt2 (heq ▸ hge1)
          have hex_t : ∃ t ∈ gd.Tf I,
              (Int.fract (tau'_ratio z w r₁) ∈ badPairSet (gd.DZ I) t (gd.δI I) ∧
                Int.fract (tau'_ratio z w r₂) ∉ badPairSet (gd.DZ I) t (gd.δI I)) ∨
              (Int.fract (tau'_ratio z w r₂) ∈ badPairSet (gd.DZ I) t (gd.δI I) ∧
                Int.fract (tau'_ratio z w r₁) ∉ badPairSet (gd.DZ I) t (gd.δI I)) := by
            by_contra hall
            push Not at hall
            apply hne_sum
            unfold FI_ennreal
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have hiff : Int.fract (tau'_ratio z w r₁) ∈ badPairSet (gd.DZ I) t (gd.δI I) ↔
                Int.fract (tau'_ratio z w r₂) ∈ badPairSet (gd.DZ I) t (gd.δI I) :=
              ⟨(hall t ht).1, (hall t ht).2⟩
            by_cases h1 : Int.fract (tau'_ratio z w r₁) ∈ badPairSet (gd.DZ I) t (gd.δI I)
            · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hiff.mp h1)]
            · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt hiff.mpr h1)]
          rcases hex_t with ⟨t, ht, ⟨hb1, hnb2⟩ | ⟨hb2, hnb1⟩⟩
          · rcases hb1 with ⟨_, d₁, hd₁, d₂, hd₂, hne, hdist1⟩
            rw [Finset.mem_biUnion]
            refine ⟨t, ht, Finset.mem_biUnion.mpr ⟨(d₁, d₂),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd₁, hd₂⟩, hne⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨r₁, hr₁, h1ab, by rwa [← distZ_mul_fract]⟩,
                ⟨r₂, hr₂, fun h2 => hnb2 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
                  d₁, hd₁, d₂, hd₂, hne, by rw [distZ_mul_fract]; exact h2.2⟩⟩⟩⟩⟩
          · rcases hb2 with ⟨_, d₁, hd₁, d₂, hd₂, hne, hdist2⟩
            rw [Finset.mem_biUnion]
            refine ⟨t, ht, Finset.mem_biUnion.mpr ⟨(d₁, d₂),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd₁, hd₂⟩, hne⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨r₂, hr₂, h2ab, by rwa [← distZ_mul_fract]⟩,
                ⟨r₁, hr₁, fun h1 => hnb1 ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
                  d₁, hd₁, d₂, hd₂, hne, by rw [distZ_mul_fract]; exact h1.2⟩⟩⟩⟩⟩
        · -- `r₂ ∉ Icc a b`, yet `ENNReal.ofReal (gd.ηI I) ≤ FI_ennreal ... (r₁)` with `0 < ηI I`,
          -- so some `t ∈ Tf I` has `r₁ ∈ badPairSet`, giving a direct boundary slice for that `(t, d₁, d₂)`!
          have hpos : 0 < FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) (Int.fract (tau'_ratio z w r₁)) :=
            lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (gd.hηI I)) hge1
          have hex_t : ∃ t ∈ gd.Tf I, Int.fract (tau'_ratio z w r₁) ∈ badPairSet (gd.DZ I) t (gd.δI I) := by
            by_contra hall
            push Not at hall
            have hzero : FI_ennreal (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.δI I) (Int.fract (tau'_ratio z w r₁)) = 0 := by
              unfold FI_ennreal
              refine Finset.sum_eq_zero (fun t ht => ?_)
              rw [Set.indicator_of_notMem (hall t ht)]
            exact (ne_of_gt hpos) hzero
          rcases hex_t with ⟨t, ht, _, d₁, hd₁, d₂, hd₂, hne, hdist1⟩
          rw [Finset.mem_biUnion]
          refine ⟨t, ht, Finset.mem_biUnion.mpr ⟨(d₁, d₂),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd₁, hd₂⟩, hne⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨r₁, hr₁, h1ab, by rwa [← distZ_mul_fract]⟩,
              ⟨r₂, hr₂, fun h2 => h2ab h2.1⟩⟩⟩⟩
      calc
        (bSlice (BI I)).card
            ≤ ((gd.Tf I).biUnion (fun t =>
                ((gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2)).biUnion (fun p =>
                  bSlice (fun r => r ∈ Set.Icc a b ∧ distZ ((((p.1 - p.2) * t : ℤ) : ℝ) * tau'_ratio z w r) ≤ gd.δI I)))).card :=
              Finset.card_le_card hsubI
        _ ≤ ∑ t ∈ gd.Tf I, (((gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2)).biUnion (fun p =>
              bSlice (fun r => r ∈ Set.Icc a b ∧ distZ ((((p.1 - p.2) * t : ℤ) : ℝ) * tau'_ratio z w r) ≤ gd.δI I))).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ t ∈ gd.Tf I, ∑ p ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2),
              (bSlice (fun r => r ∈ Set.Icc a b ∧ distZ ((((p.1 - p.2) * t : ℤ) : ℝ) * tau'_ratio z w r) ≤ gd.δI I)).card :=
              Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
        _ ≤ _ := by
              refine Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun p hp => ?_))
              have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
              exact hsingle ((p.1 - p.2) * t) (mul_ne_zero (sub_ne_zero.mpr hne) (gd.hTf0 I t ht))
                (gd.δI I) (gd.hδI I)
    have htot : (bSlice P).card ≤ walkBoundaryBudget gd := by
      unfold walkBoundaryBudget
      have hIcc_bd : (bSlice (· ∈ Set.Icc a b)).card ≤ 2 := boundarySlices_Icc_le hM ha hab hb
      have h1 : (bSlice P).card ≤ (bSlice (· ∈ Set.Icc a b)).card +
          (bSlice B₀).card +
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅, (bSlice (BI I)).card := by
        calc
          (bSlice P).card
              ≤ (bSlice (· ∈ Set.Icc a b) ∪
                  (bSlice B₀ ∪ ((Finset.univ : Finset (Finset (Fin K))).erase ∅).biUnion (fun I => bSlice (BI I)))).card :=
                Finset.card_le_card hP_sub
          _ ≤ (bSlice (· ∈ Set.Icc a b)).card +
                (bSlice B₀ ∪ ((Finset.univ : Finset (Finset (Fin K))).erase ∅).biUnion (fun I => bSlice (BI I))).card :=
                Finset.card_union_le _ _
          _ ≤ (bSlice (· ∈ Set.Icc a b)).card + ((bSlice B₀).card +
                (((Finset.univ : Finset (Finset (Fin K))).erase ∅).biUnion (fun I => bSlice (BI I))).card) :=
                Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ (bSlice (· ∈ Set.Icc a b)).card + ((bSlice B₀).card +
                ∑ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅, (bSlice (BI I)).card) :=
                Nat.add_le_add_left (Nat.add_le_add_left Finset.card_biUnion_le _) _
          _ = _ := by omega
      have hsum_BI : ∑ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅, (bSlice (BI I)).card ≤
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin K))).erase ∅,
            ∑ t ∈ gd.Tf I, ∑ p ∈ (gd.DZ I ×ˢ gd.DZ I).filter (fun p => p.1 ≠ p.2),
              (4 * (Nat.ceil (1025 * |(((p.1 - p.2) * t : ℤ) : ℝ)| + 2 * gd.δI I) + 3) + 2) :=
        Finset.sum_le_sum (fun I _ => hBI_card I)
      omega
    have htot_r : ((bSlice P).card : ℝ) ≤ (walkBoundaryBudget gd : ℝ) := by exact_mod_cast htot
    push_cast
    calc
      15 * (M : ℝ) * (M : ℝ) * ((bSlice P).card : ℝ)
          ≤ 15 * (M : ℝ) * (M : ℝ) * (walkBoundaryBudget gd : ℝ) :=
        mul_le_mul_of_nonneg_left htot_r (by positivity)
      _ = 15 * (walkBoundaryBudget gd : ℝ) * (M : ℝ) ^ 2 := by ring

/-- Concrete `2R`-step walk geometric region: all `2R + 1` reflected position cutoffs
`𝒢_N(U s, V t₀, r') z_j ∈ [U, 16 U] × [V, 2 V]` AND all `2R + 1` LWW `(4.26)–(4.27)`
good-state tests evaluated at `Int.fract (τ'(r', w_j) / τ'(r', z_j))`. -/
def walkRegion {K R : ℕ} (N U V : ℝ) (z w : Fin (2 * R + 1) → ℤ × ℤ)
    (gd : Fin (2 * R + 1) → GoodStateData K) (p : ℝ × ℝ × ℝ) : Prop :=
  (∀ j : Fin (2 * R + 1), refPositionOK N U V (z j) p) ∧
  (∀ j : Fin (2 * R + 1), Int.fract (tau'_ratio (z j) (w j) p.2.2) ∉ (gd j).badSet)

lemma walkRegion_measurableSet {K R : ℕ} (N U V : ℝ) (z w : Fin (2 * R + 1) → ℤ × ℤ)
    (gd : Fin (2 * R + 1) → GoodStateData K) :
    MeasurableSet {p : ℝ × ℝ × ℝ | walkRegion N U V z w gd p} := by
  have heq : {p : ℝ × ℝ × ℝ | walkRegion N U V z w gd p} =
      (⋂ j : Fin (2 * R + 1), {p | refPositionOK N U V (z j) p}) ∩
      (⋂ j : Fin (2 * R + 1), {p : ℝ × ℝ × ℝ | Int.fract (tau'_ratio (z j) (w j) p.2.2) ∉ (gd j).badSet}) := by
    ext p; simp [walkRegion]
  rw [heq]
  refine (MeasurableSet.iInter (fun j => refPositionOK_measurableSet N U V (z j))).inter ?_
  refine MeasurableSet.iInter (fun j => ?_)
  have hmeas_ratio : Measurable (fun p : ℝ × ℝ × ℝ => Int.fract (tau'_ratio (z j) (w j) p.2.2)) := by
    have htau : ∀ v : ℤ × ℤ, Measurable (fun p : ℝ × ℝ × ℝ => tau' p.2.2 v) := fun v => by
      unfold tau'
      exact measurable_const.add ((measurable_snd.comp measurable_snd).mul measurable_const)
    have hfr : Measurable (Int.fract : ℝ → ℝ) :=
      measurable_id.sub ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
        (Monotone.measurable (fun (x y : ℝ) h => Int.floor_mono h)))
    exact hfr.comp ((htau (w j)).div (htau (z j)))
  exact hmeas_ratio ((gd j).badSet_measurableSet.compl)

/-- **Multi-Vertex (`2R + 1`) Walk Region Boundary-Cube Bound (`paper/main.tex` lines 781–786):**
Every `2R`-step walk with `|z_j.2| / M ≤ 1/32` and unimodular complements `det2 (z j) (w j) = 1`
has boundary-cube count `O(M^2)` with explicit constant summing the position slopes and
good-state frequencies over all `2R + 1` vertices. -/
theorem boundaryCubes_walk_region_le {K R M : ℕ} {N U V : ℝ}
    (hN : 0 < N) (hU : 0 < U) (hV : 0 < V) (hM : 1 ≤ M)
    (z w : Fin (2 * R + 1) → ℤ × ℤ) (gd : Fin (2 * R + 1) → GoodStateData K)
    (hdet : ∀ j, det2 (z j) (w j) = 1)
    (hsmall : ∀ j, |((z j).2 : ℝ)| / (M : ℝ) ≤ 1 / 32) :
    ((boundaryCubes M (walkRegion N U V z w gd)).card : ℝ) ≤
      (∑ j : Fin (2 * R + 1),
        (128 * (16 * |((z j).2 : ℝ)| + 18) +
         1920 * (18 + 2 * |((z j).2 : ℝ)| + N * |((z j).2 : ℝ)| / (U * V)) +
         15 * (walkBoundaryBudget (gd j) : ℝ))) * (M : ℝ) ^ 2 := by
  classical
  -- On `box3`, `refPositionOK N U V (z j) p` implies `1/16 ≤ tau' p.2.2 (z j)`, hence `1/32 ≤ tau' p.2.2 (z j)`!
  -- So `walkRegion` equals `(∀ j, refPositionOK) ∧ (∀ j, 1/32 ≤ tau' p.2.2 (z j) ∧ Int.fract (tau'_ratio ...) ∉ badSet)` on every cube!
  let Q_pos (p : ℝ × ℝ × ℝ) : Prop := ∀ j : Fin (2 * R + 1), refPositionOK N U V (z j) p
  let Q_gd (p : ℝ × ℝ × ℝ) : Prop :=
    ∀ j : Fin (2 * R + 1), 1 / 32 ≤ tau' p.2.2 (z j) ∧ Int.fract (tau'_ratio (z j) (w j) p.2.2) ∉ (gd j).badSet
  have hiff_on_cube : ∀ c : CubeIdx M, ∀ p ∈ cubeSet M c,
      walkRegion N U V z w gd p ↔ (Q_pos p ∧ Q_gd p) := by
    intro c p hp
    have hs := cubeS_bounds hM c.1
    have hp1_le : p.1 ≤ 16 := by
      have hhi : p.1 ≤ cubeShi M c.1 := by
        have h2 := hp.1.2
        split_ifs at h2 with h <;> linarith
      linarith [hs.2.2.1]
    constructor
    · rintro ⟨hpos, hgd⟩
      refine ⟨hpos, fun j => ⟨?_, hgd j⟩⟩
      have hU_lo : U ≤ U * p.1 * tau' p.2.2 (z j) := (hpos j).1.1
      have h1 : 1 ≤ p.1 * tau' p.2.2 (z j) := by nlinarith
      have hp1_pos : 0 < p.1 := lt_of_lt_of_le (by linarith [hs.1]) hp.1.1
      have hτ_ge : 1 / 16 ≤ tau' p.2.2 (z j) := by nlinarith
      linarith
    · rintro ⟨hpos, hgd⟩
      exact ⟨hpos, fun j => (hgd j).2⟩
  have hbd_eq : boundaryCubes M (walkRegion N U V z w gd) =
      boundaryCubes M (fun p => Q_pos p ∧ Q_gd p) := by
    ext c
    simp only [boundaryCubes, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h2⟩⟩
    · exact ⟨⟨p₁, hp₁, (hiff_on_cube c p₁ hp₁).mp h1⟩,
        ⟨p₂, hp₂, fun h => h2 ((hiff_on_cube c p₂ hp₂).mpr h)⟩⟩
    · exact ⟨⟨p₁, hp₁, (hiff_on_cube c p₁ hp₁).mpr h1⟩,
        ⟨p₂, hp₂, fun h => h2 ((hiff_on_cube c p₂ hp₂).mp h)⟩⟩
  have hsub : boundaryCubes M (walkRegion N U V z w gd) ⊆
      ((Finset.univ : Finset (Fin (2 * R + 1))).biUnion (fun j => boundaryCubes M (refPositionOK N U V (z j)))) ∪
      ((Finset.univ : Finset (Fin (2 * R + 1))).biUnion (fun j =>
        boundaryCubes M (fun p => 1 / 32 ≤ tau' p.2.2 (z j) ∧ Int.fract (tau'_ratio (z j) (w j) p.2.2) ∉ (gd j).badSet))) := by
    rw [hbd_eq]
    have hQpos_eq : boundaryCubes M Q_pos =
        boundaryCubes M (fun p => ∀ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))), refPositionOK N U V (z j) p) := by
      simp [Q_pos]
    have hQgd_eq : boundaryCubes M Q_gd =
        boundaryCubes M (fun p => ∀ j ∈ (Finset.univ : Finset (Fin (2 * R + 1))),
          1 / 32 ≤ tau' p.2.2 (z j) ∧ Int.fract (tau'_ratio (z j) (w j) p.2.2) ∉ (gd j).badSet) := by
      simp [Q_gd]
    refine (boundaryCubes_and_subset M Q_pos Q_gd).trans ?_
    rw [hQpos_eq, hQgd_eq]
    exact Finset.union_subset_union
      (boundaryCubes_forall_subset M Finset.univ (fun j p => refPositionOK N U V (z j) p))
      (boundaryCubes_forall_subset M Finset.univ
        (fun j p => 1 / 32 ≤ tau' p.2.2 (z j) ∧ Int.fract (tau'_ratio (z j) (w j) p.2.2) ∉ (gd j).badSet))
  have hcard_le : (boundaryCubes M (walkRegion N U V z w gd)).card ≤
      (∑ j : Fin (2 * R + 1), (boundaryCubes M (refPositionOK N U V (z j))).card) +
      (∑ j : Fin (2 * R + 1),
        (boundaryCubes M (fun p => 1 / 32 ≤ tau' p.2.2 (z j) ∧ Int.fract (tau'_ratio (z j) (w j) p.2.2) ∉ (gd j).badSet)).card) := by
    calc
      (boundaryCubes M (walkRegion N U V z w gd)).card
          ≤ _ := Finset.card_le_card hsub
      _ ≤ ((Finset.univ : Finset (Fin (2 * R + 1))).biUnion (fun j => boundaryCubes M (refPositionOK N U V (z j)))).card +
          ((Finset.univ : Finset (Fin (2 * R + 1))).biUnion (fun j =>
            boundaryCubes M (fun p => 1 / 32 ≤ tau' p.2.2 (z j) ∧ Int.fract (tau'_ratio (z j) (w j) p.2.2) ∉ (gd j).badSet))).card :=
            Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
  have hcard_r : ((boundaryCubes M (walkRegion N U V z w gd)).card : ℝ) ≤
      (∑ j : Fin (2 * R + 1), ((boundaryCubes M (refPositionOK N U V (z j))).card : ℝ)) +
      (∑ j : Fin (2 * R + 1),
        ((boundaryCubes M (fun p => 1 / 32 ≤ tau' p.2.2 (z j) ∧ Int.fract (tau'_ratio (z j) (w j) p.2.2) ∉ (gd j).badSet)).card : ℝ)) := by
    exact_mod_cast hcard_le
  have hsum1 : ∑ j : Fin (2 * R + 1), ((boundaryCubes M (refPositionOK N U V (z j))).card : ℝ) ≤
      ∑ j : Fin (2 * R + 1),
        (128 * (16 * |((z j).2 : ℝ)| + 18) +
         1920 * (18 + 2 * |((z j).2 : ℝ)| + N * |((z j).2 : ℝ)| / (U * V))) * (M : ℝ) ^ 2 :=
    Finset.sum_le_sum (fun j _ => boundaryCubes_refPosition_le hN hU hV hM (z j) (hsmall j))
  have hsum2 : ∑ j : Fin (2 * R + 1),
        ((boundaryCubes M (fun p => 1 / 32 ≤ tau' p.2.2 (z j) ∧ Int.fract (tau'_ratio (z j) (w j) p.2.2) ∉ (gd j).badSet)).card : ℝ) ≤
      ∑ j : Fin (2 * R + 1), (15 * (walkBoundaryBudget (gd j) : ℝ) * (M : ℝ) ^ 2) :=
    Finset.sum_le_sum (fun j _ => boundaryCubes_tau'_ratio_goodState_le hM (z j) (w j) (hdet j) (gd j))
  calc
    ((boundaryCubes M (walkRegion N U V z w gd)).card : ℝ)
        ≤ _ := hcard_r
    _ ≤ (∑ j : Fin (2 * R + 1),
          (128 * (16 * |((z j).2 : ℝ)| + 18) +
           1920 * (18 + 2 * |((z j).2 : ℝ)| + N * |((z j).2 : ℝ)| / (U * V))) * (M : ℝ) ^ 2) +
        (∑ j : Fin (2 * R + 1), (15 * (walkBoundaryBudget (gd j) : ℝ) * (M : ℝ) ^ 2)) :=
          add_le_add hsum1 hsum2
    _ = (∑ j : Fin (2 * R + 1),
          (128 * (16 * |((z j).2 : ℝ)| + 18) +
           1920 * (18 + 2 * |((z j).2 : ℝ)| + N * |((z j).2 : ℝ)| / (U * V)) +
           15 * (walkBoundaryBudget (gd j) : ℝ))) * (M : ℝ) ^ 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => by ring)

/-!
## Section 2: Unlisted Prime Damping `H_p(ℓ_p)` and Exact Bonferroni Expansion
-/

/-- Concrete mod-`p` line-incidence predicate `ℓ_p(u, c') = [z]_p`:
`(u : ZMod p) * z₁ + (c' : ZMod p) * z₂ = 0`. -/
def hitsLine (p u : ℕ) (c' : ℤ) (z : ℤ × ℤ) : Prop :=
  (u : ZMod p) * (z.1 : ZMod p) + (c' : ZMod p) * (z.2 : ZMod p) = 0

/-- Concrete unlisted prime damping weight `H_p(ℓ_p(u, c'))` from `paper/main.tex` line 770:
`H_p(u, c') = 1 - ρ^{∑_{j=0}^{2R} c_j · 1_{ℓ_p(u, c') = [z_j]_p}}`. -/
def walkH {R : ℕ} (z : Fin (2 * R + 1) → ℤ × ℤ) (c : Fin (2 * R + 1) → ℝ)
    (ρ : ℝ) (p u : ℕ) (c' : ℤ) : ℝ := by
  classical
  exact 1 - ρ ^ (∑ j : Fin (2 * R + 1), if hitsLine p u c' (z j) then c j else 0)

/-- Evaluation of `walkH` at a root pair `uv = (u, v)` using its determinant-`H` completion `detH_c`. -/
def walkHAt {R : ℕ} (z : Fin (2 * R + 1) → ℤ × ℤ) (c : Fin (2 * R + 1) → ℝ)
    (ρ : ℝ) (H : ℤ) (p : ℕ) (uv : ℕ × ℕ) : ℝ := by
  classical
  exact if h : 1 ≤ uv.1 ∧ Nat.Coprime uv.1 uv.2 then
    walkH z c ρ p uv.1 (detH_c H h.1 h.2)
  else 0

/-- Canonical minimal-index representatives of the distinct mod-`p` projective lines among
the `2R + 1` walk vertices `z 0, ..., z (2R)`. -/
def walkReps {R : ℕ} (z : Fin (2 * R + 1) → ℤ × ℤ) (p : ℕ) : Finset (Fin (2 * R + 1)) := by
  classical
  exact (Finset.univ : Finset (Fin (2 * R + 1))).filter
    (fun r => ∀ j : Fin (2 * R + 1), j < r → ¬ ((p : ℤ) ∣ det2 (z j) (z r)))

/-- Exact constant value of `H_p` on the mod-`p` projective line `[z_r]_p`:
`w_H(p, r) = 1 - ρ^{∑_{j : [z_j]_p = [z_r]_p} c_j}`. -/
def walkRepWeight {R : ℕ} (z : Fin (2 * R + 1) → ℤ × ℤ) (c : Fin (2 * R + 1) → ℝ)
    (ρ : ℝ) (p : ℕ) (r : Fin (2 * R + 1)) : ℝ := by
  classical
  exact 1 - ρ ^ (∑ j : Fin (2 * R + 1), if (p : ℤ) ∣ det2 (z r) (z j) then c j else 0)

/-- Exact uniform expectation `𝔼[H_p]` over `ℓ_p ∈ ℙ¹(𝔽_p)` (`|ℙ¹(𝔽_p)| = p + 1`). -/
def walkExpH {R : ℕ} (z : Fin (2 * R + 1) → ℤ × ℤ) (c : Fin (2 * R + 1) → ℝ)
    (ρ : ℝ) (p : ℕ) : ℝ :=
  (∑ r ∈ walkReps z p, walkRepWeight z c ρ p r) / ((p : ℝ) + 1)

/-- Elementary `ZMod p` linear-algebra lemma: if `p` is prime, `(u, c') ≠ (0, 0) mod p`,
and `z, z'` are nonzero mod `p`, then `hitsLine p u c' z` implies
`(hitsLine p u c' z' ↔ (p : ℤ) ∣ det2 z z')`. -/
lemma hitsLine_iff_dvd_det2 {p u : ℕ} {c' : ℤ} {z z' : ℤ × ℤ}
    (hp : Nat.Prime p)
    (huc : (u : ZMod p) ≠ 0 ∨ (c' : ZMod p) ≠ 0)
    (hz : (z.1 : ZMod p) ≠ 0 ∨ (z.2 : ZMod p) ≠ 0)
    (hhit : hitsLine p u c' z) :
    hitsLine p u c' z' ↔ (p : ℤ) ∣ det2 z z' := by
  letI : Fact p.Prime := ⟨hp⟩
  have hdet_iff : (p : ℤ) ∣ det2 z z' ↔
      (z.1 : ZMod p) * (z'.2 : ZMod p) - (z.2 : ZMod p) * (z'.1 : ZMod p) = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold det2; push_cast; rfl
  rw [hdet_iff]
  unfold hitsLine at hhit ⊢
  constructor
  · intro hhit'
    -- Cross-multiply `u z₁ + c' z₂ = 0` and `u z'₁ + c' z'₂ = 0`.
    rcases huc with hu0 | hc0
    · have hmul : (u : ZMod p) * ((z.1 : ZMod p) * (z'.2 : ZMod p) - (z.2 : ZMod p) * (z'.1 : ZMod p)) = 0 := by
        calc
          (u : ZMod p) * ((z.1 : ZMod p) * (z'.2 : ZMod p) - (z.2 : ZMod p) * (z'.1 : ZMod p))
              = ((u : ZMod p) * (z.1 : ZMod p) + (c' : ZMod p) * (z.2 : ZMod p)) * (z'.2 : ZMod p) -
                ((u : ZMod p) * (z'.1 : ZMod p) + (c' : ZMod p) * (z'.2 : ZMod p)) * (z.2 : ZMod p) := by ring
          _ = 0 := by rw [hhit, hhit']; ring
      exact (mul_eq_zero.mp hmul).resolve_left hu0
    · have hmul : (c' : ZMod p) * ((z.1 : ZMod p) * (z'.2 : ZMod p) - (z.2 : ZMod p) * (z'.1 : ZMod p)) = 0 := by
        calc
          (c' : ZMod p) * ((z.1 : ZMod p) * (z'.2 : ZMod p) - (z.2 : ZMod p) * (z'.1 : ZMod p))
              = ((u : ZMod p) * (z'.1 : ZMod p) + (c' : ZMod p) * (z'.2 : ZMod p)) * (z.1 : ZMod p) -
                ((u : ZMod p) * (z.1 : ZMod p) + (c' : ZMod p) * (z.2 : ZMod p)) * (z'.1 : ZMod p) := by ring
          _ = 0 := by rw [hhit, hhit']; ring
      exact (mul_eq_zero.mp hmul).resolve_left hc0
  · intro hdet0
    rcases hz with hz1 | hz2
    · have hmul : (z.1 : ZMod p) * ((u : ZMod p) * (z'.1 : ZMod p) + (c' : ZMod p) * (z'.2 : ZMod p)) = 0 := by
        calc
          (z.1 : ZMod p) * ((u : ZMod p) * (z'.1 : ZMod p) + (c' : ZMod p) * (z'.2 : ZMod p))
              = ((u : ZMod p) * (z.1 : ZMod p) + (c' : ZMod p) * (z.2 : ZMod p)) * (z'.1 : ZMod p) +
                (c' : ZMod p) * ((z.1 : ZMod p) * (z'.2 : ZMod p) - (z.2 : ZMod p) * (z'.1 : ZMod p)) := by ring
          _ = 0 := by rw [hhit, hdet0]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hz1
    · have hmul : (z.2 : ZMod p) * ((u : ZMod p) * (z'.1 : ZMod p) + (c' : ZMod p) * (z'.2 : ZMod p)) = 0 := by
        calc
          (z.2 : ZMod p) * ((u : ZMod p) * (z'.1 : ZMod p) + (c' : ZMod p) * (z'.2 : ZMod p))
              = ((u : ZMod p) * (z.1 : ZMod p) + (c' : ZMod p) * (z.2 : ZMod p)) * (z'.2 : ZMod p) -
                (u : ZMod p) * ((z.1 : ZMod p) * (z'.2 : ZMod p) - (z.2 : ZMod p) * (z'.1 : ZMod p)) := by ring
          _ = 0 := by rw [hhit, hdet0]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hz2

/-- Primitive integer vectors are nonzero modulo every prime `p`. -/
lemma primitive_nonzero_mod_prime {p : ℕ} (hp : Nat.Prime p) {z : ℤ × ℤ}
    (hprim : Int.gcd z.1 z.2 = 1) :
    (z.1 : ZMod p) ≠ 0 ∨ (z.2 : ZMod p) ≠ 0 := by
  by_contra h
  push Not at h
  have hd1 : (p : ℤ) ∣ z.1 := (ZMod.intCast_zmod_eq_zero_iff_dvd z.1 p).mp h.1
  have hd2 : (p : ℤ) ∣ z.2 := (ZMod.intCast_zmod_eq_zero_iff_dvd z.2 p).mp h.2
  have hdg : p ∣ Int.gcd z.1 z.2 :=
    Nat.dvd_gcd (Int.natCast_dvd.mp hd1) (Int.natCast_dvd.mp hd2)
  rw [hprim] at hdg
  exact hp.not_dvd_one hdg

/-- First row `(u, detH_c H hu hcop)` of the determinant-`H` completion is nonzero modulo every
prime `p` coprime to `H.natAbs`. -/
lemma completion_first_row_nonzero_mod_prime {H : ℤ} {p u v : ℕ}
    (hp : Nat.Prime p) (hpH : Nat.Coprime p H.natAbs) (hu : 1 ≤ u) (hcop : Nat.Coprime u v) :
    (u : ZMod p) ≠ 0 ∨ (detH_c H hu hcop : ZMod p) ≠ 0 := by
  by_contra h
  push Not at h
  have hdet := congrArg (fun x : ℤ => (x : ZMod p)) (detHCompletion_spec H hu hcop).2.2.2.1
  have hH0 : (H : ZMod p) = 0 := by simpa [h.1, h.2] using hdet.symm
  have hd : p ∣ H.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd H p).mp hH0)
  exact (hp.coprime_iff_not_dvd.mp hpH) hd

open Classical in
/-- **Exact Disjoint-Line Decomposition of `H_p(ℓ_p)` (`paper/main.tex` line 770):**
For any prime `p ∤ H`, primitive vertices `z_j`, `c_j ≥ 0`, and `0 < ρ ≤ 1`:
1. `0 ≤ walkRepWeight z c ρ p r ≤ 1` for every representative `r`,
2. `walkH z c ρ p u (detH_c H hu hcop) = ∑ r ∈ walkReps z p, if hitsLine p u (detH_c H hu hcop) (z r) then walkRepWeight z c ρ p r else 0`,
3. `0 ≤ walkH z c ρ p u (detH_c H hu hcop) ≤ 1`,
4. `0 ≤ walkExpH z c ρ p ≤ (2 * R + 1 : ℝ) / ((p : ℝ) + 1)` and `walkExpH z c ρ p ≤ 1`. -/
theorem walkH_eq_sum_reps {R : ℕ} (z : Fin (2 * R + 1) → ℤ × ℤ) (c : Fin (2 * R + 1) → ℝ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hc_nn : ∀ j, 0 ≤ c j)
    (hz_prim : ∀ j, Int.gcd (z j).1 (z j).2 = 1)
    {H : ℤ} {p : ℕ} (hp : Nat.Prime p) (hpH : Nat.Coprime p H.natAbs) :
    (∀ r, 0 ≤ walkRepWeight z c ρ p r ∧ walkRepWeight z c ρ p r ≤ 1) ∧
    (∀ {u v : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u v),
      walkH z c ρ p u (detH_c H hu hcop) =
        ∑ r ∈ walkReps z p,
          if hitsLine p u (detH_c H hu hcop) (z r) then walkRepWeight z c ρ p r else 0) ∧
    (∀ {u v : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u v),
      0 ≤ walkH z c ρ p u (detH_c H hu hcop) ∧ walkH z c ρ p u (detH_c H hu hcop) ≤ 1) ∧
    (0 ≤ walkExpH z c ρ p ∧ walkExpH z c ρ p ≤ (2 * R + 1 : ℝ) / ((p : ℝ) + 1)) := by
  classical
  have hwt_bd : ∀ r, 0 ≤ walkRepWeight z c ρ p r ∧ walkRepWeight z c ρ p r ≤ 1 := by
    intro r
    unfold walkRepWeight
    have hexp_nn : 0 ≤ ∑ j : Fin (2 * R + 1), if (p : ℤ) ∣ det2 (z r) (z j) then c j else 0 :=
      Finset.sum_nonneg (fun j _ => by split_ifs; exact hc_nn j; exact le_rfl)
    have hrpow_pos : 0 ≤ ρ ^ (∑ j : Fin (2 * R + 1), if (p : ℤ) ∣ det2 (z r) (z j) then c j else 0) :=
      Real.rpow_nonneg (le_of_lt hρ0) _
    have hrpow_le1 : ρ ^ (∑ j : Fin (2 * R + 1), if (p : ℤ) ∣ det2 (z r) (z j) then c j else 0) ≤ 1 :=
      Real.rpow_le_one (le_of_lt hρ0) hρ1 hexp_nn
    exact ⟨by linarith, by linarith⟩
  have hsum_eq : ∀ {u v : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u v),
      walkH z c ρ p u (detH_c H hu hcop) =
        ∑ r ∈ walkReps z p,
          if hitsLine p u (detH_c H hu hcop) (z r) then walkRepWeight z c ρ p r else 0 := by
    intro u v hu hcop
    set c' := detH_c H hu hcop
    have huc := completion_first_row_nonzero_mod_prime hp hpH hu hcop
    by_cases hex : ∃ j : Fin (2 * R + 1), hitsLine p u c' (z j)
    · -- Pick the least index `r₀` with `hitsLine p u c' (z r₀)`!
      let S_hit : Finset (Fin (2 * R + 1)) := Finset.univ.filter (fun j => hitsLine p u c' (z j))
      have hSne : S_hit.Nonempty := by
        rcases hex with ⟨j, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      let r₀ : Fin (2 * R + 1) := S_hit.min' hSne
      have hr₀_hit : hitsLine p u c' (z r₀) := (Finset.mem_filter.mp (Finset.min'_mem S_hit hSne)).2
      have hr₀_min : ∀ j : Fin (2 * R + 1), hitsLine p u c' (z j) → r₀ ≤ j := fun j hj =>
        Finset.min'_le S_hit j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
      have hr₀_rep : r₀ ∈ walkReps z p := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hjlt hdvd => ?_⟩
        have hdvd' : (p : ℤ) ∣ det2 (z r₀) (z j) := by
          have : det2 (z r₀) (z j) = -det2 (z j) (z r₀) := by unfold det2; ring
          rw [this]; exact dvd_neg.mpr hdvd
        have hj_hit : hitsLine p u c' (z j) :=
          (hitsLine_iff_dvd_det2 hp huc (primitive_nonzero_mod_prime hp (hz_prim r₀)) hr₀_hit).mpr hdvd'
        exact not_le_of_gt hjlt (hr₀_min j hj_hit)
      -- Every other `r ∈ walkReps z p` has `¬ hitsLine p u c' (z r)`!
      have huniq : ∀ r ∈ walkReps z p, r ≠ r₀ → ¬ hitsLine p u c' (z r) := by
        intro r hr hne hrhit
        have hlt : r₀ < r := lt_of_le_of_ne (hr₀_min r hrhit) hne.symm
        have hdvd : (p : ℤ) ∣ det2 (z r₀) (z r) :=
          (hitsLine_iff_dvd_det2 hp huc (primitive_nonzero_mod_prime hp (hz_prim r₀)) hr₀_hit).mp hrhit
        exact (Finset.mem_filter.mp hr).2 r₀ hlt hdvd
      rw [Finset.sum_eq_single r₀ (fun r hr hne => if_neg (huniq r hr hne))
        (fun h => absurd hr₀_rep h), if_pos hr₀_hit]
      unfold walkH walkRepWeight
      congr 2
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hiff := hitsLine_iff_dvd_det2 hp huc (primitive_nonzero_mod_prime hp (hz_prim r₀)) hr₀_hit (z' := z j)
      by_cases h : hitsLine p u c' (z j)
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (mt hiff.mpr h)]
    · -- No vertex hits `ℓ_p`: both sides are `0`!
      push Not at hex
      have hlhs : walkH z c ρ p u c' = 0 := by
        unfold walkH
        have h0 : (∑ j : Fin (2 * R + 1), if hitsLine p u c' (z j) then c j else 0) = 0 :=
          Finset.sum_eq_zero (fun j _ => if_neg (hex j))
        rw [h0, Real.rpow_zero, sub_self]
      have hrhs : (∑ r ∈ walkReps z p, if hitsLine p u c' (z r) then walkRepWeight z c ρ p r else 0) = 0 :=
        Finset.sum_eq_zero (fun r _ => if_neg (hex r))
      rw [hlhs, hrhs]
  have hH_bd : ∀ {u v : ℕ} (hu : 1 ≤ u) (hcop : Nat.Coprime u v),
      0 ≤ walkH z c ρ p u (detH_c H hu hcop) ∧ walkH z c ρ p u (detH_c H hu hcop) ≤ 1 := by
    intro u v hu hcop
    unfold walkH
    have hexp_nn : 0 ≤ ∑ j : Fin (2 * R + 1), if hitsLine p u (detH_c H hu hcop) (z j) then c j else 0 :=
      Finset.sum_nonneg (fun j _ => by split_ifs; exact hc_nn j; exact le_rfl)
    have h1 := Real.rpow_nonneg (le_of_lt hρ0)
      (∑ j : Fin (2 * R + 1), if hitsLine p u (detH_c H hu hcop) (z j) then c j else 0)
    have h2 := Real.rpow_le_one (le_of_lt hρ0) hρ1 hexp_nn
    exact ⟨by linarith, by linarith⟩
  have hexp_bd : 0 ≤ walkExpH z c ρ p ∧ walkExpH z c ρ p ≤ (2 * R + 1 : ℝ) / ((p : ℝ) + 1) := by
    unfold walkExpH
    have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    constructor
    · exact div_nonneg (Finset.sum_nonneg (fun r _ => (hwt_bd r).1)) (le_of_lt hp1)
    · apply div_le_div_of_nonneg_right _ (le_of_lt hp1)
      calc
        ∑ r ∈ walkReps z p, walkRepWeight z c ρ p r
            ≤ ∑ _r ∈ walkReps z p, (1 : ℝ) := Finset.sum_le_sum (fun r _ => (hwt_bd r).2)
        _ = ((walkReps z p).card : ℝ) := by simp
        _ ≤ ((Finset.univ : Finset (Fin (2 * R + 1))).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (2 * R + 1 : ℝ) := by simp [Fintype.card_fin]
  exact ⟨hwt_bd, hsum_eq, hH_bd, hexp_bd⟩

/-- Arithmetic helper: multiplying a squarefree modulus `S₀` by a finite set `Q` of distinct
primes disjoint from `S₀.primeFactors` preserves squarefreeness, coprimality to `H`, and splits
`primeFactors` and `∏ (p + 1)` multiplicatively. -/
lemma squarefree_mul_prod_primes {S₀ : ℕ} {Q : Finset ℕ} {H : ℤ}
    (hS₀ : Squarefree S₀) (hQ_prime : ∀ q ∈ Q, Nat.Prime q)
    (hdisj : Disjoint Q S₀.primeFactors)
    (hS₀H : Nat.Coprime S₀ H.natAbs) (hQH : ∀ q ∈ Q, Nat.Coprime q H.natAbs) :
    let P_Q := ∏ q ∈ Q, q
    Squarefree (S₀ * P_Q) ∧
    NeZero (S₀ * P_Q) ∧
    Nat.Coprime (S₀ * P_Q) H.natAbs ∧
    (S₀ * P_Q).primeFactors = S₀.primeFactors ∪ Q ∧
    ∏ p ∈ (S₀ * P_Q).primeFactors, ((p : ℝ) + 1) =
      (∏ p ∈ S₀.primeFactors, ((p : ℝ) + 1)) * ∏ q ∈ Q, ((q : ℝ) + 1) := by
  classical
  intro P_Q
  -- Prove `Squarefree P_Q`, `P_Q.primeFactors = Q`, and `Nat.Coprime S₀ P_Q` by induction on `Q`.
  have hQ_props : ∀ (T : Finset ℕ), (∀ q ∈ T, Nat.Prime q) →
      Squarefree (∏ q ∈ T, q) ∧ (∏ q ∈ T, q).primeFactors = T := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _; simp
    | @insert q T hqT ih =>
      intro hpr
      have hq : Nat.Prime q := hpr q (Finset.mem_insert_self q T)
      have hT : ∀ r ∈ T, Nat.Prime r := fun r hr => hpr r (Finset.mem_insert_of_mem hr)
      obtain ⟨hT_sq, hT_pf⟩ := ih hT
      have hcop : Nat.Coprime q (∏ r ∈ T, r) := by
        refine Nat.Coprime.prod_right (fun r hr => ?_)
        have hr_ne : q ≠ r := fun heq => hqT (heq ▸ hr)
        exact (Nat.coprime_primes hq (hT r hr)).mpr hr_ne
      rw [Finset.prod_insert hqT]
      refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hq.squarefree, hT_sq⟩, ?_⟩
      rw [Nat.primeFactors_mul hq.ne_zero hT_sq.ne_zero, hq.primeFactors, hT_pf, Finset.singleton_union]
  obtain ⟨hPQ_sq, hPQ_pf⟩ := hQ_props Q hQ_prime
  have hcop_S₀_PQ : Nat.Coprime S₀ P_Q := by
    refine Nat.Coprime.prod_right (fun q hq => ?_)
    have hq_pr := hQ_prime q hq
    refine (hq_pr.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    have hmem : q ∈ S₀.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hdvd, hS₀.ne_zero⟩
    exact Finset.disjoint_left.mp hdisj hq hmem
  have hsq_all : Squarefree (S₀ * P_Q) := (Nat.squarefree_mul hcop_S₀_PQ).mpr ⟨hS₀, hPQ_sq⟩
  have hnz_all : NeZero (S₀ * P_Q) := ⟨hsq_all.ne_zero⟩
  have hcop_H : Nat.Coprime (S₀ * P_Q) H.natAbs :=
    hS₀H.mul_left (Nat.Coprime.prod_left (fun q hq => hQH q hq))
  have hpf_eq : (S₀ * P_Q).primeFactors = S₀.primeFactors ∪ Q := by
    rw [Nat.primeFactors_mul hS₀.ne_zero hPQ_sq.ne_zero, hPQ_pf]
  have hprod_eq : ∏ p ∈ (S₀ * P_Q).primeFactors, ((p : ℝ) + 1) =
      (∏ p ∈ S₀.primeFactors, ((p : ℝ) + 1)) * ∏ q ∈ Q, ((q : ℝ) + 1) := by
    rw [hpf_eq, Finset.prod_union hdisj.symm]
  exact ⟨hsq_all, hnz_all, hcop_H, hpf_eq, hprod_eq⟩

/-- **Exact Subset-Product Corollary 3.2 Equidistribution (`walk_subset_prod_cor32`):**
For a fixed walk `z`, listed modulus `S₀` with lines `line₀`, geometric region `G`, and any
subset `Q ⊆ U` of unlisted primes disjoint from `S₀.primeFactors` and coprime to `H`,
expanding `∏_{q ∈ Q} H_q(P)` into `cor32RegionRoots` at modulus `S_Q = S₀ * ∏_{q ∈ Q} q`
directly invokes `Proposition45OneEdge.cube_tiling_cor32_root_to_integral` and separates the
boundary volume error from the arithmetic discrepancy error! -/
theorem walk_subset_prod_cor32 (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R S₀ M : ℕ} [NeZero S₀] {U V ρ : ℝ} {H : ℤ}
        (z : Fin (2 * R + 1) → ℤ × ℤ) (c : Fin (2 * R + 1) → ℝ)
        (line₀ : ℕ → ℤ × ℤ) (G : ℝ × ℝ × ℝ → Prop) (Q : Finset ℕ),
        2 ≤ U → 2 ≤ V → 1 ≤ M → H ≠ 0 → (H.natAbs : ℝ) ≤ C_H * U * V →
        0 < ρ → ρ ≤ 1 → (∀ j, 0 ≤ c j) → (∀ j, Int.gcd (z j).1 (z j).2 = 1) →
        Squarefree S₀ → Nat.Coprime S₀ H.natAbs →
        (∀ p ∈ S₀.primeFactors, ((line₀ p).1 : ZMod p) ≠ 0 ∨ ((line₀ p).2 : ZMod p) ≠ 0) →
        (∀ q ∈ Q, Nat.Prime q) → Disjoint Q S₀.primeFactors →
        (∀ q ∈ Q, Nat.Coprime q H.natAbs) →
        MeasurableSet {p : ℝ × ℝ × ℝ | G p} →
        |((∑ uv ∈ cor32RegionRoots U V H S₀ line₀ G,
            ∏ q ∈ Q, walkHAt z c ρ H q uv) / (U * V)) -
          ((μ3 (box3 ∩ {p | G p})).toReal /
            ((Real.pi ^ 2 / 6) * ∏ p ∈ S₀.primeFactors, ((p : ℝ) + 1))) *
            (∏ q ∈ Q, walkExpH z c ρ q)| ≤
        ((boundaryCubes M G).card : ℝ) /
          ((M : ℝ) ^ 3 * ((Real.pi ^ 2 / 6) * ∏ p ∈ S₀.primeFactors, ((p : ℝ) + 1))) *
          (∏ q ∈ Q, walkExpH z c ρ q) +
        15 * (M : ℝ) ^ 3 * C * ((2 * R + 1 : ℝ) ^ Q.card) *
          ((S₀ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4 *
          (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) := by
  classical
  obtain ⟨C, hC_pos, htiling⟩ := cube_tiling_cor32_root_to_integral C_H hCH
  refine ⟨C, hC_pos, ?_⟩
  intro R S₀ M _ U V ρ H z c line₀ G Q hU2 hV2 hM1 hH_ne hH_bd hρ0 hρ1 hc_nn hz_prim
    hS₀_sq hS₀H hline₀_nz hQ_pr hdisj hQH hG_meas
  have hU_pos : 0 < U := by linarith
  have hV_pos : 0 < V := by linarith
  have hUV_pos : 0 < U * V := mul_pos hU_pos hV_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hmin_nn : 0 ≤ min U V := le_min (le_of_lt hU_pos) (le_of_lt hV_pos)
  set P_Q : ℕ := ∏ q ∈ Q, q
  set S_Q : ℕ := S₀ * P_Q
  obtain ⟨hSQ_sq, hSQ_nz, hSQH, hSQ_pf, hSQ_prod⟩ :=
    squarefree_mul_prod_primes hS₀_sq hQ_pr hdisj hS₀H hQH
  haveI : NeZero S_Q := hSQ_nz
  -- Choice functions `τ : Q → Fin (2 * R + 1)` picking one representative `τ q ∈ walkReps z q.1` per `q ∈ Q`.
  let Choices : Finset (∀ q : Q, Fin (2 * R + 1)) := Fintype.piFinset (fun q : Q => walkReps z q.1)
  let wt (τ : ∀ q : Q, Fin (2 * R + 1)) : ℝ := ∏ q : Q, walkRepWeight z c ρ q.1 (τ q)
  let lineQ (τ : ∀ q : Q, Fin (2 * R + 1)) (p : ℕ) : ℤ × ℤ :=
    if hp : p ∈ Q then z (τ ⟨p, hp⟩) else line₀ p
  -- Weight bounds `0 ≤ wt τ ≤ 1`.
  have hwt_bd : ∀ τ ∈ Choices, 0 ≤ wt τ ∧ wt τ ≤ 1 := by
    intro τ _
    constructor
    · exact Finset.prod_nonneg (fun q _ =>
        (walkH_eq_sum_reps z c hρ0 hρ1 hc_nn hz_prim (hQ_pr q.1 q.2) (hQH q.1 q.2)).1 (τ q) |>.1)
    · exact Finset.prod_le_one
        (fun q _ => (walkH_eq_sum_reps z c hρ0 hρ1 hc_nn hz_prim (hQ_pr q.1 q.2) (hQH q.1 q.2)).1 (τ q) |>.1)
        (fun q _ => (walkH_eq_sum_reps z c hρ0 hρ1 hc_nn hz_prim (hQ_pr q.1 q.2) (hQH q.1 q.2)).1 (τ q) |>.2)
  -- Exact sum of `wt τ` divided by `∏ (q + 1)` equals `∏ walkExpH`!
  have hsum_wt : (∑ τ ∈ Choices, wt τ) / (∏ q ∈ Q, ((q : ℝ) + 1)) = ∏ q ∈ Q, walkExpH z c ρ q := by
    have hprod_sum' : ∑ τ ∈ Choices, wt τ = ∏ q ∈ Q, ∑ r ∈ walkReps z q, walkRepWeight z c ρ q r := by
      dsimp only [Choices, wt]
      rw [← Finset.prod_attach Q (fun q => ∑ r ∈ walkReps z q, walkRepWeight z c ρ q r)]
      exact (Finset.prod_univ_sum (t := fun q : Q => walkReps z q.1)
        (f := fun q r => walkRepWeight z c ρ q.1 r)).symm
    rw [hprod_sum', ← Finset.prod_div_distrib]
    rfl
  -- Exact root-level expansion: `∑_{uv ∈ R(S₀)} ∏_{q ∈ Q} H_q(uv) = ∑_{τ ∈ Choices} wt τ * #(R(S_Q, lineQ τ))`.
  have hroot_exp :
      (∑ uv ∈ cor32RegionRoots U V H S₀ line₀ G, ∏ q ∈ Q, walkHAt z c ρ H q uv) =
      ∑ τ ∈ Choices, wt τ * ((cor32RegionRoots U V H S_Q (lineQ τ) G).card : ℝ) := by
    have hpt : ∀ uv ∈ cor32RegionRoots U V H S₀ line₀ G,
        (∏ q ∈ Q, walkHAt z c ρ H q uv) =
          ∑ τ ∈ Choices, wt τ * (if uv ∈ cor32RegionRoots U V H S_Q (lineQ τ) G then (1 : ℝ) else 0) := by
      intro uv huv
      rcases Finset.mem_filter.mp huv with ⟨hR₀, hu, hcop, hG⟩
      have hfactor : ∀ q : Q,
          walkHAt z c ρ H q.1 uv =
            ∑ r ∈ walkReps z q.1,
              walkRepWeight z c ρ q.1 r *
                (if hitsLine q.1 uv.1 (detH_c H hu hcop) (z r) then (1 : ℝ) else 0) := by
        intro q
        dsimp only [walkHAt]
        rw [dif_pos ⟨hu, hcop⟩,
          (walkH_eq_sum_reps z c hρ0 hρ1 hc_nn hz_prim (hQ_pr q.1 q.2) (hQH q.1 q.2)).2.1 hu hcop]
        refine Finset.sum_congr rfl (fun r _ => by split_ifs <;> ring)
      calc
        (∏ q ∈ Q, walkHAt z c ρ H q uv)
            = ∏ q : Q, walkHAt z c ρ H q.1 uv := (Finset.prod_attach Q (fun q => walkHAt z c ρ H q uv)).symm
        _ = ∏ q : Q, ∑ r ∈ walkReps z q.1,
              walkRepWeight z c ρ q.1 r *
                (if hitsLine q.1 uv.1 (detH_c H hu hcop) (z r) then (1 : ℝ) else 0) :=
              Finset.prod_congr rfl (fun q _ => hfactor q)
        _ = ∑ τ ∈ Choices, ∏ q : Q,
              (walkRepWeight z c ρ q.1 (τ q) *
                (if hitsLine q.1 uv.1 (detH_c H hu hcop) (z (τ q)) then (1 : ℝ) else 0)) := by
              dsimp only [Choices]
              exact Finset.prod_univ_sum (t := fun q : Q => walkReps z q.1)
                (f := fun q r => walkRepWeight z c ρ q.1 r *
                  (if hitsLine q.1 uv.1 (detH_c H hu hcop) (z r) then (1 : ℝ) else 0))
        _ = ∑ τ ∈ Choices, wt τ *
              (if uv ∈ cor32RegionRoots U V H S_Q (lineQ τ) G then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl (fun τ _ => ?_)
              rw [Finset.prod_mul_distrib]
              dsimp only [wt]
              congr 1
              -- Compare `∏ q : Q, (if hitsLine ... then 1 else 0)` with `if uv ∈ cor32RegionRoots ... S_Q ...`.
              have hmem_iff : uv ∈ cor32RegionRoots U V H S_Q (lineQ τ) G ↔
                  ∀ q : Q, hitsLine q.1 uv.1 (detH_c H hu hcop) (z (τ q)) := by
                rcases Finset.mem_filter.mp hR₀ with ⟨hprod, h1, h2, hu', hcop', h3, hlines₀⟩
                constructor
                · intro hmem q
                  rcases Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1 with ⟨_, _, _, huQ, hcopQ, _, hlinesQ⟩
                  have hqp : q.1 ∈ S_Q.primeFactors := by
                    rw [hSQ_pf]; exact Finset.mem_union_right _ q.2
                  have hln := hlinesQ q.1 hqp
                  dsimp only [lineQ] at hln
                  rw [dif_pos q.2] at hln
                  exact hln
                · intro hall
                  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hprod, h1, h2, hu, hcop, h3, ?_⟩, hu, hcop, hG⟩
                  intro p hp
                  rw [hSQ_pf, Finset.mem_union] at hp
                  rcases hp with hp0 | hpQ
                  · have hnotQ : p ∉ Q := fun hq => Finset.disjoint_left.mp hdisj hq hp0
                    dsimp only [lineQ]; rw [dif_neg hnotQ]
                    exact hlines₀ p hp0
                  · dsimp only [lineQ]; rw [dif_pos hpQ]
                    exact hall ⟨p, hpQ⟩
              by_cases hall : ∀ q : Q, hitsLine q.1 uv.1 (detH_c H hu hcop) (z (τ q))
              · rw [if_pos (hmem_iff.mpr hall)]
                exact Finset.prod_eq_one (fun q _ => if_pos (hall q))
              · rw [if_neg (mt hmem_iff.mp hall)]
                push Not at hall
                rcases hall with ⟨q₀, hq₀⟩
                exact Finset.prod_eq_zero (Finset.mem_univ q₀) (if_neg hq₀)
    calc
      ∑ uv ∈ cor32RegionRoots U V H S₀ line₀ G, ∏ q ∈ Q, walkHAt z c ρ H q uv
          = ∑ uv ∈ cor32RegionRoots U V H S₀ line₀ G,
              ∑ τ ∈ Choices, wt τ * (if uv ∈ cor32RegionRoots U V H S_Q (lineQ τ) G then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl hpt
      _ = ∑ τ ∈ Choices, ∑ uv ∈ cor32RegionRoots U V H S₀ line₀ G,
              wt τ * (if uv ∈ cor32RegionRoots U V H S_Q (lineQ τ) G then (1 : ℝ) else 0) :=
            Finset.sum_comm
      _ = ∑ τ ∈ Choices, wt τ * ((cor32RegionRoots U V H S_Q (lineQ τ) G).card : ℝ) := by
            refine Finset.sum_congr rfl (fun τ _ => ?_)
            rw [← Finset.mul_sum]
            congr 1
            have hsub_R : cor32RegionRoots U V H S_Q (lineQ τ) G ⊆ cor32RegionRoots U V H S₀ line₀ G := by
              intro uv huv
              rcases Finset.mem_filter.mp huv with ⟨hRQ, hu, hcop, hG⟩
              rcases Finset.mem_filter.mp hRQ with ⟨hprod, h1, h2, hu', hcop', h3, hlinesQ⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hprod, h1, h2, hu, hcop, h3, ?_⟩, hu, hcop, hG⟩
              intro p hp0
              have hpQ : p ∈ S_Q.primeFactors := by rw [hSQ_pf]; exact Finset.mem_union_left _ hp0
              have hnotQ : p ∉ Q := fun hq => Finset.disjoint_left.mp hdisj hq hp0
              have hln := hlinesQ p hpQ
              dsimp only [lineQ] at hln; rw [dif_neg hnotQ] at hln
              exact hln
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_R,
              Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Apply `cube_tiling_cor32_root_to_integral` to every `τ ∈ Choices`!
  set D₀ : ℝ := (Real.pi ^ 2 / 6) * ∏ p ∈ S₀.primeFactors, ((p : ℝ) + 1)
  set D_Q : ℝ := (Real.pi ^ 2 / 6) * ∏ p ∈ S_Q.primeFactors, ((p : ℝ) + 1)
  have hDQ_eq : D_Q = D₀ * ∏ q ∈ Q, ((q : ℝ) + 1) := by
    dsimp only [D_Q, D₀]; rw [hSQ_prod]; ring
  have hper_τ : ∀ τ ∈ Choices,
      |((cor32RegionRoots U V H S_Q (lineQ τ) G).card : ℝ) / (U * V) -
          (μ3 (box3 ∩ {p | G p})).toReal / D_Q| ≤
        ((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D_Q) +
        15 * (M : ℝ) ^ 3 * C * (S_Q : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) := by
    intro τ _
    have hlineQ_nz : ∀ p ∈ S_Q.primeFactors, ((lineQ τ p).1 : ZMod p) ≠ 0 ∨ ((lineQ τ p).2 : ZMod p) ≠ 0 := by
      intro p hp
      rw [hSQ_pf, Finset.mem_union] at hp
      rcases hp with hp0 | hpQ
      · have hnotQ : p ∉ Q := fun hq => Finset.disjoint_left.mp hdisj hq hp0
        dsimp only [lineQ]; rw [dif_neg hnotQ]; exact hline₀_nz p hp0
      · dsimp only [lineQ]; rw [dif_pos hpQ]
        exact primitive_nonzero_mod_prime (hQ_pr p hpQ) (hz_prim (τ ⟨p, hpQ⟩))
    exact htiling G hU2 hV2 hM1 hH_ne hH_bd hSQ_sq hSQH hlineQ_nz hG_meas
  -- Bound `Choices.card ≤ (2 R + 1)^Q.card`.
  have hChoices_card : (Choices.card : ℝ) ≤ (2 * R + 1 : ℝ) ^ Q.card := by
    have hnat : Choices.card ≤ (2 * R + 1) ^ Q.card := by
      dsimp only [Choices]
      rw [Fintype.card_piFinset]
      calc
        ∏ q : Q, (walkReps z q.1).card
            ≤ ∏ _q : Q, (2 * R + 1) := by
              refine Finset.prod_le_prod' (fun q _ => ?_)
              calc
                (walkReps z q.1).card ≤ (Finset.univ : Finset (Fin (2 * R + 1))).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
                _ = 2 * R + 1 := by simp [Fintype.card_fin]
        _ = (2 * R + 1) ^ Q.card := by simp
    exact_mod_cast hnat
  -- Combine over `τ ∈ Choices`!
  have hmain_eq : ((μ3 (box3 ∩ {p | G p})).toReal / D₀) * (∏ q ∈ Q, walkExpH z c ρ q) =
      ∑ τ ∈ Choices, wt τ * ((μ3 (box3 ∩ {p | G p})).toReal / D_Q) := by
    rw [← Finset.sum_mul, ← hsum_wt, hDQ_eq]
    ring
  have hbdry_eq : ((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D₀) * (∏ q ∈ Q, walkExpH z c ρ q) =
      ∑ τ ∈ Choices, wt τ * (((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D_Q)) := by
    rw [← Finset.sum_mul, ← hsum_wt, hDQ_eq]
    ring
  have hdisc_nn' : 0 ≤ 15 * (M : ℝ) ^ 3 * C * (S_Q : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) := by
    have h1 : 0 ≤ 15 * (M : ℝ) ^ 3 * C * (S_Q : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) := by positivity
    exact mul_nonneg h1 (Real.rpow_nonneg hmin_nn _)
  rw [hroot_exp, Finset.sum_div, hmain_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ τ ∈ Choices, (wt τ * ((cor32RegionRoots U V H S_Q (lineQ τ) G).card : ℝ) / (U * V) -
        wt τ * ((μ3 (box3 ∩ {p | G p})).toReal / D_Q))|
        ≤ ∑ τ ∈ Choices, |wt τ * ((cor32RegionRoots U V H S_Q (lineQ τ) G).card : ℝ) / (U * V) -
            wt τ * ((μ3 (box3 ∩ {p | G p})).toReal / D_Q)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ τ ∈ Choices, wt τ * |((cor32RegionRoots U V H S_Q (lineQ τ) G).card : ℝ) / (U * V) -
            (μ3 (box3 ∩ {p | G p})).toReal / D_Q| := by
          refine Finset.sum_congr rfl (fun τ hτ => ?_)
          rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (hwt_bd τ hτ).1]
    _ ≤ ∑ τ ∈ Choices, wt τ * (((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D_Q) +
            15 * (M : ℝ) ^ 3 * C * (S_Q : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32)) :=
          Finset.sum_le_sum (fun τ hτ => mul_le_mul_of_nonneg_left (hper_τ τ hτ) (hwt_bd τ hτ).1)
    _ = (∑ τ ∈ Choices, wt τ * (((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D_Q))) +
        (∑ τ ∈ Choices, wt τ * (15 * (M : ℝ) ^ 3 * C * (S_Q : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32))) := by
          simp_rw [mul_add]; rw [Finset.sum_add_distrib]
    _ ≤ ((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D₀) * (∏ q ∈ Q, walkExpH z c ρ q) +
        15 * (M : ℝ) ^ 3 * C * ((2 * R + 1 : ℝ) ^ Q.card) * (S_Q : ℝ) ^ 4 *
          (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) := by
          rw [← hbdry_eq]
          refine add_le_add le_rfl ?_
          calc
            ∑ τ ∈ Choices, wt τ * (15 * (M : ℝ) ^ 3 * C * (S_Q : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32))
                ≤ ∑ _τ ∈ Choices, (15 * (M : ℝ) ^ 3 * C * (S_Q : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32)) := by
                  refine Finset.sum_le_sum (fun τ hτ => ?_)
                  exact mul_le_of_le_one_left hdisc_nn' (hwt_bd τ hτ).2
            _ = (Choices.card : ℝ) * (15 * (M : ℝ) ^ 3 * C * (S_Q : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((2 * R + 1 : ℝ) ^ Q.card) * (15 * (M : ℝ) ^ 3 * C * (S_Q : ℝ) ^ 4 * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32)) :=
                  mul_le_mul_of_nonneg_right hChoices_card hdisc_nn'
            _ = 15 * (M : ℝ) ^ 3 * C * ((2 * R + 1 : ℝ) ^ Q.card) * (S_Q : ℝ) ^ 4 *
                  (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) := by ring

/-- **Single-Walk `2R`-Step Root-to-Integral Theorem (`paper/main.tex` Steps 2–3, lines 766–791):**
For a single walk with listed modulus `S₀`, unlisted prime set `U_p`, truncation degree `B`,
and measurable region `G`, applies `bonferroni_prod_sub_partial_le` at degree `B` and
`walk_subset_prod_cor32` to all tuples `|Q| ≤ B`, yielding an explicit 3-term separated bound:
1. **Bonferroni tail** `2 · (∑_{p ∈ U_p} (2R+1)/(p+1))^B / B!` (times normalized region volume),
2. **Boundary volume** `|Q_∂(G)| / (M^3 D₀) · ∑_{k ≤ B} e_k(U_p, 𝔼[H_p])`,
3. **Arithmetic discrepancy** `15 M^3 C τ(|H|) min(U, V)^{-1/32} ∑_{k ≤ B} ∑_{|Q|=k} (2R+1)^k (S₀ ∏_{q ∈ Q} q)^4`. -/
theorem walk_root_to_integral_2R_single (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {R S₀ M B : ℕ} [NeZero S₀] {U V ρ : ℝ} {H : ℤ}
        (z : Fin (2 * R + 1) → ℤ × ℤ) (c : Fin (2 * R + 1) → ℝ)
        (line₀ : ℕ → ℤ × ℤ) (G : ℝ × ℝ × ℝ → Prop) (U_p : Finset ℕ),
        2 ≤ U → 2 ≤ V → 1 ≤ M → H ≠ 0 → (H.natAbs : ℝ) ≤ C_H * U * V →
        0 < ρ → ρ ≤ 1 → (∀ j, 0 ≤ c j) → (∀ j, Int.gcd (z j).1 (z j).2 = 1) →
        Squarefree S₀ → Nat.Coprime S₀ H.natAbs →
        (∀ p ∈ S₀.primeFactors, ((line₀ p).1 : ZMod p) ≠ 0 ∨ ((line₀ p).2 : ZMod p) ≠ 0) →
        (∀ q ∈ U_p, Nat.Prime q) → Disjoint U_p S₀.primeFactors →
        (∀ q ∈ U_p, Nat.Coprime q H.natAbs) →
        (∀ q ∈ U_p, walkExpH z c ρ q ≤ 1) →
        MeasurableSet {p : ℝ × ℝ × ℝ | G p} →
        let D₀ : ℝ := (Real.pi ^ 2 / 6) * ∏ p ∈ S₀.primeFactors, ((p : ℝ) + 1)
        |((∑ uv ∈ cor32RegionRoots U V H S₀ line₀ G,
            ∏ q ∈ U_p, (1 - walkHAt z c ρ H q uv)) / (U * V)) -
          ((μ3 (box3 ∩ {p | G p})).toReal / D₀) * (∏ q ∈ U_p, (1 - walkExpH z c ρ q))| ≤
        -- (1) Bonferroni tail:
        2 * (((μ3 (box3 ∩ {p | G p})).toReal / D₀) *
          ((∑ q ∈ U_p, ((2 * R + 1 : ℝ) / ((q : ℝ) + 1))) ^ B / (B.factorial : ℝ))) +
        -- (2) Boundary volume error:
        ((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D₀) *
          (∑ k ∈ Finset.range (B + 1), elemSymm U_p (walkExpH z c ρ) k) +
        -- (3) Arithmetic discrepancy error:
        15 * (M : ℝ) ^ 3 * C * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) *
          (∑ k ∈ Finset.range (B + 1), ∑ Q ∈ U_p.powersetCard k,
            ((2 * R + 1 : ℝ) ^ k) * ((S₀ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4) := by
  classical
  obtain ⟨C, hC_pos, hsub_cor32⟩ := walk_subset_prod_cor32 C_H hCH
  refine ⟨C, hC_pos, ?_⟩
  intro R S₀ M B _ U V ρ H z c line₀ G U_p hU2 hV2 hM1 hH_ne hH_bd hρ0 hρ1 hc_nn hz_prim
    hS₀_sq hS₀H hline₀_nz hU_pr hdisj hUH hExp1 hG_meas D₀
  have hU_pos : 0 < U := by linarith
  have hV_pos : 0 < V := by linarith
  have hUV_pos : 0 < U * V := mul_pos hU_pos hV_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hD₀_pos : 0 < D₀ := by
    dsimp only [D₀]
    refine mul_pos (by positivity) (Finset.prod_pos (fun p _ => by positivity))
  set R_reg := cor32RegionRoots U V H S₀ line₀ G
  set V_G : ℝ := (μ3 (box3 ∩ {p | G p})).toReal / D₀
  have hVG_nn : 0 ≤ V_G := div_nonneg ENNReal.toReal_nonneg (le_of_lt hD₀_pos)
  -- Per-root Bonferroni bound on `∏_{q ∈ U_p} (1 - H_q(uv))`:
  have hH_01 : ∀ uv ∈ R_reg, ∀ q ∈ U_p, 0 ≤ walkHAt z c ρ H q uv ∧ walkHAt z c ρ H q uv ≤ 1 := by
    intro uv huv q hq
    rcases Finset.mem_filter.mp huv with ⟨_, hu, hcop, _⟩
    dsimp only [walkHAt]; rw [dif_pos ⟨hu, hcop⟩]
    exact (walkH_eq_sum_reps z c hρ0 hρ1 hc_nn hz_prim (hU_pr q hq) (hUH q hq)).2.2.1 hu hcop
  have hExp_0 : ∀ q ∈ U_p, 0 ≤ walkExpH z c ρ q := fun q hq =>
    (walkH_eq_sum_reps z c hρ0 hρ1 hc_nn hz_prim (hU_pr q hq) (hUH q hq)).2.2.2.1
  have hExp_le : ∀ q ∈ U_p, walkExpH z c ρ q ≤ (2 * R + 1 : ℝ) / ((q : ℝ) + 1) := fun q hq =>
    (walkH_eq_sum_reps z c hρ0 hρ1 hc_nn hz_prim (hU_pr q hq) (hUH q hq)).2.2.2.2
  -- Triangle split via `bonferroniPartial` at degree `B` on both root sum and integral!
  set root_full : ℝ := (∑ uv ∈ R_reg, ∏ q ∈ U_p, (1 - walkHAt z c ρ H q uv)) / (U * V)
  set root_part : ℝ := (∑ uv ∈ R_reg, bonferroniPartial U_p (fun q => walkHAt z c ρ H q uv) B) / (U * V)
  set root_errB : ℝ := (∑ uv ∈ R_reg, elemSymm U_p (fun q => walkHAt z c ρ H q uv) B) / (U * V)
  set int_full : ℝ := V_G * (∏ q ∈ U_p, (1 - walkExpH z c ρ q))
  set int_part : ℝ := V_G * bonferroniPartial U_p (walkExpH z c ρ) B
  set int_errB : ℝ := V_G * elemSymm U_p (walkExpH z c ρ) B
  -- (A) `|root_full - root_part| ≤ root_errB`.
  have hA : |root_full - root_part| ≤ root_errB := by
    dsimp only [root_full, root_part, root_errB]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hUV_pos]
    apply div_le_div_of_nonneg_right _ (le_of_lt hUV_pos)
    calc
      |∑ uv ∈ R_reg, ((∏ q ∈ U_p, (1 - walkHAt z c ρ H q uv)) -
          bonferroniPartial U_p (fun q => walkHAt z c ρ H q uv) B)|
          ≤ ∑ uv ∈ R_reg, |(∏ q ∈ U_p, (1 - walkHAt z c ρ H q uv)) -
              bonferroniPartial U_p (fun q => walkHAt z c ρ H q uv) B| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ uv ∈ R_reg, elemSymm U_p (fun q => walkHAt z c ρ H q uv) B :=
            Finset.sum_le_sum (fun uv huv =>
              bonferroni_prod_sub_partial_le U_p (fun q => walkHAt z c ρ H q uv)
                (fun q hq => (hH_01 uv huv q hq).1) (fun q hq => (hH_01 uv huv q hq).2) B)
  -- (B) `|int_full - int_part| ≤ int_errB`.
  have hB : |int_full - int_part| ≤ int_errB := by
    dsimp only [int_full, int_part, int_errB]
    rw [← mul_sub, abs_mul, abs_of_nonneg hVG_nn]
    exact mul_le_mul_of_nonneg_left
      (bonferroni_prod_sub_partial_le U_p (walkExpH z c ρ) hExp_0 hExp1 B) hVG_nn
  -- (C) Equidistribution bound for every degree `k` (`0 ≤ k ≤ B`):
  have hdeg_k : ∀ k : ℕ,
      |(∑ uv ∈ R_reg, elemSymm U_p (fun q => walkHAt z c ρ H q uv) k) / (U * V) -
          V_G * elemSymm U_p (walkExpH z c ρ) k| ≤
        ((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D₀) * elemSymm U_p (walkExpH z c ρ) k +
        15 * (M : ℝ) ^ 3 * C * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) *
          (∑ Q ∈ U_p.powersetCard k, ((2 * R + 1 : ℝ) ^ k) * ((S₀ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4) := by
    intro k
    unfold elemSymm
    rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      |∑ Q ∈ U_p.powersetCard k,
          ((∑ uv ∈ R_reg, ∏ q ∈ Q, walkHAt z c ρ H q uv) / (U * V) -
            V_G * ∏ q ∈ Q, walkExpH z c ρ q)|
          ≤ ∑ Q ∈ U_p.powersetCard k,
              |(∑ uv ∈ R_reg, ∏ q ∈ Q, walkHAt z c ρ H q uv) / (U * V) -
                V_G * ∏ q ∈ Q, walkExpH z c ρ q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ Q ∈ U_p.powersetCard k,
            (((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D₀) * (∏ q ∈ Q, walkExpH z c ρ q) +
             15 * (M : ℝ) ^ 3 * C * ((2 * R + 1 : ℝ) ^ Q.card) *
               ((S₀ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4 *
               (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32)) := by
            refine Finset.sum_le_sum (fun Q hQ => ?_)
            have hQ_sub : Q ⊆ U_p := (Finset.mem_powersetCard.mp hQ).1
            exact hsub_cor32 z c line₀ G Q hU2 hV2 hM1 hH_ne hH_bd hρ0 hρ1 hc_nn hz_prim
              hS₀_sq hS₀H hline₀_nz (fun q hq => hU_pr q (hQ_sub hq))
              (Disjoint.mono_left hQ_sub hdisj) (fun q hq => hUH q (hQ_sub hq)) hG_meas
      _ = ((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D₀) *
            (∑ Q ∈ U_p.powersetCard k, ∏ q ∈ Q, walkExpH z c ρ q) +
          15 * (M : ℝ) ^ 3 * C * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) *
            (∑ Q ∈ U_p.powersetCard k, ((2 * R + 1 : ℝ) ^ k) * ((S₀ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4) := by
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.mul_sum]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun Q hQ => ?_)
              rw [(Finset.mem_powersetCard.mp hQ).2]; ring
  -- (D) Bound `|root_part - int_part|` by summing `hdeg_k` over `k < B`!
  have hC : |root_part - int_part| ≤
      ((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D₀) *
        (∑ k ∈ Finset.range B, elemSymm U_p (walkExpH z c ρ) k) +
      15 * (M : ℝ) ^ 3 * C * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) *
        (∑ k ∈ Finset.range B, ∑ Q ∈ U_p.powersetCard k,
          ((2 * R + 1 : ℝ) ^ k) * ((S₀ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4) := by
    dsimp only [root_part, int_part]
    unfold bonferroniPartial
    rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      |∑ k ∈ Finset.range B,
          ((∑ uv ∈ R_reg, (-1 : ℝ) ^ k * elemSymm U_p (fun q => walkHAt z c ρ H q uv) k) / (U * V) -
            V_G * ((-1 : ℝ) ^ k * elemSymm U_p (walkExpH z c ρ) k))|
          ≤ ∑ k ∈ Finset.range B,
              |(∑ uv ∈ R_reg, (-1 : ℝ) ^ k * elemSymm U_p (fun q => walkHAt z c ρ H q uv) k) / (U * V) -
                V_G * ((-1 : ℝ) ^ k * elemSymm U_p (walkExpH z c ρ) k)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range B,
              |(∑ uv ∈ R_reg, elemSymm U_p (fun q => walkHAt z c ρ H q uv) k) / (U * V) -
                V_G * elemSymm U_p (walkExpH z c ρ) k| := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [← Finset.mul_sum, mul_div_assoc, mul_left_comm V_G, ← mul_sub, abs_mul,
              abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ k ∈ Finset.range B,
            (((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D₀) * elemSymm U_p (walkExpH z c ρ) k +
             15 * (M : ℝ) ^ 3 * C * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) *
               (∑ Q ∈ U_p.powersetCard k, ((2 * R + 1 : ℝ) ^ k) * ((S₀ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4)) :=
            Finset.sum_le_sum (fun k _ => hdeg_k k)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- (E) Bound `root_errB ≤ int_errB + |root_errB - int_errB|` using `hdeg_k B`!
  have hD : root_errB ≤ int_errB +
      ((boundaryCubes M G).card : ℝ) / ((M : ℝ) ^ 3 * D₀) * elemSymm U_p (walkExpH z c ρ) B +
      15 * (M : ℝ) ^ 3 * C * (H.natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) *
        (∑ Q ∈ U_p.powersetCard B, ((2 * R + 1 : ℝ) ^ B) * ((S₀ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4) := by
    have hle := (abs_le.mp (hdeg_k B)).2
    dsimp only [root_errB, int_errB]
    linarith
  -- (F) Bound `int_errB ≤ V_G * (∑_{q ∈ U_p} (2R+1)/(q+1))^B / B!` via `elemSymm_le_pow_div_factorial`!
  have hE : int_errB ≤ V_G * ((∑ q ∈ U_p, ((2 * R + 1 : ℝ) / ((q : ℝ) + 1))) ^ B / (B.factorial : ℝ)) := by
    dsimp only [int_errB]
    refine mul_le_mul_of_nonneg_left ?_ hVG_nn
    refine le_trans (elemSymm_le_pow_div_factorial U_p (walkExpH z c ρ) hExp_0 B) ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (Finset.sum_nonneg hExp_0) (Finset.sum_le_sum hExp_le) B
  -- Assemble `|root_full - int_full| ≤ |root_full - root_part| + |root_part - int_part| + |int_part - int_full|`!
  have htri : |root_full - int_full| ≤ |root_full - root_part| + |root_part - int_part| + |int_full - int_part| := by
    have hid : root_full - int_full = (root_full - root_part) + (root_part - int_part) - (int_full - int_part) := by ring
    rw [hid]
    calc
      |(root_full - root_part) + (root_part - int_part) - (int_full - int_part)|
          ≤ |(root_full - root_part) + (root_part - int_part)| + |int_full - int_part| := abs_sub _ _
      _ ≤ |root_full - root_part| + |root_part - int_part| + |int_full - int_part| :=
            add_le_add (abs_add_le _ _) le_rfl
  have hsum_range1 : ∑ k ∈ Finset.range (B + 1), elemSymm U_p (walkExpH z c ρ) k =
      (∑ k ∈ Finset.range B, elemSymm U_p (walkExpH z c ρ) k) + elemSymm U_p (walkExpH z c ρ) B :=
    Finset.sum_range_succ _ B
  have hsum_range2 : ∑ k ∈ Finset.range (B + 1), ∑ Q ∈ U_p.powersetCard k,
        ((2 * R + 1 : ℝ) ^ k) * ((S₀ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4 =
      (∑ k ∈ Finset.range B, ∑ Q ∈ U_p.powersetCard k,
        ((2 * R + 1 : ℝ) ^ k) * ((S₀ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4) +
      ∑ Q ∈ U_p.powersetCard B, ((2 * R + 1 : ℝ) ^ B) * ((S₀ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4 :=
    Finset.sum_range_succ _ B
  rw [hsum_range1, hsum_range2]
  change |root_full - int_full| ≤ _
  linarith

/-!
## Section 3: Full `2R`-Step Root-to-Integral Formula (`paper/main.tex` line 751)
-/

open Classical in
/-- **Concrete `2R`-Step Root-to-Integral Formula (`paper/main.tex` eq. `(eq:root-integral)`, line 751):**
For any finite collection of ordered `2R`-step walks `γ ∈ Walks` with weights `w_γ : ℝ`, listed
damping factors `d_γ ∈ [0, 1]`, listed squarefree moduli `S₀ γ` (`(S₀ γ, N) = 1`), unlisted
prime sets `U_p γ`, measurable walk regions `G γ`, and Bonferroni truncation degree `B`:
comparing the actual arithmetic root sum
`(1 / (U V)) * ∑_{P ∈ Ω ∩ ℤ², prim} F_R(P)`
against `(1 / (π²/6)) * ∫_{box3} M_R^{ref}(p) dμ3(p)` gives an explicit 3-term separated error:
1. **Bonferroni tail** `E_Bonf` (`≤ exp(-c L^{γ_B})`),
2. **Boundary volume** `E_bdry` (`≤ x^{-1/8000 + o(1)}`),
3. **Arithmetic discrepancy** `E_disc` (`≤ x^{-47/8000 + o(1)}`). -/
theorem root_to_integral_2R_concrete (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ιW : Type*} (Walks : Finset ιW) {R B N : ℕ}
        {x U V ρ S_tot_max B_bdry_max W_env E_exp_sum E_tuple_sum : ℝ}
        (w_walk d_listed : ιW → ℝ)
        (S₀ : ιW → ℕ)
        (z : ιW → Fin (2 * R + 1) → ℤ × ℤ)
        (c : ιW → Fin (2 * R + 1) → ℝ)
        (line₀ : ιW → ℕ → ℤ × ℤ)
        (G : ιW → ℝ × ℝ × ℝ → Prop)
        (U_p : ιW → Finset ℕ),
        1 ≤ x → 2 ≤ U → 2 ≤ V →
        x ^ ((1 : ℝ) / 5) / 2 ≤ U → x ^ ((1 : ℝ) / 5) / 2 ≤ V →
        1 ≤ N → (N : ℝ) ≤ C_H * U * V →
        0 < ρ → ρ ≤ 1 →
        0 ≤ W_env → 0 ≤ B_bdry_max → 0 ≤ E_exp_sum → 0 ≤ E_tuple_sum → 1 ≤ S_tot_max →
        (∑ γ ∈ Walks, |w_walk γ|) ≤ W_env →
        (∀ γ ∈ Walks, 0 ≤ d_listed γ ∧ d_listed γ ≤ 1) →
        (∀ γ ∈ Walks, ∀ j, 0 ≤ c γ j) →
        (∀ γ ∈ Walks, ∀ j, Int.gcd (z γ j).1 (z γ j).2 = 1) →
        (∀ γ ∈ Walks, Squarefree (S₀ γ)) →
        (∀ γ ∈ Walks, Nat.Coprime (S₀ γ) N) →
        (∀ γ ∈ Walks, ∀ p ∈ (S₀ γ).primeFactors, ((line₀ γ p).1 : ZMod p) ≠ 0 ∨ ((line₀ γ p).2 : ZMod p) ≠ 0) →
        (∀ γ ∈ Walks, ∀ q ∈ U_p γ, Nat.Prime q) →
        (∀ γ ∈ Walks, Disjoint (U_p γ) (S₀ γ).primeFactors) →
        (∀ γ ∈ Walks, ∀ q ∈ U_p γ, Nat.Coprime q N) →
        (∀ γ ∈ Walks, ∀ q ∈ U_p γ, walkExpH (z γ) (c γ) ρ q ≤ 1) →
        (∀ γ ∈ Walks, MeasurableSet {p : ℝ × ℝ × ℝ | G γ p}) →
        -- Per-walk uniform envelopes for the 3 separated error terms at `M = ⌈x^{1/8000}⌉`:
        let M : ℕ := Nat.ceil (x ^ ((1 : ℝ) / 8000))
        (∀ γ ∈ Walks, ∑ q ∈ U_p γ, ((2 * R + 1 : ℝ) / ((q : ℝ) + 1)) ≤ E_exp_sum) →
        (∀ γ ∈ Walks, ((boundaryCubes M (G γ)).card : ℝ) ≤ B_bdry_max * (M : ℝ) ^ 2) →
        (∀ γ ∈ Walks,
          ∑ k ∈ Finset.range (B + 1), ∑ Q ∈ (U_p γ).powersetCard k,
            ((2 * R + 1 : ℝ) ^ k) * ((S₀ γ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4 ≤ E_tuple_sum * S_tot_max ^ 4) →
        let primRoots : Finset (ℕ × ℕ) :=
          cor32RootSet U V (N : ℤ) 1 (fun _ => (1, 0))
            (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1)
        let F_R (uv : ℕ × ℕ) : ℝ :=
          ∑ γ ∈ Walks, w_walk γ * d_listed γ *
            (if uv ∈ cor32RegionRoots U V (N : ℤ) (S₀ γ) (line₀ γ) (G γ) then (1 : ℝ) else 0) *
            ∏ q ∈ U_p γ, (1 - walkHAt (z γ) (c γ) ρ (N : ℤ) q uv)
        let M_ref (p : ℝ × ℝ × ℝ) : ℝ :=
          ∑ γ ∈ Walks, w_walk γ * d_listed γ *
            (1 / ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1)) *
            (∏ q ∈ U_p γ, (1 - walkExpH (z γ) (c γ) ρ q)) *
            (if G γ p then (1 : ℝ) else 0)
        |(∑ uv ∈ primRoots, F_R uv) / (U * V) -
          (1 / (Real.pi ^ 2 / 6)) * (∫ p in box3, M_ref p ∂μ3)| ≤
        -- (1) Bonferroni tail:
        W_env * (30 / (Real.pi ^ 2 / 6)) * (E_exp_sum ^ B / (B.factorial : ℝ)) +
        -- (2) Boundary volume (`x^{-1/8000}`):
        W_env * (B_bdry_max / (Real.pi ^ 2 / 6)) * Real.exp E_exp_sum * x ^ (-(1 : ℝ) / 8000) +
        -- (3) Arithmetic discrepancy (`x^{-47/8000}`):
        W_env * (150 * C * E_tuple_sum * S_tot_max ^ 4 * (N.divisors.card : ℝ)) * x ^ (-(47 : ℝ) / 8000) := by
  classical
  obtain ⟨C, hC_pos, hsingle⟩ := walk_root_to_integral_2R_single C_H hCH
  refine ⟨C, hC_pos, ?_⟩
  intro ιW Walks R B N x U V ρ S_tot_max B_bdry_max W_env E_exp_sum E_tuple_sum
    w_walk d_listed S₀ z c line₀ G U_p hx hU2 hV2 hUx hVx hN1 hN_bd
    hρ0 hρ1 hWenv hBbdry hEexp hEtup hStot hw_sum hd_01 hc_nn hz_prim hS₀_sq hS₀N hline₀_nz
    hU_pr hdisj hUN hExp1 hG_meas M hExp_sum_le hB_le hTup_le primRoots F_R M_ref
  obtain ⟨_, hM1, hinvM, hM3W⟩ := oneEdge_error_exponents_omega27 hx hUx hVx
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hU_pos : 0 < U := by linarith
  have hV_pos : 0 < V := by linarith
  have hUV_pos : 0 < U * V := mul_pos hU_pos hV_pos
  have hN_ne : (N : ℤ) ≠ 0 := by omega
  have hN_abs : (N : ℤ).natAbs = N := Int.natAbs_natCast N
  have hpi_pos : 0 < Real.pi ^ 2 / 6 := by positivity
  -- Every `cor32RegionRoots ... (S₀ γ)` is a subset of `primRoots`!
  have hsub_prim : ∀ γ ∈ Walks, cor32RegionRoots U V (N : ℤ) (S₀ γ) (line₀ γ) (G γ) ⊆ primRoots := by
    intro γ _ uv huv
    rcases Finset.mem_filter.mp huv with ⟨hR, hu, hcop, _⟩
    rcases Finset.mem_filter.mp hR with ⟨hprod, h1, h2, _, _, h3, _⟩
    refine Finset.mem_filter.mpr ⟨hprod, h1, h2, hu, hcop, h3, ?_⟩
    intro p hp; simp at hp
  -- Swap sum over `primRoots` and `Walks` for `F_R`!
  have hF_swap : (∑ uv ∈ primRoots, F_R uv) / (U * V) =
      ∑ γ ∈ Walks, w_walk γ * d_listed γ *
        ((∑ uv ∈ cor32RegionRoots U V (N : ℤ) (S₀ γ) (line₀ γ) (G γ),
            ∏ q ∈ U_p γ, (1 - walkHAt (z γ) (c γ) ρ (N : ℤ) q uv)) / (U * V)) := by
    dsimp only [F_R]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl (fun γ hγ => ?_)
    have hmul : ∑ uv ∈ primRoots,
          w_walk γ * d_listed γ *
            (if uv ∈ cor32RegionRoots U V (N : ℤ) (S₀ γ) (line₀ γ) (G γ) then (1 : ℝ) else 0) *
            ∏ q ∈ U_p γ, (1 - walkHAt (z γ) (c γ) ρ (N : ℤ) q uv) =
        w_walk γ * d_listed γ *
          ∑ uv ∈ cor32RegionRoots U V (N : ℤ) (S₀ γ) (line₀ γ) (G γ),
            ∏ q ∈ U_p γ, (1 - walkHAt (z γ) (c γ) ρ (N : ℤ) q uv) := by
      have h1 : ∀ uv ∈ primRoots,
          w_walk γ * d_listed γ *
            (if uv ∈ cor32RegionRoots U V (N : ℤ) (S₀ γ) (line₀ γ) (G γ) then (1 : ℝ) else 0) *
            ∏ q ∈ U_p γ, (1 - walkHAt (z γ) (c γ) ρ (N : ℤ) q uv) =
          w_walk γ * d_listed γ *
            (if uv ∈ cor32RegionRoots U V (N : ℤ) (S₀ γ) (line₀ γ) (G γ) then
              ∏ q ∈ U_p γ, (1 - walkHAt (z γ) (c γ) ρ (N : ℤ) q uv) else 0) := by
        intro uv _; split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub_prim γ hγ)]
    rw [hmul, mul_div_assoc]
  -- Swap Bochner integral over `box3` and finite sum over `Walks` for `M_ref`!
  have hM_swap : (1 / (Real.pi ^ 2 / 6)) * (∫ p in box3, M_ref p ∂μ3) =
      ∑ γ ∈ Walks, w_walk γ * d_listed γ *
        (((μ3 (box3 ∩ {p | G γ p})).toReal /
            ((Real.pi ^ 2 / 6) * ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1))) *
          (∏ q ∈ U_p γ, (1 - walkExpH (z γ) (c γ) ρ q))) := by
    dsimp only [M_ref]
    have hint_each : ∀ γ ∈ Walks,
        IntegrableOn (fun p : ℝ × ℝ × ℝ =>
          w_walk γ * d_listed γ *
            (1 / ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1)) *
            (∏ q ∈ U_p γ, (1 - walkExpH (z γ) (c γ) ρ q)) *
            (if G γ p then (1 : ℝ) else 0)) box3 μ3 := by
      intro γ hγ
      set c_γ : ℝ := w_walk γ * d_listed γ *
        (1 / ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1)) *
        (∏ q ∈ U_p γ, (1 - walkExpH (z γ) (c γ) ρ q))
      have heq : (fun p : ℝ × ℝ × ℝ => c_γ * (if G γ p then (1 : ℝ) else 0)) =
          Set.indicator {p | G γ p} (fun _ => c_γ) := by
        ext p; simp only [Set.indicator, Set.mem_setOf_eq]; split_ifs <;> ring
      rw [heq]
      have hfin_box : μ3 box3 < ⊤ := by rw [μ3_box3]; exact ENNReal.ofReal_lt_top
      exact (integrableOn_const (hs := hfin_box.ne)).indicator (hG_meas γ hγ)
    rw [integral_finset_sum Walks hint_each, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ hγ => ?_)
    set c_γ : ℝ := w_walk γ * d_listed γ *
      (1 / ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1)) *
      (∏ q ∈ U_p γ, (1 - walkExpH (z γ) (c γ) ρ q))
    have heq : (fun p : ℝ × ℝ × ℝ => c_γ * (if G γ p then (1 : ℝ) else 0)) =
        Set.indicator {p | G γ p} (fun _ => c_γ) := by
      ext p; simp only [Set.indicator, Set.mem_setOf_eq]; split_ifs <;> ring
    rw [heq, setIntegral_indicator (hG_meas γ hγ), setIntegral_const, smul_eq_mul,
      Measure.real_def]
    dsimp only [c_γ]
    ring
  -- Per-walk uniform bound on each of the 3 separated terms!
  have hper_walk : ∀ γ ∈ Walks,
      |((∑ uv ∈ cor32RegionRoots U V (N : ℤ) (S₀ γ) (line₀ γ) (G γ),
          ∏ q ∈ U_p γ, (1 - walkHAt (z γ) (c γ) ρ (N : ℤ) q uv)) / (U * V)) -
        ((μ3 (box3 ∩ {p | G γ p})).toReal /
          ((Real.pi ^ 2 / 6) * ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1))) *
          (∏ q ∈ U_p γ, (1 - walkExpH (z γ) (c γ) ρ q))| ≤
      (30 / (Real.pi ^ 2 / 6)) * (E_exp_sum ^ B / (B.factorial : ℝ)) +
      (B_bdry_max / (Real.pi ^ 2 / 6)) * Real.exp E_exp_sum * x ^ (-(1 : ℝ) / 8000) +
      (150 * C * E_tuple_sum * S_tot_max ^ 4 * (N.divisors.card : ℝ)) * x ^ (-(47 : ℝ) / 8000) := by
    intro γ hγ
    haveI : NeZero (S₀ γ) := ⟨(hS₀_sq γ hγ).ne_zero⟩
    have h1 := hsingle (B := B) (z γ) (c γ) (line₀ γ) (G γ) (U_p γ)
      hU2 hV2 hM1 hN_ne (by simpa [hN_abs] using hN_bd)
      hρ0 hρ1 (hc_nn γ hγ) (hz_prim γ hγ) (hS₀_sq γ hγ)
      (by simpa [hN_abs] using hS₀N γ hγ) (hline₀_nz γ hγ) (hU_pr γ hγ) (hdisj γ hγ)
      (fun q hq => by simpa [hN_abs] using hUN γ hγ q hq) (hExp1 γ hγ) (hG_meas γ hγ)
    have hprod_ge1 : (1 : ℝ) ≤ ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1) :=
      Finset.one_le_prod (fun p' _ => by linarith [Nat.cast_nonneg (α := ℝ) p'])
    have hD_ge : Real.pi ^ 2 / 6 ≤ (Real.pi ^ 2 / 6) * ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1) :=
      le_mul_of_one_le_right (le_of_lt hpi_pos) hprod_ge1
    -- Term 1 (Bonferroni): `μ3 (box3 ∩ G) ≤ μ3 box3 = 15`.
    have hvol_le15 : (μ3 (box3 ∩ {p | G γ p})).toReal ≤ 15 := by
      have hm : μ3 (box3 ∩ {p | G γ p}) ≤ μ3 box3 := measure_mono Set.inter_subset_left
      rw [μ3_box3] at hm
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
      rwa [ENNReal.toReal_ofReal (by norm_num)] at hto
    have hterm1 :
        2 * (((μ3 (box3 ∩ {p | G γ p})).toReal /
              ((Real.pi ^ 2 / 6) * ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1))) *
            ((∑ q ∈ U_p γ, ((2 * R + 1 : ℝ) / ((q : ℝ) + 1))) ^ B / (B.factorial : ℝ))) ≤
        (30 / (Real.pi ^ 2 / 6)) * (E_exp_sum ^ B / (B.factorial : ℝ)) := by
      have hdiv_le : (μ3 (box3 ∩ {p | G γ p})).toReal /
            ((Real.pi ^ 2 / 6) * ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1)) ≤
          15 / (Real.pi ^ 2 / 6) :=
        div_le_div₀ (by norm_num) hvol_le15 hpi_pos hD_ge
      have hpow_le : (∑ q ∈ U_p γ, ((2 * R + 1 : ℝ) / ((q : ℝ) + 1))) ^ B / (B.factorial : ℝ) ≤
          E_exp_sum ^ B / (B.factorial : ℝ) :=
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg (fun q _ => by positivity)) (hExp_sum_le γ hγ) B)
          (by positivity)
      have hmul := mul_le_mul hdiv_le hpow_le (by positivity) (by positivity)
      have heq30 : 2 * (15 / (Real.pi ^ 2 / 6) * (E_exp_sum ^ B / (B.factorial : ℝ))) =
          (30 / (Real.pi ^ 2 / 6)) * (E_exp_sum ^ B / (B.factorial : ℝ)) := by ring
      linarith
    -- Term 2 (Boundary volume): `∑_{k ≤ B} e_k(U_p, 𝔼[H_p]) ≤ ∑_{k ≤ B} E_exp_sum^k / k! ≤ exp(E_exp_sum)`!
    have hsum_ek : ∑ k ∈ Finset.range (B + 1), elemSymm (U_p γ) (walkExpH (z γ) (c γ) ρ) k ≤
        Real.exp E_exp_sum := by
      have hExp_0 : ∀ q ∈ U_p γ, 0 ≤ walkExpH (z γ) (c γ) ρ q := fun q hq =>
        (walkH_eq_sum_reps (H := (N : ℤ)) (z γ) (c γ) hρ0 hρ1 (hc_nn γ hγ) (hz_prim γ hγ)
          (hU_pr γ hγ q hq) (by simpa [hN_abs] using hUN γ hγ q hq)).2.2.2.1
      have hExp_le : ∀ q ∈ U_p γ, walkExpH (z γ) (c γ) ρ q ≤ (2 * R + 1 : ℝ) / ((q : ℝ) + 1) := fun q hq =>
        (walkH_eq_sum_reps (H := (N : ℤ)) (z γ) (c γ) hρ0 hρ1 (hc_nn γ hγ) (hz_prim γ hγ)
          (hU_pr γ hγ q hq) (by simpa [hN_abs] using hUN γ hγ q hq)).2.2.2.2
      calc
        ∑ k ∈ Finset.range (B + 1), elemSymm (U_p γ) (walkExpH (z γ) (c γ) ρ) k
            ≤ ∑ k ∈ Finset.range (B + 1), E_exp_sum ^ k / (k.factorial : ℝ) := by
              refine Finset.sum_le_sum (fun k _ => ?_)
              refine le_trans (elemSymm_le_pow_div_factorial (U_p γ) (walkExpH (z γ) (c γ) ρ) hExp_0 k) ?_
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact pow_le_pow_left₀ (Finset.sum_nonneg hExp_0)
                (le_trans (Finset.sum_le_sum hExp_le) (hExp_sum_le γ hγ)) k
        _ ≤ Real.exp E_exp_sum := Real.sum_le_exp_of_nonneg hEexp (B + 1)
    have hterm2 :
        ((boundaryCubes M (G γ)).card : ℝ) /
          ((M : ℝ) ^ 3 * ((Real.pi ^ 2 / 6) * ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1))) *
          (∑ k ∈ Finset.range (B + 1), elemSymm (U_p γ) (walkExpH (z γ) (c γ) ρ) k) ≤
        (B_bdry_max / (Real.pi ^ 2 / 6)) * Real.exp E_exp_sum * x ^ (-(1 : ℝ) / 8000) := by
      have hfac : ((boundaryCubes M (G γ)).card : ℝ) /
            ((M : ℝ) ^ 3 * ((Real.pi ^ 2 / 6) * ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1))) ≤
          (B_bdry_max / (Real.pi ^ 2 / 6)) * x ^ (-(1 : ℝ) / 8000) := by
        calc
          ((boundaryCubes M (G γ)).card : ℝ) /
              ((M : ℝ) ^ 3 * ((Real.pi ^ 2 / 6) * ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1)))
              ≤ (B_bdry_max * (M : ℝ) ^ 2) / ((M : ℝ) ^ 3 * (Real.pi ^ 2 / 6)) :=
                div_le_div₀ (by positivity) (hB_le γ hγ) (by positivity)
                  (mul_le_mul_of_nonneg_left hD_ge (by positivity))
          _ = (B_bdry_max / (Real.pi ^ 2 / 6)) * (1 / (M : ℝ)) := by
                field_simp [ne_of_gt hM_pos, ne_of_gt hpi_pos]
          _ ≤ (B_bdry_max / (Real.pi ^ 2 / 6)) * x ^ (-(1 : ℝ) / 8000) :=
                mul_le_mul_of_nonneg_left hinvM (by positivity)
      have hek_nn : 0 ≤ ∑ k ∈ Finset.range (B + 1), elemSymm (U_p γ) (walkExpH (z γ) (c γ) ρ) k := by
        refine Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun Q hQ => Finset.prod_nonneg (fun q hq => ?_)))
        have hqU : q ∈ U_p γ := (Finset.mem_powersetCard.mp hQ).1 hq
        exact (walkH_eq_sum_reps (H := (N : ℤ)) (z γ) (c γ) hρ0 hρ1 (hc_nn γ hγ) (hz_prim γ hγ)
          (hU_pr γ hγ q hqU) (by simpa [hN_abs] using hUN γ hγ q hqU)).2.2.2.1
      calc
        ((boundaryCubes M (G γ)).card : ℝ) /
            ((M : ℝ) ^ 3 * ((Real.pi ^ 2 / 6) * ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1))) *
            (∑ k ∈ Finset.range (B + 1), elemSymm (U_p γ) (walkExpH (z γ) (c γ) ρ) k)
            ≤ ((B_bdry_max / (Real.pi ^ 2 / 6)) * x ^ (-(1 : ℝ) / 8000)) * Real.exp E_exp_sum :=
              mul_le_mul hfac hsum_ek hek_nn (by positivity)
        _ = (B_bdry_max / (Real.pi ^ 2 / 6)) * Real.exp E_exp_sum * x ^ (-(1 : ℝ) / 8000) := by ring
    -- Term 3 (Arithmetic discrepancy): `15 M^3 * min(U, V)^{-1/32} ≤ 150 * x^{-47/8000}`!
    have hterm3 :
        15 * (M : ℝ) ^ 3 * C * ((N : ℤ).natAbs.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) *
          (∑ k ∈ Finset.range (B + 1), ∑ Q ∈ (U_p γ).powersetCard k,
            ((2 * R + 1 : ℝ) ^ k) * ((S₀ γ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4) ≤
        (150 * C * E_tuple_sum * S_tot_max ^ 4 * (N.divisors.card : ℝ)) * x ^ (-(47 : ℝ) / 8000) := by
      rw [hN_abs]
      have hmin_nn : 0 ≤ min U V := le_min (le_of_lt hU_pos) (le_of_lt hV_pos)
      have hM3_le : 15 * (M : ℝ) ^ 3 * (min U V) ^ (-(1 : ℝ) / 32) ≤ 150 * x ^ (-(47 : ℝ) / 8000) := by
        linarith [hM3W]
      have hA_nn : 0 ≤ C * (N.divisors.card : ℝ) := mul_nonneg (le_of_lt hC_pos) (Nat.cast_nonneg _)
      have hT_nn : 0 ≤ ∑ k ∈ Finset.range (B + 1), ∑ Q ∈ (U_p γ).powersetCard k,
          ((2 * R + 1 : ℝ) ^ k) * ((S₀ γ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
      calc
        15 * (M : ℝ) ^ 3 * C * (N.divisors.card : ℝ) * (min U V) ^ (-(1 : ℝ) / 32) *
            (∑ k ∈ Finset.range (B + 1), ∑ Q ∈ (U_p γ).powersetCard k,
              ((2 * R + 1 : ℝ) ^ k) * ((S₀ γ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4)
            = (15 * (M : ℝ) ^ 3 * (min U V) ^ (-(1 : ℝ) / 32)) * (C * (N.divisors.card : ℝ)) *
              (∑ k ∈ Finset.range (B + 1), ∑ Q ∈ (U_p γ).powersetCard k,
                ((2 * R + 1 : ℝ) ^ k) * ((S₀ γ * ∏ q ∈ Q, q : ℕ) : ℝ) ^ 4) := by ring
        _ ≤ (150 * x ^ (-(47 : ℝ) / 8000)) * (C * (N.divisors.card : ℝ)) * (E_tuple_sum * S_tot_max ^ 4) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hM3_le hA_nn) (hTup_le γ hγ) hT_nn (by positivity)
        _ = (150 * C * E_tuple_sum * S_tot_max ^ 4 * (N.divisors.card : ℝ)) * x ^ (-(47 : ℝ) / 8000) := by ring
    exact le_trans h1 (add_le_add (add_le_add hterm1 hterm2) hterm3)
  -- Sum over all walks `γ ∈ Walks`!
  set E_per : ℝ :=
    (30 / (Real.pi ^ 2 / 6)) * (E_exp_sum ^ B / (B.factorial : ℝ)) +
    (B_bdry_max / (Real.pi ^ 2 / 6)) * Real.exp E_exp_sum * x ^ (-(1 : ℝ) / 8000) +
    (150 * C * E_tuple_sum * S_tot_max ^ 4 * (N.divisors.card : ℝ)) * x ^ (-(47 : ℝ) / 8000)
  have hEper_nn : 0 ≤ E_per := by
    dsimp only [E_per]
    have h1 : 0 ≤ (30 / (Real.pi ^ 2 / 6)) * (E_exp_sum ^ B / (B.factorial : ℝ)) := by positivity
    have h2 : 0 ≤ (B_bdry_max / (Real.pi ^ 2 / 6)) * Real.exp E_exp_sum * x ^ (-(1 : ℝ) / 8000) := by
      have : 0 ≤ x ^ (-(1 : ℝ) / 8000) := Real.rpow_nonneg (by linarith) _
      positivity
    have h3 : 0 ≤ (150 * C * E_tuple_sum * S_tot_max ^ 4 * (N.divisors.card : ℝ)) * x ^ (-(47 : ℝ) / 8000) := by
      have : 0 ≤ x ^ (-(47 : ℝ) / 8000) := Real.rpow_nonneg (by linarith) _
      positivity
    linarith
  rw [hF_swap, hM_swap, ← Finset.sum_sub_distrib]
  calc
    |∑ γ ∈ Walks, (w_walk γ * d_listed γ *
        ((∑ uv ∈ cor32RegionRoots U V (N : ℤ) (S₀ γ) (line₀ γ) (G γ),
            ∏ q ∈ U_p γ, (1 - walkHAt (z γ) (c γ) ρ (N : ℤ) q uv)) / (U * V)) -
        w_walk γ * d_listed γ *
        (((μ3 (box3 ∩ {p | G γ p})).toReal /
            ((Real.pi ^ 2 / 6) * ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1))) *
          (∏ q ∈ U_p γ, (1 - walkExpH (z γ) (c γ) ρ q))))|
        ≤ ∑ γ ∈ Walks, |w_walk γ * d_listed γ *
            ((∑ uv ∈ cor32RegionRoots U V (N : ℤ) (S₀ γ) (line₀ γ) (G γ),
                ∏ q ∈ U_p γ, (1 - walkHAt (z γ) (c γ) ρ (N : ℤ) q uv)) / (U * V)) -
            w_walk γ * d_listed γ *
            (((μ3 (box3 ∩ {p | G γ p})).toReal /
                ((Real.pi ^ 2 / 6) * ∏ p' ∈ (S₀ γ).primeFactors, ((p' : ℝ) + 1))) *
              (∏ q ∈ U_p γ, (1 - walkExpH (z γ) (c γ) ρ q)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ γ ∈ Walks, |w_walk γ| * E_per := by
          refine Finset.sum_le_sum (fun γ hγ => ?_)
          rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hd_01 γ hγ).1]
          calc
            |w_walk γ| * d_listed γ * _
                ≤ |w_walk γ| * 1 * E_per := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left (hd_01 γ hγ).2 (abs_nonneg _))
                    (hper_walk γ hγ) (abs_nonneg _) (by positivity)
            _ = |w_walk γ| * E_per := by ring
    _ = (∑ γ ∈ Walks, |w_walk γ|) * E_per := (Finset.sum_mul _ _ _).symm
    _ ≤ W_env * E_per := mul_le_mul_of_nonneg_right hw_sum hEper_nn
    _ = _ := by dsimp only [E_per]; ring

/-!
## Section 4: Discharging `hroot_le` and Closing `(RE1)` at `K = 26, A = 5.2`
-/

/-- **Discharging `hroot_le` from `root_to_integral_2R_concrete` + Local Moment Bound (`paper/main.tex` Steps 3–4):**
If the concrete `2R`-step root sum `∑_{P ∈ primRoots} F_R(P)` is compared to `(1/(π²/6)) ∫_{box3} M_R^{ref}`
via `root_to_integral_2R_concrete`, the integrand satisfies `|M_R^{ref}(p)| ≤ C_M * L^{-2 R E_mom}`
uniformly on `box3`, and the 3 separated errors (Bonferroni tail `exp(-c L^{γ_B})`,
boundary volume `x^{-1/8000 + o(1)}`, and arithmetic discrepancy `x^{-47/8000 + o(1)}`)
are each `≤ C_M * L^{-2 R E_mom}`, then the actual arithmetic root sum satisfies `hroot_le`:
`∑_{P ∈ primRoots} F_R(P) ≤ (15 / (π²/6) + 3) * C_M * (d₀ * X * Y) * L^{-2 R E_mom}`! -/
theorem discharge_hroot_le_omega27 {U V d₀ X Y L E_mom C_M E_Bonf E_bdry E_disc : ℝ} {R : ℕ}
    {primRoots : Finset (ℕ × ℕ)} (F_R : ℕ × ℕ → ℝ) (M_ref : ℝ × ℝ × ℝ → ℝ)
    (hUV_eq : U * V = d₀ * X * Y)
    (hd₀_pos : 0 < d₀) (hX_pos : 0 < X) (hY_pos : 0 < Y) (hL_ge1 : 1 ≤ L)
    (hCM_nn : 0 ≤ C_M)
    (hroot_int : |(∑ uv ∈ primRoots, F_R uv) / (U * V) -
        (1 / (Real.pi ^ 2 / 6)) * (∫ p in box3, M_ref p ∂μ3)| ≤ E_Bonf + E_bdry + E_disc)
    (hM_int : IntegrableOn M_ref box3 μ3)
    (hM_bd : ∀ p ∈ box3, |M_ref p| ≤ C_M * L ^ (-(2 * (R : ℝ) * E_mom)))
    (hBonf_le : E_Bonf ≤ C_M * L ^ (-(2 * (R : ℝ) * E_mom)))
    (hbdry_le : E_bdry ≤ C_M * L ^ (-(2 * (R : ℝ) * E_mom)))
    (hdisc_le : E_disc ≤ C_M * L ^ (-(2 * (R : ℝ) * E_mom))) :
    ∑ uv ∈ primRoots, F_R uv ≤
      ((15 / (Real.pi ^ 2 / 6) + 3) * C_M) * d₀ * X * Y * L ^ (-(2 * (R : ℝ) * E_mom)) := by
  have hUV_pos : 0 < U * V := by rw [hUV_eq]; positivity
  have hpi_pos : 0 < Real.pi ^ 2 / 6 := by positivity
  set B_mom : ℝ := C_M * L ^ (-(2 * (R : ℝ) * E_mom))
  have hBmom_nn : 0 ≤ B_mom := mul_nonneg hCM_nn (Real.rpow_nonneg (by linarith) _)
  -- Bound `|∫ p in box3, M_ref p ∂μ3| ≤ 15 * B_mom`.
  have hint_le : |∫ p in box3, M_ref p ∂μ3| ≤ 15 * B_mom := by
    have h1 : |∫ p in box3, M_ref p ∂μ3| ≤ ∫ p in box3, |M_ref p| ∂μ3 := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := M_ref) (μ := μ3.restrict box3)
    have hfin_box : μ3 box3 < ⊤ := by rw [μ3_box3]; exact ENNReal.ofReal_lt_top
    have h2 : ∫ p in box3, |M_ref p| ∂μ3 ≤ ∫ _p in box3, B_mom ∂μ3 := by
      refine setIntegral_mono_on hM_int.norm (integrableOn_const (hs := hfin_box.ne))
        box3_measurableSet hM_bd
    have h3 : ∫ _p in box3, B_mom ∂μ3 = 15 * B_mom := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, μ3_box3, ENNReal.toReal_ofReal (by norm_num)]
    linarith
  have hnorm_sum : (∑ uv ∈ primRoots, F_R uv) / (U * V) ≤ (15 / (Real.pi ^ 2 / 6) + 3) * B_mom := by
    have hle := (abs_le.mp hroot_int).2
    have hmain_le : (1 / (Real.pi ^ 2 / 6)) * (∫ p in box3, M_ref p ∂μ3) ≤ (15 / (Real.pi ^ 2 / 6)) * B_mom := by
      have h1 : ∫ p in box3, M_ref p ∂μ3 ≤ 15 * B_mom := (abs_le.mp hint_le).2
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (Real.pi ^ 2 / 6) by positivity)
      have h2' : 1 / (Real.pi ^ 2 / 6) * (15 * B_mom) = 15 / (Real.pi ^ 2 / 6) * B_mom := by ring
      linarith
    linarith
  have hmul := (div_le_iff₀ hUV_pos).mp hnorm_sum
  rw [hUV_eq] at hmul
  dsimp only [B_mom] at hmul
  linarith

/-- **End-to-End Concrete Minor-Arc Dyad Sum at `K = 26, A = 5.2` (`Ω(N - p) = 27`, `hroot_le` DISCHARGED!):**
Combines:
1. `ConservativeMinorArcAssembly.conservative_omega27_parameters_valid` (Table 1 row `K = 26, A = 5.2, C = 0, E_mom = 5.75, η = 0.495, a_max = 0.001 + 26/27000`),
2. `discharge_hroot_le_omega27` (discharging `hroot_le` for EVERY active dyad `i ∈ D_dyads` directly from the concrete `2R`-step root-to-integral bound + local moment bound!),
3. `ConservativeMinorArcAssembly.conservative_spectral_pairing_dyad_sum` (for the truncated operator sum `∑ |⟨f_{d₀}, Â f_{d₀}⟩| / d₀`), and
4. `Proposition45OneEdge.proposition45_one_edge_omega27` (for the one-edge excluded-endpoint difference `∑ |⟨f_{d₀}, T̂ f_{d₀}⟩ - ⟨f_{d₀}, Â f_{d₀}⟩| / d₀`),
to prove the complete concrete minor-arc dyad sum `∑ |⟨f_{d₀}, T̂ f_{d₀}⟩| / d₀ ≪ X Y L^{-5.2}`! -/
theorem conservative_minor_arc_RE1_omega27_concrete {ι : Type*} (D_dyads : Finset ι)
    (d₀ U_of V_of pair_T pair_A diff_TA norm_f sup_f : ι → ℝ)
    (primRoots : ι → Finset (ℕ × ℕ))
    (F_R : ι → ℕ × ℕ → ℝ) (M_ref : ι → ℝ × ℝ × ℝ → ℝ)
    (E_Bonf E_bdry E_disc : ι → ℝ)
    {X Y L C_Δ C_f C_M C_d C_one : ℝ} {R : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (hC_Δ : 0 ≤ C_Δ) (hC_f : 0 ≤ C_f) (hC_M : 0 ≤ C_M) (hC_d : 0 ≤ C_d) (hC_one : 0 ≤ C_one)
    (hdyad_card : (D_dyads.card : ℝ) ≤ C_d * L ^ ((0.495 : ℝ) + (0.001 + 26 / 27000)))
    (hd₀_pos : ∀ i ∈ D_dyads, 0 < d₀ i)
    (hUV_eq : ∀ i ∈ D_dyads, U_of i * V_of i = d₀ i * X * Y)
    (htri_TA : ∀ i ∈ D_dyads, pair_T i ≤ pair_A i + diff_TA i)
    (hnorm_nn : ∀ i ∈ D_dyads, 0 ≤ norm_f i)
    (hsup_nn : ∀ i ∈ D_dyads, 0 ≤ sup_f i)
    (hroot_nn : ∀ i ∈ D_dyads, 0 ≤ ∑ uv ∈ primRoots i, F_R i uv)
    (hspec : ∀ i ∈ D_dyads,
      pair_A i ≤ C_Δ * (sup_f i) ^ ((1 : ℝ) / (R : ℝ)) *
        (norm_f i) ^ (2 - (1 : ℝ) / (R : ℝ)) *
        (∑ uv ∈ primRoots i, F_R i uv) ^ ((1 : ℝ) / (2 * (R : ℝ))))
    (hnorm_le : ∀ i ∈ D_dyads, norm_f i ≤ C_f * (d₀ i * X * Y) ^ ((1 : ℝ) / 2))
    (hsup_le : ∀ i ∈ D_dyads, sup_f i ≤ 1)
    -- Concrete `2R`-step root-to-integral hypothesis (from `root_to_integral_2R_concrete`) + local moment bound:
    (hroot_int : ∀ i ∈ D_dyads,
      |(∑ uv ∈ primRoots i, F_R i uv) / (U_of i * V_of i) -
        (1 / (Real.pi ^ 2 / 6)) * (∫ p in box3, M_ref i p ∂μ3)| ≤
        E_Bonf i + E_bdry i + E_disc i)
    (hM_int : ∀ i ∈ D_dyads, IntegrableOn (M_ref i) box3 μ3)
    (hM_bd : ∀ i ∈ D_dyads, ∀ p ∈ box3, |M_ref i p| ≤ C_M * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))))
    (hBonf_le : ∀ i ∈ D_dyads, E_Bonf i ≤ C_M * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))))
    (hbdry_le : ∀ i ∈ D_dyads, E_bdry i ≤ C_M * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))))
    (hdisc_le : ∀ i ∈ D_dyads, E_disc i ≤ C_M * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))))
    -- Concrete Proposition 4.5(2) one-edge excluded-endpoint bound:
    (hone_edge : ∑ i ∈ D_dyads, diff_TA i / d₀ i ≤ C_one * X * Y * L ^ (-(5.2 : ℝ) - 1)) :
    ∑ i ∈ D_dyads, pair_T i / d₀ i ≤
      (C_d * C_Δ * C_f ^ (2 - (1 : ℝ) / (R : ℝ)) *
        ((15 / (Real.pi ^ 2 / 6) + 3) * C_M) ^ ((1 : ℝ) / (2 * (R : ℝ))) + C_one) *
        X * Y * L ^ (-(5.2 : ℝ)) := by
  -- Discharge `hroot_le` at `E_mom = 5.75` for every active dyad `i ∈ D_dyads`!
  set C_F : ℝ := (15 / (Real.pi ^ 2 / 6) + 3) * C_M
  have hCF_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hroot_le : ∀ i ∈ D_dyads,
      ∑ uv ∈ primRoots i, F_R i uv ≤ C_F * d₀ i * X * Y * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) :=
    fun i hi => discharge_hroot_le_omega27 (F_R i) (M_ref i) (hUV_eq i hi) (hd₀_pos i hi) hX hY hL
      hC_M (hroot_int i hi) (hM_int i hi) (hM_bd i hi) (hBonf_le i hi) (hbdry_le i hi) (hdisc_le i hi)
  -- Apply `ConservativeMinorArcAssembly.conservative_spectral_pairing_dyad_sum` with `hroot_le` discharged!
  have hprec : (5.2 : ℝ) + 4 * 0 + 0.495 + (0.001 + 26 / 27000) ≤ 5.75 := by norm_num
  have hA_sum := conservative_spectral_pairing_dyad_sum D_dyads d₀ pair_A norm_f sup_f
    (fun i => ∑ uv ∈ primRoots i, F_R i uv)
    hX hY hL hR hC_Δ hC_f hCF_nn hC_d hprec hdyad_card hd₀_pos hnorm_nn hsup_nn hroot_nn
    hspec (fun i hi => by simpa using hnorm_le i hi) (fun i hi => by simpa using hsup_le i hi)
    hroot_le
  -- Combine with the Proposition 4.5(2) one-edge sum (`L^{-6.2} ≤ L^{-5.2}` for `L ≥ 1`)!
  have hL_dec : L ^ (-(5.2 : ℝ) - 1) ≤ L ^ (-(5.2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hone_le : ∑ i ∈ D_dyads, diff_TA i / d₀ i ≤ C_one * X * Y * L ^ (-(5.2 : ℝ)) := by
    calc
      ∑ i ∈ D_dyads, diff_TA i / d₀ i ≤ C_one * X * Y * L ^ (-(5.2 : ℝ) - 1) := hone_edge
      _ ≤ C_one * X * Y * L ^ (-(5.2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hL_dec (by positivity)
  calc
    ∑ i ∈ D_dyads, pair_T i / d₀ i
        ≤ ∑ i ∈ D_dyads, (pair_A i / d₀ i + diff_TA i / d₀ i) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          rw [← add_div]
          exact div_le_div_of_nonneg_right (htri_TA i hi) (le_of_lt (hd₀_pos i hi))
    _ = (∑ i ∈ D_dyads, pair_A i / d₀ i) + (∑ i ∈ D_dyads, diff_TA i / d₀ i) :=
          Finset.sum_add_distrib
    _ ≤ (C_d * C_Δ * C_f ^ (2 - (1 : ℝ) / (R : ℝ)) * C_F ^ ((1 : ℝ) / (2 * (R : ℝ)))) *
          X * Y * L ^ (-(5.2 : ℝ)) + C_one * X * Y * L ^ (-(5.2 : ℝ)) :=
          add_le_add hA_sum hone_le
    _ = _ := by dsimp only [C_F]; ring

end RootToIntegral2R

/-!
## Axiom Audit
-/
#print axioms RootToIntegral2R.tau'_ratio_strictMono_and_lip
#print axioms RootToIntegral2R.boundarySlices_distZ_mono_subinterval_le
#print axioms RootToIntegral2R.boundaryCubes_tau'_ratio_goodState_le
#print axioms RootToIntegral2R.boundaryCubes_walk_region_le
#print axioms RootToIntegral2R.walkH_eq_sum_reps
#print axioms RootToIntegral2R.walk_subset_prod_cor32
#print axioms RootToIntegral2R.walk_root_to_integral_2R_single
#print axioms RootToIntegral2R.root_to_integral_2R_concrete
#print axioms RootToIntegral2R.discharge_hroot_le_omega27
#print axioms RootToIntegral2R.conservative_minor_arc_RE1_omega27_concrete
