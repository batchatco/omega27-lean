import Proposition44Discharged
import ConcreteOmega27AnalyticIngredients

/-!
# Concrete Active Dyad Instantiation at `K = 26` (`Ω(N - p) = 27`)

This module instantiates one concrete active dyad `D := concreteOmega27Dyad ...` directly from the
manuscript's definitions (`paper/main.tex` §1.1 & §4), proves its `Omega27DyadAt` and
`Omega27DyadAnalytic` obligations, resolves the `Z_box` / `hdet_card` boundary via `filterZBox`,
and wires the result into Proposition 4.4 and the single-dyad operator root-sum theorem:

1. **Section 1 — `filterZBox` Boundary Bridge (`DyadOperatorData.filterZBox`):**
   - On the manuscript's $p_3$-independent union box `concreteZBox N U V`, global determinant fibers
     `det2 z z' = m` grow with `U V / N`, whereas for each fixed `p3 ∈ box3` the active slice
     `Z_box(p3) := Z_box.filter (fun z => refPositionOK N U V z p3)` contains `(1, 0)` and satisfies
     `hdet_card` with `C_det = 16` via `card_det2_eq_of_refPositionOK_le_16`.
   - Proves `(D.filterZBox p3 hp3).M_ref_walk R p3 = D.M_ref_walk R p3` and equality of `b_norm_sq`,
     bridging per-`p3` Proposition 4.4 directly back to the unfiltered $p_3$-independent dyad `D`.

2. **Section 2 — Concrete `Z_box`, Bézout `w_comp`, and LWW `(4.26)–(4.27)` Good-State Data:**
   - Concrete relative lattice box `concreteZBox N U V` capturing every primitive `z` with
     `refPositionOK N U V z p3` (`p3 ∈ box3`), paired with the exact Bézout complement
     `concreteWComp (h, k) = (-Int.gcdB h k, Int.gcdA h k)` (`det2 z (concreteWComp z) = 1`).
   - Concrete permutation-invariant `concreteGoodStateData` (`Dset`, `Lmax = ⌊Y^(1/5)⌋₊`,
     `ε₀ = Y^(-7/10)`, `DZ`, `Tf`, exact probability weights `wI` with `∑ wI = 1`, `δI`, `ηI`),
     together with the explicit LWW `(4.31)` Lebesgue exceptional-measure theorem
     `concreteGoodStateData_badSet_volume_le`.

3. **Section 3 — Concrete `K = 26` Active Dyad & Verification of `Omega27DyadAt` / `Omega27DyadAnalytic`:**
   - Instantiates `concreteOmega27ScalingConstants` and `concreteOmega27Dyad` using
     `ConcreteOmega27AnalyticIngredients` (Mertens punctured bands `omega27Band`, smooth cutoffs
     `concretePsi0`/`concretePsi1`, Schwartz Fourier transform `concretePsi1Hat`, and symmetric
     major/minor-arc kernel `concreteKarc`).
   - Proves `concreteOmega27Dyad_at` (`Omega27DyadAt`) and `concreteOmega27Dyad_analytic_at_p3`
     (`Omega27DyadAnalytic` on every `D.filterZBox p3 hp3`).

4. **Section 4 — Discharged Concrete Proposition 4.4 & End-to-End Operator Root-Sum Theorem:**
   - `concreteOmega27Dyad_proposition44`: unconditional pointwise return-moment bound
     `|D.M_ref_walk (concreteR L) p3| ≤ (3 + b_norm_sq) * L ^ (-(2 * R * 5.75))` on `box3`.
   - `concreteOmega27Dyad_operator_root_sum`: end-to-end single-dyad reflected operator root-sum
     bound for the concrete, $p_3$-independent `concreteOmega27Dyad`.
-/

namespace ConcreteOmega27Dyad

open scoped BigOperators InnerProductSpace
open Finset Real MeasureTheory
open ConcreteOmega27AnalyticIngredients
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

/-! ## Section 1: `filterZBox` Boundary Bridge -/

section FilterZBoxBridge

/-- The root `(1, 0)` satisfies `refPositionOK N U V (1, 0) p3` for every `p3 ∈ box3`. -/
lemma refPositionOK_root {N U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    {p3 : ℝ × ℝ × ℝ} (hp3 : p3 ∈ box3) :
    refPositionOK N U V (1, 0) p3 := by
  rcases hp3 with ⟨⟨hs1, hs16⟩, ⟨ht1, ht2⟩, _⟩
  have htau : tau' p3.2.2 (1, 0) = 1 := by unfold tau'; simp
  unfold refPositionOK
  rw [htau]
  simp only [mul_one, Int.cast_zero, mul_zero, zero_div, add_zero]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Restricting `D.Z_box` to the `p3`-admissible slice `{z ∈ D.Z_box | refPositionOK N U V z p3}`.
Every non-`Z_box` field (`P_band`, `V_band`, `PrimeElt`, `PrimeList`, `σ`, `eta'`, `ψ₀`, `ψ₁`,
`K_arc`, `gd_at`) is definitionally identical to `D`. -/
def filterZBox {K J : ℕ} (D : DyadOperatorData K J) (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) :
    DyadOperatorData K J := by
  classical
  exact
    { N := D.N
      hN_pos := D.hN_pos
      U := D.U
      V := D.V
      d₀ := D.d₀
      Y := D.Y
      ρ := D.ρ
      hU_pos := D.hU_pos
      hV_pos := D.hV_pos
      hd₀_pos := D.hd₀_pos
      hY_pos := D.hY_pos
      hρ0 := D.hρ0
      hρ1 := D.hρ1
      P_band := D.P_band
      hP_prime := D.hP_prime
      hP_copN := D.hP_copN
      hP_disj := D.hP_disj
      V_band := D.V_band
      hV_band_pos := D.hV_band_pos
      Z_box := D.Z_box.filter (fun z => refPositionOK (D.N : ℝ) D.U D.V z p3)
      hZ_root := Finset.mem_filter.mpr ⟨D.hZ_root, refPositionOK_root D.hU_pos D.hV_pos hp3⟩
      hZ_prim := fun z hz => D.hZ_prim z (Finset.mem_filter.mp hz).1
      w_comp := D.w_comp
      hw_det := fun z hz => D.hw_det z (Finset.mem_filter.mp hz).1
      ψ₀ := D.ψ₀
      ψ₁ := D.ψ₁
      K_arc := D.K_arc
      gd_at := D.gd_at }

/-- Canonical injection of states from `filterZBox D p3 hp3` into `D`. -/
def filterZBoxEmbState {K J : ℕ} (D : DyadOperatorData K J) (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3)
    (s : (filterZBox D p3 hp3).State) : D.State :=
  (⟨s.1.1, by classical exact (Finset.mem_filter.mp s.1.2).1⟩, s.2)

lemma filterZBoxEmbState_injective {K J : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) :
    Function.Injective (filterZBoxEmbState D p3 hp3) := by
  intro s₁ s₂ h
  have h1 : s₁.1.1 = s₂.1.1 := congrArg (fun x : D.State => x.1.1) h
  have h2 : s₁.2 = s₂.2 := congrArg (fun x : D.State => x.2) h
  exact Prod.ext (Subtype.ext h1) h2

/-- Canonical injection of walks from `filterZBox D p3 hp3` into `D`. -/
def filterZBoxEmbWalk {K J R : ℕ} (D : DyadOperatorData K J) (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3)
    (γ : Fin (2 * R + 1) → (filterZBox D p3 hp3).State) : Fin (2 * R + 1) → D.State :=
  fun j => filterZBoxEmbState D p3 hp3 (γ j)

lemma filterZBoxEmbWalk_injective {K J R : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) :
    Function.Injective (filterZBoxEmbWalk (R := R) D p3 hp3) := by
  intro γ₁ γ₂ h
  funext j
  exact filterZBoxEmbState_injective D p3 hp3 (congrFun h j)

lemma filterZBox_pureGeomKernel_eq {K J : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) (s t : (filterZBox D p3 hp3).State) :
    (filterZBox D p3 hp3).pureGeomKernel s t =
      D.pureGeomKernel (filterZBoxEmbState D p3 hp3 s) (filterZBoxEmbState D p3 hp3 t) := rfl

lemma filterZBox_symGeomKernel_eq {K J : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) (s t : (filterZBox D p3 hp3).State) :
    (filterZBox D p3 hp3).symGeomKernel s t =
      D.symGeomKernel (filterZBoxEmbState D p3 hp3 s) (filterZBoxEmbState D p3 hp3 t) := rfl

lemma filterZBox_walkWeight_eq {K J R : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) (γ : Fin (2 * R + 1) → (filterZBox D p3 hp3).State) :
    (filterZBox D p3 hp3).walkWeight γ = D.walkWeight (filterZBoxEmbWalk D p3 hp3 γ) := rfl

lemma filterZBox_walkDListed_eq {K J R : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) (γ : Fin (2 * R + 1) → (filterZBox D p3 hp3).State) :
    (filterZBox D p3 hp3).walkDListed γ = D.walkDListed (filterZBoxEmbWalk D p3 hp3 γ) := rfl

lemma filterZBox_walkS0_eq {K J R : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) (γ : Fin (2 * R + 1) → (filterZBox D p3 hp3).State) :
    (filterZBox D p3 hp3).walkS0 γ = D.walkS0 (filterZBoxEmbWalk D p3 hp3 γ) := rfl

lemma filterZBox_walkUp_eq {K J R : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) (γ : Fin (2 * R + 1) → (filterZBox D p3 hp3).State) :
    (filterZBox D p3 hp3).walkUp γ = D.walkUp (filterZBoxEmbWalk D p3 hp3 γ) := rfl

lemma filterZBox_walkZ_eq {K J R : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) (γ : Fin (2 * R + 1) → (filterZBox D p3 hp3).State) :
    (filterZBox D p3 hp3).walkZ γ = D.walkZ (filterZBoxEmbWalk D p3 hp3 γ) := rfl

lemma filterZBox_walkG_eq {K J R : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) (γ : Fin (2 * R + 1) → (filterZBox D p3 hp3).State)
    (q3 : ℝ × ℝ × ℝ) :
    (filterZBox D p3 hp3).walkG γ q3 ↔ D.walkG (filterZBoxEmbWalk D p3 hp3 γ) q3 := Iff.rfl

/-- **Exact `M_ref_walk` Equality under `filterZBox`:**
filtering `D.Z_box` to the `p3`-admissible slice `{z | refPositionOK N U V z p3}` leaves
`M_ref_walk R p3` unchanged, because every nonzero walk in `D.M_ref_walk R p3` satisfies
`D.walkG γ p3` and hence has every vertex in the `p3`-admissible slice! -/
theorem filterZBox_M_ref_walk_eq {K J : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) (R : ℕ) :
    (filterZBox D p3 hp3).M_ref_walk R p3 = D.M_ref_walk R p3 := by
  classical
  let D' := filterZBox D p3 hp3
  -- Restrict both sums to walks satisfying `walkG · p3`.
  have hL : D'.M_ref_walk R p3 =
      ∑ γ ∈ (D'.consistentWalks R).filter (fun γ => D'.walkG γ p3),
        D'.walkWeight γ * D'.walkDListed γ *
          (1 / ∏ p' ∈ (D'.walkS0 γ).primeFactors, ((p' : ℝ) + 1)) *
          (∏ q ∈ D'.walkUp γ, (1 - walkExpH (D'.walkZ γ) (vertexMult R) D'.ρ q)) := by
    unfold DyadOperatorData.M_ref_walk
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    by_cases hG : D'.walkG γ p3 <;> simp [hG]
  have hR : D.M_ref_walk R p3 =
      ∑ γ ∈ (D.consistentWalks R).filter (fun γ => D.walkG γ p3),
        D.walkWeight γ * D.walkDListed γ *
          (1 / ∏ p' ∈ (D.walkS0 γ).primeFactors, ((p' : ℝ) + 1)) *
          (∏ q ∈ D.walkUp γ, (1 - walkExpH (D.walkZ γ) (vertexMult R) D.ρ q)) := by
    unfold DyadOperatorData.M_ref_walk
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    by_cases hG : D.walkG γ p3 <;> simp [hG]
  rw [hL, hR]
  refine Finset.sum_bij (fun γ _ => filterZBoxEmbWalk D p3 hp3 γ) ?_ ?_ ?_ ?_
  · intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hcons, hG⟩
    rcases Finset.mem_filter.mp hcons with ⟨hclosed, hline⟩
    rcases Finset.mem_filter.mp hclosed with ⟨_, h0, hlast⟩
    have h0' : filterZBoxEmbWalk D p3 hp3 γ 0 ∈ D.rootFiber := by
      simp only [DyadOperatorData.rootFiber, Finset.mem_filter, Finset.mem_univ, true_and] at h0 ⊢
      exact h0
    have hlast' : filterZBoxEmbWalk D p3 hp3 γ (Fin.last (2 * R)) ∈ D.rootFiber := by
      simp only [DyadOperatorData.rootFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hlast ⊢
      exact hlast
    have hclosed' : filterZBoxEmbWalk D p3 hp3 γ ∈ D.allClosedWalks R :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0', hlast'⟩
    have hline' : D.isLineConsistent (filterZBoxEmbWalk D p3 hp3 γ) := hline
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hclosed', hline'⟩, hG⟩
  · intro γ₁ _ γ₂ _ h; exact filterZBoxEmbWalk_injective D p3 hp3 h
  · intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hcons, hG⟩
    rcases Finset.mem_filter.mp hcons with ⟨hclosed, hline⟩
    rcases Finset.mem_filter.mp hclosed with ⟨_, h0, hlast⟩
    have href : ∀ j : Fin (2 * R + 1), refPositionOK (D.N : ℝ) D.U D.V (γ j).1.1 p3 := hG.1
    let γ' : Fin (2 * R + 1) → D'.State := fun j =>
      (⟨(γ j).1.1, Finset.mem_filter.mpr ⟨(γ j).1.2, href j⟩⟩, (γ j).2)
    have hemb : filterZBoxEmbWalk D p3 hp3 γ' = γ := by
      funext j
      exact Prod.ext (Subtype.ext rfl) rfl
    refine ⟨γ', ?_, hemb⟩
    have h0' : γ' 0 ∈ D'.rootFiber := by
      simp only [DyadOperatorData.rootFiber, Finset.mem_filter, Finset.mem_univ, true_and] at h0 ⊢
      exact h0
    have hlast' : γ' (Fin.last (2 * R)) ∈ D'.rootFiber := by
      simp only [DyadOperatorData.rootFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hlast ⊢
      exact hlast
    have hclosed' : γ' ∈ D'.allClosedWalks R :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0', hlast'⟩
    have hline' : D'.isLineConsistent γ' := hline
    have hG' : D'.walkG γ' p3 := hG
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hclosed', hline'⟩, hG'⟩
  · intro γ _; rfl

/-- Exact equality of `b_norm_sq` under `filterZBox` (both root fibers sit at `z = (1, 0)`). -/
theorem filterZBox_b_norm_sq_eq {K J : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) (R : ℕ) :
    let D' := filterZBox D p3 hp3
    let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
    let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
    let bp'' : D'.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D'.eta' R j) / ((p.1 : ℝ) + 1)
    let ν' : D'.PrimeElt → ℝ := fun p => ((D'.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp'' p)⁻¹
    (∑ s ∈ D'.rootFiber, ∏ p ∈ stateList D' s, ν' p) =
      (∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p) := by
  classical
  dsimp only
  let D' := filterZBox D p3 hp3
  refine Finset.sum_bij (fun s _ => filterZBoxEmbState D p3 hp3 s) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [DyadOperatorData.rootFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs
  · intro s₁ _ s₂ _ h; exact filterZBoxEmbState_injective D p3 hp3 h
  · intro s hs
    have hs10 : s.1.1 = (1, 0) := (Finset.mem_filter.mp hs).2
    let s' : D'.State := (⟨(1, 0), D'.hZ_root⟩, s.2)
    refine ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
    exact Prod.ext (Subtype.ext hs10.symm) rfl
  · intro s _; rfl

/-- Every vertex of `filterZBox D p3 hp3` automatically satisfies `refPositionOK` at `p3`. -/
lemma filterZBox_refPositionOK {K J : ℕ} (D : DyadOperatorData K J)
    (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) :
    ∀ z ∈ (filterZBox D p3 hp3).Z_box, refPositionOK (D.N : ℝ) D.U D.V z p3 := by
  classical
  intro z hz
  exact (Finset.mem_filter.mp hz).2

end FilterZBoxBridge

/-! ## Section 2: Concrete `Z_box`, Bézout `w_comp`, and LWW `(4.26)–(4.27)` Good-State Data -/

section ConcreteBoxAndGoodState

/-- The manuscript's concrete $p_3$-independent primitive lattice box (`paper/main.tex` §4.2):
contains every primitive `z = (h, k)` satisfying `refPositionOK N U V z p3` for any `p3 ∈ box3`. -/
def concreteZBox (N : ℕ) (U V : ℝ) : Finset (ℤ × ℤ) :=
  let Kmax : ℤ := (Nat.floor (544 * U * V / (N : ℝ)) : ℤ)
  let Hmax : ℤ := 16 + Kmax
  ((Finset.Icc (-Hmax) Hmax) ×ˢ (Finset.Icc (-Kmax) Kmax)).filter (fun z => Int.gcd z.1 z.2 = 1)

lemma mem_concreteZBox_root (N : ℕ) (U V : ℝ) : (1, 0) ∈ concreteZBox N U V := by
  unfold concreteZBox
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by decide⟩

lemma concreteZBox_prim {N : ℕ} {U V : ℝ} {z : ℤ × ℤ} (hz : z ∈ concreteZBox N U V) :
    Int.gcd z.1 z.2 = 1 :=
  (Finset.mem_filter.mp hz).2

/-- Every primitive integer vector `z` satisfying `refPositionOK N U V z p3` at any `p3 ∈ box3`
lies inside `concreteZBox N U V`. -/
theorem mem_concreteZBox_of_refPositionOK {N : ℕ} (hN : 1 ≤ N) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    {p3 : ℝ × ℝ × ℝ} (hp3 : p3 ∈ box3) {z : ℤ × ℤ} (hprim : Int.gcd z.1 z.2 = 1)
    (href : refPositionOK (N : ℝ) U V z p3) :
    z ∈ concreteZBox N U V := by
  rcases hp3 with ⟨⟨hs1, hs16⟩, ⟨ht1, ht2⟩, ⟨hr0, hr1⟩⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbd := cG_N_coord_bounds hN_pos hU hV
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨hr0, le_of_lt hr1⟩ href.1 href.2
  have hk_nat : z.2.natAbs ≤ Nat.floor (544 * U * V / (N : ℝ)) := by
    apply Nat.le_floor
    have hcast : (z.2.natAbs : ℝ) = |(z.2 : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [hcast]
    exact hbd.2.1
  have hk_int : |z.2| ≤ (Nat.floor (544 * U * V / (N : ℝ)) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hk_nat
  have hh_int : |z.1| ≤ 16 + (Nat.floor (544 * U * V / (N : ℝ)) : ℤ) := by
    have h1 : (|z.1| : ℝ) ≤ 16 + (|z.2| : ℝ) := by
      simpa [Int.cast_abs] using hbd.2.2
    have h2 : |z.1| ≤ 16 + |z.2| := by exact_mod_cast h1
    omega
  unfold concreteZBox
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨abs_le.mp hh_int, abs_le.mp hk_int⟩, hprim⟩

/-- Explicit Bézout unimodular complement `w_comp (h, k) = (-Int.gcdB h k, Int.gcdA h k)`. -/
def concreteWComp (z : ℤ × ℤ) : ℤ × ℤ :=
  (-Int.gcdB z.1 z.2, Int.gcdA z.1 z.2)

lemma det2_concreteWComp {z : ℤ × ℤ} (hprim : Int.gcd z.1 z.2 = 1) :
    det2 z (concreteWComp z) = 1 := by
  unfold det2 concreteWComp
  dsimp only
  have h := Int.gcd_eq_gcd_ab z.1 z.2
  rw [hprim] at h
  rw [mul_neg, sub_neg_eq_add, ← h]
  rfl

/-- Disjoint-band product injectivity: for any subset `Jset ⊆ Fin 26` and pairwise disjoint
prime bands `omega27Band N L`, the product map `a ↦ ∏ i ∈ Jset, a i` is injective on band choices. -/
lemma prod_omega27Band_injective {N : ℕ} {L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (Jset : Finset (Fin 26)) :
    Set.InjOn
      (fun a : {i : Fin 26 // i ∈ Jset} → ℕ =>
        ((∏ i : {i : Fin 26 // i ∈ Jset}, a i : ℕ) : ℤ))
      (Fintype.piFinset (fun i : {i : Fin 26 // i ∈ Jset} => omega27Band N L i.1) : Set _) := by
  intro a ha b hb heq
  have heqN : ∏ i : {i : Fin 26 // i ∈ Jset}, a i = ∏ i : {i : Fin 26 // i ∈ Jset}, b i := by
    dsimp only at heq
    exact_mod_cast heq
  funext i
  have ha_mem : a i ∈ omega27Band N L i.1 := (Fintype.mem_piFinset.mp ha) i
  have ha_pr : Nat.Prime (a i) := (mem_omega27Band_iff.mp ha_mem).1
  have hdvd : a i ∣ ∏ j : {i : Fin 26 // i ∈ Jset}, b j := by
    rw [← heqN]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rcases ha_pr.prime.dvd_finset_prod_iff _ |>.mp hdvd with ⟨j, _, hdvd_j⟩
  have hb_mem : b j ∈ omega27Band N L j.1 := (Fintype.mem_piFinset.mp hb) j
  have hb_pr : Nat.Prime (b j) := (mem_omega27Band_iff.mp hb_mem).1
  have haeq : a i = b j := (Nat.prime_dvd_prime_iff_eq ha_pr hb_pr).mp hdvd_j
  have hij : i.1 = j.1 := by
    by_contra hne
    exact Finset.disjoint_left.mp (hP_disj hne) ha_mem (haeq ▸ hb_mem)
  have hij' : i = j := Subtype.ext hij
  subst hij'
  exact haeq

/-- Concrete `(4.26)` omitted-prime divisor set `Dset` for an unordered prime set `S : Finset ℕ`. -/
def concreteDset (N : ℕ) (L : ℝ) (S : Finset ℕ) : Finset ℤ :=
  (Fintype.piFinset (fun i : Fin 26 => S ∩ omega27Band N L i)).image
    (fun choice => ((∏ i : Fin 26, ∏ q ∈ (S ∩ omega27Band N L i).erase (choice i), q : ℕ) : ℤ))

lemma concreteDset_ne_zero (N : ℕ) (L : ℝ) (S : Finset ℕ) :
    ∀ d ∈ concreteDset N L S, d ≠ 0 := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨choice, _, rfl⟩
  have hpos : 0 < ∏ i : Fin 26, ∏ q ∈ (S ∩ omega27Band N L i).erase (choice i), q := by
    refine Finset.prod_pos (fun i _ => Finset.prod_pos (fun q hq => ?_))
    have hq_band : q ∈ omega27Band N L i := (Finset.mem_inter.mp (Finset.mem_erase.mp hq).2).2
    exact (mem_omega27Band_iff.mp hq_band).1.pos
  exact_mod_cast (ne_of_gt hpos)

lemma concreteDset_card_le (N : ℕ) (L : ℝ) (S : Finset ℕ) {J : ℕ}
    (hcard : ∀ i : Fin 26, (S ∩ omega27Band N L i).card ≤ J + 1) :
    (concreteDset N L S).card ≤ (J + 1) ^ 26 := by
  calc
    (concreteDset N L S).card
        ≤ (Fintype.piFinset (fun i : Fin 26 => S ∩ omega27Band N L i)).card := Finset.card_image_le
    _ = ∏ i : Fin 26, (S ∩ omega27Band N L i).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin 26, (J + 1) := Finset.prod_le_prod' (fun i _ => hcard i)
    _ = (J + 1) ^ 26 := by simp

/-- Concrete `(4.27)` bad-pair product set `DZ I` for `I ⊆ Fin 26`. -/
def concreteDZ (N : ℕ) (L : ℝ) (S : Finset ℕ) (I : Finset (Fin 26)) : Finset ℤ :=
  if hI : I.Nonempty then
    let I_rest : Finset (Fin 26) := I.erase (I.max' hI)
    (concreteDset N L S ×ˢ
      Fintype.piFinset (fun i : {i : Fin 26 // i ∈ I_rest} => omega27Band N L i.1)).image
      (fun p => p.1 * ((∏ i : {i : Fin 26 // i ∈ I_rest}, p.2 i : ℕ) : ℤ))
  else ∅

/-- Concrete `(4.27)` free-band product set `Tf I` for `I ⊆ Fin 26`. -/
def concreteTf (N : ℕ) (L : ℝ) (I : Finset (Fin 26)) : Finset ℤ :=
  (Fintype.piFinset (fun i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I} =>
      omega27Band N L i.1)).image
    (fun a => ((∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, a i : ℕ) : ℤ))

/-- Concrete `(4.27)` exact probability weight `wI I t = ∏_{i ∉ I} (V_i^N * a_i)⁻¹` on `t = ∏ a_i ∈ Tf I`. -/
def concreteWI (N : ℕ) (L : ℝ) (I : Finset (Fin 26)) (t : ℤ) : ℝ := by
  classical
  exact if ht : t ∈ concreteTf N L I then
    let a := Classical.choose (Finset.mem_image.mp ht)
    ∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I},
      (omega27BandMass N L i.1 * (a i : ℝ))⁻¹
  else 0

lemma concreteWI_apply {N : ℕ} {L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (I : Finset (Fin 26))
    (a : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I} → ℕ)
    (ha : a ∈ Fintype.piFinset (fun i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I} =>
      omega27Band N L i.1)) :
    concreteWI N L I ((∏ i, a i : ℕ) : ℤ) =
      ∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I},
        (omega27BandMass N L i.1 * (a i : ℝ))⁻¹ := by
  classical
  have ht : ((∏ i, a i : ℕ) : ℤ) ∈ concreteTf N L I := Finset.mem_image.mpr ⟨a, ha, rfl⟩
  unfold concreteWI
  rw [dif_pos ht]
  have hspec := Classical.choose_spec (Finset.mem_image.mp ht)
  have heq : Classical.choose (Finset.mem_image.mp ht) = a :=
    prod_omega27Band_injective hP_disj ((Finset.univ : Finset (Fin 26)) \ I) hspec.1 ha hspec.2
  rw [heq]

lemma concreteWI_sum_eq_one {N : ℕ} {L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (I : Finset (Fin 26)) :
    ∑ t ∈ concreteTf N L I, concreteWI N L I t = 1 := by
  classical
  let Jset : Finset (Fin 26) := (Finset.univ : Finset (Fin 26)) \ I
  unfold concreteTf
  rw [Finset.sum_image (fun a ha b hb h => prod_omega27Band_injective hP_disj Jset ha hb h)]
  have hcongr :
      (∑ a ∈ Fintype.piFinset (fun i : {i : Fin 26 // i ∈ Jset} => omega27Band N L i.1),
          concreteWI N L I ((∏ i, a i : ℕ) : ℤ)) =
      ∑ a ∈ Fintype.piFinset (fun i : {i : Fin 26 // i ∈ Jset} => omega27Band N L i.1),
          ∏ i : {i : Fin 26 // i ∈ Jset}, (omega27BandMass N L i.1 * (a i : ℝ))⁻¹ :=
    Finset.sum_congr rfl (fun a ha => concreteWI_apply hP_disj I a ha)
  have hprod_sum :
      (∏ i : {i : Fin 26 // i ∈ Jset}, ∑ q ∈ omega27Band N L i.1, (omega27BandMass N L i.1 * (q : ℝ))⁻¹) =
      ∑ a ∈ Fintype.piFinset (fun i : {i : Fin 26 // i ∈ Jset} => omega27Band N L i.1),
        ∏ i : {i : Fin 26 // i ∈ Jset}, (omega27BandMass N L i.1 * (a i : ℝ))⁻¹ :=
    Finset.prod_univ_sum (t := fun i : {i : Fin 26 // i ∈ Jset} => omega27Band N L i.1)
      (f := fun i q => (omega27BandMass N L i.1 * (q : ℝ))⁻¹)
  rw [hcongr, ← hprod_sum]
  refine Finset.prod_eq_one (fun i _ => ?_)
  have hmul :
      (∑ q ∈ omega27Band N L i.1, (omega27BandMass N L i.1 * (q : ℝ))⁻¹) =
        (omega27BandMass N L i.1)⁻¹ * (∑ q ∈ omega27Band N L i.1, (q : ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => by rw [mul_inv])
  rw [hmul]
  exact inv_mul_cancel₀ (ne_of_gt (hV_pos i.1))

/-- Concrete `(4.27)` spacing parameter `δ_I = 100 * exp(-L^{a_{i_*}})` (`paper/main.tex` §4.4). -/
def concreteDeltaI (L : ℝ) (I : Finset (Fin 26)) : ℝ :=
  if hI : I.Nonempty then 100 * Real.exp (-(L ^ omega27BandExp (I.max' hI))) else 0

/-- Concrete `(4.27)` Markov threshold `η_I = exp(-L^{a_{i_*}} / 4)` (`paper/main.tex` §4.4). -/
def concreteEtaI (L : ℝ) (I : Finset (Fin 26)) : ℝ :=
  if hI : I.Nonempty then Real.exp (-(L ^ omega27BandExp (I.max' hI)) / 4) else 1

/-- **Concrete LWW `(4.26)–(4.27)` Good-State Data** for the manuscript's 26 punctured bands:
permutation-invariant (depends only on the unordered prime set `S : Finset ℕ`), with
`Lmax = ⌊Y^(1/5)⌋₊`, `ε₀ = Y^(-7/10)`, exact `DZ`, `Tf`, `wI` (`∑ wI = 1`), `δI`, and `ηI`. -/
def concreteGoodStateData (N : ℕ) (L Y : ℝ)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y)
    (S : Finset ℕ) : GoodStateData 26 where
  Dset := concreteDset N L S
  hD0 := concreteDset_ne_zero N L S
  Lmax := Nat.floor (Y ^ ((1 : ℝ) / 5))
  ε₀ := Y ^ (-(7 : ℝ) / 10)
  hε₀ := le_of_lt (Real.rpow_pos_of_pos hY _)
  DZ := concreteDZ N L S
  Tf := concreteTf N L
  hTf0 := by
    intro I t ht
    rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
    have hpos : 0 < ∏ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}, a i := by
      refine Finset.prod_pos (fun i _ => ?_)
      exact (mem_omega27Band_iff.mp ((Fintype.mem_piFinset.mp ha) i)).1.pos
    exact_mod_cast (ne_of_gt hpos)
  wI := concreteWI N L
  hw_nn := by
    intro I t ht
    rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
    rw [concreteWI_apply hP_disj I a ha]
    refine Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (mul_nonneg (le_of_lt (hV_pos i.1)) (Nat.cast_nonneg _)))
  hw_sum := fun I => le_of_eq (concreteWI_sum_eq_one hP_disj hV_pos I)
  δI := concreteDeltaI L
  hδI := fun I => by
    unfold concreteDeltaI; split_ifs
    · positivity
    · exact le_rfl
  ηI := concreteEtaI L
  hηI := fun I => by
    unfold concreteEtaI; split_ifs
    · exact Real.exp_pos _
    · exact zero_lt_one

/-- **LWW `(4.31)` Concrete Exceptional-Measure Bound:**
for all sufficiently large `L` (explicitly `L ≥ L₀`), every active state `S` with `≤ J + 1 ≤ 2 L^0.495`
primes per band satisfies the exact LWW `(4.31)` Lebesgue measure bound
`volume (gd.badSet) ≤ 2 (J + 1)^26 Y^(-1/2) + (2^26 - 1) exp(-L^0.001 / 2)`. -/
theorem concreteGoodStateData_badSet_volume_le :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N J : ℕ} {L Y : ℝ}
        (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
        (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
        (hY : 0 < Y), L₀ ≤ L → ((J + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ) →
        ∀ (S : Finset ℕ), (∀ i : Fin 26, (S ∩ omega27Band N L i).card ≤ J + 1) →
        volume (concreteGoodStateData N L Y hP_disj hV_pos hY S).badSet ≤
          ENNReal.ofReal
            (2 * ((J + 1 : ℝ) ^ 26) * Y ^ (-(1 : ℝ) / 2) +
              ((2 ^ 26 - 1 : ℕ) : ℝ) * Real.exp (-(L ^ (0.001 : ℝ)) / 2)) := by
  -- Need: (1) `17 ≤ L ^ (1/27000)` for `good_state_430_omega27_spacing`,
  --       (2) `log 200 + 52 * log (2 * L^0.495) ≤ L^0.001 / 4` (Wait: `4 * S_prev ≤ L_*/4`, so
  --           let's check `good_state_430_exponent_bound` requires `log 200 + 2 log C_I + 4 S_prev ≤ L_*/4`!
  --           Wait: `4 S_prev` uses `t ≥ 17` giving `4 S_prev ≤ L_*/4` only with NO room left for `log 200 + 2 log C_I`!
  --           Use `t ≥ 33` instead: `4 S_prev ≤ L_*/8` and `log 200 + 2 log C_I ≤ L_*/8`!)
  let L₁ : ℝ := (33 : ℝ) ^ (27000 : ℕ)
  -- For `log 200 + 52 * log (2 * L^0.495) ≤ L^0.001 / 8`:
  -- Note `log 200 + 52 * log 2 + 52 * 0.495 * log L ≤ 100 + 26 * log L ≤ 100 + 26 * 2000 * L^0.0005`
  -- ≤ `(100 + 52000) * L^0.0005 = 52100 * L^0.0005 ≤ L^0.001 / 8` once `L^0.0005 ≥ 8 * 52100 = 416800`!
  let L₂ : ℝ := (416800 : ℝ) ^ (2000 : ℕ)
  let L₀ : ℝ := max L₁ L₂
  have hL₀_2 : 2 ≤ L₀ := by
    have h1 : (2 : ℝ) ≤ (33 : ℝ) ^ (27000 : ℕ) :=
      (by norm_num : (2 : ℝ) ≤ 33 ^ 1).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact h1.trans (le_max_left _ _)
  refine ⟨L₀, hL₀_2, ?_⟩
  intro N J L Y hP_disj hV_pos hY hL hJ S hS_card
  have hL_ge1 : 1 ≤ L := by linarith [le_trans hL₀_2 hL]
  have hL_gt1 : 1 < L := by linarith [le_trans hL₀_2 hL]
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
  -- Bound the `(4.26)` bad set `B₀` via `volume_bad_428_bound`.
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
  -- Bound each `(4.27)` bad set `B_I` for nonempty `I` via `volume_bad_427_le` + `good_state_430_exponent_bound`.
  have hBI : ∀ I ∈ (Finset.univ : Finset (Finset (Fin 26))).erase ∅,
      volume {r ∈ Set.Ico (0 : ℝ) 1 |
        ENNReal.ofReal ((concreteGoodStateData N L Y hP_disj hV_pos hY S).ηI I) ≤
          FI_ennreal ((concreteGoodStateData N L Y hP_disj hV_pos hY S).DZ I)
            ((concreteGoodStateData N L Y hP_disj hV_pos hY S).Tf I)
            ((concreteGoodStateData N L Y hP_disj hV_pos hY S).wI I)
            ((concreteGoodStateData N L Y hP_disj hV_pos hY S).δI I) r} ≤
        ENNReal.ofReal (Real.exp (-(L ^ (0.001 : ℝ)) / 2)) := by
    intro I hI_mem
    have hI : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI_mem).1
    let gd := concreteGoodStateData N L Y hP_disj hV_pos hY S
    have hmark := volume_bad_427_le (gd.DZ I) (gd.Tf I) (gd.wI I) (gd.hδI I) (gd.hηI I)
      (gd.hTf0 I) (gd.hw_nn I) (gd.hw_sum I)
    refine hmark.trans (ENNReal.ofReal_le_ofReal ?_)
    -- Evaluate `δI`, `ηI`, and bound `(gd.DZ I).card ≤ (J + 1)^26 * exp(2 * S_prev)`.
    let i_star : Fin 26 := I.max' hI
    let L_star : ℝ := L ^ omega27BandExp i_star
    let u : ℕ → ℝ := fun k => L ^ ((0.001 : ℝ) + ((k + 1 : ℕ) : ℝ) / 27000)
    let S_prev : ℝ := ∑ k ∈ Finset.range i_star.1, u k
    have hLstar_eq : L_star = u i_star.1 := rfl
    have hDZ_card : ((gd.DZ I).card : ℝ) ≤ ((J + 1 : ℝ) ^ 26) * Real.exp (2 * S_prev) := by
      have hDZ_def : gd.DZ I = concreteDZ N L S I := rfl
      rw [hDZ_def]
      unfold concreteDZ
      rw [dif_pos hI]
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
              ∏ i : {i : Fin 26 // i ∈ I_rest}, (omega27Band N L i.1).card := by
          calc
            _ ≤ (concreteDset N L S ×ˢ
                Fintype.piFinset (fun i : {i : Fin 26 // i ∈ I_rest} => omega27Band N L i.1)).card :=
                Finset.card_image_le
            _ = (concreteDset N L S).card *
                (Fintype.piFinset (fun i : {i : Fin 26 // i ∈ I_rest} => omega27Band N L i.1)).card :=
                Finset.card_product _ _
            _ = _ := by rw [Fintype.card_piFinset]
        exact_mod_cast h1
      have hband_card : ∀ i : Fin 26, ((omega27Band N L i).card : ℝ) ≤ Real.exp (2 * L ^ omega27BandExp i) := by
        intro i
        have hsub : omega27Band N L i ⊆ Finset.Ioc 0 ⌊Real.exp (2 * L ^ omega27BandExp i)⌋₊ := by
          intro p hp
          have hm := mem_omega27Band_iff.mp hp
          exact Finset.mem_Ioc.mpr ⟨hm.1.pos, Nat.le_floor hm.2.2.2⟩
        have h1 : (omega27Band N L i).card ≤ ⌊Real.exp (2 * L ^ omega27BandExp i)⌋₊ := by
          calc
            (omega27Band N L i).card ≤ (Finset.Ioc 0 ⌊Real.exp (2 * L ^ omega27BandExp i)⌋₊).card :=
              Finset.card_le_card hsub
            _ = ⌊Real.exp (2 * L ^ omega27BandExp i)⌋₊ := by simp
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (le_of_lt (Real.exp_pos _)))
      have hprod_le :
          (∏ i : {i : Fin 26 // i ∈ I_rest}, ((omega27Band N L i.1).card : ℝ)) ≤
            Real.exp (2 * S_prev) := by
        have h1 : (∏ i : {i : Fin 26 // i ∈ I_rest}, ((omega27Band N L i.1).card : ℝ)) ≤
            ∏ i : {i : Fin 26 // i ∈ I_rest}, Real.exp (2 * L ^ omega27BandExp i.1) :=
          Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => hband_card i.1)
        rw [← Real.exp_sum] at h1
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have hsum_eq :
            (∑ i : {i : Fin 26 // i ∈ I_rest}, 2 * L ^ omega27BandExp i.1) =
              2 * ∑ i ∈ I_rest, u i.1 := by
          rw [Finset.mul_sum]
          exact Finset.sum_attach I_rest (fun i => 2 * L ^ omega27BandExp i)
        rw [hsum_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        -- Every `i ∈ I_rest` has `i.1 < i_star.1`, so `I_rest.image Fin.val ⊆ Finset.range i_star.1`!
        have himg_sub : I_rest.image Fin.val ⊆ Finset.range i_star.1 := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          rcases Finset.mem_erase.mp hi with ⟨hne, hiI⟩
          have hle : i ≤ i_star := Finset.le_max' I i hiI
          have hlt : i < i_star := lt_of_le_of_ne hle hne
          exact Finset.mem_range.mpr hlt
        calc
          ∑ i ∈ I_rest, u i.1
              = ∑ k ∈ I_rest.image Fin.val, u k := (Finset.sum_image (fun _ _ _ _ h => Fin.ext h)).symm
          _ ≤ ∑ k ∈ Finset.range i_star.1, u k :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => Real.rpow_nonneg (le_of_lt hL_pos) _)
      have hD_le : ((concreteDset N L S).card : ℝ) ≤ ((J + 1 : ℝ) ^ 26) := by
        exact_mod_cast concreteDset_card_le N L S hS_card
      exact hcard_nat.trans (mul_le_mul hD_le hprod_le (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity))
    -- Geometric spacing with factor `t = 33`: `(33 - 1) * S_prev ≤ L_star`, so `4 * S_prev ≤ L_star / 8`!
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
          rw [Finset.sum_range_succ]
          linarith
      have hk := hkey i_star.1 le_rfl
      have hu0 : 0 ≤ u 0 := Real.rpow_nonneg (le_of_lt hL_pos) _
      rw [hLstar_eq]
      linarith
    -- Log bound: `log 200 + 2 * log ((J + 1)^26) ≤ L_star / 8`!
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
          have h200' : (200 : ℝ) ≤ (10 : ℝ) ^ 4 / 24 := by norm_num
          have htay := Real.pow_div_factorial_le_exp (10 : ℝ) (by norm_num) 4
          have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
          rw [hfac] at htay; linarith
        calc
          Real.log 200 ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) h1
          _ = 10 := Real.log_exp 10
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have h1L0005 : (1 : ℝ) ≤ L ^ (0.0005 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
      have hL001 : (L ^ (0.0005 : ℝ)) * (L ^ (0.0005 : ℝ)) = L ^ (0.001 : ℝ) := by
        rw [← Real.rpow_add hL_pos]; norm_num
      have hL001_le_Lstar : L ^ (0.001 : ℝ) ≤ L_star :=
        Real.rpow_le_rpow_of_exponent_le hL_ge1 (le_of_lt (omega27BandExp_bounds i_star).1)
      have h52100 : 52100 * L ^ (0.0005 : ℝ) ≤ L ^ (0.001 : ℝ) / 8 := by
        have h1 : 8 * 52100 * L ^ (0.0005 : ℝ) ≤ L ^ (0.0005 : ℝ) * L ^ (0.0005 : ℝ) := by
          have : (8 * 52100 : ℝ) = 416800 := by norm_num
          rw [this]
          exact mul_le_mul_of_nonneg_right h416800 (Real.rpow_nonneg (le_of_lt hL_pos) _)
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
            Real.exp (-L_star / 4) := by
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hDZ_card 2) (by positivity))
        (le_of_lt (Real.exp_pos _))
    have hexp_bd := good_state_430_exponent_bound (C_I := (J + 1 : ℝ) ^ 26) (L_star := L_star)
      (S_prev := S_prev) (by positivity) (by linarith)
    have hLstar_ge : L ^ (0.001 : ℝ) ≤ L_star :=
      Real.rpow_le_rpow_of_exponent_le hL_ge1 (le_of_lt (omega27BandExp_bounds i_star).1)
    exact hmon.trans (hexp_bd.trans (Real.exp_le_exp.mpr (by linarith)))
  exact good_state_431_total_bound 26 _ _ (by positivity) (le_of_lt (Real.exp_pos _)) hB0 hBI

end ConcreteBoxAndGoodState

/-! ## Section 3: Concrete `K = 26` Active Dyad & `Omega27DyadAt` / `Omega27DyadAnalytic` -/

section ConcreteDyadInstantiation

/-- Concrete Fourier `L¹` constant `C_hat ≥ 1` from `concretePsi1Hat_bounds`. -/
def concreteChat : ℝ := Classical.choose concretePsi1Hat_bounds

/-- Concrete Fourier tail constant `C_tail ≥ 1` from `concretePsi1Hat_bounds`. -/
def concreteCtail : ℝ := Classical.choose (Classical.choose_spec concretePsi1Hat_bounds)

lemma concreteChat_Ctail_spec :
    1 ≤ concreteChat ∧ 1 ≤ concreteCtail ∧
      ∀ {L : ℝ}, 2 ≤ L →
        (∫ v in {v : ℝ | |v| ≤ L ^ (7 : ℝ) / 2}, ‖concretePsi1Hat v‖ ≤ concreteChat) ∧
        (∫ v in {v : ℝ | L ^ (7 : ℝ) / 2 < |v|}, ‖concretePsi1Hat v‖ ≤ concreteCtail * L ^ (-(7 : ℝ))) :=
  Classical.choose_spec (Classical.choose_spec concretePsi1Hat_bounds)

/-- **Concrete `Omega27ScalingConstants` for the Manuscript's `K = 26` Active Dyad:**
every constant is explicit (`ρ = 1/2`, `C_det = 16`, `R_ψ₁ = 5`, `M_ψ₀ = M_ψ₁ = 1`, `C_μ = 4^26`,
`C_arc = 8`, `C_wI = 2^26`, `c_J = 1, C_J = 2`, `c_R = 1/2, C_R = 2`, `c_M = 1, C_M = 2`,
`c_Y = 25, C_Y = 52`, `c_p = 1`, `c_exc = 1/4`, and Schwartz Fourier constants `concreteChat`,
`concreteCtail`). -/
def concreteOmega27ScalingConstants : Omega27ScalingConstants where
  ρ := (1 : ℝ) / 2
  hρ0 := by norm_num
  hρ1 := by norm_num
  C_det := 16
  hCdet := by norm_num
  R_ψ₁ := 5
  hRψ₁ := by norm_num
  M_ψ₀ := 1
  hMψ₀ := by norm_num
  M_ψ₁ := 1
  hMψ₁ := by norm_num
  C_μ := (4 : ℝ) ^ 26
  hCμ := by norm_num
  C_hat := concreteChat
  hChat := concreteChat_Ctail_spec.1
  C_arc := 8
  hCarc := by norm_num
  C_tail := concreteCtail
  hCtail := concreteChat_Ctail_spec.2.1
  C_wI := (2 : ℝ) ^ 26
  hCwI := by norm_num
  c_J := 1
  C_J := 2
  c_R := (1 : ℝ) / 2
  C_R := 2
  c_M := 1
  C_M := 2
  c_Y := 25
  C_Y := 52
  c_p := 1
  c_exc := (1 : ℝ) / 4
  hcJ := by norm_num
  hCJ := by norm_num
  hcR := by norm_num
  hCR := by norm_num
  hcM := by norm_num
  hCM := by norm_num
  hcY := by norm_num
  hCY := by norm_num
  hcp := by norm_num
  hcexc := by norm_num

/-- Concrete list-size parameter `J = ⌊L^0.495⌋₊`. -/
def concreteJ (L : ℝ) : ℕ := Nat.floor (L ^ (0.495 : ℝ))

/-- Concrete walk-moment half-length `R = ⌈L^0.498 / 2⌉₊`. -/
def concreteR (L : ℝ) : ℕ := Nat.ceil (L ^ (0.498 : ℝ) / 2)

/-- Concrete memory cap `M_mem = ⌈L^0.996⌉₊`. -/
def concreteCap (L : ℝ) : ℕ := Nat.ceil (L ^ (0.996 : ℝ))

/-- **Concrete `K = 26` Active Dyad (`paper/main.tex` §4):**
fully instantiated $p_3$-independent `DyadOperatorData 26 (concreteJ L)` using the manuscript's
26 punctured bands `omega27Band N L`, band masses `omega27BandMass N L`, union lattice box
`concreteZBox N U V`, Bézout complements `concreteWComp`, smooth cutoffs `concretePsi0` /
`concretePsi1`, real minor-arc kernel `concreteKarc L Y`, and LWW `(4.26)–(4.27)` good-state
data `concreteGoodStateData`. -/
def concreteOmega27Dyad (N : ℕ) (hN : 1 ≤ N) (U V d₀ Y L : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) :
    DyadOperatorData 26 (concreteJ L) where
  N := N
  hN_pos := hN
  U := U
  V := V
  d₀ := d₀
  Y := Y
  ρ := (1 : ℝ) / 2
  hU_pos := hU
  hV_pos := hV
  hd₀_pos := hd₀
  hY_pos := hY
  hρ0 := by norm_num
  hρ1 := by norm_num
  P_band := omega27Band N L
  hP_prime := fun i p hp => (mem_omega27Band_iff.mp hp).1
  hP_copN := fun i p hp => (mem_omega27Band_iff.mp hp).1.coprime_iff_not_dvd.mpr (mem_omega27Band_iff.mp hp).2.1
  hP_disj := hP_disj
  V_band := omega27BandMass N L
  hV_band_pos := hV_pos
  Z_box := concreteZBox N U V
  hZ_root := mem_concreteZBox_root N U V
  hZ_prim := fun _ hz => concreteZBox_prim hz
  w_comp := concreteWComp
  hw_det := fun _ hz => det2_concreteWComp (concreteZBox_prim hz)
  ψ₀ := concretePsi0
  ψ₁ := concretePsi1
  K_arc := concreteKarc L Y
  gd_at := concreteGoodStateData N L Y hP_disj hV_pos hY

/-- `Omega27DyadAt` holds for `concreteOmega27Dyad` (and every `filterZBox` slice of it) whenever
`L ≥ 2`, `L^0.001 ≥ 2`, the punctured bands satisfy Mertens' bounds, and `Y` lies in the active
dyadic mark range `[exp(26 L^0.001) / 4, exp(52 L^0.002)]`. -/
theorem concreteOmega27Dyad_at {N : ℕ} (hN : 1 ≤ N) {U V d₀ Y L : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀) (hY : 0 < Y)
    (hL2 : 2 ≤ L) (hL001 : 2 ≤ L ^ (0.001 : ℝ))
    (hY_lo : Real.exp (26 * L ^ (0.001 : ℝ)) / 4 ≤ Y)
    (hY_hi : Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hp_ge : ∀ i : Fin 26, ∀ p ∈ omega27Band N L i, Real.exp (L ^ (0.001 : ℝ)) ≤ (p : ℝ))
    (hV_bd : ∀ i : Fin 26, (1 : ℝ) / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1) :
    let hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i := fun i => by linarith [(hV_bd i).1]
    let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
    Omega27DyadAt concreteOmega27ScalingConstants L D (concreteR L) (concreteCap L)
      (Real.exp (L ^ (0.001 : ℝ))) (concreteCtail * L ^ (-(7 : ℝ)))
      (Real.exp (-(1 : ℝ) / 4 * L ^ (0.001 : ℝ))) := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i := fun i => by linarith [(hV_bd i).1]
  have hR_pos : 0 < L ^ (0.498 : ℝ) / 2 := div_pos (Real.rpow_pos_of_pos hL0 _) (by norm_num)
  have hR_ge1 : 1 ≤ concreteR L := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hR_pos)
  have hL0498_ge1 : 1 ≤ L ^ (0.498 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hL0495_ge1 : 1 ≤ L ^ (0.495 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hL0996_ge1 : 1 ≤ L ^ (0.996 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  refine
    { hρ_eq := rfl
      hR_ge1 := hR_ge1
      hR_lo := by
        change (1 : ℝ) / 2 * L ^ (0.498 : ℝ) ≤ (Nat.ceil (L ^ (0.498 : ℝ) / 2) : ℝ)
        have := Nat.le_ceil (L ^ (0.498 : ℝ) / 2)
        linarith
      hR_hi := by
        change (Nat.ceil (L ^ (0.498 : ℝ) / 2) : ℝ) ≤ 2 * L ^ (0.498 : ℝ)
        have := Nat.ceil_lt_add_one (le_of_lt hR_pos)
        linarith
      hJ_lo := by
        change 1 * L ^ (0.495 : ℝ) ≤ ((Nat.floor (L ^ (0.495 : ℝ)) + 1 : ℕ) : ℝ)
        push_cast
        linarith [Nat.lt_floor_add_one (L ^ (0.495 : ℝ))]
      hJ_hi := by
        change ((Nat.floor (L ^ (0.495 : ℝ)) + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ)
        push_cast
        linarith [Nat.floor_le (Real.rpow_nonneg (le_of_lt hL0) (0.495 : ℝ))]
      hcap_lo := by
        change 1 * L ^ (0.996 : ℝ) ≤ (Nat.ceil (L ^ (0.996 : ℝ)) : ℝ)
        linarith [Nat.le_ceil (L ^ (0.996 : ℝ))]
      hcap_hi := by
        change (Nat.ceil (L ^ (0.996 : ℝ)) : ℝ) ≤ 2 * L ^ (0.996 : ℝ)
        linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg (le_of_lt hL0) (0.996 : ℝ))]
      hY_lo := by
        change Real.exp (25 * L ^ (0.001 : ℝ)) ≤ Y
        have h4_le : (4 : ℝ) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
          have h1 : (4 : ℝ) ≤ Real.exp 2 := by
            have h2 := Real.add_one_le_exp (1 : ℝ)
            have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
            rw [hsq]; nlinarith
          exact h1.trans (Real.exp_le_exp.mpr hL001)
        have hexp : Real.exp (25 * L ^ (0.001 : ℝ)) ≤ Real.exp (26 * L ^ (0.001 : ℝ)) / 4 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
          calc
            Real.exp (25 * L ^ (0.001 : ℝ)) * 4
                ≤ Real.exp (25 * L ^ (0.001 : ℝ)) * Real.exp (L ^ (0.001 : ℝ)) :=
                  mul_le_mul_of_nonneg_left h4_le (le_of_lt (Real.exp_pos _))
            _ = Real.exp (26 * L ^ (0.001 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        exact hexp.trans hY_lo
      hY_hi := hY_hi
      hpmin_lo := by change Real.exp (1 * L ^ (0.001 : ℝ)) ≤ _; rw [one_mul]
      hpmin_all := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
        exact hp_ge i p hpi
      hV_lo := fun i => (hV_bd i).1
      hV_hi := fun i => le_of_lt (hV_bd i).2
      hV_sum := fun i => by
        change ∑ p ∈ omega27Band N L i, ((p : ℝ) + 1)⁻¹ ≤ ∑ p ∈ omega27Band N L i, (p : ℝ)⁻¹
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_omega27Band_iff.mp hp).1.pos
        exact inv_anti₀ hp_pos (by linarith)
      hεtail_nn := mul_nonneg (by linarith [concreteChat_Ctail_spec.2.1]) (Real.rpow_nonneg (le_of_lt hL0) _)
      hεtail_le := le_rfl
      hεexc_nn := le_of_lt (Real.exp_pos _)
      hεexc_le := by
        change Real.exp (-(1 : ℝ) / 4 * L ^ (0.001 : ℝ)) ≤ Real.exp (-((1 : ℝ) / 4) * L ^ (0.001 : ℝ))
        exact le_of_eq (congrArg Real.exp (by ring)) }

/-- `Omega27DyadAt` transfers verbatim from `D` to `filterZBox D p3 hp3` (since `Z_box` is unused). -/
lemma omega27DyadAt_filterZBox {P : Omega27ScalingConstants} {L : ℝ} {J R cap : ℕ}
    {D : DyadOperatorData 26 J} {p_min ε_tail ε_exc : ℝ}
    (hAt : Omega27DyadAt P L D R cap p_min ε_tail ε_exc) (p3 : ℝ × ℝ × ℝ) (hp3 : p3 ∈ box3) :
    Omega27DyadAt P L (filterZBox D p3 hp3) R cap p_min ε_tail ε_exc :=
  { hρ_eq := hAt.hρ_eq
    hR_ge1 := hAt.hR_ge1
    hR_lo := hAt.hR_lo
    hR_hi := hAt.hR_hi
    hJ_lo := hAt.hJ_lo
    hJ_hi := hAt.hJ_hi
    hcap_lo := hAt.hcap_lo
    hcap_hi := hAt.hcap_hi
    hY_lo := hAt.hY_lo
    hY_hi := hAt.hY_hi
    hpmin_lo := hAt.hpmin_lo
    hpmin_all := hAt.hpmin_all
    hV_lo := hAt.hV_lo
    hV_hi := hAt.hV_hi
    hV_sum := hAt.hV_sum
    hεtail_nn := hAt.hεtail_nn
    hεtail_le := hAt.hεtail_le
    hεexc_nn := hAt.hεexc_nn
    hεexc_le := hAt.hεexc_le }

/-- Helper: `D_of_idx` lies in `concreteDset N L (D'.primesOf p)`. -/
lemma mem_concreteDset_of_D_of_idx {N J : ℕ} {L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (D' : DyadOperatorData 26 J)
    (hP_eq : D'.P_band = omega27Band N L)
    (p : D'.PrimeList) (idx : Fin 26 → Fin (J + 1)) :
    ((D_of_idx D' p idx : ℕ) : ℤ) ∈ concreteDset N L (D'.primesOf p) := by
  have hslice : ∀ i : Fin 26,
      D'.primesOf p ∩ omega27Band N L i =
        Finset.univ.image (fun j : Fin (J + 1) => (p.1 i j).1) := by
    intro i
    ext q
    simp only [DyadOperatorData.primesOf, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨i', j, rfl⟩, hqi⟩
      have hqi' : (p.1 i' j).1 ∈ omega27Band N L i' := hP_eq ▸ (p.1 i' j).2
      have hii' : i' = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj hne) hqi' hqi
      subst hii'
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨i, j, rfl⟩, hP_eq ▸ (p.1 i j).2⟩
  let choice : Fin 26 → ℕ := fun i => (p.1 i (idx i)).1
  have hchoice_mem : choice ∈ Fintype.piFinset (fun i : Fin 26 => D'.primesOf p ∩ omega27Band N L i) := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [hslice i]
    exact Finset.mem_image.mpr ⟨idx i, Finset.mem_univ _, rfl⟩
  unfold concreteDset
  rw [Finset.mem_image]
  refine ⟨choice, hchoice_mem, ?_⟩
  apply congrArg (Nat.cast : ℕ → ℤ)
  unfold D_of_idx
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have herase :
      (D'.primesOf p ∩ omega27Band N L i).erase (choice i) =
        (Finset.univ.erase (idx i)).image (fun j : Fin (J + 1) => (p.1 i j).1) := by
    rw [hslice i]
    ext q
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, choice]
    constructor
    · rintro ⟨hne, j, rfl⟩
      exact ⟨j, ⟨fun hj => hne (by rw [hj]), trivial⟩, rfl⟩
    · rintro ⟨j, ⟨hne, _⟩, rfl⟩
      exact ⟨fun h => hne (p.2 i (Subtype.ext h)), j, rfl⟩
  rw [herase, Finset.prod_image]
  intro j₁ _ j₂ _ heq
  exact p.2 i (Subtype.ext heq)

/-- Helper: `D_of_list p = D_of_idx D' p (fun _ => Fin.last J)`. -/
lemma D_of_list_eq_D_of_idx_last {K J : ℕ} (D' : DyadOperatorData K J) (p : D'.PrimeList) :
    D'.D_of_list p = D_of_idx D' p (fun _ => Fin.last J) := by
  unfold DyadOperatorData.D_of_list D_of_idx
  refine Finset.prod_congr rfl (fun i _ => ?_)
  refine Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _; exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective J h
  · intro k hk
    have hne : k ≠ Fin.last J := (Finset.mem_erase.mp hk).1
    have hlt : k.1 < J := by have := k.2; have : k.1 ≠ J := fun h => hne (Fin.ext h); omega
    exact ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- **Full `Omega27DyadAnalytic` Proof on Every `p3`-Filtered Slice `filterZBox D p3₀ hp3₀`:**
discharges ALL 14 analytic fields (`hψ₀_bd`, `hψ₁_bd`, `hψ₁_supp`, `hKarc_maj`, `hμa_supp`,
`hψ₁_fourier`, `hS_minor`, `hdet_card` with `C_det = 16`, `hgood_426_pref`, `hgood_426_idx`,
`hgd_DZ`, `hgd_Tf` with `C_wI = 2^26`, `hgd_δI`, `hgd_ηI`) directly from the manuscript's
concrete definitions! -/
theorem concreteOmega27Dyad_analytic_at_p3 {N : ℕ} (hN : 1 ≤ N) {U V d₀ Y L : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀) (hY : 0 < Y)
    (hL2 : 2 ≤ L) (hY1 : 1 ≤ Y) (h2L14 : 2 * L ^ (14 : ℝ) < Y)
    (h4R_p : 4 * (2 * (concreteR L : ℝ) + 1) ≤ Real.exp (L ^ (0.001 : ℝ)))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hp_ge : ∀ i : Fin 26, ∀ p ∈ omega27Band N L i, Real.exp (L ^ (0.001 : ℝ)) ≤ (p : ℝ))
    (hV_bd : ∀ i : Fin 26, (1 : ℝ) / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1)
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (p3₀ : ℝ × ℝ × ℝ) (hp3₀ : p3₀ ∈ box3) :
    let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
    Omega27DyadAnalytic concreteOmega27ScalingConstants L (filterZBox D p3₀ hp3₀) (concreteR L)
      (concreteCtail * L ^ (-(7 : ℝ))) (Real.exp (-(1 : ℝ) / 4 * L ^ (0.001 : ℝ))) := by
  let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
  let D' := filterZBox D p3₀ hp3₀
  have hL1 : 1 ≤ L := by linarith
  -- Common `bp' p ≥ 1/2` bound used in both `hμa_supp` and `hgd_Tf`.
  let R := concreteR L
  let bp' : D'.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D'.eta' R j) / ((p.1 : ℝ) + 1)
  have hbp_ge_half : ∀ p : D'.PrimeElt, (1 : ℝ) / 2 ≤ bp' p := by
    intro p
    have hsum_le : ∑ j : Fin (2 * R + 1), D'.eta' R j ≤ 2 * (R : ℝ) + 1 := by
      calc
        ∑ j : Fin (2 * R + 1), D'.eta' R j
            ≤ ∑ _j : Fin (2 * R + 1), (1 : ℝ) := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              unfold DyadOperatorData.eta'
              have : 0 ≤ D'.ρ ^ vertexMult R j := Real.rpow_nonneg (le_of_lt D'.hρ0) _
              linarith
        _ = ((2 * R + 1 : ℕ) : ℝ) := by simp
        _ = 2 * (R : ℝ) + 1 := by push_cast; ring
    have hp_ge_exp : Real.exp (L ^ (0.001 : ℝ)) ≤ (p.1 : ℝ) := by
      rcases Finset.mem_biUnion.mp p.2 with ⟨i, _, hpi⟩
      exact hp_ge i p.1 hpi
    have hp1_pos : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
    have hdiv : (∑ j : Fin (2 * R + 1), D'.eta' R j) / ((p.1 : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ hp1_pos]; linarith
    dsimp only [bp']; linarith
  -- Common `(4.26)` helper for any `d ∈ concreteDset N L (D'.primesOf s.2)`.
  have h426_of_mem : ∀ (p3 : ℝ × ℝ × ℝ) (s : D'.State), D'.goodStateOK p3.2.2 s →
      ∀ (d : ℕ), ((d : ℕ) : ℤ) ∈ concreteDset N L (D'.primesOf s.2) →
      ∀ ℓ : ℤ, 1 ≤ |ℓ| → (|ℓ| : ℝ) < Y ^ ((1 : ℝ) / 5) →
        Y ^ (-(4 : ℝ) / 5) ≤ Goldbach.ReturnMomentOperatorBounds.distZ
          ((ℓ : ℝ) * ((d : ℝ) * tau'_ratio s.1.1 (D'.w_comp s.1.1) p3.2.2)) := by
    intro p3 s hgood d hd ℓ hℓ1 hℓY
    have hbad : Int.fract (tau'_ratio s.1.1 (D'.w_comp s.1.1) p3.2.2) ∉
        (concreteGoodStateData N L Y hP_disj hV_pos hY (D'.primesOf s.2)).badSet := hgood
    have hℓabs_ge1 : (1 : ℤ) ≤ (ℓ.natAbs : ℤ) := by
      rw [← Int.abs_eq_natAbs]; exact hℓ1
    have hℓabs_le : (ℓ.natAbs : ℤ) ≤ (Nat.floor (Y ^ ((1 : ℝ) / 5)) : ℤ) := by
      have hcast : (ℓ.natAbs : ℝ) = (|ℓ| : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      exact_mod_cast Nat.le_floor (by linarith [hcast])
    have hℓ_mem : (ℓ.natAbs : ℤ) ∈ Finset.Icc (1 : ℤ) (Nat.floor (Y ^ ((1 : ℝ) / 5)) : ℤ) :=
      Finset.mem_Icc.mpr ⟨hℓabs_ge1, hℓabs_le⟩
    have hgt : Y ^ (-(7 : ℝ) / 10) <
        GoodStateAndLatticeBox.distZ
          ((((ℓ.natAbs : ℤ) * (d : ℤ) : ℤ) : ℝ) * Int.fract (tau'_ratio s.1.1 (D'.w_comp s.1.1) p3.2.2)) := by
      by_contra hle
      push Not at hle
      exact hbad (Or.inl ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (d : ℤ), hd, (ℓ.natAbs : ℤ), hℓ_mem, hle⟩)
    -- Rewrite `distZ ((ℓ.natAbs * d) * fract α) = distZ (ℓ * (d * α))`.
    have heq_dist :
        GoodStateAndLatticeBox.distZ
            ((((ℓ.natAbs : ℤ) * (d : ℤ) : ℤ) : ℝ) * Int.fract (tau'_ratio s.1.1 (D'.w_comp s.1.1) p3.2.2)) =
          Goldbach.ReturnMomentOperatorBounds.distZ
            ((ℓ : ℝ) * ((d : ℝ) * tau'_ratio s.1.1 (D'.w_comp s.1.1) p3.2.2)) := by
      rw [distZ_mul_fract]
      have h1 : (((ℓ.natAbs : ℤ) * (d : ℤ) : ℤ) : ℝ) * tau'_ratio s.1.1 (D'.w_comp s.1.1) p3.2.2 =
          (((ℓ * (d : ℤ) : ℤ).natAbs : ℕ) : ℝ) * tau'_ratio s.1.1 (D'.w_comp s.1.1) p3.2.2 := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul]
      rw [h1, ← distZ_mul_natAbs (ℓ * (d : ℤ)) (tau'_ratio s.1.1 (D'.w_comp s.1.1) p3.2.2)]
      push_cast; rw [mul_assoc]; rfl
    rw [heq_dist] at hgt
    have hexp_le : Y ^ (-(4 : ℝ) / 5) ≤ Y ^ (-(7 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    exact hexp_le.trans (le_of_lt hgt)
  refine
    { hψ₀_bd := fun t => by
        change |concretePsi0 t| ≤ 1
        rw [abs_of_nonneg (concretePsi0_bounds t).1]; exact (concretePsi0_bounds t).2
      hψ₁_bd := fun t => concretePsi1_abs_le_one t
      hψ₁_supp := fun t ht => concretePsi1_eq_zero ht
      hKarc_maj := ⟨concreteKmaj L Y, fun _ => rfl, fun n => concreteKmaj_abs_le hL1 hY n⟩
      hμa_supp := by
        intro bp'' ν a hsupp
        have hgt1 : 1 < (((∏ i : Fin 26, (a i).1 : ℕ) : ℝ) / Y) := by
          by_contra hle
          apply hsupp
          exact concretePsi0_eq_zero_of_not_mem (fun h => hle h.1)
        have hY_lt_prod : Y < ((∏ i : Fin 26, (a i).1 : ℕ) : ℝ) := (one_lt_div hY).mp hgt1
        have hfactor : ∀ i : Fin 26,
            ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩ ≤ 4 / ((a i).1 : ℝ) := by
          intro i
          let p : D'.PrimeElt := ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩
          have hband_eq : D'.bandOf p = i := D'.bandOf_eq_of_mem (a i).2
          have hVp : (D'.V_primeUnit p : ℝ) = omega27BandMass N L i := by
            show D'.V_band (D'.bandOf p) = _; rw [hband_eq]; rfl
          have hp_pos : (0 : ℝ) < ((a i).1 : ℝ) := by
            exact_mod_cast (mem_omega27Band_iff.mp (a i).2).1.pos
          have hbp_p : (1 : ℝ) / 2 ≤ bp'' p := hbp_ge_half p
          have hVi_ge : (1 : ℝ) / 2 ≤ omega27BandMass N L i := (hV_bd i).1
          have hden_ge : ((a i).1 : ℝ) / 4 ≤ (D'.V_primeUnit p : ℝ) * (((a i).1 : ℝ) + 1) * bp'' p := by
            rw [hVp]
            have h1 : (1 : ℝ) / 2 * ((a i).1 : ℝ) ≤ omega27BandMass N L i * (((a i).1 : ℝ) + 1) :=
              mul_le_mul hVi_ge (by linarith) (le_of_lt hp_pos) (by linarith)
            have h1_nn : 0 ≤ omega27BandMass N L i * (((a i).1 : ℝ) + 1) :=
              mul_nonneg (le_of_lt (hV_pos i)) (by linarith)
            have h2 := mul_le_mul h1 hbp_p (by norm_num) h1_nn
            linarith
          have hinv := inv_anti₀ (div_pos hp_pos (by norm_num) : (0 : ℝ) < ((a i).1 : ℝ) / 4) hden_ge
          calc
            ν p = ((D'.V_primeUnit p : ℝ) * (((a i).1 : ℝ) + 1) * bp'' p)⁻¹ := rfl
            _ ≤ (((a i).1 : ℝ) / 4)⁻¹ := hinv
            _ = 4 / ((a i).1 : ℝ) := by rw [inv_div]
        have hν_nn : ∀ i : Fin 26, 0 ≤ ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩ := by
          intro i
          let p : D'.PrimeElt := ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩
          have hbp_p : 0 < bp'' p := by linarith [hbp_ge_half p]
          have hVp_pos : 0 < (D'.V_primeUnit p : ℝ) := D'.hV_band_pos _
          exact inv_nonneg.mpr (mul_nonneg (mul_nonneg (le_of_lt hVp_pos)
            (add_nonneg (Nat.cast_nonneg _) zero_le_one)) (le_of_lt hbp_p))
        calc
          ∏ i : Fin 26, ν ⟨(a i).1, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (a i).2⟩⟩
              ≤ ∏ i : Fin 26, (4 / ((a i).1 : ℝ)) :=
                Finset.prod_le_prod (fun i _ => hν_nn i) (fun i _ => hfactor i)
          _ = (4 : ℝ) ^ 26 / ((∏ i : Fin 26, (a i).1 : ℕ) : ℝ) := by
                rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                push_cast; rfl
          _ ≤ (4 : ℝ) ^ 26 / Y :=
                div_le_div_of_nonneg_left (pow_nonneg (by norm_num) 26) hY (le_of_lt hY_lt_prod)
      hψ₁_fourier := ⟨concretePsi1Hat, concretePsi1Hat_integrable, concretePsi1_fourier_inversion,
        (concreteChat_Ctail_spec.2.2 hL2).1, (concreteChat_Ctail_spec.2.2 hL2).2⟩
      hS_minor := ⟨concreteMinorArc L Y, concreteMinorArc_measurableSet L Y, concreteMinorArc_subset L Y,
        fun φ hφ d c hd1 hdL => concreteMinorArc_diophantine hL1 h2L14 hφ hd1 hdL,
        fun n => concreteKarc_eq_integral_minorArc L Y n⟩
      hdet_card := det_card_le_16_of_refPositionOK D' ⟨p3₀, hp3₀, filterZBox_refPositionOK D p3₀ hp3₀⟩
      hgood_426_pref := fun p3 _ s hgood ℓ hℓ1 hℓY => by
        have hmem : ((D'.D_of_list s.2 : ℕ) : ℤ) ∈ concreteDset N L (D'.primesOf s.2) := by
          rw [D_of_list_eq_D_of_idx_last D' s.2]
          exact mem_concreteDset_of_D_of_idx hP_disj D' rfl s.2 _
        exact h426_of_mem p3 s hgood (D'.D_of_list s.2) hmem ℓ hℓ1 hℓY
      hgood_426_idx := fun p3 _ s hgood idx ℓ hℓ1 hℓY =>
        h426_of_mem p3 s hgood (D_of_idx D' s.2 idx)
          (mem_concreteDset_of_D_of_idx hP_disj D' rfl s.2 idx) ℓ hℓ1 hℓY
      hgd_DZ := by
        intro I hI p idx q_rest
        change _ ∈ concreteDZ N L (D'.primesOf p) I
        unfold concreteDZ
        rw [dif_pos hI]
        have hD_mem := mem_concreteDset_of_D_of_idx hP_disj D' rfl p idx
        have hq_mem : (fun i : {i : Fin 26 // i ∈ I.erase (I.max' hI)} => (q_rest i).1) ∈
            Fintype.piFinset (fun i : {i : Fin 26 // i ∈ I.erase (I.max' hI)} => omega27Band N L i.1) := by
          rw [Fintype.mem_piFinset]; intro i; exact (q_rest i).2
        refine Finset.mem_image.mpr ⟨(((D_of_idx D' p idx : ℕ) : ℤ), fun i => (q_rest i).1),
          Finset.mem_product.mpr ⟨hD_mem, hq_mem⟩, ?_⟩
        push_cast; rfl
      hgd_Tf := by
        intro bp'' ν I _ p a_free
        have ha_mem : (fun i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I} => (a_free i).1) ∈
            Fintype.piFinset (fun i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I} =>
              omega27Band N L i.1) := by
          rw [Fintype.mem_piFinset]; intro i; exact (a_free i).2
        refine ⟨Finset.mem_image.mpr ⟨fun i => (a_free i).1, ha_mem, rfl⟩, ?_⟩
        change _ ≤ (2 : ℝ) ^ 26 * concreteWI N L I _
        rw [concreteWI_apply hP_disj I (fun i => (a_free i).1) ha_mem]
        have hfac : ∀ i : {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I},
            |ν ⟨(a_free i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (a_free i).2⟩⟩| ≤
              2 * (omega27BandMass N L i.1 * ((a_free i).1 : ℝ))⁻¹ := by
          intro i
          let q : D'.PrimeElt := ⟨(a_free i).1, Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_univ _, (a_free i).2⟩⟩
          have hband_eq : D'.bandOf q = i.1 := D'.bandOf_eq_of_mem (a_free i).2
          have hVq : (D'.V_primeUnit q : ℝ) = omega27BandMass N L i.1 := by
            show D'.V_band (D'.bandOf q) = _; rw [hband_eq]; rfl
          have hbp_q : (1 : ℝ) / 2 ≤ bp'' q := hbp_ge_half q
          have hq_pos : (0 : ℝ) < ((a_free i).1 : ℝ) := by
            exact_mod_cast (mem_omega27Band_iff.mp (a_free i).2).1.pos
          have hVi_pos : 0 < omega27BandMass N L i.1 := hV_pos i.1
          have hν_nn : 0 ≤ ν q := by
            dsimp only [ν]; rw [hVq]
            exact inv_nonneg.mpr (mul_nonneg (mul_nonneg (le_of_lt hVi_pos) (by linarith)) (by linarith))
          rw [abs_of_nonneg hν_nn]
          dsimp only [ν]
          rw [hVq]
          have hden_ge : (omega27BandMass N L i.1 * ((a_free i).1 : ℝ)) / 2 ≤
              omega27BandMass N L i.1 * (((a_free i).1 : ℝ) + 1) * bp'' q := by
            have h1 : omega27BandMass N L i.1 * ((a_free i).1 : ℝ) ≤
                omega27BandMass N L i.1 * (((a_free i).1 : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hVi_pos)
            have h1_nn : 0 ≤ omega27BandMass N L i.1 * (((a_free i).1 : ℝ) + 1) :=
              mul_nonneg (le_of_lt hVi_pos) (by linarith)
            have h2 := mul_le_mul h1 hbp_q (by norm_num) h1_nn
            linarith
          have hinv := inv_anti₀ (div_pos (mul_pos hVi_pos hq_pos) (by norm_num)) hden_ge
          calc
            (omega27BandMass N L i.1 * (((a_free i).1 : ℝ) + 1) * bp'' q)⁻¹
                ≤ ((omega27BandMass N L i.1 * ((a_free i).1 : ℝ)) / 2)⁻¹ := hinv
            _ = 2 * (omega27BandMass N L i.1 * ((a_free i).1 : ℝ))⁻¹ := by
                rw [inv_div, div_eq_mul_inv]
        have hprod := Finset.prod_le_prod
          (s := (Finset.univ : Finset {i : Fin 26 // i ∈ (Finset.univ : Finset (Fin 26)) \ I}))
          (fun _ _ => abs_nonneg _) (fun i _ => hfac i)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe] at hprod
        have hcard_le : ((Finset.univ : Finset (Fin 26)) \ I).card ≤ 26 := by
          calc
            ((Finset.univ : Finset (Fin 26)) \ I).card ≤ (Finset.univ : Finset (Fin 26)).card :=
              Finset.card_le_card (Finset.sdiff_subset)
            _ = 26 := by simp
        have hpow_le : (2 : ℝ) ^ ((Finset.univ : Finset (Fin 26)) \ I).card ≤ (2 : ℝ) ^ 26 :=
          pow_le_pow_right₀ (by norm_num) hcard_le
        exact hprod.trans (mul_le_mul_of_nonneg_right hpow_le
          (Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (mul_nonneg (le_of_lt (hV_pos i.1)) (Nat.cast_nonneg _)))))
      hgd_δI := by
        intro I hI p q hq
        change 16 / (q : ℝ) ≤ concreteDeltaI L I
        unfold concreteDeltaI
        rw [dif_pos hI]
        have hq_gt : Real.exp (L ^ omega27BandExp (I.max' hI)) < (q : ℝ) :=
          (mem_omega27Band_iff.mp hq).2.2.1
        have h16 : 16 / (q : ℝ) ≤ 16 * Real.exp (-(L ^ omega27BandExp (I.max' hI))) := by
          rw [div_eq_mul_inv, Real.exp_neg]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) (le_of_lt hq_gt)) (by norm_num)
        linarith [Real.exp_pos (-(L ^ omega27BandExp (I.max' hI)))]
      hgd_ηI := by
        intro I hI p
        change concreteEtaI L I ≤ Real.exp (-(1 : ℝ) / 4 * L ^ (0.001 : ℝ))
        unfold concreteEtaI
        rw [dif_pos hI]
        have hge : L ^ (0.001 : ℝ) ≤ L ^ omega27BandExp (I.max' hI) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (le_of_lt (omega27BandExp_bounds (I.max' hI)).1)
        exact Real.exp_le_exp.mpr (by linarith) }

end ConcreteDyadInstantiation

/-! ## Section 4: Unconditional Concrete Proposition 4.4 & End-to-End Operator Root-Sum Theorem -/

section ConcreteProposition44AndRootSum

/-- **Unconditional Concrete Proposition 4.4 at `K = 26` (`Ω(N - p) = 27`):**
For any `C_N ≥ 1`, there exists an explicit threshold `L₀ ≥ 2` such that for all `L ≥ L₀`, every
`N ≥ 1` with `log N ≤ C_N * L`, every `U, V, d₀ > 0`, and every active dyadic scale
`exp(26 L^0.001) / 4 ≤ Y ≤ exp(52 L^0.002)`, the concrete, $p_3$-independent active dyad
`D := concreteOmega27Dyad ...` satisfies the full Proposition 4.4 pointwise local return-moment bound
`∀ p3 ∈ box3, |D.M_ref_walk (concreteR L) p3| ≤ (3 + b_norm_sq) * L ^ (-(2 * R * 5.75))`
with ZERO remaining `Omega27DyadAt`, `Omega27DyadAnalytic`, `hdet_card`, `hUnmod`, `hschur`,
`hKgeom`, or Proposition 4.4 budget hypotheses! -/
theorem concreteOmega27Dyad_proposition44 (C_N : ℝ) (hCN : 1 ≤ C_N) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {U V d₀ Y L : ℝ}
        (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀),
        L₀ ≤ L → Real.log (N : ℝ) ≤ C_N * L →
        Real.exp (26 * L ^ (0.001 : ℝ)) / 4 ≤ Y →
        Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)) →
        ∃ (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
          (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y),
          let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
          let R := concreteR L
          let bp' : D.PrimeElt → ℝ := fun p => 1 - (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1)
          let ν : D.PrimeElt → ℝ := fun p => ((D.V_primeUnit p : ℝ) * ((p.1 : ℝ) + 1) * bp' p)⁻¹
          let b_norm_sq : ℝ := ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p
          ∀ p3 ∈ box3,
            |D.M_ref_walk R p3| ≤ (3 + b_norm_sq) * L ^ (-(2 * (R : ℝ) * (5.75 : ℝ))) := by
  let P := concreteOmega27ScalingConstants
  obtain ⟨L_mert, hLm_2, hMert⟩ := omega27Band_mertens_threshold C_N hCN
  obtain ⟨L_p44, hLp_2, hP44⟩ := proposition44_discharged_omega27 P
  -- Additional elementary thresholds:
  -- (a) `L^0.001 ≥ 2` (`L ≥ 2^1000`),
  -- (b) `2 * L^14 < exp(25 * L^0.001)` (`2 * L^14 * exp(-25 * L^0.001) < 1`),
  -- (c) `4 * (2 * R + 1) ≤ exp(L^0.001)` (since `2 * R + 1 ≤ 6 * L^0.498`, `24 * L^0.498 * exp(-L^0.001) ≤ 1`).
  obtain ⟨L_Y14, hLY14_2, hLY14⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le 4 14 25 0.001 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L_4R, hL4R_2, hL4R⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le 24 0.498 1 0.001 0 (by norm_num) (by norm_num) (by norm_num)
  let L_2 : ℝ := (2 : ℝ) ^ (1000 : ℕ)
  let L₀ : ℝ := max (max L_mert L_p44) (max (max L_Y14 L_4R) L_2)
  have hL₀_2 : 2 ≤ L₀ := le_trans hLm_2 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨L₀, hL₀_2, ?_⟩
  intro N hN U V d₀ Y L hU hV hd₀ hL hlogN hY_lo hY_hi
  have hL_mert : L_mert ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_p44 : L_p44 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_Y14 : L_Y14 ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL_4R : L_4R ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hL
  have hL_2 : L_2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL2 : 2 ≤ L := le_trans hL₀_2 hL
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL2
  have hL001 : 2 ≤ L ^ (0.001 : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity) hL_2 (by norm_num : (0 : ℝ) ≤ 0.001)
    dsimp only [L_2] at hr
    rw [← Real.rpow_natCast (2 : ℝ) 1000, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hr
    have h1 : ((1000 : ℕ) : ℝ) * (0.001 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one] at hr; exact hr
  have hY : 0 < Y := lt_of_lt_of_le (div_pos (Real.exp_pos _) (by norm_num)) hY_lo
  obtain ⟨hP_disj, hp_ge, hV_bd, hband_ne⟩ := hMert hN hL_mert hlogN
  have hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i := fun i => lt_of_lt_of_le (by norm_num) (hV_bd i).1
  refine ⟨hP_disj, hV_pos, hY, ?_⟩
  let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
  have hAt := concreteOmega27Dyad_at hN hU hV hd₀ hY hL2 hL001 hY_lo hY_hi hP_disj hp_ge hV_bd
  dsimp only at hAt
  have hY1 : 1 ≤ Y :=
    (Real.one_le_exp (mul_nonneg (le_of_lt concreteOmega27ScalingConstants.hcY)
      (Real.rpow_nonneg (le_of_lt hL0) (0.001 : ℝ)))).trans hAt.hY_lo
  have h2L14 : 2 * L ^ (14 : ℝ) < Y := by
    have h1 := hLY14 L hL_Y14
    rw [Real.rpow_zero] at h1
    have h4 : 4 * L ^ (14 : ℝ) ≤ Real.exp (25 * L ^ (0.001 : ℝ)) := by
      calc
        4 * L ^ (14 : ℝ)
            = (4 * L ^ (14 : ℝ) * Real.exp (-25 * L ^ (0.001 : ℝ))) * Real.exp (25 * L ^ (0.001 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (25 * L ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (25 * L ^ (0.001 : ℝ)) := one_mul _
    have hL14_pos : 0 < L ^ (14 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have hY_lo' : Real.exp (25 * L ^ (0.001 : ℝ)) ≤ Y := hAt.hY_lo
    linarith
  have h4R_p : 4 * (2 * (concreteR L : ℝ) + 1) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
    have h1 := hL4R L hL_4R
    rw [Real.rpow_zero] at h1
    have hR1 : (1 : ℝ) ≤ (concreteR L : ℝ) := by exact_mod_cast hAt.hR_ge1
    have h2R1 : 4 * (2 * (concreteR L : ℝ) + 1) ≤ 24 * L ^ (0.498 : ℝ) := by
      have hRhi : (concreteR L : ℝ) ≤ 2 * L ^ (0.498 : ℝ) := hAt.hR_hi
      linarith
    have hexp : 24 * L ^ (0.498 : ℝ) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
      calc
        24 * L ^ (0.498 : ℝ)
            = (24 * L ^ (0.498 : ℝ) * Real.exp (-1 * L ^ (0.001 : ℝ))) * Real.exp (L ^ (0.001 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (L ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L ^ (0.001 : ℝ)) := one_mul _
    exact h2R1.trans hexp
  -- Obtain a witness `p₀ : D.PrimeElt` from `(omega27Band N L 0).Nonempty`.
  obtain ⟨q₀, hq₀⟩ := hband_ne ⟨0, by decide⟩
  let p₀ : D.PrimeElt := ⟨q₀, Finset.mem_biUnion.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, hq₀⟩⟩
  -- Apply `proposition44_discharged_omega27` on `filterZBox D p3 hp3` for each `p3 ∈ box3`!
  dsimp only
  intro p3 hp3
  let D' := filterZBox D p3 hp3
  have hAt' := omega27DyadAt_filterZBox hAt p3 hp3
  have hAn' := concreteOmega27Dyad_analytic_at_p3 hN hU hV hd₀ hY hL2 hY1 h2L14 h4R_p
    hP_disj hp_ge hV_bd hV_pos p3 hp3
  have hbound' := hP44 D' p₀ hL_p44 hAt' hAn' p3 hp3
  dsimp only at hbound' ⊢
  rw [filterZBox_M_ref_walk_eq D p3 hp3 (concreteR L), filterZBox_b_norm_sq_eq D p3 hp3 (concreteR L)] at hbound'
  exact hbound'

/-- **End-to-End Concrete Single-Dyad Reflected Operator Root-Sum Bound (`K = 26`, `Ω(N - p) = 27`):**
plugs `concreteOmega27Dyad_proposition44` directly into `RootToIntegral2R.root_to_integral_2R_concrete`,
`discharge_hroot_le_omega27`, and `operator_FR_eq_walk_sum`, bounding the actual reflected
determinant-`N` operator root sum for the concrete, $p_3$-independent `concreteOmega27Dyad`
with ZERO `Omega27DyadAt`, `Omega27DyadAnalytic`, `hdet_card`, `hUnmod`, `hschur`, `hKgeom`,
or Proposition 4.4 budget hypotheses! -/
theorem concreteOmega27Dyad_operator_root_sum (C_N C_H : ℝ) (hCN : 1 ≤ C_N) (hCH : 0 < C_H) :
    ∃ C L₀ : ℝ, 0 < C ∧ 2 ≤ L₀ ∧
      ∀ {N B : ℕ} (hN : 1 ≤ N)
        {U V d₀ Y x X L S_tot_max B_bdry_max W_env E_exp_sum E_tuple_sum : ℝ}
        (hU : 0 < U) (hV : 0 < V) (hd₀ : 0 < d₀),
        L₀ ≤ L → Real.log (N : ℝ) ≤ C_N * L →
        Real.exp (26 * L ^ (0.001 : ℝ)) / 4 ≤ Y →
        Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)) →
        ∃ (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
          (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y),
          let D := concreteOmega27Dyad N hN U V d₀ Y L hU hV hd₀ hY hP_disj hV_pos
          let R := concreteR L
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
  obtain ⟨L_p44, hLp44_2, hP44⟩ := concreteOmega27Dyad_proposition44 C_N hCN
  obtain ⟨L_mert, hLm_2, hMert⟩ := omega27Band_mertens_threshold C_N hCN
  obtain ⟨L_4R, _, hL4R⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le 24 0.498 1 0.001 0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C, hC_pos, hroot2int⟩ := root_to_integral_2R_concrete C_H hCH
  let L₀ : ℝ := max (max L_p44 L_mert) L_4R
  refine ⟨C, L₀, hC_pos, le_trans hLp44_2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N B hN U V d₀ Y x X L S_tot_max B_bdry_max W_env E_exp_sum E_tuple_sum
    hU hV hd₀ hL hlogN hY_lo hY_hi
  have hL_p44 : L_p44 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_mert : L_mert ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_4R : L_4R ≤ L := le_trans (le_max_right _ _) hL
  have hL_ge1 : 1 ≤ L := by linarith [le_trans hLp44_2 hL_p44]
  have hL0 : 0 < L := by linarith
  obtain ⟨hP_disj, hV_pos, hY, hM_bd⟩ := hP44 hN hU hV hd₀ hL_p44 hlogN hY_lo hY_hi
  obtain ⟨_, hp_ge, _, _⟩ := hMert hN hL_mert hlogN
  refine ⟨hP_disj, hV_pos, hY, ?_⟩
  intro D R hx hU2 hV2 hUx hVx hN_bd hUV_eq hX_pos hWenv hBbdry hEexp hEtup hStot
    hw_sum hExp1 M hExp_sum_le hB_le hTup_le bp' ν b_norm_sq C_M hBonf hbdry hdisc primRoots
  have hR_ge1 : 1 ≤ R :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos hL0 _) (by norm_num)))
  -- Show `0 < ν p` for every `p : D.PrimeElt` so `0 ≤ b_norm_sq` and `0 ≤ C_M`.
  have h4R_p : 4 * (2 * (R : ℝ) + 1) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
    have h1 := hL4R L hL_4R; rw [Real.rpow_zero] at h1
    have hRhi : (R : ℝ) ≤ 2 * L ^ (0.498 : ℝ) := by
      have h1L : 1 ≤ L ^ (0.498 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
      have hceil_lt := Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg (le_of_lt hL0) (0.498 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2))
      change (Nat.ceil (L ^ (0.498 : ℝ) / 2) : ℝ) ≤ 2 * L ^ (0.498 : ℝ)
      linarith
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
    have h2R1 : 4 * (2 * (R : ℝ) + 1) ≤ 24 * L ^ (0.498 : ℝ) := by linarith
    have hexp : 24 * L ^ (0.498 : ℝ) ≤ Real.exp (L ^ (0.001 : ℝ)) := by
      calc
        24 * L ^ (0.498 : ℝ)
            = (24 * L ^ (0.498 : ℝ) * Real.exp (-1 * L ^ (0.001 : ℝ))) * Real.exp (L ^ (0.001 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ 1 * Real.exp (L ^ (0.001 : ℝ)) := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L ^ (0.001 : ℝ)) := one_mul _
    exact h2R1.trans hexp
  have hν_pos : ∀ p : D.PrimeElt, 0 < ν p := by
    intro p
    have hsum_le : ∑ j : Fin (2 * R + 1), D.eta' R j ≤ 2 * (R : ℝ) + 1 := by
      calc
        ∑ j : Fin (2 * R + 1), D.eta' R j ≤ ∑ _j : Fin (2 * R + 1), (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => by
            unfold DyadOperatorData.eta'; linarith [Real.rpow_nonneg (le_of_lt D.hρ0) (vertexMult R j)])
        _ = 2 * (R : ℝ) + 1 := by simp
    have hp_ge_exp : Real.exp (L ^ (0.001 : ℝ)) ≤ (p.1 : ℝ) := by
      rcases Finset.mem_biUnion.mp p.2 with ⟨i, _, hpi⟩; exact hp_ge i p.1 hpi
    have hbp_pos : 0 < bp' p := by
      dsimp only [bp']
      have hp1 : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
      have : (∑ j : Fin (2 * R + 1), D.eta' R j) / ((p.1 : ℝ) + 1) < 1 := by
        rw [div_lt_one hp1]; linarith
      linarith
    have hVp_pos : 0 < (D.V_primeUnit p : ℝ) := D.hV_band_pos _
    exact inv_pos.mpr (by positivity)
  have hCM_nn : 0 ≤ C_M := by
    dsimp only [C_M, b_norm_sq]
    have hb_nn : 0 ≤ ∑ s ∈ D.rootFiber, ∏ p ∈ stateList D s, ν p :=
      Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun p _ => le_of_lt (hν_pos p)))
    linarith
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
    have hFR := D.operator_FR_eq_walk_sum hR_ge1 uv.2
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

end ConcreteProposition44AndRootSum

/-! ## Section 5: Axiom Audit -/

#print axioms filterZBox_M_ref_walk_eq
#print axioms filterZBox_b_norm_sq_eq
#print axioms mem_concreteZBox_of_refPositionOK
#print axioms det2_concreteWComp
#print axioms concreteWI_sum_eq_one
#print axioms concreteGoodStateData_badSet_volume_le
#print axioms concreteOmega27Dyad_at
#print axioms concreteOmega27Dyad_analytic_at_p3
#print axioms concreteOmega27Dyad_proposition44
#print axioms concreteOmega27Dyad_operator_root_sum

end
end ConcreteOmega27Dyad
