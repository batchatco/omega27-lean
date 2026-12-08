import ConcreteOmega27RE1

/-!
# Paper-Specific Reflected Minor-Arc Theorem `(RE1)` at `K = 26, A = 5.2` (`Ω(N - p) = 27`)

This module closes the remaining scope gap between the abstract block-operator bound
`ConcreteOmega27RE1.concreteOmega27_block_operator_RE1` and the manuscript's actual reflected
minor-arc theorem (`paper/main.tex`, Theorem 1.3 `(RE1)` at the conservative `K = 26, A = 5.2`
datum of Theorem 1.5 / Table 1, lines 136–144, 173–176, 484–817):

1. **Section 1 — Paper-Specific Bilinear Forms `Q_Y_sgn` and `Q_Y_maj` (`paper/main.tex` (1.3)–(1.5)):**
   - Exact roughness cutoff `Z = exp(L^0.24)`, coefficient class `InCoeffClass`, band product set
     `omega27MarkSet` (`A_N`), reflected major-arc kernel `concreteHN` (`H_N(t; a, b)`), and the
     two reflected bilinear forms `Q_Y_sgn` and `Q_Y_maj`.
   - Exact integral identity `concreteHN_eq_integral`, automatic vanishing outside the active
     mark range `[exp(26 L^a_min)/4, exp(52 L^0.002)]`, exact expansion of `Q_Y_sgn`, and
     4-homogeneity scaling in `(α, β)`.

2. **Section 2 — Elementary Divisor-Square Progression Bound (`Aquila Lemma 4.8`) and
   Proposition 4.1(1) / `1 - w_N(a, b)` Error Bounds:**
   - Self-contained elementary proof of `sum_divisor_sq_prog_le`:
     `∑_{1 ≤ k ≤ T, k ≡ N (mod a)} τ(k)^2 ≤ 8 (T / a) (1 + log T)^3` for `a^4 ≤ T`, `(a, N) = 1`
     via the explicit injection `(d₁, d₂) ↦ (gcd(d₁, d₂), d₁/gcd, d₂/gcd)` giving `τ(k)^2 ≤ τ₄(k)`.
   - Non-coprime mark pairs bound (`Proposition 4.1(1)`) in both `Q_Y_sgn` and `Q_Y_maj`,
     total absolute coprime bound, and collision-probability bound `0 ≤ 1 - w_N(a, b) ≤ 104 (J+1)^2 exp(-L^a_min)`.

3. **Section 3 — Proposition 4.1(2) and Exact `B_{d₀}/d₀` Recovery (Proposition 4.5(1)):**
   - Coprime raw-indicator identity (`Aquila Lemma 2.10(ii)`), automatic primitivity
     `gcd(D b m, s) = gcd(D a r, n) = 1`, exact punctured-band factorization `G(D b m) = D b`,
     and projective class conservation.
   - Concrete physical block state space `PhysState`, operators `physT_op`, `physS_op`, `physPi_op`,
     endpoint set `physVblk`, endpoint vector `physF`, and exact Proposition 4.5(1) identity
     recovering `∑_{k ∈ omega27Dyads L} (σ ∑_λ ⟨f_{k,λ}, T_{k,λ} f_{k,λ}⟩) / d₀(k)` as the
     `w_N`-weighted coprime part of `Q_Y_sgn - Q_Y_maj`.

4. **Section 4 — Exact `N`-Conjugacy Return Moment, Endpoint Norm, and One-Edge Bounds:**
   - Exact bijection `Φ_P : PhysState ↪ D.State` via `G_N(u, v)`, proving
     `r_phys(Φ_P(z)) = fract(tau'_ratio z (w_comp z) (c'/u))`, exact operator matrix match, and
     exact return-moment equality `σ * (⟪u_P, (A A^*)^R u_P⟫).re = D.F_R_walk R P`.
   - Exact endpoint `ℓ²`-norm bound (`C_f = 6` from `concreteEndpoint_norm_le`) and exact direct
     and adjoint Proposition 4.5(2) one-edge bounds against `concreteOneEdgeDirectSum` and
     `concreteOneEdgeAdjointSum`.

5. **Section 5 — Manuscript Minor-Arc Theorem `(RE1)` (`K = 26, A = 5.2`):**
   - `concreteOmega27_RE1_minor_arc` (and `concreteOmega27_RE1_minor_arc_scaled` for arbitrary
     coefficient amplitude `B ≥ 0`): unconditional minor-arc bound
     `‖Q_Y_sgn α β - Q_Y_maj α β‖ ≤ C_RE1 * (M * N₂) * Y * L^(-(5.2 : ℝ))` for all `Y > 0`.
-/

namespace ConcreteOmega27MinorArc

open scoped BigOperators InnerProductSpace Matrix Classical
open Finset Real MeasureTheory
open ConcreteOmega27AnalyticIngredients
open ConcreteOmega27Dyad
open Goldbach.ReturnMomentHistory.Proposition44Discharged
open ReflectedOperatorWalkMoment
open ConcreteOmega27WalkEnvelopes
open ConcreteOmega27RE1
open Goldbach.ReturnMomentOperatorBounds hiding det2 distZ
open ReflectedOperatorWalkMoment
open RootFiberWalk
open RootCountAndLineEquidist
open RootToIntegral2R
open Proposition45OneEdge
open Lemma31AndCor32Concrete
open OneEdgeLineCount
open GoodStateAndLatticeBox
open Goldbach.ReflectedBlockConjugacy
open ConservativeMinorArcAssembly

noncomputable section

/-! ## Section 1: Exact Manuscript Definitions (`Q_Y_sgn`, `Q_Y_maj`, `H_N`, `A_N`, `C_N`) -/

section ManuscriptDefinitions

/-- Vaughan roughness threshold `Z = exp(L^0.24)` for the conservative `K = 26` datum
(`paper/main.tex` Table 1, line 227). -/
def omega27Z (L : ℝ) : ℝ :=
  Real.exp (L ^ (0.24 : ℝ))

/-- `Z`-roughness predicate `R_Z(m) = 1` (`paper/main.tex` line 111):
every prime factor of `m` strictly exceeds `Z`. -/
def IsZRough (Z : ℝ) (m : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ m → Z < (p : ℝ)

/-- Manuscript coefficient class `𝒞_N(M; B, Z)` (`paper/main.tex` line 129):
sequences supported on `(M, 2 M]` with `R_Z(m) = 1`, `(m, N) = 1`, and `‖α m‖ ≤ B`. -/
def InCoeffClass (N : ℕ) (M Z B : ℝ) (α : ℕ → ℂ) : Prop :=
  (∀ m : ℕ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ IsZRough Z m ∧ Nat.Coprime m N) ∧
  (∀ m : ℕ, ‖α m‖ ≤ B)

/-- Band prime product set `A_N = {∏_{i=1}^{26} p_i : p_i ∈ P_i^N}` (`paper/main.tex` line 115). -/
def omega27MarkSet (N : ℕ) (L : ℝ) : Finset ℕ :=
  (Fintype.piFinset (fun i : Fin 26 => omega27Band N L i)).image (fun p => ∏ i : Fin 26, p i)

/-- Union of all 26 punctured prime bands `⋃_{i=1}^{26} P_i^N`. -/
def omega27BandUnion (N : ℕ) (L : ℝ) : Finset ℕ :=
  Finset.univ.biUnion (fun i : Fin 26 => omega27Band N L i)

/-- Unique band-prime factorization when the 26 prime bands are disjoint. -/
lemma prod_omega27Band_eq_imp {N : ℕ} {L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {p q : Fin 26 → ℕ}
    (hp' : ∀ i : Fin 26, p i ∈ omega27Band N L i)
    (hq' : ∀ i : Fin 26, q i ∈ omega27Band N L i)
    (heq : ∏ i : Fin 26, p i = ∏ i : Fin 26, q i) : p = q := by
  funext i
  have hprime_pi : Nat.Prime (p i) := (mem_omega27Band_iff.mp (hp' i)).1
  have hdvd : p i ∣ ∏ j : Fin 26, q j := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  have hex : ∃ j ∈ (Finset.univ : Finset (Fin 26)), p i ∣ q j :=
    (Prime.dvd_finset_prod_iff hprime_pi.prime _).mp hdvd
  rcases hex with ⟨j, _, hpi_qj⟩
  have hprime_qj : Nat.Prime (q j) := (mem_omega27Band_iff.mp (hq' j)).1
  have heq_ij : p i = q j := (Nat.prime_dvd_prime_iff_eq hprime_pi hprime_qj).mp hpi_qj
  have hij : i = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (hP_disj hne) (hp' i) (heq_ij ▸ hq' j)
  subst hij
  exact heq_ij

/-- Unique band-prime factorization on `Fintype.piFinset (omega27Band N L)` when bands are disjoint. -/
lemma prod_omega27Band_injOn {N : ℕ} {L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂))) :
    Set.InjOn (fun p : Fin 26 → ℕ => ∏ i : Fin 26, p i)
      (Fintype.piFinset (fun i : Fin 26 => omega27Band N L i) : Set (Fin 26 → ℕ)) :=
  fun _ hp _ hq heq => prod_omega27Band_eq_imp hP_disj (Fintype.mem_piFinset.mp hp) (Fintype.mem_piFinset.mp hq) heq

/-- Basic arithmetic and size properties of every mark `a ∈ omega27MarkSet N L`. -/
lemma mem_omega27MarkSet_props {N : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {a : ℕ} (ha : a ∈ omega27MarkSet N L) :
    Squarefree a ∧ Nat.Coprime a N ∧ 2 ≤ a ∧
    Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) < (a : ℝ) ∧
    (a : ℝ) ≤ Real.exp (52 * L ^ ((0.001 : ℝ) + 26 / 27000)) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ a → p ∈ omega27BandUnion N L ∧
      (p : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ))) := by
  rcases Finset.mem_image.mp ha with ⟨f, hf, rfl⟩
  have hf' : ∀ i : Fin 26, f i ∈ omega27Band N L i := Fintype.mem_piFinset.mp hf
  have hprime : ∀ i : Fin 26, Nat.Prime (f i) := fun i => (mem_omega27Band_iff.mp (hf' i)).1
  have hcopN : ∀ i : Fin 26, Nat.Coprime (f i) N := fun i =>
    (hprime i).coprime_iff_not_dvd.mpr (mem_omega27Band_iff.mp (hf' i)).2.1
  have hinj : Function.Injective f := by
    intro i₁ i₂ h12
    by_contra hne
    exact Finset.disjoint_left.mp (hP_disj hne) (hf' i₁) (h12 ▸ hf' i₂)
  have hsq : Squarefree (∏ i : Fin 26, f i) := by
    have hpw : Pairwise (fun i₁ i₂ : Fin 26 => Nat.Coprime (f i₁) (f i₂)) := fun i₁ i₂ hne =>
      (Nat.coprime_primes (hprime i₁) (hprime i₂)).mpr (fun h => hne (hinj h))
    have hsub : ∀ s : Finset (Fin 26), Squarefree (∏ i ∈ s, f i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Nat.squarefree_mul_iff]
        exact ⟨Nat.Coprime.prod_right (fun j hj => hpw (fun heq => hi (heq ▸ hj))),
          (hprime i).squarefree, ih⟩
    exact hsub Finset.univ
  have hcop : Nat.Coprime (∏ i : Fin 26, f i) N :=
    Nat.Coprime.prod_left (fun i _ => hcopN i)
  have hge2 : 2 ≤ ∏ i : Fin 26, f i := by
    have h0 : 2 ≤ f 0 := (hprime 0).two_le
    have hdvd : f 0 ∣ ∏ i : Fin 26, f i := Finset.dvd_prod_of_mem f (Finset.mem_univ 0)
    have hpos : 0 < ∏ i : Fin 26, f i := Finset.prod_pos (fun i _ => (hprime i).pos)
    exact h0.trans (Nat.le_of_dvd hpos hdvd)
  have hlo : Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) < ((∏ i : Fin 26, f i : ℕ) : ℝ) := by
    push_cast
    have h1 : ∀ i : Fin 26, Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)) < (f i : ℝ) := fun i =>
      lt_of_le_of_lt (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (omega27BandExp_ge_amin i)))
        (mem_omega27Band_iff.mp (hf' i)).2.2.1
    calc
      Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000))
          = ∏ _i : Fin 26, Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; norm_num
      _ < ∏ i : Fin 26, (f i : ℝ) :=
            Finset.prod_lt_prod (fun _ _ => Real.exp_pos _) (fun i _ => le_of_lt (h1 i)) ⟨0, Finset.mem_univ _, h1 0⟩
  have hhi : ((∏ i : Fin 26, f i : ℕ) : ℝ) ≤ Real.exp (52 * L ^ ((0.001 : ℝ) + 26 / 27000)) := by
    push_cast
    have h1 : ∀ i : Fin 26, (f i : ℝ) ≤ Real.exp (2 * L ^ ((0.001 : ℝ) + 26 / 27000)) := fun i =>
      (mem_omega27Band_iff.mp (hf' i)).2.2.2.trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL (omega27BandExp_le_amax i)) (by norm_num)))
    calc
      ∏ i : Fin 26, (f i : ℝ)
          ≤ ∏ _i : Fin 26, Real.exp (2 * L ^ ((0.001 : ℝ) + 26 / 27000)) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => h1 i)
      _ = Real.exp (52 * L ^ ((0.001 : ℝ) + 26 / 27000)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hpf : ∀ p : ℕ, Nat.Prime p → p ∣ ∏ i : Fin 26, f i →
      p ∈ omega27BandUnion N L ∧ (p : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ)) := by
    intro p hp hdvd
    rcases (Prime.dvd_finset_prod_iff hp.prime _).mp hdvd with ⟨i, _, hpfi⟩
    have heq : p = f i := (Nat.prime_dvd_prime_iff_eq hp (hprime i)).mp hpfi
    subst heq
    refine ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hf' i⟩, ?_⟩
    exact (mem_omega27Band_iff.mp (hf' i)).2.2.2.trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (le_of_lt (omega27BandExp_bounds i).2)) (by norm_num)))
  exact ⟨hsq, hcop, hge2, hlo, hhi, hpf⟩

/-- Every prime in `omega27BandUnion N L` is `≤ exp(2 * L^0.002)`, prime, and coprime to `N`. -/
lemma mem_omega27BandUnion_props {N : ℕ} {L : ℝ} (hL : 1 ≤ L) {p : ℕ} (hp : p ∈ omega27BandUnion N L) :
    Nat.Prime p ∧ Nat.Coprime p N ∧
    Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)) < (p : ℝ) ∧
    (p : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ)) := by
  rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
  have h := mem_omega27Band_iff.mp hpi
  refine ⟨h.1, h.1.coprime_iff_not_dvd.mpr h.2.1, ?_, ?_⟩
  · exact lt_of_le_of_lt (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (omega27BandExp_ge_amin i))) h.2.2.1
  · exact h.2.2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (le_of_lt (omega27BandExp_bounds i).2)) (by norm_num)))

/-- Reflected major-arc kernel `H_N(t; a, b)` (`paper/main.tex` eq. `(eq:HN-def)`, line 137):
`H_N(t; a, b) = ψ₁(t / (N Y)) * 1_{N ∣ t} * ∫_{M₁} e(φ (t/N - b + a)) dφ`. -/
def concreteHN (N : ℕ) (L Y : ℝ) (t : ℤ) (a b : ℕ) : ℝ :=
  if (N : ℤ) ∣ t then
    concretePsi1 (((t / (N : ℤ) : ℤ) : ℝ) / Y) *
      concreteKmaj L Y (t / (N : ℤ) - (b : ℤ) + (a : ℤ))
  else 0

/-- Exact integral identity matching `paper/main.tex` eq. `(eq:HN-def)`:
`(concreteHN N L Y t a b : ℂ) = ψ₁(t / (N Y)) * 1_{N ∣ t} * ∫_{M₁} e(φ (t/N - b + a)) dφ`. -/
theorem concreteHN_eq_integral {N : ℕ} (hN : 1 ≤ N) (L Y : ℝ) (t : ℤ) (a b : ℕ) :
    ((concreteHN N L Y t a b : ℝ) : ℂ) =
      if (N : ℤ) ∣ t then
        ((concretePsi1 ((t : ℝ) / ((N : ℝ) * Y)) : ℝ) : ℂ) *
          ∫ φ in concreteMajorArc L Y,
            Goldbach.ReturnMomentOperatorBounds.eC (φ * (((t / (N : ℤ) : ℤ) - (b : ℤ) + (a : ℤ) : ℤ) : ℝ))
      else 0 := by
  unfold concreteHN
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have hN0 : (N : ℤ) ≠ 0 := by omega
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hq : ((N : ℤ) * q) / (N : ℤ) = q := Int.mul_ediv_cancel_left q hN0
    rw [hq, integral_eC_concreteMajorArc_eq_real]
    push_cast
    congr 2
    have harg : ((N : ℝ) * (q : ℝ)) / ((N : ℝ) * Y) = (q : ℝ) / Y := by
      rw [mul_div_mul_left _ _ hNr]
    rw [harg]
  · simp

/-- Symmetry of the major-arc kernel: `concreteKmaj L Y (-n) = concreteKmaj L Y n`. -/
lemma concreteKmaj_neg (L Y : ℝ) (n : ℤ) :
    concreteKmaj L Y (-n) = concreteKmaj L Y n := by
  have h1 : ((concreteKmaj L Y (-n) : ℝ) : ℂ) = ((concreteKmaj L Y n : ℝ) : ℂ) := by
    rw [← integral_eC_concreteMajorArc_eq_real, ← integral_eC_concreteMajorArc_eq_real]
    have hconj : starRingEnd ℂ (∫ φ in concreteMajorArc L Y, Goldbach.ReturnMomentOperatorBounds.eC (φ * (n : ℝ))) =
        ∫ φ in concreteMajorArc L Y, Goldbach.ReturnMomentOperatorBounds.eC (φ * ((-n : ℤ) : ℝ)) := by
      have hconj_int : starRingEnd ℂ (∫ φ in concreteMajorArc L Y, Goldbach.ReturnMomentOperatorBounds.eC (φ * (n : ℝ))) =
          ∫ φ in concreteMajorArc L Y, starRingEnd ℂ (Goldbach.ReturnMomentOperatorBounds.eC (φ * (n : ℝ))) :=
        (integral_conj (f := fun φ : ℝ => Goldbach.ReturnMomentOperatorBounds.eC (φ * (n : ℝ)))
          (μ := volume.restrict (concreteMajorArc L Y))).symm
      rw [hconj_int]
      refine MeasureTheory.setIntegral_congr_fun (concreteMajorArc_measurableSet L Y) (fun φ _ => ?_)
      unfold Goldbach.ReturnMomentOperatorBounds.eC
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
      push_cast; ring
    rw [← hconj, integral_eC_concreteMajorArc_eq_real, Complex.conj_ofReal,
      ← integral_eC_concreteMajorArc_eq_real]
  exact Complex.ofReal_injective h1

/-- Finite range of nonzero `h ∈ ℤ \ {0}` sufficient to capture every solution of `N - m n = a h`
with `a ≥ 1`, `1 ≤ m ≤ ⌊2 M⌋`, `1 ≤ n ≤ ⌊2 N₂⌋`. -/
def hRange (N : ℕ) (M N₂ : ℝ) : Finset ℤ :=
  let H : ℤ := (N : ℤ) + 4 * ((Nat.floor (2 * M) : ℤ) * (Nat.floor (2 * N₂) : ℤ))
  (Finset.Icc (-H) H).erase 0

lemma mem_hRange_of_eq {N a m n : ℕ} {M N₂ : ℝ} {h : ℤ}
    (ha : 1 ≤ a) (hm : m ≤ Nat.floor (2 * M)) (hn : n ≤ Nat.floor (2 * N₂))
    (hh0 : h ≠ 0) (heq : (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h) :
    h ∈ hRange N M N₂ := by
  unfold hRange
  rw [Finset.mem_erase, Finset.mem_Icc]
  refine ⟨hh0, ?_⟩
  have hmn : (m : ℤ) * (n : ℤ) ≤ (Nat.floor (2 * M) : ℤ) * (Nat.floor (2 * N₂) : ℤ) :=
    mul_le_mul (by exact_mod_cast hm) (by exact_mod_cast hn) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have habs_ah : |(a : ℤ) * h| ≤ (N : ℤ) + 4 * ((Nat.floor (2 * M) : ℤ) * (Nat.floor (2 * N₂) : ℤ)) := by
    rw [← heq]
    have htri := abs_sub (N : ℤ) ((m : ℤ) * (n : ℤ))
    have hNnn : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg _
    have hmn_nn : (0 : ℤ) ≤ (m : ℤ) * (n : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [abs_of_nonneg hNnn, abs_of_nonneg hmn_nn] at htri
    linarith
  have habs_h : |h| ≤ |(a : ℤ) * h| := by
    have ha_abs : |(a : ℤ)| = (a : ℤ) := abs_of_nonneg (Nat.cast_nonneg a)
    rw [abs_mul, ha_abs]
    have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    nlinarith [abs_nonneg h]
  exact abs_le.mp (habs_h.trans habs_ah)

/-- **Manuscript Reflected Bilinear Square `Q_Y^{sgn}(α, β)` (`paper/main.tex` eq. `(eq:QY-sgn)`):**
`(∏_{i=1}^{26} V_i^N)^{-2} ∑_{h ≠ 0} |∑_{a ∈ A_N} ψ₀(a/Y) ∑_{N - m n = a h} α_m β_n|²`. -/
def Q_Y_sgn (N : ℕ) (M N₂ Y L : ℝ) (α β : ℕ → ℂ) : ℂ :=
  (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
  ∑ h ∈ hRange N M N₂,
    ((‖∑ a ∈ omega27MarkSet N L,
        ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
          ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
            if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h then α m * β n else 0‖ ^ 2 : ℝ) : ℂ)

/-- **Manuscript Reflected Major-Arc Square `Q_Y^{(N), maj}(α, β)` (`paper/main.tex` eq. `(eq:QY-maj)`):**
`(∏_{i=1}^{26} V_i^N)^{-2} ∑_{a, b ∈ A_N} ψ₀(a/Y) ψ₀(b/Y) ∑_{m,n,r,s} α_m conj(α_r) β_n conj(β_s) H_N(b m n - a r s; a, b)`. -/
def Q_Y_maj (N : ℕ) (M N₂ Y L : ℝ) (α β : ℕ → ℂ) : ℂ :=
  (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
  ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
    ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
    ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
      ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
        ∑ r ∈ Finset.Icc 1 (Nat.floor (2 * M)),
          ∑ s ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
            α m * star (α r) * β n * star (β s) *
              ((concreteHN N L Y ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b : ℝ) : ℂ)

open Classical in
/-- Exact expansion of `Q_Y_sgn` into the `(a, b, m, n, r, s)` sum (`paper/main.tex` line 141). -/
lemma Q_Y_sgn_expand {N : ℕ} {M N₂ Y L : ℝ} (hL : 1 ≤ L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (α β : ℕ → ℂ) :
    Q_Y_sgn N M N₂ Y L α β =
      (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
      ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
        ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
          ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
            ∑ r ∈ Finset.Icc 1 (Nat.floor (2 * M)),
              ∑ s ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
                α m * star (α r) * β n * star (β s) *
                  if (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
                      (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) then (1 : ℂ) else 0 := by
  classical
  unfold Q_Y_sgn
  congr 1
  let boxM := Finset.Icc 1 (Nat.floor (2 * M))
  let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hterm : ∀ h ∈ hRange N M N₂,
      ((‖∑ a ∈ omega27MarkSet N L,
          ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
          ∑ m ∈ boxM, ∑ n ∈ boxN2,
            if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h then α m * β n else 0‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
        ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
        ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
          α m * star (α r) * β n * star (β s) *
            if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
               (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h then (1 : ℂ) else 0 := by
    intro h _
    rw [hnorm_sq, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    rw [star_mul, star_sum, Complex.star_def, Complex.conj_ofReal]
    simp_rw [map_sum, apply_ite (starRingEnd ℂ), map_mul, map_zero, ← Complex.star_def]
    rw [show (((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) * (∑ m ∈ boxM, ∑ n ∈ boxN2,
          if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h then α m * β n else 0)) *
        ((∑ r ∈ boxM, ∑ s ∈ boxN2,
          if (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h then star (α r) * star (β s) else 0) *
          ((concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ)) =
        ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
        ((∑ m ∈ boxM, ∑ n ∈ boxN2,
          if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h then α m * β n else 0) *
         (∑ r ∈ boxM, ∑ s ∈ boxN2,
          if (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h then star (α r) * star (β s) else 0)) by
      push_cast; ring]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ =>
      Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))))
    split_ifs <;> simp_all [mul_comm, mul_left_comm, mul_assoc]
  rw [Finset.sum_congr rfl hterm]
  -- Swap `∑ h` all the way inside `(a, b, m, n, r, s)`.
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  have ha2 : 2 ≤ a := (mem_omega27MarkSet_props hL hP_disj ha).2.2.1
  have ha0 : (a : ℤ) ≠ 0 := by omega
  by_cases hex : ∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
      (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h
  · rw [if_pos hex]
    rcases hex with ⟨h₀, hh0, hmn, hrs⟩
    have hh0_mem : h₀ ∈ hRange N M N₂ :=
      mem_hRange_of_eq (by omega) (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hn).2 hh0 hmn
    rw [Finset.sum_eq_single h₀]
    · simp [hmn, hrs]
    · intro h _ hne
      rw [if_neg]
      rintro ⟨hmn', _⟩
      exact hne (mul_left_cancel₀ ha0 (hmn'.symm.trans hmn))
    · intro hnot; exact absurd hh0_mem hnot
  · rw [if_neg hex]
    refine Finset.sum_eq_zero (fun h hh => ?_)
    have hh0 : h ≠ 0 := (Finset.mem_erase.mp hh).1
    rw [if_neg]
    rintro ⟨hmn, hrs⟩
    exact hex ⟨h, hh0, hmn, hrs⟩

/-- Vanishing of both `Q_Y_sgn` and `Q_Y_maj` outside the active mark range
`exp(26 L^{a_min}) / 4 ≤ Y ≤ exp(52 L^{0.002})` (`paper/main.tex` line 144). -/
theorem Q_Y_vanish_outside_active_Y {N : ℕ} {M N₂ Y L : ℝ} (hL : 1 ≤ L) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hout : Y < Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) / 4 ∨
      Real.exp (52 * L ^ (0.002 : ℝ)) < Y)
    (α β : ℕ → ℂ) :
    Q_Y_sgn N M N₂ Y L α β = 0 ∧ Q_Y_maj N M N₂ Y L α β = 0 := by
  have hpsi0 : ∀ a ∈ omega27MarkSet N L, concretePsi0 ((a : ℝ) / Y) = 0 := by
    intro a ha
    have hpr := mem_omega27MarkSet_props hL hP_disj ha
    apply concretePsi0_eq_zero_of_not_mem
    rintro ⟨h1, h4⟩
    rcases hout with hlo | hhi
    · have h4Y : (a : ℝ) < 4 * Y := (div_lt_iff₀ hY).mp h4
      linarith [hpr.2.2.2.1]
    · have h1Y : Y < (a : ℝ) := (one_lt_div hY).mp h1
      have hmax : Real.exp (52 * L ^ ((0.001 : ℝ) + 26 / 27000)) ≤ Real.exp (52 * L ^ (0.002 : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num))
      linarith [hpr.2.2.2.2.1]
  constructor
  · unfold Q_Y_sgn
    have : ∀ h ∈ hRange N M N₂,
        (‖∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
            ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
              if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h then α m * β n else 0‖ ^ 2 : ℝ) = 0 := by
      intro h _
      have hz : (∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
            ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
              if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h then α m * β n else 0) = 0 :=
        Finset.sum_eq_zero (fun a ha => by rw [hpsi0 a ha]; simp)
      rw [hz, norm_zero, zero_pow (by norm_num)]
    rw [Finset.sum_eq_zero (fun h hh => by rw [this h hh]; simp), mul_zero]
  · unfold Q_Y_maj
    rw [Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun b _ => by rw [hpsi0 a ha]; simp)), mul_zero]

/-- 4-homogeneity of `Q_Y_sgn - Q_Y_maj` under scaling `α, β` by a real `c`. -/
lemma Q_Y_diff_smul {N : ℕ} {M N₂ Y L c : ℝ} (α β : ℕ → ℂ) :
    Q_Y_sgn N M N₂ Y L (fun m => (c : ℂ) * α m) (fun n => (c : ℂ) * β n) -
    Q_Y_maj N M N₂ Y L (fun m => (c : ℂ) * α m) (fun n => (c : ℂ) * β n) =
      ((c ^ 4 : ℝ) : ℂ) * (Q_Y_sgn N M N₂ Y L α β - Q_Y_maj N M N₂ Y L α β) := by
  have hsgn : Q_Y_sgn N M N₂ Y L (fun m => (c : ℂ) * α m) (fun n => (c : ℂ) * β n) =
      ((c ^ 4 : ℝ) : ℂ) * Q_Y_sgn N M N₂ Y L α β := by
    unfold Q_Y_sgn
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    have hinner :
        (∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
            ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
              if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h then ((c : ℂ) * α m) * ((c : ℂ) * β n) else 0) =
        ((c ^ 2 : ℝ) : ℂ) *
        (∑ a ∈ omega27MarkSet N L, ((concretePsi0 ((a : ℝ) / Y) : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
            ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
              if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h then α m * β n else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      split_ifs <;> (simp [sq]; try ring)
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c), mul_pow]
    push_cast; ring
  have hmaj : Q_Y_maj N M N₂ Y L (fun m => (c : ℂ) * α m) (fun n => (c : ℂ) * β n) =
      ((c ^ 4 : ℝ) : ℂ) * Q_Y_maj N M N₂ Y L α β := by
    unfold Q_Y_maj
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  rw [hsgn, hmaj, mul_sub]

end ManuscriptDefinitions

/-! ## Section 2: Elementary Divisor-Square Progression Bound & Proposition 4.1(1) / `1 - w_N` Bounds -/

section DivisorSquareAndProp41Part1

/-- Harmonic partial sum bound `∑_{d=1}^T 1/d ≤ 1 + log T` for all `T ≥ 1`. -/
lemma harmonic_sum_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ d ∈ Finset.Icc 1 T, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (T : ℝ) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hratio : 1 - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hk1_pos]; ring
      have hexp := Real.add_one_le_exp (-(1 / ((k + 1 : ℕ) : ℝ)))
      have hpos_r : 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hk_pos hk1_pos
      have hlog := Real.log_le_log hpos_r (by linarith : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((k + 1 : ℕ) : ℝ))))
      rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hk1_pos), Real.log_exp] at hlog
      linarith
    linarith

/-- Elementary count of `k ∈ [1, T]` with `m ∣ k` and `k ≡ N (mod a)` when `gcd(m, a) = 1`:
at most `T / (a * m) + 1`. -/
lemma card_prog_coprime_le {T a m N : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) (hcop : Nat.Coprime m a) :
    (((Finset.Icc 1 T).filter (fun k => m ∣ k ∧ k % a = N % a)).card : ℝ) ≤
      (T : ℝ) / ((a : ℝ) * (m : ℝ)) + 1 := by
  set S := (Finset.Icc 1 T).filter (fun k => m ∣ k ∧ k % a = N % a)
  by_cases hne : S.Nonempty
  · let k₀ := S.min' hne
    have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hne
    have hk₀_ge1 : 1 ≤ k₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₀_mem).1).1
    have hk₀_m : m ∣ k₀ := (Finset.mem_filter.mp hk₀_mem).2.1
    have hk₀_a : k₀ % a = N % a := (Finset.mem_filter.mp hk₀_mem).2.2
    have hsub : S ⊆ (Finset.range (T / (a * m) + 1)).image (fun q => k₀ + q * (a * m)) := by
      intro k hk
      have hk_ge : k₀ ≤ k := Finset.min'_le S k hk
      have hk_leT : k ≤ T := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      have hk_m : m ∣ k := (Finset.mem_filter.mp hk).2.1
      have hk_a : k % a = N % a := (Finset.mem_filter.mp hk).2.2
      have hdvd_m : m ∣ (k - k₀) := Nat.dvd_sub hk_m hk₀_m
      have hdvd_a : a ∣ (k - k₀) := by
        have hmod : k ≡ k₀ [MOD a] := hk_a.trans hk₀_a.symm
        exact (Nat.modEq_iff_dvd' hk_ge).mp hmod.symm
      have hdvd_am : a * m ∣ (k - k₀) := by
        rw [mul_comm]; exact hcop.mul_dvd_of_dvd_of_dvd hdvd_m hdvd_a
      rcases hdvd_am with ⟨q, hq⟩
      have ham_pos : 0 < a * m := Nat.mul_pos ha hm
      have hq' : q * (a * m) = k - k₀ := by rw [mul_comm, hq]
      have hq_le : q ≤ T / (a * m) := by
        rw [Nat.le_div_iff_mul_le ham_pos]
        omega
      refine Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    have hcn : S.card ≤ T / (a * m) + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hcr : (S.card : ℝ) ≤ ((T / (a * m) : ℕ) : ℝ) + 1 := by exact_mod_cast hcn
    have hdiv : ((T / (a * m) : ℕ) : ℝ) ≤ (T : ℝ) / ((a * m : ℕ) : ℝ) := Nat.cast_div_le
    push_cast at hdiv
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-- Number of ordered divisor triples `(d₁, d₂, d₃)` with `d₁ * d₂ * d₃ = m`. -/
def tau3 (m : ℕ) : ℕ :=
  ((m.divisors ×ˢ m.divisors ×ˢ m.divisors).filter (fun d => d.1 * d.2.1 * d.2.2 = m)).card

/-- **Elementary Divisor-Square Inequality `τ(k)^2 ≤ 4 ∑_{m ∣ k, m^4 ≤ T^3} τ₃(m)`:**
proved via the explicit injection `(d₁, d₂) ↦ (gcd(d₁, d₂), d₁/gcd, d₂/gcd)` into
`{(a, b, c) : a * b * c ∣ k}` and pigeonhole on `a * b * c * d = k`. -/
lemma divisor_sq_le_four_sum_tau3 {T k : ℕ} (hk1 : 1 ≤ k) (hkT : k ≤ T) :
    k.divisors.card ^ 2 ≤
      4 * ∑ m ∈ k.divisors.filter (fun m => m ^ 4 ≤ T ^ 3), tau3 m := by
  let Q4 := (k.divisors ×ˢ k.divisors ×ˢ k.divisors ×ˢ k.divisors).filter
    (fun q => q.1 * q.2.1 * q.2.2.1 * q.2.2.2 = k)
  -- Step 1: `τ(k)^2 ≤ |Q4|` via `(d₁, d₂) ↦ (g, d₁/g, d₂/g, k/(lcm d₁ d₂))`.
  have h1 : k.divisors.card ^ 2 ≤ Q4.card := by
    let f : ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun p =>
      let g := Nat.gcd p.1 p.2
      (g, p.1 / g, p.2 / g, k / (g * (p.1 / g) * (p.2 / g)))
    have hsub : (k.divisors ×ˢ k.divisors).image f ⊆ Q4 := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨d₁, d₂⟩, hd, rfl⟩
      rcases Finset.mem_product.mp hd with ⟨hd₁, hd₂⟩
      have hd₁k : d₁ ∣ k := Nat.dvd_of_mem_divisors hd₁
      have hd₂k : d₂ ∣ k := Nat.dvd_of_mem_divisors hd₂
      have hk0 : k ≠ 0 := by omega
      let g := Nat.gcd d₁ d₂
      have hg_d1 : g ∣ d₁ := Nat.gcd_dvd_left d₁ d₂
      have hg_d2 : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
      have hd1_eq : g * (d₁ / g) = d₁ := Nat.mul_div_cancel' hg_d1
      have hd2_eq : g * (d₂ / g) = d₂ := Nat.mul_div_cancel' hg_d2
      have hcop : Nat.Coprime (d₁ / g) (d₂ / g) := by
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_dvd_of_pos hd₁k (by omega))
        exact Nat.coprime_div_gcd_div_gcd hg_pos
      have hlcm : g * (d₁ / g) * (d₂ / g) ∣ k := by
        have hd1' : d₁ ∣ k := hd₁k
        have hd2' : d₂ / g ∣ k := (Nat.div_dvd_of_dvd hg_d2).trans hd₂k
        have : g * (d₁ / g) * (d₂ / g) = d₁ * (d₂ / g) := by rw [hd1_eq]
        rw [this]
        have hcop' : Nat.Coprime d₁ (d₂ / g) → d₁ * (d₂ / g) ∣ k := fun hc => hc.mul_dvd_of_dvd_of_dvd hd1' hd2'
        -- Instead use `Nat.lcm_dvd` directly: `lcm d₁ d₂ = g * (d₁ / g) * (d₂ / g)`!
        have hlcm_eq : Nat.lcm d₁ d₂ = g * (d₁ / g) * (d₂ / g) := by
          have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_dvd_of_pos hd₁k (by omega))
          have hmul : g * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
          have hmul2 : g * (g * (d₁ / g) * (d₂ / g)) = d₁ * d₂ := by
            calc
              g * (g * (d₁ / g) * (d₂ / g)) = (g * (d₁ / g)) * (g * (d₂ / g)) := by ring
              _ = d₁ * d₂ := by rw [hd1_eq, hd2_eq]
          exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans hmul2.symm)
        rw [← this, ← hlcm_eq]
        exact Nat.lcm_dvd hd₁k hd₂k
      have hprod_eq : g * (d₁ / g) * (d₂ / g) * (k / (g * (d₁ / g) * (d₂ / g))) = k :=
        Nat.mul_div_cancel' hlcm
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg_d1.trans hd₁k, hk0⟩,
        Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hg_d1).trans hd₁k, hk0⟩,
          Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hg_d2).trans hd₂k, hk0⟩,
            Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hlcm, hk0⟩⟩⟩⟩, hprod_eq⟩
    have hinj : Set.InjOn f ((k.divisors ×ˢ k.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
      have h1 : Nat.gcd a₁ a₂ = Nat.gcd b₁ b₂ := congrArg Prod.fst heq
      have h2 : a₁ / Nat.gcd a₁ a₂ = b₁ / Nat.gcd b₁ b₂ := congrArg (fun x => x.2.1) heq
      have h3 : a₂ / Nat.gcd a₁ a₂ = b₂ / Nat.gcd b₁ b₂ := congrArg (fun x => x.2.2.1) heq
      have ha1 : a₁ = b₁ := by
        rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ a₂), h2, h1, Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ b₂)]
      have ha2 : a₂ = b₂ := by
        rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ a₂), h3, h1, Nat.mul_div_cancel' (Nat.gcd_dvd_right b₁ b₂)]
      exact Prod.ext ha1 ha2
    calc
      k.divisors.card ^ 2 = (k.divisors ×ˢ k.divisors).card := by rw [Finset.card_product, sq]
      _ = ((k.divisors ×ˢ k.divisors).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Q4.card := Finset.card_le_card hsub
  -- Step 2: `|Q4| ≤ 4 * ∑_{m ∣ k, m^4 ≤ T^3} tau3 m`: at least one of the 4 factors is `≥ k^(1/4)`,
  -- so the product of the remaining 3 factors satisfies `m^4 ≤ k^3 ≤ T^3`!
  let B := k.divisors.filter (fun m => m ^ 4 ≤ T ^ 3)
  let Q_small := Q4.filter (fun q => (q.1 * q.2.1 * q.2.2.1) ^ 4 ≤ T ^ 3)
  have hQ_small_card : Q_small.card ≤ ∑ m ∈ B, tau3 m := by
    have hsub : Q_small ⊆ B.biUnion (fun m =>
        ((m.divisors ×ˢ m.divisors ×ˢ m.divisors).filter (fun d => d.1 * d.2.1 * d.2.2 = m)).image
          (fun d => (d.1, d.2.1, d.2.2, k / m))) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq4, hsm⟩
      rcases Finset.mem_filter.mp hq4 with ⟨_, hprod⟩
      set m := q.1 * q.2.1 * q.2.2.1
      have hm_dvd : m ∣ k := ⟨q.2.2.2, hprod.symm⟩
      have hm_mem : m ∈ B := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm_dvd, by omega⟩, hsm⟩
      have hm_ne : m ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; omega
      have hq4_eq : k / m = q.2.2.2 := by rw [← hprod, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm_ne)]
      refine Finset.mem_biUnion.mpr ⟨m, hm_mem, Finset.mem_image.mpr ⟨(q.1, q.2.1, q.2.2.1), ?_, ?_⟩⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q.2.1 * q.2.2.1, by dsimp [m]; ring⟩, hm_ne⟩,
          Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q.1 * q.2.2.1, by dsimp [m]; ring⟩, hm_ne⟩,
            Nat.mem_divisors.mpr ⟨⟨q.1 * q.2.1, by dsimp [m]; ring⟩, hm_ne⟩⟩⟩, rfl⟩
      · simp [hq4_eq]
    calc
      Q_small.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ m ∈ B, (((m.divisors ×ˢ m.divisors ×ˢ m.divisors).filter (fun d => d.1 * d.2.1 * d.2.2 = m)).image
            (fun d => (d.1, d.2.1, d.2.2, k / m))).card := Finset.card_biUnion_le
      _ ≤ ∑ m ∈ B, tau3 m := Finset.sum_le_sum (fun m _ => Finset.card_image_le)
  -- Four cyclic rotations cover all of `Q4` from `Q_small`.
  let r1 : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q => (q.2.1, q.2.2.1, q.2.2.2, q.1)
  let r2 : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q => (q.2.2.1, q.2.2.2, q.1, q.2.1)
  let r3 : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q => (q.2.2.2, q.1, q.2.1, q.2.2.1)
  have hcover : Q4 ⊆ Q_small ∪ Q_small.image r1 ∪ Q_small.image r2 ∪ Q_small.image r3 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hmem, hprod⟩
    rcases Finset.mem_product.mp hmem with ⟨hd1, hmem2⟩
    rcases Finset.mem_product.mp hmem2 with ⟨hd2, hmem3⟩
    rcases Finset.mem_product.mp hmem3 with ⟨hd3, hd4⟩
    have hmax : k ≤ max (max q.1 q.2.1) (max q.2.2.1 q.2.2.2) ^ 4 := by
      set M := max (max q.1 q.2.1) (max q.2.2.1 q.2.2.2)
      have h1 : q.1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : q.2.1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      have h3 : q.2.2.1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have h4 : q.2.2.2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      calc
        k = q.1 * q.2.1 * q.2.2.1 * q.2.2.2 := hprod.symm
        _ ≤ M * M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
        _ = M ^ 4 := by ring
    have hbound : ∀ x y : ℕ, x * y = k → k ≤ y ^ 4 → x ^ 4 ≤ T ^ 3 := by
      intro x y hxy hy
      have hx4 : x ^ 4 * k ≤ k ^ 4 := by
        calc
          x ^ 4 * k ≤ x ^ 4 * y ^ 4 := Nat.mul_le_mul_left _ hy
          _ = (x * y) ^ 4 := by rw [mul_pow]
          _ = k ^ 4 := by rw [hxy]
      have hx4' : x ^ 4 ≤ k ^ 3 := by
        have hk0 : 0 < k := by omega
        have : x ^ 4 * k ≤ k ^ 3 * k := by simpa [pow_succ] using hx4
        exact Nat.le_of_mul_le_mul_right this hk0
      exact hx4'.trans (Nat.pow_le_pow_left hkT 3)
    -- Case split on which of the 4 entries attains the maximum!
    have hcases : k ≤ q.2.2.2 ^ 4 ∨ k ≤ q.1 ^ 4 ∨ k ≤ q.2.1 ^ 4 ∨ k ≤ q.2.2.1 ^ 4 := by
      set M := max (max q.1 q.2.1) (max q.2.2.1 q.2.2.2)
      rcases max_choice (max q.1 q.2.1) (max q.2.2.1 q.2.2.2) with hL | hR
      · rcases max_choice q.1 q.2.1 with h1 | h2
        · right; left; rwa [← h1, ← hL]
        · right; right; left; rwa [← h2, ← hL]
      · rcases max_choice q.2.2.1 q.2.2.2 with h3 | h4
        · right; right; right; rwa [← h3, ← hR]
        · left; rwa [← h4, ← hR]
    simp only [Finset.mem_union, Finset.mem_image]
    rcases hcases with hc4 | hc1 | hc2 | hc3
    · left; left; left
      exact Finset.mem_filter.mpr ⟨hq, hbound (q.1 * q.2.1 * q.2.2.1) q.2.2.2 hprod hc4⟩
    · right
      refine ⟨(q.2.1, q.2.2.1, q.2.2.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hd2, Finset.mem_product.mpr ⟨hd3, Finset.mem_product.mpr ⟨hd4, hd1⟩⟩⟩,
          by linarith [hprod]⟩, hbound (q.2.1 * q.2.2.1 * q.2.2.2) q.1 (by linarith [hprod]) hc1⟩, rfl⟩
    · left; right
      refine ⟨(q.2.2.1, q.2.2.2, q.1, q.2.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hd3, Finset.mem_product.mpr ⟨hd4, Finset.mem_product.mpr ⟨hd1, hd2⟩⟩⟩,
          by linarith [hprod]⟩, hbound (q.2.2.1 * q.2.2.2 * q.1) q.2.1 (by linarith [hprod]) hc2⟩, rfl⟩
    · left; left; right
      refine ⟨(q.2.2.2, q.1, q.2.1, q.2.2.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hd4, Finset.mem_product.mpr ⟨hd1, Finset.mem_product.mpr ⟨hd2, hd3⟩⟩⟩,
          by linarith [hprod]⟩, hbound (q.2.2.2 * q.1 * q.2.1) q.2.2.1 (by linarith [hprod]) hc3⟩, rfl⟩
  have hQ4_card : Q4.card ≤ 4 * Q_small.card := by
    calc
      Q4.card ≤ (Q_small ∪ Q_small.image r1 ∪ Q_small.image r2 ∪ Q_small.image r3).card :=
        Finset.card_le_card hcover
      _ ≤ (Q_small ∪ Q_small.image r1 ∪ Q_small.image r2).card + (Q_small.image r3).card :=
        Finset.card_union_le _ _
      _ ≤ (Q_small ∪ Q_small.image r1).card + (Q_small.image r2).card + (Q_small.image r3).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ Q_small.card + (Q_small.image r1).card + (Q_small.image r2).card + (Q_small.image r3).card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ Q_small.card + Q_small.card + Q_small.card + Q_small.card :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left Finset.card_image_le _) Finset.card_image_le) Finset.card_image_le
      _ = 4 * Q_small.card := by ring
  exact h1.trans (hQ4_card.trans (Nat.mul_le_mul_left 4 hQ_small_card))

/-- **Elementary Divisor-Square Progression Bound (`Aquila Lemma 4.8`, `paper/main.tex` line 507):**
for all `1 ≤ T`, `1 ≤ a` with `a^4 ≤ T` and `Nat.Coprime a N`,
`∑_{1 ≤ k ≤ T, k ≡ N (mod a)} τ(k)^2 ≤ 8 * (T / a) * (1 + log T)^3`. -/
theorem sum_divisor_sq_prog_le {T a N : ℕ} (hT : 1 ≤ T) (ha : 1 ≤ a) (ha4 : a ^ 4 ≤ T)
    (haN : Nat.Coprime a N) :
    ∑ k ∈ (Finset.Icc 1 T).filter (fun k => k % a = N % a), ((k.divisors.card : ℝ) ^ 2) ≤
      8 * ((T : ℝ) / (a : ℝ)) * (1 + Real.log (T : ℝ)) ^ 3 := by
  let Sprog := (Finset.Icc 1 T).filter (fun k => k % a = N % a)
  let M0 := (Finset.Icc 1 T).filter (fun m => m ^ 4 ≤ T ^ 3 ∧ Nat.Coprime m a)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hlogT_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  -- Step 1: swap `∑ k ∈ Sprog` and `∑ m ∈ M0` using `divisor_sq_le_four_sum_tau3`.
  have hstep1 :
      ∑ k ∈ Sprog, ((k.divisors.card : ℝ) ^ 2) ≤
        4 * ∑ m ∈ M0, (tau3 m : ℝ) * (((Sprog.filter (fun k => m ∣ k)).card : ℝ)) := by
    have hk_bd : ∀ k ∈ Sprog,
        ((k.divisors.card : ℝ) ^ 2) ≤
          4 * ∑ m ∈ M0, if m ∣ k then (tau3 m : ℝ) else 0 := by
      intro k hk
      have hk_Icc := (Finset.mem_filter.mp hk).1
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
      have hkT : k ≤ T := (Finset.mem_Icc.mp hk_Icc).2
      have hk_mod : k % a = N % a := (Finset.mem_filter.mp hk).2
      have hk_cop : Nat.Coprime k a := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hk_mod, ← Nat.gcd_rec]
        exact haN
      have hdiv_sub : k.divisors.filter (fun m => m ^ 4 ≤ T ^ 3) ⊆ M0.filter (fun m => m ∣ k) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmd, hm4⟩
        have hmk : m ∣ k := Nat.dvd_of_mem_divisors hmd
        have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hmk (by omega)
        have hmT : m ≤ T := (Nat.le_of_dvd (by omega) hmk).trans hkT
        have hm_cop : Nat.Coprime m a := hk_cop.coprime_dvd_left hmk
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmT⟩, hm4, hm_cop⟩, hmk⟩
      have hnat : k.divisors.card ^ 2 ≤ 4 * ∑ m ∈ M0.filter (fun m => m ∣ k), tau3 m :=
        (divisor_sq_le_four_sum_tau3 hk1 hkT).trans
          (Nat.mul_le_mul_left 4 (Finset.sum_le_sum_of_subset hdiv_sub))
      have hreal : ((k.divisors.card : ℝ) ^ 2) ≤ 4 * ∑ m ∈ M0.filter (fun m => m ∣ k), (tau3 m : ℝ) := by
        exact_mod_cast hnat
      rwa [Finset.sum_filter] at hreal
    calc
      ∑ k ∈ Sprog, ((k.divisors.card : ℝ) ^ 2)
          ≤ ∑ k ∈ Sprog, (4 * ∑ m ∈ M0, if m ∣ k then (tau3 m : ℝ) else 0) := Finset.sum_le_sum hk_bd
      _ = 4 * ∑ k ∈ Sprog, ∑ m ∈ M0, if m ∣ k then (tau3 m : ℝ) else 0 := by rw [← Finset.mul_sum]
      _ = 4 * ∑ m ∈ M0, ∑ k ∈ Sprog, if m ∣ k then (tau3 m : ℝ) else 0 := by rw [Finset.sum_comm]
      _ = 4 * ∑ m ∈ M0, (tau3 m : ℝ) * ((Sprog.filter (fun k => m ∣ k)).card : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 2: apply `card_prog_coprime_le` to each `m ∈ M0`.
  have hstep2 :
      ∑ m ∈ M0, (tau3 m : ℝ) * (((Sprog.filter (fun k => m ∣ k)).card : ℝ)) ≤
        ((T : ℝ) / (a : ℝ)) * (∑ m ∈ M0, (tau3 m : ℝ) / (m : ℝ)) + ∑ m ∈ M0, (tau3 m : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hm_cop : Nat.Coprime m a := (Finset.mem_filter.mp hm).2.2
    have hfilt : Sprog.filter (fun k => m ∣ k) = (Finset.Icc 1 T).filter (fun k => m ∣ k ∧ k % a = N % a) := by
      ext k; simp only [Sprog, Finset.mem_filter]; tauto
    rw [hfilt]
    have hcard := card_prog_coprime_le (T := T) (N := N) ha hm1 hm_cop
    have hmul := mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (tau3 m))
    calc
      (tau3 m : ℝ) * ((((Finset.Icc 1 T).filter (fun k => m ∣ k ∧ k % a = N % a)).card : ℝ))
          ≤ (tau3 m : ℝ) * ((T : ℝ) / ((a : ℝ) * (m : ℝ)) + 1) := hmul
      _ = ((T : ℝ) / (a : ℝ)) * ((tau3 m : ℝ) / (m : ℝ)) + (tau3 m : ℝ) := by ring
  -- Step 3: bound `∑ m ∈ M0, tau3 m / m ≤ (1 + log T)^3`.
  have hsum_recip : ∑ m ∈ M0, (tau3 m : ℝ) / (m : ℝ) ≤ (1 + Real.log (T : ℝ)) ^ 3 := by
    let box3 := Finset.Icc 1 T ×ˢ Finset.Icc 1 T ×ˢ Finset.Icc 1 T
    have hfib : ∑ m ∈ M0, (tau3 m : ℝ) / (m : ℝ) =
        ∑ m ∈ M0, ∑ d ∈ (m.divisors ×ˢ m.divisors ×ˢ m.divisors).filter (fun d => d.1 * d.2.1 * d.2.2 = m),
          ((1 : ℝ) / (d.1 : ℝ)) * ((1 : ℝ) / (d.2.1 : ℝ)) * ((1 : ℝ) / (d.2.2 : ℝ)) := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have hconst : ∀ d ∈ (m.divisors ×ˢ m.divisors ×ˢ m.divisors).filter (fun d => d.1 * d.2.1 * d.2.2 = m),
          ((1 : ℝ) / (d.1 : ℝ)) * ((1 : ℝ) / (d.2.1 : ℝ)) * ((1 : ℝ) / (d.2.2 : ℝ)) = 1 / (m : ℝ) := by
        intro d hd
        have heq : ((d.1 : ℝ) * (d.2.1 : ℝ) * (d.2.2 : ℝ)) = (m : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hd).2
        rw [← heq]; ring
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, tau3, mul_one_div]
    rw [hfib, ← Finset.sum_biUnion]
    · have hsub : M0.biUnion (fun m => (m.divisors ×ˢ m.divisors ×ˢ m.divisors).filter (fun d => d.1 * d.2.1 * d.2.2 = m)) ⊆
          box3 := by
        intro d hd
        rcases Finset.mem_biUnion.mp hd with ⟨m, hm, hd'⟩
        have hmT : m ≤ T := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hd').1 with ⟨hd1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨hd2, hd3⟩
        have hle : ∀ x, x ∈ m.divisors → x ∈ Finset.Icc 1 T := fun x hx =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hx) (by omega),
            (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hx)).trans hmT⟩
        exact Finset.mem_product.mpr ⟨hle d.1 hd1, Finset.mem_product.mpr ⟨hle d.2.1 hd2, hle d.2.2 hd3⟩⟩
      calc
        _ ≤ ∑ d ∈ box3, ((1 : ℝ) / (d.1 : ℝ)) * ((1 : ℝ) / (d.2.1 : ℝ)) * ((1 : ℝ) / (d.2.2 : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (∑ d ∈ Finset.Icc 1 T, (1 : ℝ) / (d : ℝ)) ^ 3 := by
              simp only [box3, Finset.sum_product, ← Finset.sum_mul, ← Finset.mul_sum]; ring
        _ ≤ (1 + Real.log (T : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) (harmonic_sum_le_one_add_log hT) 3
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      exact hne ((Finset.mem_filter.mp hd1).2.symm.trans (Finset.mem_filter.mp hd2).2)
  -- Step 4: bound `∑ m ∈ M0, tau3 m ≤ (T / a) * (1 + log T)^2`.
  have hsum_count : ∑ m ∈ M0, (tau3 m : ℝ) ≤ ((T : ℝ) / (a : ℝ)) * (1 + Real.log (T : ℝ)) ^ 2 := by
    let Q := M0.biUnion (fun m => (m.divisors ×ˢ m.divisors ×ˢ m.divisors).filter (fun d => d.1 * d.2.1 * d.2.2 = m))
    have hcard_eq : (∑ m ∈ M0, tau3 m) = Q.card := by
      rw [Finset.card_biUnion]
      · rfl
      · intro m₁ _ m₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        exact hne ((Finset.mem_filter.mp hd1).2.symm.trans (Finset.mem_filter.mp hd2).2)
    have hsubQ : Q ⊆ (Finset.Icc 1 T ×ˢ Finset.Icc 1 T).biUnion (fun p =>
        (Finset.Icc 1 (T / (a * p.1 * p.2))).image (fun d₃ => (p.1, p.2, d₃))) := by
      intro d hd
      rcases Finset.mem_biUnion.mp hd with ⟨m, hm, hd'⟩
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmT : m ≤ T := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hm4 : m ^ 4 ≤ T ^ 3 := (Finset.mem_filter.mp hm).2.1
      have ham : a * m ≤ T := by
        have h4 : (a * m) ^ 4 ≤ T ^ 4 := by
          calc
            (a * m) ^ 4 = a ^ 4 * m ^ 4 := mul_pow a m 4
            _ ≤ T * T ^ 3 := Nat.mul_le_mul ha4 hm4
            _ = T ^ 4 := by ring
        by_contra hgt
        push Not at hgt
        have := Nat.pow_lt_pow_left hgt (by norm_num : 4 ≠ 0)
        omega
      have hprod : d.1 * d.2.1 * d.2.2 = m := (Finset.mem_filter.mp hd').2
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hd').1 with ⟨hd1, h23⟩
      rcases Finset.mem_product.mp h23 with ⟨hd2, hd3⟩
      have hd1_pos : 1 ≤ d.1 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd1) (by omega)
      have hd2_pos : 1 ≤ d.2.1 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd2) (by omega)
      have hd3_pos : 1 ≤ d.2.2 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd3) (by omega)
      have hd1_le : d.1 ≤ T := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd1)).trans hmT
      have hd2_le : d.2.1 ≤ T := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd2)).trans hmT
      have hd3_le : d.2.2 ≤ T / (a * d.1 * d.2.1) := by
        rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos ha hd1_pos) hd2_pos)]
        have : d.2.2 * (a * d.1 * d.2.1) = a * m := by rw [← hprod]; ring
        omega
      refine Finset.mem_biUnion.mpr ⟨(d.1, d.2.1),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1_pos, hd1_le⟩, Finset.mem_Icc.mpr ⟨hd2_pos, hd2_le⟩⟩,
        Finset.mem_image.mpr ⟨d.2.2, Finset.mem_Icc.mpr ⟨hd3_pos, hd3_le⟩, rfl⟩⟩
    have hQn : Q.card ≤ ∑ p ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 T, T / (a * p.1 * p.2) := by
      calc
        Q.card ≤ _ := Finset.card_le_card hsubQ
        _ ≤ ∑ p ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 T,
              ((Finset.Icc 1 (T / (a * p.1 * p.2))).image (fun d₃ => (p.1, p.2, d₃))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ p ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 T, (Finset.Icc 1 (T / (a * p.1 * p.2))).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
        _ = ∑ p ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 T, T / (a * p.1 * p.2) := by simp
    have hQr : (Q.card : ℝ) ≤ ∑ p ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 T, ((T / (a * p.1 * p.2) : ℕ) : ℝ) := by
      exact_mod_cast hQn
    have hcast_eq : (∑ m ∈ M0, (tau3 m : ℝ)) = (Q.card : ℝ) := by exact_mod_cast hcard_eq
    rw [hcast_eq]
    calc
      (Q.card : ℝ) ≤ ∑ p ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 T, ((T / (a * p.1 * p.2) : ℕ) : ℝ) := hQr
      _ ≤ ∑ p ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 T, (T : ℝ) / ((a * p.1 * p.2 : ℕ) : ℝ) :=
            Finset.sum_le_sum (fun _ _ => Nat.cast_div_le)
      _ = ((T : ℝ) / (a : ℝ)) * (∑ d ∈ Finset.Icc 1 T, (1 : ℝ) / (d : ℝ)) ^ 2 := by
            rw [Finset.sum_product]
            simp only [Nat.cast_mul, sq, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun d₁ _ => Finset.sum_congr rfl (fun d₂ _ => by ring))
      _ ≤ ((T : ℝ) / (a : ℝ)) * (1 + Real.log (T : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) (harmonic_sum_le_one_add_log hT) 2)
              (by positivity)
  have hpow23 : (1 + Real.log (T : ℝ)) ^ 2 ≤ (1 + Real.log (T : ℝ)) ^ 3 := by
    have hge1 : 1 ≤ 1 + Real.log (T : ℝ) := by linarith
    nlinarith [sq_nonneg (1 + Real.log (T : ℝ))]
  have hsum_count' : ∑ m ∈ M0, (tau3 m : ℝ) ≤ ((T : ℝ) / (a : ℝ)) * (1 + Real.log (T : ℝ)) ^ 3 :=
    hsum_count.trans (mul_le_mul_of_nonneg_left hpow23 (by positivity))
  have hfinal := hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by norm_num))
  nlinarith [mul_le_mul_of_nonneg_left hsum_recip (div_nonneg (le_of_lt hT_pos) (le_of_lt ha_pos))]

/-- Special case `a = 1`: `∑_{1 ≤ k ≤ T} τ(k)^2 ≤ 8 * T * (1 + log T)^3`. -/
lemma sum_divisor_sq_le {T : ℕ} (hT : 1 ≤ T) :
    ∑ k ∈ Finset.Icc 1 T, ((k.divisors.card : ℝ) ^ 2) ≤ 8 * (T : ℝ) * (1 + Real.log (T : ℝ)) ^ 3 := by
  have h := sum_divisor_sq_prog_le (T := T) (a := 1) (N := 0) hT le_rfl (by simpa using hT) (Nat.coprime_one_left 0)
  have hfilt : (Finset.Icc 1 T).filter (fun k => k % 1 = 0 % 1) = Finset.Icc 1 T := by
    ext k; simp [Nat.mod_one]
  simpa [hfilt] using h

/-- Product-of-sums identity over `Fintype.piFinset`. -/
private lemma prod_sum_piFinset {α β R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (s : α → Finset β) (f : α → β → R) :
    ∏ i : α, ∑ b ∈ s i, f i b = ∑ g ∈ Fintype.piFinset s, ∏ i : α, f i (g i) := by
  have h1 : ∏ i : α, ∑ b ∈ s i, f i b = ∏ i : α, ∑ b : s i, f i b.1 :=
    Finset.prod_congr rfl (fun i _ => (Finset.sum_coe_sort (s i) (f i)).symm)
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_bij (fun (g : (i : α) → s i) _ => fun i => (g i).1)
    (fun g _ => Fintype.mem_piFinset.mpr (fun i => (g i).2))
    (fun g₁ _ g₂ _ heq => funext fun i => Subtype.ext (congrFun heq i))
    (fun g hg => ⟨fun i => ⟨g i, Fintype.mem_piFinset.mp hg i⟩, Finset.mem_univ _, funext fun _ => rfl⟩)
    (fun _ _ => rfl)

/-- Helper: finite union bound for a nonnegative function on `Finset.biUnion`. -/
private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hun : ∑ x ∈ t i ∪ s.biUnion t, f x ≤ ∑ x ∈ t i, f x + ∑ x ∈ s.biUnion t, f x := by
      linarith [Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f),
        Finset.sum_nonneg (s := t i ∩ s.biUnion t) (fun x _ => hf x)]
    linarith

/-- Helper: injective map bound on finite sums without exposing `Finset.image` or computable
`Decidable` instances to the caller's kernel `whnf`. -/
private lemma sum_le_sum_of_inj_map {α β : Type*} (s : Finset α) (t : Finset β)
    (φ : α → β) (f : α → ℝ) (g : β → ℝ)
    (hg : ∀ b ∈ t, 0 ≤ g b)
    (hmaps : ∀ a ∈ s, f a ≠ 0 → φ a ∈ t)
    (hle : ∀ a ∈ s, f a ≠ 0 → f a ≤ g (φ a))
    (hinj : ∀ a₁ ∈ s, f a₁ ≠ 0 → ∀ a₂ ∈ s, f a₂ ≠ 0 → φ a₁ = φ a₂ → a₁ = a₂) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  let s' := s.filter (fun a => f a ≠ 0)
  have h1 : ∑ a ∈ s, f a = ∑ a ∈ s', f a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : f a = 0 <;> simp [h]
  rw [h1]
  calc
    ∑ a ∈ s', f a ≤ ∑ a ∈ s', g (φ a) :=
      Finset.sum_le_sum (fun a ha => hle a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
    _ = ∑ b ∈ s'.image φ, g b :=
      (Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h =>
        hinj a₁ (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).1 (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).2
             a₂ (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).1 (Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)).2 h)).symm
    _ ≤ ∑ b ∈ t, g b :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun b hb => by
          rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
          exact hmaps a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
        (fun b hb _ => hg b hb)

/-- Helper: non-coprime mark-pair reciprocal sum reduces to a union over 26 shared-band collisions. -/
private lemma mark_noncoprime_sum_inv_le {N : ℕ} {Y L : ℝ} (hL : 1 ≤ L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂))) :
    let A_Y : Finset ℕ := (omega27MarkSet N L).filter (fun a : ℕ => Y < (a : ℝ) ∧ (a : ℝ) < 4 * Y)
    let P_pi := Fintype.piFinset (fun i : Fin 26 => omega27Band N L i)
    ∑ ab ∈ (A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2), ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) ≤
      ∑ i : Fin 26, ∑ fg ∈ (P_pi ×ˢ P_pi).filter (fun fg => fg.1 i = fg.2 i),
        ((∏ j : Fin 26, (fg.1 j : ℝ)⁻¹) * (∏ j : Fin 26, (fg.2 j : ℝ)⁻¹)) := by
  intro A_Y P_pi
  let NC := (A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)
  let T_sig : Finset ((_ : Fin 26) × (Fin 26 → ℕ) × (Fin 26 → ℕ)) :=
    (Finset.univ : Finset (Fin 26)).sigma (fun i => (P_pi ×ˢ P_pi).filter (fun fg => fg.1 i = fg.2 i))
  have hex : ∀ ab ∈ NC, ∃ x : (_ : Fin 26) × (Fin 26 → ℕ) × (Fin 26 → ℕ),
      x ∈ T_sig ∧ (∏ j : Fin 26, x.2.1 j = ab.1) ∧ (∏ j : Fin 26, x.2.2 j = ab.2) := by
    intro ab hab
    rcases Finset.mem_filter.mp hab with ⟨hprod, hnc⟩
    rcases Finset.mem_product.mp hprod with ⟨ha, hb⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp ha).1 with ⟨f, hf, hfeq⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hb).1 with ⟨g, hg, hgeq⟩
    have hex_p : ∃ q : ℕ, Nat.Prime q ∧ q ∣ ab.1 ∧ q ∣ ab.2 := by
      have hgt : 1 < Nat.gcd ab.1 ab.2 := by
        have hne1 : Nat.gcd ab.1 ab.2 ≠ 1 := hnc
        have hpos : 0 < Nat.gcd ab.1 ab.2 :=
          Nat.gcd_pos_of_pos_left ab.2 (Nat.pos_of_ne_zero (by
            have := (mem_omega27MarkSet_props hL hP_disj (Finset.mem_filter.mp ha).1).2.2.1; omega))
        omega
      exact ⟨Nat.minFac (Nat.gcd ab.1 ab.2), Nat.minFac_prime (by omega),
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _),
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)⟩
    rcases hex_p with ⟨q, hq_prime, hqa, hqb⟩
    rw [← hfeq] at hqa; rw [← hgeq] at hqb
    rcases (Prime.dvd_finset_prod_iff hq_prime.prime _).mp hqa with ⟨i, _, hqfi⟩
    rcases (Prime.dvd_finset_prod_iff hq_prime.prime _).mp hqb with ⟨j, _, hqgj⟩
    have hf' := Fintype.mem_piFinset.mp hf
    have hg' := Fintype.mem_piFinset.mp hg
    have h1 : q = f i := (Nat.prime_dvd_prime_iff_eq hq_prime (mem_omega27Band_iff.mp (hf' i)).1).mp hqfi
    have h2 : q = g j := (Nat.prime_dvd_prime_iff_eq hq_prime (mem_omega27Band_iff.mp (hg' j)).1).mp hqgj
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hP_disj hne) (hf' i) ((h1.symm.trans h2) ▸ hg' j)
    subst hij
    exact ⟨⟨i, (f, g)⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf, hg⟩, h1.symm.trans h2⟩⟩,
      hfeq, hgeq⟩
  let φ : ℕ × ℕ → (_ : Fin 26) × (Fin 26 → ℕ) × (Fin 26 → ℕ) := fun ab =>
    if h : ab ∈ NC then Classical.choose (hex ab h) else ⟨0, (fun _ => 0, fun _ => 0)⟩
  have hle : ∑ ab ∈ NC, ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) ≤
      ∑ x ∈ T_sig, ((∏ j : Fin 26, (x.2.1 j : ℝ)⁻¹) * (∏ j : Fin 26, (x.2.2 j : ℝ)⁻¹)) := by
    refine sum_le_sum_of_inj_map NC T_sig φ _ _ (fun _ _ => by positivity) ?_ ?_ ?_
    · intro ab hab _
      dsimp only [φ]; rw [dif_pos hab]; exact (Classical.choose_spec (hex ab hab)).1
    · intro ab hab _
      dsimp only [φ]; rw [dif_pos hab]
      have hs := (Classical.choose_spec (hex ab hab)).2
      have h1 : (ab.1 : ℝ)⁻¹ = ∏ j : Fin 26, ((Classical.choose (hex ab hab)).2.1 j : ℝ)⁻¹ :=
        (congrArg (fun n : ℕ => (n : ℝ)⁻¹) hs.1.symm).trans (by push_cast; rw [Finset.prod_inv_distrib])
      have h2 : (ab.2 : ℝ)⁻¹ = ∏ j : Fin 26, ((Classical.choose (hex ab hab)).2.2 j : ℝ)⁻¹ :=
        (congrArg (fun n : ℕ => (n : ℝ)⁻¹) hs.2.symm).trans (by push_cast; rw [Finset.prod_inv_distrib])
      exact le_of_eq (by rw [h1, h2])
    · intro ab₁ h1 _ ab₂ h2 _ heq
      dsimp only [φ] at heq; rw [dif_pos h1, dif_pos h2] at heq
      have hs1 := (Classical.choose_spec (hex ab₁ h1)).2
      have hs2 := (Classical.choose_spec (hex ab₂ h2)).2
      have hfst : (Classical.choose (hex ab₁ h1)).2.1 = (Classical.choose (hex ab₂ h2)).2.1 :=
        congrArg (fun z => z.2.1) heq
      have hsnd : (Classical.choose (hex ab₁ h1)).2.2 = (Classical.choose (hex ab₂ h2)).2.2 :=
        congrArg (fun z => z.2.2) heq
      exact Prod.ext (hs1.1.symm.trans (by rw [hfst]; exact hs2.1))
        (hs1.2.symm.trans (by rw [hsnd]; exact hs2.2))
  exact hle.trans_eq (Finset.sum_sigma _ _ _)

/-- Non-coprime mark-pair cardinality bound (`Proposition 4.1(1)`). -/
private lemma mark_noncoprime_card_le {N : ℕ} {Y L : ℝ} (hL : 1 ≤ L) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hmass : ∀ i : Fin 26, 1 / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1) :
    let A_Y : Finset ℕ := (omega27MarkSet N L).filter (fun a : ℕ => Y < (a : ℝ) ∧ (a : ℝ) < 4 * Y)
    (((A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)).card : ℝ) ≤
      416 * Y ^ 2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
  intro A_Y
  have hV_le1 : ∀ i : Fin 26, omega27BandMass N L i ≤ 1 := fun i => le_of_lt (hmass i).2
  have hV_nn : ∀ i : Fin 26, 0 ≤ omega27BandMass N L i := fun i => by linarith [(hmass i).1]
  have hprodV_le1 : ∏ i : Fin 26, omega27BandMass N L i ≤ 1 := by
    calc
      ∏ i : Fin 26, omega27BandMass N L i ≤ ∏ _i : Fin 26, (1 : ℝ) :=
        Finset.prod_le_prod (fun i _ => hV_nn i) (fun i _ => hV_le1 i)
      _ = 1 := by simp
  let P_pi := Fintype.piFinset (fun i : Fin 26 => omega27Band N L i)
  let NC := (A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)
  have hNC_le : (NC.card : ℝ) ≤ (4 * Y) ^ 2 * ∑ ab ∈ NC, ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    calc
      (NC.card : ℝ) = ∑ _ab ∈ NC, (1 : ℝ) := by simp
      _ ≤ ∑ ab ∈ NC, (4 * Y) ^ 2 * ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) := by
            refine Finset.sum_le_sum (fun ab hab => ?_)
            rcases Finset.mem_product.mp (Finset.mem_filter.mp hab).1 with ⟨ha, hb⟩
            have ha_pos : (0 : ℝ) < (ab.1 : ℝ) := lt_trans hY (Finset.mem_filter.mp ha).2.1
            have hb_pos : (0 : ℝ) < (ab.2 : ℝ) := lt_trans hY (Finset.mem_filter.mp hb).2.1
            have ha1 : 1 ≤ (4 * Y) * (ab.1 : ℝ)⁻¹ := by
              rw [← div_eq_mul_inv, one_le_div ha_pos]; exact le_of_lt (Finset.mem_filter.mp ha).2.2
            have hb1 : 1 ≤ (4 * Y) * (ab.2 : ℝ)⁻¹ := by
              rw [← div_eq_mul_inv, one_le_div hb_pos]; exact le_of_lt (Finset.mem_filter.mp hb).2.2
            have hmul := mul_le_mul ha1 hb1 zero_le_one (by positivity)
            linarith [show (4 * Y) * (ab.1 : ℝ)⁻¹ * ((4 * Y) * (ab.2 : ℝ)⁻¹) =
              (4 * Y) ^ 2 * ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) by ring]
  have hsum_NC_fg :
      ∑ ab ∈ NC, ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) ≤
        ∑ i : Fin 26, ∑ fg ∈ (P_pi ×ˢ P_pi).filter (fun fg => fg.1 i = fg.2 i),
          ((∏ j : Fin 26, (fg.1 j : ℝ)⁻¹) * (∏ j : Fin 26, (fg.2 j : ℝ)⁻¹)) :=
    mark_noncoprime_sum_inv_le hL hP_disj
  have hband_i : ∀ i : Fin 26,
      ∑ fg ∈ (P_pi ×ˢ P_pi).filter (fun fg => fg.1 i = fg.2 i),
        ((∏ j : Fin 26, (fg.1 j : ℝ)⁻¹) * (∏ j : Fin 26, (fg.2 j : ℝ)⁻¹)) ≤
        Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
    intro i
    have hrew :
        ∑ fg ∈ (P_pi ×ˢ P_pi).filter (fun fg => fg.1 i = fg.2 i),
          ((∏ j : Fin 26, (fg.1 j : ℝ)⁻¹) * (∏ j : Fin 26, (fg.2 j : ℝ)⁻¹)) =
        ∑ f ∈ P_pi, (∏ j : Fin 26, (f j : ℝ)⁻¹) *
          ∑ g ∈ P_pi.filter (fun g => g i = f i), ∏ j : Fin 26, (g j : ℝ)⁻¹ := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      by_cases h : f i = g i
      · rw [if_pos h, if_pos h.symm]
      · simp only [if_neg h, if_neg (Ne.symm h)]
    rw [hrew]
    have hinner : ∀ f ∈ P_pi,
        ∑ g ∈ P_pi.filter (fun g => g i = f i), ∏ j : Fin 26, (g j : ℝ)⁻¹ ≤
          Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
      intro f hf
      have hfi_mem : f i ∈ omega27Band N L i := (Fintype.mem_piFinset.mp hf) i
      have hfi_gt : Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)) < (f i : ℝ) :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (omega27BandExp_ge_amin i)))
          (mem_omega27Band_iff.mp hfi_mem).2.2.1
      have hfi_inv : (f i : ℝ)⁻¹ ≤ Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
        rw [Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) (le_of_lt hfi_gt)
      have hfilt_eq : P_pi.filter (fun g => g i = f i) =
          Fintype.piFinset (fun j : Fin 26 => if j = i then {f i} else omega27Band N L j) := by
        ext g
        simp only [P_pi, Finset.mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨hg, hgi⟩ j
          by_cases hj : j = i
          · subst hj; simp [hgi]
          · simp [hj, hg j]
        · intro hg
          refine ⟨fun j => ?_, ?_⟩
          · have hgj := hg j
            by_cases hj : j = i
            · subst hj; simp only [↓reduceIte, Finset.mem_singleton] at hgj; rwa [hgj]
            · simpa [hj] using hgj
          · have hgi := hg i; simpa using hgi
      rw [hfilt_eq, ← prod_sum_piFinset (f := fun _ (p : ℕ) => (p : ℝ)⁻¹)]
      calc
        ∏ j : Fin 26, ∑ p ∈ (if j = i then {f i} else omega27Band N L j), (p : ℝ)⁻¹
            = (f i : ℝ)⁻¹ * ∏ j ∈ Finset.univ.erase i, omega27BandMass N L j := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              congr 1
              · simp
              · refine Finset.prod_congr rfl (fun j hj => ?_)
                have hne : j ≠ i := (Finset.mem_erase.mp hj).1
                simp [hne, omega27BandMass]
        _ ≤ (f i : ℝ)⁻¹ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc
                ∏ j ∈ Finset.univ.erase i, omega27BandMass N L j
                    ≤ ∏ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
                      Finset.prod_le_prod (fun j _ => hV_nn j) (fun j _ => hV_le1 j)
                _ = 1 := by simp
        _ = (f i : ℝ)⁻¹ := mul_one _
        _ ≤ Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := hfi_inv
    calc
      ∑ f ∈ P_pi, (∏ j : Fin 26, (f j : ℝ)⁻¹) *
          ∑ g ∈ P_pi.filter (fun g => g i = f i), ∏ j : Fin 26, (g j : ℝ)⁻¹
          ≤ ∑ f ∈ P_pi, (∏ j : Fin 26, (f j : ℝ)⁻¹) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) :=
            Finset.sum_le_sum (fun f hf => mul_le_mul_of_nonneg_left (hinner f hf) (by positivity))
      _ = (∑ f ∈ P_pi, ∏ j : Fin 26, (f j : ℝ)⁻¹) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) :=
            (Finset.sum_mul _ _ _).symm
      _ = (∏ j : Fin 26, omega27BandMass N L j) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
            rw [← prod_sum_piFinset (f := fun _ (p : ℕ) => (p : ℝ)⁻¹)]; rfl
      _ ≤ 1 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) :=
            mul_le_mul_of_nonneg_right hprodV_le1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := one_mul _
  calc
    (NC.card : ℝ)
        ≤ (4 * Y) ^ 2 * ∑ ab ∈ NC, ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) := hNC_le
    _ ≤ (4 * Y) ^ 2 * ∑ i : Fin 26, Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) :=
          mul_le_mul_of_nonneg_left (hsum_NC_fg.trans (Finset.sum_le_sum (fun i _ => hband_i i))) (by positivity)
    _ = 416 * Y ^ 2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by simp; ring

/-- Count of marks `a ∈ A_N ∩ [Y, 4 Y]` is at most `4 Y`, and count of non-coprime mark pairs
`(a, b) ∈ (A_N ∩ [Y, 4 Y])^2` with `¬ Nat.Coprime a b` is at most `416 * Y^2 * exp(-L^{a_min})`. -/
lemma mark_counts_and_noncoprime_card {N : ℕ} {Y L : ℝ} (hL : 1 ≤ L) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hmass : ∀ i : Fin 26, 1 / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1) :
    let A_Y : Finset ℕ := (omega27MarkSet N L).filter (fun a : ℕ => Y < (a : ℝ) ∧ (a : ℝ) < 4 * Y)
    (A_Y.card : ℝ) ≤ 4 * Y ∧
    (((A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)).card : ℝ) ≤
      416 * Y ^ 2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
  intro A_Y
  have hV_le1 : ∀ i : Fin 26, omega27BandMass N L i ≤ 1 := fun i => le_of_lt (hmass i).2
  have hV_nn : ∀ i : Fin 26, 0 ≤ omega27BandMass N L i := fun i => by linarith [(hmass i).1]
  have hrecip_AN : ∑ a ∈ omega27MarkSet N L, ((a : ℝ)⁻¹) = ∏ i : Fin 26, omega27BandMass N L i := by
    unfold omega27MarkSet
    rw [Finset.sum_image (fun p hp q hq h => prod_omega27Band_injOn hP_disj hp hq h)]
    have hrew : ∀ p : Fin 26 → ℕ, (((∏ i : Fin 26, p i : ℕ) : ℝ)⁻¹) = ∏ i : Fin 26, ((p i : ℝ)⁻¹) := by
      intro p; push_cast; rw [Finset.prod_inv_distrib]
    simp_rw [hrew]
    rw [← prod_sum_piFinset (f := fun _ (p : ℕ) => (p : ℝ)⁻¹)]
    rfl
  have hprodV_le1 : ∏ i : Fin 26, omega27BandMass N L i ≤ 1 := by
    calc
      ∏ i : Fin 26, omega27BandMass N L i ≤ ∏ _i : Fin 26, (1 : ℝ) :=
        Finset.prod_le_prod (fun i _ => hV_nn i) (fun i _ => hV_le1 i)
      _ = 1 := by simp
  have hAY_card : (A_Y.card : ℝ) ≤ 4 * Y := by
    calc
      (A_Y.card : ℝ) = ∑ _a ∈ A_Y, (1 : ℝ) := by simp
      _ ≤ ∑ a ∈ A_Y, (4 * Y) * (a : ℝ)⁻¹ := by
            refine Finset.sum_le_sum (fun a ha => ?_)
            have ha_lt : (a : ℝ) < 4 * Y := (Finset.mem_filter.mp ha).2.2
            have ha_pos : (0 : ℝ) < (a : ℝ) := lt_trans hY (Finset.mem_filter.mp ha).2.1
            rw [← div_eq_mul_inv, one_le_div ha_pos]; exact le_of_lt ha_lt
      _ = (4 * Y) * ∑ a ∈ A_Y, (a : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * Y) * ∑ a ∈ omega27MarkSet N L, (a : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
              (by positivity)
      _ ≤ (4 * Y) * 1 := mul_le_mul_of_nonneg_left (hrecip_AN.le.trans hprodV_le1) (by positivity)
      _ = 4 * Y := mul_one _
  exact ⟨hAY_card, mark_noncoprime_card_le hL hY hP_disj hmass⟩

open Classical in
/-- Unnormalized `(a, b)` summand `D_N(a, b)` of `Q_Y_sgn - Q_Y_maj` (including `ψ₀(a/Y) ψ₀(b/Y)`),
prior to the outer factor `(∏_i V_i^N)^{-2}` (`paper/main.tex` line 707). -/
def markPairDiffSummand (N : ℕ) (M N₂ Y L : ℝ) (α β : ℕ → ℂ) (a b : ℕ) : ℂ :=
  ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
  ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
    ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
      ∑ r ∈ Finset.Icc 1 (Nat.floor (2 * M)),
        ∑ s ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
          α m * star (α r) * β n * star (β s) *
            ((if (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
                (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) then (1 : ℂ) else 0) -
             ((concreteHN N L Y ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b : ℝ) : ℂ))

/-- Exact `Q_Y_sgn - Q_Y_maj` identity in terms of `markPairDiffSummand`. -/
lemma Q_Y_diff_eq_sum_markPairDiffSummand {N : ℕ} {M N₂ Y L : ℝ} (hL : 1 ≤ L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (α β : ℕ → ℂ) :
    Q_Y_sgn N M N₂ Y L α β - Q_Y_maj N M N₂ Y L α β =
      (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
        ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L, markPairDiffSummand N M N₂ Y L α β a b := by
  rw [Q_Y_sgn_expand hL hP_disj α β]
  unfold Q_Y_maj markPairDiffSummand
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [← mul_sub]
  congr 1
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]

/-- Helper (A1a): `cA h ≤ τ(k)` when `N - k = x * h` and `1 ≤ k`. -/
private lemma markPairDiff_cA_le_tau {N x k : ℕ} {M N₂ : ℝ} {h : ℤ}
    (hk1 : 1 ≤ k) (hkeq : (N : ℤ) - (k : ℤ) = (x : ℤ) * h) :
    (∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)), ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
      if (N : ℤ) - (m : ℤ) * (n : ℤ) = (x : ℤ) * h then (1 : ℝ) else 0) ≤ (k.divisors.card : ℝ) := by
  let boxM := Finset.Icc 1 (Nat.floor (2 * M))
  let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
  let pairs := (boxM ×ˢ boxN2).filter (fun p => (N : ℤ) - (p.1 : ℤ) * (p.2 : ℤ) = (x : ℤ) * h)
  have hcA_eq :
      (∑ m ∈ boxM, ∑ n ∈ boxN2, if (N : ℤ) - (m : ℤ) * (n : ℤ) = (x : ℤ) * h then (1 : ℝ) else 0) =
      (pairs.card : ℝ) := by
    rw [← Finset.sum_product']
    simp only [pairs, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hcA_eq]
  have hsub : pairs.image Prod.fst ⊆ k.divisors := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨m, n⟩, hp, rfl⟩
    have heq : (N : ℤ) - (m : ℤ) * (n : ℤ) = (x : ℤ) * h := (Finset.mem_filter.mp hp).2
    have hmn : m * n = k := by exact_mod_cast (by push_cast; linarith : ((m * n : ℕ) : ℤ) = (k : ℤ))
    exact Nat.mem_divisors.mpr ⟨⟨n, hmn.symm⟩, by omega⟩
  have hinj : Set.InjOn Prod.fst (pairs : Set (ℕ × ℕ)) := by
    rintro ⟨m₁, n₁⟩ h1 ⟨m₂, n₂⟩ h2 hm_eq
    dsimp only at hm_eq; subst hm_eq
    have he1 : (N : ℤ) - (m₁ : ℤ) * (n₁ : ℤ) = (x : ℤ) * h := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
    have he2 : (N : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) = (x : ℤ) * h := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
    have hm1_pos : 0 < m₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1).1).1
    have hn_eq : n₁ = n₂ := by
      have : (m₁ : ℤ) * (n₁ : ℤ) = (m₁ : ℤ) * (n₂ : ℤ) := by linarith
      exact_mod_cast mul_left_cancel₀ (by omega : (m₁ : ℤ) ≠ 0) this
    exact Prod.ext rfl hn_eq
  have hcn : pairs.card ≤ k.divisors.card := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
  exact_mod_cast hcn

/-- Helper (A1): single-mark `c_A(x, h)^2` sum bound via `sum_divisor_sq_prog_le`. -/
private lemma markPairDiff_cA_sq_le {N x : ℕ} {M N₂ Y : ℝ}
    (hY : 0 < Y) (hM : 1 ≤ M) (hN₂ : 1 ≤ N₂)
    (hx1 : 1 ≤ x) (hx4 : x ^ 4 ≤ Nat.floor (4 * (M * N₂))) (hxN : Nat.Coprime x N) (hxY : Y < (x : ℝ)) :
    let boxM := Finset.Icc 1 (Nat.floor (2 * M))
    let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
    let cA (h : ℤ) : ℝ := ∑ m ∈ boxM, ∑ n ∈ boxN2, if (N : ℤ) - (m : ℤ) * (n : ℤ) = (x : ℤ) * h then (1 : ℝ) else 0
    ∑ h ∈ hRange N M N₂, (cA h) ^ 2 ≤ 32 * ((M * N₂) / Y) * (1 + Real.log (4 * (M * N₂))) ^ 3 := by
  intro boxM boxN2 cA
  set T : ℕ := Nat.floor (4 * (M * N₂))
  have hMN_ge1 : 1 ≤ M * N₂ := by nlinarith
  have hT_ge1 : 1 ≤ T := Nat.le_floor (by push_cast; nlinarith)
  have hT_le : (T : ℝ) ≤ 4 * (M * N₂) := Nat.floor_le (by positivity)
  have hlogT_nn : 0 ≤ 1 + Real.log (T : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT_ge1)]
  have hlogT_le : 1 + Real.log (T : ℝ) ≤ 1 + Real.log (4 * (M * N₂)) := by
    linarith [Real.log_le_log (by exact_mod_cast hT_ge1) hT_le]
  have hmn_leT : ∀ m ∈ boxM, ∀ n ∈ boxN2, m * n ≤ T := by
    intro m hm n hn
    apply Nat.le_floor
    have hm' : (m : ℝ) ≤ 2 * M := (by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have hn' : (n : ℝ) ≤ 2 * N₂ := (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    push_cast; nlinarith
  have hex_k : ∀ h : ℤ, (cA h) ^ 2 ≠ 0 →
      ∃ k ∈ (Finset.Icc 1 T).filter (fun k => k % x = N % x), (N : ℤ) - (k : ℤ) = (x : ℤ) * h := by
    intro h hne
    have hcA_ne : cA h ≠ 0 := fun h0 => hne (by rw [h0, sq, mul_zero])
    by_contra hno
    apply hcA_ne
    dsimp only [cA]
    refine Finset.sum_eq_zero (fun m hm => Finset.sum_eq_zero (fun n hn => ?_))
    rw [if_neg]; intro heq
    apply hno
    refine ⟨m * n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1, hmn_leT m hm n hn⟩, ?_⟩,
      by push_cast; exact heq⟩
    have hdvd : (x : ℤ) ∣ ((N : ℤ) - ((m * n : ℕ) : ℤ)) := ⟨h, by push_cast; exact heq⟩
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)
  have hsum_le : ∑ h ∈ hRange N M N₂, (cA h) ^ 2 ≤
      ∑ k ∈ (Finset.Icc 1 T).filter (fun k => k % x = N % x), ((k.divisors.card : ℝ) ^ 2) := by
    refine sum_le_sum_of_inj_map (hRange N M N₂) ((Finset.Icc 1 T).filter (fun k => k % x = N % x))
      (fun h => ((N : ℤ) - (x : ℤ) * h).toNat) (fun h => (cA h) ^ 2) (fun k => (k.divisors.card : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) ?_ ?_ ?_
    · intro h _ hne
      rcases hex_k h hne with ⟨k, hk, hkeq⟩
      have hto : ((N : ℤ) - (x : ℤ) * h).toNat = k := by
        rw [show (N : ℤ) - (x : ℤ) * h = (k : ℤ) by linarith only [hkeq], Int.toNat_natCast]
      dsimp only; rw [hto]; exact hk
    · intro h _ hne
      rcases hex_k h hne with ⟨k, hk, hkeq⟩
      have hto : ((N : ℤ) - (x : ℤ) * h).toNat = k := by
        rw [show (N : ℤ) - (x : ℤ) * h = (k : ℤ) by linarith only [hkeq], Int.toNat_natCast]
      dsimp only; rw [hto]
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
        (markPairDiff_cA_le_tau hk1 hkeq) 2
    · intro h₁ _ hne₁ h₂ _ hne₂ heq
      rcases hex_k h₁ hne₁ with ⟨k₁, _, hk₁⟩
      rcases hex_k h₂ hne₂ with ⟨k₂, _, hk₂⟩
      have h1 : ((N : ℤ) - (x : ℤ) * h₁).toNat = k₁ := by
        rw [show (N : ℤ) - (x : ℤ) * h₁ = (k₁ : ℤ) by linarith only [hk₁], Int.toNat_natCast]
      have h2 : ((N : ℤ) - (x : ℤ) * h₂).toNat = k₂ := by
        rw [show (N : ℤ) - (x : ℤ) * h₂ = (k₂ : ℤ) by linarith only [hk₂], Int.toNat_natCast]
      have hk12 : k₁ = k₂ := h1.symm.trans (heq.trans h2)
      have hmul : (x : ℤ) * h₁ = (x : ℤ) * h₂ := by
        have hk12z : (k₁ : ℤ) = (k₂ : ℤ) := congrArg Nat.cast hk12
        linarith only [hk₁, hk₂, hk12z]
      exact mul_left_cancel₀ (by exact_mod_cast (show x ≠ 0 by omega) : (x : ℤ) ≠ 0) hmul
  calc
    ∑ h ∈ hRange N M N₂, (cA h) ^ 2
        ≤ ∑ k ∈ (Finset.Icc 1 T).filter (fun k => k % x = N % x), ((k.divisors.card : ℝ) ^ 2) := hsum_le
    _ ≤ 8 * ((T : ℝ) / (x : ℝ)) * (1 + Real.log (T : ℝ)) ^ 3 :=
          sum_divisor_sq_prog_le hT_ge1 hx1 hx4 hxN
    _ ≤ 8 * ((4 * (M * N₂)) / Y) * (1 + Real.log (4 * (M * N₂))) ^ 3 := by
          have hdiv : (T : ℝ) / (x : ℝ) ≤ (4 * (M * N₂)) / Y := by
            calc
              (T : ℝ) / (x : ℝ) ≤ (4 * (M * N₂)) / (x : ℝ) :=
                div_le_div_of_nonneg_right hT_le (by positivity)
              _ ≤ (4 * (M * N₂)) / Y :=
                div_le_div_of_nonneg_left (by positivity) hY (le_of_lt hxY)
          have hlog3 : (1 + Real.log (T : ℝ)) ^ 3 ≤ (1 + Real.log (4 * (M * N₂))) ^ 3 :=
            pow_le_pow_left₀ hlogT_nn hlogT_le 3
          exact mul_le_mul (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hlog3 (by positivity) (by positivity)
    _ = 32 * ((M * N₂) / Y) * (1 + Real.log (4 * (M * N₂))) ^ 3 := by ring

open Classical in
/-- Helper (A) for `norm_markPairDiffSummand_le`: raw indicator sum bound. -/
private lemma markPairDiff_raw_sum_le {N a b : ℕ} {M N₂ Y : ℝ}
    (hY : 0 < Y) (hM : 1 ≤ M) (hN₂ : 1 ≤ N₂)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (haN : Nat.Coprime a N) (hbN : Nat.Coprime b N)
    (haY : Y < (a : ℝ)) (hbY : Y < (b : ℝ))
    (ha4 : a ^ 4 ≤ Nat.floor (4 * (M * N₂))) (hb4 : b ^ 4 ≤ Nat.floor (4 * (M * N₂))) :
    ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
      ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
        ∑ r ∈ Finset.Icc 1 (Nat.floor (2 * M)),
          ∑ s ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
            (if (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
              (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) then (1 : ℝ) else 0) ≤
      32 * ((M * N₂) / Y) * (1 + Real.log (4 * (M * N₂))) ^ 3 := by
  let boxM := Finset.Icc 1 (Nat.floor (2 * M))
  let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
  let cA (x : ℕ) (h : ℤ) : ℝ :=
    ∑ m ∈ boxM, ∑ n ∈ boxN2, if (N : ℤ) - (m : ℤ) * (n : ℤ) = (x : ℤ) * h then (1 : ℝ) else 0
  have hrew :
      (∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
        if (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
          (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) then (1 : ℝ) else 0) =
      ∑ h ∈ hRange N M N₂, cA a h * cA b h := by
    symm
    have hterm_h : ∀ h ∈ hRange N M N₂,
        cA a h * cA b h =
          ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
            if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧ (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h
            then (1 : ℝ) else 0 := by
      intro h _
      dsimp only [cA]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ =>
        Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by split_ifs <;> simp_all))))
    rw [Finset.sum_congr rfl hterm_h]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun s _ => ?_)
    have ha0 : (a : ℤ) ≠ 0 := by omega
    by_cases hex : ∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
        (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h
    · rw [if_pos hex]
      rcases hex with ⟨h₀, hh0, hmn, hrs⟩
      have hh0_mem : h₀ ∈ hRange N M N₂ :=
        mem_hRange_of_eq ha1 (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hn).2 hh0 hmn
      rw [Finset.sum_eq_single h₀]
      · simp [hmn, hrs]
      · intro h _ hne; rw [if_neg]; rintro ⟨hmn', _⟩; exact hne (mul_left_cancel₀ ha0 (hmn'.symm.trans hmn))
      · intro hnot; exact absurd hh0_mem hnot
    · rw [if_neg hex]
      refine Finset.sum_eq_zero (fun h hh => ?_)
      rw [if_neg]; rintro ⟨hmn, hrs⟩; exact hex ⟨h, (Finset.mem_erase.mp hh).1, hmn, hrs⟩
  rw [hrew]
  have hamgm : ∑ h ∈ hRange N M N₂, cA a h * cA b h ≤
      (1 / 2 : ℝ) * (∑ h ∈ hRange N M N₂, (cA a h) ^ 2) + (1 / 2 : ℝ) * (∑ h ∈ hRange N M N₂, (cA b h) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun h _ => by nlinarith [sq_nonneg (cA a h - cA b h)])
  have hA := markPairDiff_cA_sq_le hY hM hN₂ ha1 ha4 haN haY
  have hB := markPairDiff_cA_sq_le hY hM hN₂ hb1 hb4 hbN hbY
  linarith

/-- Helper (B) for `norm_markPairDiffSummand_le`: major-arc kernel sum bound. -/
private lemma markPairDiff_maj_sum_le {N a b : ℕ} {M N₂ Y L C_X : ℝ}
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hY : 0 < Y) (hM : 1 ≤ M) (hN₂ : 1 ≤ N₂) (hCX : 1 ≤ C_X)
    (hX_le : M * N₂ ≤ C_X * (N : ℝ))
    (haN : Nat.Coprime a N) (hbN : Nat.Coprime b N) :
    ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * M)),
      ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
        ∑ r ∈ Finset.Icc 1 (Nat.floor (2 * M)),
          ∑ s ∈ Finset.Icc 1 (Nat.floor (2 * N₂)),
            |concreteHN N L Y ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b| ≤
      256 * (4 * C_X + 1) * L ^ (21 : ℝ) * ((M * N₂) / Y) * (1 + Real.log (4 * (M * N₂))) ^ 3 := by
  set T : ℕ := Nat.floor (4 * (M * N₂))
  have hMN_ge1 : 1 ≤ M * N₂ := by nlinarith
  have hT_ge1 : 1 ≤ T := Nat.le_floor (by push_cast; nlinarith)
  have hT_le : (T : ℝ) ≤ 4 * (M * N₂) := Nat.floor_le (by positivity)
  have hlogT_nn : 0 ≤ 1 + Real.log (T : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT_ge1)]
  have hlogT_le : 1 + Real.log (T : ℝ) ≤ 1 + Real.log (4 * (M * N₂)) := by
    linarith [Real.log_le_log (by exact_mod_cast hT_ge1) hT_le]
  let boxM := Finset.Icc 1 (Nat.floor (2 * M))
  let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
  have hmn_leT : ∀ m ∈ boxM, ∀ n ∈ boxN2, m * n ≤ T := by
    intro m hm n hn
    apply Nat.le_floor
    have hm' : (m : ℝ) ≤ 2 * M := (by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have hn' : (n : ℝ) ≤ 2 * N₂ := (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    push_cast; nlinarith
  have hHN_le : ∀ m n r s : ℕ,
      |concreteHN N L Y ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b| ≤
        (8 * L ^ (21 : ℝ) / Y) *
          if (N : ℤ) ∣ ((b : ℤ) * ((m * n : ℕ) : ℤ) - (a : ℤ) * ((r * s : ℕ) : ℤ)) then (1 : ℝ) else 0 := by
    intro m n r s
    unfold concreteHN
    have hcast : (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ) =
        (b : ℤ) * ((m * n : ℕ) : ℤ) - (a : ℤ) * ((r * s : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]
    split_ifs with hdiv
    · rw [mul_one, abs_mul]
      calc
        |concretePsi1 _| * |concreteKmaj L Y _|
            ≤ 1 * (8 * L ^ (21 : ℝ) / Y) :=
              mul_le_mul (concretePsi1_abs_le_one _) (concreteKmaj_abs_le hL hY _) (abs_nonneg _) zero_le_one
        _ = 8 * L ^ (21 : ℝ) / Y := one_mul _
    · simp
  have hcong_count :
      (∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
        if (N : ℤ) ∣ ((b : ℤ) * ((m * n : ℕ) : ℤ) - (a : ℤ) * ((r * s : ℕ) : ℤ)) then (1 : ℝ) else 0) ≤
      32 * (4 * C_X + 1) * (M * N₂) * (1 + Real.log (4 * (M * N₂))) ^ 3 := by
    let cP (k : ℕ) : ℝ :=
      ∑ m ∈ boxM, ∑ n ∈ boxN2, if m * n = k then (1 : ℝ) else 0
    have hcP_le : ∀ k ∈ Finset.Icc 1 T, cP k ≤ (k.divisors.card : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      let pairs := (boxM ×ˢ boxN2).filter (fun p => p.1 * p.2 = k)
      have heq : cP k = (pairs.card : ℝ) := by
        dsimp only [cP, pairs]; rw [← Finset.sum_product']; simp
      rw [heq]
      have hsub : pairs.image Prod.fst ⊆ k.divisors := by
        intro m hm; rcases Finset.mem_image.mp hm with ⟨⟨m, n⟩, hp, rfl⟩
        exact Nat.mem_divisors.mpr ⟨⟨n, (Finset.mem_filter.mp hp).2.symm⟩, by omega⟩
      have hinj : Set.InjOn Prod.fst (pairs : Set (ℕ × ℕ)) := by
        rintro ⟨m₁, n₁⟩ h1 ⟨m₂, n₂⟩ h2 hmeq; dsimp only at hmeq; subst hmeq
        have hm1 : 0 < m₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).1
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hm1 ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
      have hcn : pairs.card ≤ k.divisors.card := by
        rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
      exact_mod_cast hcn
    have hgroup :
        (∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
          if (N : ℤ) ∣ ((b : ℤ) * ((m * n : ℕ) : ℤ) - (a : ℤ) * ((r * s : ℕ) : ℤ)) then (1 : ℝ) else 0) =
        ∑ k₁ ∈ Finset.Icc 1 T, ∑ k₂ ∈ Finset.Icc 1 T,
          if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ)) then cP k₁ * cP k₂ else 0 := by
      symm
      have h1 : ∀ k₁ ∈ Finset.Icc 1 T, ∀ k₂ ∈ Finset.Icc 1 T,
          (if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ)) then cP k₁ * cP k₂ else 0) =
          ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
            if m * n = k₁ ∧ r * s = k₂ ∧ (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ)) then (1 : ℝ) else 0 := by
        intro k₁ _ k₂ _
        dsimp only [cP]
        by_cases hdiv : (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ))
        · rw [if_pos hdiv]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ =>
            Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by split_ifs <;> simp_all))))
        · rw [if_neg hdiv]
          symm
          exact Finset.sum_eq_zero (fun m _ => Finset.sum_eq_zero (fun n _ =>
            Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun s _ => by simp [hdiv]))))
      rw [Finset.sum_congr rfl (fun k₁ hk₁ => Finset.sum_congr rfl (fun k₂ hk₂ => h1 k₁ hk₁ k₂ hk₂))]
      have hswap : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ),
          (∑ k₁ ∈ Finset.Icc 1 T, ∑ k₂ ∈ Finset.Icc 1 T,
            ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2, F k₁ k₂ m n r s) =
          ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
            ∑ k₁ ∈ Finset.Icc 1 T, ∑ k₂ ∈ Finset.Icc 1 T, F k₁ k₂ m n r s := by
        intro F
        trans (∑ k₁ ∈ Finset.Icc 1 T, ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2, ∑ k₂ ∈ Finset.Icc 1 T, F k₁ k₂ m n r s)
        · refine Finset.sum_congr rfl (fun k₁ _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn =>
        Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl (fun s hs => ?_))))
      have hmn_mem : m * n ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1, hmn_leT m hm n hn⟩
      have hrs_mem : r * s ∈ Finset.Icc 1 T :=
        Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hs).1, hmn_leT r hr s hs⟩
      rw [Finset.sum_eq_single (m * n)]
      · rw [Finset.sum_eq_single (r * s)]
        · simp
        · intro k₂ _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hrs_mem hnot
      · intro k₁ _ hne; exact Finset.sum_eq_zero (fun k₂ _ => by simp [Ne.symm hne])
      · intro hnot; exact absurd hmn_mem hnot
    have hdeg : ∀ (x y : ℕ) (hxN : Nat.Coprime x N) (k₁ : ℕ),
        (((Finset.Icc 1 T).filter (fun k₂ : ℕ => (N : ℤ) ∣ ((y : ℤ) * (k₁ : ℤ) - (x : ℤ) * (k₂ : ℤ)))).card : ℝ) ≤
          4 * C_X + 1 := by
      intro x y hxN k₁
      set S2 := (Finset.Icc 1 T).filter (fun k₂ : ℕ => (N : ℤ) ∣ ((y : ℤ) * (k₁ : ℤ) - (x : ℤ) * (k₂ : ℤ)))
      by_cases hne : S2.Nonempty
      · let k₀ := S2.min' hne
        have hk₀ := Finset.min'_mem S2 hne
        have hsub : S2 ⊆ (Finset.range (T / N + 1)).image (fun q => k₀ + q * N) := by
          intro k₂ hk₂
          have hge : k₀ ≤ k₂ := Finset.min'_le S2 k₂ hk₂
          have hleT : k₂ ≤ T := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1).2
          have hd1 := (Finset.mem_filter.mp hk₀).2
          have hd2 := (Finset.mem_filter.mp hk₂).2
          have hdiff : (N : ℤ) ∣ (x : ℤ) * ((k₂ : ℤ) - (k₀ : ℤ)) := by
            have : (x : ℤ) * ((k₂ : ℤ) - (k₀ : ℤ)) =
                ((y : ℤ) * (k₁ : ℤ) - (x : ℤ) * (k₀ : ℤ)) - ((y : ℤ) * (k₁ : ℤ) - (x : ℤ) * (k₂ : ℤ)) := by ring
            rw [this]; exact dvd_sub hd1 hd2
          have hcop_z : IsCoprime (N : ℤ) (x : ℤ) := by
            rw [Int.isCoprime_iff_gcd_eq_one]; exact hxN.symm
          have hN_dvd : (N : ℤ) ∣ ((k₂ : ℤ) - (k₀ : ℤ)) := hcop_z.dvd_of_dvd_mul_left hdiff
          have hN_nat : N ∣ (k₂ - k₀) := by
            have : ((k₂ - k₀ : ℕ) : ℤ) = (k₂ : ℤ) - (k₀ : ℤ) := Nat.cast_sub hge
            exact Int.natCast_dvd_natCast.mp (this ▸ hN_dvd)
          rcases hN_nat with ⟨q, hq⟩
          have hq' : q * N = k₂ - k₀ := by rw [mul_comm, hq]
          have hq_le : q ≤ T / N := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < N)]
            omega
          exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), by omega⟩
        have hcn : S2.card ≤ T / N + 1 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hcr : (S2.card : ℝ) ≤ ((T / N : ℕ) : ℝ) + 1 := by exact_mod_cast hcn
        have hdiv : ((T / N : ℕ) : ℝ) ≤ (T : ℝ) / (N : ℝ) := Nat.cast_div_le
        have hTN : (T : ℝ) / (N : ℝ) ≤ 4 * C_X := by
          rw [div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < (N : ℝ))]
          linarith [hT_le, hX_le]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; linarith
    rw [hgroup]
    have hamgm :
        ∑ k₁ ∈ Finset.Icc 1 T, ∑ k₂ ∈ Finset.Icc 1 T,
          (if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ)) then cP k₁ * cP k₂ else 0) ≤
        (1 / 2 : ℝ) * ∑ k₁ ∈ Finset.Icc 1 T, ((k₁.divisors.card : ℝ) ^ 2) *
          (((Finset.Icc 1 T).filter (fun k₂ : ℕ => (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ)))).card : ℝ) +
        (1 / 2 : ℝ) * ∑ k₂ ∈ Finset.Icc 1 T, ((k₂.divisors.card : ℝ) ^ 2) *
          (((Finset.Icc 1 T).filter (fun k₁ : ℕ => (N : ℤ) ∣ ((a : ℤ) * (k₂ : ℤ) - (b : ℤ) * (k₁ : ℤ)))).card : ℝ) := by
      have h1 :
          ∑ k₁ ∈ Finset.Icc 1 T, ∑ k₂ ∈ Finset.Icc 1 T,
            (if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ)) then cP k₁ * cP k₂ else 0) ≤
          ∑ k₁ ∈ Finset.Icc 1 T, ∑ k₂ ∈ Finset.Icc 1 T,
            if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ)) then
              (1 / 2 : ℝ) * ((k₁.divisors.card : ℝ) ^ 2) + (1 / 2 : ℝ) * ((k₂.divisors.card : ℝ) ^ 2)
            else 0 := by
        refine Finset.sum_le_sum (fun k₁ hk₁ => Finset.sum_le_sum (fun k₂ hk₂ => ?_))
        split_ifs
        · have h1 := hcP_le k₁ hk₁; have h2 := hcP_le k₂ hk₂
          have hn1 : 0 ≤ cP k₁ := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
          have hn2 : 0 ≤ cP k₂ := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
          nlinarith [sq_nonneg (cP k₁ - cP k₂)]
        · exact le_rfl
      refine h1.trans (le_of_eq ?_)
      have hsp : ∀ k₁ k₂ : ℕ,
          (if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ)) then
            (1 / 2 : ℝ) * ((k₁.divisors.card : ℝ) ^ 2) + (1 / 2 : ℝ) * ((k₂.divisors.card : ℝ) ^ 2) else 0) =
          (if (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ)) then (1 / 2 : ℝ) * ((k₁.divisors.card : ℝ) ^ 2) else 0) +
          (if (N : ℤ) ∣ ((a : ℤ) * (k₂ : ℤ) - (b : ℤ) * (k₁ : ℤ)) then (1 / 2 : ℝ) * ((k₂.divisors.card : ℝ) ^ 2) else 0) := by
        intro k₁ k₂
        have hiff : (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ)) ↔
            (N : ℤ) ∣ ((a : ℤ) * (k₂ : ℤ) - (b : ℤ) * (k₁ : ℤ)) := by
          have : (a : ℤ) * (k₂ : ℤ) - (b : ℤ) * (k₁ : ℤ) = -((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ)) := by ring
          rw [this, dvd_neg]
        by_cases h : (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ))
        · rw [if_pos h, if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg h, if_neg (mt hiff.mpr h), add_zero]
      simp_rw [hsp, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k₁ _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k₂ _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_sq := sum_divisor_sq_le hT_ge1
    have hsum_sq' : ∑ k ∈ Finset.Icc 1 T, ((k.divisors.card : ℝ) ^ 2) ≤
        32 * (M * N₂) * (1 + Real.log (4 * (M * N₂))) ^ 3 := by
      have hlog3 : (1 + Real.log (T : ℝ)) ^ 3 ≤ (1 + Real.log (4 * (M * N₂))) ^ 3 :=
        pow_le_pow_left₀ hlogT_nn hlogT_le 3
      calc
        _ ≤ 8 * (T : ℝ) * (1 + Real.log (T : ℝ)) ^ 3 := hsum_sq
        _ ≤ 8 * (4 * (M * N₂)) * (1 + Real.log (4 * (M * N₂))) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hT_le (by norm_num)) hlog3 (by positivity) (by positivity)
        _ = 32 * (M * N₂) * (1 + Real.log (4 * (M * N₂))) ^ 3 := by ring
    have hterm_A :
        ∑ k₁ ∈ Finset.Icc 1 T, ((k₁.divisors.card : ℝ) ^ 2) *
          (((Finset.Icc 1 T).filter (fun k₂ : ℕ => (N : ℤ) ∣ ((b : ℤ) * (k₁ : ℤ) - (a : ℤ) * (k₂ : ℤ)))).card : ℝ) ≤
        (4 * C_X + 1) * (32 * (M * N₂) * (1 + Real.log (4 * (M * N₂))) ^ 3) := by
      calc
        _ ≤ ∑ k₁ ∈ Finset.Icc 1 T, ((k₁.divisors.card : ℝ) ^ 2) * (4 * C_X + 1) :=
              Finset.sum_le_sum (fun k₁ _ => mul_le_mul_of_nonneg_left (hdeg a b haN k₁) (sq_nonneg _))
        _ = (4 * C_X + 1) * ∑ k₁ ∈ Finset.Icc 1 T, ((k₁.divisors.card : ℝ) ^ 2) := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_sq' (by positivity)
    have hterm_B :
        ∑ k₂ ∈ Finset.Icc 1 T, ((k₂.divisors.card : ℝ) ^ 2) *
          (((Finset.Icc 1 T).filter (fun k₁ : ℕ => (N : ℤ) ∣ ((a : ℤ) * (k₂ : ℤ) - (b : ℤ) * (k₁ : ℤ)))).card : ℝ) ≤
        (4 * C_X + 1) * (32 * (M * N₂) * (1 + Real.log (4 * (M * N₂))) ^ 3) := by
      calc
        _ ≤ ∑ k₂ ∈ Finset.Icc 1 T, ((k₂.divisors.card : ℝ) ^ 2) * (4 * C_X + 1) :=
              Finset.sum_le_sum (fun k₂ _ => mul_le_mul_of_nonneg_left (hdeg b a hbN k₂) (sq_nonneg _))
        _ = (4 * C_X + 1) * ∑ k₂ ∈ Finset.Icc 1 T, ((k₂.divisors.card : ℝ) ^ 2) := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_sq' (by positivity)
    linarith
  calc
    _ ≤ ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
          (8 * L ^ (21 : ℝ) / Y) *
            if (N : ℤ) ∣ ((b : ℤ) * ((m * n : ℕ) : ℤ) - (a : ℤ) * ((r * s : ℕ) : ℤ)) then (1 : ℝ) else 0 :=
          Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun r _ =>
            Finset.sum_le_sum (fun s _ => hHN_le m n r s))))
    _ = (8 * L ^ (21 : ℝ) / Y) *
          ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
            if (N : ℤ) ∣ ((b : ℤ) * ((m * n : ℕ) : ℤ) - (a : ℤ) * ((r * s : ℕ) : ℤ)) then (1 : ℝ) else 0 := by
          simp_rw [← Finset.mul_sum]
    _ ≤ (8 * L ^ (21 : ℝ) / Y) * (32 * (4 * C_X + 1) * (M * N₂) * (1 + Real.log (4 * (M * N₂))) ^ 3) :=
          mul_le_mul_of_nonneg_left hcong_count (by positivity)
    _ = 256 * (4 * C_X + 1) * L ^ (21 : ℝ) * ((M * N₂) / Y) * (1 + Real.log (4 * (M * N₂))) ^ 3 := by ring

open Classical in
/-- Per-pair absolute bound on `‖markPairDiffSummand N M N₂ Y L α β a b‖` for any
`a, b ∈ A_N` with `Y < a, b < 4 Y` (`a^4, b^4 ≤ 4 M N₂`, `‖α‖ ≤ 1`, `‖β‖ ≤ 1`):
`‖D_N(a, b)‖ ≤ (32 + 256 * (4 C_X + 1) * L^21) * ((M * N₂) / Y) * (1 + log(4 M N₂))^3`. -/
lemma norm_markPairDiffSummand_le {N : ℕ} {M N₂ Y L C_X : ℝ}
    (hN : 1 ≤ N) (hL : 1 ≤ L) (hY : 0 < Y) (hM : 1 ≤ M) (hN₂ : 1 ≤ N₂) (hCX : 1 ≤ C_X)
    (hX_le : M * N₂ ≤ C_X * (N : ℝ))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1)
    {a b : ℕ} (ha : a ∈ omega27MarkSet N L) (hb : b ∈ omega27MarkSet N L)
    (ha4 : a ^ 4 ≤ Nat.floor (4 * (M * N₂))) (hb4 : b ^ 4 ≤ Nat.floor (4 * (M * N₂))) :
    ‖markPairDiffSummand N M N₂ Y L α β a b‖ ≤
      (32 + 256 * (4 * C_X + 1) * L ^ (21 : ℝ)) * ((M * N₂) / Y) * (1 + Real.log (4 * (M * N₂))) ^ 3 := by
  have hlog4MN_nn : 0 ≤ 1 + Real.log (4 * (M * N₂)) := by
    linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 4 * (M * N₂))]
  unfold markPairDiffSummand
  by_cases hpsi : concretePsi0 ((a : ℝ) / Y) = 0 ∨ concretePsi0 ((b : ℝ) / Y) = 0
  · rcases hpsi with h0 | h0 <;> simp [h0] <;> positivity
  push Not at hpsi
  have ha_range : Y < (a : ℝ) ∧ (a : ℝ) < 4 * Y := by
    by_contra hnot; exact hpsi.1 (concretePsi0_eq_zero_of_not_mem (by
      rintro ⟨h1, h4⟩; exact hnot ⟨(one_lt_div hY).mp h1, (div_lt_iff₀ hY).mp h4⟩))
  have hb_range : Y < (b : ℝ) ∧ (b : ℝ) < 4 * Y := by
    by_contra hnot; exact hpsi.2 (concretePsi0_eq_zero_of_not_mem (by
      rintro ⟨h1, h4⟩; exact hnot ⟨(one_lt_div hY).mp h1, (div_lt_iff₀ hY).mp h4⟩))
  have hpsi_le1 : |concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (concretePsi0_bounds _).1, abs_of_nonneg (concretePsi0_bounds _).1]
    exact mul_le_one₀ (concretePsi0_bounds _).2 (concretePsi0_bounds _).1 (concretePsi0_bounds _).2
  have ha_props := mem_omega27MarkSet_props hL hP_disj ha
  have hb_props := mem_omega27MarkSet_props hL hP_disj hb
  have ha1 : 1 ≤ a := by have := ha_props.2.2.1; omega
  have hb1 : 1 ≤ b := by have := hb_props.2.2.1; omega
  let boxM := Finset.Icc 1 (Nat.floor (2 * M))
  let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
  have hcoeff_le1 : ∀ m n r s, ‖α m * star (α r) * β n * star (β s)‖ ≤ 1 := fun m n r s => by
    simp only [norm_mul, norm_star]
    have h1 := mul_le_one₀ (hα m) (norm_nonneg _) (hα r)
    have h3 := mul_le_one₀ h1 (norm_nonneg _) (hβ n)
    exact mul_le_one₀ h3 (norm_nonneg _) (hβ s)
  have hraw_bd := markPairDiff_raw_sum_le hY hM hN₂ ha1 hb1 ha_props.2.1 hb_props.2.1
    ha_range.1 hb_range.1 ha4 hb4
  have hmaj_bd := markPairDiff_maj_sum_le hN hL hY hM hN₂ hCX hX_le ha_props.2.1 hb_props.2.1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    |concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y)| * ‖_‖
        ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right hpsi_le1 (norm_nonneg _)
    _ = ‖_‖ := one_mul _
    _ ≤ ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
          ‖α m * star (α r) * β n * star (β s) *
            ((if (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
                (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) then (1 : ℂ) else 0) -
             ((concreteHN N L Y ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b : ℝ) : ℂ))‖ := by
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum (fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))))))
    _ ≤ ∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
          ((if (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
                (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) then (1 : ℝ) else 0) +
            |concreteHN N L Y ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b|) := by
          refine Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun r _ =>
            Finset.sum_le_sum (fun s _ => ?_))))
          rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (hcoeff_le1 m n r s)).trans ?_
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · split_ifs <;> simp
          · rw [Complex.norm_real, Real.norm_eq_abs]
    _ = (∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
          if (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
            (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) then (1 : ℝ) else 0) +
        (∑ m ∈ boxM, ∑ n ∈ boxN2, ∑ r ∈ boxM, ∑ s ∈ boxN2,
          |concreteHN N L Y ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) a b|) := by
          simp_rw [Finset.sum_add_distrib]
    _ ≤ _ := by linarith [hraw_bd, hmaj_bd]

/-- Collision-avoiding shared-list probability `w_N(a, b)` for `a, b ∈ A_N` (`paper/main.tex` line 707):
product over `i : Fin 26` of the ordered distinct-`J`-tuple reciprocal probability avoiding the
primes of `a` and `b` in band `i`. -/
def wN_weight (N : ℕ) (L : ℝ) (a b : ℕ) : ℝ :=
  ∏ i : Fin 26,
    ∑ q ∈ (Fintype.piFinset (fun _ : Fin (concreteJ L) => omega27Band N L i)).filter
        (fun q => Function.Injective q ∧ ∀ j : Fin (concreteJ L), ¬ (q j ∣ a) ∧ ¬ (q j ∣ b)),
      ∏ j : Fin (concreteJ L), (omega27BandMass N L i * (q j : ℝ))⁻¹

/-- Union bound `0 ≤ 1 - w_N(a, b) ≤ 104 * (J + 1)^2 * exp(-L^{a_min})` (`paper/main.tex` line 707). -/
lemma wN_weight_bounds {N : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hmass : ∀ i : Fin 26, 1 / 2 ≤ omega27BandMass N L i ∧ omega27BandMass N L i < 1)
    {a b : ℕ} (ha : a ∈ omega27MarkSet N L) (hb : b ∈ omega27MarkSet N L) :
    0 ≤ wN_weight N L a b ∧ wN_weight N L a b ≤ 1 ∧
    1 - wN_weight N L a b ≤ 104 * (((concreteJ L + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
  classical
  have hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i := fun i => by linarith [(hmass i).1]
  rcases Finset.mem_image.mp ha with ⟨fa, hfa, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨fb, hfb, rfl⟩
  have hfa' := Fintype.mem_piFinset.mp hfa
  have hfb' := Fintype.mem_piFinset.mp hfb
  let w_i (i : Fin 26) : ℝ :=
    ∑ q ∈ (Fintype.piFinset (fun _ : Fin (concreteJ L) => omega27Band N L i)).filter
        (fun q => Function.Injective q ∧ ∀ j : Fin (concreteJ L), ¬ (q j ∣ ∏ r, fa r) ∧ ¬ (q j ∣ ∏ r, fb r)),
      ∏ j : Fin (concreteJ L), (omega27BandMass N L i * (q j : ℝ))⁻¹
  have hband_total : ∀ i : Fin 26,
      ∑ q ∈ Fintype.piFinset (fun _ : Fin (concreteJ L) => omega27Band N L i),
        ∏ j : Fin (concreteJ L), (omega27BandMass N L i * (q j : ℝ))⁻¹ = 1 := by
    intro i
    rw [← prod_sum_piFinset (f := fun _ (p : ℕ) => (omega27BandMass N L i * (p : ℝ))⁻¹)]
    have h1 : ∀ _j : Fin (concreteJ L),
        ∑ p ∈ omega27Band N L i, (omega27BandMass N L i * (p : ℝ))⁻¹ = 1 := fun _ => by
      simp_rw [mul_inv]
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ (ne_of_gt (hV_pos i))
    exact Finset.prod_eq_one (fun j _ => h1 j)
  have hwi_bounds : ∀ i : Fin 26,
      0 ≤ w_i i ∧ w_i i ≤ 1 ∧
      1 - w_i i ≤ 4 * (((concreteJ L + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
    intro i
    have hV_nn : 0 ≤ omega27BandMass N L i := le_of_lt (hV_pos i)
    set P := omega27Band N L i
    set full := Fintype.piFinset (fun _ : Fin (concreteJ L) => P)
    set good := full.filter (fun q => Function.Injective q ∧
      ∀ j : Fin (concreteJ L), ¬ (q j ∣ ∏ r, fa r) ∧ ¬ (q j ∣ ∏ r, fb r))
    have hnn : 0 ≤ w_i i := Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    have hle1 : w_i i ≤ 1 := by
      rw [← hband_total i]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    have h1sub : 1 - w_i i = ∑ q ∈ full \ good, ∏ j : Fin (concreteJ L), (omega27BandMass N L i * (q j : ℝ))⁻¹ := by
      have hsub : good ⊆ full := Finset.filter_subset _ full
      have htot := Finset.sum_sdiff hsub (f := fun q => ∏ j : Fin (concreteJ L), (omega27BandMass N L i * (q j : ℝ))⁻¹)
      rw [hband_total i] at htot
      linarith
    -- Every `q ∈ full \ good` hits either `fa i` at some `j`, or `fb i` at some `j`, or `q j₁ = q j₂` for some `j₁ ≠ j₂`!
    have hcover : full \ good ⊆
        (Finset.univ.biUnion (fun j : Fin (concreteJ L) => full.filter (fun q => q j = fa i))) ∪
        (Finset.univ.biUnion (fun j : Fin (concreteJ L) => full.filter (fun q => q j = fb i))) ∪
        ((Finset.univ ×ˢ Finset.univ).filter (fun jj : Fin (concreteJ L) × Fin (concreteJ L) => jj.1 ≠ jj.2)).biUnion
          (fun jj => full.filter (fun q => q jj.1 = q jj.2)) := by
      intro q hq
      rcases Finset.mem_sdiff.mp hq with ⟨hq_full, hq_ngood⟩
      have hnot : ¬ (Function.Injective q ∧ ∀ j : Fin (concreteJ L), ¬ (q j ∣ ∏ r, fa r) ∧ ¬ (q j ∣ ∏ r, fb r)) :=
        fun h => hq_ngood (Finset.mem_filter.mpr ⟨hq_full, h⟩)
      have hqP : ∀ j, q j ∈ P := Fintype.mem_piFinset.mp hq_full
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_product]
      by_cases hinj : Function.Injective q
      · have hex : ∃ j, q j ∣ ∏ r, fa r ∨ q j ∣ ∏ r, fb r := by
          by_contra hall; push Not at hall; exact hnot ⟨hinj, hall⟩
        rcases hex with ⟨j, hda | hdb⟩
        · left; left; refine ⟨j, hq_full, ?_⟩
          have hp := (mem_omega27Band_iff.mp (hqP j)).1
          rcases (Prime.dvd_finset_prod_iff hp.prime _).mp hda with ⟨r, _, hqr⟩
          have heq := (Nat.prime_dvd_prime_iff_eq hp (mem_omega27Band_iff.mp (hfa' r)).1).mp hqr
          have hri : r = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hP_disj hne) (hfa' r) (heq ▸ hqP j)
          subst hri; exact heq
        · left; right; refine ⟨j, hq_full, ?_⟩
          have hp := (mem_omega27Band_iff.mp (hqP j)).1
          rcases (Prime.dvd_finset_prod_iff hp.prime _).mp hdb with ⟨r, _, hqr⟩
          have heq := (Nat.prime_dvd_prime_iff_eq hp (mem_omega27Band_iff.mp (hfb' r)).1).mp hqr
          have hri : r = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hP_disj hne) (hfb' r) (heq ▸ hqP j)
          subst hri; exact heq
      · right
        rw [Function.Injective] at hinj; push Not at hinj
        rcases hinj with ⟨j₁, j₂, heq, hne⟩
        exact ⟨(j₁, j₂), hne, hq_full, heq⟩
    have hinv_band : ∀ p ∈ P, (omega27BandMass N L i * (p : ℝ))⁻¹ ≤ 2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
      intro p hp
      have hp_gt : Real.exp (L ^ ((0.001 : ℝ) + 1 / 27000)) < (p : ℝ) :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (omega27BandExp_ge_amin i)))
          (mem_omega27Band_iff.mp hp).2.2.1
      have hVinv : (omega27BandMass N L i)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (hV_pos i) (by norm_num : (0 : ℝ) < 2)]
        simpa only [one_div] using (hmass i).1
      have hpinv : (p : ℝ)⁻¹ ≤ Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
        rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (le_of_lt hp_gt)
      rw [mul_inv]
      exact mul_le_mul hVinv hpinv (by positivity) (by norm_num)
    -- Fixed-slot weight `∑_{q ∈ full, q j = p₀} ∏_r (V * q r)⁻¹ = (V * p₀)⁻¹`.
    have hfixed : ∀ (j₀ : Fin (concreteJ L)) (p₀ : ℕ), p₀ ∈ P →
        ∑ q ∈ full.filter (fun q => q j₀ = p₀), ∏ j : Fin (concreteJ L), (omega27BandMass N L i * (q j : ℝ))⁻¹ =
          (omega27BandMass N L i * (p₀ : ℝ))⁻¹ := by
      intro j₀ p₀ hp₀
      have hfilt_eq : full.filter (fun q => q j₀ = p₀) =
          Fintype.piFinset (fun j : Fin (concreteJ L) => if j = j₀ then {p₀} else P) := by
        ext q; simp only [full, Finset.mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨hq, hj⟩ j
          by_cases h : j = j₀
          · subst h; simp [hj]
          · simp [h, hq j]
        · intro hq
          refine ⟨fun j => ?_, by simpa using hq j₀⟩
          by_cases h : j = j₀
          · subst h; have := hq j; simp only [↓reduceIte, Finset.mem_singleton] at this; rwa [this]
          · simpa [h] using hq j
      rw [hfilt_eq, ← prod_sum_piFinset (f := fun _ (p : ℕ) => (omega27BandMass N L i * (p : ℝ))⁻¹),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hrest : ∏ j ∈ Finset.univ.erase j₀,
          ∑ p ∈ (if j = j₀ then {p₀} else P), (omega27BandMass N L i * (p : ℝ))⁻¹ = 1 := by
        refine Finset.prod_eq_one (fun j hj => ?_)
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        simp only [hne, ↓reduceIte, mul_inv, ← Finset.mul_sum]
        exact inv_mul_cancel₀ (ne_of_gt (hV_pos i))
      rw [hrest, mul_one]; simp
    -- Pair-collision weight `∑_{q ∈ full, q j₁ = q j₂} ∏_r (V * q r)⁻¹ ≤ 2 * exp(-L^{a_min})` for `j₁ ≠ j₂`!
    have hpair : ∀ (j₁ j₂ : Fin (concreteJ L)), j₁ ≠ j₂ →
        ∑ q ∈ full.filter (fun q => q j₁ = q j₂), ∏ j : Fin (concreteJ L), (omega27BandMass N L i * (q j : ℝ))⁻¹ ≤
          2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
      intro j₁ j₂ hne
      have hpart : full.filter (fun q => q j₁ = q j₂) =
          P.biUnion (fun p₀ => full.filter (fun q => q j₁ = p₀ ∧ q j₂ = p₀)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hq, heq⟩; exact ⟨q j₁, (Fintype.mem_piFinset.mp hq) j₁, hq, rfl, heq.symm⟩
        · rintro ⟨p₀, _, hq, h1, h2⟩; exact ⟨hq, h1.trans h2.symm⟩
      rw [hpart, Finset.sum_biUnion]
      · have hterm_p : ∀ p₀ ∈ P,
            ∑ q ∈ full.filter (fun q => q j₁ = p₀ ∧ q j₂ = p₀),
              ∏ j : Fin (concreteJ L), (omega27BandMass N L i * (q j : ℝ))⁻¹ =
            (omega27BandMass N L i * (p₀ : ℝ))⁻¹ * (omega27BandMass N L i * (p₀ : ℝ))⁻¹ := by
          intro p₀ hp₀
          have hfilt_eq : full.filter (fun q => q j₁ = p₀ ∧ q j₂ = p₀) =
              Fintype.piFinset (fun j : Fin (concreteJ L) => if j = j₁ ∨ j = j₂ then {p₀} else P) := by
            ext q; simp only [full, Finset.mem_filter, Fintype.mem_piFinset]
            constructor
            · rintro ⟨hq, h1, h2⟩ j; by_cases h : j = j₁ ∨ j = j₂
              · rcases h with rfl | rfl <;> simp [h1, h2]
              · simp [h, hq j]
            · intro hq
              refine ⟨fun j => ?_, by simpa using hq j₁, by simpa using hq j₂⟩
              by_cases h : j = j₁ ∨ j = j₂
              · have := hq j; simp only [h, ↓reduceIte, Finset.mem_singleton] at this; rwa [this]
              · simpa [h] using hq j
          rw [hfilt_eq, ← prod_sum_piFinset (f := fun _ (p : ℕ) => (omega27BandMass N L i * (p : ℝ))⁻¹),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
            ← Finset.mul_prod_erase (Finset.univ.erase j₁) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
          have hrest : ∏ j ∈ (Finset.univ.erase j₁).erase j₂,
              ∑ p ∈ (if j = j₁ ∨ j = j₂ then {p₀} else P), (omega27BandMass N L i * (p : ℝ))⁻¹ = 1 := by
            refine Finset.prod_eq_one (fun j hj => ?_)
            have h2 := (Finset.mem_erase.mp hj).1
            have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp only [h1, h2, or_self, ↓reduceIte, mul_inv, ← Finset.mul_sum]
            exact inv_mul_cancel₀ (ne_of_gt (hV_pos i))
          rw [hrest, mul_one]; simp
        rw [Finset.sum_congr rfl hterm_p]
        calc
          ∑ p₀ ∈ P, (omega27BandMass N L i * (p₀ : ℝ))⁻¹ * (omega27BandMass N L i * (p₀ : ℝ))⁻¹
              ≤ ∑ p₀ ∈ P, (omega27BandMass N L i * (p₀ : ℝ))⁻¹ * (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) :=
                Finset.sum_le_sum (fun p₀ hp₀ => mul_le_mul_of_nonneg_left (hinv_band p₀ hp₀) (by positivity))
          _ = (∑ p₀ ∈ P, (omega27BandMass N L i * (p₀ : ℝ))⁻¹) * (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) :=
                (Finset.sum_mul _ _ _).symm
          _ = 1 * (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) := by
                congr 1; simp_rw [mul_inv, ← Finset.mul_sum]; exact inv_mul_cancel₀ (ne_of_gt (hV_pos i))
          _ = 2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := one_mul _
      · intro p₁ _ p₂ _ hpne; change Disjoint _ _; rw [Finset.disjoint_left]; intro q h1 h2
        exact hpne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    -- Combine the 3 union-bound pieces!
    let f_w (q : Fin (concreteJ L) → ℕ) : ℝ := ∏ j : Fin (concreteJ L), (omega27BandMass N L i * (q j : ℝ))⁻¹
    have hf_nn : ∀ q, 0 ≤ f_w q := fun q => Finset.prod_nonneg (fun _ _ => by positivity)
    have hsum_union : ∀ (s₁ s₂ : Finset (Fin (concreteJ L) → ℕ)),
        ∑ q ∈ s₁ ∪ s₂, f_w q ≤ ∑ q ∈ s₁, f_w q + ∑ q ∈ s₂, f_w q := fun s₁ s₂ => by
      linarith [Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f_w),
        Finset.sum_nonneg (s := s₁ ∩ s₂) (fun q _ => hf_nn q)]
    have hsum_le : ∑ q ∈ full \ good, f_w q ≤
        (∑ j : Fin (concreteJ L), ∑ q ∈ full.filter (fun q => q j = fa i), f_w q) +
        (∑ j : Fin (concreteJ L), ∑ q ∈ full.filter (fun q => q j = fb i), f_w q) +
        (∑ jj ∈ (Finset.univ ×ˢ Finset.univ).filter (fun jj : Fin (concreteJ L) × Fin (concreteJ L) => jj.1 ≠ jj.2),
          ∑ q ∈ full.filter (fun q => q jj.1 = q jj.2), f_w q) := by
      calc
        ∑ q ∈ full \ good, f_w q
            ≤ ∑ q ∈ (Finset.univ.biUnion (fun j : Fin (concreteJ L) => full.filter (fun q => q j = fa i))) ∪
                (Finset.univ.biUnion (fun j : Fin (concreteJ L) => full.filter (fun q => q j = fb i))) ∪
                ((Finset.univ ×ˢ Finset.univ).filter (fun jj : Fin (concreteJ L) × Fin (concreteJ L) => jj.1 ≠ jj.2)).biUnion
                  (fun jj => full.filter (fun q => q jj.1 = q jj.2)), f_w q :=
              Finset.sum_le_sum_of_subset_of_nonneg hcover (fun q _ _ => hf_nn q)
        _ ≤ _ := by
              have hu1 := hsum_union
                ((Finset.univ.biUnion (fun j : Fin (concreteJ L) => full.filter (fun q => q j = fa i))) ∪
                  (Finset.univ.biUnion (fun j : Fin (concreteJ L) => full.filter (fun q => q j = fb i))))
                (((Finset.univ ×ˢ Finset.univ).filter (fun jj : Fin (concreteJ L) × Fin (concreteJ L) => jj.1 ≠ jj.2)).biUnion
                  (fun jj => full.filter (fun q => q jj.1 = q jj.2)))
              have hu2 := hsum_union
                (Finset.univ.biUnion (fun j : Fin (concreteJ L) => full.filter (fun q => q j = fa i)))
                (Finset.univ.biUnion (fun j : Fin (concreteJ L) => full.filter (fun q => q j = fb i)))
              have hb1 := sum_biUnion_le_sum Finset.univ (fun j : Fin (concreteJ L) => full.filter (fun q => q j = fa i)) f_w hf_nn
              have hb2 := sum_biUnion_le_sum Finset.univ (fun j : Fin (concreteJ L) => full.filter (fun q => q j = fb i)) f_w hf_nn
              have hb3 := sum_biUnion_le_sum
                ((Finset.univ ×ˢ Finset.univ).filter (fun jj : Fin (concreteJ L) × Fin (concreteJ L) => jj.1 ≠ jj.2))
                (fun jj => full.filter (fun q => q jj.1 = q jj.2)) f_w hf_nn
              linarith
    have hA_le : ∑ j : Fin (concreteJ L), ∑ q ∈ full.filter (fun q => q j = fa i), f_w q ≤
        (concreteJ L : ℝ) * (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) := by
      calc
        _ ≤ ∑ _j : Fin (concreteJ L), (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) :=
              Finset.sum_le_sum (fun j _ => by rw [hfixed j (fa i) (hfa' i)]; exact hinv_band (fa i) (hfa' i))
        _ = (concreteJ L : ℝ) * (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) := by simp
    have hB_le : ∑ j : Fin (concreteJ L), ∑ q ∈ full.filter (fun q => q j = fb i), f_w q ≤
        (concreteJ L : ℝ) * (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) := by
      calc
        _ ≤ ∑ _j : Fin (concreteJ L), (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) :=
              Finset.sum_le_sum (fun j _ => by rw [hfixed j (fb i) (hfb' i)]; exact hinv_band (fb i) (hfb' i))
        _ = (concreteJ L : ℝ) * (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) := by simp
    have hC_le :
        ∑ jj ∈ (Finset.univ ×ˢ Finset.univ).filter (fun jj : Fin (concreteJ L) × Fin (concreteJ L) => jj.1 ≠ jj.2),
          ∑ q ∈ full.filter (fun q => q jj.1 = q jj.2), f_w q ≤
        ((concreteJ L : ℝ) ^ 2) * (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) := by
      calc
        _ ≤ ∑ _jj ∈ (Finset.univ ×ˢ Finset.univ).filter (fun jj : Fin (concreteJ L) × Fin (concreteJ L) => jj.1 ≠ jj.2),
              (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) :=
              Finset.sum_le_sum (fun jj hjj => hpair jj.1 jj.2 (Finset.mem_filter.mp hjj).2)
        _ = ((((Finset.univ ×ˢ Finset.univ).filter
              (fun jj : Fin (concreteJ L) × Fin (concreteJ L) => jj.1 ≠ jj.2)).card : ℝ)) *
              (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) := by simp
        _ ≤ ((concreteJ L : ℝ) ^ 2) * (2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hc : ((Finset.univ ×ˢ Finset.univ).filter
                  (fun jj : Fin (concreteJ L) × Fin (concreteJ L) => jj.1 ≠ jj.2)).card ≤
                  concreteJ L * concreteJ L := by
                have h1 := Finset.card_le_card (Finset.filter_subset
                  (fun jj : Fin (concreteJ L) × Fin (concreteJ L) => jj.1 ≠ jj.2)
                  (Finset.univ ×ˢ (Finset.univ : Finset (Fin (concreteJ L)))))
                simpa [Finset.card_product] using h1
              have hcr : ((((Finset.univ ×ˢ Finset.univ).filter
                  (fun jj : Fin (concreteJ L) × Fin (concreteJ L) => jj.1 ≠ jj.2)).card : ℕ) : ℝ) ≤
                  ((concreteJ L * concreteJ L : ℕ) : ℝ) := by exact_mod_cast hc
              push_cast at hcr; linarith [sq (concreteJ L : ℝ)]
    refine ⟨hnn, hle1, ?_⟩
    rw [h1sub]
    have hJ_nn : (0 : ℝ) ≤ (concreteJ L : ℝ) := Nat.cast_nonneg _
    have hexp_nn : 0 ≤ Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := le_of_lt (Real.exp_pos _)
    have hpoly : 2 * (concreteJ L : ℝ) + 2 * (concreteJ L : ℝ) + 2 * (concreteJ L : ℝ) ^ 2 ≤
        4 * (((concreteJ L + 1 : ℕ) : ℝ) ^ 2) := by push_cast; nlinarith
    have hcomb := mul_le_mul_of_nonneg_right hpoly hexp_nn
    linarith [hsum_le, hA_le, hB_le, hC_le, hcomb]
  -- Product over `i : Fin 26`: `1 - ∏_i w_i ≤ ∑_i (1 - w_i)`.
  have hprod_sub : ∀ (s : Finset (Fin 26)),
      1 - ∏ i ∈ s, w_i i ≤ ∑ i ∈ s, (1 - w_i i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hwa := hwi_bounds a
      have hps_nn : 0 ≤ ∏ i ∈ s, w_i i := Finset.prod_nonneg (fun i _ => (hwi_bounds i).1)
      have hps_le1 : ∏ i ∈ s, w_i i ≤ 1 := by
        calc
          ∏ i ∈ s, w_i i ≤ ∏ _i ∈ s, (1 : ℝ) := Finset.prod_le_prod (fun i _ => (hwi_bounds i).1) (fun i _ => (hwi_bounds i).2.1)
          _ = 1 := by simp
      nlinarith
  change 0 ≤ ∏ i : Fin 26, w_i i ∧ ∏ i : Fin 26, w_i i ≤ 1 ∧
    1 - ∏ i : Fin 26, w_i i ≤ 104 * (((concreteJ L + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))
  refine ⟨Finset.prod_nonneg (fun i _ => (hwi_bounds i).1), ?_, ?_⟩
  · calc
      ∏ i : Fin 26, w_i i ≤ ∏ _i : Fin 26, (1 : ℝ) :=
        Finset.prod_le_prod (fun i _ => (hwi_bounds i).1) (fun i _ => (hwi_bounds i).2.1)
      _ = 1 := by simp
  · calc
      1 - ∏ i : Fin 26, w_i i ≤ ∑ i : Fin 26, (1 - w_i i) := hprod_sub Finset.univ
      _ ≤ ∑ _i : Fin 26, (4 * (((concreteJ L + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) :=
            Finset.sum_le_sum (fun i _ => (hwi_bounds i).2.2)
      _ = 104 * (((concreteJ L + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by simp; ring

/-- **Proposition 4.1(1) + `1 - w_N(a, b)` Tail Bound:**
The difference between `Q_Y_sgn - Q_Y_maj` and its `w_N`-weighted coprime-mark part is
`≤ X * Y * L^(-(5.2 : ℝ))` for all sufficiently large `L`. -/
theorem prop41_coprime_and_wN_error_bound (C_N C_X : ℝ) (hCN : 1 ≤ C_N) (hCX : 1 ≤ C_X) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {M N₂ Y x L : ℝ},
        L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
        0 < Y → Y ≤ Real.exp (52 * L ^ (0.002 : ℝ)) →
        x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
        M * N₂ ≤ C_X * (N : ℝ) →
        ∀ {α β : ℕ → ℂ}, (∀ m, ‖α m‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) →
          ‖(Q_Y_sgn N M N₂ Y L α β - Q_Y_maj N M N₂ Y L α β) -
            (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
              ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
                if Nat.Coprime a b then ((wN_weight N L a b : ℝ) : ℂ) * markPairDiffSummand N M N₂ Y L α β a b else 0‖ ≤
          (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by
  obtain ⟨L_mert, hLm_2, hMert⟩ := omega27Band_mertens_threshold C_N hCN
  -- Thresholds:
  -- (1) `L ≥ 2000000` implies `1250 * L^0.002 ≤ L` (since `1250^2 ≤ L` and `L^0.002 ≤ L^0.5`).
  let L1 : ℝ := 2000000
  have hL1 : ∀ L : ℝ, L1 ≤ L → 1250 * L ^ (0.002 : ℝ) ≤ L ^ (1 : ℝ) := by
    intro L hL
    have hL1' : (1 : ℝ) ≤ L := by dsimp [L1] at hL; linarith
    have h1250 : (1250 : ℝ) ≤ L ^ (0.5 : ℝ) := by
      have hsq : (1250 : ℝ) ^ 2 ≤ L := by dsimp [L1] at hL; linarith
      have := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 0.5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this
      rw [show (1 : ℝ) / 2 = 0.5 by norm_num] at this
      exact this
    have h002 : L ^ (0.002 : ℝ) ≤ L ^ (0.5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1' (by norm_num)
    calc
      1250 * L ^ (0.002 : ℝ) ≤ L ^ (0.5 : ℝ) * L ^ (0.5 : ℝ) :=
        mul_le_mul h1250 h002 (by positivity) (by positivity)
      _ = L ^ (1 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
  -- (2) `4^26 * (416 + 16 * 104 * 4 * L^0.99) * (32 + 256 * (4 C_X + 1) * L^21) * (4 * C_N * L)^3 * exp(-L^0.001) ≤ L^(-5.2)`:
  --     absorb all polynomial factors into `C_poly * L^31 * exp(-L^0.001) ≤ 1`!
  let C_poly : ℝ := (4 : ℝ) ^ 26 * (416 + 16 * 104 * 4) * (32 + 256 * (4 * C_X + 1)) * (4 * C_N + 4 * C_X + 10) ^ 3
  obtain ⟨L2, _, hL2⟩ :=
    exists_const_mul_rpow_mul_exp_neg_le C_poly 31 1 0.001 0 (by positivity) (by norm_num) (by norm_num)
  let L₀ : ℝ := max (max L_mert 200) (max L1 L2)
  have hL₀_2 : 2 ≤ L₀ := le_trans hLm_2 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨L₀, hL₀_2, ?_⟩
  intro N hN M N₂ Y x L hL hx_exp hlogN hY hY_hi hMx hN₂x hX_le α β hα hβ
  have hL_mert : L_mert ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_200 : 200 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_1 : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_2 : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL_ge1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨hP_disj, _, hmass, _⟩ := hMert hN hL_mert hlogN
  have hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i := fun i => by linarith [(hmass i).1]
  have hV_prod_le : (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 ≤ (4 : ℝ) ^ 26 := by
    have h1 : ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ≤ (2 : ℝ) ^ 26 := by
      calc
        ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ≤ ∏ _i : Fin 26, (2 : ℝ) :=
          Finset.prod_le_prod (fun i _ => inv_nonneg.mpr (le_of_lt (hV_pos i))) (fun i _ => by
            rw [inv_le_comm₀ (hV_pos i) (by norm_num : (0 : ℝ) < 2)]
            simpa only [one_div] using (hmass i).1)
        _ = (2 : ℝ) ^ 26 := by simp
    calc
      (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 ≤ ((2 : ℝ) ^ 26) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (le_of_lt (hV_pos i)))) h1 2
      _ = (4 : ℝ) ^ 26 := by norm_num
  have hx_ge : Real.exp 200 ≤ x := (Real.exp_le_exp.mpr hL_200).trans hx_exp
  have hM_ge1 : 1 ≤ M := by
    have h1 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
      calc
        (2 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp 40]
        _ = (Real.exp 200) ^ ((1 : ℝ) / 5) := by rw [← Real.exp_mul]; norm_num
        _ ≤ x ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) hx_ge (by norm_num)
    linarith
  have hN₂_ge1 : 1 ≤ N₂ := by
    have h1 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
      calc
        (2 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp 40]
        _ = (Real.exp 200) ^ ((1 : ℝ) / 5) := by rw [← Real.exp_mul]; norm_num
        _ ≤ x ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) hx_ge (by norm_num)
    linarith
  -- `4 * M * N₂ ≥ exp(2 L / 5)` and `(4 * Y)^4 ≤ 256 * exp(208 * L^0.002) ≤ exp(2 L / 5) - 1`, so `a^4 ≤ ⌊4 M N₂⌋`!
  have ha4_of_lt4Y : ∀ a : ℕ, (a : ℝ) < 4 * Y → a ^ 4 ≤ Nat.floor (4 * (M * N₂)) := by
    intro a ha4Y
    apply Nat.le_floor
    have hMN_ge : Real.exp (2 * L / 5) ≤ 4 * (M * N₂) := by
      have hx25 : Real.exp (2 * L / 5) ≤ x ^ ((2 : ℝ) / 5) := by
        calc
          Real.exp (2 * L / 5) = (Real.exp L) ^ ((2 : ℝ) / 5) := by rw [← Real.exp_mul]; congr 1; ring
          _ ≤ x ^ ((2 : ℝ) / 5) := Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) hx_exp (by norm_num)
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_exp
      have hmul : (x ^ ((1 : ℝ) / 5) / 2) * (x ^ ((1 : ℝ) / 5) / 2) ≤ M * N₂ :=
        mul_le_mul hMx hN₂x (by positivity) (by positivity)
      have hpow : x ^ ((1 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) = x ^ ((2 : ℝ) / 5) := by
        rw [← Real.rpow_add (lt_of_lt_of_le (Real.exp_pos _) hx_exp)]; norm_num
      nlinarith
    have h4Y4 : (4 * Y) ^ 4 ≤ Real.exp (2 * L / 5) := by
      have h256 : (256 : ℝ) ≤ Real.exp (10 * L ^ (0.002 : ℝ)) := by
        have htay := Real.pow_div_factorial_le_exp 10 (by norm_num) 4
        have h256_10 : (256 : ℝ) ≤ Real.exp 10 := by
          have : (10 : ℝ) ^ 4 / (Nat.factorial 4 : ℝ) = 10000 / 24 := by norm_num [Nat.factorial]
          linarith
        exact h256_10.trans (Real.exp_le_exp.mpr (by
          have := Real.one_le_rpow hL_ge1 (by norm_num : (0 : ℝ) ≤ 0.002); linarith))
      have h218 : 218 * L ^ (0.002 : ℝ) ≤ 2 * L / 5 := by
        have h := hL1 L hL_1; rw [Real.rpow_one] at h; linarith
      calc
        (4 * Y) ^ 4 = 256 * Y ^ 4 := by ring
        _ ≤ Real.exp (10 * L ^ (0.002 : ℝ)) * (Real.exp (52 * L ^ (0.002 : ℝ))) ^ 4 :=
              mul_le_mul h256 (pow_le_pow_left₀ (le_of_lt hY) hY_hi 4) (by positivity) (by positivity)
        _ = Real.exp (218 * L ^ (0.002 : ℝ)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (2 * L / 5) := Real.exp_le_exp.mpr h218
    push_cast
    exact (pow_le_pow_left₀ (Nat.cast_nonneg a) (le_of_lt ha4Y) 4).trans (h4Y4.trans hMN_ge)
  -- Bound `1 + log(4 * M * N₂) ≤ (4 * C_N + 4 * C_X + 10) * L`.
  have hlog4MN : 1 + Real.log (4 * (M * N₂)) ≤ (4 * C_N + 4 * C_X + 10) * L := by
    have h4X_le : 4 * (M * N₂) ≤ 4 * C_X * (N : ℝ) := by linarith
    have hlog_4CX : Real.log (4 * C_X) ≤ 4 * C_X := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 4 * C_X)]
    have h1 : Real.log (4 * (M * N₂)) ≤ Real.log (4 * C_X * (N : ℝ)) :=
      Real.log_le_log (by positivity) h4X_le
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    rw [Real.log_mul (by positivity) hN_ne] at h1
    nlinarith
  -- Rewrite the difference on active pairs `A_Y × A_Y`.
  rw [Q_Y_diff_eq_sum_markPairDiffSummand hL_ge1 hP_disj α β, ← mul_sub, ← Finset.sum_sub_distrib]
  let A_Y : Finset ℕ := (omega27MarkSet N L).filter (fun a : ℕ => Y < (a : ℝ) ∧ (a : ℝ) < 4 * Y)
  have hzero_off : ∀ a ∈ omega27MarkSet N L, ∀ b ∈ omega27MarkSet N L,
      (a ∉ A_Y ∨ b ∉ A_Y) → markPairDiffSummand N M N₂ Y L α β a b = 0 := by
    intro a ha b hb hor
    unfold markPairDiffSummand
    have hpsi0 : concretePsi0 ((a : ℝ) / Y) = 0 ∨ concretePsi0 ((b : ℝ) / Y) = 0 := by
      rcases hor with hna | hnb
      · left; apply concretePsi0_eq_zero_of_not_mem
        rintro ⟨h1, h4⟩; exact hna (Finset.mem_filter.mpr ⟨ha, (one_lt_div hY).mp h1, (div_lt_iff₀ hY).mp h4⟩)
      · right; apply concretePsi0_eq_zero_of_not_mem
        rintro ⟨h1, h4⟩; exact hnb (Finset.mem_filter.mpr ⟨hb, (one_lt_div hY).mp h1, (div_lt_iff₀ hY).mp h4⟩)
    rcases hpsi0 with h0 | h0 <;> simp [h0]
  have hsum_eq :
      (∑ a ∈ omega27MarkSet N L, ((∑ b ∈ omega27MarkSet N L, markPairDiffSummand N M N₂ Y L α β a b) -
        ∑ b ∈ omega27MarkSet N L, if Nat.Coprime a b then ((wN_weight N L a b : ℝ) : ℂ) * markPairDiffSummand N M N₂ Y L α β a b else 0)) =
      ∑ ab ∈ A_Y ×ˢ A_Y,
        ((if Nat.Coprime ab.1 ab.2 then 1 - wN_weight N L ab.1 ab.2 else (1 : ℝ)) : ℂ) *
          markPairDiffSummand N M N₂ Y L α β ab.1 ab.2 := by
    have h1 : ∀ a ∈ omega27MarkSet N L,
        ((∑ b ∈ omega27MarkSet N L, markPairDiffSummand N M N₂ Y L α β a b) -
          ∑ b ∈ omega27MarkSet N L, if Nat.Coprime a b then ((wN_weight N L a b : ℝ) : ℂ) * markPairDiffSummand N M N₂ Y L α β a b else 0) =
        ∑ b ∈ omega27MarkSet N L,
          ((if Nat.Coprime a b then 1 - wN_weight N L a b else (1 : ℝ)) : ℂ) *
            markPairDiffSummand N M N₂ Y L α β a b := by
      intro a _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hc : Nat.Coprime a b
      · simp only [if_pos hc, Complex.ofReal_one]; ring
      · simp only [if_neg hc, Complex.ofReal_one, one_mul, sub_zero]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
    rintro ⟨a, b⟩ hab hnot
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    have hor : a ∉ A_Y ∨ b ∉ A_Y := by
      by_contra h; push Not at h; exact hnot (Finset.mem_product.mpr h)
    rw [hzero_off a ha b hb hor, mul_zero]
  rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  -- Bound the sum over `A_Y × A_Y` using `norm_markPairDiffSummand_le`, `mark_counts_and_noncoprime_card`, `wN_weight_bounds`!
  obtain ⟨hAY_card, hNC_card⟩ := mark_counts_and_noncoprime_card hL_ge1 hY hP_disj hmass
  have hJ1_le : ((concreteJ L + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ) := by
    have h1L : 1 ≤ L ^ (0.495 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
    change ((Nat.floor (L ^ (0.495 : ℝ)) + 1 : ℕ) : ℝ) ≤ 2 * L ^ (0.495 : ℝ)
    push_cast; linarith [Nat.floor_le (Real.rpow_nonneg (le_of_lt hL0) (0.495 : ℝ))]
  have hJ1_sq : (((concreteJ L + 1 : ℕ) : ℝ) ^ 2) ≤ 4 * L ^ (0.99 : ℝ) := by
    calc
      (((concreteJ L + 1 : ℕ) : ℝ) ^ 2) ≤ (2 * L ^ (0.495 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJ1_le 2
      _ = 4 * (L ^ (0.495 : ℝ) * L ^ (0.495 : ℝ)) := by ring
      _ = 4 * L ^ (0.99 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
  set D_max : ℝ := (32 + 256 * (4 * C_X + 1) * L ^ (21 : ℝ)) * ((M * N₂) / Y) * (1 + Real.log (4 * (M * N₂))) ^ 3
  have hD_le : ∀ ab ∈ A_Y ×ˢ A_Y, ‖markPairDiffSummand N M N₂ Y L α β ab.1 ab.2‖ ≤ D_max := by
    rintro ⟨a, b⟩ hab
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    exact norm_markPairDiffSummand_le hN hL_ge1 hY hM_ge1 hN₂_ge1 hCX hX_le hP_disj hα hβ
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      (ha4_of_lt4Y a (Finset.mem_filter.mp ha).2.2) (ha4_of_lt4Y b (Finset.mem_filter.mp hb).2.2)
  have hsum_bd :
      ‖∑ ab ∈ A_Y ×ˢ A_Y,
          ((if Nat.Coprime ab.1 ab.2 then 1 - wN_weight N L ab.1 ab.2 else (1 : ℝ)) : ℂ) *
            markPairDiffSummand N M N₂ Y L α β ab.1 ab.2‖ ≤
      ((416 + 16 * 104 * 4 * L ^ (0.99 : ℝ)) * Y ^ 2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) * D_max := by
    have hsplit :
        ∑ ab ∈ A_Y ×ˢ A_Y,
          |(if Nat.Coprime ab.1 ab.2 then 1 - wN_weight N L ab.1 ab.2 else (1 : ℝ))| ≤
        (416 + 16 * 104 * 4 * L ^ (0.99 : ℝ)) * Y ^ 2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
      have hterm : ∀ ab ∈ A_Y ×ˢ A_Y,
          |(if Nat.Coprime ab.1 ab.2 then 1 - wN_weight N L ab.1 ab.2 else (1 : ℝ))| ≤
            (if ¬ Nat.Coprime ab.1 ab.2 then (1 : ℝ) else 0) +
              104 * (4 * L ^ (0.99 : ℝ)) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by
        rintro ⟨a, b⟩ hab
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        by_cases hc : Nat.Coprime a b
        · rw [if_pos hc, if_neg (not_not.mpr hc), zero_add]
          have hw := wN_weight_bounds hL_ge1 hP_disj hmass (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
          rw [abs_of_nonneg (by linarith [hw.2.1])]
          exact hw.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ1_sq (by norm_num)) (by positivity))
        · rw [if_neg hc, if_pos hc, abs_one]
          linarith [show 0 ≤ 104 * (4 * L ^ (0.99 : ℝ)) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) by positivity]
      calc
        ∑ ab ∈ A_Y ×ˢ A_Y, |(if Nat.Coprime ab.1 ab.2 then 1 - wN_weight N L ab.1 ab.2 else (1 : ℝ))|
            ≤ ∑ ab ∈ A_Y ×ˢ A_Y, ((if ¬ Nat.Coprime ab.1 ab.2 then (1 : ℝ) else 0) +
                104 * (4 * L ^ (0.99 : ℝ)) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) :=
              Finset.sum_le_sum hterm
        _ = ((((A_Y ×ˢ A_Y).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)).card : ℝ)) +
              ((A_Y.card : ℝ) ^ 2) * (104 * (4 * L ^ (0.99 : ℝ)) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
                Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
        _ ≤ 416 * Y ^ 2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) +
              (4 * Y) ^ 2 * (104 * (4 * L ^ (0.99 : ℝ)) * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) :=
              add_le_add hNC_card (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hAY_card 2) (by positivity))
        _ = (416 + 16 * 104 * 4 * L ^ (0.99 : ℝ)) * Y ^ 2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) := by ring
    have hlog_nn : 0 ≤ 1 + Real.log (4 * (M * N₂)) := by
      have h4MN1 : (1 : ℝ) ≤ 4 * (M * N₂) := by nlinarith only [hM_ge1, hN₂_ge1]
      linarith only [Real.log_nonneg h4MN1]
    have hD_nn : 0 ≤ D_max := by dsimp only [D_max]; positivity
    calc
      ‖∑ ab ∈ A_Y ×ˢ A_Y, _‖
          ≤ ∑ ab ∈ A_Y ×ˢ A_Y, |(if Nat.Coprime ab.1 ab.2 then 1 - wN_weight N L ab.1 ab.2 else (1 : ℝ))| * D_max := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ab hab => ?_))
            rw [norm_mul]
            have hnorm_c : ‖if Nat.Coprime ab.1 ab.2 then (1 : ℂ) - ((wN_weight N L ab.1 ab.2 : ℝ) : ℂ) else (1 : ℂ)‖ =
                |if Nat.Coprime ab.1 ab.2 then 1 - wN_weight N L ab.1 ab.2 else (1 : ℝ)| := by
              by_cases hc : Nat.Coprime ab.1 ab.2
              · rw [if_pos hc, if_pos hc, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              · rw [if_neg hc, if_neg hc, ← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs]
            rw [show ‖if Nat.Coprime ab.1 ab.2 then (1 : ℂ) - ((wN_weight N L ab.1 ab.2 : ℝ) : ℂ) else ((1 : ℝ) : ℂ)‖ =
                |if Nat.Coprime ab.1 ab.2 then 1 - wN_weight N L ab.1 ab.2 else (1 : ℝ)| by simpa using hnorm_c]
            exact mul_le_mul_of_nonneg_left (hD_le ab hab) (abs_nonneg _)
      _ = (∑ ab ∈ A_Y ×ˢ A_Y, |(if Nat.Coprime ab.1 ab.2 then 1 - wN_weight N L ab.1 ab.2 else (1 : ℝ))|) * D_max :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hsplit hD_nn
  -- Finally, absorb the entire `L^25 * exp(-L^{a_min})` factor into `L^(-5.2)` via `hL2`!
  have h1L99 : 1 ≤ L ^ (0.99 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
  have h1L21 : 1 ≤ L ^ (21 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
  have hlog_nn : 0 ≤ 1 + Real.log (4 * (M * N₂)) := by
    have h4MN1 : (1 : ℝ) ≤ 4 * (M * N₂) := by nlinarith only [hM_ge1, hN₂_ge1]
    linarith only [Real.log_nonneg h4MN1]
  have hfactor :
      (4 : ℝ) ^ 26 * (416 + 16 * 104 * 4 * L ^ (0.99 : ℝ)) *
        (32 + 256 * (4 * C_X + 1) * L ^ (21 : ℝ)) * (1 + Real.log (4 * (M * N₂))) ^ 3 *
        Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) ≤ L ^ (-(5.2 : ℝ)) := by
    have hexp_le : Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000)) ≤ Real.exp (-1 * L ^ (0.001 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hre := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num : (0.001 : ℝ) ≤ 0.001 + 1 / 27000)
      linarith only [hre]
    have hlog3 : (1 + Real.log (4 * (M * N₂))) ^ 3 ≤ ((4 * C_N + 4 * C_X + 10) ^ 3) * L ^ (3 : ℝ) := by
      calc
        (1 + Real.log (4 * (M * N₂))) ^ 3 ≤ ((4 * C_N + 4 * C_X + 10) * L) ^ 3 :=
          pow_le_pow_left₀ hlog_nn hlog4MN 3
        _ = (4 * C_N + 4 * C_X + 10) ^ 3 * L ^ (3 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast L 3]; norm_num
    have hL_pow : L ^ (0.99 : ℝ) * L ^ (21 : ℝ) * L ^ (3 : ℝ) * L ^ (5.2 : ℝ) ≤ L ^ (31 : ℝ) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
    have hL52_pos : 0 < L ^ (5.2 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have hneg : L ^ (-(5.2 : ℝ)) = 1 / L ^ (5.2 : ℝ) := by rw [Real.rpow_neg (le_of_lt hL0), one_div]
    rw [hneg, le_div_iff₀ hL52_pos]
    have hL2_val := hL2 L hL_2; rw [Real.rpow_zero] at hL2_val
    have h_a : 416 + 16 * 104 * 4 * L ^ (0.99 : ℝ) ≤ (416 + 16 * 104 * 4) * L ^ (0.99 : ℝ) := by linarith only [h1L99]
    have h_b : 32 + 256 * (4 * C_X + 1) * L ^ (21 : ℝ) ≤ (32 + 256 * (4 * C_X + 1)) * L ^ (21 : ℝ) := by linarith only [h1L21, hCX]
    have hCpoly_nn : 0 ≤ C_poly := by dsimp only [C_poly]; positivity
    calc
      ((4 : ℝ) ^ 26 * (416 + 16 * 104 * 4 * L ^ (0.99 : ℝ)) *
        (32 + 256 * (4 * C_X + 1) * L ^ (21 : ℝ)) * (1 + Real.log (4 * (M * N₂))) ^ 3 *
        Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) * L ^ (5.2 : ℝ)
          ≤ ((4 : ℝ) ^ 26 * ((416 + 16 * 104 * 4) * L ^ (0.99 : ℝ)) *
              ((32 + 256 * (4 * C_X + 1)) * L ^ (21 : ℝ)) * ((4 * C_N + 4 * C_X + 10) ^ 3 * L ^ (3 : ℝ)) *
              Real.exp (-1 * L ^ (0.001 : ℝ))) * L ^ (5.2 : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hL52_pos)
            refine mul_le_mul ?_ hexp_le (by positivity) (by positivity)
            refine mul_le_mul ?_ hlog3 (pow_nonneg hlog_nn 3) (by positivity)
            refine mul_le_mul ?_ h_b (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left h_a (by positivity)
      _ = C_poly * (L ^ (0.99 : ℝ) * L ^ (21 : ℝ) * L ^ (3 : ℝ) * L ^ (5.2 : ℝ)) * Real.exp (-1 * L ^ (0.001 : ℝ)) := by
            dsimp only [C_poly]; ring
      _ ≤ C_poly * L ^ (31 : ℝ) * Real.exp (-1 * L ^ (0.001 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_pow hCpoly_nn) (le_of_lt (Real.exp_pos _))
      _ ≤ 1 := hL2_val
  calc
    (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 * ‖∑ ab ∈ A_Y ×ˢ A_Y, _‖
        ≤ (4 : ℝ) ^ 26 * (((416 + 16 * 104 * 4 * L ^ (0.99 : ℝ)) * Y ^ 2 * Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) * D_max) :=
          mul_le_mul hV_prod_le hsum_bd (norm_nonneg _) (by positivity)
    _ = ((4 : ℝ) ^ 26 * (416 + 16 * 104 * 4 * L ^ (0.99 : ℝ)) *
          (32 + 256 * (4 * C_X + 1) * L ^ (21 : ℝ)) * (1 + Real.log (4 * (M * N₂))) ^ 3 *
          Real.exp (-L ^ ((0.001 : ℝ) + 1 / 27000))) * ((M * N₂) * Y) := by
          dsimp only [D_max]; field_simp [ne_of_gt hY]
    _ ≤ L ^ (-(5.2 : ℝ)) * ((M * N₂) * Y) := mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by ring

end DivisorSquareAndProp41Part1

/-! ## Section 3: Proposition 4.1(2), Physical Block Operators, and Exact Proposition 4.5(1) Recovery -/

section PhysicalBlockAndRecovery

/-- Prime factors of `u` lying in the 26 punctured bands `⋃_{i=1}^{26} P_i^N`. -/
def bandPrimeFactors (N : ℕ) (L : ℝ) (u : ℕ) : Finset ℕ :=
  u.primeFactors ∩ omega27BandUnion N L

/-- Punctured-band prime count `ω(u) = #{p ∈ ⋃_i P_i^N : p ∣ u}` (`paper/main.tex` line 489). -/
def bandCount (N : ℕ) (L : ℝ) (u : ℕ) : ℕ :=
  (bandPrimeFactors N L u).card

/-- Per-band prime count `ω_i(u) = #{p ∈ P_i^N : p ∣ u}` (`paper/main.tex` line 488). -/
def bandCountIn (N : ℕ) (L : ℝ) (i : Fin 26) (u : ℕ) : ℕ :=
  (u.primeFactors ∩ omega27Band N L i).card

/-- Squarefree punctured-band part `G(u) = ∏_{p ∈ ⋃_i P_i^N, p ∣ u} p`. -/
def bandPart (N : ℕ) (L : ℝ) (u : ℕ) : ℕ :=
  ∏ p ∈ bandPrimeFactors N L u, p

lemma bandPart_dvd (N : ℕ) (L : ℝ) (u : ℕ) : bandPart N L u ∣ u := by
  unfold bandPart bandPrimeFactors
  have hsub : u.primeFactors ∩ omega27BandUnion N L ⊆ u.primeFactors := Finset.inter_subset_left
  calc
    ∏ p ∈ u.primeFactors ∩ omega27BandUnion N L, p
        ∣ ∏ p ∈ u.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    _ ∣ u := Nat.prod_primeFactors_dvd u

/-- If `G` is a squarefree product of primes in `omega27BandUnion N L` and `m` is `Z`-rough
with `exp(2 L^0.002) < Z`, then `bandPrimeFactors N L (G * m) = G.primeFactors`,
`bandPart N L (G * m) = G`, `(G * m) / bandPart N L (G * m) = m`, and `¬ p^2 ∣ G * m`
for every band prime `p`. -/
lemma bandPart_mul_rough {N G m : ℕ} {L Z : ℝ} (hL : 1 ≤ L)
    (hZ : Real.exp (2 * L ^ (0.002 : ℝ)) < Z)
    (hG_sq : Squarefree G) (hG_sub : G.primeFactors ⊆ omega27BandUnion N L)
    (hm_pos : 1 ≤ m) (hm_rough : IsZRough Z m) :
    bandPrimeFactors N L (G * m) = G.primeFactors ∧
    bandPart N L (G * m) = G ∧
    (G * m) / bandPart N L (G * m) = m ∧
    (∀ p ∈ omega27BandUnion N L, ¬ (p ^ 2 ∣ G * m)) := by
  have hG_ne : G ≠ 0 := hG_sq.ne_zero
  have hm_ne : m ≠ 0 := by omega
  have hband_ndvd_m : ∀ p ∈ omega27BandUnion N L, ¬ (p ∣ m) := by
    intro p hp hdvd
    have hpr := mem_omega27BandUnion_props hL hp
    have hgt : Z < (p : ℝ) := hm_rough p hpr.1 hdvd
    linarith [hpr.2.2.2]
  have hpf_eq : bandPrimeFactors N L (G * m) = G.primeFactors := by
    ext p
    simp only [bandPrimeFactors, Finset.mem_inter, Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨⟨hp, hdvd, _, _⟩, hbu⟩
      refine ⟨hp, ?_, hG_ne⟩
      rcases hp.dvd_mul.mp hdvd with hG | hm
      · exact hG
      · exact absurd hm (hband_ndvd_m p hbu)
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp, hdvd.trans (dvd_mul_right G m), hG_ne, hm_ne⟩,
        hG_sub (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hG_ne⟩)⟩
  have hbp : bandPart N L (G * m) = G := by
    unfold bandPart
    rw [hpf_eq, Nat.prod_primeFactors_of_squarefree hG_sq]
  have hdiv : (G * m) / bandPart N L (G * m) = m := by
    rw [hbp, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hG_ne)]
  have hnsq : ∀ p ∈ omega27BandUnion N L, ¬ (p ^ 2 ∣ G * m) := by
    intro p hp hdvd
    have hpr := (mem_omega27BandUnion_props hL hp).1
    have hcop_pm : Nat.Coprime (p ^ 2) m :=
      ((hpr.coprime_iff_not_dvd.mpr (hband_ndvd_m p hp)).pow_left 2)
    have hp2G : p ^ 2 ∣ G := hcop_pm.dvd_of_dvd_mul_right hdvd
    rw [sq] at hp2G
    exact hpr.not_isUnit (hG_sq p hp2G)
  exact ⟨hpf_eq, hbp, hdiv, hnsq⟩

open Classical in
/-- **Aquila Lemma 2.10(ii) / Proposition 4.1(2) Raw-Indicator Equivalence:**
for `2 ≤ N`, coprime `a, b ∈ A_N ∩ (Y, 4 Y)`, and `(m n, N) = 1`, the raw indicator
`∃ h ≠ 0, N - m n = a h ∧ N - r s = b h` equals `1_{N ∣ t} * ψ₁((t/N)/Y) * 1_{t/N = b - a}`,
so subtracting `concreteHN` gives `1_{N ∣ t} * ψ₁((t/N)/Y) * concreteKarc L Y (t/N - b + a)`. -/
lemma coprime_raw_sub_HN_eq_Karc {N a b m n r s : ℕ} {Y L : ℝ}
    (hN2 : 2 ≤ N) (hL : 1 ≤ L) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (ha : a ∈ omega27MarkSet N L)
    (hab : Nat.Coprime a b)
    (haY : Y < (a : ℝ) ∧ (a : ℝ) < 4 * Y) (hbY : Y < (b : ℝ) ∧ (b : ℝ) < 4 * Y)
    (hmN : Nat.Coprime m N) (hnN : Nat.Coprime n N) :
    let t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
    ((if (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
        (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) then (1 : ℝ) else 0) -
      concreteHN N L Y t a b) =
    if (N : ℤ) ∣ t then
      concretePsi1 (((t / (N : ℤ) : ℤ) : ℝ) / Y) *
        concreteKarc L Y (t / (N : ℤ) - (b : ℤ) + (a : ℤ))
    else 0 := by
  intro t
  have ha2 : 2 ≤ a := (mem_omega27MarkSet_props hL hP_disj ha).2.2.1
  have ha0 : (a : ℤ) ≠ 0 := by omega
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have hmn_ne_N : (N : ℤ) - (m : ℤ) * (n : ℤ) ≠ 0 := by
    intro h0
    have hmn : m * n = N := by omega
    have hcop : Nat.Coprime (m * n) N := hmN.mul_left hnN
    rw [hmn, Nat.coprime_self] at hcop
    omega
  have hiff : (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
      (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) ↔
      (N : ℤ) ∣ t ∧ t / (N : ℤ) = (b : ℤ) - (a : ℤ) := by
    constructor
    · rintro ⟨h, _, h1, h2⟩
      have ht_eq : t = (N : ℤ) * ((b : ℤ) - (a : ℤ)) := by
        dsimp only [t]
        linear_combination -(b : ℤ) * h1 + (a : ℤ) * h2
      refine ⟨⟨(b : ℤ) - (a : ℤ), ht_eq⟩, ?_⟩
      rw [ht_eq, Int.mul_ediv_cancel_left _ hN0]
    · rintro ⟨hdvd, hq⟩
      have ht_eq : t = (N : ℤ) * ((b : ℤ) - (a : ℤ)) := by
        rw [← hq]; exact (Int.mul_ediv_cancel' hdvd).symm
      have hbal : (b : ℤ) * ((N : ℤ) - (m : ℤ) * (n : ℤ)) = (a : ℤ) * ((N : ℤ) - (r : ℤ) * (s : ℤ)) := by
        dsimp only [t] at ht_eq; linarith
      have ha_dvd : (a : ℤ) ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)) := by
        have hcop_z : IsCoprime (a : ℤ) (b : ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; exact hab
        exact hcop_z.dvd_of_dvd_mul_left ⟨(N : ℤ) - (r : ℤ) * (s : ℤ), hbal⟩
      rcases ha_dvd with ⟨h, hh⟩
      have hh0 : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hh; exact hmn_ne_N hh
      have h2 : (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h := by
        apply mul_left_cancel₀ ha0
        linear_combination -hbal + (b : ℤ) * hh
      exact ⟨h, hh0, hh, h2⟩
  have hpsi1_ba : concretePsi1 ((((b : ℤ) - (a : ℤ) : ℤ) : ℝ) / Y) = 1 := by
    apply concretePsi1_eq_one
    rw [abs_div, abs_of_pos hY, div_le_iff₀ hY, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
    constructor <;> linarith [haY.1, haY.2, hbY.1, hbY.2]
  unfold concreteHN concreteKarc
  by_cases hdiv : (N : ℤ) ∣ t
  · rw [if_pos hdiv, if_pos hdiv]
    by_cases hq : t / (N : ℤ) = (b : ℤ) - (a : ℤ)
    · have hex : ∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
          (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h := hiff.mpr ⟨hdiv, hq⟩
      have hz : t / (N : ℤ) - (b : ℤ) + (a : ℤ) = 0 := by omega
      rw [if_pos hex, if_pos hz, hq, hpsi1_ba]; ring
    · have hnex : ¬ (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
          (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) := fun h => hq (hiff.mp h).2
      have hnz : t / (N : ℤ) - (b : ℤ) + (a : ℤ) ≠ 0 := by omega
      rw [if_neg hnex, if_neg hnz]; ring
  · have hnex : ¬ (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
        (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) := fun h => hdiv (hiff.mp h).1
    rw [if_neg hnex, if_neg hdiv, if_neg hdiv, sub_self]

/-- **Proposition 4.1(2) (`paper/main.tex` line 501):**
on the coprime-mark kernel support, `P = (D b m, s)` and `Q = (D a r, n)` are automatically
primitive (`gcd(D b m, s) = gcd(D a r, n) = 1`), coprime to `N`, and lie in `[U, 16 U] × [V, 2 V]`
with exact punctured-band part `D b` and `D a`. -/
lemma prop41_automatic_primitivity {N D a b m n r s : ℕ} {U V d₀ M N₂ Y L Z : ℝ}
    (_hN : 1 ≤ N) (hL : 1 ≤ L) (hY : 0 < Y) (hM : 0 < M) (hN₂ : 0 < N₂) (hd0 : 0 < d₀)
    (hU : U = d₀ * Y * M) (hV : V = N₂)
    (hZ_band : Real.exp (2 * L ^ (0.002 : ℝ)) < Z) (hZ_5Y : 5 * Y < Z)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hD_sq : Squarefree (D * a * b))
    (hD_sub : (D * a * b).primeFactors ⊆ omega27BandUnion N L)
    (_ha : a ∈ omega27MarkSet N L) (hb : b ∈ omega27MarkSet N L) (hab : Nat.Coprime a b)
    (hd_range : d₀ ≤ (D : ℝ) ∧ (D : ℝ) < 2 * d₀)
    (ha_range : Y < (a : ℝ) ∧ (a : ℝ) < 4 * Y) (hb_range : Y < (b : ℝ) ∧ (b : ℝ) < 4 * Y)
    (hm : M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ IsZRough Z m ∧ Nat.Coprime m N)
    (hn : N₂ < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N₂ ∧ IsZRough Z n ∧ Nat.Coprime n N)
    (hr : M < (r : ℝ) ∧ (r : ℝ) ≤ 2 * M ∧ IsZRough Z r ∧ Nat.Coprime r N)
    (hs : N₂ < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N₂ ∧ IsZRough Z s ∧ Nat.Coprime s N)
    (hN_dvd : (N : ℤ) ∣ ((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)))
    (hpsi1 : concretePsi1 (((((b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) : ℤ) : ℝ) / Y) ≠ 0) :
    Nat.Coprime (D * b * m) s ∧ Nat.Coprime (D * a * r) n ∧
    Nat.Coprime (D * b * m) N ∧ Nat.Coprime (D * a * r) N ∧
    U ≤ ((D * b * m : ℕ) : ℝ) ∧ ((D * b * m : ℕ) : ℝ) ≤ 16 * U ∧
    V ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * V ∧
    U ≤ ((D * a * r : ℕ) : ℝ) ∧ ((D * a * r : ℕ) : ℝ) ≤ 16 * U ∧
    V ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * V := by
  set t : ℤ := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
  set t' : ℤ := t / (N : ℤ)
  have ht_eq : t = (N : ℤ) * t' := (Int.mul_ediv_cancel' hN_dvd).symm
  -- First: `t' ≠ 0` (since `b m n = a r s` with `a, b` `Z`-smooth and `m, n, r, s` `Z`-rough forces `b ∣ a`, impossible!).
  have ht'_ne0 : t' ≠ 0 := by
    intro h0
    have hteq : b * m * n = a * r * s := by
      have : t = 0 := by rw [ht_eq, h0, mul_zero]
      dsimp only [t] at this
      exact_mod_cast (by push_cast; linarith : ((b * m * n : ℕ) : ℤ) = ((a * r * s : ℕ) : ℤ))
    have hb2 : 2 ≤ b := (mem_omega27MarkSet_props hL hP_disj hb).2.2.1
    set p := Nat.minFac b
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpb : p ∣ b := Nat.minFac_dvd b
    have hp_le : (p : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ)) :=
      ((mem_omega27MarkSet_props hL hP_disj hb).2.2.2.2.2 p hp hpb).2
    have hp_ars : p ∣ a * r * s := by rw [← hteq]; exact hpb.trans ((dvd_mul_right b m).trans (dvd_mul_right _ n))
    have hp_ndvd_r : ¬ (p ∣ r) := fun h => by linarith [hr.2.2.1 p hp h, hZ_band]
    have hp_ndvd_s : ¬ (p ∣ s) := fun h => by linarith [hs.2.2.1 p hp h, hZ_band]
    have hp_a : p ∣ a := by
      rcases hp.dvd_mul.mp hp_ars with har | hps
      · rcases hp.dvd_mul.mp har with hpa | hpr
        · exact hpa
        · exact absurd hpr hp_ndvd_r
      · exact absurd hps hp_ndvd_s
    exact (hp.coprime_iff_not_dvd.mp (hab.coprime_dvd_left hp_a)) hpb
  -- Second: `|t'| ≤ 5 * Y`.
  have ht'_abs : |(t' : ℝ)| ≤ 5 * Y := by
    have hle5 : |(t' : ℝ) / Y| ≤ 5 := by
      by_contra hgt; push Not at hgt
      exact hpsi1 (concretePsi1_eq_zero hgt)
    rw [abs_div, abs_of_pos hY, div_le_iff₀ hY] at hle5
    exact hle5
  -- Third: primitivity `(D b m, s) = 1` and `(D a r, n) = 1`.
  have hprim_P : Nat.Coprime (D * b * m) s := by
    by_contra hnc
    have hgt : 1 < Nat.gcd (D * b * m) s := by
      have hpos : 0 < Nat.gcd (D * b * m) s :=
        Nat.gcd_pos_of_pos_right _ (by
          have : (0 : ℝ) < (s : ℝ) := lt_trans hN₂ hs.1; exact_mod_cast this)
      have hne1 : Nat.gcd (D * b * m) s ≠ 1 := hnc
      omega
    set p := Nat.minFac (Nat.gcd (D * b * m) s)
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dbm : p ∣ D * b * m := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hp_s : p ∣ s := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hp_gtZ : Z < (p : ℝ) := hs.2.2.1 p hp hp_s
    have hp_ndvd_Db : ¬ (p ∣ D * b) := by
      intro hd
      have hp_mem : p ∈ (D * a * b).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hd.trans ⟨a, by ring⟩, hD_sq.ne_zero⟩
      have hpr := (mem_omega27BandUnion_props hL (hD_sub hp_mem)).2.2.2
      linarith
    have hp_m : p ∣ m := (hp.dvd_mul.mp hp_dbm).resolve_left hp_ndvd_Db
    have hp_t : (p : ℤ) ∣ t := by
      dsimp only [t]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_m) _) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_s) _)
    have hp_copN : Nat.Coprime p N := hm.2.2.2.coprime_dvd_left hp_m
    have hp_t' : (p : ℤ) ∣ t' := by
      rw [ht_eq] at hp_t
      have hcop_z : IsCoprime (p : ℤ) (N : ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; exact hp_copN
      exact hcop_z.dvd_of_dvd_mul_left hp_t
    have hp_le_t' : (p : ℝ) ≤ |(t' : ℝ)| := by
      have h1 : p ≤ t'.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ht'_ne0) (Int.natCast_dvd.mp hp_t')
      have h1' : (p : ℤ) ≤ |t'| := by cases abs_cases t' with | inl h => rw [h.1]; omega | inr h => rw [h.1]; omega
      have h2 : (p : ℝ) ≤ ((|t'| : ℤ) : ℝ) := by exact_mod_cast h1'
      rwa [Int.cast_abs] at h2
    linarith
  have hprim_Q : Nat.Coprime (D * a * r) n := by
    by_contra hnc
    have hgt : 1 < Nat.gcd (D * a * r) n := by
      have hpos : 0 < Nat.gcd (D * a * r) n :=
        Nat.gcd_pos_of_pos_right _ (by
          have : (0 : ℝ) < (n : ℝ) := lt_trans hN₂ hn.1; exact_mod_cast this)
      have hne1 : Nat.gcd (D * a * r) n ≠ 1 := hnc
      omega
    set p := Nat.minFac (Nat.gcd (D * a * r) n)
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dar : p ∣ D * a * r := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hp_n : p ∣ n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hp_gtZ : Z < (p : ℝ) := hn.2.2.1 p hp hp_n
    have hp_ndvd_Da : ¬ (p ∣ D * a) := by
      intro hd
      have hp_mem : p ∈ (D * a * b).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hd.trans (dvd_mul_right _ b), hD_sq.ne_zero⟩
      have hpr := (mem_omega27BandUnion_props hL (hD_sub hp_mem)).2.2.2
      linarith
    have hp_r : p ∣ r := (hp.dvd_mul.mp hp_dar).resolve_left hp_ndvd_Da
    have hp_t : (p : ℤ) ∣ t := by
      dsimp only [t]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_n) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_r) _) _)
    have hp_copN : Nat.Coprime p N := hr.2.2.2.coprime_dvd_left hp_r
    have hp_t' : (p : ℤ) ∣ t' := by
      rw [ht_eq] at hp_t
      have hcop_z : IsCoprime (p : ℤ) (N : ℤ) := by rw [Int.isCoprime_iff_gcd_eq_one]; exact hp_copN
      exact hcop_z.dvd_of_dvd_mul_left hp_t
    have hp_le_t' : (p : ℝ) ≤ |(t' : ℝ)| := by
      have h1 : p ≤ t'.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ht'_ne0) (Int.natCast_dvd.mp hp_t')
      have h1' : (p : ℤ) ≤ |t'| := by cases abs_cases t' with | inl h => rw [h.1]; omega | inr h => rw [h.1]; omega
      have h2 : (p : ℝ) ≤ ((|t'| : ℤ) : ℝ) := by exact_mod_cast h1'
      rwa [Int.cast_abs] at h2
    linarith
  -- Coprimality to `N` and box bounds!
  have hDab_copN : Nat.Coprime (D * a * b) N := by
    rw [← Nat.prod_primeFactors_of_squarefree hD_sq]
    exact Nat.Coprime.prod_left (fun p hp => (mem_omega27BandUnion_props hL (hD_sub hp)).2.1)
  have hDbm_copN : Nat.Coprime (D * b * m) N :=
    (hDab_copN.coprime_dvd_left ⟨a, by ring⟩).mul_left hm.2.2.2
  have hDar_copN : Nat.Coprime (D * a * r) N :=
    (hDab_copN.coprime_dvd_left (dvd_mul_right (D * a) b)).mul_left hr.2.2.2
  refine ⟨hprim_P, hprim_Q, hDbm_copN, hDar_copN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU]; push_cast
    have h1 := mul_le_mul hd_range.1 (le_of_lt hb_range.1) (le_of_lt hY) (by positivity)
    exact (mul_le_mul h1 (le_of_lt hm.1) (le_of_lt hM) (by positivity))
  · rw [hU]; push_cast
    have h1 := mul_le_mul (le_of_lt hd_range.2) (le_of_lt hb_range.2) (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hm.2.1 (Nat.cast_nonneg _) (by positivity)
    linarith
  · rw [hV]; exact le_of_lt hs.1
  · rw [hV]; exact hs.2.1
  · rw [hU]; push_cast
    have h1 := mul_le_mul hd_range.1 (le_of_lt ha_range.1) (le_of_lt hY) (by positivity)
    exact (mul_le_mul h1 (le_of_lt hr.1) (le_of_lt hM) (by positivity))
  · rw [hU]; push_cast
    have h1 := mul_le_mul (le_of_lt hd_range.2) (le_of_lt ha_range.2) (Nat.cast_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hr.2.1 (Nat.cast_nonneg _) (by positivity)
    linarith
  · rw [hV]; exact le_of_lt hn.1
  · rw [hV]; exact hn.2.1

/-! ### Concrete Physical Block State Space `PhysState` and Operators `T_op, S_op, P_op` -/

/-- Canonical integer lift `λ̃ ∈ {0, ..., N - 1}` of `l : (ZMod N)ˣ`. -/
def lamOf {N : ℕ} (l : (ZMod N)ˣ) : ℤ :=
  ((l : ZMod N).val : ℤ)

lemma lamOf_cast {N : ℕ} [NeZero N] (l : (ZMod N)ˣ) :
    ((lamOf l : ℤ) : ZMod N) = (l : ZMod N) := by
  unfold lamOf; simp

lemma dvd_sub_lamOf_iff {N : ℕ} [NeZero N] (l : (ZMod N)ˣ) (u v : ℕ) :
    (N : ℤ) ∣ ((v : ℤ) - lamOf l * (u : ℤ)) ↔
      ((v : ℤ) : ZMod N) = (l : ZMod N) * ((u : ℤ) : ZMod N) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [lamOf_cast, sub_eq_zero]

open Classical in
/-- Enlarged physical projective block `Ĉ_λ ⊆ [U, 16 U] × [V, 2 V]` (`paper/main.tex` line 519). -/
def physEnlargedBlock (N : ℕ) [NeZero N] (U V : ℝ) (l : (ZMod N)ˣ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (Nat.floor (16 * U)) ×ˢ Finset.Icc 1 (Nat.floor (2 * V))).filter fun P =>
    U ≤ (P.1 : ℝ) ∧ (P.1 : ℝ) ≤ 16 * U ∧ V ≤ (P.2 : ℝ) ∧ (P.2 : ℝ) ≤ 2 * V ∧
    InEnlargedBlock N (lamOf l) ((P.1 : ℤ), (P.2 : ℤ))

/-- Marked physical block state space `Ŝ_λ` (`paper/main.tex` line 521):
pairs `(P, p)` with `P ∈ Ĉ_λ` and ordered `(J+1)`-tuples `p : ConcreteRootList N L J`
of distinct band primes dividing `P.1`. -/
def PhysState (N : ℕ) [NeZero N] (U V L : ℝ) (l : (ZMod N)ˣ) : Type :=
  { s : (ℕ × ℕ) × ConcreteRootList N L (concreteJ L) //
      s.1 ∈ physEnlargedBlock N U V l ∧ ∀ i : Fin 26, ∀ j : Fin (concreteJ L + 1), s.2.1 i j ∣ s.1.1 }

instance physStateDecidableEq (N : ℕ) [NeZero N] (U V L : ℝ) (l : (ZMod N)ˣ) :
    DecidableEq (PhysState N U V L l) := by
  classical exact inferInstance

noncomputable instance physStateFintype (N : ℕ) [NeZero N] (U V L : ℝ) (l : (ZMod N)ˣ) :
    Fintype (PhysState N U V L l) := by
  classical
  let big : Finset ((ℕ × ℕ) × ConcreteRootList N L (concreteJ L)) :=
    physEnlargedBlock N U V l ×ˢ Finset.univ
  exact
    { elems := Finset.subtype
        (fun s : (ℕ × ℕ) × ConcreteRootList N L (concreteJ L) =>
          s.1 ∈ physEnlargedBlock N U V l ∧ ∀ i : Fin 26, ∀ j : Fin (concreteJ L + 1), s.2.1 i j ∣ s.1.1) big
      complete := fun x => by
        have hx : x.1 ∈ big := Finset.mem_product.mpr ⟨x.2.1, Finset.mem_univ _⟩
        exact Finset.mem_subtype.mpr hx }

/-- Unordered set of all `26 * (J + 1)` primes in a `ConcreteRootList`. -/
def rootListPrimes {N J : ℕ} {L : ℝ} (p : ConcreteRootList N L J) : Finset ℕ :=
  Finset.univ.biUnion (fun i : Fin 26 => Finset.univ.image (fun j : Fin (J + 1) => p.1 i j))

/-- Shared `D` product of the first `J` entries of a `ConcreteRootList`. -/
def rootListD {N J : ℕ} {L : ℝ} (p : ConcreteRootList N L J) : ℕ :=
  ∏ i : Fin 26, ∏ j : Fin J, p.1 i ⟨j.1, by omega⟩

/-- Departing/entering last-entry product `∏_i p_{i, J}` of a `ConcreteRootList`. -/
def rootListLast {N J : ℕ} {L : ℝ} (p : ConcreteRootList N L J) : ℕ :=
  ∏ i : Fin 26, p.1 i ⟨J, by omega⟩

/-- Physical edge compatibility between two root lists: same first `J` primes per band,
and distinct `(J+1)`-st prime in every band. -/
def physEdgeCompat {N J : ℕ} {L : ℝ} (p q : ConcreteRootList N L J) : Prop :=
  ∀ i : Fin 26,
    (∀ j : Fin J, p.1 i ⟨j.1, by omega⟩ = q.1 i ⟨j.1, by omega⟩) ∧
    q.1 i ⟨J, by omega⟩ ≠ p.1 i ⟨J, by omega⟩

/-- Canonical `c' ∈ [0, u)` for an enlarged-block vertex `Q = (u, v) ∈ Ĉ_λ`, satisfying
`w * c' ≡ -1 (mod u)` where `w = (v - lamOf l * u) / N`. -/
private lemma isUnit_zmod_of_int_gcd_eq_one {u : ℕ} {w : ℤ} (h : Int.gcd (u : ℤ) w = 1) :
    IsUnit (w : ZMod u) := by
  have hbez := Int.gcd_eq_gcd_ab (u : ℤ) w
  rw [h] at hbez
  refine isUnit_iff_exists_inv.mpr ⟨(Int.gcdB (u : ℤ) w : ZMod u), ?_⟩
  have h0 := congrArg (fun z : ℤ => (z : ZMod u)) hbez
  push_cast at h0
  simp only [ZMod.natCast_self, zero_mul, zero_add] at h0
  exact h0.symm

def physC {N : ℕ} [NeZero N] (l : (ZMod N)ˣ) {P : ℕ × ℕ} (_hP1 : 1 ≤ P.1)
    (henl : InEnlargedBlock N (lamOf l) ((P.1 : ℤ), (P.2 : ℤ))) : ℤ :=
  let w : ℤ := ((P.2 : ℤ) - lamOf l * (P.1 : ℤ)) / (N : ℤ)
  have hw_cop : IsUnit (w : ZMod P.1) := isUnit_zmod_of_int_gcd_eq_one henl.2
  (((((-1 : ℤ) : ZMod P.1) * ((hw_cop.unit⁻¹ : (ZMod P.1)ˣ) : ZMod P.1)).val : ℕ) : ℤ)

/-- Specification of `physC`: `0 ≤ physC < u`, `w * physC ≡ -1 (mod u)`, and uniqueness for any
`SL₂(ℤ)` completion `u * d - w * c = 1`! -/
lemma physC_spec {N : ℕ} [NeZero N] (l : (ZMod N)ˣ) {P : ℕ × ℕ} (hP1 : 1 ≤ P.1)
    (henl : InEnlargedBlock N (lamOf l) ((P.1 : ℤ), (P.2 : ℤ))) :
    let w : ℤ := ((P.2 : ℤ) - lamOf l * (P.1 : ℤ)) / (N : ℤ)
    let c := physC l hP1 henl
    0 ≤ c ∧ c < (P.1 : ℤ) ∧ (P.1 : ℤ) ∣ (w * c + 1) ∧
    (∀ c_raw d_raw : ℤ, (P.1 : ℤ) * d_raw - w * c_raw = 1 →
      Int.fract ((c_raw : ℝ) / (P.1 : ℝ)) = (c : ℝ) / (P.1 : ℝ)) := by
  letI : NeZero P.1 := ⟨by omega⟩
  intro w c
  have hw_cop : IsUnit (w : ZMod P.1) := isUnit_zmod_of_int_gcd_eq_one henl.2
  have hc_val : c = (((((-1 : ℤ) : ZMod P.1) * ((hw_cop.unit⁻¹ : (ZMod P.1)ˣ) : ZMod P.1)).val : ℕ) : ℤ) := rfl
  have hc_nn : 0 ≤ c := by rw [hc_val]; exact Int.natCast_nonneg _
  have hc_lt : c < (P.1 : ℤ) := by rw [hc_val]; exact_mod_cast ZMod.val_lt _
  have hc_mod : (c : ZMod P.1) = ((-1 : ℤ) : ZMod P.1) * ((hw_cop.unit⁻¹ : (ZMod P.1)ˣ) : ZMod P.1) := by
    rw [hc_val]; simp
  have hwc_mod : (w : ZMod P.1) * (c : ZMod P.1) = -1 := by
    rw [hc_mod]
    calc
      (w : ZMod P.1) * (((-1 : ℤ) : ZMod P.1) * ((hw_cop.unit⁻¹ : (ZMod P.1)ˣ) : ZMod P.1))
          = ((-1 : ℤ) : ZMod P.1) * ((w : ZMod P.1) * ((hw_cop.unit⁻¹ : (ZMod P.1)ˣ) : ZMod P.1)) := by ring
      _ = ((-1 : ℤ) : ZMod P.1) * 1 := by rw [hw_cop.mul_val_inv]
      _ = -1 := by simp
  have hdvd : (P.1 : ℤ) ∣ (w * c + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hwc_mod]; ring
  refine ⟨hc_nn, hc_lt, hdvd, ?_⟩
  intro c_raw d_raw hdet
  have hraw_mod : (w : ZMod P.1) * (c_raw : ZMod P.1) = -1 := by
    have h0 := congrArg (fun z : ℤ => (z : ZMod P.1)) hdet
    push_cast at h0
    simp only [ZMod.natCast_self, zero_mul, zero_sub] at h0
    linear_combination -h0
  have heq_mod : (c_raw : ZMod P.1) = (c : ZMod P.1) := by
    have hmul : (w : ZMod P.1) * (c_raw : ZMod P.1) = (w : ZMod P.1) * (c : ZMod P.1) :=
      hraw_mod.trans hwc_mod.symm
    have h1 := congrArg (fun x : ZMod P.1 => ((hw_cop.unit⁻¹ : (ZMod P.1)ˣ) : ZMod P.1) * x) hmul
    dsimp only at h1
    rw [← mul_assoc, ← mul_assoc, hw_cop.val_inv_mul, one_mul, one_mul] at h1
    exact h1
  have hsub_dvd : (P.1 : ℤ) ∣ (c_raw - c) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr heq_mod
  rcases hsub_dvd with ⟨q, hq⟩
  have hP1_pos : (0 : ℝ) < (P.1 : ℝ) := by exact_mod_cast hP1
  have hrew : (c_raw : ℝ) / (P.1 : ℝ) = (q : ℝ) + (c : ℝ) / (P.1 : ℝ) := by
    have h1 : (c_raw : ℝ) = (q : ℝ) * (P.1 : ℝ) + (c : ℝ) := by
      exact_mod_cast (show c_raw = q * (P.1 : ℤ) + c by linarith [hq])
    rw [h1, add_div, mul_div_cancel_right₀ _ (ne_of_gt hP1_pos)]
  rw [hrew, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨div_nonneg (by exact_mod_cast hc_nn) (le_of_lt hP1_pos),
    (div_lt_one hP1_pos).mpr (by exact_mod_cast hc_lt)⟩

/-- At any physical block vertex `P = (u, v) ∈ Ω ∩ C_λ`, `physC l` equals `detH_c N` identically! -/
lemma physC_eq_detH_c {N : ℕ} [NeZero N] (l : (ZMod N)ˣ) {P : ℕ × ℕ} (hP1 : 1 ≤ P.1)
    (hcop : Nat.Coprime P.1 P.2)
    (henl : InEnlargedBlock N (lamOf l) ((P.1 : ℤ), (P.2 : ℤ))) :
    physC l hP1 henl = detH_c (N : ℤ) hP1 hcop := by
  have hsp := physC_spec l hP1 henl
  dsimp only at hsp
  set w : ℤ := ((P.2 : ℤ) - lamOf l * (P.1 : ℤ)) / (N : ℤ)
  have hw_eq : (P.2 : ℤ) - lamOf l * (P.1 : ℤ) = (N : ℤ) * w := (Int.mul_ediv_cancel' henl.1).symm
  have hdet_dvd : (P.1 : ℤ) ∣ ((P.2 : ℤ) * physC l hP1 henl + (N : ℤ)) := by
    rcases hsp.2.2.1 with ⟨k, hk⟩
    refine ⟨lamOf l * physC l hP1 henl + (N : ℤ) * k, ?_⟩
    have hv : (P.2 : ℤ) = lamOf l * (P.1 : ℤ) + (N : ℤ) * w := by omega
    rw [hv]; linear_combination (N : ℤ) * hk
  rcases hdet_dvd with ⟨d, hd⟩
  have hdet_eq : (P.1 : ℤ) * d - physC l hP1 henl * (P.2 : ℤ) = (N : ℤ) := by linarith
  exact (detHCompletion_unique (N : ℤ) hP1 hcop hsp.1 hsp.2.1 hdet_eq).1

/-- Physical good-state coordinate `r_{T_λ^+ P} = physC / P.1 ∈ [0, 1)`. -/
def physR {N : ℕ} [NeZero N] (l : (ZMod N)ˣ) {P : ℕ × ℕ} (hP1 : 1 ≤ P.1)
    (henl : InEnlargedBlock N (lamOf l) ((P.1 : ℤ), (P.2 : ℤ))) : ℝ :=
  (physC l hP1 henl : ℝ) / (P.1 : ℝ)

/-- Bandwise permutation averaging matrix `S` on `PhysState N U V L l` (`paper/main.tex` line 533). -/
def physS_mat (N : ℕ) [NeZero N] (U V L : ℝ) (l : (ZMod N)ˣ) :
    Matrix (PhysState N U V L l) (PhysState N U V L l) ℂ :=
  fun s t =>
    if s.1.1 = t.1.1 ∧ rootListPrimes s.1.2 = rootListPrimes t.1.2 then
      ((((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ : ℝ)) : ℂ)
    else 0

/-- Good-state diagonal projection matrix `Π_N` on `PhysState N U V L l` (`paper/main.tex` line 533). -/
def physPi_mat (N : ℕ) [NeZero N] (U V Y L : ℝ)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y)
    (l : (ZMod N)ˣ) :
    Matrix (PhysState N U V L l) (PhysState N U V L l) ℂ := by
  classical
  exact fun s t =>
    if s = t ∧
      physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
        (Finset.mem_filter.mp s.2.1).2.2.2.2.2 ∉
        (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes s.1.2)).badSet
    then 1 else 0

/-- Raw physical block operator matrix `T̂_{C_λ, N}` on `PhysState N U V L l`
(`paper/main.tex` eq. `(eq:T-def)`–`(eq:KN-def)`, lines 524–532). -/
def physT_mat (N : ℕ) [NeZero N] (U V d₀ Y L : ℝ) (l : (ZMod N)ˣ) :
    Matrix (PhysState N U V L l) (PhysState N U V L l) ℂ := by
  classical
  exact fun s t =>
    let P := s.1.1
    let Q := t.1.1
    let p := s.1.2
    let q := t.1.2
    let Dval := rootListD p
    let bval := rootListLast p
    let aval := rootListLast q
    let detv := det2 (P.1, P.2) (Q.1, Q.2)
    let t' := (detv / (N : ℤ)) / (Dval : ℤ)
    if physEdgeCompat p q ∧ ((N : ℤ) * (Dval : ℤ)) ∣ detv ∧ d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * d₀ then
      (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (Dval : ℝ)) *
        concretePsi0 ((aval : ℝ) / Y) * concretePsi0 ((bval : ℝ) / Y) *
        concretePsi1 ((t' : ℝ) / Y) * concreteKarc L Y (t' - (bval : ℤ) + (aval : ℤ)) *
        ((1 / 2 : ℝ) ^ ((((bandCount N L P.1 : ℝ) + (bandCount N L Q.1 : ℝ) -
          2 * (26 : ℝ) * ((concreteJ L + 1 : ℕ) : ℝ)) / 2))) : ℝ) : ℂ)
    else 0

/-- Linear operators `T_op`, `S_op`, `P_op` on `EuclideanSpace ℂ (PhysState N U V L l)`. -/
def physT_op (N : ℕ) [NeZero N] (U V d₀ Y L : ℝ) (l : (ZMod N)ˣ) :
    EuclideanSpace ℂ (PhysState N U V L l) →ₗ[ℂ] EuclideanSpace ℂ (PhysState N U V L l) :=
  (physT_mat N U V d₀ Y L l).toEuclideanLin

def physS_op (N : ℕ) [NeZero N] (U V L : ℝ) (l : (ZMod N)ˣ) :
    EuclideanSpace ℂ (PhysState N U V L l) →ₗ[ℂ] EuclideanSpace ℂ (PhysState N U V L l) :=
  (physS_mat N U V L l).toEuclideanLin

def physPi_op (N : ℕ) [NeZero N] (U V Y L : ℝ)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y)
    (l : (ZMod N)ˣ) :
    EuclideanSpace ℂ (PhysState N U V L l) →ₗ[ℂ] EuclideanSpace ℂ (PhysState N U V L l) :=
  (physPi_mat N U V Y L hP_disj hV_pos hY l).toEuclideanLin

/-- Physical root-fiber indicator vector `u_P` on `PhysState N U V L l`. -/
def physU (N : ℕ) [NeZero N] (U V L : ℝ) (l : (ZMod N)ˣ) (P : ℕ × ℕ) :
    EuclideanSpace ℂ (PhysState N U V L l) :=
  WithLp.equiv 2 (PhysState N U V L l → ℂ) |>.symm (fun s => if s.1.1 = P then (1 : ℂ) else 0)

open Classical in
/-- Endpoint vertex block `V_blk(k, λ) ⊆ Ω_k ∩ C_λ` (`paper/main.tex` eq. `(eq:f-def)`, line 493). -/
def physVblk (N : ℕ) [NeZero N] (U V M N₂ L Z : ℝ) (l : (ZMod N)ˣ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (Nat.floor (16 * U)) ×ˢ Finset.Icc 1 (Nat.floor (2 * V))).filter fun P =>
    U ≤ (P.1 : ℝ) ∧ (P.1 : ℝ) ≤ 16 * U ∧ V ≤ (P.2 : ℝ) ∧ (P.2 : ℝ) ≤ 2 * V ∧
    Nat.Coprime P.1 P.2 ∧ Nat.Coprime P.1 N ∧ Nat.Coprime P.2 N ∧
    ((P.2 : ℤ) : ZMod N) = (l : ZMod N) * ((P.1 : ℤ) : ZMod N) ∧
    (∀ i : Fin 26, bandCountIn N L i P.1 = concreteJ L + 1) ∧
    (∀ p ∈ omega27BandUnion N L, ¬ (p ^ 2 ∣ P.1)) ∧
    M < ((P.1 / bandPart N L P.1 : ℕ) : ℝ) ∧ ((P.1 / bandPart N L P.1 : ℕ) : ℝ) ≤ 2 * M ∧
    IsZRough Z (P.1 / bandPart N L P.1) ∧ Nat.Coprime (P.1 / bandPart N L P.1) N ∧
    N₂ < (P.2 : ℝ) ∧ (P.2 : ℝ) ≤ 2 * N₂ ∧ IsZRough Z P.2

/-- Endpoint coefficient `coeff(P) = conj(α_{P₁ / G(P₁)}) * β_{P₂}` (chosen so that in Lean's
linear-in-second inner product `⟪f, T f⟫_ℂ`, `star(coeff P) * coeff Q = α_m conj(α_r) β_n conj(β_s)`!). -/
def physCoeff (N : ℕ) (L : ℝ) (α β : ℕ → ℂ) (P : ℕ × ℕ) : ℂ :=
  star (α (P.1 / bandPart N L P.1)) * β P.2

/-- Pointwise evaluation of any linear combination `∑ P ∈ S, c P • physU P`. -/
private lemma physF_apply {N : ℕ} [NeZero N] {U V L : ℝ} {l : (ZMod N)ˣ}
    (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (s : PhysState N U V L l) :
    (∑ P ∈ S, c P • physU N U V L l P).ofLp s = if s.1.1 ∈ S then c s.1.1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P S hPS ih =>
    rw [Finset.sum_insert hPS]
    change (c P • physU N U V L l P).ofLp s + (∑ Q ∈ S, c Q • physU N U V L l Q).ofLp s = _
    rw [ih]
    change c P * (if s.1.1 = P then (1 : ℂ) else 0) + (if s.1.1 ∈ S then c s.1.1 else 0) = _
    by_cases h1 : s.1.1 = P
    · subst h1; simp [hPS]
    · simp [h1]

/-- Self-adjointness of `physS_op`, self-adjointness of `physPi_op`, and `S`-invariance of `physF`! -/
lemma physS_physPi_selfAdjoint_and_inv {N : ℕ} [NeZero N] (U V Y L : ℝ)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y)
    (l : (ZMod N)ˣ) :
    LinearMap.adjoint (physS_op N U V L l) = physS_op N U V L l ∧
    LinearMap.adjoint (physPi_op N U V Y L hP_disj hV_pos hY l) = physPi_op N U V Y L hP_disj hV_pos hY l ∧
    (∀ (V_set : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ),
      physS_op N U V L l (∑ P ∈ V_set, c P • physU N U V L l P) =
        ∑ P ∈ V_set, c P • physU N U V L l P) := by
  classical
  have hS_adj : LinearMap.adjoint (physS_op N U V L l) = physS_op N U V L l := by
    unfold physS_op
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
    ext s t
    simp only [Matrix.conjTranspose_apply, physS_mat]
    by_cases h : s.1.1 = t.1.1 ∧ rootListPrimes s.1.2 = rootListPrimes t.1.2
    · have h' : t.1.1 = s.1.1 ∧ rootListPrimes t.1.2 = rootListPrimes s.1.2 := ⟨h.1.symm, h.2.symm⟩
      rw [if_pos h', if_pos h, RCLike.star_def, Complex.conj_ofReal]
    · have h' : ¬ (t.1.1 = s.1.1 ∧ rootListPrimes t.1.2 = rootListPrimes s.1.2) :=
        fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
      rw [if_neg h', if_neg h, star_zero]
  have hPi_adj : LinearMap.adjoint (physPi_op N U V Y L hP_disj hV_pos hY l) =
      physPi_op N U V Y L hP_disj hV_pos hY l := by
    unfold physPi_op
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    congr 1
    ext s t
    simp only [Matrix.conjTranspose_apply, physPi_mat]
    by_cases hst : s = t
    · subst hst; split_ifs <;> simp
    · rw [if_neg (fun h => hst h.1.symm), if_neg (fun h => hst h.1), star_zero]
  have hS_u : ∀ P : ℕ × ℕ, physS_op N U V L l (physU N U V L l P) = physU N U V L l P := by
    intro P
    ext s
    change (physS_mat N U V L l *ᵥ fun t => if t.1.1 = P then (1 : ℂ) else 0) s =
      if s.1.1 = P then 1 else 0
    rw [Matrix.mulVec, dotProduct]
    by_cases hsP : s.1.1 = P
    · rw [if_pos hsP]
      -- Count permutations of `s.1.2`: all have `rootListPrimes = rootListPrimes s.1.2` and divide `s.1.1`!
      let orb := (Finset.univ : Finset (PhysState N U V L l)).filter
        (fun t => t.1.1 = s.1.1 ∧ rootListPrimes t.1.2 = rootListPrimes s.1.2)
      have horb_card : orb.card = ((concreteJ L + 1).factorial) ^ 26 := by
        let act : (Fin 26 → Equiv.Perm (Fin (concreteJ L + 1))) → PhysState N U V L l := fun σp =>
          ⟨(s.1.1, ⟨fun i j => s.1.2.1 i (σp i j), fun i =>
            ⟨fun j => (s.1.2.2 i).1 (σp i j), (s.1.2.2 i).2.comp (σp i).injective⟩⟩),
            ⟨s.2.1, fun i j => s.2.2 i (σp i j)⟩⟩
        have hact_inj : Function.Injective act := by
          intro σ₁ σ₂ heq
          funext i; refine Equiv.ext (fun j => ?_)
          have h1 : s.1.2.1 i (σ₁ i j) = s.1.2.1 i (σ₂ i j) := by
            have := congrArg (fun x : PhysState N U V L l => x.1.2.1 i j) heq
            exact this
          exact (s.1.2.2 i).2 h1
        have horb_eq : orb = Finset.univ.image act := by
          ext t
          simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨ht1, hpr⟩
            have hband : ∀ i : Fin 26, ∀ j : Fin (concreteJ L + 1),
                ∃ j' : Fin (concreteJ L + 1), s.1.2.1 i j' = t.1.2.1 i j := by
              intro i j
              have hmem : t.1.2.1 i j ∈ rootListPrimes s.1.2 := by
                rw [← hpr]
                exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
              rcases Finset.mem_biUnion.mp hmem with ⟨i', _, hmem'⟩
              rcases Finset.mem_image.mp hmem' with ⟨j', _, hj'⟩
              have hii' : i' = i := by
                by_contra hne
                exact Finset.disjoint_left.mp (hP_disj hne) ((s.1.2.2 i').1 j') (hj'.symm ▸ (t.1.2.2 i).1 j)
              subst hii'; exact ⟨j', hj'⟩
            let f : Fin 26 → Fin (concreteJ L + 1) → Fin (concreteJ L + 1) := fun i j => Classical.choose (hband i j)
            have hf_spec : ∀ i j, s.1.2.1 i (f i j) = t.1.2.1 i j := fun i j => Classical.choose_spec (hband i j)
            have hf_inj : ∀ i, Function.Injective (f i) := fun i j₁ j₂ h12 =>
              (t.1.2.2 i).2 (by rw [← hf_spec i j₁, ← hf_spec i j₂, h12])
            let σp : Fin 26 → Equiv.Perm (Fin (concreteJ L + 1)) :=
              fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (hf_inj i))
            refine ⟨σp, Subtype.ext (Prod.ext ht1.symm (Subtype.ext ?_))⟩
            funext i j; exact hf_spec i j
          · rintro ⟨σp, rfl⟩
            refine ⟨rfl, ?_⟩
            ext q
            simp only [act, rootListPrimes, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨i, j, h⟩; exact ⟨i, σp i j, h⟩
            · rintro ⟨i, j, h⟩; exact ⟨i, (σp i).symm j, by simpa using h⟩
        rw [horb_eq, Finset.card_image_of_injective _ hact_inj, Finset.card_univ,
          Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
      calc
        ∑ t : PhysState N U V L l, physS_mat N U V L l s t * (if t.1.1 = P then (1 : ℂ) else 0)
            = ∑ t ∈ orb, (((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ : ℝ) : ℂ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun t _ => ?_)
              unfold physS_mat
              by_cases h : t.1.1 = s.1.1 ∧ rootListPrimes t.1.2 = rootListPrimes s.1.2
              · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩, if_pos (h.1.trans hsP), mul_one]
              · rw [if_neg h, if_neg (fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩), zero_mul]
        _ = ((orb.card : ℕ) : ℂ) * (((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ : ℝ) : ℂ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
              rw [horb_card]
              have hne : (((concreteJ L + 1).factorial : ℂ) ^ 26) ≠ 0 :=
                pow_ne_zero 26 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
              push_cast; exact mul_inv_cancel₀ hne
    · rw [if_neg hsP]
      refine Finset.sum_eq_zero (fun t _ => ?_)
      unfold physS_mat
      by_cases h : s.1.1 = t.1.1 ∧ rootListPrimes s.1.2 = rootListPrimes t.1.2
      · rw [if_pos h, if_neg (by rw [← h.1]; exact hsP), mul_zero]
      · rw [if_neg h, zero_mul]
  refine ⟨hS_adj, hPi_adj, fun V_set c => ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl (fun P _ => by rw [map_smul, hS_u P])

/-- Exact bijection between compatible pairs `(p, q)` of `ConcreteRootList N L J` and
`ConcreteEdgeList N L J`. -/
def edgeListOfPair {N J : ℕ} {L : ℝ} {p q : ConcreteRootList N L J}
    (hc : physEdgeCompat p q) : ConcreteEdgeList N L J :=
  ⟨fun i j => if h : j.1 < J + 1 then p.1 i ⟨j.1, h⟩ else q.1 i ⟨J, by omega⟩, fun i => by
    refine ⟨fun j => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact (p.2 i).1 _
      · exact (q.2 i).1 _
    · intro j₁ j₂ heq
      dsimp only at heq
      split_ifs at heq with h1 h2 h2
      · have hval := congrArg Fin.val ((p.2 i).2 heq)
        dsimp only at hval
        exact Fin.ext hval
      · exfalso
        by_cases hlt : j₁.1 < J
        · have hqeq : q.1 i ⟨j₁.1, by omega⟩ = q.1 i ⟨J, by omega⟩ :=
            ((hc i).1 ⟨j₁.1, hlt⟩).symm.trans heq
          have hval := congrArg Fin.val ((q.2 i).2 hqeq)
          dsimp only at hval
          omega
        · have hj1 : j₁.1 = J := by omega
          have hfin : (⟨j₁.1, h1⟩ : Fin (J + 1)) = ⟨J, by omega⟩ := Fin.ext hj1
          have heq' : p.1 i ⟨J, by omega⟩ = q.1 i ⟨J, by omega⟩ := by rwa [hfin] at heq
          exact (hc i).2 heq'.symm
      · exfalso
        by_cases hlt : j₂.1 < J
        · have hqeq : q.1 i ⟨J, by omega⟩ = q.1 i ⟨j₂.1, by omega⟩ :=
            heq.trans ((hc i).1 ⟨j₂.1, hlt⟩)
          have hval := congrArg Fin.val ((q.2 i).2 hqeq)
          dsimp only at hval
          omega
        · have hj2 : j₂.1 = J := by omega
          have hfin : (⟨j₂.1, h2⟩ : Fin (J + 1)) = ⟨J, by omega⟩ := Fin.ext hj2
          have heq' : q.1 i ⟨J, by omega⟩ = p.1 i ⟨J, by omega⟩ := by rwa [hfin] at heq
          exact (hc i).2 heq'
      · exact Fin.ext (by omega)⟩

/-- Left and right root lists extracted from a `ConcreteEdgeList N L J`. -/
def leftRootOfEdge {N J : ℕ} {L : ℝ} (ℓ : ConcreteEdgeList N L J) : ConcreteRootList N L J :=
  ⟨fun i j => ℓ.1 i ⟨j.1, by omega⟩, fun i =>
    ⟨fun j => (ℓ.2 i).1 _, fun j₁ j₂ h => Fin.ext (by
      have hval := congrArg Fin.val ((ℓ.2 i).2 h); dsimp only at hval; exact hval)⟩⟩

def rightRootOfEdge {N J : ℕ} {L : ℝ} (ℓ : ConcreteEdgeList N L J) : ConcreteRootList N L J :=
  ⟨fun i j => if h : j.1 < J then ℓ.1 i ⟨j.1, by omega⟩ else ℓ.1 i ⟨J + 1, by omega⟩, fun i => by
    refine ⟨fun j => by dsimp only; split_ifs <;> exact (ℓ.2 i).1 _, fun j₁ j₂ heq => ?_⟩
    dsimp only at heq
    split_ifs at heq with h1 h2
    · have hval := congrArg Fin.val ((ℓ.2 i).2 heq); dsimp only at hval; exact Fin.ext hval
    · exfalso; have hval := congrArg Fin.val ((ℓ.2 i).2 heq); dsimp only at hval; omega
    · exfalso; have hval := congrArg Fin.val ((ℓ.2 i).2 heq); dsimp only at hval; omega
    · exact Fin.ext (by omega)⟩

lemma physEdgeCompat_of_edge {N J : ℕ} {L : ℝ} (ℓ : ConcreteEdgeList N L J) :
    physEdgeCompat (leftRootOfEdge ℓ) (rightRootOfEdge ℓ) := by
  intro i
  refine ⟨fun j => ?_, ?_⟩
  · simp [leftRootOfEdge, rightRootOfEdge, j.2]
  · intro heq
    simp only [leftRootOfEdge, rightRootOfEdge, lt_irrefl, ↓reduceDIte] at heq
    have hval := congrArg Fin.val ((ℓ.2 i).2 heq)
    dsimp only at hval
    omega

/-- Product, squarefreeness, and coprimality properties of `edgeD ℓ * edgeA ℓ * edgeB ℓ`. -/
private lemma concreteEdgeList_prod_props {N J : ℕ} {L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (ℓ : ConcreteEdgeList N L J) :
    edgeD ℓ * edgeA ℓ * edgeB ℓ = ∏ i : Fin 26, ∏ j : Fin (J + 2), ℓ.1 i j ∧
    Squarefree (edgeD ℓ * edgeA ℓ * edgeB ℓ) ∧
    Nat.Coprime (edgeD ℓ * edgeA ℓ * edgeB ℓ) N := by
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
  exact ⟨heq, hsq, hcopN⟩

/-- Helper: for any `P ∈ physVblk` and root list `p` whose primes all divide `P.1`,
`bandPrimeFactors N L P.1 = rootListPrimes p`, `bandCount N L P.1 = 26 * (J + 1)`, and
`bandPart N L P.1 = rootListD p * rootListLast p`, so `P.1 = (rootListD p * rootListLast p) * (P.1 / bandPart N L P.1)`. -/
private lemma physVblk_rootList_eq {N : ℕ} [NeZero N] {U V M N₂ L Z : ℝ} {l : (ZMod N)ˣ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {P : ℕ × ℕ} (hP : P ∈ physVblk N U V M N₂ L Z l)
    {p : ConcreteRootList N L (concreteJ L)}
    (hdvd : ∀ i : Fin 26, ∀ j : Fin (concreteJ L + 1), p.1 i j ∣ P.1) :
    bandPrimeFactors N L P.1 = rootListPrimes p ∧
    bandCount N L P.1 = 26 * (concreteJ L + 1) ∧
    bandPart N L P.1 = rootListD p * rootListLast p ∧
    P.1 = (rootListD p * rootListLast p) * (P.1 / bandPart N L P.1) := by
  have hPf := Finset.mem_filter.mp hP
  have hP1_pos : 1 ≤ P.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hPf.1).1).1
  have hP1_ne : P.1 ≠ 0 := by omega
  have hcnt_in : ∀ i : Fin 26, bandCountIn N L i P.1 = concreteJ L + 1 := hPf.2.2.2.2.2.2.2.2.2.1
  -- Per-band equality: `P.1.primeFactors ∩ omega27Band N L i = univ.image (p.1 i)`.
  have hband_eq : ∀ i : Fin 26,
      P.1.primeFactors ∩ omega27Band N L i = Finset.univ.image (fun j : Fin (concreteJ L + 1) => p.1 i j) := by
    intro i
    have hsub : Finset.univ.image (fun j : Fin (concreteJ L + 1) => p.1 i j) ⊆
        P.1.primeFactors ∩ omega27Band N L i := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      exact Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨(mem_omega27Band_iff.mp ((p.2 i).1 j)).1, hdvd i j, hP1_ne⟩, (p.2 i).1 j⟩
    have hcard_eq : (Finset.univ.image (fun j : Fin (concreteJ L + 1) => p.1 i j)).card =
        (P.1.primeFactors ∩ omega27Band N L i).card := by
      rw [Finset.card_image_of_injective _ (p.2 i).2, Finset.card_univ, Fintype.card_fin]
      exact (hcnt_in i).symm
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)).symm
  have hpf_eq : bandPrimeFactors N L P.1 = rootListPrimes p := by
    unfold bandPrimeFactors omega27BandUnion rootListPrimes
    rw [Finset.inter_biUnion]
    exact Finset.biUnion_congr rfl (fun i _ => hband_eq i)
  have hcnt_eq : bandCount N L P.1 = 26 * (concreteJ L + 1) := by
    unfold bandCount; rw [hpf_eq]
    unfold rootListPrimes
    rw [Finset.card_biUnion]
    · calc
        ∑ i : Fin 26, (Finset.univ.image (fun j : Fin (concreteJ L + 1) => p.1 i j)).card
            = ∑ _i : Fin 26, (concreteJ L + 1) :=
              Finset.sum_congr rfl (fun i _ => by
                rw [Finset.card_image_of_injective _ (p.2 i).2, Finset.card_univ, Fintype.card_fin])
        _ = 26 * (concreteJ L + 1) := by simp
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_image.mp hq1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨j₂, _, h2⟩
      exact Finset.disjoint_left.mp (hP_disj hne) ((p.2 i₁).1 j₁) (h2 ▸ (p.2 i₂).1 j₂)
  have hbp_eq : bandPart N L P.1 = rootListD p * rootListLast p := by
    unfold bandPart; rw [hpf_eq]
    unfold rootListPrimes
    rw [Finset.prod_biUnion]
    · unfold rootListD rootListLast
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Finset.prod_image (fun j₁ _ j₂ _ h => (p.2 i).2 h), Fin.prod_univ_castSucc]
      rfl
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_image.mp hq1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨j₂, _, h2⟩
      exact Finset.disjoint_left.mp (hP_disj hne) ((p.2 i₁).1 j₁) (h2 ▸ (p.2 i₂).1 j₂)
  have hP1_eq : P.1 = (rootListD p * rootListLast p) * (P.1 / bandPart N L P.1) := by
    rw [← hbp_eq]; exact (Nat.mul_div_cancel' (bandPart_dvd N L P.1)).symm
  exact ⟨hpf_eq, hcnt_eq, hbp_eq, hP1_eq⟩

/-- Active LHS index set for single-dyad `Proposition 4.5(1)` recovery. -/
private noncomputable def prop45LHSIdx (N : ℕ) [NeZero N] (M N₂ Y L Z : ℝ) (α β : ℕ → ℂ) (k : ℤ) :
    Finset ((l : (ZMod N)ˣ) × PhysState N (dyadU M Y k) (dyadV N₂ k) L l ×
      PhysState N (dyadU M Y k) (dyadV N₂ k) L l) :=
  (Finset.univ : Finset ((l : (ZMod N)ˣ) × PhysState N (dyadU M Y k) (dyadV N₂ k) L l ×
      PhysState N (dyadU M Y k) (dyadV N₂ k) L l)).filter fun x =>
    let s := x.2.1; let t := x.2.2
    let Dval := rootListD s.1.2; let bval := rootListLast s.1.2; let aval := rootListLast t.1.2
    let detv := det2 (s.1.1.1, s.1.1.2) (t.1.1.1, t.1.1.2)
    let t' := (detv / (N : ℤ)) / (Dval : ℤ)
    s.1.1 ∈ physVblk N (dyadU M Y k) (dyadV N₂ k) M N₂ L Z x.1 ∧
    t.1.1 ∈ physVblk N (dyadU M Y k) (dyadV N₂ k) M N₂ L Z x.1 ∧
    physEdgeCompat s.1.2 t.1.2 ∧ ((N : ℤ) * (Dval : ℤ)) ∣ detv ∧
    dyadD0 k ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * dyadD0 k ∧
    concretePsi0 ((aval : ℝ) / Y) ≠ 0 ∧ concretePsi0 ((bval : ℝ) / Y) ≠ 0 ∧
    concretePsi1 ((t' : ℝ) / Y) ≠ 0 ∧
    α (s.1.1.1 / bandPart N L s.1.1.1) ≠ 0 ∧ α (t.1.1.1 / bandPart N L t.1.1.1) ≠ 0 ∧
    β t.1.1.2 ≠ 0 ∧ β s.1.1.2 ≠ 0

/-- Active RHS index set for single-dyad `Proposition 4.5(1)` recovery. -/
private noncomputable def prop45RHSIdx (N : ℕ) (M N₂ Y L : ℝ) (α β : ℕ → ℂ) (k : ℤ) :
    Finset (ConcreteEdgeList N L (concreteJ L) × ℕ × ℕ × ℕ × ℕ) :=
  (concreteEdgeLists N L (dyadD0 k) ×ˢ Finset.Icc 1 (Nat.floor (2 * M)) ×ˢ
      Finset.Icc 1 (Nat.floor (2 * N₂)) ×ˢ Finset.Icc 1 (Nat.floor (2 * M)) ×ˢ
      Finset.Icc 1 (Nat.floor (2 * N₂))).filter fun y =>
    let ℓ := y.1; let m : ℕ := y.2.1; let n : ℕ := y.2.2.1; let r : ℕ := y.2.2.2.1; let s : ℕ := y.2.2.2.2
    let a := edgeA ℓ; let b := edgeB ℓ
    let tv := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
    (N : ℤ) ∣ tv ∧
    concretePsi0 ((a : ℝ) / Y) ≠ 0 ∧ concretePsi0 ((b : ℝ) / Y) ≠ 0 ∧
    concretePsi1 (((tv / (N : ℤ) : ℤ) : ℝ) / Y) ≠ 0 ∧
    α m ≠ 0 ∧ α r ≠ 0 ∧ β n ≠ 0 ∧ β s ≠ 0

/-- Single-dyad LHS filtering to `prop45LHSIdx`. -/
private lemma prop45_single_dyad_LHS_eq {N : ℕ} [NeZero N] {M N₂ Y L Z : ℝ}
    (α β : ℕ → ℂ) (k : ℤ) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    ((σ : ℂ) * ∑ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ physVblk N (dyadU M Y k) (dyadV N₂ k) M N₂ L Z l,
        physCoeff N L α β P • physU N (dyadU M Y k) (dyadV N₂ k) L l P
      ⟪f_l, physT_op N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L l f_l⟫_ℂ) / ((dyadD0 k : ℝ) : ℂ) =
    ∑ x ∈ prop45LHSIdx N M N₂ Y L Z α β k,
      ((σ : ℂ) * (star (physCoeff N L α β x.2.1.1.1) * physCoeff N L α β x.2.2.1.1 *
        physT_mat N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L x.1 x.2.1 x.2.2)) / ((dyadD0 k : ℝ) : ℂ) := by
  intro σ
  set U := dyadU M Y k
  set V := dyadV N₂ k
  set d₀ := dyadD0 k
  have hblk_expand : ∀ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P
      ⟪f_l, physT_op N U V d₀ Y L l f_l⟫_ℂ =
        ∑ s : PhysState N U V L l, ∑ t : PhysState N U V L l,
          if s.1.1 ∈ physVblk N U V M N₂ L Z l ∧ t.1.1 ∈ physVblk N U V M N₂ L Z l then
            star (physCoeff N L α β s.1.1) * physCoeff N L α β t.1.1 * physT_mat N U V d₀ Y L l s t
          else 0 := by
    intro l f_l
    have hf_apply : ∀ s : PhysState N U V L l,
        f_l s = if s.1.1 ∈ physVblk N U V M N₂ L Z l then physCoeff N L α β s.1.1 else 0 :=
      fun s => physF_apply (physVblk N U V M N₂ L Z l) (physCoeff N L α β) s
    rw [PiLp.inner_apply]
    have hT_apply : ∀ s : PhysState N U V L l,
        physT_op N U V d₀ Y L l f_l s = ∑ t : PhysState N U V L l, physT_mat N U V d₀ Y L l s t * f_l t := by
      intro s; rfl
    simp_rw [hT_apply, RCLike.inner_apply, Finset.sum_mul, hf_apply]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
    by_cases hs : s.1.1 ∈ physVblk N U V M N₂ L Z l <;> by_cases ht : t.1.1 ∈ physVblk N U V M N₂ L Z l
    · simp [hs, ht]; ring
    · simp [hs, ht]
    · simp [hs, ht]
    · simp [hs, ht]
  change ((σ : ℂ) * ∑ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P
      ⟪f_l, physT_op N U V d₀ Y L l f_l⟫_ℂ) / ((d₀ : ℝ) : ℂ) = _
  rw [Finset.sum_congr rfl (fun l _ => hblk_expand l)]
  simp_rw [Finset.mul_sum, Finset.sum_div]
  trans (∑ x : (l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l,
    if x.2.1.1.1 ∈ physVblk N U V M N₂ L Z x.1 ∧ x.2.2.1.1 ∈ physVblk N U V M N₂ L Z x.1 then
      ((σ : ℂ) * (star (physCoeff N L α β x.2.1.1.1) * physCoeff N L α β x.2.2.1.1 *
        physT_mat N U V d₀ Y L x.1 x.2.1 x.2.2)) / ((d₀ : ℝ) : ℂ)
    else 0)
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
    split_ifs <;> simp
  · symm; unfold prop45LHSIdx; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hV : x.2.1.1.1 ∈ physVblk N U V M N₂ L Z x.1 ∧ x.2.2.1.1 ∈ physVblk N U V M N₂ L Z x.1
    · rw [if_pos hV]
      by_cases hrest :
          physEdgeCompat x.2.1.1.2 x.2.2.1.2 ∧
          ((N : ℤ) * (rootListD x.2.1.1.2 : ℤ)) ∣ det2 (x.2.1.1.1.1, x.2.1.1.1.2) (x.2.2.1.1.1, x.2.2.1.1.2) ∧
          d₀ ≤ (rootListD x.2.1.1.2 : ℝ) ∧ (rootListD x.2.1.1.2 : ℝ) < 2 * d₀ ∧
          concretePsi0 ((rootListLast x.2.2.1.2 : ℝ) / Y) ≠ 0 ∧
          concretePsi0 ((rootListLast x.2.1.1.2 : ℝ) / Y) ≠ 0 ∧
          concretePsi1 (((((det2 (x.2.1.1.1.1, x.2.1.1.1.2) (x.2.2.1.1.1, x.2.2.1.1.2) / (N : ℤ)) /
            (rootListD x.2.1.1.2 : ℤ) : ℤ) : ℝ) / Y)) ≠ 0 ∧
          α (x.2.1.1.1.1 / bandPart N L x.2.1.1.1.1) ≠ 0 ∧
          α (x.2.2.1.1.1 / bandPart N L x.2.2.1.1.1) ≠ 0 ∧
          β x.2.2.1.1.2 ≠ 0 ∧ β x.2.1.1.1.2 ≠ 0
      · rw [if_pos ⟨hV.1, hV.2, hrest⟩]
      · rw [if_neg (fun h => hrest h.2.2)]
        symm
        unfold physT_mat physCoeff
        by_cases hc : physEdgeCompat x.2.1.1.2 x.2.2.1.2 ∧
            ((N : ℤ) * (rootListD x.2.1.1.2 : ℤ)) ∣ det2 (x.2.1.1.1.1, x.2.1.1.1.2) (x.2.2.1.1.1, x.2.2.1.1.2) ∧
            d₀ ≤ (rootListD x.2.1.1.2 : ℝ) ∧ (rootListD x.2.1.1.2 : ℝ) < 2 * d₀
        · rw [if_pos hc]
          have hzero : concretePsi0 ((rootListLast x.2.2.1.2 : ℝ) / Y) = 0 ∨
              concretePsi0 ((rootListLast x.2.1.1.2 : ℝ) / Y) = 0 ∨
              concretePsi1 (((((det2 (x.2.1.1.1.1, x.2.1.1.1.2) (x.2.2.1.1.1, x.2.2.1.1.2) / (N : ℤ)) /
                (rootListD x.2.1.1.2 : ℤ) : ℤ) : ℝ) / Y)) = 0 ∨
              α (x.2.1.1.1.1 / bandPart N L x.2.1.1.1.1) = 0 ∨
              α (x.2.2.1.1.1 / bandPart N L x.2.2.1.1.1) = 0 ∨
              β x.2.2.1.1.2 = 0 ∨ β x.2.1.1.1.2 = 0 := by
            by_contra hall; push Not at hall
            exact hrest ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hall.1, hall.2.1, hall.2.2.1,
              hall.2.2.2.1, hall.2.2.2.2.1, hall.2.2.2.2.2.1, hall.2.2.2.2.2.2⟩
          rcases hzero with h0 | h0 | h0 | h0 | h0 | h0 | h0
          · rw [h0]; simp only [mul_zero, zero_mul, Complex.ofReal_zero, zero_div]
          · rw [h0]; simp only [mul_zero, zero_mul, Complex.ofReal_zero, zero_div]
          · rw [h0]; simp only [mul_zero, zero_mul, Complex.ofReal_zero, zero_div]
          · rw [h0]; simp only [star_zero, mul_zero, zero_mul, zero_div]
          · rw [h0]; simp only [star_zero, mul_zero, zero_mul, zero_div]
          · rw [h0]; simp only [mul_zero, zero_mul, zero_div]
          · rw [h0]; simp only [star_zero, mul_zero, zero_mul, zero_div]
        · rw [if_neg hc]; simp only [mul_zero, zero_div]
    · rw [if_neg hV, if_neg (fun h => hV ⟨h.1, h.2.1⟩)]

/-- Single-dyad RHS filtering to `prop45RHSIdx`. -/
private lemma prop45_single_dyad_RHS_eq {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {M N₂ Y L Z : ℝ} (hL : 1 ≤ L) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {α β : ℕ → ℂ} {B : ℝ} (hα : InCoeffClass N M Z B α) (hβ : InCoeffClass N N₂ Z B β)
    (k : ℤ) :
    (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
      ∑ ℓ ∈ concreteEdgeLists N L (dyadD0 k),
        (((edgeD ℓ : ℝ)⁻¹ * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L) : ℝ) : ℂ) *
          markPairDiffSummand N M N₂ Y L α β (edgeA ℓ) (edgeB ℓ) =
    ∑ y ∈ prop45RHSIdx N M N₂ Y L α β k,
      let ℓ := y.1; let m : ℕ := y.2.1; let n : ℕ := y.2.2.1; let r : ℕ := y.2.2.2.1; let s : ℕ := y.2.2.2.2
      let a := edgeA ℓ; let b := edgeB ℓ
      let tv := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
      (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
        (((edgeD ℓ : ℝ)⁻¹ * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L) : ℝ) : ℂ) *
        ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
        (α m * star (α r) * β n * star (β s)) *
        ((concretePsi1 (((tv / (N : ℤ) : ℤ) : ℝ) / Y) *
          concreteKarc L Y (tv / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ) := by
  let J := concreteJ L
  let boxM := Finset.Icc 1 (Nat.floor (2 * M))
  let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
  set d₀ := dyadD0 k
  unfold markPairDiffSummand prop45RHSIdx
  rw [Finset.mul_sum]
  trans (∑ y ∈ concreteEdgeLists N L d₀ ×ˢ boxM ×ˢ boxN2 ×ˢ boxM ×ˢ boxN2,
    let ℓ := y.1; let m : ℕ := y.2.1; let n : ℕ := y.2.2.1; let r : ℕ := y.2.2.2.1; let s : ℕ := y.2.2.2.2
    let a := edgeA ℓ; let b := edgeB ℓ
    let tv := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
    (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
      (((edgeD ℓ : ℝ)⁻¹ * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ J : ℝ) : ℂ) *
      ((concretePsi0 ((a : ℝ) / Y) * concretePsi0 ((b : ℝ) / Y) : ℝ) : ℂ) *
      (α m * star (α r) * β n * star (β s)) *
      ((if (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
          (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) then (1 : ℂ) else 0) -
       ((concreteHN N L Y tv a b : ℝ) : ℂ)))
  · simp only [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ℓ _ => Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ =>
      Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => by ring)))))
  · symm; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rcases y with ⟨ℓ, m, n, r, s⟩
    dsimp only
    set a := edgeA ℓ; set b := edgeB ℓ
    set tv := (b : ℤ) * (m : ℤ) * (n : ℤ) - (a : ℤ) * (r : ℤ) * (s : ℤ)
    have ha_mem : a ∈ omega27MarkSet N L :=
      Finset.mem_image.mpr ⟨fun i => ℓ.1 i ⟨J + 1, by omega⟩,
        Fintype.mem_piFinset.mpr (fun i => (ℓ.2 i).1 _), rfl⟩
    have hab_cop : Nat.Coprime a b := by
      have hsq := (concreteEdgeList_prod_props hP_disj ℓ).2.1
      exact (Nat.coprime_of_squarefree_mul hsq).coprime_dvd_left (dvd_mul_left a (edgeD ℓ))
    by_cases hcoeff : concretePsi0 ((a : ℝ) / Y) ≠ 0 ∧ concretePsi0 ((b : ℝ) / Y) ≠ 0 ∧
        α m ≠ 0 ∧ α r ≠ 0 ∧ β n ≠ 0 ∧ β s ≠ 0
    · have haY : Y < (a : ℝ) ∧ (a : ℝ) < 4 * Y := by
        by_contra h; exact hcoeff.1 (concretePsi0_eq_zero_of_not_mem (by
          rintro ⟨h1, h4⟩; exact h ⟨(one_lt_div hY).mp h1, (div_lt_iff₀ hY).mp h4⟩))
      have hbY : Y < (b : ℝ) ∧ (b : ℝ) < 4 * Y := by
        by_contra h; exact hcoeff.2.1 (concretePsi0_eq_zero_of_not_mem (by
          rintro ⟨h1, h4⟩; exact h ⟨(one_lt_div hY).mp h1, (div_lt_iff₀ hY).mp h4⟩))
      have hmN : Nat.Coprime m N := (hα.1 m hcoeff.2.2.1).2.2.2
      have hnN : Nat.Coprime n N := (hβ.1 n hcoeff.2.2.2.2.1).2.2.2
      have hker := coprime_raw_sub_HN_eq_Karc (r := r) (s := s) hN2 hL hY hP_disj ha_mem hab_cop haY hbY hmN hnN
      have hker_c : ((if (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
            (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) then (1 : ℂ) else 0) -
          ((concreteHN N L Y tv a b : ℝ) : ℂ)) =
          if (N : ℤ) ∣ tv then
            ((concretePsi1 (((tv / (N : ℤ) : ℤ) : ℝ) / Y) *
              concreteKarc L Y (tv / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℝ) : ℂ)
          else 0 := by
        have hite : (if (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
            (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) then (1 : ℂ) else 0) =
            ((if (∃ h : ℤ, h ≠ 0 ∧ (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * h ∧
            (N : ℤ) - (r : ℤ) * (s : ℤ) = (b : ℤ) * h) then (1 : ℝ) else 0 : ℝ) : ℂ) := by
          split_ifs <;> simp
        rw [hite, ← Complex.ofReal_sub, hker]
        split_ifs
        · rfl
        · exact Complex.ofReal_zero
      rw [hker_c]
      by_cases hdiv : (N : ℤ) ∣ tv
      · rw [if_pos hdiv]
        by_cases hpsi1 : concretePsi1 (((tv / (N : ℤ) : ℤ) : ℝ) / Y) ≠ 0
        · rw [if_pos ⟨hdiv, hcoeff.1, hcoeff.2.1, hpsi1, hcoeff.2.2.1, hcoeff.2.2.2.1,
            hcoeff.2.2.2.2.1, hcoeff.2.2.2.2.2⟩]
        · push Not at hpsi1
          rw [if_neg (fun h => h.2.2.2.1 hpsi1), hpsi1]
          simp only [zero_mul, Complex.ofReal_zero, mul_zero]
      · rw [if_neg hdiv, if_neg (fun h => hdiv h.1), mul_zero]
    · have hor : concretePsi0 ((a : ℝ) / Y) = 0 ∨ concretePsi0 ((b : ℝ) / Y) = 0 ∨
          α m = 0 ∨ α r = 0 ∨ β n = 0 ∨ β s = 0 := by
        by_contra hall; push Not at hall; exact hcoeff hall
      rw [if_neg (fun h => hcoeff ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)]
      rcases hor with h0 | h0 | h0 | h0 | h0 | h0
      · rw [h0]; simp only [zero_mul, Complex.ofReal_zero, mul_zero]
      · rw [h0]; simp only [mul_zero, Complex.ofReal_zero, zero_mul]
      · rw [h0]; simp only [zero_mul, mul_zero]
      · rw [h0]; simp only [star_zero, mul_zero, zero_mul]
      · rw [h0]; simp only [mul_zero, zero_mul]
      · rw [h0]; simp only [star_zero, mul_zero, zero_mul]

/-- Helper: every prime of `leftRootOfEdge ℓ` divides `edgeD ℓ * edgeB ℓ`. -/
private lemma leftRootOfEdge_dvd_edgeDB {N J : ℕ} {L : ℝ} (ℓ : ConcreteEdgeList N L J)
    (i : Fin 26) (j : Fin (J + 1)) :
    (leftRootOfEdge ℓ).1 i j ∣ edgeD ℓ * edgeB ℓ := by
  dsimp only [leftRootOfEdge]; unfold edgeD edgeB
  by_cases hj : j.1 < J
  · have h1 : ℓ.1 i ⟨j.1, by omega⟩ ∣ ∏ j' : Fin J, ℓ.1 i ⟨j'.1, by omega⟩ :=
      Finset.dvd_prod_of_mem (fun j' : Fin J => ℓ.1 i ⟨j'.1, by omega⟩) (Finset.mem_univ (⟨j.1, hj⟩ : Fin J))
    have h2 : (∏ j' : Fin J, ℓ.1 i ⟨j'.1, by omega⟩) ∣ ∏ i' : Fin 26, ∏ j' : Fin J, ℓ.1 i' ⟨j'.1, by omega⟩ :=
      Finset.dvd_prod_of_mem (fun i' : Fin 26 => ∏ j' : Fin J, ℓ.1 i' ⟨j'.1, by omega⟩) (Finset.mem_univ i)
    exact (h1.trans h2).trans (dvd_mul_right _ _)
  · have hjJ : (⟨j.1, by omega⟩ : Fin (J + 2)) = ⟨J, by omega⟩ := Fin.ext (show j.1 = J by omega)
    rw [hjJ]
    have h2 : ℓ.1 i ⟨J, by omega⟩ ∣ ∏ i' : Fin 26, ℓ.1 i' ⟨J, by omega⟩ :=
      Finset.dvd_prod_of_mem (fun i' : Fin 26 => ℓ.1 i' ⟨J, by omega⟩) (Finset.mem_univ i)
    exact h2.trans (dvd_mul_left _ _)

/-- Helper: every prime of `rightRootOfEdge ℓ` divides `edgeD ℓ * edgeA ℓ`. -/
private lemma rightRootOfEdge_dvd_edgeDA {N J : ℕ} {L : ℝ} (ℓ : ConcreteEdgeList N L J)
    (i : Fin 26) (j : Fin (J + 1)) :
    (rightRootOfEdge ℓ).1 i j ∣ edgeD ℓ * edgeA ℓ := by
  dsimp only [rightRootOfEdge]; unfold edgeD edgeA
  by_cases hj : j.1 < J
  · rw [dif_pos hj]
    have h1 : ℓ.1 i ⟨j.1, by omega⟩ ∣ ∏ j' : Fin J, ℓ.1 i ⟨j'.1, by omega⟩ :=
      Finset.dvd_prod_of_mem (fun j' : Fin J => ℓ.1 i ⟨j'.1, by omega⟩) (Finset.mem_univ (⟨j.1, hj⟩ : Fin J))
    have h2 : (∏ j' : Fin J, ℓ.1 i ⟨j'.1, by omega⟩) ∣ ∏ i' : Fin 26, ∏ j' : Fin J, ℓ.1 i' ⟨j'.1, by omega⟩ :=
      Finset.dvd_prod_of_mem (fun i' : Fin 26 => ∏ j' : Fin J, ℓ.1 i' ⟨j'.1, by omega⟩) (Finset.mem_univ i)
    exact (h1.trans h2).trans (dvd_mul_right _ _)
  · rw [dif_neg hj]
    have h2 : ℓ.1 i ⟨J + 1, by omega⟩ ∣ ∏ i' : Fin 26, ℓ.1 i' ⟨J + 1, by omega⟩ :=
      Finset.dvd_prod_of_mem (fun i' : Fin 26 => ℓ.1 i' ⟨J + 1, by omega⟩) (Finset.mem_univ i)
    exact h2.trans (dvd_mul_left _ _)

/-- Helper: round-trip `edgeListOfPair (physEdgeCompat_of_edge ℓ) = ℓ`. -/
private lemma edgeListOfPair_left_right {N J : ℕ} {L : ℝ} (ℓ : ConcreteEdgeList N L J) :
    edgeListOfPair (physEdgeCompat_of_edge ℓ) = ℓ := by
  apply Subtype.ext; funext i j
  dsimp only [edgeListOfPair, leftRootOfEdge, rightRootOfEdge]
  by_cases h1 : j.1 < J + 1
  · rw [dif_pos h1]
  · rw [dif_neg h1, dif_neg (lt_irrefl _)]
    exact congrArg (ℓ.1 i) (Fin.ext (show J + 1 = j.1 by omega))

/-- Helper: if `G = ∏ i, ∏ j, q.1 i j` is squarefree and `bandPrimeFactors (G * m₀) = G.primeFactors`,
then `bandCountIn i (G * m₀) = J + 1` for every band `i : Fin 26`. -/
private lemma prop45_bandCountIn_of_rootList {N J : ℕ} {L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (q : ConcreteRootList N L J) (G m₀ : ℕ)
    (hG_eq : G = ∏ i' : Fin 26, ∏ j' : Fin (J + 1), q.1 i' j')
    (hG_sq : Squarefree G) (hG_pf : bandPrimeFactors N L (G * m₀) = G.primeFactors)
    (i : Fin 26) :
    bandCountIn N L i (G * m₀) = J + 1 := by
  have hpf_eq : (G * m₀).primeFactors ∩ omega27Band N L i =
      Finset.univ.image (fun j : Fin (J + 1) => q.1 i j) := by
    have h1 : (G * m₀).primeFactors ∩ omega27Band N L i = G.primeFactors ∩ omega27Band N L i := by
      ext p; simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hp, hi⟩
        have hmem : p ∈ bandPrimeFactors N L (G * m₀) :=
          Finset.mem_inter.mpr ⟨hp, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩⟩
        rw [hG_pf] at hmem; exact ⟨hmem, hi⟩
      · rintro ⟨hp, hi⟩
        have hmem : p ∈ bandPrimeFactors N L (G * m₀) := by rw [hG_pf]; exact hp
        exact ⟨(Finset.mem_inter.mp hmem).1, hi⟩
    rw [h1]
    ext p; simp only [Finset.mem_inter, Nat.mem_primeFactors, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, hi⟩
      rw [hG_eq] at hdvd
      rcases (Prime.dvd_finset_prod_iff hp.prime _).mp hdvd with ⟨i', _, hi'⟩
      rcases (Prime.dvd_finset_prod_iff hp.prime _).mp hi' with ⟨j, _, hj⟩
      have heq := (Nat.prime_dvd_prime_iff_eq hp (mem_omega27Band_iff.mp ((q.2 i').1 j)).1).mp hj
      have hii' : i' = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj hne) ((q.2 i').1 j) (heq ▸ hi)
      subst hii'; exact ⟨j, heq.symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨(mem_omega27Band_iff.mp ((q.2 i).1 j)).1, ?_, hG_sq.ne_zero⟩, (q.2 i).1 j⟩
      rw [hG_eq]
      have hd1 : q.1 i j ∣ ∏ j' : Fin (J + 1), q.1 i j' :=
        Finset.dvd_prod_of_mem (fun j' : Fin (J + 1) => q.1 i j') (Finset.mem_univ j)
      have hd2 : (∏ j' : Fin (J + 1), q.1 i j') ∣ ∏ i' : Fin 26, ∏ j' : Fin (J + 1), q.1 i' j' :=
        Finset.dvd_prod_of_mem (fun i' : Fin 26 => ∏ j' : Fin (J + 1), q.1 i' j') (Finset.mem_univ i)
      exact hd1.trans hd2
  unfold bandCountIn
  rw [hpf_eq, Finset.card_image_of_injective _ (q.2 i).2, Finset.card_univ, Fintype.card_fin]

/-- Surjectivity of the single-dyad `prop45LHSIdx → prop45RHSIdx` bijection. -/
private lemma prop45_single_dyad_surj {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {M N₂ Y L Z : ℝ} (hL : 1 ≤ L) (hY : 0 < Y) (hM : 0 < M) (hN₂ : 0 < N₂)
    (hZ_band : Real.exp (2 * L ^ (0.002 : ℝ)) < Z) (hZ_5Y : 5 * Y < Z)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {α β : ℕ → ℂ} {B : ℝ} (hα : InCoeffClass N M Z B α) (hβ : InCoeffClass N N₂ Z B β)
    (k : ℤ)
    (y : ConcreteEdgeList N L (concreteJ L) × ℕ × ℕ × ℕ × ℕ)
    (hy : y ∈ prop45RHSIdx N M N₂ Y L α β k) :
    ∃ x, ∃ hx : x ∈ prop45LHSIdx N M N₂ Y L Z α β k,
      (edgeListOfPair (Finset.mem_filter.mp hx).2.2.2.1,
        x.2.1.1.1.1 / bandPart N L x.2.1.1.1.1, x.2.2.1.1.2,
        x.2.2.1.1.1 / bandPart N L x.2.2.1.1.1, x.2.1.1.1.2) = y := by
  let J := concreteJ L
  set U := dyadU M Y k
  set V := dyadV N₂ k
  set d₀ := dyadD0 k
  have hd0_pos : 0 < d₀ := dyadD0_pos k
  rcases Finset.mem_filter.mp hy with ⟨hy_prod, hN_dvd, hpsiA, hpsiB, hpsi1, hαm0, hαr0, hβn0, hβs0⟩
  let ℓ := y.1; let m := y.2.1; let n := y.2.2.1; let r := y.2.2.2.1; let s := y.2.2.2.2
  have hℓ : ℓ ∈ concreteEdgeLists N L d₀ := (Finset.mem_product.mp hy_prod).1
  have hαm := hα.1 m hαm0; have hαr := hα.1 r hαr0
  have hβn := hβ.1 n hβn0; have hβs := hβ.1 s hβs0
  have hpp := concreteEdgeList_prod_props hP_disj ℓ
  have hD_sub : (edgeD ℓ * edgeA ℓ * edgeB ℓ).primeFactors ⊆ omega27BandUnion N L := by
    intro p hp; rw [hpp.1] at hp
    rcases (Prime.dvd_finset_prod_iff (Nat.prime_of_mem_primeFactors hp).prime _).mp
      (Nat.dvd_of_mem_primeFactors hp) with ⟨i, _, hi⟩
    rcases (Prime.dvd_finset_prod_iff (Nat.prime_of_mem_primeFactors hp).prime _).mp hi with ⟨j, _, hj⟩
    have heq := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
      (mem_omega27Band_iff.mp ((ℓ.2 i).1 j)).1).mp hj
    subst heq; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (ℓ.2 i).1 j⟩
  have ha_mem : edgeA ℓ ∈ omega27MarkSet N L :=
    Finset.mem_image.mpr ⟨fun i => ℓ.1 i ⟨J + 1, by omega⟩, Fintype.mem_piFinset.mpr (fun i => (ℓ.2 i).1 _), rfl⟩
  have hb_mem : edgeB ℓ ∈ omega27MarkSet N L :=
    Finset.mem_image.mpr ⟨fun i => ℓ.1 i ⟨J, by omega⟩, Fintype.mem_piFinset.mpr (fun i => (ℓ.2 i).1 _), rfl⟩
  have hab_cop : Nat.Coprime (edgeA ℓ) (edgeB ℓ) :=
    (Nat.coprime_of_squarefree_mul hpp.2.1).coprime_dvd_left (dvd_mul_left _ _)
  have haY : Y < (edgeA ℓ : ℝ) ∧ (edgeA ℓ : ℝ) < 4 * Y := by
    by_contra h; exact hpsiA (concretePsi0_eq_zero_of_not_mem (by
      rintro ⟨h1, h4⟩; exact h ⟨(one_lt_div hY).mp h1, (div_lt_iff₀ hY).mp h4⟩))
  have hbY : Y < (edgeB ℓ : ℝ) ∧ (edgeB ℓ : ℝ) < 4 * Y := by
    by_contra h; exact hpsiB (concretePsi0_eq_zero_of_not_mem (by
      rintro ⟨h1, h4⟩; exact h ⟨(one_lt_div hY).mp h1, (div_lt_iff₀ hY).mp h4⟩))
  have hprim := prop41_automatic_primitivity (by omega) hL hY hM hN₂ hd0_pos rfl rfl hZ_band hZ_5Y
    hP_disj hpp.2.1 hD_sub ha_mem hb_mem hab_cop (Finset.mem_filter.mp hℓ).2 haY hbY
    hαm hβn hαr hβs hN_dvd hpsi1
  let l : (ZMod N)ˣ := ZMod.unitOfCoprime s hβs.2.2.2 * (ZMod.unitOfCoprime (edgeD ℓ * edgeB ℓ * m) hprim.2.2.1)⁻¹
  have hPlam : ((s : ℤ) : ZMod N) = (l : ZMod N) * (((edgeD ℓ * edgeB ℓ * m : ℕ) : ℤ) : ZMod N) := by
    dsimp only [l]; rw [Units.val_mul, mul_assoc]
    have h1 : (((ZMod.unitOfCoprime (edgeD ℓ * edgeB ℓ * m) hprim.2.2.1)⁻¹ : (ZMod N)ˣ) : ZMod N) *
        (((edgeD ℓ * edgeB ℓ * m : ℕ) : ℤ) : ZMod N) = 1 := by
      rw [Int.cast_natCast, ← ZMod.coe_unitOfCoprime (edgeD ℓ * edgeB ℓ * m) hprim.2.2.1,
        ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [h1, mul_one, ZMod.coe_unitOfCoprime, Int.cast_natCast]
  have hdet_eq : det2 ((edgeD ℓ * edgeB ℓ * m : ℕ), (s : ℕ)) ((edgeD ℓ * edgeA ℓ * r : ℕ), (n : ℕ)) =
      (edgeD ℓ : ℤ) * ((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) - (edgeA ℓ : ℤ) * (r : ℤ) * (s : ℤ)) := by
    unfold det2; push_cast; ring
  have hQlam : ((n : ℤ) : ZMod N) = (l : ZMod N) * (((edgeD ℓ * edgeA ℓ * r : ℕ) : ℤ) : ZMod N) := by
    have hdet : (N : ℤ) ∣ det2 ((edgeD ℓ * edgeB ℓ * m : ℕ), (s : ℕ)) ((edgeD ℓ * edgeA ℓ * r : ℕ), (n : ℕ)) := by
      rw [hdet_eq]; exact dvd_mul_of_dvd_right hN_dvd _
    have hgcd1 : Int.gcd ((edgeD ℓ * edgeB ℓ * m : ℕ) : ℤ) (N : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hprim.2.2.1
    exact (dvd_sub_lamOf_iff l _ _).mp (projective_block_conservation (lam := lamOf l)
      hgcd1 hdet ((dvd_sub_lamOf_iff l _ _).mpr hPlam))
  have hP_pos : 1 ≤ edgeD ℓ * edgeB ℓ * m := by
    have : (0 : ℝ) < ((edgeD ℓ * edgeB ℓ * m : ℕ) : ℝ) := lt_of_lt_of_le (dyadU_pos hM hY k) hprim.2.2.2.2.1
    exact_mod_cast this
  have hQ_pos : 1 ≤ edgeD ℓ * edgeA ℓ * r := by
    have : (0 : ℝ) < ((edgeD ℓ * edgeA ℓ * r : ℕ) : ℝ) := lt_of_lt_of_le (dyadU_pos hM hY k) hprim.2.2.2.2.2.2.2.2.1
    exact_mod_cast this
  have hs_pos : 1 ≤ s := by have : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (dyadV_pos hN₂ k) hprim.2.2.2.2.2.2.1; exact_mod_cast this
  have hn_pos : 1 ≤ n := by have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (dyadV_pos hN₂ k) hprim.2.2.2.2.2.2.2.2.2.2.1; exact_mod_cast this
  have hP_mem : (edgeD ℓ * edgeB ℓ * m, s) ∈ physEnlargedBlock N U V l :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hP_pos, Nat.le_floor hprim.2.2.2.2.2.1⟩,
      Finset.mem_Icc.mpr ⟨hs_pos, Nat.le_floor hprim.2.2.2.2.2.2.2.1⟩⟩,
      hprim.2.2.2.2.1, hprim.2.2.2.2.2.1, hprim.2.2.2.2.2.2.1, hprim.2.2.2.2.2.2.2.1,
      physBlock_subset_enlargedBlock (NeZero.pos N)
        ⟨(Int.gcd_natCast_natCast _ _).trans hprim.1, (dvd_sub_lamOf_iff l _ _).mpr hPlam⟩⟩
  have hQ_mem : (edgeD ℓ * edgeA ℓ * r, n) ∈ physEnlargedBlock N U V l :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hQ_pos, Nat.le_floor hprim.2.2.2.2.2.2.2.2.2.1⟩,
      Finset.mem_Icc.mpr ⟨hn_pos, Nat.le_floor hprim.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
      hprim.2.2.2.2.2.2.2.2.1, hprim.2.2.2.2.2.2.2.2.2.1, hprim.2.2.2.2.2.2.2.2.2.2.1, hprim.2.2.2.2.2.2.2.2.2.2.2,
      physBlock_subset_enlargedBlock (NeZero.pos N)
        ⟨(Int.gcd_natCast_natCast _ _).trans hprim.2.1, (dvd_sub_lamOf_iff l _ _).mpr hQlam⟩⟩
  have hP_dvd_p : ∀ i : Fin 26, ∀ j : Fin (J + 1), (leftRootOfEdge ℓ).1 i j ∣ edgeD ℓ * edgeB ℓ * m :=
    fun i j => (leftRootOfEdge_dvd_edgeDB ℓ i j).trans (dvd_mul_right _ _)
  have hQ_dvd_q : ∀ i : Fin 26, ∀ j : Fin (J + 1), (rightRootOfEdge ℓ).1 i j ∣ edgeD ℓ * edgeA ℓ * r :=
    fun i j => (rightRootOfEdge_dvd_edgeDA ℓ i j).trans (dvd_mul_right _ _)
  let s_st : PhysState N U V L l := ⟨((edgeD ℓ * edgeB ℓ * m, s), leftRootOfEdge ℓ), hP_mem, hP_dvd_p⟩
  let t_st : PhysState N U V L l := ⟨((edgeD ℓ * edgeA ℓ * r, n), rightRootOfEdge ℓ), hQ_mem, hQ_dvd_q⟩
  have hDb_sq : Squarefree (edgeD ℓ * edgeB ℓ) := hpp.2.1.squarefree_of_dvd ⟨edgeA ℓ, by ring⟩
  have hDa_sq : Squarefree (edgeD ℓ * edgeA ℓ) := hpp.2.1.squarefree_of_dvd (dvd_mul_right _ _)
  have hDb_sub : (edgeD ℓ * edgeB ℓ).primeFactors ⊆ omega27BandUnion N L :=
    (Nat.primeFactors_mono ⟨edgeA ℓ, by ring⟩ hpp.2.1.ne_zero).trans hD_sub
  have hDa_sub : (edgeD ℓ * edgeA ℓ).primeFactors ⊆ omega27BandUnion N L :=
    (Nat.primeFactors_mono (dvd_mul_right _ _) hpp.2.1.ne_zero).trans hD_sub
  have hm1 : 1 ≤ m := by have : (0 : ℝ) < (m : ℝ) := lt_trans hM hαm.1; exact_mod_cast this
  have hr1 : 1 ≤ r := by have : (0 : ℝ) < (r : ℝ) := lt_trans hM hαr.1; exact_mod_cast this
  have hbp_P := bandPart_mul_rough hL hZ_band hDb_sq hDb_sub hm1 hαm.2.2.1
  have hbp_Q := bandPart_mul_rough hL hZ_band hDa_sq hDa_sub hr1 hαr.2.2.1
  have hcnt_P : ∀ i : Fin 26, bandCountIn N L i (edgeD ℓ * edgeB ℓ * m) = J + 1 :=
    prop45_bandCountIn_of_rootList hP_disj (leftRootOfEdge ℓ) (edgeD ℓ * edgeB ℓ) m
      (by unfold edgeD edgeB leftRootOfEdge; rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl (fun i _ => by rw [Fin.prod_univ_castSucc]; rfl))
      hDb_sq hbp_P.1
  have hcnt_Q : ∀ i : Fin 26, bandCountIn N L i (edgeD ℓ * edgeA ℓ * r) = J + 1 :=
    prop45_bandCountIn_of_rootList hP_disj (rightRootOfEdge ℓ) (edgeD ℓ * edgeA ℓ) r
      (by unfold edgeD edgeA rightRootOfEdge; rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [Fin.prod_univ_castSucc]; congr 1
          · exact Finset.prod_congr rfl (fun j _ => by dsimp only; rw [dif_pos (show j.castSucc.1 < concreteJ L from j.2)]; rfl)
          · dsimp only; rw [dif_neg (show ¬ (Fin.last (concreteJ L)).1 < concreteJ L from lt_irrefl _)])
      hDa_sq hbp_Q.1
  have hP_Vblk : (edgeD ℓ * edgeB ℓ * m, s) ∈ physVblk N U V M N₂ L Z l :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hP_pos, Nat.le_floor hprim.2.2.2.2.2.1⟩,
      Finset.mem_Icc.mpr ⟨hs_pos, Nat.le_floor hprim.2.2.2.2.2.2.2.1⟩⟩,
      hprim.2.2.2.2.1, hprim.2.2.2.2.2.1, hprim.2.2.2.2.2.2.1, hprim.2.2.2.2.2.2.2.1,
      hprim.1, hprim.2.2.1, hβs.2.2.2, hPlam, hcnt_P, hbp_P.2.2.2,
      by rw [hbp_P.2.2.1]; exact hαm.1, by rw [hbp_P.2.2.1]; exact hαm.2.1,
      by rw [hbp_P.2.2.1]; exact hαm.2.2.1, by rw [hbp_P.2.2.1]; exact hαm.2.2.2,
      hβs.1, hβs.2.1, hβs.2.2.1⟩
  have hQ_Vblk : (edgeD ℓ * edgeA ℓ * r, n) ∈ physVblk N U V M N₂ L Z l :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hQ_pos, Nat.le_floor hprim.2.2.2.2.2.2.2.2.2.1⟩,
      Finset.mem_Icc.mpr ⟨hn_pos, Nat.le_floor hprim.2.2.2.2.2.2.2.2.2.2.2⟩⟩,
      hprim.2.2.2.2.2.2.2.2.1, hprim.2.2.2.2.2.2.2.2.2.1, hprim.2.2.2.2.2.2.2.2.2.2.1, hprim.2.2.2.2.2.2.2.2.2.2.2,
      hprim.2.1, hprim.2.2.2.1, hβn.2.2.2, hQlam, hcnt_Q, hbp_Q.2.2.2,
      by rw [hbp_Q.2.2.1]; exact hαr.1, by rw [hbp_Q.2.2.1]; exact hαr.2.1,
      by rw [hbp_Q.2.2.1]; exact hαr.2.2.1, by rw [hbp_Q.2.2.1]; exact hαr.2.2.2,
      hβn.1, hβn.2.1, hβn.2.2.1⟩
  have hD_eq : rootListD (leftRootOfEdge ℓ) = edgeD ℓ := rfl
  have hb_eq : rootListLast (leftRootOfEdge ℓ) = edgeB ℓ := rfl
  have ha_eq : rootListLast (rightRootOfEdge ℓ) = edgeA ℓ := by
    unfold rootListLast rightRootOfEdge edgeA
    exact Finset.prod_congr rfl (fun i _ => by dsimp only; rw [dif_neg (lt_irrefl _)])
  have hND_dvd : ((N : ℤ) * (edgeD ℓ : ℤ)) ∣ det2 ((edgeD ℓ * edgeB ℓ * m : ℕ), (s : ℕ)) ((edgeD ℓ * edgeA ℓ * r : ℕ), (n : ℕ)) := by
    rw [hdet_eq, mul_comm (N : ℤ) (edgeD ℓ : ℤ)]; exact mul_dvd_mul_left _ hN_dvd
  have ht'_eq : (det2 ((edgeD ℓ * edgeB ℓ * m : ℕ), (s : ℕ)) ((edgeD ℓ * edgeA ℓ * r : ℕ), (n : ℕ)) / (N : ℤ)) / (edgeD ℓ : ℤ) =
      ((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) - (edgeA ℓ : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) := by
    rcases hN_dvd with ⟨q, hq⟩
    have hN0 : (N : ℤ) ≠ 0 := by omega
    have hD0 : (edgeD ℓ : ℤ) ≠ 0 := by
      have : 0 < edgeD ℓ := Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul, zero_mul] at hpp; exact hpp.2.1.ne_zero rfl)
      omega
    rw [hdet_eq, hq, show (edgeD ℓ : ℤ) * ((N : ℤ) * q) = (N : ℤ) * ((edgeD ℓ : ℤ) * q) by ring,
      Int.mul_ediv_cancel_left _ hN0, Int.mul_ediv_cancel_left _ hD0, Int.mul_ediv_cancel_left _ hN0]
  refine ⟨⟨l, s_st, t_st⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP_Vblk, hQ_Vblk,
    physEdgeCompat_of_edge ℓ, by rw [hD_eq]; exact hND_dvd, by rw [hD_eq]; exact (Finset.mem_filter.mp hℓ).2.1,
    by rw [hD_eq]; exact (Finset.mem_filter.mp hℓ).2.2, by rw [ha_eq]; exact hpsiA, by rw [hb_eq]; exact hpsiB,
    by rw [hD_eq, ht'_eq]; exact hpsi1, by rw [hbp_P.2.2.1]; exact hαm0, by rw [hbp_Q.2.2.1]; exact hαr0, hβn0, hβs0⟩, ?_⟩
  exact Prod.ext (edgeListOfPair_left_right ℓ) (Prod.ext hbp_P.2.2.1 (Prod.ext rfl (Prod.ext hbp_Q.2.2.1 rfl)))

/-- Term-by-term value equality of the single-dyad `prop45LHSIdx → prop45RHSIdx` bijection. -/
private lemma prop45_single_dyad_term_eq {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {M N₂ Y L Z : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (α β : ℕ → ℂ) (k : ℤ)
    (x : (l : (ZMod N)ˣ) × PhysState N (dyadU M Y k) (dyadV N₂ k) L l × PhysState N (dyadU M Y k) (dyadV N₂ k) L l)
    (hx : x ∈ prop45LHSIdx N M N₂ Y L Z α β k) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    let d₀ := dyadD0 k
    let ℓ := edgeListOfPair (Finset.mem_filter.mp hx).2.2.2.1
    let m := x.2.1.1.1.1 / bandPart N L x.2.1.1.1.1
    let n := x.2.2.1.1.2
    let r := x.2.2.1.1.1 / bandPart N L x.2.2.1.1.1
    let s := x.2.1.1.1.2
    ((σ : ℂ) * (star (physCoeff N L α β x.2.1.1.1) * physCoeff N L α β x.2.2.1.1 *
      physT_mat N (dyadU M Y k) (dyadV N₂ k) d₀ Y L x.1 x.2.1 x.2.2)) / ((d₀ : ℝ) : ℂ) =
    (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
      (((edgeD ℓ : ℝ)⁻¹ * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L) : ℝ) : ℂ) *
      (((concretePsi0 ((edgeA ℓ : ℝ) / Y) * concretePsi0 ((edgeB ℓ : ℝ) / Y) : ℝ) : ℂ)) *
      (α m * star (α r) * β n * star (β s)) *
      (((concretePsi1 ((((((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) - (edgeA ℓ : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) : ℤ) : ℝ) / Y)) *
        concreteKarc L Y ((((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) - (edgeA ℓ : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ)) -
          (edgeB ℓ : ℤ) + (edgeA ℓ : ℤ)) : ℝ) : ℂ)) := by
  intro σ d₀ ℓ m n r s
  let J := concreteJ L
  have hd0_pos : 0 < d₀ := dyadD0_pos k
  have hweight_id : ∀ Dval : ℕ,
      ((σ : ℂ) * (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (Dval : ℝ)) : ℝ) : ℂ)) / ((d₀ : ℝ) : ℂ) =
      (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
        (((Dval : ℝ)⁻¹ * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ J : ℝ) : ℂ) := by
    intro Dval
    have hreal :
        σ * ((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (Dval : ℝ))) / d₀ =
        (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 * ((Dval : ℝ)⁻¹ * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ J) := by
      have hσ_eq : σ = (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ J := by
        dsimp only [σ, J]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun i _ => by rw [pow_succ'])
      rw [hσ_eq]
      have hd0_r : d₀ ≠ 0 := ne_of_gt hd0_pos
      field_simp [hd0_r]
    exact_mod_cast hreal
  let st1 := x.2.1; let st2 := x.2.2
  have hxf := Finset.mem_filter.mp hx
  rcases hxf with ⟨_, hsV, htV, hcompat, hND_dvd, hd_lo, hd_hi, _, _, _, _, _, _, _⟩
  have hD_eq : edgeD ℓ = rootListD st1.1.2 := by
    unfold edgeD rootListD
    refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
    dsimp only [ℓ, edgeListOfPair, st1]
    rw [dif_pos (show j.1 < concreteJ L + 1 by omega)]
  have hb_eq : edgeB ℓ = rootListLast st1.1.2 := by
    unfold edgeB rootListLast
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp only [ℓ, edgeListOfPair, st1]
    rw [dif_pos (show concreteJ L < concreteJ L + 1 by omega)]
  have ha_eq : edgeA ℓ = rootListLast st2.1.2 := by
    unfold edgeA rootListLast
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp only [ℓ, edgeListOfPair, st2]
    rw [dif_neg (lt_irrefl _)]
  have hP_rl := physVblk_rootList_eq hP_disj hsV st1.2.2
  have hQ_rl := physVblk_rootList_eq hP_disj htV st2.2.2
  have hdamp1 : ((1 / 2 : ℝ) ^ ((((bandCount N L st1.1.1.1 : ℝ) + (bandCount N L st2.1.1.1 : ℝ) -
      2 * (26 : ℝ) * ((J + 1 : ℕ) : ℝ)) / 2))) = 1 := by
    rw [hP_rl.2.1, hQ_rl.2.1]; push_cast
    have hz : ((26 * (J + 1 : ℝ) + 26 * (J + 1 : ℝ) - 2 * 26 * (J + 1 : ℝ)) / 2) = 0 := by ring
    rw [hz, Real.rpow_zero]
  have hdet_eq : det2 ((st1.1.1.1 : ℤ), (st1.1.1.2 : ℤ)) ((st2.1.1.1 : ℤ), (st2.1.1.2 : ℤ)) =
      (edgeD ℓ : ℤ) * ((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) - (edgeA ℓ : ℤ) * (r : ℤ) * (s : ℤ)) := by
    unfold det2
    have hP1 : st1.1.1.1 = edgeD ℓ * edgeB ℓ * m := by rw [hD_eq, hb_eq]; exact hP_rl.2.2.2
    have hQ1 : st2.1.1.1 = edgeD ℓ * edgeA ℓ * r := by
      have hDq : rootListD st2.1.2 = edgeD ℓ := by
        rw [hD_eq]; unfold rootListD
        exact Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ((hcompat i).1 j).symm))
      rw [← hDq, ha_eq]; exact hQ_rl.2.2.2
    change (st1.1.1.1 : ℤ) * (n : ℤ) - (s : ℤ) * (st2.1.1.1 : ℤ) = _
    rw [hP1, hQ1]; push_cast; ring
  have hD_pos : 0 < edgeD ℓ := by
    have hpp := concreteEdgeList_prod_props hP_disj ℓ
    exact Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul, zero_mul] at hpp; exact hpp.2.1.ne_zero rfl)
  have hN_dvd : (N : ℤ) ∣ ((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) - (edgeA ℓ : ℤ) * (r : ℤ) * (s : ℤ)) := by
    rw [hdet_eq, ← hD_eq] at hND_dvd
    rcases hND_dvd with ⟨q, hq⟩
    exact ⟨q, mul_left_cancel₀ (by omega : (edgeD ℓ : ℤ) ≠ 0) (by linarith)⟩
  have ht'_eq : (det2 ((st1.1.1.1 : ℤ), (st1.1.1.2 : ℤ)) ((st2.1.1.1 : ℤ), (st2.1.1.2 : ℤ)) / (N : ℤ)) / (rootListD st1.1.2 : ℤ) =
      ((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) - (edgeA ℓ : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) := by
    rcases hN_dvd with ⟨q, hq⟩
    have hN0 : (N : ℤ) ≠ 0 := by omega
    have hD0 : (edgeD ℓ : ℤ) ≠ 0 := by omega
    rw [hdet_eq, ← hD_eq, hq, show (edgeD ℓ : ℤ) * ((N : ℤ) * q) = (N : ℤ) * ((edgeD ℓ : ℤ) * q) by ring,
      Int.mul_ediv_cancel_left _ hN0, Int.mul_ediv_cancel_left _ hD0, Int.mul_ediv_cancel_left _ hN0]
  unfold physT_mat physCoeff
  rw [if_pos ⟨hcompat, hND_dvd, hd_lo, hd_hi⟩, hdamp1, mul_one, ht'_eq, ← hD_eq, ← hb_eq, ← ha_eq]
  rw [star_mul, star_star]
  simp only [Complex.ofReal_mul]
  have hfactor_eq :
      ((σ : ℂ) * (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹ : ℝ) : ℂ) * ((d₀ / (edgeD ℓ : ℝ) : ℝ) : ℂ))) / ((d₀ : ℝ) : ℂ) =
      (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
        (((edgeD ℓ : ℝ)⁻¹ * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ J : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; exact hweight_id (edgeD ℓ)
  change ((σ : ℂ) * ((star (β s) * α m) * (star (α r) * β n) *
      ((((∏ i : Fin 26, (omega27BandMass N L i)⁻¹ : ℝ) : ℂ) * ((d₀ / (edgeD ℓ : ℝ) : ℝ) : ℂ)) *
        (concretePsi0 ((edgeA ℓ : ℝ) / Y) : ℂ) * (concretePsi0 ((edgeB ℓ : ℝ) / Y) : ℂ) *
        (concretePsi1 ((((((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) -
          (edgeA ℓ : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) : ℤ) : ℝ) / Y)) : ℂ) *
        (concreteKarc L Y ((((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) -
          (edgeA ℓ : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ)) -
          (edgeB ℓ : ℤ) + (edgeA ℓ : ℤ)) : ℂ)))) / ((d₀ : ℝ) : ℂ) =
    (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
      ((((edgeD ℓ : ℝ)⁻¹ : ℝ) : ℂ) * ((∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ J : ℝ) : ℂ)) *
      ((concretePsi0 ((edgeA ℓ : ℝ) / Y) : ℂ) * (concretePsi0 ((edgeB ℓ : ℝ) / Y) : ℂ)) *
      (α m * star (α r) * β n * star (β s)) *
      ((concretePsi1 ((((((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) -
        (edgeA ℓ : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ) : ℤ) : ℝ) / Y)) : ℂ) *
      (concreteKarc L Y ((((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) -
        (edgeA ℓ : ℤ) * (r : ℤ) * (s : ℤ)) / (N : ℤ)) -
        (edgeB ℓ : ℤ) + (edgeA ℓ : ℤ)) : ℂ))
  rw [← Complex.ofReal_mul ((edgeD ℓ : ℝ)⁻¹) (∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ J), ← hfactor_eq]
  ring

/-- Single-dyad normalized block quadratic form recovery (`Proposition 4.5(1)` core). -/
private lemma prop45_single_dyad_eq {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {M N₂ Y L Z : ℝ} (hL : 1 ≤ L) (hY : 0 < Y) (hM : 0 < M) (hN₂ : 0 < N₂)
    (hZ_band : Real.exp (2 * L ^ (0.002 : ℝ)) < Z) (hZ_5Y : 5 * Y < Z)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {α β : ℕ → ℂ} {B : ℝ} (hα : InCoeffClass N M Z B α) (hβ : InCoeffClass N N₂ Z B β)
    (k : ℤ) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    ((σ : ℂ) * ∑ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ physVblk N (dyadU M Y k) (dyadV N₂ k) M N₂ L Z l,
        physCoeff N L α β P • physU N (dyadU M Y k) (dyadV N₂ k) L l P
      ⟪f_l, physT_op N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L l f_l⟫_ℂ) / ((dyadD0 k : ℝ) : ℂ) =
    (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
      ∑ ℓ ∈ concreteEdgeLists N L (dyadD0 k),
        (((edgeD ℓ : ℝ)⁻¹ * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L) : ℝ) : ℂ) *
          markPairDiffSummand N M N₂ Y L α β (edgeA ℓ) (edgeB ℓ) := by
  intro σ
  let J := concreteJ L
  let boxM := Finset.Icc 1 (Nat.floor (2 * M))
  let boxN2 := Finset.Icc 1 (Nat.floor (2 * N₂))
  set U := dyadU M Y k
  set V := dyadV N₂ k
  set d₀ := dyadD0 k
  rw [prop45_single_dyad_LHS_eq (Z := Z) α β k, prop45_single_dyad_RHS_eq hN2 hL hY hP_disj hα hβ k]
  refine Finset.sum_bij (fun x hx => by
    let s := x.2.1; let t := x.2.2
    have hxf := Finset.mem_filter.mp hx
    exact (edgeListOfPair hxf.2.2.2.1,
      s.1.1.1 / bandPart N L s.1.1.1, t.1.1.2, t.1.1.1 / bandPart N L t.1.1.1, s.1.1.2)) ?_ ?_ ?_ ?_
  · -- (1) Forward map `LHS_idx → RHS_idx` lands in `RHS_idx`.
    intro x hx
    let s := x.2.1; let t := x.2.2
    have hxf := Finset.mem_filter.mp hx
    rcases hxf with ⟨_, hsV, htV, hcompat, hND_dvd, hd_lo, hd_hi, hpsiA, hpsiB, hpsi1, hαm0, hαr0, hβn0, hβs0⟩
    let ℓ := edgeListOfPair hcompat
    have hD_eq : edgeD ℓ = rootListD s.1.2 := by
      unfold edgeD rootListD ℓ edgeListOfPair
      refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
      dsimp only; split_ifs with hj
      · rfl
      · omega
    have hb_eq : edgeB ℓ = rootListLast s.1.2 := by
      unfold edgeB rootListLast ℓ edgeListOfPair
      refine Finset.prod_congr rfl (fun i _ => ?_)
      dsimp only; split_ifs with hj
      · rfl
      · omega
    have ha_eq : edgeA ℓ = rootListLast t.1.2 := by
      unfold edgeA rootListLast ℓ edgeListOfPair
      refine Finset.prod_congr rfl (fun i _ => ?_)
      dsimp only; split_ifs with hj
      · omega
      · rfl
    have hℓ_mem : ℓ ∈ concreteEdgeLists N L d₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hD_eq], by rwa [hD_eq]⟩
    have hP_rl := physVblk_rootList_eq hP_disj hsV s.2.2
    have hQ_rl := physVblk_rootList_eq hP_disj htV t.2.2
    set m := s.1.1.1 / bandPart N L s.1.1.1
    set r := t.1.1.1 / bandPart N L t.1.1.1
    set n := t.1.1.2
    set s₂ := s.1.1.2
    have hαm := hα.1 m hαm0; have hαr := hα.1 r hαr0
    have hβn := hβ.1 n hβn0; have hβs := hβ.1 s₂ hβs0
    have hm_box : m ∈ boxM := Finset.mem_Icc.mpr ⟨by have : (0 : ℝ) < (m : ℝ) := lt_trans hM hαm.1; exact_mod_cast this,
      Nat.le_floor hαm.2.1⟩
    have hr_box : r ∈ boxM := Finset.mem_Icc.mpr ⟨by have : (0 : ℝ) < (r : ℝ) := lt_trans hM hαr.1; exact_mod_cast this,
      Nat.le_floor hαr.2.1⟩
    have hn_box : n ∈ boxN2 := Finset.mem_Icc.mpr ⟨by have : (0 : ℝ) < (n : ℝ) := lt_trans hN₂ hβn.1; exact_mod_cast this,
      Nat.le_floor hβn.2.1⟩
    have hs_box : s₂ ∈ boxN2 := Finset.mem_Icc.mpr ⟨by have : (0 : ℝ) < (s₂ : ℝ) := lt_trans hN₂ hβs.1; exact_mod_cast this,
      Nat.le_floor hβs.2.1⟩
    have hdet_eq : det2 ((s.1.1.1 : ℤ), (s.1.1.2 : ℤ)) ((t.1.1.1 : ℤ), (t.1.1.2 : ℤ)) =
        (edgeD ℓ : ℤ) * ((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) - (edgeA ℓ : ℤ) * (r : ℤ) * (s₂ : ℤ)) := by
      unfold det2
      have hP1 : s.1.1.1 = edgeD ℓ * edgeB ℓ * m := by rw [hD_eq, hb_eq]; exact hP_rl.2.2.2
      have hQ1 : t.1.1.1 = edgeD ℓ * edgeA ℓ * r := by
        have hDq : rootListD t.1.2 = edgeD ℓ := by
          rw [hD_eq]; unfold rootListD
          exact Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ((hcompat i).1 j).symm))
        rw [← hDq, ha_eq]; exact hQ_rl.2.2.2
      rw [hP1, hQ1]; push_cast; ring
    have hD_pos : 0 < edgeD ℓ := by
      have hpp := concreteEdgeList_prod_props hP_disj ℓ
      exact Nat.pos_of_ne_zero (by intro h0; rw [h0, zero_mul, zero_mul] at hpp; exact hpp.2.1.ne_zero rfl)
    have hN_dvd : (N : ℤ) ∣ ((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) - (edgeA ℓ : ℤ) * (r : ℤ) * (s₂ : ℤ)) := by
      rw [hdet_eq, ← hD_eq] at hND_dvd
      rcases hND_dvd with ⟨q, hq⟩
      refine ⟨q, mul_left_cancel₀ (by omega : (edgeD ℓ : ℤ) ≠ 0) ?_⟩
      linarith
    have ht'_eq : (det2 ((s.1.1.1 : ℤ), (s.1.1.2 : ℤ)) ((t.1.1.1 : ℤ), (t.1.1.2 : ℤ)) / (N : ℤ)) / (rootListD s.1.2 : ℤ) =
        ((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) - (edgeA ℓ : ℤ) * (r : ℤ) * (s₂ : ℤ)) / (N : ℤ) := by
      rcases hN_dvd with ⟨q, hq⟩
      have hN0 : (N : ℤ) ≠ 0 := by omega
      have hD0 : (edgeD ℓ : ℤ) ≠ 0 := by omega
      rw [hdet_eq, ← hD_eq, hq, show (edgeD ℓ : ℤ) * ((N : ℤ) * q) = (N : ℤ) * ((edgeD ℓ : ℤ) * q) by ring,
        Int.mul_ediv_cancel_left _ hN0, Int.mul_ediv_cancel_left _ hD0, Int.mul_ediv_cancel_left _ hN0]
    have hpsiA' : concretePsi0 ((edgeA ℓ : ℝ) / Y) ≠ 0 := by rw [ha_eq]; exact hpsiA
    have hpsiB' : concretePsi0 ((edgeB ℓ : ℝ) / Y) ≠ 0 := by rw [hb_eq]; exact hpsiB
    have hpsi1' : concretePsi1 (((((edgeB ℓ : ℤ) * (m : ℤ) * (n : ℤ) - (edgeA ℓ : ℤ) * (r : ℤ) * (s₂ : ℤ)) /
        (N : ℤ) : ℤ) : ℝ) / Y) ≠ 0 := by rw [← ht'_eq]; exact hpsi1
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hℓ_mem, Finset.mem_product.mpr ⟨hm_box,
      Finset.mem_product.mpr ⟨hn_box, Finset.mem_product.mpr ⟨hr_box, hs_box⟩⟩⟩⟩,
      hN_dvd, hpsiA', hpsiB', hpsi1', hαm0, hαr0, hβn0, hβs0⟩
  · -- (2) Injectivity on `LHS_idx`.
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 := Finset.mem_filter.mp hx₁
    have h2 := Finset.mem_filter.mp hx₂
    have hℓ_eq : edgeListOfPair h1.2.2.2.1 = edgeListOfPair h2.2.2.2.1 := congrArg Prod.fst heq
    have hm_eq : x₁.2.1.1.1.1 / bandPart N L x₁.2.1.1.1.1 = x₂.2.1.1.1.1 / bandPart N L x₂.2.1.1.1.1 :=
      congrArg (fun z => z.2.1) heq
    have hn_eq : x₁.2.2.1.1.2 = x₂.2.2.1.1.2 := congrArg (fun z => z.2.2.1) heq
    have hr_eq : x₁.2.2.1.1.1 / bandPart N L x₁.2.2.1.1.1 = x₂.2.2.1.1.1 / bandPart N L x₂.2.2.1.1.1 :=
      congrArg (fun z => z.2.2.2.1) heq
    have hs_eq : x₁.2.1.1.1.2 = x₂.2.1.1.1.2 := congrArg (fun z => z.2.2.2.2) heq
    have hp_eq : x₁.2.1.1.2 = x₂.2.1.1.2 := by
      apply Subtype.ext; funext i j
      have h := congrArg (fun ℓ : ConcreteEdgeList N L J => ℓ.1 i ⟨j.1, by omega⟩) hℓ_eq
      dsimp only [edgeListOfPair] at h
      rw [dif_pos j.2, dif_pos j.2] at h
      exact h
    have hq_eq : x₁.2.2.1.2 = x₂.2.2.1.2 := by
      apply Subtype.ext; funext i j
      by_cases hj : j.1 < J
      · have h := congrArg (fun ℓ : ConcreteEdgeList N L J => ℓ.1 i ⟨j.1, by omega⟩) hℓ_eq
        have hj1 : j.1 < concreteJ L + 1 := by omega
        dsimp only [edgeListOfPair] at h
        rw [dif_pos hj1, dif_pos hj1] at h
        have hc1 := (h1.2.2.2.1 i).1 ⟨j.1, hj⟩
        have hc2 := (h2.2.2.2.1 i).1 ⟨j.1, hj⟩
        exact hc1.symm.trans (h.trans hc2)
      · have hjJ : j = ⟨concreteJ L, by omega⟩ := Fin.ext (show j.1 = concreteJ L by omega)
        rw [hjJ]
        have h := congrArg (fun ℓ : ConcreteEdgeList N L J => ℓ.1 i ⟨concreteJ L + 1, by omega⟩) hℓ_eq
        dsimp only [edgeListOfPair] at h
        rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)] at h
        exact h
    have hP1_eq : x₁.2.1.1.1.1 = x₂.2.1.1.1.1 := by
      have hrl1 := (physVblk_rootList_eq hP_disj h1.2.1 x₁.2.1.2.2).2.2.2
      have hrl2 := (physVblk_rootList_eq hP_disj h2.2.1 x₂.2.1.2.2).2.2.2
      rw [hrl1, hrl2, hp_eq, hm_eq]
    have hQ1_eq : x₁.2.2.1.1.1 = x₂.2.2.1.1.1 := by
      have hrl1 := (physVblk_rootList_eq hP_disj h1.2.2.1 x₁.2.2.2.2).2.2.2
      have hrl2 := (physVblk_rootList_eq hP_disj h2.2.2.1 x₂.2.2.2.2).2.2.2
      rw [hrl1, hrl2, hq_eq, hr_eq]
    have hl_eq : x₁.1 = x₂.1 := by
      have hv1 := (Finset.mem_filter.mp h1.2.1).2
      have hv2 := (Finset.mem_filter.mp h2.2.1).2
      have hcop : Nat.Coprime x₁.2.1.1.1.1 N := hv1.2.2.2.2.2.1
      have hmod1 : ((x₁.2.1.1.1.2 : ℤ) : ZMod N) = (x₁.1 : ZMod N) * ((x₁.2.1.1.1.1 : ℤ) : ZMod N) := hv1.2.2.2.2.2.2.2.1
      have hmod2 : ((x₂.2.1.1.1.2 : ℤ) : ZMod N) = (x₂.1 : ZMod N) * ((x₂.2.1.1.1.1 : ℤ) : ZMod N) := hv2.2.2.2.2.2.2.2.1
      rw [← hs_eq, ← hP1_eq] at hmod2
      have hmul : (x₁.1 : ZMod N) * ((x₁.2.1.1.1.1 : ℕ) : ZMod N) = (x₂.1 : ZMod N) * ((x₁.2.1.1.1.1 : ℕ) : ZMod N) := by
        simpa using hmod1.symm.trans hmod2
      have hunit : IsUnit ((x₁.2.1.1.1.1 : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
      exact Units.ext (hunit.mul_right_cancel hmul)
    rcases x₁ with ⟨l₁, s₁, t₁⟩
    rcases x₂ with ⟨l₂, s₂', t₂⟩
    dsimp only at hl_eq hP1_eq hs_eq hp_eq hQ1_eq hn_eq hq_eq
    subst hl_eq
    have hs_st : s₁ = s₂' := Subtype.ext (Prod.ext (Prod.ext hP1_eq hs_eq) hp_eq)
    have ht_st : t₁ = t₂ := Subtype.ext (Prod.ext (Prod.ext hQ1_eq hn_eq) hq_eq)
    rw [hs_st, ht_st]
  · -- (3) Surjectivity onto `prop45RHSIdx`.
    exact prop45_single_dyad_surj hN2 hL hY hM hN₂ hZ_band hZ_5Y hP_disj hα hβ k
  · -- (4) Term-by-term value equality.
    intro x hx; dsimp only
    exact prop45_single_dyad_term_eq hN2 hP_disj α β k x hx

/-- Surjectivity helper for `prop45_edge_fiber_sum_eq_wN`. -/
private lemma prop45_edge_fiber_surj {N : ℕ} {L : ℝ}
    {fa fb : Fin 26 → ℕ}
    (hfa' : ∀ i : Fin 26, fa i ∈ omega27Band N L i)
    (hfb' : ∀ i : Fin 26, fb i ∈ omega27Band N L i)
    (hfab_ne : ∀ i : Fin 26, fa i ≠ fb i)
    (q : Fin 26 → Fin (concreteJ L) → ℕ)
    (hqm : ∀ i j, q i j ∈ omega27Band N L i)
    (hq_inj : ∀ i, Function.Injective (q i))
    (hq_ndvd : ∀ i j, ¬ (q i j ∣ ∏ r, fa r) ∧ ¬ (q i j ∣ ∏ r, fb r)) :
    ∃ ℓ : ConcreteEdgeList N L (concreteJ L),
      edgeA ℓ = ∏ i, fa i ∧ edgeB ℓ = ∏ i, fb i ∧
      (fun i (j : Fin (concreteJ L)) => ℓ.1 i ⟨j.1, by omega⟩) = q := by
  let ℓ_fn : Fin 26 → Fin (concreteJ L + 2) → ℕ :=
    fun i j => if h : j.1 < concreteJ L then q i ⟨j.1, h⟩ else if j.1 = concreteJ L then fb i else fa i
  let ℓ : ConcreteEdgeList N L (concreteJ L) :=
    ⟨ℓ_fn, fun i => by
      refine ⟨fun j => by dsimp only [ℓ_fn]; split_ifs <;> [exact hqm i _; exact hfb' i; exact hfa' i], fun j₁ j₂ h => ?_⟩
      dsimp only [ℓ_fn] at h
      by_cases h1 : j₁.1 < concreteJ L
      · rw [dif_pos h1] at h
        by_cases h2 : j₂.1 < concreteJ L
        · rw [dif_pos h2] at h
          exact Fin.ext (congrArg (Fin.val : Fin (concreteJ L) → ℕ) (hq_inj i h))
        · rw [dif_neg h2] at h
          by_cases h2J : j₂.1 = concreteJ L
          · rw [if_pos h2J] at h
            exact False.elim ((hq_ndvd i ⟨j₁.1, h1⟩).2 (h ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
          · rw [if_neg h2J] at h
            exact False.elim ((hq_ndvd i ⟨j₁.1, h1⟩).1 (h ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
      · rw [dif_neg h1] at h
        by_cases h2 : j₂.1 < concreteJ L
        · rw [dif_pos h2] at h
          by_cases h1J : j₁.1 = concreteJ L
          · rw [if_pos h1J] at h
            exact False.elim ((hq_ndvd i ⟨j₂.1, h2⟩).2 (h.symm ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
          · rw [if_neg h1J] at h
            exact False.elim ((hq_ndvd i ⟨j₂.1, h2⟩).1 (h.symm ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
        · rw [dif_neg h2] at h
          by_cases h1J : j₁.1 = concreteJ L <;> by_cases h2J : j₂.1 = concreteJ L
          · exact Fin.ext (by omega)
          · rw [if_pos h1J, if_neg h2J] at h; exact False.elim ((hfab_ne i) h.symm)
          · rw [if_neg h1J, if_pos h2J] at h; exact False.elim ((hfab_ne i) h)
          · exact Fin.ext (by omega)⟩
  have hA : edgeA ℓ = ∏ i, fa i := by
    unfold edgeA
    refine Finset.prod_congr rfl (fun i _ => ?_)
    change ℓ_fn i ⟨concreteJ L + 1, _⟩ = fa i
    dsimp only [ℓ_fn]
    rw [dif_neg (show ¬ (concreteJ L + 1 < concreteJ L) by omega),
        if_neg (show concreteJ L + 1 ≠ concreteJ L by omega)]
  have hB : edgeB ℓ = ∏ i, fb i := by
    unfold edgeB
    refine Finset.prod_congr rfl (fun i _ => ?_)
    change ℓ_fn i ⟨concreteJ L, _⟩ = fb i
    dsimp only [ℓ_fn]
    rw [dif_neg (lt_irrefl _), if_pos rfl]
  have hQ : (fun i (j : Fin (concreteJ L)) => ℓ.1 i ⟨j.1, by omega⟩) = q := by
    funext i j
    change ℓ_fn i ⟨j.1, _⟩ = q i j
    dsimp only [ℓ_fn]
    rw [dif_pos j.2]
  exact ⟨ℓ, hA, hB, hQ⟩

/-- Fiber sum of `(edgeD ℓ)⁻¹ * ∏ V_i^{-J}` over all `ℓ : ConcreteEdgeList` with `(edgeA ℓ, edgeB ℓ) = (a, b)`
equals the exact weight `wN_weight N L a b` for coprime marks `a, b ∈ omega27MarkSet N L`. -/
private lemma prop45_edge_fiber_sum_eq_wN {N : ℕ} {L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {a b : ℕ} (ha : a ∈ omega27MarkSet N L) (hb : b ∈ omega27MarkSet N L) (hcop : Nat.Coprime a b) :
    ∑ ℓ ∈ (Finset.univ : Finset (ConcreteEdgeList N L (concreteJ L))).filter (fun ℓ => (edgeA ℓ, edgeB ℓ) = (a, b)),
      ((edgeD ℓ : ℝ)⁻¹ * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L)) =
    wN_weight N L a b := by
  rcases Finset.mem_image.mp ha with ⟨fa, hfa, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨fb, hfb, rfl⟩
  have hfa' := Fintype.mem_piFinset.mp hfa
  have hfb' := Fintype.mem_piFinset.mp hfb
  have hfab_ne : ∀ i : Fin 26, fa i ≠ fb i := by
    intro i heq
    have hpi : Nat.Prime (fa i) := (mem_omega27Band_iff.mp (hfa' i)).1
    have hda : fa i ∣ ∏ r, fa r := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hdb : fa i ∣ ∏ r, fb r := heq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact (hpi.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left hda)) hdb
  unfold wN_weight
  rw [prod_sum_piFinset]
  refine Finset.sum_bij (fun ℓ _ => fun i j => ℓ.1 i ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    rcases Prod.mk.inj (Finset.mem_filter.mp hℓ).2 with ⟨hAe, hBe⟩
    have ha_eq : (fun i => ℓ.1 i ⟨concreteJ L + 1, by omega⟩) = fa :=
      prod_omega27Band_eq_imp hP_disj (fun i => (ℓ.2 i).1 _) hfa' hAe
    have hb_eq : (fun i => ℓ.1 i ⟨concreteJ L, by omega⟩) = fb :=
      prod_omega27Band_eq_imp hP_disj (fun i => (ℓ.2 i).1 _) hfb' hBe
    rw [Fintype.mem_piFinset]
    intro i
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => (ℓ.2 i).1 _),
      fun j₁ j₂ h => Fin.ext (congrArg (Fin.val : Fin (concreteJ L + 2) → ℕ) ((ℓ.2 i).2 h)), fun j => ⟨?_, ?_⟩⟩
    · intro hdvd
      have hp := (mem_omega27Band_iff.mp ((ℓ.2 i).1 ⟨j.1, by omega⟩)).1
      rcases (Prime.dvd_finset_prod_iff hp.prime _).mp hdvd with ⟨r, _, hqr⟩
      have hqr' := (Nat.prime_dvd_prime_iff_eq hp (mem_omega27Band_iff.mp (hfa' r)).1).mp hqr
      have hri : r = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj hne) (hfa' r) (hqr' ▸ (ℓ.2 i).1 _)
      subst r
      have hfa_i : ℓ.1 i ⟨concreteJ L + 1, by omega⟩ = fa i := congrFun ha_eq i
      have hval : j.1 = concreteJ L + 1 := congrArg Fin.val ((ℓ.2 i).2 (hqr'.trans hfa_i.symm))
      omega
    · intro hdvd
      have hp := (mem_omega27Band_iff.mp ((ℓ.2 i).1 ⟨j.1, by omega⟩)).1
      rcases (Prime.dvd_finset_prod_iff hp.prime _).mp hdvd with ⟨r, _, hqr⟩
      have hqr' := (Nat.prime_dvd_prime_iff_eq hp (mem_omega27Band_iff.mp (hfb' r)).1).mp hqr
      have hri : r = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj hne) (hfb' r) (hqr' ▸ (ℓ.2 i).1 _)
      subst r
      have hfb_i : ℓ.1 i ⟨concreteJ L, by omega⟩ = fb i := congrFun hb_eq i
      have hval : j.1 = concreteJ L := congrArg Fin.val ((ℓ.2 i).2 (hqr'.trans hfb_i.symm))
      omega
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hfun
    rcases Prod.mk.inj (Finset.mem_filter.mp hℓ₁).2 with ⟨hA1, hB1⟩
    rcases Prod.mk.inj (Finset.mem_filter.mp hℓ₂).2 with ⟨hA2, hB2⟩
    have ha1 := prod_omega27Band_eq_imp hP_disj (fun i => (ℓ₁.2 i).1 _) hfa' hA1
    have hb1 := prod_omega27Band_eq_imp hP_disj (fun i => (ℓ₁.2 i).1 _) hfb' hB1
    have ha2 := prod_omega27Band_eq_imp hP_disj (fun i => (ℓ₂.2 i).1 _) hfa' hA2
    have hb2 := prod_omega27Band_eq_imp hP_disj (fun i => (ℓ₂.2 i).1 _) hfb' hB2
    apply Subtype.ext; funext i j
    by_cases hj : j.1 < concreteJ L
    · exact congrFun (congrFun hfun i) ⟨j.1, hj⟩
    · by_cases hjJ : j.1 = concreteJ L
      · rw [show j = ⟨concreteJ L, by omega⟩ from Fin.ext hjJ]
        exact (congrFun hb1 i).trans (congrFun hb2 i).symm
      · rw [show j = ⟨concreteJ L + 1, by omega⟩ from Fin.ext (show j.1 = concreteJ L + 1 by omega)]
        exact (congrFun ha1 i).trans (congrFun ha2 i).symm
  · intro q hq
    have hq' := Fintype.mem_piFinset.mp hq
    rcases prop45_edge_fiber_surj hfa' hfb' hfab_ne q
      (fun i j => Fintype.mem_piFinset.mp (Finset.mem_filter.mp (hq' i)).1 j)
      (fun i => (Finset.mem_filter.mp (hq' i)).2.1)
      (fun i j => (Finset.mem_filter.mp (hq' i)).2.2 j) with ⟨ℓ, hA, hB, hq_eq⟩
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hA hB⟩, hq_eq⟩
  · intro ℓ _
    unfold edgeD; push_cast
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Finset.prod_inv_distrib,
      show (omega27BandMass N L i)⁻¹ ^ concreteJ L = ∏ _j : Fin (concreteJ L), (omega27BandMass N L i)⁻¹ by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => by rw [mul_inv]; ring)

/-- **Proposition 4.5(1) (`paper/main.tex` lines 687–708) — Exact `B_{d₀} / d₀` Recovery:**
summing `(σ * ∑_{l : (ZMod N)ˣ} ⟪physF k l, physT_op k l (physF k l)⟫_ℂ) / dyadD0 k` over
`k ∈ omega27Dyads L` recovers the EXACT `w_N`-weighted coprime-mark part of
`Q_Y_sgn - Q_Y_maj`! -/
theorem prop45_exact_recovery {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {M N₂ Y L Z : ℝ} (hL : 1 ≤ L) (hY : 0 < Y) (hM : 0 < M) (hN₂ : 0 < N₂)
    (hZ_band : Real.exp (2 * L ^ (0.002 : ℝ)) < Z) (hZ_5Y : 5 * Y < Z)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    {α β : ℕ → ℂ} {B : ℝ} (hα : InCoeffClass N M Z B α) (hβ : InCoeffClass N N₂ Z B β) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    ∑ k ∈ omega27Dyads L,
      ((σ : ℂ) * ∑ l : (ZMod N)ˣ,
        let f_l := ∑ P ∈ physVblk N (dyadU M Y k) (dyadV N₂ k) M N₂ L Z l,
          physCoeff N L α β P • physU N (dyadU M Y k) (dyadV N₂ k) L l P
        ⟪f_l, physT_op N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L l f_l⟫_ℂ) / ((dyadD0 k : ℝ) : ℂ) =
    (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
      ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
        if Nat.Coprime a b then ((wN_weight N L a b : ℝ) : ℂ) * markPairDiffSummand N M N₂ Y L α β a b else 0 := by
  intro σ
  have hdyad_eq : ∀ k ∈ omega27Dyads L,
      ((σ : ℂ) * ∑ l : (ZMod N)ˣ,
        let f_l := ∑ P ∈ physVblk N (dyadU M Y k) (dyadV N₂ k) M N₂ L Z l,
          physCoeff N L α β P • physU N (dyadU M Y k) (dyadV N₂ k) L l P
        ⟪f_l, physT_op N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L l f_l⟫_ℂ) / ((dyadD0 k : ℝ) : ℂ) =
      (((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
        ∑ ℓ ∈ concreteEdgeLists N L (dyadD0 k),
          (((edgeD ℓ : ℝ)⁻¹ * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L) : ℝ) : ℂ) *
            markPairDiffSummand N M N₂ Y L α β (edgeA ℓ) (edgeB ℓ) :=
    fun k _ => prop45_single_dyad_eq hN2 hL hY hM hN₂ hZ_band hZ_5Y hP_disj hα hβ k
  rw [Finset.sum_congr rfl hdyad_eq, ← Finset.mul_sum]
  congr 1
  have hdisj_dyads : Pairwise (fun k₁ k₂ : ℤ => Disjoint (concreteEdgeLists N L (dyadD0 k₁)) (concreteEdgeLists N L (dyadD0 k₂))) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    have hlo1 := (Finset.mem_filter.mp h1).2.1
    have hhi1 := (Finset.mem_filter.mp h1).2.2
    have hlo2 := (Finset.mem_filter.mp h2).2.1
    have hhi2 := (Finset.mem_filter.mp h2).2.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2le : 2 * dyadD0 k₁ ≤ dyadD0 k₂ := by
        unfold dyadD0
        have : k₁ + 1 ≤ k₂ := by omega
        calc
          2 * (2 : ℝ) ^ k₁ = (2 : ℝ) ^ (k₁ + 1) := by rw [zpow_add_one₀ (by norm_num)]; ring
          _ ≤ (2 : ℝ) ^ k₂ := zpow_le_zpow_right₀ (by norm_num) this
      linarith
    · have h2le : 2 * dyadD0 k₂ ≤ dyadD0 k₁ := by
        unfold dyadD0
        have : k₂ + 1 ≤ k₁ := by omega
        calc
          2 * (2 : ℝ) ^ k₂ = (2 : ℝ) ^ (k₂ + 1) := by rw [zpow_add_one₀ (by norm_num)]; ring
          _ ≤ (2 : ℝ) ^ k₁ := zpow_le_zpow_right₀ (by norm_num) this
      linarith
  have hbiUnion_eq : (omega27Dyads L).biUnion (fun k => concreteEdgeLists N L (dyadD0 k)) = Finset.univ := by
    ext ℓ
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    have hcov := omega27Dyads_covers_D hL (fun i j => ℓ.1 i ⟨j.1, by omega⟩) (fun i j => (ℓ.2 i).1 ⟨j.1, by omega⟩)
    rcases hcov with ⟨k, ⟨hk, hlo, hhi⟩, _⟩
    exact ⟨k, hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩⟩
  rw [← Finset.sum_biUnion (fun k₁ _ k₂ _ hne => hdisj_dyads hne), hbiUnion_eq]
  have hfib : ∀ ℓ : ConcreteEdgeList N L (concreteJ L),
      (edgeA ℓ, edgeB ℓ) ∈ (omega27MarkSet N L ×ˢ omega27MarkSet N L).filter (fun ab => Nat.Coprime ab.1 ab.2) := by
    intro ℓ
    have ha_mem : edgeA ℓ ∈ omega27MarkSet N L :=
      Finset.mem_image.mpr ⟨fun i => ℓ.1 i ⟨concreteJ L + 1, by omega⟩, Fintype.mem_piFinset.mpr (fun i => (ℓ.2 i).1 _), rfl⟩
    have hb_mem : edgeB ℓ ∈ omega27MarkSet N L :=
      Finset.mem_image.mpr ⟨fun i => ℓ.1 i ⟨concreteJ L, by omega⟩, Fintype.mem_piFinset.mpr (fun i => (ℓ.2 i).1 _), rfl⟩
    have hsq := (concreteEdgeList_prod_props hP_disj ℓ).2.1
    have hab : Nat.Coprime (edgeA ℓ) (edgeB ℓ) :=
      (Nat.coprime_of_squarefree_mul hsq).coprime_dvd_left (dvd_mul_left _ _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_mem, hb_mem⟩, hab⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun ℓ _ => hfib ℓ)]
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
  by_cases hcop : Nat.Coprime a b
  · rw [if_pos hcop, if_pos hcop]
    have hpull :
        ∑ ℓ ∈ (Finset.univ : Finset (ConcreteEdgeList N L (concreteJ L))).filter (fun ℓ => (edgeA ℓ, edgeB ℓ) = (a, b)),
          (((edgeD ℓ : ℝ)⁻¹ * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L) : ℝ) : ℂ) *
            markPairDiffSummand N M N₂ Y L α β (edgeA ℓ) (edgeB ℓ) =
        (((∑ ℓ ∈ (Finset.univ : Finset (ConcreteEdgeList N L (concreteJ L))).filter (fun ℓ => (edgeA ℓ, edgeB ℓ) = (a, b)),
          ((edgeD ℓ : ℝ)⁻¹ * ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L))) : ℝ) : ℂ) *
          markPairDiffSummand N M N₂ Y L α β a b := by
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
      have h12 := Prod.ext_iff.mp (Finset.mem_filter.mp hℓ).2
      dsimp only at h12
      rw [h12.1, h12.2]
    rw [hpull, prop45_edge_fiber_sum_eq_wN hP_disj ha hb hcop]
  · rw [if_neg hcop, if_neg hcop]

end PhysicalBlockAndRecovery

/-! ## Section 4: Exact `N`-Conjugacy Return Moment, Endpoint Norm, and One-Edge Bounds -/

section ConjugacyAndOneEdge

/-- Commutation `physPi_mat * physS_mat = physS_mat * physPi_mat` on `PhysState N U V L l`. -/
lemma physPi_comm_physS {N : ℕ} [NeZero N] (U V Y L : ℝ)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y)
    (l : (ZMod N)ˣ) :
    physPi_mat N U V Y L hP_disj hV_pos hY l * physS_mat N U V L l =
      physS_mat N U V L l * physPi_mat N U V Y L hP_disj hV_pos hY l := by
  classical
  ext s t
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single s, Finset.sum_eq_single t]
  · simp only [physPi_mat, physS_mat, true_and]
    by_cases hst : s.1.1 = t.1.1 ∧ rootListPrimes s.1.2 = rootListPrimes t.1.2
    · rw [if_pos hst]
      have hiff :
          (physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
            (Finset.mem_filter.mp s.2.1).2.2.2.2.2 ∉
            (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes s.1.2)).badSet) ↔
          (physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp t.2.1).1).1).1
            (Finset.mem_filter.mp t.2.1).2.2.2.2.2 ∉
            (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes t.1.2)).badSet) := by
        have hpos_eq : s.1.1 = t.1.1 := hst.1
        have hpr_eq : rootListPrimes s.1.2 = rootListPrimes t.1.2 := hst.2
        have hr_eq :
            physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
              (Finset.mem_filter.mp s.2.1).2.2.2.2.2 =
            physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp t.2.1).1).1).1
              (Finset.mem_filter.mp t.2.1).2.2.2.2.2 := by
          have hcongr : ∀ {P Q : ℕ × ℕ} (hPQ : P = Q) (hP1 : 1 ≤ P.1) (hQ1 : 1 ≤ Q.1)
              (hPe : InEnlargedBlock N (lamOf l) ((P.1 : ℤ), (P.2 : ℤ)))
              (hQe : InEnlargedBlock N (lamOf l) ((Q.1 : ℤ), (Q.2 : ℤ))),
              physR l hP1 hPe = physR l hQ1 hQe := by
            intro P Q hPQ; subst hPQ; intros; rfl
          exact hcongr hpos_eq _ _ _ _
        rw [hr_eq, hpr_eq]
      by_cases ht : physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp t.2.1).1).1).1
            (Finset.mem_filter.mp t.2.1).2.2.2.2.2 ∉
            (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes t.1.2)).badSet
      · rw [if_pos ht, if_pos (hiff.mpr ht), one_mul, mul_one]
      · rw [if_neg ht, if_neg (mt hiff.mp ht), zero_mul, mul_zero]
    · simp [hst]
  · intro u _ hut; simp [physPi_mat, hut]
  · intro h; exact absurd (Finset.mem_univ t) h
  · intro u _ hus; simp [physPi_mat, Ne.symm hus]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- **Relative Coordinate Geometry at a Physical Root `P = (u, v) ∈ Ω ∩ C_λ` (`Proposition 4.3`):**
constructs `g'' = !![u, c'; w_P, d'_P] ∈ SL₂(ℤ)` with `!![1, 0; lamOf l, N] * g'' = G_N(u, v)`
and proves that `z ↦ G_N(u, v) * z` is a bijection from `{z ∈ concreteZBox N U V | refPositionOK N U V z p3}`
onto `physEnlargedBlock N U V l`, preserving determinant scaling (`det(Q, Q') = N det(z, z')`),
line incidence (`p ∣ Q₁ ↔ rowLineOf p u c' = projLineOf p z`), and good-state coordinates
(`physR l Q = fract(tau'_ratio z (concreteWComp z) (c'/u))`). -/
private lemma physEnlargedBlock_G_N_coords {N : ℕ} [NeZero N] {U V : ℝ}
    (hU : 0 < U) (hV : 0 < V) (l : (ZMod N)ˣ)
    {P : ℕ × ℕ} (hP_U : U ≤ (P.1 : ℝ) ∧ (P.1 : ℝ) ≤ 16 * U) (hP_V : V ≤ (P.2 : ℝ) ∧ (P.2 : ℝ) ≤ 2 * V)
    (hu : 1 ≤ P.1) (hcop : Nat.Coprime P.1 P.2) (huN : Nat.Coprime P.1 N)
    (hPlam : ((P.2 : ℤ) : ZMod N) = (l : ZMod N) * ((P.1 : ℤ) : ZMod N)) :
    let c' : ℤ := detH_c (N : ℤ) hu hcop
    let d'' : ℤ := detH_d (N : ℤ) hu hcop
    let p3 : ℝ × ℝ × ℝ := ((P.1 : ℝ) / U, (P.2 : ℝ) / V, (c' : ℝ) / (P.1 : ℝ))
    let G_map : ℤ × ℤ → ℤ × ℤ := fun z => ((P.1 : ℤ) * z.1 + c' * z.2, (P.2 : ℤ) * z.1 + d'' * z.2)
    let w_P : ℤ := ((P.2 : ℤ) - lamOf l * (P.1 : ℤ)) / (N : ℤ)
    let d'_P : ℤ := (d'' - lamOf l * c') / (N : ℤ)
    let Z_inv : ℕ × ℕ → ℤ × ℤ := fun Q =>
      let w_Q : ℤ := ((Q.2 : ℤ) - lamOf l * (Q.1 : ℤ)) / (N : ℤ)
      (d'_P * (Q.1 : ℤ) - c' * w_Q, -w_P * (Q.1 : ℤ) + (P.1 : ℤ) * w_Q)
    -- (1) `g'' ∈ SL₂(ℤ)` and `G_map` scales determinants by `N`:
    ((P.1 : ℤ) * d'_P - c' * w_P = 1) ∧
    (∀ z z' : ℤ × ℤ, det2 (G_map z) (G_map z') = (N : ℤ) * det2 z z') ∧
    -- (2) `Z_inv` maps `physEnlargedBlock N U V l` into `{z ∈ concreteZBox N U V | refPositionOK N U V z p3}`
    --     with `G_map (Z_inv Q) = Q`, `Z_inv P = (1, 0)`, and `physR l Q = fract(tau'_ratio (Z_inv Q) (concreteWComp (Z_inv Q)) (c'/P.1))`:
    (∀ Q (hQ : Q ∈ physEnlargedBlock N U V l),
      Z_inv Q ∈ concreteZBox N U V ∧
      refPositionOK (N : ℝ) U V (Z_inv Q) p3 ∧
      G_map (Z_inv Q) = ((Q.1 : ℤ), (Q.2 : ℤ)) ∧
      physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hQ).1).1).1
        (Finset.mem_filter.mp hQ).2.2.2.2.2 =
        Int.fract (tau'_ratio (Z_inv Q) (concreteWComp (Z_inv Q)) ((c' : ℝ) / (P.1 : ℝ)))) ∧
    (Z_inv P = (1, 0)) ∧
    -- (3) Conversely, every `z ∈ concreteZBox N U V` with `refPositionOK N U V z p3` has positive `G_map z`
    --     lying in `physEnlargedBlock N U V l` with `Z_inv (G_map z).toNat = z`!
    (∀ z ∈ concreteZBox N U V, refPositionOK (N : ℝ) U V z p3 →
      0 < (G_map z).1 ∧ 0 < (G_map z).2 ∧
      ((G_map z).1.toNat, (G_map z).2.toNat) ∈ physEnlargedBlock N U V l ∧
      Z_inv ((G_map z).1.toNat, (G_map z).2.toNat) = z) := by
  intro c' d'' p3 G_map w_P d'_P Z_inv
  have hN_pos : 0 < N := NeZero.pos N
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have hspec := detHCompletion_spec (N : ℤ) hu hcop
  have hc'_lo : 0 ≤ c' := hspec.1
  have hc'_hi : c' < (P.1 : ℤ) := hspec.2.1
  have hdet_G : (P.1 : ℤ) * d'' - c' * (P.2 : ℤ) = (N : ℤ) := hspec.2.2.2.1
  have hP_dvd : (N : ℤ) ∣ ((P.2 : ℤ) - lamOf l * (P.1 : ℤ)) := (dvd_sub_lamOf_iff l P.1 P.2).mpr hPlam
  have hwP_eq : (P.2 : ℤ) = lamOf l * (P.1 : ℤ) + (N : ℤ) * w_P := by
    have := Int.mul_ediv_cancel' hP_dvd; dsimp only [w_P]; omega
  have hd''_dvd : (N : ℤ) ∣ (d'' - lamOf l * c') := by
    have hmul : (P.1 : ℤ) * (d'' - lamOf l * c') = (N : ℤ) * (1 + c' * w_P) := by
      rw [hwP_eq] at hdet_G; linarith
    have hcop_z : IsCoprime (N : ℤ) (P.1 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; simpa [Int.gcd] using huN
    exact hcop_z.dvd_of_dvd_mul_left ⟨1 + c' * w_P, hmul⟩
  have hd'_eq : d'' = lamOf l * c' + (N : ℤ) * d'_P := by
    have := Int.mul_ediv_cancel' hd''_dvd; dsimp only [d'_P]; omega
  have hdet_g'' : (P.1 : ℤ) * d'_P - c' * w_P = 1 := by
    apply mul_left_cancel₀ hN0
    have : (N : ℤ) * ((P.1 : ℤ) * d'_P - c' * w_P) = (P.1 : ℤ) * d'' - c' * (P.2 : ℤ) := by
      rw [hwP_eq, hd'_eq]; ring
    rw [this, hdet_G, mul_one]
  have hdet_scale : ∀ z z' : ℤ × ℤ, det2 (G_map z) (G_map z') = (N : ℤ) * det2 z z' := by
    intro z z'; unfold det2 G_map
    have : ((P.1 : ℤ) * z.1 + c' * z.2) * ((P.2 : ℤ) * z'.1 + d'' * z'.2) -
        ((P.2 : ℤ) * z.1 + d'' * z.2) * ((P.1 : ℤ) * z'.1 + c' * z'.2) =
        ((P.1 : ℤ) * d'' - c' * (P.2 : ℤ)) * (z.1 * z'.2 - z.2 * z'.1) := by ring
    rw [this, hdet_G]
  have hP1_pos_r : (0 : ℝ) < (P.1 : ℝ) := by exact_mod_cast hu
  have hr'_range : 0 ≤ (c' : ℝ) / (P.1 : ℝ) ∧ (c' : ℝ) / (P.1 : ℝ) ≤ 1 := by
    refine ⟨div_nonneg (by exact_mod_cast hc'_lo) (le_of_lt hP1_pos_r),
      (div_le_one hP1_pos_r).mpr (by exact_mod_cast le_of_lt hc'_hi)⟩
  have hG_real : ∀ z : ℤ × ℤ,
      ((G_map z).1 : ℝ) = (P.1 : ℝ) * tau' ((c' : ℝ) / (P.1 : ℝ)) z ∧
      ((G_map z).2 : ℝ) = (P.2 : ℝ) * tau' ((c' : ℝ) / (P.1 : ℝ)) z + (N : ℝ) * (z.2 : ℝ) / (P.1 : ℝ) := by
    intro z; dsimp only [G_map]; unfold tau'; push_cast
    have hd''_r : (d'' : ℝ) = ((P.2 : ℝ) * (c' : ℝ) + (N : ℝ)) / (P.1 : ℝ) := by
      have : (P.1 : ℝ) * (d'' : ℝ) = (P.2 : ℝ) * (c' : ℝ) + (N : ℝ) := by exact_mod_cast (show (P.1 : ℤ) * d'' = (P.2 : ℤ) * c' + (N : ℤ) by linarith)
      exact (eq_div_iff (ne_of_gt hP1_pos_r)).mpr (by linarith)
    constructor
    · field_simp [ne_of_gt hP1_pos_r]
    · rw [hd''_r]; field_simp [ne_of_gt hP1_pos_r]; ring
  have href_iff : ∀ z : ℤ × ℤ,
      refPositionOK (N : ℝ) U V z p3 ↔
        (U ≤ ((G_map z).1 : ℝ) ∧ ((G_map z).1 : ℝ) ≤ 16 * U) ∧
        (V ≤ ((G_map z).2 : ℝ) ∧ ((G_map z).2 : ℝ) ≤ 2 * V) := by
    intro z
    unfold refPositionOK
    dsimp only [p3]
    have h1 : U * ((P.1 : ℝ) / U) = (P.1 : ℝ) := mul_div_cancel₀ _ (ne_of_gt hU)
    have h2 : V * ((P.2 : ℝ) / V) = (P.2 : ℝ) := mul_div_cancel₀ _ (ne_of_gt hV)
    rw [h1, h2, (hG_real z).1, (hG_real z).2]
  have hZP : Z_inv P = (1, 0) := by
    dsimp only [Z_inv]
    change (d'_P * (P.1 : ℤ) - c' * w_P, -w_P * (P.1 : ℤ) + (P.1 : ℤ) * w_P) = (1, 0)
    exact Prod.ext (by linarith [hdet_g'']) (by ring)
  -- (2) Forward direction `Q ∈ physEnlargedBlock → ...`
  have hfwd : ∀ Q (hQ : Q ∈ physEnlargedBlock N U V l),
      Z_inv Q ∈ concreteZBox N U V ∧
      refPositionOK (N : ℝ) U V (Z_inv Q) p3 ∧
      G_map (Z_inv Q) = ((Q.1 : ℤ), (Q.2 : ℤ)) ∧
      physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hQ).1).1).1
        (Finset.mem_filter.mp hQ).2.2.2.2.2 =
        Int.fract (tau'_ratio (Z_inv Q) (concreteWComp (Z_inv Q)) ((c' : ℝ) / (P.1 : ℝ))) := by
    intro Q hQ
    have hQf := Finset.mem_filter.mp hQ
    have hQ1_pos : 1 ≤ Q.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hQf.1).1).1
    have hQ_U : U ≤ (Q.1 : ℝ) ∧ (Q.1 : ℝ) ≤ 16 * U := ⟨hQf.2.1, hQf.2.2.1⟩
    have hQ_V : V ≤ (Q.2 : ℝ) ∧ (Q.2 : ℝ) ≤ 2 * V := ⟨hQf.2.2.2.1, hQf.2.2.2.2.1⟩
    have hQ_enl : InEnlargedBlock N (lamOf l) ((Q.1 : ℤ), (Q.2 : ℤ)) := hQf.2.2.2.2.2
    set w_Q : ℤ := ((Q.2 : ℤ) - lamOf l * (Q.1 : ℤ)) / (N : ℤ)
    have hwQ_eq : (Q.2 : ℤ) = lamOf l * (Q.1 : ℤ) + (N : ℤ) * w_Q := by
      have := Int.mul_ediv_cancel' hQ_enl.1; dsimp only [w_Q]; linarith
    have hG_inv : G_map (Z_inv Q) = ((Q.1 : ℤ), (Q.2 : ℤ)) := by
      dsimp only [G_map, Z_inv]
      apply Prod.ext
      · have : (P.1 : ℤ) * (d'_P * (Q.1 : ℤ) - c' * w_Q) + c' * (-w_P * (Q.1 : ℤ) + (P.1 : ℤ) * w_Q) =
            ((P.1 : ℤ) * d'_P - c' * w_P) * (Q.1 : ℤ) := by ring
        rw [this, hdet_g'', one_mul]
      · have : (P.2 : ℤ) * (d'_P * (Q.1 : ℤ) - c' * w_Q) + d'' * (-w_P * (Q.1 : ℤ) + (P.1 : ℤ) * w_Q) =
            ((P.1 : ℤ) * d'_P - c' * w_P) * (lamOf l * (Q.1 : ℤ) + (N : ℤ) * w_Q) := by
          rw [hwP_eq, hd'_eq]; ring
        rw [this, hdet_g'', one_mul, ← hwQ_eq]
    have href : refPositionOK (N : ℝ) U V (Z_inv Q) p3 := by
      rw [href_iff, hG_inv]; exact ⟨hQ_U, hQ_V⟩
    have hprim_z : Int.gcd (Z_inv Q).1 (Z_inv Q).2 = 1 := by
      apply Nat.eq_one_of_dvd_one
      rw [← hQ_enl.2]
      apply Nat.dvd_gcd
      · have h1 : (Q.1 : ℤ) = (P.1 : ℤ) * (Z_inv Q).1 + c' * (Z_inv Q).2 := (congrArg Prod.fst hG_inv).symm
        have hd1 : ((Int.gcd (Z_inv Q).1 (Z_inv Q).2 : ℕ) : ℤ) ∣ (Z_inv Q).1 := Int.gcd_dvd_left _ _
        have hd2 : ((Int.gcd (Z_inv Q).1 (Z_inv Q).2 : ℕ) : ℤ) ∣ (Z_inv Q).2 := Int.gcd_dvd_right _ _
        exact Int.natCast_dvd.mp (h1 ▸ dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _))
      · have h2 : w_Q = w_P * (Z_inv Q).1 + d'_P * (Z_inv Q).2 := by
          dsimp only [Z_inv]
          have : w_P * (d'_P * (Q.1 : ℤ) - c' * w_Q) + d'_P * (-w_P * (Q.1 : ℤ) + (P.1 : ℤ) * w_Q) =
              ((P.1 : ℤ) * d'_P - c' * w_P) * w_Q := by ring
          rw [this, hdet_g'', one_mul]
        have hd1 : ((Int.gcd (Z_inv Q).1 (Z_inv Q).2 : ℕ) : ℤ) ∣ (Z_inv Q).1 := Int.gcd_dvd_left _ _
        have hd2 : ((Int.gcd (Z_inv Q).1 (Z_inv Q).2 : ℕ) : ℤ) ∣ (Z_inv Q).2 := Int.gcd_dvd_right _ _
        have hd_wQ : ((Int.gcd (Z_inv Q).1 (Z_inv Q).2 : ℕ) : ℤ) ∣ w_Q :=
          h2 ▸ dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
        exact Int.natCast_dvd.mp hd_wQ
    have hZbox : Z_inv Q ∈ concreteZBox N U V := by
      have hcb := cG_N_coord_bounds (by exact_mod_cast hN_pos : (0 : ℝ) < (N : ℝ)) hU hV hP_U hP_V hr'_range
        (by rw [← (hG_real (Z_inv Q)).1, hG_inv]; exact hQ_U)
        (by rw [← (hG_real (Z_inv Q)).2, hG_inv]; exact hQ_V)
      have hk_le : |(Z_inv Q).2| ≤ (Nat.floor (544 * U * V / (N : ℝ)) : ℤ) := by
        have hnat : (Z_inv Q).2.natAbs ≤ Nat.floor (544 * U * V / (N : ℝ)) := by
          apply Nat.le_floor
          have h1 : (((Z_inv Q).2.natAbs : ℕ) : ℝ) = |((Z_inv Q).2 : ℝ)| := by
            have h2 : (((Z_inv Q).2.natAbs : ℕ) : ℤ) = |(Z_inv Q).2| := by
              cases abs_cases (Z_inv Q).2 with | inl h => rw [h.1]; omega | inr h => rw [h.1]; omega
            have h3 : ((((Z_inv Q).2.natAbs : ℕ) : ℤ) : ℝ) = ((|(Z_inv Q).2| : ℤ) : ℝ) :=
              congrArg (Int.cast : ℤ → ℝ) h2
            rw [← Int.cast_natCast, h3, Int.cast_abs]
          rw [h1]; exact hcb.2.1
        have h2 : |(Z_inv Q).2| = (((Z_inv Q).2.natAbs : ℕ) : ℤ) := by
          cases abs_cases (Z_inv Q).2 with | inl h => rw [h.1]; omega | inr h => rw [h.1]; omega
        rw [h2]; exact_mod_cast hnat
      have hh_le : |(Z_inv Q).1| ≤ 16 + (Nat.floor (544 * U * V / (N : ℝ)) : ℤ) := by
        have h1 : |((Z_inv Q).1 : ℝ)| ≤ 16 + |((Z_inv Q).2 : ℝ)| := hcb.2.2
        have h1_z : |(Z_inv Q).1| ≤ 16 + |(Z_inv Q).2| := by
          have h2 : ((|(Z_inv Q).1| : ℤ) : ℝ) ≤ ((16 + |(Z_inv Q).2| : ℤ) : ℝ) := by
            simpa only [Int.cast_add, Int.cast_ofNat, Int.cast_abs] using h1
          exact_mod_cast h2
        omega
      unfold concreteZBox
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hh_le),
        Finset.mem_Icc.mpr (abs_le.mp hk_le)⟩, hprim_z⟩
    -- Good-state coordinate equality `physR l Q = fract(tau'_ratio (Z_inv Q) (concreteWComp (Z_inv Q)) (c'/P.1))`!
    have hgood_r : physR l hQ1_pos hQ_enl =
        Int.fract (tau'_ratio (Z_inv Q) (concreteWComp (Z_inv Q)) ((c' : ℝ) / (P.1 : ℝ))) := by
      let Wz := concreteWComp (Z_inv Q)
      have hw_det : det2 (Z_inv Q) Wz = 1 := det2_concreteWComp hprim_z
      let c_raw : ℤ := (P.1 : ℤ) * Wz.1 + c' * Wz.2
      let d_raw : ℤ := w_P * Wz.1 + d'_P * Wz.2
      have hdet_raw : (Q.1 : ℤ) * d_raw - w_Q * c_raw = 1 := by
        have hQ1_z : (Q.1 : ℤ) = (P.1 : ℤ) * (Z_inv Q).1 + c' * (Z_inv Q).2 := (congrArg Prod.fst hG_inv).symm
        have hwQ_z : w_Q = w_P * (Z_inv Q).1 + d'_P * (Z_inv Q).2 := by
          dsimp only [Z_inv]
          have : w_P * (d'_P * (Q.1 : ℤ) - c' * w_Q) + d'_P * (-w_P * (Q.1 : ℤ) + (P.1 : ℤ) * w_Q) =
              ((P.1 : ℤ) * d'_P - c' * w_P) * w_Q := by ring
          rw [this, hdet_g'', one_mul]
        rw [hQ1_z, hwQ_z]
        have : ((P.1 : ℤ) * (Z_inv Q).1 + c' * (Z_inv Q).2) * (w_P * Wz.1 + d'_P * Wz.2) -
            (w_P * (Z_inv Q).1 + d'_P * (Z_inv Q).2) * ((P.1 : ℤ) * Wz.1 + c' * Wz.2) =
            ((P.1 : ℤ) * d'_P - c' * w_P) * det2 (Z_inv Q) Wz := by unfold det2; ring
        rw [this, hdet_g'', hw_det, mul_one]
      have hratio_eq : tau'_ratio (Z_inv Q) Wz ((c' : ℝ) / (P.1 : ℝ)) = (c_raw : ℝ) / (Q.1 : ℝ) := by
        unfold tau'_ratio
        have hnum : (c_raw : ℝ) = (P.1 : ℝ) * tau' ((c' : ℝ) / (P.1 : ℝ)) Wz := by
          dsimp only [c_raw]; unfold tau'; push_cast; field_simp [ne_of_gt hP1_pos_r]
        have hden : (Q.1 : ℝ) = (P.1 : ℝ) * tau' ((c' : ℝ) / (P.1 : ℝ)) (Z_inv Q) := by
          have := (hG_real (Z_inv Q)).1; rw [hG_inv] at this; exact this
        rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt hP1_pos_r)]
      rw [hratio_eq]
      exact ((physC_spec l hQ1_pos hQ_enl).2.2.2 c_raw d_raw hdet_raw).symm
    exact ⟨hZbox, href, hG_inv, hgood_r⟩
  -- (3) Backward direction `z ∈ concreteZBox ∧ refPositionOK → G_map z ∈ physEnlargedBlock`!
  have hbwd : ∀ z ∈ concreteZBox N U V, refPositionOK (N : ℝ) U V z p3 →
      0 < (G_map z).1 ∧ 0 < (G_map z).2 ∧
      ((G_map z).1.toNat, (G_map z).2.toNat) ∈ physEnlargedBlock N U V l ∧
      Z_inv ((G_map z).1.toNat, (G_map z).2.toNat) = z := by
    intro z hz href
    have hprim_z : Int.gcd z.1 z.2 = 1 := (Finset.mem_filter.mp hz).2
    have hbox := (href_iff z).mp href
    have h1_pos_r : (0 : ℝ) < ((G_map z).1 : ℝ) := lt_of_lt_of_le hU hbox.1.1
    have h2_pos_r : (0 : ℝ) < ((G_map z).2 : ℝ) := lt_of_lt_of_le hV hbox.2.1
    have h1_pos : 0 < (G_map z).1 := by exact_mod_cast h1_pos_r
    have h2_pos : 0 < (G_map z).2 := by exact_mod_cast h2_pos_r
    set Q : ℕ × ℕ := ((G_map z).1.toNat, (G_map z).2.toNat)
    have hQ1 : (Q.1 : ℤ) = (G_map z).1 := Int.toNat_of_nonneg (le_of_lt h1_pos)
    have hQ2 : (Q.2 : ℤ) = (G_map z).2 := Int.toNat_of_nonneg (le_of_lt h2_pos)
    have hQ_enl : InEnlargedBlock N (lamOf l) ((Q.1 : ℤ), (Q.2 : ℤ)) := by
      have hw : (Q.2 : ℤ) - lamOf l * (Q.1 : ℤ) = (N : ℤ) * (w_P * z.1 + d'_P * z.2) := by
        rw [hQ1, hQ2]; dsimp only [G_map]; rw [hwP_eq, hd'_eq]; ring
      refine ⟨⟨w_P * z.1 + d'_P * z.2, hw⟩, ?_⟩
      rw [hw, Int.mul_ediv_cancel_left _ hN0]
      apply Nat.eq_one_of_dvd_one
      rw [← hprim_z]
      apply Nat.dvd_gcd
      · set g := Int.gcd (Q.1 : ℤ) (w_P * z.1 + d'_P * z.2)
        have hd1 : (g : ℤ) ∣ (Q.1 : ℤ) := Int.gcd_dvd_left _ _
        have hd2 : (g : ℤ) ∣ (w_P * z.1 + d'_P * z.2) := Int.gcd_dvd_right _ _
        have hz1 : z.1 = d'_P * (Q.1 : ℤ) - c' * (w_P * z.1 + d'_P * z.2) := by
          rw [hQ1]; dsimp only [G_map]
          have : d'_P * ((P.1 : ℤ) * z.1 + c' * z.2) - c' * (w_P * z.1 + d'_P * z.2) =
              ((P.1 : ℤ) * d'_P - c' * w_P) * z.1 := by ring
          rw [this, hdet_g'', one_mul]
        have hdz1 : (g : ℤ) ∣ z.1 := by
          rw [hz1]; exact dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
        exact Int.natCast_dvd.mp hdz1
      · set g := Int.gcd (Q.1 : ℤ) (w_P * z.1 + d'_P * z.2)
        have hd1 : (g : ℤ) ∣ (Q.1 : ℤ) := Int.gcd_dvd_left _ _
        have hd2 : (g : ℤ) ∣ (w_P * z.1 + d'_P * z.2) := Int.gcd_dvd_right _ _
        have hz2 : z.2 = -w_P * (Q.1 : ℤ) + (P.1 : ℤ) * (w_P * z.1 + d'_P * z.2) := by
          rw [hQ1]; dsimp only [G_map]
          have : -w_P * ((P.1 : ℤ) * z.1 + c' * z.2) + (P.1 : ℤ) * (w_P * z.1 + d'_P * z.2) =
              ((P.1 : ℤ) * d'_P - c' * w_P) * z.2 := by ring
          rw [this, hdet_g'', one_mul]
        have hdz2 : (g : ℤ) ∣ z.2 := by
          rw [hz2]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
        exact Int.natCast_dvd.mp hdz2
    have hQ1_r : (Q.1 : ℝ) = ((G_map z).1 : ℝ) := by exact_mod_cast hQ1
    have hQ2_r : (Q.2 : ℝ) = ((G_map z).2 : ℝ) := by exact_mod_cast hQ2
    have hQ_mem : Q ∈ physEnlargedBlock N U V l :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor (hQ1_r ▸ hbox.1.2)⟩,
        Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor (hQ2_r ▸ hbox.2.2)⟩⟩,
        hQ1_r ▸ hbox.1.1, hQ1_r ▸ hbox.1.2, hQ2_r ▸ hbox.2.1, hQ2_r ▸ hbox.2.2, hQ_enl⟩
    have hZ_back : Z_inv Q = z := by
      have hw : (Q.2 : ℤ) - lamOf l * (Q.1 : ℤ) = (N : ℤ) * (w_P * z.1 + d'_P * z.2) := by
        rw [hQ1, hQ2]; dsimp only [G_map]; rw [hwP_eq, hd'_eq]; ring
      dsimp only [Z_inv]
      rw [hw, Int.mul_ediv_cancel_left _ hN0, hQ1]
      dsimp only [G_map]
      apply Prod.ext
      · have : d'_P * ((P.1 : ℤ) * z.1 + c' * z.2) - c' * (w_P * z.1 + d'_P * z.2) =
            ((P.1 : ℤ) * d'_P - c' * w_P) * z.1 := by ring
        rw [this, hdet_g'', one_mul]
      · have : -w_P * ((P.1 : ℤ) * z.1 + c' * z.2) + (P.1 : ℤ) * (w_P * z.1 + d'_P * z.2) =
            ((P.1 : ℤ) * d'_P - c' * w_P) * z.2 := by ring
        rw [this, hdet_g'', one_mul]
    exact ⟨h1_pos, h2_pos, hQ_mem, hZ_back⟩
  exact ⟨hdet_g'', hdet_scale, hfwd, hZP, hbwd⟩

/-- Helper: if an injection `ι : α → β` preserves all entries of a matrix `A` on `range ι`,
and every entry of `B` outside `range ι × range ι` is `0`, then for `R ≥ 1` the `R`-th return
moment of a fiber indicator vector supported on `ι(F_α)` (with any extra vertices outside `range ι`
having zero rows/columns in `B`) is IDENTICAL! -/
private lemma moment_eq_of_active_matrix_embedding {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ι : α → β) (hι : Function.Injective ι)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (hmatch : ∀ s t : α, B (ι s) (ι t) = A s t)
    (hzero : ∀ b₁ b₂ : β, (b₁ ∉ Set.range ι ∨ b₂ ∉ Set.range ι) → B b₁ b₂ = 0)
    (Fα : Finset α) (Fβ : Finset β)
    (hF_sub : Fα.image ι ⊆ Fβ)
    (hF_extra : ∀ b ∈ Fβ, b ∉ Fα.image ι → b ∉ Set.range ι)
    {R : ℕ} (hR : 1 ≤ R) :
    ⟪rootVector Fα, ((A.toEuclideanLin ∘ₗ A.toEuclideanLin.adjoint) ^ R) (rootVector Fα)⟫_ℂ =
    ⟪rootVector Fβ, ((B.toEuclideanLin ∘ₗ B.toEuclideanLin.adjoint) ^ R) (rootVector Fβ)⟫_ℂ := by
  classical
  have hL := weighted_fiber_moment_eq_closedWalks (1 : ℝ) Fα A R
  have hR' := weighted_fiber_moment_eq_closedWalks (1 : ℝ) Fβ B R
  simp only [Complex.ofReal_one, one_mul] at hL hR'
  rw [hL, hR']
  -- Restrict the RHS sum to closed walks whose vertices ALL lie in `Set.range ι` (and endpoints in `Fα.image ι`).
  let Wα := (Finset.univ : Finset (Fin (2 * R + 1) → α)).filter (fun γ => γ 0 ∈ Fα ∧ γ (Fin.last (2 * R)) ∈ Fα)
  let Wβ := (Finset.univ : Finset (Fin (2 * R + 1) → β)).filter (fun γ => γ 0 ∈ Fβ ∧ γ (Fin.last (2 * R)) ∈ Fβ)
  let Wβ_act := Wβ.filter (fun γ => ∀ j : Fin (2 * R + 1), γ j ∈ Set.range ι)
  have hRHS_filt :
      ∑ γ ∈ Wβ, (∏ m : Fin R, B (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
        star (B (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩))) =
      ∑ γ ∈ Wβ_act, (∏ m : Fin R, B (γ ⟨2 * m.1, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩) *
        star (B (γ ⟨2 * m.1 + 2, by omega⟩) (γ ⟨2 * m.1 + 1, by omega⟩))) := by
    symm; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    by_cases hall : ∀ j : Fin (2 * R + 1), γ j ∈ Set.range ι
    · rw [if_pos hall]
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨j, hj⟩
      symm
      by_cases hlast : j.1 = 2 * R
      · let m₀ : Fin R := ⟨R - 1, by omega⟩
        have hm0 : B (γ ⟨2 * m₀.1, by omega⟩) (γ ⟨2 * m₀.1 + 1, by omega⟩) *
            star (B (γ ⟨2 * m₀.1 + 2, by omega⟩) (γ ⟨2 * m₀.1 + 1, by omega⟩)) = 0 := by
          have hidx : (⟨2 * m₀.1 + 2, by omega⟩ : Fin (2 * R + 1)) = j := Fin.ext (by dsimp [m₀]; omega)
          rw [hidx, hzero _ _ (Or.inl hj), star_zero, mul_zero]
        exact Finset.prod_eq_zero (Finset.mem_univ m₀) hm0
      · let m₀ : Fin R := ⟨j.1 / 2, by omega⟩
        have hm0 : B (γ ⟨2 * m₀.1, by omega⟩) (γ ⟨2 * m₀.1 + 1, by omega⟩) *
            star (B (γ ⟨2 * m₀.1 + 2, by omega⟩) (γ ⟨2 * m₀.1 + 1, by omega⟩)) = 0 := by
          by_cases heven : j.1 % 2 = 0
          · have hidx : (⟨2 * m₀.1, by omega⟩ : Fin (2 * R + 1)) = j := Fin.ext (by dsimp [m₀]; omega)
            rw [hidx, hzero _ _ (Or.inl hj), zero_mul]
          · have hidx : (⟨2 * m₀.1 + 1, by omega⟩ : Fin (2 * R + 1)) = j := Fin.ext (by dsimp [m₀]; omega)
            rw [hidx, hzero _ _ (Or.inr hj), zero_mul]
        exact Finset.prod_eq_zero (Finset.mem_univ m₀) hm0
  rw [hRHS_filt]
  refine Finset.sum_bij (fun γ _ => fun j => ι (γ j)) ?_ ?_ ?_ ?_
  · intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨_, h0, hlast⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hF_sub (Finset.mem_image_of_mem ι h0), hF_sub (Finset.mem_image_of_mem ι hlast)⟩,
      fun j => ⟨γ j, rfl⟩⟩
  · intro γ₁ _ γ₂ _ h; funext j; exact hι (congrFun h j)
  · intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hW, hall⟩
    rcases Finset.mem_filter.mp hW with ⟨_, h0, hlast⟩
    let γα : Fin (2 * R + 1) → α := fun j => Classical.choose (hall j)
    have hγα_eq : ∀ j, ι (γα j) = γ j := fun j => Classical.choose_spec (hall j)
    have h0_α : γα 0 ∈ Fα := by
      have hmem : γ 0 ∈ Fα.image ι := by
        by_contra hnot; exact hF_extra (γ 0) h0 hnot (hall 0)
      rcases Finset.mem_image.mp hmem with ⟨a, ha, haeq⟩
      have : γα 0 = a := hι ((hγα_eq 0).trans haeq.symm)
      rwa [this]
    have hlast_α : γα (Fin.last (2 * R)) ∈ Fα := by
      have hmem : γ (Fin.last (2 * R)) ∈ Fα.image ι := by
        by_contra hnot; exact hF_extra _ hlast hnot (hall (Fin.last (2 * R)))
      rcases Finset.mem_image.mp hmem with ⟨a, ha, haeq⟩
      have : γα (Fin.last (2 * R)) = a := hι ((hγα_eq (Fin.last (2 * R))).trans haeq.symm)
      rwa [this]
    exact ⟨γα, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_α, hlast_α⟩, funext hγα_eq⟩
  · intro γ _
    refine Finset.prod_congr rfl (fun m _ => by rw [hmatch, hmatch])

/-- Helper: `(physPi_mat * M * physPi_mat) s t = if Pr s ∧ Pr t then M s t else 0`. -/
private lemma phys_Pi_sandwich_entry {N : ℕ} [NeZero N] {U V Y L : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y)
    (l : (ZMod N)ˣ) (M : Matrix (PhysState N U V L l) (PhysState N U V L l) ℂ)
    (s t : PhysState N U V L l) :
    (physPi_mat N U V Y L hP_disj hV_pos hY l * M * physPi_mat N U V Y L hP_disj hV_pos hY l) s t =
      if (physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
            (Finset.mem_filter.mp s.2.1).2.2.2.2.2 ∉
            (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes s.1.2)).badSet) ∧
         (physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp t.2.1).1).1).1
            (Finset.mem_filter.mp t.2.1).2.2.2.2.2 ∉
            (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes t.1.2)).badSet) then
        M s t
      else 0 := by
  let Pr : PhysState N U V L l → Prop := fun u =>
    physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp u.2.1).1).1).1
      (Finset.mem_filter.mp u.2.1).2.2.2.2.2 ∉
      (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes u.1.2)).badSet
  have hdiagL : ∀ (M' : Matrix (PhysState N U V L l) (PhysState N U V L l) ℂ) (a b),
      (physPi_mat N U V Y L hP_disj hV_pos hY l * M') a b = if Pr a then M' a b else 0 := by
    intro M' a b; rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · change (if a = a ∧ Pr a then (1 : ℂ) else 0) * M' a b = _
      by_cases hP : Pr a <;> simp [hP]
    · intro u _ hua; simp [physPi_mat, Ne.symm hua]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hdiagR : ∀ (M' : Matrix (PhysState N U V L l) (PhysState N U V L l) ℂ) (a b),
      (M' * physPi_mat N U V Y L hP_disj hV_pos hY l) a b = if Pr b then M' a b else 0 := by
    intro M' a b; rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · change M' a b * (if b = b ∧ Pr b then (1 : ℂ) else 0) = _
      by_cases hP : Pr b <;> simp [hP]
    · intro u _ hub; simp [physPi_mat, hub]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [Matrix.mul_assoc, hdiagL, hdiagR]
  change (if Pr s then if Pr t then M s t else 0 else 0) = if Pr s ∧ Pr t then M s t else 0
  by_cases h1 : Pr s <;> by_cases h2 : Pr t <;> simp [h1, h2]

/-- Helper: `(physS_mat * physT_mat * physS_mat) s t` equals the `((J+1)!^26)^{-2}`-averaged sum
over the permutation group `DyadOperatorData.PermK 26 (concreteJ L)` acting on root lists. -/
private lemma phys_STS_entry_eq {N : ℕ} [NeZero N] {U V d₀ Y L : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd0 : 0 < d₀) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (l : (ZMod N)ˣ) (s t : PhysState N U V L l) :
    let actState (x : PhysState N U V L l) (σp : DyadOperatorData.PermK 26 (concreteJ L)) : PhysState N U V L l :=
      ⟨(x.1.1, ⟨fun i j => x.1.2.1 i (σp i j), fun i =>
        ⟨fun j => (x.1.2.2 i).1 (σp i j), (x.1.2.2 i).2.comp (σp i).injective⟩⟩),
        ⟨x.2.1, fun i j => x.2.2 i (σp i j)⟩⟩
    (physS_mat N U V L l * physT_mat N U V d₀ Y L l * physS_mat N U V L l) s t =
    ((((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ ^ 2 : ℝ)) : ℂ) *
      ∑ σ₁ : DyadOperatorData.PermK 26 (concreteJ L), ∑ σ₂ : DyadOperatorData.PermK 26 (concreteJ L),
        physT_mat N U V d₀ Y L l (actState s σ₁) (actState t σ₂) := by
  intro actState
  let D := concreteOmega27Dyad N (NeZero.pos N) U V d₀ Y L hU hV hd0 hY hP_disj hV_pos
  let eList : ConcreteRootList N L (concreteJ L) ≃ D.PrimeList :=
    { toFun := fun p => ⟨fun i j => ⟨p.1 i j, (p.2 i).1 j⟩, fun i j₁ j₂ h => (p.2 i).2 (congrArg Subtype.val h)⟩
      invFun := fun q => ⟨fun i j => (q.1 i j).1, fun i => ⟨fun j => (q.1 i j).2, fun j₁ j₂ h => q.2 i (Subtype.ext h)⟩⟩
      left_inv := fun p => by apply Subtype.ext; funext i j; rfl
      right_inv := fun q => by apply Subtype.ext; funext i j; exact Subtype.ext rfl }
  have hprimes_eq : ∀ p : ConcreteRootList N L (concreteJ L), D.primesOf (eList p) = rootListPrimes p := by
    intro p; ext q; simp [DyadOperatorData.primesOf, rootListPrimes, eList]
  have horb : ∀ x : PhysState N U V L l,
      (Finset.univ : Finset (PhysState N U V L l)).filter
        (fun u => u.1.1 = x.1.1 ∧ rootListPrimes u.1.2 = rootListPrimes x.1.2) =
      Finset.univ.image (actState x) := by
    intro x; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hu1, hpr⟩
      have hsame : D.primesOf (eList x.1.2) = D.primesOf (eList u.1.2) := by
        rw [hprimes_eq, hprimes_eq, hpr]
      rcases (D.same_primesOf_iff_exists_perm (eList x.1.2) (eList u.1.2)).mp hsame with ⟨σp, hσ⟩
      refine ⟨σp, Subtype.ext (Prod.ext hu1.symm (eList.injective ?_))⟩
      exact hσ
    · rintro ⟨σp, rfl⟩
      refine ⟨rfl, ?_⟩
      rw [← hprimes_eq, ← hprimes_eq]
      exact D.primesOf_permAct σp (eList x.1.2)
  have hinj_act : ∀ x : PhysState N U V L l, Function.Injective (actState x) := fun x σ₁ σ₂ h =>
    D.permAct_injective (eList x.1.2)
      (Subtype.ext (by funext i j; exact Subtype.ext (congrArg (fun u : PhysState N U V L l => u.1.2.1 i j) h)))
  rw [Matrix.mul_apply]
  have h1 : ∀ u : PhysState N U V L l,
      (physS_mat N U V L l * physT_mat N U V d₀ Y L l) s u =
        ((((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ : ℝ)) : ℂ) *
          ∑ σ₁ : DyadOperatorData.PermK 26 (concreteJ L), physT_mat N U V d₀ Y L l (actState s σ₁) u := by
    intro u; rw [Matrix.mul_apply]
    calc
      ∑ v : PhysState N U V L l, physS_mat N U V L l s v * physT_mat N U V d₀ Y L l v u
          = ∑ v ∈ (Finset.univ : Finset (PhysState N U V L l)).filter
              (fun v => v.1.1 = s.1.1 ∧ rootListPrimes v.1.2 = rootListPrimes s.1.2),
              ((((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ : ℝ)) : ℂ) * physT_mat N U V d₀ Y L l v u := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            unfold physS_mat
            by_cases hv : v.1.1 = s.1.1 ∧ rootListPrimes v.1.2 = rootListPrimes s.1.2
            · rw [if_pos hv, if_pos ⟨hv.1.symm, hv.2.symm⟩]
            · rw [if_neg hv, if_neg (fun ⟨a, b⟩ => hv ⟨a.symm, b.symm⟩), zero_mul]
      _ = ((((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ : ℝ)) : ℂ) *
            ∑ v ∈ Finset.univ.image (actState s), physT_mat N U V d₀ Y L l v u := by
            rw [← Finset.mul_sum, horb s]
      _ = _ := by rw [Finset.sum_image (fun σ₁ _ σ₂ _ h => hinj_act s h)]
  calc
    ∑ u : PhysState N U V L l, (physS_mat N U V L l * physT_mat N U V d₀ Y L l) s u * physS_mat N U V L l u t
        = ∑ u ∈ (Finset.univ : Finset (PhysState N U V L l)).filter
            (fun u => u.1.1 = t.1.1 ∧ rootListPrimes u.1.2 = rootListPrimes t.1.2),
            (physS_mat N U V L l * physT_mat N U V d₀ Y L l) s u *
              ((((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ : ℝ)) : ℂ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          unfold physS_mat
          by_cases hu : u.1.1 = t.1.1 ∧ rootListPrimes u.1.2 = rootListPrimes t.1.2
          · rw [if_pos hu, if_pos hu]
          · rw [if_neg hu, if_neg hu, mul_zero]
    _ = ∑ u ∈ Finset.univ.image (actState t),
          ((((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ : ℝ)) : ℂ) *
            (∑ σ₁ : DyadOperatorData.PermK 26 (concreteJ L), physT_mat N U V d₀ Y L l (actState s σ₁) u) *
            ((((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ : ℝ)) : ℂ) := by
          rw [horb t]; refine Finset.sum_congr rfl (fun u _ => by rw [h1 u])
    _ = ∑ σ₂ : DyadOperatorData.PermK 26 (concreteJ L),
          ((((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ ^ 2 : ℝ)) : ℂ) *
            ∑ σ₁ : DyadOperatorData.PermK 26 (concreteJ L), physT_mat N U V d₀ Y L l (actState s σ₁) (actState t σ₂) := by
          rw [Finset.sum_image (fun σ₁ _ σ₂ _ h => hinj_act t h)]
          refine Finset.sum_congr rfl (fun σ₂ _ => by push_cast; ring)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

/-- **Proposition 4.3 + Identity 1 Conjugacy Theorem (`(H6)`):**
for every physical root `P = (u, v) ∈ Ω ∩ C_λ` and `R ≥ 1`, the physical reflected return moment
`σ * (⟪physU P, (A_phys ∘ₗ A_phys^*)^R (physU P)⟫_ℂ).re` equals `D.F_R_walk R P` IDENTICALLY! -/
theorem phys_conjugacy_return_moment_eq {N : ℕ} [NeZero N] {U V d₀ Y L : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd0 : 0 < d₀) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (l : (ZMod N)ˣ) {P : ℕ × ℕ}
    (hP_U : U ≤ (P.1 : ℝ) ∧ (P.1 : ℝ) ≤ 16 * U) (hP_V : V ≤ (P.2 : ℝ) ∧ (P.2 : ℝ) ≤ 2 * V)
    (hu : 1 ≤ P.1) (hv : 1 ≤ P.2) (hcop : Nat.Coprime P.1 P.2) (huN : Nat.Coprime P.1 N)
    (hPlam : ((P.2 : ℤ) : ZMod N) = (l : ZMod N) * ((P.1 : ℤ) : ZMod N))
    {R : ℕ} (hR : 1 ≤ R) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    let D := concreteOmega27Dyad N (NeZero.pos N) U V d₀ Y L hU hV hd0 hY hP_disj hV_pos
    let A_op := physPi_op N U V Y L hP_disj hV_pos hY l ∘ₗ physS_op N U V L l ∘ₗ
      physT_op N U V d₀ Y L l ∘ₗ physS_op N U V L l ∘ₗ physPi_op N U V Y L hP_disj hV_pos hY l
    σ * (⟪physU N U V L l P, ((A_op ∘ₗ LinearMap.adjoint A_op) ^ R) (physU N U V L l P)⟫_ℂ).re =
      D.F_R_walk R P := by
  classical
  intro σ D A_op
  set c' : ℤ := detH_c (N : ℤ) hu hcop
  set d'' : ℤ := detH_d (N : ℤ) hu hcop
  set p3 : ℝ × ℝ × ℝ := ((P.1 : ℝ) / U, (P.2 : ℝ) / V, (c' : ℝ) / (P.1 : ℝ))
  set ℓ_P : D.LineTuple := fun p : D.PrimeElt => rowLineOf p.1 P.1 c'
  have hcoords := physEnlargedBlock_G_N_coords hU hV l hP_U hP_V hu hcop huN hPlam
  dsimp only at hcoords
  rcases hcoords with ⟨hdet_g'', hdet_scale, hfwd, hZP, hbwd⟩
  -- Equivalence `ConcreteRootList N L (concreteJ L) ≃ D.PrimeList`.
  let eList : ConcreteRootList N L (concreteJ L) ≃ D.PrimeList :=
    { toFun := fun p => ⟨fun i j => ⟨p.1 i j, (p.2 i).1 j⟩, fun i j₁ j₂ h => (p.2 i).2 (congrArg Subtype.val h)⟩
      invFun := fun q => ⟨fun i j => (q.1 i j).1, fun i => ⟨fun j => (q.1 i j).2, fun j₁ j₂ h => q.2 i (Subtype.ext h)⟩⟩
      left_inv := fun p => by apply Subtype.ext; funext i j; rfl
      right_inv := fun q => by apply Subtype.ext; funext i j; exact Subtype.ext rfl }
  have hprimes_eq : ∀ p : ConcreteRootList N L (concreteJ L), D.primesOf (eList p) = rootListPrimes p := by
    intro p; ext q; simp [DyadOperatorData.primesOf, rootListPrimes, eList]
  -- Line incidence equivalence: for every `Q ∈ physEnlargedBlock`, `p ∈ D.P_all`,
  -- `p ∣ Q.1 ↔ ℓ_P p = projLineOf p (Z_inv Q)`.
  have huc_nz : ∀ p : D.PrimeElt, ((P.1 : ZMod p.1) ≠ 0 ∨ (c' : ZMod p.1) ≠ 0) := by
    intro p
    by_contra h0; push Not at h0
    have hdet := congrArg (fun z : ℤ => (z : ZMod p.1)) (detHCompletion_spec (N : ℤ) hu hcop).2.2.2.1
    push_cast at hdet
    rw [h0.1, h0.2, zero_mul, zero_mul, sub_zero] at hdet
    have hdet' : ((N : ℤ) : ZMod p.1) = 0 := by simpa using hdet.symm
    have hpN : (p.1 : ℕ) ∣ N := Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (N : ℤ) p.1).mp hdet')
    exact ((D.mem_P_all_prime p.2).coprime_iff_not_dvd.mp (D.mem_P_all_copN p.2)) hpN
  have hline_iff_G : ∀ (z : ℤ × ℤ), Int.gcd z.1 z.2 = 1 → ∀ p : D.PrimeElt,
      (p.1 : ℤ) ∣ ((P.1 : ℤ) * z.1 + c' * z.2) ↔ ℓ_P p = projLineOf p.1 z := by
    intro z hz p
    have hz_nz : (z.1 : ZMod p.1) ≠ 0 ∨ (z.2 : ZMod p.1) ≠ 0 := by
      by_contra h0; push Not at h0
      have hd1 : p.1 ∣ z.1.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z.1 p.1).mp h0.1)
      have hd2 : p.1 ∣ z.2.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd z.2 p.1).mp h0.2)
      have hd : p.1 ∣ Int.gcd z.1 z.2 := Nat.dvd_gcd hd1 hd2
      rw [hz] at hd
      exact (D.mem_P_all_prime p.2).not_dvd_one hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact hitsLine_iff_rowLineOf_eq_projLineOf (D.mem_P_all_prime p.2) (huc_nz p) hz_nz
  -- Define the exact injection `ι : PhysState N U V L l → D.State`!
  let w_P : ℤ := ((P.2 : ℤ) - lamOf l * (P.1 : ℤ)) / (N : ℤ)
  let d'_P : ℤ := (d'' - lamOf l * c') / (N : ℤ)
  let Z_inv : ℕ × ℕ → ℤ × ℤ := fun Q =>
    let w_Q : ℤ := ((Q.2 : ℤ) - lamOf l * (Q.1 : ℤ)) / (N : ℤ)
    (d'_P * (Q.1 : ℤ) - c' * w_Q, -w_P * (Q.1 : ℤ) + (P.1 : ℤ) * w_Q)
  let ι : PhysState N U V L l → D.State := fun s =>
    (⟨Z_inv s.1.1, (hfwd s.1.1 s.2.1).1⟩, eList s.1.2)
  have hι_inj : Function.Injective ι := by
    intro s₁ s₂ heq
    have hz_eq : Z_inv s₁.1.1 = Z_inv s₂.1.1 := congrArg (fun x : D.State => x.1.1) heq
    have hp_eq : s₁.1.2 = s₂.1.2 := eList.injective (congrArg (fun x : D.State => x.2) heq)
    have hQ_eq : ((s₁.1.1.1 : ℤ), (s₁.1.1.2 : ℤ)) = ((s₂.1.1.1 : ℤ), (s₂.1.1.2 : ℤ)) := by
      have h1 : ((P.1 : ℤ) * (Z_inv s₁.1.1).1 + c' * (Z_inv s₁.1.1).2,
          (P.2 : ℤ) * (Z_inv s₁.1.1).1 + d'' * (Z_inv s₁.1.1).2) = ((s₁.1.1.1 : ℤ), (s₁.1.1.2 : ℤ)) :=
        (hfwd s₁.1.1 s₁.2.1).2.2.1
      have h2 : ((P.1 : ℤ) * (Z_inv s₂.1.1).1 + c' * (Z_inv s₂.1.1).2,
          (P.2 : ℤ) * (Z_inv s₂.1.1).1 + d'' * (Z_inv s₂.1.1).2) = ((s₂.1.1.1 : ℤ), (s₂.1.1.2 : ℤ)) :=
        (hfwd s₂.1.1 s₂.2.1).2.2.1
      rw [← h1, ← h2, hz_eq]
    have hfst : (s₁.1.1.1 : ℤ) = (s₂.1.1.1 : ℤ) := congrArg Prod.fst hQ_eq
    have hsnd : (s₁.1.1.2 : ℤ) = (s₂.1.1.2 : ℤ) := congrArg Prod.snd hQ_eq
    have hQ_nat : s₁.1.1 = s₂.1.1 := Prod.ext (by exact_mod_cast hfst) (by exact_mod_cast hsnd)
    exact Subtype.ext (Prod.ext hQ_nat hp_eq)
  -- Characterize `Set.range ι` as `{x : D.State | refPositionOK N U V x.1.1 p3 ∧ D.lineOK ℓ_P x}`!
  have hrange_iff : ∀ x : D.State,
      x ∈ Set.range ι ↔ refPositionOK (N : ℝ) U V x.1.1 p3 ∧ D.lineOK ℓ_P x := by
    intro x
    constructor
    · rintro ⟨s, rfl⟩
      have hfs := hfwd s.1.1 s.2.1
      refine ⟨hfs.2.1, fun p hp => ?_⟩
      rw [hprimes_eq] at hp
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨j, _, hj⟩
      have hdvd : p.1 ∣ s.1.1.1 := hj ▸ s.2.2 i j
      have hG1 : (P.1 : ℤ) * (Z_inv s.1.1).1 + c' * (Z_inv s.1.1).2 = (s.1.1.1 : ℤ) :=
        congrArg Prod.fst hfs.2.2.1
      have hprim_z : Int.gcd (Z_inv s.1.1).1 (Z_inv s.1.1).2 = 1 := (Finset.mem_filter.mp hfs.1).2
      exact (hline_iff_G (Z_inv s.1.1) hprim_z p).mp (hG1.symm ▸ Int.natCast_dvd_natCast.mpr hdvd)
    · rintro ⟨href, hline⟩
      have hb := hbwd x.1.1 x.1.2 href
      set Q : ℕ × ℕ := (((P.1 : ℤ) * x.1.1.1 + c' * x.1.1.2).toNat, ((P.2 : ℤ) * x.1.1.1 + d'' * x.1.1.2).toNat)
      have hQ1_z : (Q.1 : ℤ) = (P.1 : ℤ) * x.1.1.1 + c' * x.1.1.2 := Int.toNat_of_nonneg (le_of_lt hb.1)
      have hprim_z : Int.gcd x.1.1.1 x.1.1.2 = 1 := (Finset.mem_filter.mp x.1.2).2
      have hQ_dvd : ∀ i : Fin 26, ∀ j : Fin (concreteJ L + 1), (eList.symm x.2).1 i j ∣ Q.1 := by
        intro i j
        have hmem_all : (eList.symm x.2).1 i j ∈ D.P_all :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ((eList.symm x.2).2 i).1 j⟩
        let p : D.PrimeElt := ⟨(eList.symm x.2).1 i j, hmem_all⟩
        have hp_in : p.1 ∈ D.primesOf x.2 :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
        have hdiv_z : (p.1 : ℤ) ∣ ((P.1 : ℤ) * x.1.1.1 + c' * x.1.1.2) :=
          (hline_iff_G x.1.1 hprim_z p).mpr (hline p hp_in)
        exact Int.natCast_dvd_natCast.mp (hQ1_z ▸ hdiv_z)
      refine ⟨⟨(Q, eList.symm x.2), hb.2.2.1, hQ_dvd⟩, ?_⟩
      exact Prod.ext (Subtype.ext hb.2.2.2) (eList.apply_symm_apply x.2)
  -- Express `A_op` as a matrix `A_phys_mat` and check `D.A_op p3 ℓ_P (ι s) (ι t) = A_phys_mat s t`!
  let A_phys_mat : Matrix (PhysState N U V L l) (PhysState N U V L l) ℂ :=
    physPi_mat N U V Y L hP_disj hV_pos hY l * physS_mat N U V L l *
      physT_mat N U V d₀ Y L l * physS_mat N U V L l * physPi_mat N U V Y L hP_disj hV_pos hY l
  have hA_eq : A_op = A_phys_mat.toEuclideanLin := by
    have hmul_lin : ∀ M₁ M₂ : Matrix (PhysState N U V L l) (PhysState N U V L l) ℂ,
        M₁.toEuclideanLin ∘ₗ M₂.toEuclideanLin = (M₁ * M₂).toEuclideanLin := by
      intro M₁ M₂
      ext v s
      change (M₁ *ᵥ (M₂ *ᵥ v.ofLp)) s = ((M₁ * M₂) *ᵥ v.ofLp) s
      rw [Matrix.mulVec_mulVec]
    dsimp only [A_op, A_phys_mat, physPi_op, physS_op, physT_op]
    simp only [hmul_lin, Matrix.mul_assoc]
  -- Band count match: `bandCount N L s.1.1.1 = D.omegaAt ℓ_P (Z_inv s.1.1)`!
  have hband_eq : ∀ s : PhysState N U V L l, bandCount N L s.1.1.1 = D.omegaAt ℓ_P (Z_inv s.1.1) := by
    intro s
    have hfs := hfwd s.1.1 s.2.1
    have hG1 : (P.1 : ℤ) * (Z_inv s.1.1).1 + c' * (Z_inv s.1.1).2 = (s.1.1.1 : ℤ) := congrArg Prod.fst hfs.2.2.1
    have hprim_z : Int.gcd (Z_inv s.1.1).1 (Z_inv s.1.1).2 = 1 := (Finset.mem_filter.mp hfs.1).2
    have hP1_ne : s.1.1.1 ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1; omega
    unfold bandCount bandPrimeFactors DyadOperatorData.omegaAt
    refine Finset.card_bij (fun p hp => ⟨p, (Finset.mem_inter.mp hp).2⟩) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_inter.mp hp with ⟨hpf, hbu⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (hline_iff_G (Z_inv s.1.1) hprim_z ⟨p, hbu⟩).mp
        (hG1.symm ▸ Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hpf))
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro p hp
      have hhit := (Finset.mem_filter.mp hp).2
      have hdvd_z : (p.1 : ℤ) ∣ (s.1.1.1 : ℤ) := hG1 ▸ (hline_iff_G (Z_inv s.1.1) hprim_z p).mpr hhit
      refine ⟨p.1, Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨D.mem_P_all_prime p.2, Int.natCast_dvd_natCast.mp hdvd_z, hP1_ne⟩, p.2⟩, rfl⟩
  -- Matrix entry match: `D.A_op p3 ℓ_P (ι s) (ι t) = A_phys_mat s t`!
  have hmatch : ∀ s t : PhysState N U V L l, D.A_op p3 ℓ_P (ι s) (ι t) = A_phys_mat s t := by
    intro s t
    have hA_phys_entry : A_phys_mat s t =
        if (physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
              (Finset.mem_filter.mp s.2.1).2.2.2.2.2 ∉
              (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes s.1.2)).badSet) ∧
           (physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp t.2.1).1).1).1
              (Finset.mem_filter.mp t.2.1).2.2.2.2.2 ∉
              (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes t.1.2)).badSet) then
          (physS_mat N U V L l * physT_mat N U V d₀ Y L l * physS_mat N U V L l) s t
        else 0 := by
      dsimp only [A_phys_mat]
      have h1 : physPi_mat N U V Y L hP_disj hV_pos hY l * physS_mat N U V L l *
          physT_mat N U V d₀ Y L l * physS_mat N U V L l * physPi_mat N U V Y L hP_disj hV_pos hY l =
          physPi_mat N U V Y L hP_disj hV_pos hY l *
            (physS_mat N U V L l * physT_mat N U V d₀ Y L l * physS_mat N U V L l) *
            physPi_mat N U V Y L hP_disj hV_pos hY l := by simp only [Matrix.mul_assoc]
      rw [h1]
      exact phys_Pi_sandwich_entry hP_disj hV_pos hY l _ s t
    rw [D.A_op_apply, hA_phys_entry]
    -- Compare `stateOK` on `ι s, ι t` with the good-state condition on `s, t`!
    have hs_ok : D.stateOK p3 ℓ_P (ι s) ↔
        physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
          (Finset.mem_filter.mp s.2.1).2.2.2.2.2 ∉
          (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes s.1.2)).badSet := by
      have hr := (hrange_iff (ι s)).mp ⟨s, rfl⟩
      have hsr : physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
          (Finset.mem_filter.mp s.2.1).2.2.2.2.2 =
          Int.fract (tau'_ratio (Z_inv s.1.1) (concreteWComp (Z_inv s.1.1)) ((c' : ℝ) / (P.1 : ℝ))) :=
        (hfwd s.1.1 s.2.1).2.2.2
      unfold DyadOperatorData.stateOK DyadOperatorData.goodStateOK
      rw [hprimes_eq]
      change refPositionOK (N : ℝ) U V (Z_inv s.1.1) p3 ∧
        Int.fract (tau'_ratio (Z_inv s.1.1) (concreteWComp (Z_inv s.1.1)) ((c' : ℝ) / (P.1 : ℝ))) ∉
          (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes s.1.2)).badSet ∧
        D.lineOK ℓ_P (ι s) ↔ _
      rw [← hsr]
      exact ⟨fun h => h.2.1, fun h => ⟨hr.1, h, hr.2⟩⟩
    have ht_ok : D.stateOK p3 ℓ_P (ι t) ↔
        physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp t.2.1).1).1).1
          (Finset.mem_filter.mp t.2.1).2.2.2.2.2 ∉
          (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes t.1.2)).badSet := by
      have hr := (hrange_iff (ι t)).mp ⟨t, rfl⟩
      have htr : physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp t.2.1).1).1).1
          (Finset.mem_filter.mp t.2.1).2.2.2.2.2 =
          Int.fract (tau'_ratio (Z_inv t.1.1) (concreteWComp (Z_inv t.1.1)) ((c' : ℝ) / (P.1 : ℝ))) :=
        (hfwd t.1.1 t.2.1).2.2.2
      unfold DyadOperatorData.stateOK DyadOperatorData.goodStateOK
      rw [hprimes_eq]
      change refPositionOK (N : ℝ) U V (Z_inv t.1.1) p3 ∧
        Int.fract (tau'_ratio (Z_inv t.1.1) (concreteWComp (Z_inv t.1.1)) ((c' : ℝ) / (P.1 : ℝ))) ∉
          (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes t.1.2)).badSet ∧
        D.lineOK ℓ_P (ι t) ↔ _
      rw [← htr]
      exact ⟨fun h => h.2.1, fun h => ⟨hr.1, h, hr.2⟩⟩
    by_cases hgood : D.stateOK p3 ℓ_P (ι s) ∧ D.stateOK p3 ℓ_P (ι t)
    · rw [if_pos hgood, if_pos ⟨hs_ok.mp hgood.1, ht_ok.mp hgood.2⟩]
      -- Match `(physS * physT * physS) s t` with `(D.symGeomKernel (ι s) (ι t) * D.dampFactor ℓ_P ...)`!
      -- Expand `physS * physT * physS` over the `(S_{J+1})^26` permutation orbits of `s.1.2` and `t.1.2`!
      have hι_act : ∀ (x : PhysState N U V L l) (σp : DyadOperatorData.PermK 26 (concreteJ L)),
          ι ⟨(x.1.1, ⟨fun i j => x.1.2.1 i (σp i j), fun i =>
            ⟨fun j => (x.1.2.2 i).1 (σp i j), (x.1.2.2 i).2.comp (σp i).injective⟩⟩),
            ⟨x.2.1, fun i j => x.2.2 i (σp i j)⟩⟩ = ((ι x).1, D.permAct σp (ι x).2) := fun x σp =>
        Prod.ext rfl (Subtype.ext (by funext i j; rfl))
      have hT_match : ∀ u v : PhysState N U V L l,
          physT_mat N U V d₀ Y L l u v =
            ((D.geomKernel (ι u) (ι v) * D.dampFactor ℓ_P (ι u).1.1 (ι v).1.1 : ℝ) : ℂ) := by
        intro u v
        have hdet_uv : det2 ((u.1.1.1 : ℤ), (u.1.1.2 : ℤ)) ((v.1.1.1 : ℤ), (v.1.1.2 : ℤ)) =
            (N : ℤ) * det2 (Z_inv u.1.1) (Z_inv v.1.1) := by
          rw [← (hfwd u.1.1 u.2.1).2.2.1, ← (hfwd v.1.1 v.2.1).2.2.1]
          exact hdet_scale (Z_inv u.1.1) (Z_inv v.1.1)
        have hN0 : (N : ℤ) ≠ 0 := by have := NeZero.pos N; omega
        have hdiv_iff : ((N : ℤ) * (rootListD u.1.2 : ℤ)) ∣ det2 ((u.1.1.1 : ℤ), (u.1.1.2 : ℤ)) ((v.1.1.1 : ℤ), (v.1.1.2 : ℤ)) ↔
            (D.D_of_list (ι u).2 : ℤ) ∣ det2 (ι u).1.1 (ι v).1.1 := by
          have hDeq : D.D_of_list (ι u).2 = rootListD u.1.2 := rfl
          rw [hdet_uv, hDeq]
          exact mul_dvd_mul_iff_left hN0
        have ht'_eq : (det2 ((u.1.1.1 : ℤ), (u.1.1.2 : ℤ)) ((v.1.1.1 : ℤ), (v.1.1.2 : ℤ)) / (N : ℤ)) / (rootListD u.1.2 : ℤ) =
            det2 (ι u).1.1 (ι v).1.1 / (D.D_of_list (ι u).2 : ℤ) := by
          rw [hdet_uv, Int.mul_ediv_cancel_left _ hN0]; rfl
        have hcompat_iff : physEdgeCompat u.1.2 v.1.2 ↔ D.EdgeCompat (ι u).2 (ι v).2 := by
          unfold physEdgeCompat DyadOperatorData.EdgeCompat
          refine forall_congr' (fun i => and_congr (forall_congr' (fun j => ?_)) ?_)
          · exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
          · exact ⟨fun h hc => h (congrArg Subtype.val hc), fun h hc => h (Subtype.ext hc)⟩
        unfold physT_mat DyadOperatorData.geomKernel DyadOperatorData.pureGeomKernel DyadOperatorData.dampFactor
        have hDeq : D.D_of_list (ι u).2 = rootListD u.1.2 := rfl
        have hbeq : D.b_of_list (ι u).2 = rootListLast u.1.2 := rfl
        have haeq : D.a_of_list (ι v).2 = rootListLast v.1.2 := rfl
        by_cases hc : physEdgeCompat u.1.2 v.1.2 ∧
            ((N : ℤ) * (rootListD u.1.2 : ℤ)) ∣ det2 ((u.1.1.1 : ℤ), (u.1.1.2 : ℤ)) ((v.1.1.1 : ℤ), (v.1.1.2 : ℤ)) ∧
            d₀ ≤ (rootListD u.1.2 : ℝ) ∧ (rootListD u.1.2 : ℝ) < 2 * d₀
        · rw [if_pos hc, if_pos ⟨hcompat_iff.mp hc.1, hdiv_iff.mp hc.2.1, hDeq.symm ▸ hc.2.2.1, hDeq.symm ▸ hc.2.2.2⟩]
          rw [ht'_eq, hband_eq u, hband_eq v, hDeq, hbeq, haeq]
          refine congrArg Complex.ofReal ?_
          have hDV : D.V_band = omega27BandMass N L := rfl
          have hDd0 : D.d₀ = d₀ := rfl
          have hDY : D.Y = Y := rfl
          have hDψ0 : D.ψ₀ = concretePsi0 := rfl
          have hDψ1 : D.ψ₁ = concretePsi1 := rfl
          have hDKarc : D.K_arc = concreteKarc L Y := rfl
          have hDρ : D.ρ = 1 / 2 := rfl
          have hexp :
              (((D.omegaAt ℓ_P (Z_inv u.1.1) : ℝ) + (D.omegaAt ℓ_P (Z_inv v.1.1) : ℝ) -
                2 * (26 : ℝ) * ((concreteJ L + 1 : ℕ) : ℝ)) / 2) =
              (((D.omegaAt ℓ_P (ι u).1.1 : ℝ) + (D.omegaAt ℓ_P (ι v).1.1 : ℝ) -
                2 * ((26 : ℕ) : ℝ) * ((concreteJ L + 1 : ℕ) : ℝ)) / 2) := by
            push_cast; rfl
          rw [hDV, hDd0, hDY, hDψ0, hDψ1, hDKarc, hDρ, hexp]
          ring
        · have hc' : ¬ (D.EdgeCompat (ι u).2 (ι v).2 ∧ (D.D_of_list (ι u).2 : ℤ) ∣ det2 (ι u).1.1 (ι v).1.1 ∧
              D.d₀ ≤ (D.D_of_list (ι u).2 : ℝ) ∧ (D.D_of_list (ι u).2 : ℝ) < 2 * D.d₀) :=
            fun h => hc ⟨hcompat_iff.mpr h.1, hdiv_iff.mpr h.2.1, hDeq ▸ h.2.2.1, hDeq ▸ h.2.2.2⟩
          rw [if_neg hc, if_neg hc']; simp
      -- Expand `physS * physT * physS` via `phys_STS_entry_eq`!
      rw [phys_STS_entry_eq hU hV hd0 hY hP_disj hV_pos l s t]
      dsimp only
      simp_rw [hT_match, hι_act]
      unfold DyadOperatorData.symGeomKernel DyadOperatorData.symPureGeomKernel DyadOperatorData.geomKernel
      have hreal :
          ((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ ^ 2) *
            ∑ σ₁ : DyadOperatorData.PermK 26 (concreteJ L), ∑ σ₂ : DyadOperatorData.PermK 26 (concreteJ L),
              ((∏ i : Fin 26, (D.V_band i)⁻¹) *
                D.pureGeomKernel ((ι s).1, D.permAct σ₁ (ι s).2) ((ι t).1, D.permAct σ₂ (ι t).2) *
                D.dampFactor ℓ_P (ι s).1.1 (ι t).1.1) =
          ((∏ i : Fin 26, (D.V_band i)⁻¹) *
            (((((concreteJ L + 1).factorial : ℝ) ^ 26)⁻¹ ^ 2) *
              ∑ σ₁ : DyadOperatorData.PermK 26 (concreteJ L), ∑ σ₂ : DyadOperatorData.PermK 26 (concreteJ L),
                D.pureGeomKernel ((ι s).1, D.permAct σ₁ (ι s).2) ((ι t).1, D.permAct σ₂ (ι t).2))) *
            D.dampFactor ℓ_P (ι s).1.1 (ι t).1.1 := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      exact_mod_cast hreal.symm
    · rw [if_neg hgood, if_neg (fun h => hgood ⟨hs_ok.mpr h.1, ht_ok.mpr h.2⟩)]
  -- Outside `Set.range ι`, `D.A_op p3 ℓ_P` is identically `0`.
  have hzero : ∀ b₁ b₂ : D.State, (b₁ ∉ Set.range ι ∨ b₂ ∉ Set.range ι) → D.A_op p3 ℓ_P b₁ b₂ = 0 := by
    intro b₁ b₂ hor
    rw [D.A_op_apply]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases hor with hn1 | hn2
    · exact hn1 ((hrange_iff b₁).mpr ⟨h1.1, h1.2.2⟩)
    · exact hn2 ((hrange_iff b₂).mpr ⟨h2.1, h2.2.2⟩)
  -- Match root fibers `Fα = {s : PhysState | s.1.1 = P}` and `D.rootFiber`!
  let Fα : Finset (PhysState N U V L l) := Finset.univ.filter (fun s => s.1.1 = P)
  have hF_sub : Fα.image ι ⊆ D.rootFiber := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨s, hs, rfl⟩
    have hsP : s.1.1 = P := (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [ι]; rw [hsP]; exact hZP
  have hF_extra : ∀ b ∈ D.rootFiber, b ∉ Fα.image ι → b ∉ Set.range ι := by
    intro b hb hnot hr
    rcases hr with ⟨s, rfl⟩
    have hzb : Z_inv s.1.1 = (1, 0) := (Finset.mem_filter.mp hb).2
    have hG_s : ((P.1 : ℤ) * (Z_inv s.1.1).1 + c' * (Z_inv s.1.1).2,
        (P.2 : ℤ) * (Z_inv s.1.1).1 + d'' * (Z_inv s.1.1).2) = ((s.1.1.1 : ℤ), (s.1.1.2 : ℤ)) :=
      (hfwd s.1.1 s.2.1).2.2.1
    have hsP_z : ((s.1.1.1 : ℤ), (s.1.1.2 : ℤ)) = ((P.1 : ℤ), (P.2 : ℤ)) := by
      rw [← hG_s, hzb]; simp
    have hfst : (s.1.1.1 : ℤ) = (P.1 : ℤ) := congrArg Prod.fst hsP_z
    have hsnd : (s.1.1.2 : ℤ) = (P.2 : ℤ) := congrArg Prod.snd hsP_z
    have hsP : s.1.1 = P := Prod.ext (by exact_mod_cast hfst) (by exact_mod_cast hsnd)
    exact hnot (Finset.mem_image_of_mem ι (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsP⟩))
  have huP_eq : physU N U V L l P = rootVector Fα := by
    ext s; simp [physU, rootVector, Fα]
  have hmom := moment_eq_of_active_matrix_embedding ι hι_inj A_phys_mat (D.A_op p3 ℓ_P)
    hmatch hzero Fα D.rootFiber hF_sub hF_extra hR
  -- Connect to `D.F_R_walk R P` via `operator_FR_eq_walk_sum`!
  have hP_prim : P ∈ cor32RootSet D.U D.V (D.N : ℤ) 1 (fun _ => (1, 0))
      (· ∈ Set.Icc (1 : ℝ) 16) (· ∈ Set.Icc (1 : ℝ) 2) (· ∈ Set.Ico (0 : ℝ) 1) :=
    mem_primRoots_of_box_prim hU hV hP_U.1 hP_U.2 hP_V.1 hP_V.2 hu hv hcop
  have hFR := D.operator_FR_eq_walk_sum hR hP_prim
  -- Note `p3` and `ℓ_P` in `operator_FR_eq_walk_sum` use `Classical.choose` proofs of `1 ≤ P.1` and `Coprime P.1 P.2`,
  -- which are proof-irrelevant so `c'` and `p3` and `ℓ_P` are definitionally equal!
  have hcomplex : ((σ : ℂ) * ⟪physU N U V L l P, ((A_op ∘ₗ LinearMap.adjoint A_op) ^ R) (physU N U V L l P)⟫_ℂ) =
      ((D.F_R_walk R P : ℝ) : ℂ) := by
    rw [hA_eq, huP_eq, hmom]
    have hσ_eq : σ = D.σ := rfl
    rw [hσ_eq]
    unfold DyadOperatorData.F_R_walk
    exact hFR
  have hre := congrArg Complex.re hcomplex
  simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre

/-- **Proposition 4.1(3) (`paper/main.tex` line 511) — Physical Endpoint `ℓ²`-Norm Bound (`C_f = 6`):** -/
theorem phys_endpoint_norm_le {N : ℕ} [NeZero N] {U V M N₂ L Z : ℝ}
    (hU : 0 < U) (hV : 0 < V)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    Real.sqrt (σ * ∑ l : (ZMod N)ˣ,
      ‖∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P‖ ^ 2) ≤
      6 * (U * V) ^ ((1 : ℝ) / 2) := by
  classical
  intro σ
  have hσ_pos : 0 < σ := Finset.prod_pos (fun i _ => pow_pos (inv_pos.mpr (hV_pos i)) _)
  let boxU : Finset ℕ := Finset.Icc 1 (Nat.floor (16 * U))
  let boxV : Finset ℕ := Finset.Icc 1 (Nat.floor (2 * V))
  have hcoeff_le1 : ∀ P : ℕ × ℕ, ‖physCoeff N L α β P‖ ≤ 1 := fun P => by
    unfold physCoeff; rw [norm_mul, norm_star]; exact mul_le_one₀ (hα _) (norm_nonneg _) (hβ _)
  -- Rewrite each block norm squared as a sum over `(P ∈ physVblk l, p : ConcreteRootList with rootListProd p ∣ P.1)`.
  have hblk_sq : ∀ l : (ZMod N)ˣ,
      ‖∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P‖ ^ 2 =
      ∑ p : ConcreteRootList N L (concreteJ L),
        ∑ P ∈ (physVblk N U V M N₂ L Z l).filter (fun P => rootListProd p ∣ P.1),
          ‖physCoeff N L α β P‖ ^ 2 := by
    intro l
    rw [EuclideanSpace.norm_sq_eq]
    have hf_apply : ∀ s : PhysState N U V L l,
        (∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P) s =
          if s.1.1 ∈ physVblk N U V M N₂ L Z l then physCoeff N L α β s.1.1 else 0 :=
      fun s => physF_apply (physVblk N U V M N₂ L Z l) (physCoeff N L α β) s
    simp_rw [hf_apply]
    have hprod_dvd_iff : ∀ (p : ConcreteRootList N L (concreteJ L)) (u : ℕ),
        (∀ i : Fin 26, ∀ j : Fin (concreteJ L + 1), p.1 i j ∣ u) ↔ rootListProd p ∣ u := by
      intro p u
      unfold rootListProd
      constructor
      · intro h
        have hband : ∀ i : Fin 26, (∏ j : Fin (concreteJ L + 1), p.1 i j) ∣ u := by
          intro i
          apply Finset.prod_dvd_of_isRelPrime
          · intro j₁ _ j₂ _ hne
            exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
              (mem_omega27Band_iff.mp ((p.2 i).1 j₁)).1 (mem_omega27Band_iff.mp ((p.2 i).1 j₂)).1).mpr
                (fun heq => hne ((p.2 i).2 heq)))
          · intro j _; exact h i j
        apply Finset.prod_dvd_of_isRelPrime
        · intro i₁ _ i₂ _ hne
          exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.prod_left (fun j₁ _ =>
            Nat.Coprime.prod_right (fun j₂ _ => (Nat.coprime_primes
              (mem_omega27Band_iff.mp ((p.2 i₁).1 j₁)).1 (mem_omega27Band_iff.mp ((p.2 i₂).1 j₂)).1).mpr
                (fun heq => Finset.disjoint_left.mp (hP_disj hne) ((p.2 i₁).1 j₁) (heq ▸ (p.2 i₂).1 j₂)))))
        · intro i _; exact hband i
      · intro h i j
        exact ((Finset.dvd_prod_of_mem (fun j' => p.1 i j') (Finset.mem_univ j)).trans
          (Finset.dvd_prod_of_mem (fun i' => ∏ j', p.1 i' j') (Finset.mem_univ i))).trans h
    -- Biject active states `s ∈ PhysState` (`s.1.1 ∈ physVblk l`) with pairs `(p, P)`!
    let act := (Finset.univ : Finset (PhysState N U V L l)).filter (fun s => s.1.1 ∈ physVblk N U V M N₂ L Z l)
    have hL : (∑ s : PhysState N U V L l, ‖if s.1.1 ∈ physVblk N U V M N₂ L Z l then physCoeff N L α β s.1.1 else 0‖ ^ 2) =
        ∑ s ∈ act, ‖physCoeff N L α β s.1.1‖ ^ 2 := by
      symm; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun s _ => by split_ifs <;> simp)
    rw [hL]
    change ∑ s ∈ act, ‖physCoeff N L α β s.1.1‖ ^ 2 =
      ∑ p ∈ (Finset.univ : Finset (ConcreteRootList N L (concreteJ L))),
        ∑ P ∈ (physVblk N U V M N₂ L Z l).filter (fun P => rootListProd p ∣ P.1),
          ‖physCoeff N L α β P‖ ^ 2
    rw [← Finset.sum_sigma (f := fun x : (_ : ConcreteRootList N L (concreteJ L)) × (ℕ × ℕ) => ‖physCoeff N L α β x.2‖ ^ 2)]
    refine Finset.sum_bij (fun s _ => ⟨s.1.2, s.1.1⟩) ?_ ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hs).2, (hprod_dvd_iff s.1.2 s.1.1.1).mp s.2.2⟩⟩
    · intro s₁ _ s₂ _ h
      have h1 : s₁.1.2 = s₂.1.2 := congrArg Sigma.fst h
      have h2 : s₁.1.1 = s₂.1.1 := by
        have := congrArg Sigma.snd h
        simpa using this
      exact Subtype.ext (Prod.ext h2 h1)
    · rintro ⟨p, P⟩ hmem
      rcases Finset.mem_sigma.mp hmem with ⟨_, hP⟩
      rcases Finset.mem_filter.mp hP with ⟨hPV, hdvd⟩
      have hPf := Finset.mem_filter.mp hPV
      have hP_enl : P ∈ physEnlargedBlock N U V l :=
        Finset.mem_filter.mpr ⟨hPf.1, hPf.2.1, hPf.2.2.1, hPf.2.2.2.1, hPf.2.2.2.2.1,
          physBlock_subset_enlargedBlock (NeZero.pos N)
            ⟨by simpa [Int.gcd] using hPf.2.2.2.2.2.1, (dvd_sub_lamOf_iff l P.1 P.2).mpr hPf.2.2.2.2.2.2.2.2.1⟩⟩
      exact ⟨⟨(P, p), hP_enl, (hprod_dvd_iff p P.1).mpr hdvd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPV⟩, rfl⟩
    · intro s _; rfl
  -- Pairwise disjointness of `physVblk l` across `l : (ZMod N)ˣ`!
  have hV_disj : Pairwise (fun l₁ l₂ : (ZMod N)ˣ =>
      Disjoint (physVblk N U V M N₂ L Z l₁) (physVblk N U V M N₂ L Z l₂)) := by
    intro l₁ l₂ hne
    rw [Finset.disjoint_left]
    intro P h1 h2
    have hcop : Nat.Coprime P.1 N := (Finset.mem_filter.mp h1).2.2.2.2.2.2.1
    have hm1 : ((P.2 : ℤ) : ZMod N) = (l₁ : ZMod N) * ((P.1 : ℤ) : ZMod N) := (Finset.mem_filter.mp h1).2.2.2.2.2.2.2.2.1
    have hm2 : ((P.2 : ℤ) : ZMod N) = (l₂ : ZMod N) * ((P.1 : ℤ) : ZMod N) := (Finset.mem_filter.mp h2).2.2.2.2.2.2.2.2.1
    have hmul : (l₁ : ZMod N) * (P.1 : ZMod N) = (l₂ : ZMod N) * (P.1 : ZMod N) := by
      simpa using hm1.symm.trans hm2
    have hunit : IsUnit (P.1 : ZMod N) := (ZMod.isUnit_iff_coprime P.1 N).mpr hcop
    exact hne (Units.ext (hunit.mul_right_cancel hmul))
  have hsum_le :
      ∑ l : (ZMod N)ˣ, ‖∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P‖ ^ 2 ≤
      ∑ p : ConcreteRootList N L (concreteJ L),
        ∑ u ∈ boxU.filter (fun u => rootListProd p ∣ u), ∑ v ∈ boxV, ‖physCoeff N L α β (u, v)‖ ^ 2 := by
    simp_rw [hblk_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun p _ => ?_)
    rw [← Finset.sum_biUnion (fun l₁ _ l₂ _ hne =>
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hV_disj hne))]
    have hsub : Finset.univ.biUnion (fun l : (ZMod N)ˣ =>
        (physVblk N U V M N₂ L Z l).filter (fun P => rootListProd p ∣ P.1)) ⊆
        boxU.filter (fun u => rootListProd p ∣ u) ×ˢ boxV := by
      intro P hP
      rcases Finset.mem_biUnion.mp hP with ⟨l, _, hPl⟩
      rcases Finset.mem_filter.mp hPl with ⟨hPV, hdvd⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hPV).1 with ⟨hu, hv⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu, hdvd⟩, hv⟩
    rw [← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hbd := (concreteEndpoint_norm_le (N := N) (J := concreteJ L) hU hV hV_pos (physCoeff N L α β) hcoeff_le1).2
  exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hσ_pos))).trans hbd

/-- Shared geometric lemma for Proposition 4.5(2): given a failing root `P ∈ V_blk l` and a target
`Q ∈ V_blk l` with `physEdgeCompat` (edge list `ℓ`), `D * b ∣ P.1`, `D * a ∣ Q.1`,
`det2 P Q = N * D * t'`, `ψ₁(t'/Y) ≠ 0`, and `¬ good(P, edgeRootPrimes ℓ)`, there exists `h` in the
coprime `h`-box such that `t' ∈ concreteEdgeTbox Y`, `P ∈ oneEdgeFailRoots ...`, and
`Q = G_N(P) * (h, D * t')`. -/
private lemma phys_oneEdge_pair_to_fail {N : ℕ} [NeZero N] {U V M N₂ Y L Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (l : (ZMod N)ˣ) (P Q : ℕ × ℕ) (ℓ : ConcreteEdgeList N L (concreteJ L))
    (hP : P ∈ physVblk N U V M N₂ L Z l) (hQ : Q ∈ physVblk N U V M N₂ L Z l)
    (hP_dvd : ∀ i : Fin 26, ∀ j : Fin (concreteJ L + 1), (leftRootOfEdge ℓ).1 i j ∣ P.1)
    (hQ_dvd : ∀ i : Fin 26, ∀ j : Fin (concreteJ L + 1), (rightRootOfEdge ℓ).1 i j ∣ Q.1)
    (hND_dvd : ((N : ℤ) * (edgeD ℓ : ℤ)) ∣ det2 ((P.1 : ℤ), (P.2 : ℤ)) ((Q.1 : ℤ), (Q.2 : ℤ)))
    (ht_le5 : |(((((det2 ((P.1 : ℤ), (P.2 : ℤ)) ((Q.1 : ℤ), (Q.2 : ℤ)) / (N : ℤ)) /
      (edgeD ℓ : ℤ) : ℤ) : ℝ) / Y))| ≤ 5)
    (hfail : physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hP).1).1).1
      (physBlock_subset_enlargedBlock (NeZero.pos N)
        ⟨by simpa [Int.gcd] using (Finset.mem_filter.mp hP).2.2.2.2.2.1,
         (dvd_sub_lamOf_iff l P.1 P.2).mpr (Finset.mem_filter.mp hP).2.2.2.2.2.2.2.2.1⟩) ∈
      (concreteGoodStateData N L Y hP_disj hV_pos hY (edgeRootPrimes ℓ)).badSet) :
    let t' : ℤ := (det2 ((P.1 : ℤ), (P.2 : ℤ)) ((Q.1 : ℤ), (Q.2 : ℤ)) / (N : ℤ)) / (edgeD ℓ : ℤ)
    ∃ h : ℤ,
      t' ∈ concreteEdgeTbox Y ∧
      h ∈ (concreteEdgeHbox N U V).filter (fun h => Nat.Coprime h.natAbs ((edgeD ℓ : ℤ) * t').natAbs) ∧
      P ∈ oneEdgeFailRoots U V N (edgeD ℓ) (edgeA ℓ) (edgeB ℓ) h ((edgeD ℓ : ℤ) * t')
        (concreteGoodStateData N L Y hP_disj hV_pos hY (edgeRootPrimes ℓ)) ∧
      ∀ (hu : 1 ≤ P.1) (hcop : Nat.Coprime P.1 P.2),
        ((Q.1 : ℤ), (Q.2 : ℤ)) =
          ((P.1 : ℤ) * h + detH_c (N : ℤ) hu hcop * ((edgeD ℓ : ℤ) * t'),
           (P.2 : ℤ) * h + detH_d (N : ℤ) hu hcop * ((edgeD ℓ : ℤ) * t')) := by
  intro t'
  have hPf := Finset.mem_filter.mp hP
  have hQf := Finset.mem_filter.mp hQ
  have hu : 1 ≤ P.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hPf.1).1).1
  have hcop : Nat.Coprime P.1 P.2 := hPf.2.2.2.2.2.1
  have huN : Nat.Coprime P.1 N := hPf.2.2.2.2.2.2.1
  have hPlam : ((P.2 : ℤ) : ZMod N) = (l : ZMod N) * ((P.1 : ℤ) : ZMod N) := hPf.2.2.2.2.2.2.2.2.1
  have hQ_enl : Q ∈ physEnlargedBlock N U V l :=
    Finset.mem_filter.mpr ⟨hQf.1, hQf.2.1, hQf.2.2.1, hQf.2.2.2.1, hQf.2.2.2.2.1,
      physBlock_subset_enlargedBlock (NeZero.pos N)
        ⟨by simpa [Int.gcd] using hQf.2.2.2.2.2.1,
         (dvd_sub_lamOf_iff l Q.1 Q.2).mpr hQf.2.2.2.2.2.2.2.2.1⟩⟩
  have hcoords := physEnlargedBlock_G_N_coords hU hV l ⟨hPf.2.1, hPf.2.2.1⟩ ⟨hPf.2.2.2.1, hPf.2.2.2.2.1⟩
    hu hcop huN hPlam
  dsimp only at hcoords
  rcases hcoords with ⟨_, hdet_scale, hfwd, hZP, _⟩
  have hfq := hfwd Q hQ_enl
  let w_P : ℤ := ((P.2 : ℤ) - lamOf l * (P.1 : ℤ)) / (N : ℤ)
  let d'_P : ℤ := (detH_d (N : ℤ) hu hcop - lamOf l * detH_c (N : ℤ) hu hcop) / (N : ℤ)
  let zQ : ℤ × ℤ := (d'_P * (Q.1 : ℤ) - detH_c (N : ℤ) hu hcop * (((Q.2 : ℤ) - lamOf l * (Q.1 : ℤ)) / (N : ℤ)),
    -w_P * (Q.1 : ℤ) + (P.1 : ℤ) * (((Q.2 : ℤ) - lamOf l * (Q.1 : ℤ)) / (N : ℤ)))
  have hG_zQ : ((P.1 : ℤ) * zQ.1 + detH_c (N : ℤ) hu hcop * zQ.2,
      (P.2 : ℤ) * zQ.1 + detH_d (N : ℤ) hu hcop * zQ.2) = ((Q.1 : ℤ), (Q.2 : ℤ)) := hfq.2.2.1
  have hint_natAbs_r : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
    have h2 : ((z.natAbs : ℕ) : ℤ) = |z| := by
      cases abs_cases z with | inl h => rw [h.1]; omega | inr h => rw [h.1]; omega
    have h3 : (((z.natAbs : ℕ) : ℤ) : ℝ) = ((|z| : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) h2
    rw [← Int.cast_natCast, h3, Int.cast_abs]
  -- Check `zQ.2 = edgeD ℓ * t'`!
  have hzQ2 : zQ.2 = (edgeD ℓ : ℤ) * t' := by
    have hdet1 : det2 ((P.1 : ℤ), (P.2 : ℤ)) ((Q.1 : ℤ), (Q.2 : ℤ)) = (N : ℤ) * zQ.2 := by
      have hP_G : ((P.1 : ℤ) * 1 + detH_c (N : ℤ) hu hcop * 0, (P.2 : ℤ) * 1 + detH_d (N : ℤ) hu hcop * 0) =
          ((P.1 : ℤ), (P.2 : ℤ)) := by simp
      rw [← hP_G, ← hG_zQ]
      exact (hdet_scale (1, 0) zQ).trans (by unfold det2; ring)
    have hN0 : (N : ℤ) ≠ 0 := by have := NeZero.pos N; omega
    have hdivN : det2 ((P.1 : ℤ), (P.2 : ℤ)) ((Q.1 : ℤ), (Q.2 : ℤ)) / (N : ℤ) = zQ.2 := by
      rw [hdet1, Int.mul_ediv_cancel_left _ hN0]
    have hD_dvd_zQ2 : (edgeD ℓ : ℤ) ∣ zQ.2 := by
      rcases hND_dvd with ⟨q, hq⟩
      exact ⟨q, mul_left_cancel₀ hN0 (by linarith [hdet1, hq])⟩
    dsimp only [t']; rw [hdivN]; exact (Int.mul_ediv_cancel' hD_dvd_zQ2).symm
  refine ⟨zQ.1, ?_, ?_, ?_, fun hu' hcop' => ?_⟩
  · -- `t' ∈ concreteEdgeTbox Y`
    have hlt5 : |(t' : ℝ) / Y| ≤ 5 := ht_le5
    rw [abs_div, abs_of_pos hY, div_le_iff₀ hY] at hlt5
    have ht_le : |t'| ≤ (Nat.floor (5 * Y) : ℤ) := by
      have hnat : t'.natAbs ≤ Nat.floor (5 * Y) := Nat.le_floor (by rw [hint_natAbs_r]; exact hlt5)
      have : |t'| = (t'.natAbs : ℤ) := (Int.natCast_natAbs t').symm
      rw [this]; exact_mod_cast hnat
    exact Finset.mem_Icc.mpr (abs_le.mp ht_le)
  · -- `zQ.1 ∈ (concreteEdgeHbox N U V).filter (Coprime · (D * t'))`
    have hprim_zQ : Int.gcd zQ.1 zQ.2 = 1 := (Finset.mem_filter.mp hfq.1).2
    have hcop_ht : Nat.Coprime zQ.1.natAbs ((edgeD ℓ : ℤ) * t').natAbs := by
      rw [← hzQ2]; exact hprim_zQ
    have hsp := detHCompletion_spec (N : ℤ) hu hcop
    have hP1_pos_r : (0 : ℝ) < (P.1 : ℝ) := by exact_mod_cast hu
    have hr'_rng : 0 ≤ (detH_c (N : ℤ) hu hcop : ℝ) / (P.1 : ℝ) ∧
        (detH_c (N : ℤ) hu hcop : ℝ) / (P.1 : ℝ) ≤ 1 :=
      ⟨div_nonneg (by exact_mod_cast hsp.1) (le_of_lt hP1_pos_r),
       (div_le_one hP1_pos_r).mpr (by exact_mod_cast le_of_lt hsp.2.1)⟩
    have hG_real : ((P.1 : ℝ) * tau' ((detH_c (N : ℤ) hu hcop : ℝ) / (P.1 : ℝ)) zQ = (Q.1 : ℝ)) ∧
        ((P.2 : ℝ) * tau' ((detH_c (N : ℤ) hu hcop : ℝ) / (P.1 : ℝ)) zQ +
          (N : ℝ) * (zQ.2 : ℝ) / (P.1 : ℝ) = (Q.2 : ℝ)) := by
      have h1 : (P.1 : ℤ) * zQ.1 + detH_c (N : ℤ) hu hcop * zQ.2 = (Q.1 : ℤ) := congrArg Prod.fst hG_zQ
      have h2 : (P.2 : ℤ) * zQ.1 + detH_d (N : ℤ) hu hcop * zQ.2 = (Q.2 : ℤ) := congrArg Prod.snd hG_zQ
      have hd''_r : (detH_d (N : ℤ) hu hcop : ℝ) = ((P.2 : ℝ) * (detH_c (N : ℤ) hu hcop : ℝ) + (N : ℝ)) / (P.1 : ℝ) := by
        have : (P.1 : ℝ) * (detH_d (N : ℤ) hu hcop : ℝ) = (P.2 : ℝ) * (detH_c (N : ℤ) hu hcop : ℝ) + (N : ℝ) := by
          exact_mod_cast (show (P.1 : ℤ) * detH_d (N : ℤ) hu hcop = (P.2 : ℤ) * detH_c (N : ℤ) hu hcop + (N : ℤ) by linarith [hsp.2.2.2.1])
        exact (eq_div_iff (ne_of_gt hP1_pos_r)).mpr (by linarith)
      unfold tau'
      constructor
      · have h1r : (P.1 : ℝ) * (zQ.1 : ℝ) + (detH_c (N : ℤ) hu hcop : ℝ) * (zQ.2 : ℝ) = (Q.1 : ℝ) := by exact_mod_cast h1
        rw [← h1r]; field_simp [ne_of_gt hP1_pos_r]
      · have h2r : (P.2 : ℝ) * (zQ.1 : ℝ) + (detH_d (N : ℤ) hu hcop : ℝ) * (zQ.2 : ℝ) = (Q.2 : ℝ) := by exact_mod_cast h2
        rw [← h2r, hd''_r]; field_simp [ne_of_gt hP1_pos_r]; ring
    have hcb := cG_N_coord_bounds (by exact_mod_cast NeZero.pos N : (0 : ℝ) < (N : ℝ)) hU hV
      ⟨hPf.2.1, hPf.2.2.1⟩ ⟨hPf.2.2.2.1, hPf.2.2.2.2.1⟩ hr'_rng
      ⟨hG_real.1.symm ▸ hQf.2.1, hG_real.1.symm ▸ hQf.2.2.1⟩
      ⟨hG_real.2.symm ▸ hQf.2.2.2.1, hG_real.2.symm ▸ hQf.2.2.2.2.1⟩
    have hh_abs : |zQ.1| ≤ (Nat.floor (544 * U * V / (N : ℝ)) : ℤ) + 16 := by
      have h1 : |(zQ.1 : ℝ)| ≤ 16 + 544 * U * V / (N : ℝ) := by linarith [hcb.2.1, hcb.2.2]
      have hnat : zQ.1.natAbs ≤ Nat.floor (544 * U * V / (N : ℝ)) + 16 := by
        have hfl : zQ.1.natAbs ≤ Nat.floor (544 * U * V / (N : ℝ) + (16 : ℕ)) :=
          Nat.le_floor (by rw [hint_natAbs_r]; push_cast; linarith)
        have hnn : 0 ≤ 544 * U * V / (N : ℝ) := by positivity
        rw [Nat.floor_add_natCast hnn 16] at hfl
        exact hfl
      have : |zQ.1| = (zQ.1.natAbs : ℤ) := (Int.natCast_natAbs zQ.1).symm
      rw [this]; exact_mod_cast hnat
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hh_abs), hcop_ht⟩
  · -- `P ∈ oneEdgeFailRoots ...`
    have hsp := detHCompletion_spec (N : ℤ) hu hcop
    have hP1_pos_r : (0 : ℝ) < (P.1 : ℝ) := by exact_mod_cast hu
    have hbox_P : P ∈ Finset.Icc 1 (Nat.floor (16 * U)) ×ˢ Finset.Icc 1 (Nat.floor (16 * V)) := by
      rcases Finset.mem_product.mp hPf.1 with ⟨h1, h2⟩
      exact Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h2).1,
        (Finset.mem_Icc.mp h2).2.trans (Nat.floor_mono (by linarith))⟩⟩
    have hI1 : (P.1 : ℝ) / U ∈ Set.Icc (1 : ℝ) 16 :=
      ⟨(one_le_div hU).mpr hPf.2.1, (div_le_iff₀ hU).mpr (by linarith [hPf.2.2.1])⟩
    have hI2 : (P.2 : ℝ) / V ∈ Set.Icc (1 : ℝ) 2 :=
      ⟨(one_le_div hV).mpr hPf.2.2.2.1, (div_le_iff₀ hV).mpr (by linarith [hPf.2.2.2.2.1])⟩
    have hI3 : (detH_c (N : ℤ) hu hcop : ℝ) / (P.1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (by exact_mod_cast hsp.1) (le_of_lt hP1_pos_r),
       (div_lt_one hP1_pos_r).mpr (by exact_mod_cast hsp.2.1)⟩
    have hedge : edgeConditions (edgeD ℓ) (edgeA ℓ) (edgeB ℓ) P.1 (detH_c (N : ℤ) hu hcop) zQ.1 ((edgeD ℓ : ℤ) * t') := by
      have hDb_dvd : edgeD ℓ * edgeB ℓ ∣ P.1 := by
        have hprod : edgeD ℓ * edgeB ℓ = ∏ i : Fin 26, ∏ j : Fin (concreteJ L + 1), (leftRootOfEdge ℓ).1 i j := by
          unfold edgeD edgeB leftRootOfEdge; rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl (fun i _ => by rw [Fin.prod_univ_castSucc]; rfl)
        rw [hprod]
        apply Finset.prod_dvd_of_isRelPrime
        · intro i₁ _ i₂ _ hne
          exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.prod_left (fun j₁ _ =>
            Nat.Coprime.prod_right (fun j₂ _ => (Nat.coprime_primes
              (mem_omega27Band_iff.mp (((leftRootOfEdge ℓ).2 i₁).1 j₁)).1
              (mem_omega27Band_iff.mp (((leftRootOfEdge ℓ).2 i₂).1 j₂)).1).mpr
                (fun heq => Finset.disjoint_left.mp (hP_disj hne) (((leftRootOfEdge ℓ).2 i₁).1 j₁)
                  (heq ▸ ((leftRootOfEdge ℓ).2 i₂).1 j₂)))))
        · intro i _
          apply Finset.prod_dvd_of_isRelPrime
          · intro j₁ _ j₂ _ hne
            exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
              (mem_omega27Band_iff.mp (((leftRootOfEdge ℓ).2 i).1 j₁)).1
              (mem_omega27Band_iff.mp (((leftRootOfEdge ℓ).2 i).1 j₂)).1).mpr
                (fun heq => hne (((leftRootOfEdge ℓ).2 i).2 heq)))
          · intro j _; exact hP_dvd i j
      have hDa_dvd : edgeD ℓ * edgeA ℓ ∣ Q.1 := by
        have hprod : edgeD ℓ * edgeA ℓ = ∏ i : Fin 26, ∏ j : Fin (concreteJ L + 1), (rightRootOfEdge ℓ).1 i j := by
          unfold edgeD edgeA rightRootOfEdge; rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [Fin.prod_univ_castSucc]; congr 1
          · exact Finset.prod_congr rfl (fun j _ => by simp [j.2])
          · simp
        rw [hprod]
        apply Finset.prod_dvd_of_isRelPrime
        · intro i₁ _ i₂ _ hne
          exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.prod_left (fun j₁ _ =>
            Nat.Coprime.prod_right (fun j₂ _ => (Nat.coprime_primes
              (mem_omega27Band_iff.mp (((rightRootOfEdge ℓ).2 i₁).1 j₁)).1
              (mem_omega27Band_iff.mp (((rightRootOfEdge ℓ).2 i₂).1 j₂)).1).mpr
                (fun heq => Finset.disjoint_left.mp (hP_disj hne) (((rightRootOfEdge ℓ).2 i₁).1 j₁)
                  (heq ▸ ((rightRootOfEdge ℓ).2 i₂).1 j₂)))))
        · intro i _
          apply Finset.prod_dvd_of_isRelPrime
          · intro j₁ _ j₂ _ hne
            exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
              (mem_omega27Band_iff.mp (((rightRootOfEdge ℓ).2 i).1 j₁)).1
              (mem_omega27Band_iff.mp (((rightRootOfEdge ℓ).2 i).1 j₂)).1).mpr
                (fun heq => hne (((rightRootOfEdge ℓ).2 i).2 heq)))
          · intro j _; exact hQ_dvd i j
      refine ⟨fun p _ hpb => (ZMod.natCast_eq_zero_iff P.1 p).mpr (hpb.trans hDb_dvd), fun p _ hpa => ?_⟩
      have hQ1_eq : (P.1 : ℤ) * zQ.1 + detH_c (N : ℤ) hu hcop * ((edgeD ℓ : ℤ) * t') = (Q.1 : ℤ) := by
        rw [← hzQ2]; exact congrArg Prod.fst hG_zQ
      have h0 : (Q.1 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff Q.1 p).mpr (hpa.trans hDa_dvd)
      have hc := congrArg (fun z : ℤ => (z : ZMod p)) hQ1_eq
      push_cast at hc ⊢
      exact hc.trans h0
    have hbad_P : (detH_c (N : ℤ) hu hcop : ℝ) / (P.1 : ℝ) ∈
        (concreteGoodStateData N L Y hP_disj hV_pos hY (edgeRootPrimes ℓ)).badSet := by
      have henl_P : InEnlargedBlock N (lamOf l) ((P.1 : ℤ), (P.2 : ℤ)) :=
        physBlock_subset_enlargedBlock (NeZero.pos N)
          ⟨by simpa [Int.gcd] using hcop, (dvd_sub_lamOf_iff l P.1 P.2).mpr hPlam⟩
      have hceq : physC l hu henl_P = detH_c (N : ℤ) hu hcop := physC_eq_detH_c l hu hcop henl_P
      simpa [physR, hceq] using hfail
    simp only [oneEdgeFailRoots, edgeRoots, Finset.mem_filter]
    exact ⟨⟨hbox_P, hI1, hI2, hu, hcop, hI3, hedge⟩, hu, hcop, by rw [← hzQ2]; exact hfq.2.1, hbad_P⟩
  · rw [← hzQ2]; exact hG_zQ.symm

/-- Shared helper for Proposition 4.5(2): `physS` cancels on both direct and adjoint one-edge
inner products, and evaluates `((1 - Π) f_l) s` and `‖(Π f_l) s‖`. -/
private lemma phys_oneEdge_op_helpers {N : ℕ} [NeZero N] {U V d₀ M N₂ Y L Z : ℝ}
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) (l : (ZMod N)ˣ) :
    let f_l := ∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P
    let K_l := physS_op N U V L l ∘ₗ physT_op N U V d₀ Y L l ∘ₗ physS_op N U V L l
    let P_l := physPi_op N U V Y L hP_disj hV_pos hY l
    ⟪(1 - P_l) f_l, K_l f_l⟫_ℂ = ⟪(1 - P_l) f_l, physT_op N U V d₀ Y L l f_l⟫_ℂ ∧
    ⟪(1 - P_l) f_l, (LinearMap.adjoint K_l) (P_l f_l)⟫_ℂ =
      ⟪(1 - P_l) f_l, (LinearMap.adjoint (physT_op N U V d₀ Y L l)) (P_l f_l)⟫_ℂ ∧
    (∀ s : PhysState N U V L l,
      ((1 - P_l) f_l) s =
        if s.1.1 ∈ physVblk N U V M N₂ L Z l ∧
          physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
            (Finset.mem_filter.mp s.2.1).2.2.2.2.2 ∈
            (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes s.1.2)).badSet
        then physCoeff N L α β s.1.1 else 0) ∧
    (∀ s : PhysState N U V L l,
      ‖(P_l f_l) s‖ ≤ if s.1.1 ∈ physVblk N U V M N₂ L Z l then (1 : ℝ) else 0) := by
  intro f_l K_l P_l
  have hcoeff_le1 : ∀ P : ℕ × ℕ, ‖physCoeff N L α β P‖ ≤ 1 := fun P => by
    unfold physCoeff; rw [norm_mul, norm_star]; exact mul_le_one₀ (hα _) (norm_nonneg _) (hβ _)
  obtain ⟨hS_sa, _, hSf⟩ := physS_physPi_selfAdjoint_and_inv U V Y L hP_disj hV_pos hY l
  have hmul_lin : ∀ M₁ M₂ : Matrix (PhysState N U V L l) (PhysState N U V L l) ℂ,
      M₁.toEuclideanLin ∘ₗ M₂.toEuclideanLin = (M₁ * M₂).toEuclideanLin := by
    intro M₁ M₂; ext v s
    change (M₁ *ᵥ (M₂ *ᵥ v.ofLp)) s = ((M₁ * M₂) *ᵥ v.ofLp) s
    rw [Matrix.mulVec_mulVec]
  have hcomm : P_l ∘ₗ physS_op N U V L l = physS_op N U V L l ∘ₗ P_l := by
    dsimp only [P_l, physPi_op, physS_op]
    rw [hmul_lin, hmul_lin, physPi_comm_physS]
  have hSf_l : physS_op N U V L l f_l = f_l := hSf _ _
  have hSPf : physS_op N U V L l (P_l f_l) = P_l f_l := by
    have := congrArg (fun g => g f_l) hcomm
    dsimp only [LinearMap.comp_apply] at this
    rw [← this, hSf_l]
  have hS1Pf : physS_op N U V L l ((1 - P_l) f_l) = (1 - P_l) f_l := by
    simp [map_sub, hSf_l, hSPf]
  have hPf_val : ∀ s : PhysState N U V L l, (P_l f_l) s =
      if physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
          (Finset.mem_filter.mp s.2.1).2.2.2.2.2 ∉
          (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes s.1.2)).badSet
      then f_l s else 0 := by
    intro s
    change (physPi_mat N U V Y L hP_disj hV_pos hY l *ᵥ f_l.ofLp) s = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s]
    · unfold physPi_mat
      by_cases h : physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
          (Finset.mem_filter.mp s.2.1).2.2.2.2.2 ∉
          (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes s.1.2)).badSet <;> simp [h]
    · intro t _ hne; simp [physPi_mat, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ s) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [K_l, LinearMap.comp_apply]
    rw [hSf_l, ← LinearMap.adjoint_inner_left (physS_op N U V L l), hS_sa, hS1Pf]
  · have hK_adj : LinearMap.adjoint K_l =
        physS_op N U V L l ∘ₗ LinearMap.adjoint (physT_op N U V d₀ Y L l) ∘ₗ physS_op N U V L l := by
      dsimp only [K_l]; rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, hS_sa, LinearMap.comp_assoc]
    rw [hK_adj]
    dsimp only [LinearMap.comp_apply]
    rw [hSPf, ← LinearMap.adjoint_inner_left (physS_op N U V L l), hS_sa, hS1Pf]
  · intro s
    have hsub : ((1 - P_l) f_l) s = f_l s - (P_l f_l) s := rfl
    rw [hsub, hPf_val s]
    have hfv : f_l s = if s.1.1 ∈ physVblk N U V M N₂ L Z l then physCoeff N L α β s.1.1 else 0 :=
      physF_apply (physVblk N U V M N₂ L Z l) (physCoeff N L α β) s
    rw [hfv]
    by_cases h1 : s.1.1 ∈ physVblk N U V M N₂ L Z l <;>
    by_cases h2 : physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
        (Finset.mem_filter.mp s.2.1).2.2.2.2.2 ∈
        (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes s.1.2)).badSet <;>
    simp [h1, h2]
  · intro s
    rw [hPf_val s]
    have hfv : f_l s = if s.1.1 ∈ physVblk N U V M N₂ L Z l then physCoeff N L α β s.1.1 else 0 :=
      physF_apply (physVblk N U V M N₂ L Z l) (physCoeff N L α β) s
    rw [hfv]
    split_ifs <;> simp [hcoeff_le1]

/-- Proof-irrelevant congruence for `detH_c` and `detH_d` when two root pairs are equal. -/
private lemma detH_cd_congr (N : ℤ) {P₁ P₂ : ℕ × ℕ} (hP : P₁ = P₂)
    (hu1 : 1 ≤ P₁.1) (hc1 : Nat.Coprime P₁.1 P₁.2)
    (hu2 : 1 ≤ P₂.1) (hc2 : Nat.Coprime P₂.1 P₂.2) :
    detH_c N hu1 hc1 = detH_c N hu2 hc2 ∧ detH_d N hu1 hc1 = detH_d N hu2 hc2 := by
  subst hP; exact ⟨rfl, rfl⟩

/-- Helper: reconstruct equal `ℕ × ℕ` pairs from equal determinant-lift representations without
triggering `isDefEq` on large `Classical.choose` proof terms or `Prod.eta`. -/
private lemma detH_pair_eq {P₁ P₂ Q₁ Q₂ : ℕ × ℕ}
    {h₁ h₂ k₁ k₂ c₁ d₁ c₂ d₂ : ℤ}
    (h1 : ((Q₁.1 : ℤ), (Q₁.2 : ℤ)) = ((P₁.1 : ℤ) * h₁ + c₁ * k₁, (P₁.2 : ℤ) * h₁ + d₁ * k₁))
    (h2 : ((Q₂.1 : ℤ), (Q₂.2 : ℤ)) = ((P₂.1 : ℤ) * h₂ + c₂ * k₂, (P₂.2 : ℤ) * h₂ + d₂ * k₂))
    (hP : P₁ = P₂) (hh : h₁ = h₂) (hk : k₁ = k₂)
    (hc : c₁ = c₂) (hd : d₁ = d₂) :
    Q₁ = Q₂ := by
  subst hP hh hk hc hd
  have hz : ((Q₁.1 : ℤ), (Q₁.2 : ℤ)) = ((Q₂.1 : ℤ), (Q₂.2 : ℤ)) := h1.trans h2.symm
  have hq : (Q₁.1 : ℤ) = (Q₂.1 : ℤ) := congrArg Prod.fst hz
  have hr : (Q₁.2 : ℤ) = (Q₂.2 : ℤ) := congrArg Prod.snd hz
  exact Prod.ext (by exact_mod_cast hq) (by exact_mod_cast hr)

/-- Shared one-edge RHS sigma-set `R_set` (`(ℓ, t', h, P)`). -/
private noncomputable def physOneEdgeRSet (N : ℕ) (U V d₀ Y L : ℝ)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y) :
    Finset ((_ : ConcreteEdgeList N L (concreteJ L)) × (_ : ℤ) × (_ : ℤ) × (ℕ × ℕ)) :=
  (concreteEdgeLists N L d₀).sigma fun ℓ =>
    (concreteEdgeTbox Y).sigma fun t' =>
      ((concreteEdgeHbox N U V).filter (fun h => Nat.Coprime h.natAbs ((edgeD ℓ : ℤ) * t').natAbs)).sigma fun h =>
        oneEdgeFailRoots U V N (edgeD ℓ) (edgeA ℓ) (edgeB ℓ) h ((edgeD ℓ : ℤ) * t')
          (concreteGoodStateData N L Y hP_disj hV_pos hY (edgeRootPrimes ℓ))

/-- Shared one-edge RHS unfolding: `(∑ ℓ, concreteEdgeWeight * ...) * (U * V) = ∑ x ∈ physOneEdgeRSet, ...`. -/
private lemma phys_oneEdge_RHS_eq {N : ℕ} {U V d₀ Y L : ℝ} (hUV_pos : 0 < U * V)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y)
    (ψF : ℤ → ℝ) :
    ∑ ℓ ∈ concreteEdgeLists N L d₀,
      concreteEdgeWeight N L d₀ ℓ *
        (∑ t' ∈ concreteEdgeTbox Y,
          ∑ h ∈ (concreteEdgeHbox N U V).filter (fun h => Nat.Coprime h.natAbs ((edgeD ℓ : ℤ) * t').natAbs),
            ψF t' *
              ((if t' = (edgeB ℓ : ℤ) - (edgeA ℓ : ℤ) then (1 : ℝ) else 0) +
                |concreteKmaj L Y (t' - ((edgeB ℓ : ℤ) - (edgeA ℓ : ℤ)))|) *
              (((oneEdgeFailRoots U V N (edgeD ℓ) (edgeA ℓ) (edgeB ℓ) h ((edgeD ℓ : ℤ) * t')
                (concreteGoodStateData N L Y hP_disj hV_pos hY (edgeRootPrimes ℓ))).card : ℝ) / (U * V))) * (U * V) =
    ∑ x ∈ physOneEdgeRSet N U V d₀ Y L hP_disj hV_pos hY,
      concreteEdgeWeight N L d₀ x.1 *
        (ψF x.2.1 *
          ((if x.2.1 = (edgeB x.1 : ℤ) - (edgeA x.1 : ℤ) then (1 : ℝ) else 0) +
            |concreteKmaj L Y (x.2.1 - ((edgeB x.1 : ℤ) - (edgeA x.1 : ℤ)))|)) := by
  simp only [physOneEdgeRSet, Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t' _ => ?_)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  set C : ℝ := ((oneEdgeFailRoots U V N (edgeD ℓ) (edgeA ℓ) (edgeB ℓ) h ((edgeD ℓ : ℤ) * t')
    (concreteGoodStateData N L Y hP_disj hV_pos hY (edgeRootPrimes ℓ))).card : ℝ)
  set W : ℝ := concreteEdgeWeight N L d₀ ℓ
  set F : ℝ := ψF t' *
    ((if t' = (edgeB ℓ : ℤ) - (edgeA ℓ : ℤ) then (1 : ℝ) else 0) +
      |concreteKmaj L Y (t' - ((edgeB ℓ : ℤ) - (edgeA ℓ : ℤ)))|)
  symm
  trans (C * (W * F))
  · exact (Finset.sum_const (W * F)).trans (nsmul_eq_mul _ _)
  · have hne : U * V ≠ 0 := ne_of_gt hUV_pos
    rw [show W * (F * (C / (U * V)) * (U * V)) = C * (W * F) * ((U * V) / (U * V)) by ring,
      div_self hne, mul_one]

/-- Active index set `D_idx` for direct one-edge domination. -/
private noncomputable def physOneEdgeDirectIdx (N : ℕ) [NeZero N] (U V d₀ M N₂ Y L Z : ℝ)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y) :
    Finset ((l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l) :=
  (Finset.univ : Finset ((l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l)).filter fun x =>
    let s := x.2.1; let t := x.2.2
    let Dval := rootListD s.1.2
    let detv := det2 ((s.1.1.1 : ℤ), (s.1.1.2 : ℤ)) ((t.1.1.1 : ℤ), (t.1.1.2 : ℤ))
    let t' := (detv / (N : ℤ)) / (Dval : ℤ)
    s.1.1 ∈ physVblk N U V M N₂ L Z x.1 ∧ t.1.1 ∈ physVblk N U V M N₂ L Z x.1 ∧
    physR x.1 (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
      (Finset.mem_filter.mp s.2.1).2.2.2.2.2 ∈
      (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes s.1.2)).badSet ∧
    physEdgeCompat s.1.2 t.1.2 ∧ ((N : ℤ) * (Dval : ℤ)) ∣ detv ∧
    d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * d₀ ∧
    concretePsi1 ((t' : ℝ) / Y) ≠ 0

/-- Direct one-edge LHS bound by `∑ x ∈ physOneEdgeDirectIdx, σ * ‖physT_mat ...‖`. -/
private lemma phys_oneEdge_direct_LHS_le {N : ℕ} [NeZero N] {U V d₀ M N₂ Y L Z : ℝ}
    (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    (∑ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P
      let K_l := physS_op N U V L l ∘ₗ physT_op N U V d₀ Y L l ∘ₗ physS_op N U V L l
      σ * ‖⟪(1 - physPi_op N U V Y L hP_disj hV_pos hY l) f_l, K_l f_l⟫_ℂ‖) ≤
    ∑ x ∈ physOneEdgeDirectIdx N U V d₀ M N₂ Y L Z hP_disj hV_pos hY,
      σ * ‖physT_mat N U V d₀ Y L x.1 x.2.1 x.2.2‖ := by
  intro σ
  have hσ_pos : 0 < σ := Finset.prod_pos (fun i _ => pow_pos (inv_pos.mpr (hV_pos i)) _)
  have hcoeff_le1 : ∀ P : ℕ × ℕ, ‖physCoeff N L α β P‖ ≤ 1 := fun P => by
    unfold physCoeff; rw [norm_mul, norm_star]; exact mul_le_one₀ (hα _) (norm_nonneg _) (hβ _)
  let D_idx := physOneEdgeDirectIdx N U V d₀ M N₂ Y L Z hP_disj hV_pos hY
  have hterm_l : ∀ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P
      let K_l := physS_op N U V L l ∘ₗ physT_op N U V d₀ Y L l ∘ₗ physS_op N U V L l
      σ * ‖⟪(1 - physPi_op N U V Y L hP_disj hV_pos hY l) f_l, K_l f_l⟫_ℂ‖ ≤
      ∑ st : PhysState N U V L l × PhysState N U V L l,
        if (⟨l, st⟩ : (l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l) ∈ D_idx then
          σ * ‖physT_mat N U V d₀ Y L l st.1 st.2‖
        else 0 := by
    intro l f_l K_l
    obtain ⟨hSc1, _, h1Pf, _⟩ := phys_oneEdge_op_helpers (d₀ := d₀) (M := M) (N₂ := N₂) (Z := Z) hP_disj hV_pos hY hα hβ l
    dsimp only at hSc1 h1Pf
    rw [hSc1, PiLp.inner_apply]
    have hf_val : ∀ t : PhysState N U V L l,
        (∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P) t =
          if t.1.1 ∈ physVblk N U V M N₂ L Z l then physCoeff N L α β t.1.1 else 0 :=
      fun t => physF_apply (physVblk N U V M N₂ L Z l) (physCoeff N L α β) t
    have hT_val : ∀ s : PhysState N U V L l,
        physT_op N U V d₀ Y L l (∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P) s =
          ∑ t : PhysState N U V L l, physT_mat N U V d₀ Y L l s t *
            (∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P) t := fun _ => rfl
    simp_rw [hT_val, RCLike.inner_apply, Finset.sum_mul, h1Pf, hf_val]
    rw [← Finset.sum_product']
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (le_of_lt hσ_pos)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun st _ => ?_)
    by_cases hmem : (⟨l, st⟩ : (l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l) ∈ D_idx
    · rw [if_pos hmem]
      have h1 := (Finset.mem_filter.mp hmem).2
      rw [if_pos h1.2.1, if_pos ⟨h1.1, h1.2.2.1⟩, norm_mul, norm_mul, Complex.norm_conj]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hσ_pos)
      have hb1 := mul_le_mul (hcoeff_le1 st.2.1.1) (hcoeff_le1 st.1.1.1) (norm_nonneg _) zero_le_one
      calc
        ‖physT_mat N U V d₀ Y L l st.1 st.2‖ * ‖physCoeff N L α β st.2.1.1‖ * ‖physCoeff N L α β st.1.1.1‖
            = ‖physT_mat N U V d₀ Y L l st.1 st.2‖ * (‖physCoeff N L α β st.2.1.1‖ * ‖physCoeff N L α β st.1.1.1‖) := by ring
        _ ≤ ‖physT_mat N U V d₀ Y L l st.1 st.2‖ * 1 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = ‖physT_mat N U V d₀ Y L l st.1 st.2‖ := mul_one _
    · rw [if_neg hmem]
      have h0 : physT_mat N U V d₀ Y L l st.1 st.2 *
          (if st.2.1.1 ∈ physVblk N U V M N₂ L Z l then physCoeff N L α β st.2.1.1 else 0) *
          (starRingEnd ℂ) (if st.1.1.1 ∈ physVblk N U V M N₂ L Z l ∧
            physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp st.1.2.1).1).1).1
              (Finset.mem_filter.mp st.1.2.1).2.2.2.2.2 ∈
              (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes st.1.1.2)).badSet
          then physCoeff N L α β st.1.1.1 else 0) = 0 := by
        by_cases hA : st.1.1.1 ∈ physVblk N U V M N₂ L Z l ∧ st.2.1.1 ∈ physVblk N U V M N₂ L Z l ∧
            physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp st.1.2.1).1).1).1
              (Finset.mem_filter.mp st.1.2.1).2.2.2.2.2 ∈
              (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes st.1.1.2)).badSet
        · unfold physT_mat
          by_cases hB : physEdgeCompat st.1.1.2 st.2.1.2 ∧
              ((N : ℤ) * (rootListD st.1.1.2 : ℤ)) ∣ det2 ((st.1.1.1.1 : ℤ), (st.1.1.1.2 : ℤ)) ((st.2.1.1.1 : ℤ), (st.2.1.1.2 : ℤ)) ∧
              d₀ ≤ (rootListD st.1.1.2 : ℝ) ∧ (rootListD st.1.1.2 : ℝ) < 2 * d₀
          · have hpsi0 : concretePsi1 (((((det2 ((st.1.1.1.1 : ℤ), (st.1.1.1.2 : ℤ)) ((st.2.1.1.1 : ℤ), (st.2.1.1.2 : ℤ)) / (N : ℤ)) /
                (rootListD st.1.1.2 : ℤ) : ℤ) : ℝ) / Y)) = 0 := by
              by_contra hne
              exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.1, hA.2.1, hA.2.2,
                hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, hne⟩)
            rw [if_pos hB, hpsi0]; simp only [mul_zero, zero_mul, Complex.ofReal_zero]
          · rw [if_neg hB]; simp only [zero_mul]
        · have : ¬ (st.1.1.1 ∈ physVblk N U V M N₂ L Z l ∧
              physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp st.1.2.1).1).1).1
                (Finset.mem_filter.mp st.1.2.1).2.2.2.2.2 ∈
                (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes st.1.1.2)).badSet) ∨
              st.2.1.1 ∉ physVblk N U V M N₂ L Z l := by tauto
          rcases this with h1 | h2
          · rw [if_neg h1, map_zero, mul_zero]
          · rw [if_neg h2, mul_zero, zero_mul]
      rw [h0, norm_zero, mul_zero]
  calc
    _ ≤ ∑ l : (ZMod N)ˣ, ∑ st : PhysState N U V L l × PhysState N U V L l,
          if (⟨l, st⟩ : (l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l) ∈ D_idx then
            σ * ‖physT_mat N U V d₀ Y L l st.1 st.2‖
          else 0 := Finset.sum_le_sum (fun l _ => hterm_l l)
    _ = ∑ x ∈ D_idx, σ * ‖physT_mat N U V d₀ Y L x.1 x.2.1 x.2.2‖ := by
          rw [← Fintype.sum_sigma (f := fun x : (l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l =>
            if x ∈ D_idx then σ * ‖physT_mat N U V d₀ Y L x.1 x.2.1 x.2.2‖ else 0)]
          rw [Finset.sum_ite_mem Finset.univ D_idx, Finset.univ_inter]

/-- Element-wise map from `physOneEdgeDirectIdx` into `physOneEdgeRSet` with weight domination
and determinant-lift reconstruction (extracted to keep `phys_oneEdge_direct_le` well below heartbeat cap). -/
private lemma phys_oneEdge_direct_map {N : ℕ} [NeZero N] {U V d₀ M N₂ Y L Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd0 : 0 < d₀) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (x : (l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l)
    (hx : x ∈ physOneEdgeDirectIdx N U V d₀ M N₂ Y L Z hP_disj hV_pos hY) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    ∃ y ∈ physOneEdgeRSet N U V d₀ Y L hP_disj hV_pos hY,
      σ * ‖physT_mat N U V d₀ Y L x.1 x.2.1 x.2.2‖ ≤
        concreteEdgeWeight N L d₀ y.1 *
          (|concretePsi1 ((y.2.1 : ℝ) / Y)| *
            ((if y.2.1 = (edgeB y.1 : ℤ) - (edgeA y.1 : ℤ) then (1 : ℝ) else 0) +
              |concreteKmaj L Y (y.2.1 - ((edgeB y.1 : ℤ) - (edgeA y.1 : ℤ)))|)) ∧
      y.1 = edgeListOfPair (Finset.mem_filter.mp hx).2.2.2.2.1 ∧
      y.2.1 = (det2 ((x.2.1.1.1.1 : ℤ), (x.2.1.1.1.2 : ℤ)) ((x.2.2.1.1.1 : ℤ), (x.2.2.1.1.2 : ℤ)) / (N : ℤ)) /
        (edgeD y.1 : ℤ) ∧
      y.2.2.2 = x.2.1.1.1 ∧
      ∀ (hu : 1 ≤ x.2.1.1.1.1) (hcop : Nat.Coprime x.2.1.1.1.1 x.2.1.1.1.2),
        ((x.2.2.1.1.1 : ℤ), (x.2.2.1.1.2 : ℤ)) =
          ((x.2.1.1.1.1 : ℤ) * y.2.2.1 + detH_c (N : ℤ) hu hcop * ((edgeD y.1 : ℤ) * y.2.1),
           (x.2.1.1.1.2 : ℤ) * y.2.2.1 + detH_d (N : ℤ) hu hcop * ((edgeD y.1 : ℤ) * y.2.1)) := by
  intro σ
  have hσ_pos : 0 < σ := Finset.prod_pos (fun i _ => pow_pos (inv_pos.mpr (hV_pos i)) _)
  have hW_eq : ∀ (ℓ : ConcreteEdgeList N L (concreteJ L)),
      σ * ((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (edgeD ℓ : ℝ))) =
        concreteEdgeWeight N L d₀ ℓ := by
    intro ℓ; unfold concreteEdgeWeight; dsimp only [σ]
    rw [show (∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)) *
        ((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (edgeD ℓ : ℝ))) =
        (d₀ / (edgeD ℓ : ℝ)) * ((∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)) *
          (∏ i : Fin 26, (omega27BandMass N L i)⁻¹)) by ring]
    congr 1; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [show concreteJ L + 2 = (concreteJ L + 1) + 1 by omega,
      pow_succ (omega27BandMass N L i)⁻¹ (concreteJ L + 1)]
  have hdamp_le1 : ∀ (s t : { u : ℕ × ℕ // True }) (h1 : bandCount N L s.1.1 = 26 * (concreteJ L + 1))
      (h2 : bandCount N L t.1.1 = 26 * (concreteJ L + 1)),
      (1 / 2 : ℝ) ^ ((((bandCount N L s.1.1 : ℝ) + (bandCount N L t.1.1 : ℝ) -
        2 * (26 : ℝ) * ((concreteJ L + 1 : ℕ) : ℝ)) / 2)) = 1 := by
    intro s t h1 h2; rw [h1, h2]; push_cast
    have hz : ((26 * ((concreteJ L : ℝ) + 1) + 26 * ((concreteJ L : ℝ) + 1) -
      2 * 26 * ((concreteJ L : ℝ) + 1)) / 2) = 0 := by ring
    rw [hz, Real.rpow_zero]
  have hxf := (Finset.mem_filter.mp hx).2
  rcases hxf with ⟨hP, hQ, hfail, hcompat, hND_dvd, hd_lo, hd_hi, hpsi1⟩
  let ℓ := edgeListOfPair hcompat
  have hD_eq : edgeD ℓ = rootListD x.2.1.1.2 := by
    unfold edgeD rootListD ℓ edgeListOfPair
    exact Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => by simp [show j.1 < concreteJ L + 1 by omega]))
  have hb_eq : edgeB ℓ = rootListLast x.2.1.1.2 := by
    unfold edgeB rootListLast ℓ edgeListOfPair
    exact Finset.prod_congr rfl (fun i _ => by simp [show concreteJ L < concreteJ L + 1 by omega])
  have ha_eq : edgeA ℓ = rootListLast x.2.2.1.2 := by
    unfold edgeA rootListLast ℓ edgeListOfPair
    exact Finset.prod_congr rfl (fun i _ => by simp)
  have hroot_eq : edgeRootPrimes ℓ = rootListPrimes x.2.1.1.2 := by
    unfold edgeRootPrimes rootListPrimes ℓ edgeListOfPair
    refine Finset.biUnion_congr rfl (fun i _ => Finset.image_congr (fun j _ => by simp [j.2]))
  have hP_dvd : ∀ i : Fin 26, ∀ j : Fin (concreteJ L + 1), (leftRootOfEdge ℓ).1 i j ∣ x.2.1.1.1.1 := by
    intro i j; dsimp only [leftRootOfEdge, ℓ, edgeListOfPair]; rw [dif_pos j.2]; exact x.2.1.2.2 i j
  have hQ_dvd : ∀ i : Fin 26, ∀ j : Fin (concreteJ L + 1), (rightRootOfEdge ℓ).1 i j ∣ x.2.2.1.1.1 := by
    intro i j; dsimp only [rightRootOfEdge, ℓ, edgeListOfPair]
    by_cases hj : j.1 < concreteJ L
    · rw [dif_pos hj, dif_pos (show j.1 < concreteJ L + 1 by omega), (hcompat i).1 ⟨j.1, hj⟩]
      exact x.2.2.2.2 i ⟨j.1, by omega⟩
    · rw [dif_neg hj, dif_neg (lt_irrefl _)]
      exact x.2.2.2.2 i ⟨concreteJ L, by omega⟩
  have ht_le5 : |(((((det2 ((x.2.1.1.1.1 : ℤ), (x.2.1.1.1.2 : ℤ)) ((x.2.2.1.1.1 : ℤ), (x.2.2.1.1.2 : ℤ)) / (N : ℤ)) /
      (edgeD ℓ : ℤ) : ℤ) : ℝ) / Y))| ≤ 5 := by
    by_contra hgt; push Not at hgt; exact (hD_eq.symm ▸ hpsi1) (concretePsi1_eq_zero hgt)
  have hpf := phys_oneEdge_pair_to_fail hU hV hY hP_disj hV_pos x.1 x.2.1.1.1 x.2.2.1.1 ℓ hP hQ hP_dvd hQ_dvd
    (hD_eq.symm ▸ hND_dvd) ht_le5 (by rw [hroot_eq]; exact hfail)
  rcases hpf with ⟨h, ht_mem, hh_mem, hP_fail, hQ_rec⟩
  let t' : ℤ := (det2 ((x.2.1.1.1.1 : ℤ), (x.2.1.1.1.2 : ℤ)) ((x.2.2.1.1.1 : ℤ), (x.2.2.1.1.2 : ℤ)) / (N : ℤ)) /
    (edgeD ℓ : ℤ)
  have hℓ_mem : ℓ ∈ concreteEdgeLists N L d₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD_eq.symm ▸ hd_lo, hD_eq.symm ▸ hd_hi⟩
  refine ⟨⟨ℓ, t', h, x.2.1.1.1⟩,
    Finset.mem_sigma.mpr ⟨hℓ_mem, Finset.mem_sigma.mpr ⟨ht_mem, Finset.mem_sigma.mpr ⟨hh_mem, hP_fail⟩⟩⟩,
    ?_, rfl, rfl, rfl, hQ_rec⟩
  unfold physT_mat
  rw [if_pos ⟨hcompat, hND_dvd, hd_lo, hd_hi⟩, Complex.norm_real, Real.norm_eq_abs]
  have hP_cnt := (physVblk_rootList_eq hP_disj hP x.2.1.2.2).2.1
  have hQ_cnt := (physVblk_rootList_eq hP_disj hQ x.2.2.2.2).2.1
  have hdamp1 := hdamp_le1 ⟨x.2.1.1.1, trivial⟩ ⟨x.2.2.1.1, trivial⟩ hP_cnt hQ_cnt
  rw [hdamp1, mul_one, ← hD_eq, ← hb_eq, ← ha_eq]
  have hpos_pre : 0 ≤ (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (edgeD ℓ : ℝ)) :=
    mul_nonneg (Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (le_of_lt (hV_pos i))))
      (div_nonneg (le_of_lt hd0) (Nat.cast_nonneg _))
  have hpsi0_le : |concretePsi0 ((edgeA ℓ : ℝ) / Y)| * |concretePsi0 ((edgeB ℓ : ℝ) / Y)| ≤ 1 := by
    rw [abs_of_nonneg (concretePsi0_bounds _).1, abs_of_nonneg (concretePsi0_bounds _).1]
    exact mul_le_one₀ (concretePsi0_bounds _).2 (concretePsi0_bounds _).1 (concretePsi0_bounds _).2
  have hKarc_le : |concreteKarc L Y (t' - (edgeB ℓ : ℤ) + (edgeA ℓ : ℤ))| ≤
      (if t' = (edgeB ℓ : ℤ) - (edgeA ℓ : ℤ) then (1 : ℝ) else 0) +
        |concreteKmaj L Y (t' - ((edgeB ℓ : ℤ) - (edgeA ℓ : ℤ)))| := by
    unfold concreteKarc
    have h1 : t' - (edgeB ℓ : ℤ) + (edgeA ℓ : ℤ) = t' - ((edgeB ℓ : ℤ) - (edgeA ℓ : ℤ)) := by ring
    rw [h1]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    by_cases h0 : t' = (edgeB ℓ : ℤ) - (edgeA ℓ : ℤ)
    · have hz : t' - ((edgeB ℓ : ℤ) - (edgeA ℓ : ℤ)) = 0 := by omega
      rw [if_pos hz, if_pos h0, abs_one]
    · have hnz : t' - ((edgeB ℓ : ℤ) - (edgeA ℓ : ℤ)) ≠ 0 := by omega
      rw [if_neg hnz, if_neg h0, abs_zero]
  rw [← hW_eq ℓ]
  simp only [abs_mul, abs_of_nonneg hpos_pre]
  have hprod_le :
      |concretePsi0 ((edgeA ℓ : ℝ) / Y)| * |concretePsi0 ((edgeB ℓ : ℝ) / Y)| *
        |concretePsi1 ((t' : ℝ) / Y)| * |concreteKarc L Y (t' - (edgeB ℓ : ℤ) + (edgeA ℓ : ℤ))| ≤
      |concretePsi1 ((t' : ℝ) / Y)| *
        ((if t' = (edgeB ℓ : ℤ) - (edgeA ℓ : ℤ) then (1 : ℝ) else 0) +
          |concreteKmaj L Y (t' - ((edgeB ℓ : ℤ) - (edgeA ℓ : ℤ)))|) := by
    calc
      _ ≤ 1 * |concretePsi1 ((t' : ℝ) / Y)| * |concreteKarc L Y (t' - (edgeB ℓ : ℤ) + (edgeA ℓ : ℤ))| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpsi0_le (abs_nonneg _)) (abs_nonneg _)
      _ = |concretePsi1 ((t' : ℝ) / Y)| * |concreteKarc L Y (t' - (edgeB ℓ : ℤ) + (edgeA ℓ : ℤ))| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKarc_le (abs_nonneg _)
  calc
    σ * ((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (edgeD ℓ : ℝ)) *
        |concretePsi0 ((edgeA ℓ : ℝ) / Y)| * |concretePsi0 ((edgeB ℓ : ℝ) / Y)| *
        |concretePsi1 ((t' : ℝ) / Y)| * |concreteKarc L Y (t' - (edgeB ℓ : ℤ) + (edgeA ℓ : ℤ))|)
        = (σ * ((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (edgeD ℓ : ℝ)))) *
            (|concretePsi0 ((edgeA ℓ : ℝ) / Y)| * |concretePsi0 ((edgeB ℓ : ℝ) / Y)| *
              |concretePsi1 ((t' : ℝ) / Y)| * |concreteKarc L Y (t' - (edgeB ℓ : ℤ) + (edgeA ℓ : ℤ))|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (le_of_lt hσ_pos) hpos_pre)

/-- **Proposition 4.5(2a) — Direct Physical One-Edge Domination:** -/
private lemma phys_oneEdge_direct_le {N : ℕ} [NeZero N] {U V d₀ M N₂ Y L Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd0 : 0 < d₀) (hY : 0 < Y) (hUV : U * V = d₀ * (M * N₂) * Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    (∑ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P
      let K_l := physS_op N U V L l ∘ₗ physT_op N U V d₀ Y L l ∘ₗ physS_op N U V L l
      σ * ‖⟪(1 - physPi_op N U V Y L hP_disj hV_pos hY l) f_l, K_l f_l⟫_ℂ‖) / (d₀ * (M * N₂) * Y) ≤
      concreteOneEdgeDirectSum N U V d₀ Y L hP_disj hV_pos hY := by
  intro σ
  have hUV_pos : 0 < U * V := mul_pos hU hV
  have hV_disj : Pairwise (fun l₁ l₂ : (ZMod N)ˣ =>
      Disjoint (physVblk N U V M N₂ L Z l₁) (physVblk N U V M N₂ L Z l₂)) := by
    intro l₁ l₂ hne
    rw [Finset.disjoint_left]
    intro P h1 h2
    have hcop : Nat.Coprime P.1 N := (Finset.mem_filter.mp h1).2.2.2.2.2.2.1
    have hm1 : ((P.2 : ℤ) : ZMod N) = (l₁ : ZMod N) * ((P.1 : ℤ) : ZMod N) := (Finset.mem_filter.mp h1).2.2.2.2.2.2.2.2.1
    have hm2 : ((P.2 : ℤ) : ZMod N) = (l₂ : ZMod N) * ((P.1 : ℤ) : ZMod N) := (Finset.mem_filter.mp h2).2.2.2.2.2.2.2.2.1
    have hmul : (l₁ : ZMod N) * (P.1 : ZMod N) = (l₂ : ZMod N) * (P.1 : ZMod N) := by
      simpa using hm1.symm.trans hm2
    exact hne (Units.ext (((ZMod.isUnit_iff_coprime P.1 N).mpr hcop).mul_right_cancel hmul))
  rw [← hUV, div_le_iff₀ hUV_pos]
  unfold concreteOneEdgeDirectSum concreteOneEdgeWeightedSum
  rw [Finset.sum_mul, phys_oneEdge_RHS_eq hUV_pos hP_disj hV_pos hY (fun t' => |concretePsi1 ((t' : ℝ) / Y)|)]
  let R_set := physOneEdgeRSet N U V d₀ Y L hP_disj hV_pos hY
  let wR : (ℓ : ConcreteEdgeList N L (concreteJ L)) × (t' : ℤ) × (h : ℤ) × (ℕ × ℕ) → ℝ := fun x =>
    concreteEdgeWeight N L d₀ x.1 *
      (|concretePsi1 ((x.2.1 : ℝ) / Y)| *
        ((if x.2.1 = (edgeB x.1 : ℤ) - (edgeA x.1 : ℤ) then (1 : ℝ) else 0) +
          |concreteKmaj L Y (x.2.1 - ((edgeB x.1 : ℤ) - (edgeA x.1 : ℤ)))|))
  let D_idx := physOneEdgeDirectIdx N U V d₀ M N₂ Y L Z hP_disj hV_pos hY
  refine (phys_oneEdge_direct_LHS_le hY hP_disj hV_pos hα hβ).trans ?_
  have hD_map := fun x (hx : x ∈ D_idx) => phys_oneEdge_direct_map hU hV hd0 hY hP_disj hV_pos x hx
  have hD_inj : ∀ x₁ (hx₁ : x₁ ∈ D_idx) x₂ (hx₂ : x₂ ∈ D_idx),
      Classical.choose (hD_map x₁ hx₁) = Classical.choose (hD_map x₂ hx₂) → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hs1 := Classical.choose_spec (hD_map x₁ hx₁)
    have hs2 := Classical.choose_spec (hD_map x₂ hx₂)
    have hℓ_eq : edgeListOfPair (Finset.mem_filter.mp hx₁).2.2.2.2.1 =
        edgeListOfPair (Finset.mem_filter.mp hx₂).2.2.2.2.1 := by
      rw [← hs1.2.2.1, ← hs2.2.2.1, heq]
    have hP_eq : x₁.2.1.1.1 = x₂.2.1.1.1 := by
      rw [← hs1.2.2.2.2.1, ← hs2.2.2.2.2.1, heq]
    have hl_eq : x₁.1 = x₂.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (hV_disj hne) (Finset.mem_filter.mp hx₁).2.1
        (hP_eq ▸ (Finset.mem_filter.mp hx₂).2.1)
    have hp_eq : x₁.2.1.1.2 = x₂.2.1.1.2 := by
      apply Subtype.ext; funext i j
      have h := congrArg (fun ℓ : ConcreteEdgeList N L (concreteJ L) => ℓ.1 i ⟨j.1, by omega⟩) hℓ_eq
      dsimp only [edgeListOfPair] at h
      rw [dif_pos j.2, dif_pos j.2] at h
      exact h
    have hq_eq : x₁.2.2.1.2 = x₂.2.2.1.2 := by
      apply Subtype.ext; funext i j
      by_cases hj : j.1 < concreteJ L
      · have h := congrArg (fun ℓ : ConcreteEdgeList N L (concreteJ L) => ℓ.1 i ⟨j.1, by omega⟩) hℓ_eq
        have hj1 : j.1 < concreteJ L + 1 := by omega
        simp only [edgeListOfPair, hj1, ↓reduceDIte] at h
        exact ((Finset.mem_filter.mp hx₁).2.2.2.2.1 i).1 ⟨j.1, hj⟩ |>.symm.trans
          (h.trans (((Finset.mem_filter.mp hx₂).2.2.2.2.1 i).1 ⟨j.1, hj⟩))
      · have hjJ : j = ⟨concreteJ L, by omega⟩ := Fin.ext (show j.1 = concreteJ L by omega)
        rw [hjJ]
        have h := congrArg (fun ℓ : ConcreteEdgeList N L (concreteJ L) => ℓ.1 i ⟨concreteJ L + 1, by omega⟩) hℓ_eq
        dsimp only [edgeListOfPair] at h
        rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)] at h
        exact h
    have hQ_eq : x₁.2.2.1.1 = x₂.2.2.1.1 := by
      have hu1 : 1 ≤ x₁.2.1.1.1.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).2.1).1).1).1
      have hcop1 : Nat.Coprime x₁.2.1.1.1.1 x₁.2.1.1.1.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).2.1).2.2.2.2.2.1
      have hu2 : 1 ≤ x₂.2.1.1.1.1 := hP_eq ▸ hu1
      have hcop2 : Nat.Coprime x₂.2.1.1.1.1 x₂.2.1.1.1.2 := hP_eq ▸ hcop1
      have hcd := detH_cd_congr (N : ℤ) hP_eq hu1 hcop1 hu2 hcop2
      have hh_eq : (Classical.choose (hD_map x₁ hx₁)).2.2.1 = (Classical.choose (hD_map x₂ hx₂)).2.2.1 :=
        congrArg (fun y => y.2.2.1) heq
      have h1_eq : (Classical.choose (hD_map x₁ hx₁)).1 = (Classical.choose (hD_map x₂ hx₂)).1 :=
        congrArg Sigma.fst heq
      have h21_eq : (Classical.choose (hD_map x₁ hx₁)).2.1 = (Classical.choose (hD_map x₂ hx₂)).2.1 :=
        congrArg (fun y => y.2.1) heq
      have hk_eq : (edgeD (Classical.choose (hD_map x₁ hx₁)).1 : ℤ) * (Classical.choose (hD_map x₁ hx₁)).2.1 =
          (edgeD (Classical.choose (hD_map x₂ hx₂)).1 : ℤ) * (Classical.choose (hD_map x₂ hx₂)).2.1 := by
        rw [h1_eq, h21_eq]
      exact detH_pair_eq (hs1.2.2.2.2.2 hu1 hcop1) (hs2.2.2.2.2.2 hu2 hcop2)
        hP_eq hh_eq hk_eq hcd.1 hcd.2
    rcases x₁ with ⟨l₁, s₁, t₁⟩; rcases x₂ with ⟨l₂, s₂, t₂⟩
    dsimp only at hl_eq hP_eq hp_eq hQ_eq hq_eq
    subst hl_eq
    rw [Subtype.ext (Prod.ext hP_eq hp_eq), Subtype.ext (Prod.ext hQ_eq hq_eq)]
  have hwR_nn : ∀ y ∈ R_set, 0 ≤ wR y := fun y _ => by
    dsimp only [wR]; unfold concreteEdgeWeight
    refine mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hd0) (Nat.cast_nonneg _))
      (Finset.prod_nonneg (fun i _ => pow_nonneg (inv_nonneg.mpr (le_of_lt (hV_pos i))) _)))
      (mul_nonneg (abs_nonneg _) (add_nonneg (by split_ifs <;> norm_num) (abs_nonneg _)))
  rw [← Finset.sum_attach D_idx (fun x => σ * ‖physT_mat N U V d₀ Y L x.1 x.2.1 x.2.2‖)]
  exact sum_le_sum_of_inj_map D_idx.attach R_set
    (fun x => Classical.choose (hD_map x.1 x.2))
    (fun x => σ * ‖physT_mat N U V d₀ Y L x.1.1 x.1.2.1 x.1.2.2‖)
    wR hwR_nn
    (fun x _ _ => (Classical.choose_spec (hD_map x.1 x.2)).1)
    (fun x _ _ => (Classical.choose_spec (hD_map x.1 x.2)).2.1)
    (fun x₁ _ _ x₂ _ _ h => Subtype.ext (hD_inj x₁.1 x₁.2 x₂.1 x₂.2 h))

/-- Active index set `A_idx` for adjoint one-edge domination. -/
private noncomputable def physOneEdgeAdjointIdx (N : ℕ) [NeZero N] (U V d₀ M N₂ Y L Z : ℝ)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i) (hY : 0 < Y) :
    Finset ((l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l) :=
  (Finset.univ : Finset ((l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l)).filter fun x =>
    let s := x.2.1; let t := x.2.2
    let Dval := rootListD t.1.2
    let detv := det2 ((t.1.1.1 : ℤ), (t.1.1.2 : ℤ)) ((s.1.1.1 : ℤ), (s.1.1.2 : ℤ))
    let t' := (detv / (N : ℤ)) / (Dval : ℤ)
    s.1.1 ∈ physVblk N U V M N₂ L Z x.1 ∧ t.1.1 ∈ physVblk N U V M N₂ L Z x.1 ∧
    physR x.1 (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp s.2.1).1).1).1
      (Finset.mem_filter.mp s.2.1).2.2.2.2.2 ∈
      (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes s.1.2)).badSet ∧
    physEdgeCompat t.1.2 s.1.2 ∧ ((N : ℤ) * (Dval : ℤ)) ∣ detv ∧
    d₀ ≤ (Dval : ℝ) ∧ (Dval : ℝ) < 2 * d₀ ∧
    concretePsi1 ((t' : ℝ) / Y) ≠ 0

/-- Adjoint one-edge LHS bound by `∑ x ∈ physOneEdgeAdjointIdx, σ * ‖physT_mat ...‖`. -/
private lemma phys_oneEdge_adjoint_LHS_le {N : ℕ} [NeZero N] {U V d₀ M N₂ Y L Z : ℝ}
    (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    (∑ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P
      let K_l := physS_op N U V L l ∘ₗ physT_op N U V d₀ Y L l ∘ₗ physS_op N U V L l
      σ * ‖⟪(1 - physPi_op N U V Y L hP_disj hV_pos hY l) f_l,
        (LinearMap.adjoint K_l) (physPi_op N U V Y L hP_disj hV_pos hY l f_l)⟫_ℂ‖) ≤
    ∑ x ∈ physOneEdgeAdjointIdx N U V d₀ M N₂ Y L Z hP_disj hV_pos hY,
      σ * ‖physT_mat N U V d₀ Y L x.1 x.2.2 x.2.1‖ := by
  intro σ
  have hσ_pos : 0 < σ := Finset.prod_pos (fun i _ => pow_pos (inv_pos.mpr (hV_pos i)) _)
  have hcoeff_le1 : ∀ P : ℕ × ℕ, ‖physCoeff N L α β P‖ ≤ 1 := fun P => by
    unfold physCoeff; rw [norm_mul, norm_star]; exact mul_le_one₀ (hα _) (norm_nonneg _) (hβ _)
  let A_idx := physOneEdgeAdjointIdx N U V d₀ M N₂ Y L Z hP_disj hV_pos hY
  have hterm_l : ∀ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P
      let K_l := physS_op N U V L l ∘ₗ physT_op N U V d₀ Y L l ∘ₗ physS_op N U V L l
      σ * ‖⟪(1 - physPi_op N U V Y L hP_disj hV_pos hY l) f_l,
        (LinearMap.adjoint K_l) (physPi_op N U V Y L hP_disj hV_pos hY l f_l)⟫_ℂ‖ ≤
      ∑ st : PhysState N U V L l × PhysState N U V L l,
        if (⟨l, st⟩ : (l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l) ∈ A_idx then
          σ * ‖physT_mat N U V d₀ Y L l st.2 st.1‖
        else 0 := by
    intro l f_l K_l
    obtain ⟨_, hSc2, h1Pf, hPf_le1⟩ := phys_oneEdge_op_helpers (d₀ := d₀) (M := M) (N₂ := N₂) (Z := Z) hP_disj hV_pos hY hα hβ l
    dsimp only at hSc2 h1Pf hPf_le1
    rw [hSc2, PiLp.inner_apply]
    have hTadj_val : ∀ s : PhysState N U V L l,
        (LinearMap.adjoint (physT_op N U V d₀ Y L l))
          (physPi_op N U V Y L hP_disj hV_pos hY l (∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P)) s =
        ∑ t : PhysState N U V L l, star (physT_mat N U V d₀ Y L l t s) *
          (physPi_op N U V Y L hP_disj hV_pos hY l (∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P)) t := by
      intro s
      unfold physT_op
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      rfl
    simp_rw [hTadj_val, RCLike.inner_apply, Finset.sum_mul, h1Pf]
    rw [← Finset.sum_product']
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (le_of_lt hσ_pos)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun st _ => ?_)
    by_cases hmem : (⟨l, st⟩ : (l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l) ∈ A_idx
    · rw [if_pos hmem]
      have h1 := (Finset.mem_filter.mp hmem).2
      rw [if_pos ⟨h1.1, h1.2.2.1⟩, norm_mul, norm_mul, norm_star, Complex.norm_conj]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hσ_pos)
      have hPf_le : ‖(physPi_op N U V Y L hP_disj hV_pos hY l f_l) st.2‖ ≤ 1 := by
        have := hPf_le1 st.2; rw [if_pos h1.2.1] at this; exact this
      have hb1 := mul_le_mul hPf_le (hcoeff_le1 st.1.1.1) (norm_nonneg _) zero_le_one
      calc
        ‖physT_mat N U V d₀ Y L l st.2 st.1‖ * ‖(physPi_op N U V Y L hP_disj hV_pos hY l f_l) st.2‖ *
            ‖physCoeff N L α β st.1.1.1‖
            = ‖physT_mat N U V d₀ Y L l st.2 st.1‖ *
                (‖(physPi_op N U V Y L hP_disj hV_pos hY l f_l) st.2‖ * ‖physCoeff N L α β st.1.1.1‖) := by ring
        _ ≤ ‖physT_mat N U V d₀ Y L l st.2 st.1‖ * 1 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = ‖physT_mat N U V d₀ Y L l st.2 st.1‖ := mul_one _
    · rw [if_neg hmem]
      have h0 : star (physT_mat N U V d₀ Y L l st.2 st.1) *
          (physPi_op N U V Y L hP_disj hV_pos hY l
            (∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P)) st.2 *
          (starRingEnd ℂ) (if st.1.1.1 ∈ physVblk N U V M N₂ L Z l ∧
            physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp st.1.2.1).1).1).1
              (Finset.mem_filter.mp st.1.2.1).2.2.2.2.2 ∈
              (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes st.1.1.2)).badSet
          then physCoeff N L α β st.1.1.1 else 0) = 0 := by
        by_cases hA : st.1.1.1 ∈ physVblk N U V M N₂ L Z l ∧ st.2.1.1 ∈ physVblk N U V M N₂ L Z l ∧
            physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp st.1.2.1).1).1).1
              (Finset.mem_filter.mp st.1.2.1).2.2.2.2.2 ∈
              (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes st.1.1.2)).badSet
        · unfold physT_mat
          by_cases hB : physEdgeCompat st.2.1.2 st.1.1.2 ∧
              ((N : ℤ) * (rootListD st.2.1.2 : ℤ)) ∣ det2 ((st.2.1.1.1 : ℤ), (st.2.1.1.2 : ℤ)) ((st.1.1.1.1 : ℤ), (st.1.1.1.2 : ℤ)) ∧
              d₀ ≤ (rootListD st.2.1.2 : ℝ) ∧ (rootListD st.2.1.2 : ℝ) < 2 * d₀
          · have hpsi0 : concretePsi1 (((((det2 ((st.2.1.1.1 : ℤ), (st.2.1.1.2 : ℤ)) ((st.1.1.1.1 : ℤ), (st.1.1.1.2 : ℤ)) / (N : ℤ)) /
                (rootListD st.2.1.2 : ℤ) : ℤ) : ℝ) / Y)) = 0 := by
              by_contra hne
              exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA.1, hA.2.1, hA.2.2,
                hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, hne⟩)
            rw [if_pos hB, hpsi0]; simp only [mul_zero, zero_mul, Complex.ofReal_zero, star_zero]
          · rw [if_neg hB]; simp only [star_zero, zero_mul]
        · by_cases h2 : st.2.1.1 ∈ physVblk N U V M N₂ L Z l
          · have h1 : ¬ (st.1.1.1 ∈ physVblk N U V M N₂ L Z l ∧
                physR l (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp st.1.2.1).1).1).1
                  (Finset.mem_filter.mp st.1.2.1).2.2.2.2.2 ∈
                  (concreteGoodStateData N L Y hP_disj hV_pos hY (rootListPrimes st.1.1.2)).badSet) := by tauto
            rw [if_neg h1, map_zero, mul_zero]
          · have hzero_P : (physPi_op N U V Y L hP_disj hV_pos hY l
                (∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P)) st.2 = 0 := by
              have := hPf_le1 st.2; rw [if_neg h2] at this
              exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
            rw [hzero_P, mul_zero, zero_mul]
      rw [h0, norm_zero, mul_zero]
  calc
    _ ≤ ∑ l : (ZMod N)ˣ, ∑ st : PhysState N U V L l × PhysState N U V L l,
          if (⟨l, st⟩ : (l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l) ∈ A_idx then
            σ * ‖physT_mat N U V d₀ Y L l st.2 st.1‖
          else 0 := Finset.sum_le_sum (fun l _ => hterm_l l)
    _ = ∑ x ∈ A_idx, σ * ‖physT_mat N U V d₀ Y L x.1 x.2.2 x.2.1‖ := by
          rw [← Fintype.sum_sigma (f := fun x : (l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l =>
            if x ∈ A_idx then σ * ‖physT_mat N U V d₀ Y L x.1 x.2.2 x.2.1‖ else 0)]
          rw [Finset.sum_ite_mem Finset.univ A_idx, Finset.univ_inter]

/-- Element-wise map from `physOneEdgeAdjointIdx` into `physOneEdgeRSet` with weight domination
and determinant-lift reconstruction (extracted to keep `phys_oneEdge_adjoint_le` well below heartbeat cap). -/
private lemma phys_oneEdge_adjoint_map {N : ℕ} [NeZero N] {U V d₀ M N₂ Y L Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd0 : 0 < d₀) (hY : 0 < Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    (x : (l : (ZMod N)ˣ) × PhysState N U V L l × PhysState N U V L l)
    (hx : x ∈ physOneEdgeAdjointIdx N U V d₀ M N₂ Y L Z hP_disj hV_pos hY) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    let hcompat' : physEdgeCompat x.2.1.1.2 x.2.2.1.2 :=
      fun i => ⟨fun j => (((Finset.mem_filter.mp hx).2.2.2.2.1 i).1 j).symm,
        ((Finset.mem_filter.mp hx).2.2.2.2.1 i).2.symm⟩
    ∃ y ∈ physOneEdgeRSet N U V d₀ Y L hP_disj hV_pos hY,
      σ * ‖physT_mat N U V d₀ Y L x.1 x.2.2 x.2.1‖ ≤
        concreteEdgeWeight N L d₀ y.1 *
          (|concretePsi1 (-((y.2.1 : ℝ) / Y))| *
            ((if y.2.1 = (edgeB y.1 : ℤ) - (edgeA y.1 : ℤ) then (1 : ℝ) else 0) +
              |concreteKmaj L Y (y.2.1 - ((edgeB y.1 : ℤ) - (edgeA y.1 : ℤ)))|)) ∧
      y.1 = edgeListOfPair hcompat' ∧
      y.2.1 = (det2 ((x.2.1.1.1.1 : ℤ), (x.2.1.1.1.2 : ℤ)) ((x.2.2.1.1.1 : ℤ), (x.2.2.1.1.2 : ℤ)) / (N : ℤ)) /
        (edgeD y.1 : ℤ) ∧
      y.2.2.2 = x.2.1.1.1 ∧
      ∀ (hu : 1 ≤ x.2.1.1.1.1) (hcop : Nat.Coprime x.2.1.1.1.1 x.2.1.1.1.2),
        ((x.2.2.1.1.1 : ℤ), (x.2.2.1.1.2 : ℤ)) =
          ((x.2.1.1.1.1 : ℤ) * y.2.2.1 + detH_c (N : ℤ) hu hcop * ((edgeD y.1 : ℤ) * y.2.1),
           (x.2.1.1.1.2 : ℤ) * y.2.2.1 + detH_d (N : ℤ) hu hcop * ((edgeD y.1 : ℤ) * y.2.1)) := by
  intro σ hcompat'
  have hσ_pos : 0 < σ := Finset.prod_pos (fun i _ => pow_pos (inv_pos.mpr (hV_pos i)) _)
  have hW_eq : ∀ (ℓ : ConcreteEdgeList N L (concreteJ L)),
      σ * ((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (edgeD ℓ : ℝ))) =
        concreteEdgeWeight N L d₀ ℓ := by
    intro ℓ; unfold concreteEdgeWeight; dsimp only [σ]
    rw [show (∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)) *
        ((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (edgeD ℓ : ℝ))) =
        (d₀ / (edgeD ℓ : ℝ)) * ((∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)) *
          (∏ i : Fin 26, (omega27BandMass N L i)⁻¹)) by ring]
    congr 1; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [show concreteJ L + 2 = (concreteJ L + 1) + 1 by omega,
      pow_succ (omega27BandMass N L i)⁻¹ (concreteJ L + 1)]
  have hdamp_le1 : ∀ (s t : { u : ℕ × ℕ // True }) (h1 : bandCount N L s.1.1 = 26 * (concreteJ L + 1))
      (h2 : bandCount N L t.1.1 = 26 * (concreteJ L + 1)),
      (1 / 2 : ℝ) ^ ((((bandCount N L s.1.1 : ℝ) + (bandCount N L t.1.1 : ℝ) -
        2 * (26 : ℝ) * ((concreteJ L + 1 : ℕ) : ℝ)) / 2)) = 1 := by
    intro s t h1 h2; rw [h1, h2]; push_cast
    have hz : ((26 * ((concreteJ L : ℝ) + 1) + 26 * ((concreteJ L : ℝ) + 1) -
      2 * 26 * ((concreteJ L : ℝ) + 1)) / 2) = 0 := by ring
    rw [hz, Real.rpow_zero]
  have hxf := (Finset.mem_filter.mp hx).2
  rcases hxf with ⟨hQ, hP, hfail, hcompat, hND_dvd, hd_lo, hd_hi, hpsi1⟩
  let ℓ := edgeListOfPair hcompat'
  have hD_eq : edgeD ℓ = rootListD x.2.2.1.2 := by
    unfold edgeD rootListD ℓ edgeListOfPair
    refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
    simp only [show j.1 < concreteJ L + 1 by omega, ↓reduceDIte]
    exact ((hcompat i).1 j).symm
  have hb_eq : edgeB ℓ = rootListLast x.2.1.1.2 := by
    unfold edgeB rootListLast ℓ edgeListOfPair
    exact Finset.prod_congr rfl (fun i _ => by simp [show concreteJ L < concreteJ L + 1 by omega])
  have ha_eq : edgeA ℓ = rootListLast x.2.2.1.2 := by
    unfold edgeA rootListLast ℓ edgeListOfPair
    exact Finset.prod_congr rfl (fun i _ => by simp)
  have hroot_eq : edgeRootPrimes ℓ = rootListPrimes x.2.1.1.2 := by
    unfold edgeRootPrimes rootListPrimes ℓ edgeListOfPair
    refine Finset.biUnion_congr rfl (fun i _ => Finset.image_congr (fun j _ => by simp [j.2]))
  have hQ_dvd : ∀ i : Fin 26, ∀ j : Fin (concreteJ L + 1), (leftRootOfEdge ℓ).1 i j ∣ x.2.1.1.1.1 := by
    intro i j; dsimp only [leftRootOfEdge, ℓ, edgeListOfPair]; rw [dif_pos j.2]; exact x.2.1.2.2 i j
  have hP_dvd : ∀ i : Fin 26, ∀ j : Fin (concreteJ L + 1), (rightRootOfEdge ℓ).1 i j ∣ x.2.2.1.1.1 := by
    intro i j; dsimp only [rightRootOfEdge, ℓ, edgeListOfPair]
    by_cases hj : j.1 < concreteJ L
    · rw [dif_pos hj, dif_pos (show j.1 < concreteJ L + 1 by omega), ((hcompat i).1 ⟨j.1, hj⟩).symm]
      exact x.2.2.2.2 i ⟨j.1, by omega⟩
    · rw [dif_neg hj, dif_neg (lt_irrefl _)]
      exact x.2.2.2.2 i ⟨concreteJ L, by omega⟩
  have hdet_neg : det2 ((x.2.1.1.1.1 : ℤ), (x.2.1.1.1.2 : ℤ)) ((x.2.2.1.1.1 : ℤ), (x.2.2.1.1.2 : ℤ)) =
      -det2 ((x.2.2.1.1.1 : ℤ), (x.2.2.1.1.2 : ℤ)) ((x.2.1.1.1.1 : ℤ), (x.2.1.1.1.2 : ℤ)) := by
    unfold det2; ring
  have hND_dvd' : ((N : ℤ) * (edgeD ℓ : ℤ)) ∣
      det2 ((x.2.1.1.1.1 : ℤ), (x.2.1.1.1.2 : ℤ)) ((x.2.2.1.1.1 : ℤ), (x.2.2.1.1.2 : ℤ)) := by
    rw [hdet_neg, hD_eq]; exact dvd_neg.mpr hND_dvd
  let t_orig : ℤ := (det2 ((x.2.2.1.1.1 : ℤ), (x.2.2.1.1.2 : ℤ)) ((x.2.1.1.1.1 : ℤ), (x.2.1.1.1.2 : ℤ)) / (N : ℤ)) /
    (rootListD x.2.2.1.2 : ℤ)
  let t'' : ℤ := (det2 ((x.2.1.1.1.1 : ℤ), (x.2.1.1.1.2 : ℤ)) ((x.2.2.1.1.1 : ℤ), (x.2.2.1.1.2 : ℤ)) / (N : ℤ)) /
    (edgeD ℓ : ℤ)
  have ht''_neg : t'' = -t_orig := by
    rcases hND_dvd with ⟨q, hq⟩
    have hN0 : (N : ℤ) ≠ 0 := by have := NeZero.pos N; omega
    have hD0 : (rootListD x.2.2.1.2 : ℤ) ≠ 0 := by
      have hpos : (0 : ℝ) < (rootListD x.2.2.1.2 : ℝ) := lt_of_lt_of_le hd0 hd_lo
      have : 0 < rootListD x.2.2.1.2 := by exact_mod_cast hpos
      omega
    dsimp only [t'', t_orig]
    rw [hdet_neg, hD_eq, hq, show -((N : ℤ) * (rootListD x.2.2.1.2 : ℤ) * q) =
      (N : ℤ) * ((rootListD x.2.2.1.2 : ℤ) * (-q)) by ring,
      show (N : ℤ) * (rootListD x.2.2.1.2 : ℤ) * q = (N : ℤ) * ((rootListD x.2.2.1.2 : ℤ) * q) by ring,
      Int.mul_ediv_cancel_left _ hN0, Int.mul_ediv_cancel_left _ hD0,
      Int.mul_ediv_cancel_left _ hN0, Int.mul_ediv_cancel_left _ hD0]
  have ht_le5 : |((t'' : ℝ) / Y)| ≤ 5 := by
    have h1 : |((t_orig : ℝ) / Y)| ≤ 5 := by
      by_contra hgt; push Not at hgt; exact hpsi1 (concretePsi1_eq_zero hgt)
    rw [ht''_neg, Int.cast_neg, neg_div, abs_neg]; exact h1
  have hpf := phys_oneEdge_pair_to_fail hU hV hY hP_disj hV_pos x.1 x.2.1.1.1 x.2.2.1.1 ℓ hQ hP hQ_dvd hP_dvd hND_dvd'
    ht_le5 (by rw [hroot_eq]; exact hfail)
  rcases hpf with ⟨h, ht_mem, hh_mem, hQ_fail, hP_rec⟩
  have hℓ_mem : ℓ ∈ concreteEdgeLists N L d₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD_eq.symm ▸ hd_lo, hD_eq.symm ▸ hd_hi⟩
  refine ⟨⟨ℓ, t'', h, x.2.1.1.1⟩,
    Finset.mem_sigma.mpr ⟨hℓ_mem, Finset.mem_sigma.mpr ⟨ht_mem, Finset.mem_sigma.mpr ⟨hh_mem, hQ_fail⟩⟩⟩,
    ?_, rfl, rfl, rfl, hP_rec⟩
  unfold physT_mat
  rw [if_pos ⟨hcompat, hND_dvd, hd_lo, hd_hi⟩, Complex.norm_real, Real.norm_eq_abs]
  have hQ_cnt := (physVblk_rootList_eq hP_disj hQ x.2.1.2.2).2.1
  have hP_cnt := (physVblk_rootList_eq hP_disj hP x.2.2.2.2).2.1
  have hdamp1 := hdamp_le1 ⟨x.2.2.1.1, trivial⟩ ⟨x.2.1.1.1, trivial⟩ hP_cnt hQ_cnt
  rw [hdamp1, mul_one, ← hD_eq, ← hb_eq, ← ha_eq]
  have hpos_pre : 0 ≤ (∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (edgeD ℓ : ℝ)) :=
    mul_nonneg (Finset.prod_nonneg (fun i _ => inv_nonneg.mpr (le_of_lt (hV_pos i))))
      (div_nonneg (le_of_lt hd0) (Nat.cast_nonneg _))
  have hpsi0_le : |concretePsi0 ((edgeB ℓ : ℝ) / Y)| * |concretePsi0 ((edgeA ℓ : ℝ) / Y)| ≤ 1 := by
    rw [abs_of_nonneg (concretePsi0_bounds _).1, abs_of_nonneg (concretePsi0_bounds _).1]
    exact mul_le_one₀ (concretePsi0_bounds _).2 (concretePsi0_bounds _).1 (concretePsi0_bounds _).2
  have ht_arg : (t_orig : ℝ) / Y = -((t'' : ℝ) / Y) := by
    rw [ht''_neg, Int.cast_neg, neg_div, neg_neg]
  have hKarc_le : |concreteKarc L Y (t_orig - (edgeA ℓ : ℤ) + (edgeB ℓ : ℤ))| ≤
      (if t'' = (edgeB ℓ : ℤ) - (edgeA ℓ : ℤ) then (1 : ℝ) else 0) +
        |concreteKmaj L Y (t'' - ((edgeB ℓ : ℤ) - (edgeA ℓ : ℤ)))| := by
    unfold concreteKarc
    have h1 : t_orig - (edgeA ℓ : ℤ) + (edgeB ℓ : ℤ) = -(t'' - ((edgeB ℓ : ℤ) - (edgeA ℓ : ℤ))) := by omega
    rw [h1, concreteKmaj_neg]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    by_cases h0 : t'' = (edgeB ℓ : ℤ) - (edgeA ℓ : ℤ)
    · have hz : -(t'' - ((edgeB ℓ : ℤ) - (edgeA ℓ : ℤ))) = 0 := by omega
      rw [if_pos hz, if_pos h0, abs_one]
    · have hnz : -(t'' - ((edgeB ℓ : ℤ) - (edgeA ℓ : ℤ))) ≠ 0 := by omega
      rw [if_neg hnz, if_neg h0, abs_zero]
  rw [← hW_eq ℓ]
  simp only [abs_mul, abs_of_nonneg hpos_pre]
  have ht_eq' : ((det2 ((x.2.2.1.1.1 : ℤ), (x.2.2.1.1.2 : ℤ)) ((x.2.1.1.1.1 : ℤ), (x.2.1.1.1.2 : ℤ)) / (N : ℤ)) /
      (edgeD ℓ : ℤ)) = t_orig := by rw [hD_eq]
  rw [ht_eq', ht_arg]
  have hprod_le :
      |concretePsi0 ((edgeB ℓ : ℝ) / Y)| * |concretePsi0 ((edgeA ℓ : ℝ) / Y)| *
        |concretePsi1 (-((t'' : ℝ) / Y))| * |concreteKarc L Y (t_orig - (edgeA ℓ : ℤ) + (edgeB ℓ : ℤ))| ≤
      |concretePsi1 (-((t'' : ℝ) / Y))| *
        ((if t'' = (edgeB ℓ : ℤ) - (edgeA ℓ : ℤ) then (1 : ℝ) else 0) +
          |concreteKmaj L Y (t'' - ((edgeB ℓ : ℤ) - (edgeA ℓ : ℤ)))|) := by
    calc
      _ ≤ 1 * |concretePsi1 (-((t'' : ℝ) / Y))| * |concreteKarc L Y (t_orig - (edgeA ℓ : ℤ) + (edgeB ℓ : ℤ))| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpsi0_le (abs_nonneg _)) (abs_nonneg _)
      _ = |concretePsi1 (-((t'' : ℝ) / Y))| * |concreteKarc L Y (t_orig - (edgeA ℓ : ℤ) + (edgeB ℓ : ℤ))| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKarc_le (abs_nonneg _)
  calc
    σ * ((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (edgeD ℓ : ℝ)) *
        |concretePsi0 ((edgeB ℓ : ℝ) / Y)| * |concretePsi0 ((edgeA ℓ : ℝ) / Y)| *
        |concretePsi1 (-((t'' : ℝ) / Y))| * |concreteKarc L Y (t_orig - (edgeA ℓ : ℤ) + (edgeB ℓ : ℤ))|)
        = (σ * ((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) * (d₀ / (edgeD ℓ : ℝ)))) *
            (|concretePsi0 ((edgeB ℓ : ℝ) / Y)| * |concretePsi0 ((edgeA ℓ : ℝ) / Y)| *
              |concretePsi1 (-((t'' : ℝ) / Y))| * |concreteKarc L Y (t_orig - (edgeA ℓ : ℤ) + (edgeB ℓ : ℤ))|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod_le (mul_nonneg (le_of_lt hσ_pos) hpos_pre)

/-- **Proposition 4.5(2b) — Adjoint Physical One-Edge Domination:** -/
private lemma phys_oneEdge_adjoint_le {N : ℕ} [NeZero N] {U V d₀ M N₂ Y L Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd0 : 0 < d₀) (hY : 0 < Y) (hUV : U * V = d₀ * (M * N₂) * Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    (∑ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P
      let K_l := physS_op N U V L l ∘ₗ physT_op N U V d₀ Y L l ∘ₗ physS_op N U V L l
      σ * ‖⟪(1 - physPi_op N U V Y L hP_disj hV_pos hY l) f_l,
        (LinearMap.adjoint K_l) (physPi_op N U V Y L hP_disj hV_pos hY l f_l)⟫_ℂ‖) / (d₀ * (M * N₂) * Y) ≤
      concreteOneEdgeAdjointSum N U V d₀ Y L hP_disj hV_pos hY := by
  intro σ
  have hUV_pos : 0 < U * V := mul_pos hU hV
  have hV_disj : Pairwise (fun l₁ l₂ : (ZMod N)ˣ =>
      Disjoint (physVblk N U V M N₂ L Z l₁) (physVblk N U V M N₂ L Z l₂)) := by
    intro l₁ l₂ hne
    rw [Finset.disjoint_left]
    intro P h1 h2
    have hcop : Nat.Coprime P.1 N := (Finset.mem_filter.mp h1).2.2.2.2.2.2.1
    have hm1 : ((P.2 : ℤ) : ZMod N) = (l₁ : ZMod N) * ((P.1 : ℤ) : ZMod N) := (Finset.mem_filter.mp h1).2.2.2.2.2.2.2.2.1
    have hm2 : ((P.2 : ℤ) : ZMod N) = (l₂ : ZMod N) * ((P.1 : ℤ) : ZMod N) := (Finset.mem_filter.mp h2).2.2.2.2.2.2.2.2.1
    have hmul : (l₁ : ZMod N) * (P.1 : ZMod N) = (l₂ : ZMod N) * (P.1 : ZMod N) := by
      simpa using hm1.symm.trans hm2
    exact hne (Units.ext (((ZMod.isUnit_iff_coprime P.1 N).mpr hcop).mul_right_cancel hmul))
  rw [← hUV, div_le_iff₀ hUV_pos]
  unfold concreteOneEdgeAdjointSum concreteOneEdgeWeightedSum
  rw [Finset.sum_mul, phys_oneEdge_RHS_eq hUV_pos hP_disj hV_pos hY (fun t' => |concretePsi1 (-((t' : ℝ) / Y))|)]
  let R_set := physOneEdgeRSet N U V d₀ Y L hP_disj hV_pos hY
  let wR : (ℓ : ConcreteEdgeList N L (concreteJ L)) × (t' : ℤ) × (h : ℤ) × (ℕ × ℕ) → ℝ := fun x =>
    concreteEdgeWeight N L d₀ x.1 *
      (|concretePsi1 (-((x.2.1 : ℝ) / Y))| *
        ((if x.2.1 = (edgeB x.1 : ℤ) - (edgeA x.1 : ℤ) then (1 : ℝ) else 0) +
          |concreteKmaj L Y (x.2.1 - ((edgeB x.1 : ℤ) - (edgeA x.1 : ℤ)))|))
  let A_idx := physOneEdgeAdjointIdx N U V d₀ M N₂ Y L Z hP_disj hV_pos hY
  refine (phys_oneEdge_adjoint_LHS_le hY hP_disj hV_pos hα hβ).trans ?_
  have hA_map := fun x (hx : x ∈ A_idx) => phys_oneEdge_adjoint_map hU hV hd0 hY hP_disj hV_pos x hx
  have hA_inj : ∀ x₁ (hx₁ : x₁ ∈ A_idx) x₂ (hx₂ : x₂ ∈ A_idx),
      Classical.choose (hA_map x₁ hx₁) = Classical.choose (hA_map x₂ hx₂) → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hs1 := Classical.choose_spec (hA_map x₁ hx₁)
    have hs2 := Classical.choose_spec (hA_map x₂ hx₂)
    have hℓ_eq : edgeListOfPair (fun i => ⟨fun j => (((Finset.mem_filter.mp hx₁).2.2.2.2.1 i).1 j).symm,
          ((Finset.mem_filter.mp hx₁).2.2.2.2.1 i).2.symm⟩) =
        edgeListOfPair (fun i => ⟨fun j => (((Finset.mem_filter.mp hx₂).2.2.2.2.1 i).1 j).symm,
          ((Finset.mem_filter.mp hx₂).2.2.2.2.1 i).2.symm⟩) := by
      rw [← hs1.2.2.1, ← hs2.2.2.1, heq]
    have hQ_eq : x₁.2.1.1.1 = x₂.2.1.1.1 := by
      rw [← hs1.2.2.2.2.1, ← hs2.2.2.2.2.1, heq]
    have hl_eq : x₁.1 = x₂.1 := by
      by_contra hne
      exact Finset.disjoint_left.mp (hV_disj hne) (Finset.mem_filter.mp hx₁).2.1
        (hQ_eq ▸ (Finset.mem_filter.mp hx₂).2.1)
    have hq_eq : x₁.2.1.1.2 = x₂.2.1.1.2 := by
      apply Subtype.ext; funext i j
      have h := congrArg (fun ℓ : ConcreteEdgeList N L (concreteJ L) => ℓ.1 i ⟨j.1, by omega⟩) hℓ_eq
      dsimp only [edgeListOfPair] at h
      rw [dif_pos j.2, dif_pos j.2] at h
      exact h
    have hp_eq : x₁.2.2.1.2 = x₂.2.2.1.2 := by
      apply Subtype.ext; funext i j
      by_cases hj : j.1 < concreteJ L
      · have h := congrArg (fun ℓ : ConcreteEdgeList N L (concreteJ L) => ℓ.1 i ⟨j.1, by omega⟩) hℓ_eq
        have hj1 : j.1 < concreteJ L + 1 := by omega
        simp only [edgeListOfPair, hj1, ↓reduceDIte] at h
        exact ((Finset.mem_filter.mp hx₁).2.2.2.2.1 i).1 ⟨j.1, hj⟩ |>.trans
          (h.trans (((Finset.mem_filter.mp hx₂).2.2.2.2.1 i).1 ⟨j.1, hj⟩).symm)
      · have hjJ : j = ⟨concreteJ L, by omega⟩ := Fin.ext (show j.1 = concreteJ L by omega)
        rw [hjJ]
        have h := congrArg (fun ℓ : ConcreteEdgeList N L (concreteJ L) => ℓ.1 i ⟨concreteJ L + 1, by omega⟩) hℓ_eq
        dsimp only [edgeListOfPair] at h
        rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)] at h
        exact h
    have hP_eq : x₁.2.2.1.1 = x₂.2.2.1.1 := by
      have hu1 : 1 ≤ x₁.2.1.1.1.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).2.1).1).1).1
      have hcop1 : Nat.Coprime x₁.2.1.1.1.1 x₁.2.1.1.1.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).2.1).2.2.2.2.2.1
      have hu2 : 1 ≤ x₂.2.1.1.1.1 := hQ_eq ▸ hu1
      have hcop2 : Nat.Coprime x₂.2.1.1.1.1 x₂.2.1.1.1.2 := hQ_eq ▸ hcop1
      have hcd := detH_cd_congr (N : ℤ) hQ_eq hu1 hcop1 hu2 hcop2
      have hh_eq : (Classical.choose (hA_map x₁ hx₁)).2.2.1 = (Classical.choose (hA_map x₂ hx₂)).2.2.1 :=
        congrArg (fun y => y.2.2.1) heq
      have h1_eq : (Classical.choose (hA_map x₁ hx₁)).1 = (Classical.choose (hA_map x₂ hx₂)).1 :=
        congrArg Sigma.fst heq
      have h21_eq : (Classical.choose (hA_map x₁ hx₁)).2.1 = (Classical.choose (hA_map x₂ hx₂)).2.1 :=
        congrArg (fun y => y.2.1) heq
      have hk_eq : (edgeD (Classical.choose (hA_map x₁ hx₁)).1 : ℤ) * (Classical.choose (hA_map x₁ hx₁)).2.1 =
          (edgeD (Classical.choose (hA_map x₂ hx₂)).1 : ℤ) * (Classical.choose (hA_map x₂ hx₂)).2.1 := by
        rw [h1_eq, h21_eq]
      exact detH_pair_eq (hs1.2.2.2.2.2 hu1 hcop1) (hs2.2.2.2.2.2 hu2 hcop2)
        hQ_eq hh_eq hk_eq hcd.1 hcd.2
    rcases x₁ with ⟨l₁, s₁, t₁⟩; rcases x₂ with ⟨l₂, s₂, t₂⟩
    dsimp only at hl_eq hQ_eq hq_eq hP_eq hp_eq
    subst hl_eq
    rw [Subtype.ext (Prod.ext hQ_eq hq_eq), Subtype.ext (Prod.ext hP_eq hp_eq)]
  have hwR_nn : ∀ y ∈ R_set, 0 ≤ wR y := fun y _ => by
    dsimp only [wR]; unfold concreteEdgeWeight
    refine mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hd0) (Nat.cast_nonneg _))
      (Finset.prod_nonneg (fun i _ => pow_nonneg (inv_nonneg.mpr (le_of_lt (hV_pos i))) _)))
      (mul_nonneg (abs_nonneg _) (add_nonneg (by split_ifs <;> norm_num) (abs_nonneg _)))
  rw [← Finset.sum_attach A_idx (fun x => σ * ‖physT_mat N U V d₀ Y L x.1 x.2.2 x.2.1‖)]
  exact sum_le_sum_of_inj_map A_idx.attach R_set
    (fun x => Classical.choose (hA_map x.1 x.2))
    (fun x => σ * ‖physT_mat N U V d₀ Y L x.1.1 x.1.2.2 x.1.2.1‖)
    wR hwR_nn
    (fun x _ _ => (Classical.choose_spec (hA_map x.1 x.2)).1)
    (fun x _ _ => (Classical.choose_spec (hA_map x.1 x.2)).2.1)
    (fun x₁ _ _ x₂ _ _ h => Subtype.ext (hA_inj x₁.1 x₁.2 x₂.1 x₂.2 h))

/-- **Proposition 4.5(2) (`paper/main.tex` lines 709–744) — Physical One-Edge Direct & Adjoint Domination (`(H7)`):**
bounds both the direct and adjoint excluded-endpoint inner products on `PhysState` by
`(U * V) * concreteOneEdgeDirectSum` and `(U * V) * concreteOneEdgeAdjointSum` respectively! -/
theorem phys_oneEdge_direct_and_adjoint_le {N : ℕ} [NeZero N] {U V d₀ M N₂ Y L Z : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hd0 : 0 < d₀) (hY : 0 < Y) (hUV : U * V = d₀ * (M * N₂) * Y)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hV_pos : ∀ i : Fin 26, 0 < omega27BandMass N L i)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ 1) :
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    (∑ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P
      let K_l := physS_op N U V L l ∘ₗ physT_op N U V d₀ Y L l ∘ₗ physS_op N U V L l
      σ * ‖⟪(1 - physPi_op N U V Y L hP_disj hV_pos hY l) f_l, K_l f_l⟫_ℂ‖) / (d₀ * (M * N₂) * Y) ≤
      concreteOneEdgeDirectSum N U V d₀ Y L hP_disj hV_pos hY ∧
    (∑ l : (ZMod N)ˣ,
      let f_l := ∑ P ∈ physVblk N U V M N₂ L Z l, physCoeff N L α β P • physU N U V L l P
      let K_l := physS_op N U V L l ∘ₗ physT_op N U V d₀ Y L l ∘ₗ physS_op N U V L l
      σ * ‖⟪(1 - physPi_op N U V Y L hP_disj hV_pos hY l) f_l,
        (LinearMap.adjoint K_l) (physPi_op N U V Y L hP_disj hV_pos hY l f_l)⟫_ℂ‖) / (d₀ * (M * N₂) * Y) ≤
      concreteOneEdgeAdjointSum N U V d₀ Y L hP_disj hV_pos hY :=
  ⟨phys_oneEdge_direct_le hU hV hd0 hY hUV hP_disj hV_pos hα hβ,
   phys_oneEdge_adjoint_le hU hV hd0 hY hUV hP_disj hV_pos hα hβ⟩

end ConjugacyAndOneEdge

/-! ## Section 5: Manuscript Reflected Minor-Arc Theorem `(RE1)` at `K = 26, A = 5.2` -/

section PaperMinorArcRE1

/-- **Manuscript Reflected Minor-Arc Theorem `(RE1)` at `K = 26, A = 5.2` (`paper/main.tex` Theorem 1.3(RE1) & Theorem 1.5):**
Unconditionally, for all sufficiently large `L`, every `N ≥ 2` with `log N ≤ C_N * L`, every box
`(x, M, N₂)` with `exp L ≤ x`, `M, N₂ ≥ x^(1/5)/2`, `N ≤ C_H * M * N₂`, `M * N₂ ≤ C_X * N`,
**every** mark scale `Y > 0`, and all sequences `α ∈ 𝒞_N(M; 1, Z)`, `β ∈ 𝒞_N(N₂; 1, Z)`
(`Z = exp(L^0.24)`):
`‖Q_Y_sgn N M N₂ Y L α β - Q_Y_maj N M N₂ Y L α β‖ ≤ C_RE1 * (M * N₂) * Y * L^(-(5.2 : ℝ))`! -/
theorem concreteOmega27_RE1_minor_arc (C_N C_H C_X : ℝ)
    (hCN : 1 ≤ C_N) (hCH : 0 < C_H) (hCX : 1 ≤ C_X) :
    ∃ (C_RE1 L₀ : ℝ), 0 ≤ C_RE1 ∧ 2 ≤ L₀ ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {M N₂ Y x L : ℝ},
        L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
        0 < Y →
        x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
        (N : ℝ) ≤ C_H * (M * N₂) → M * N₂ ≤ C_X * (N : ℝ) →
        ∀ {α β : ℕ → ℂ},
          InCoeffClass N M (omega27Z L) 1 α →
          InCoeffClass N N₂ (omega27Z L) 1 β →
          ‖Q_Y_sgn N M N₂ Y L α β - Q_Y_maj N M N₂ Y L α β‖ ≤
            C_RE1 * (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by
  obtain ⟨C_blk, L_blk, hCblk_nn, hLblk_2, hBlk⟩ :=
    concreteOmega27_block_operator_RE1 C_N C_H C_X 6 hCN hCH hCX (by norm_num)
  obtain ⟨L_err, hLerr_2, hErr⟩ := prop41_coprime_and_wN_error_bound C_N C_X hCN hCX
  obtain ⟨L_mert, hLm_2, hMert⟩ := omega27Band_mertens_threshold C_N hCN
  -- Threshold so `5 * exp(52 * L^0.002) < exp(L^0.24) = omega27Z L` and `x^(1/5)/2 ≥ 2`:
  -- Note `log 5 + 52 * L^0.002 < 60 * L^0.002 ≤ L^0.24` once `60 * L^0.002 ≤ L^0.24`.
  obtain ⟨L_Z, _, hLZ⟩ := exists_const_mul_rpow_le_rpow 60 0.002 0.24 (by norm_num) (by norm_num)
  let L₀ : ℝ := max (max (max L_blk L_err) (max L_mert L_Z)) 200
  have hL₀_2 : 2 ≤ L₀ := le_trans hLblk_2 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨C_blk + 1, L₀, by positivity, hL₀_2, ?_⟩
  intro N hN2 M N₂ Y x L hL hx_exp hlogN hY hMx hN₂x hN_bd hX_le α β hα hβ
  haveI : NeZero N := ⟨by omega⟩
  have hN1 : 1 ≤ N := by omega
  have hL_blk : L_blk ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL_err : L_err ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hL
  have hL_mert : L_mert ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_Z : L_Z ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hL
  have hL_200 : 200 ≤ L := le_trans (le_max_right _ _) hL
  have hL_ge1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hx_ge : Real.exp 200 ≤ x := (Real.exp_le_exp.mpr hL_200).trans hx_exp
  have hM2 : 2 ≤ M := by
    have h1 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
      calc
        (4 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp 40]
        _ = (Real.exp 200) ^ ((1 : ℝ) / 5) := by rw [← Real.exp_mul]; norm_num
        _ ≤ x ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) hx_ge (by norm_num)
    linarith
  have hN₂2 : 2 ≤ N₂ := by
    have h1 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
      calc
        (4 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp 40]
        _ = (Real.exp 200) ^ ((1 : ℝ) / 5) := by rw [← Real.exp_mul]; norm_num
        _ ≤ x ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) hx_ge (by norm_num)
    linarith
  -- Case 1: `Y` outside the active mark range `[exp(26 L^{a_min})/4, exp(52 L^{0.002})]`!
  by_cases hY_act : Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) / 4 ≤ Y ∧
      Y ≤ Real.exp (52 * L ^ (0.002 : ℝ))
  · -- Active `Y` case: combine `prop41_coprime_and_wN_error_bound` + `prop45_exact_recovery` + `concreteOmega27_block_operator_RE1`!
    obtain ⟨hP_disj, hV_pos, hY', hBlockRE1⟩ :=
      hBlk hL_blk hx_exp hlogN hY_act.1 hY_act.2 hM2 hN₂2 hMx hN₂x hN_bd hX_le
    -- Roughness separation `exp(2 L^0.002) < omega27Z L` and `5 * Y < omega27Z L`.
    have hZ_5Y : 5 * Y < omega27Z L := by
      unfold omega27Z
      have h5e : (5 : ℝ) < Real.exp (8 * L ^ (0.002 : ℝ)) := by
        have h1 : (1 : ℝ) ≤ L ^ (0.002 : ℝ) := Real.one_le_rpow hL_ge1 (by norm_num)
        linarith [Real.add_one_le_exp (8 * L ^ (0.002 : ℝ))]
      have h60 : 60 * L ^ (0.002 : ℝ) ≤ L ^ (0.24 : ℝ) := hLZ L hL_Z
      calc
        5 * Y < Real.exp (8 * L ^ (0.002 : ℝ)) * Real.exp (52 * L ^ (0.002 : ℝ)) :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right h5e hY)
            (mul_le_mul_of_nonneg_left hY_act.2 (le_of_lt (Real.exp_pos _)))
        _ = Real.exp (60 * L ^ (0.002 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (L ^ (0.24 : ℝ)) := Real.exp_le_exp.mpr h60
    have hZ_band : Real.exp (2 * L ^ (0.002 : ℝ)) < omega27Z L := by
      unfold omega27Z
      refine Real.exp_lt_exp.mpr ?_
      have h1 : 0 < L ^ (0.002 : ℝ) := Real.rpow_pos_of_pos hL0 _
      linarith [hLZ L hL_Z]
    have herr := hErr hN1 hL_err hx_exp hlogN hY hY_act.2 hMx hN₂x hX_le hα.2 hβ.2
    have hrec := prop45_exact_recovery hN2 hL_ge1 hY (by linarith) (by linarith)
      hZ_band hZ_5Y hP_disj hα hβ
    -- Apply `hBlockRE1` to our concrete physical operators!
    let σ : ℝ := ∏ i : Fin 26, (omega27BandMass N L i)⁻¹ ^ (concreteJ L + 1)
    have hMain := hBlockRE1
      (S := fun k l => PhysState N (dyadU M Y k) (dyadV N₂ k) L l)
      (T_op := fun k l => physT_op N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L l)
      (S_op := fun k l => physS_op N (dyadU M Y k) (dyadV N₂ k) L l)
      (P_op := fun k l => physPi_op N (dyadU M Y k) (dyadV N₂ k) Y L hP_disj hV_pos hY' l)
      (V_blk := fun k l => physVblk N (dyadU M Y k) (dyadV N₂ k) M N₂ L (omega27Z L) l)
      (coeff := fun _ _ P => physCoeff N L α β P)
      (u := fun k l P => physU N (dyadU M Y k) (dyadV N₂ k) L l P)
      (fun k _ l => (physS_physPi_selfAdjoint_and_inv _ _ Y L hP_disj hV_pos hY' l).1)
      (fun k _ l => (physS_physPi_selfAdjoint_and_inv _ _ Y L hP_disj hV_pos hY' l).2.1)
      (fun k _ l => (physS_physPi_selfAdjoint_and_inv _ _ Y L hP_disj hV_pos hY' l).2.2 _ _)
      (fun k _ l P hP => by
        have hPf := Finset.mem_filter.mp hP
        exact ⟨hPf.2.1, hPf.2.2.1, hPf.2.2.2.1, hPf.2.2.2.2.1,
          (Finset.mem_Icc.mp (Finset.mem_product.mp hPf.1).1).1,
          (Finset.mem_Icc.mp (Finset.mem_product.mp hPf.1).2).1,
          hPf.2.2.2.2.2.1, hPf.2.2.2.2.2.2.1, hPf.2.2.2.2.2.2.2.2.1⟩)
      (fun _ _ _ P _ => by unfold physCoeff; rw [norm_mul, norm_star]; exact mul_le_one₀ (hα.2 _) (norm_nonneg _) (hβ.2 _))
      (fun k _ => by
        have h := phys_endpoint_norm_le (N := N) (U := dyadU M Y k) (V := dyadV N₂ k)
          (M := M) (N₂ := N₂) (L := L) (Z := omega27Z L)
          (dyadU_pos (by linarith) hY' k) (dyadV_pos (by linarith) k) hP_disj hV_pos hα.2 hβ.2
        have hUV : dyadU M Y k * dyadV N₂ k = dyadD0 k * (M * N₂) * Y := by unfold dyadU dyadV; ring
        simpa [hUV] using h)
      (fun k _ l P hP => by
        have hPf := Finset.mem_filter.mp hP
        have hR1 : 1 ≤ concreteR L :=
          Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (Real.rpow_pos_of_pos hL0 _) (by norm_num)))
        exact le_of_eq (phys_conjugacy_return_moment_eq
          (dyadU_pos (by linarith) hY' k) (dyadV_pos (by linarith) k) (dyadD0_pos k) hY' hP_disj hV_pos l
          ⟨hPf.2.1, hPf.2.2.1⟩ ⟨hPf.2.2.2.1, hPf.2.2.2.2.1⟩
          (Finset.mem_Icc.mp (Finset.mem_product.mp hPf.1).1).1
          (Finset.mem_Icc.mp (Finset.mem_product.mp hPf.1).2).1
          hPf.2.2.2.2.2.1 hPf.2.2.2.2.2.2.1 hPf.2.2.2.2.2.2.2.2.1 hR1))
      (fun k _ => (phys_oneEdge_direct_and_adjoint_le
        (dyadU_pos (by linarith) hY' k) (dyadV_pos (by linarith) k) (dyadD0_pos k) hY'
        (by unfold dyadU dyadV; ring) hP_disj hV_pos hα.2 hβ.2).1)
      (fun k _ => (phys_oneEdge_direct_and_adjoint_le
        (dyadU_pos (by linarith) hY' k) (dyadV_pos (by linarith) k) (dyadD0_pos k) hY'
        (by unfold dyadU dyadV; ring) hP_disj hV_pos hα.2 hβ.2).2)
    -- Triangle inequality: `‖Q_Y_sgn - Q_Y_maj‖ ≤ ‖main‖ + ‖err‖ ≤ (C_blk + 1) * (M * N₂) * Y * L^(-5.2)`!
    have htri := norm_le_norm_add_norm_sub'
      (Q_Y_sgn N M N₂ Y L α β - Q_Y_maj N M N₂ Y L α β)
      ((((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
        ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
          if Nat.Coprime a b then ((wN_weight N L a b : ℝ) : ℂ) * markPairDiffSummand N M N₂ Y L α β a b else 0)
    have hmain_norm :
        ‖(((∏ i : Fin 26, (omega27BandMass N L i)⁻¹) ^ 2 : ℝ) : ℂ) *
          ∑ a ∈ omega27MarkSet N L, ∑ b ∈ omega27MarkSet N L,
            if Nat.Coprime a b then ((wN_weight N L a b : ℝ) : ℂ) * markPairDiffSummand N M N₂ Y L α β a b else 0‖ ≤
        C_blk * (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by
      rw [← hrec]
      refine (norm_sum_le _ _).trans ?_
      have hrew : ∀ k ∈ omega27Dyads L,
          ‖((σ : ℂ) * ∑ l : (ZMod N)ˣ,
            let f_l := ∑ P ∈ physVblk N (dyadU M Y k) (dyadV N₂ k) M N₂ L (omega27Z L) l,
              physCoeff N L α β P • physU N (dyadU M Y k) (dyadV N₂ k) L l P
            ⟪f_l, physT_op N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L l f_l⟫_ℂ) / ((dyadD0 k : ℝ) : ℂ)‖ =
          ‖(σ : ℂ) * ∑ l : (ZMod N)ˣ,
            ⟪∑ P ∈ physVblk N (dyadU M Y k) (dyadV N₂ k) M N₂ L (omega27Z L) l,
                physCoeff N L α β P • physU N (dyadU M Y k) (dyadV N₂ k) L l P,
              physT_op N (dyadU M Y k) (dyadV N₂ k) (dyadD0 k) Y L l
                (∑ P ∈ physVblk N (dyadU M Y k) (dyadV N₂ k) M N₂ L (omega27Z L) l,
                  physCoeff N L α β P • physU N (dyadU M Y k) (dyadV N₂ k) L l P)⟫_ℂ‖ / dyadD0 k := by
        intro k _
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (dyadD0_pos k))]
      rw [Finset.sum_congr rfl hrew]
      exact hMain
    linarith
  · -- Inactive `Y` case: both `Q_Y_sgn` and `Q_Y_maj` vanish identically!
    obtain ⟨hP_disj, _, _, _⟩ := hMert hN1 hL_mert hlogN
    have hout : Y < Real.exp (26 * L ^ ((0.001 : ℝ) + 1 / 27000)) / 4 ∨
        Real.exp (52 * L ^ (0.002 : ℝ)) < Y := by
      by_contra hnot; push Not at hnot; exact hY_act hnot
    obtain ⟨h01, h02⟩ := Q_Y_vanish_outside_active_Y hL_ge1 hY hP_disj hout α β
    rw [h01, h02, sub_self, norm_zero]
    positivity

/-- **Scaled Manuscript Minor-Arc Theorem `(RE1)` for arbitrary amplitude `B ≥ 0`
(e.g., `B = L^C` for `α ∈ 𝒞_N(M; C, Z)`, `β ∈ 𝒞_N(N₂; C, Z)`):** -/
theorem concreteOmega27_RE1_minor_arc_scaled (C_N C_H C_X : ℝ)
    (hCN : 1 ≤ C_N) (hCH : 0 < C_H) (hCX : 1 ≤ C_X) :
    ∃ (C_RE1 L₀ : ℝ), 0 ≤ C_RE1 ∧ 2 ≤ L₀ ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {M N₂ Y x L B : ℝ},
        L₀ ≤ L → Real.exp L ≤ x → Real.log (N : ℝ) ≤ C_N * L →
        0 < Y → 0 ≤ B →
        x ^ ((1 : ℝ) / 5) / 2 ≤ M → x ^ ((1 : ℝ) / 5) / 2 ≤ N₂ →
        (N : ℝ) ≤ C_H * (M * N₂) → M * N₂ ≤ C_X * (N : ℝ) →
        ∀ {α β : ℕ → ℂ},
          InCoeffClass N M (omega27Z L) B α →
          InCoeffClass N N₂ (omega27Z L) B β →
          ‖Q_Y_sgn N M N₂ Y L α β - Q_Y_maj N M N₂ Y L α β‖ ≤
            C_RE1 * B ^ 4 * (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by
  obtain ⟨C_RE1, L₀, hC_nn, hL₀_2, hRE1⟩ := concreteOmega27_RE1_minor_arc C_N C_H C_X hCN hCH hCX
  refine ⟨C_RE1, L₀, hC_nn, hL₀_2, ?_⟩
  intro N hN2 M N₂ Y x L B hL hx_exp hlogN hY hB hMx hN₂x hN_bd hX_le α β hα hβ
  by_cases hB0 : B = 0
  · subst hB0
    have hα0 : α = fun _ => 0 := funext fun m => norm_eq_zero.mp (le_antisymm (hα.2 m) (norm_nonneg _))
    have hβ0 : β = fun _ => 0 := funext fun n => norm_eq_zero.mp (le_antisymm (hβ.2 n) (norm_nonneg _))
    subst hα0; subst hβ0
    have hs0 : Q_Y_sgn N M N₂ Y L (fun _ => 0) (fun _ => 0) = 0 := by unfold Q_Y_sgn; simp
    have hm0 : Q_Y_maj N M N₂ Y L (fun _ => 0) (fun _ => 0) = 0 := by unfold Q_Y_maj; simp
    rw [hs0, hm0, sub_self, norm_zero]; simp
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    let α' : ℕ → ℂ := fun m => ((B⁻¹ : ℝ) : ℂ) * α m
    let β' : ℕ → ℂ := fun n => ((B⁻¹ : ℝ) : ℂ) * β n
    have hα' : InCoeffClass N M (omega27Z L) 1 α' := by
      refine ⟨fun m hm => hα.1 m (fun h0 => hm (by simp [α', h0])), fun m => ?_⟩
      dsimp only [α']; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hB)]
      calc
        B⁻¹ * ‖α m‖ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (hα.2 m) (inv_nonneg.mpr hB)
        _ = 1 := inv_mul_cancel₀ hB0
    have hβ' : InCoeffClass N N₂ (omega27Z L) 1 β' := by
      refine ⟨fun n hn => hβ.1 n (fun h0 => hn (by simp [β', h0])), fun n => ?_⟩
      dsimp only [β']; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hB)]
      calc
        B⁻¹ * ‖β n‖ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (hβ.2 n) (inv_nonneg.mpr hB)
        _ = 1 := inv_mul_cancel₀ hB0
    have hbd := hRE1 hN2 hL hx_exp hlogN hY hMx hN₂x hN_bd hX_le hα' hβ'
    have hα_eq : α = fun m => (B : ℂ) * α' m := funext fun m => by
      dsimp only [α']; rw [← mul_assoc]; norm_cast; rw [mul_inv_cancel₀ hB0]; simp
    have hβ_eq : β = fun n => (B : ℂ) * β' n := funext fun n => by
      dsimp only [β']; rw [← mul_assoc]; norm_cast; rw [mul_inv_cancel₀ hB0]; simp
    conv_lhs => rw [hα_eq, hβ_eq]
    rw [Q_Y_diff_smul α' β', norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hB 4)]
    calc
      B ^ 4 * ‖Q_Y_sgn N M N₂ Y L α' β' - Q_Y_maj N M N₂ Y L α' β'‖
          ≤ B ^ 4 * (C_RE1 * (M * N₂) * Y * L ^ (-(5.2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hbd (pow_nonneg hB 4)
      _ = C_RE1 * B ^ 4 * (M * N₂) * Y * L ^ (-(5.2 : ℝ)) := by ring

end PaperMinorArcRE1

end

end ConcreteOmega27MinorArc

#print axioms ConcreteOmega27MinorArc.concreteHN_eq_integral
#print axioms ConcreteOmega27MinorArc.Q_Y_vanish_outside_active_Y
#print axioms ConcreteOmega27MinorArc.sum_divisor_sq_prog_le
#print axioms ConcreteOmega27MinorArc.prop41_coprime_and_wN_error_bound
#print axioms ConcreteOmega27MinorArc.prop45_exact_recovery
#print axioms ConcreteOmega27MinorArc.phys_conjugacy_return_moment_eq
#print axioms ConcreteOmega27MinorArc.phys_endpoint_norm_le
#print axioms ConcreteOmega27MinorArc.phys_oneEdge_direct_and_adjoint_le
#print axioms ConcreteOmega27MinorArc.concreteOmega27_RE1_minor_arc
#print axioms ConcreteOmega27MinorArc.concreteOmega27_RE1_minor_arc_scaled

