import ConcreteOmega27AnalyticSources
import VaughanIdentity

/-!
# Section 6 Part 1: Adapted Sifted Vaughan Identity and Type I Estimate (Proposition 6.1)

This module formalizes Proposition 6.1 of `paper/main.tex` (lines 997–1035) and the underlying
sieve/Möbius lemmas of `Aquila2026` §§4.2–4.3 (Lemmas 4.4, 4.6 and Proposition 4.3) for the
conservative `K = 26`, `Z = exp(L^0.24)` datum of Theorem 1.5 (`Ω(N - p) = 27`):

1. **Section 1 — Core §6 Definitions, Indicator Property `G_N(k) ∈ {0, 1}`, `cardFactors = 27`,
   and Adapted Sifted Vaughan Identity (`Proposition 6.1(1)`):**
   - `omega27GN`, `omega27TN`, `omega27MN`, `omega27U`, `omega27cV`, `omega27T1`, `omega27T2`,
     `omega27T3`.
   - `omega27GN_zero_or_one_and_cardFactors`: for `3 * k ≤ 2 * N`, `G_N(k) ∈ {0, 1}`, and whenever
     `G_N(k) = 1`, there exist `a ∈ omega27MarkSet N L` and prime `h` with `N - k = a * h` and
     `ArithmeticFunction.cardFactors (N - k) = 27` (`(N - k).primeFactorsList.length = 27`).
   - `omega27_sifted_vaughan`: `|T_N(x; y) - (T₁ - T₂ + T₃)| ≤ 2 * Z` via
     `Goldbach.SiftedVaughan.sifted_vaughan_above` and `Chebyshev.theta_le_log4_mul_x`.

2. **Section 2 — Bonferroni Truncated Roughness Sieve (`Aquila Lemma 4.4`) and Rough Totient
   Möbius Series (`Aquila Lemma 4.6`):**
   - `bonferroni_rough_sieve`: exact combinatorial inclusion–exclusion bound via the alternating
     binomial sum identity `∑_{j=0}^R (-1)^j C(m, j) = (-1)^R C(m - 1, R)`.
   - `mertens_inv_prime_le` and `mertens_inv_prime_sub_one_le`: unconditional Mertens reciprocal
     prime sum bounds from `mertens_first_nat`.
   - `aquila_lemma46_S0_S1`: derived completely from `MobiusPNTBound` via `f = g * μ`, finite
     prime-factorization Euler products, and Rankin's trick at `σ = L^(-0.24)`: for every `B > 0`,
     `|S₀| ≤ C * L^(-B)` and `|S₁ + singularSeries N / sieveFactorZ Z N| ≤ C * L^(-B)`.

3. **Section 3 — Type I Progression Estimate (`Proposition 6.1(2)`):**
   - `omega27_typeI_estimate`: from `MobiusPNTBound` and `BombieriVinogradovInput`, for every
     `A_I > 0`, uniformly in even `N ≥ N₀`, `x = N / 4`, `L = log x`, and `y ∈ (x, 2 x]`:
     `|(T₁ - T₂) - M_N(x; y)| ≤ C_I * x * L^(-A_I)`.
-/

open scoped BigOperators Classical
open Real MeasureTheory
open ConcreteOmega27AnalyticIngredients
open ConcreteOmega27MinorArc
open ConcreteOmega27RE2Parseval
open ConcreteOmega27RE2Mobius
open ConcreteOmega27AnalyticSources
open Goldbach.SiftedVaughan

namespace ConcreteOmega27TypeI

noncomputable section

/-! ## Section 1: Core §6 Definitions, `G_N ∈ {0, 1}`, `Ω(N - k) = 27`, & Sifted Vaughan Identity -/

section SiftedVaughanSection

/-- Product of all primes `≤ Z`: `P_Z = ∏_{2 ≤ p ≤ ⌊Z⌋, p prime} p`. -/
def omega27PZ (Z : ℝ) : ℕ :=
  ∏ p ∈ (Finset.Icc 2 (Nat.floor Z)).filter Nat.Prime, p

lemma omega27PZ_pos (Z : ℝ) : 0 < omega27PZ Z :=
  Finset.prod_pos (fun _ hp => (Finset.mem_filter.mp hp).2.pos)

lemma omega27PZ_squarefree (Z : ℝ) : Squarefree (omega27PZ Z) := by
  unfold omega27PZ
  have hsub : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → Squarefree (∏ p ∈ s, p) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp, Nat.squarefree_mul_iff]
      have hpr := hs p (Finset.mem_insert_self _ _)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right (fun q hq =>
          (Nat.coprime_primes hpr (hs q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hp (heq ▸ hq)))
      exact ⟨hcop, hpr.squarefree, ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))⟩
  exact hsub _ (fun _ hp => (Finset.mem_filter.mp hp).2)

lemma prime_dvd_omega27PZ_iff {Z : ℝ} (hZ : 0 ≤ Z) {p : ℕ} (hp : Nat.Prime p) :
    p ∣ omega27PZ Z ↔ (p : ℝ) ≤ Z := by
  unfold omega27PZ
  rw [Prime.dvd_finset_prod_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rcases Finset.mem_filter.mp hq with ⟨hIcc, hq_pr⟩
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hpq
    subst heq
    exact (Nat.le_floor_iff hZ).mp (Finset.mem_Icc.mp hIcc).2
  · intro hpZ
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, (Nat.le_floor_iff hZ).mpr hpZ⟩, hp⟩, dvd_rfl⟩

lemma isZRough_iff_coprime_omega27PZ {Z : ℝ} (hZ : 0 ≤ Z) {n : ℕ} :
    IsZRough Z n ↔ Nat.Coprime n (omega27PZ Z) := by
  unfold IsZRough
  constructor
  · intro hrough
    refine Nat.coprime_of_dvd (fun p hp hpn hpPZ => ?_)
    have hgt := hrough p hp hpn
    have hle := (prime_dvd_omega27PZ_iff hZ hp).mp hpPZ
    linarith
  · intro hcop p hp hpn
    by_contra hle; push Not at hle
    have hpPZ := (prime_dvd_omega27PZ_iff hZ hp).mpr hle
    have hdvd : p ∣ Nat.gcd n (omega27PZ Z) := Nat.dvd_gcd hpn hpPZ
    rw [hcop.gcd_eq_one] at hdvd
    exact hp.ne_one (Nat.dvd_one.mp hdvd)

lemma isZRough_mul_iff {Z : ℝ} {a b : ℕ} :
    IsZRough Z (a * b) ↔ IsZRough Z a ∧ IsZRough Z b := by
  unfold IsZRough
  constructor
  · intro h
    exact ⟨fun p hp hpa => h p hp (dvd_mul_of_dvd_left hpa b),
           fun p hp hpb => h p hp (dvd_mul_of_dvd_right hpb a)⟩
  · rintro ⟨ha, hb⟩ p hp hpab
    rcases hp.dvd_mul.mp hpab with hpa | hpb
    · exact ha p hp hpa
    · exact hb p hp hpb

lemma isZRough_one (Z : ℝ) : IsZRough Z 1 := fun p hp hd => by
  exact absurd (Nat.dvd_one.mp hd) hp.ne_one

/-- Exact §6 indicator weight `G_N(k) = ∑_{a ∈ A_N} 1_{k < N, a ∣ N - k, prime((N - k)/a)}`
(`paper/main.tex` line 997). -/
def omega27GN (N : ℕ) (L : ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ omega27MarkSet N L, if k < N ∧ a ∣ (N - k) ∧ Nat.Prime ((N - k) / a) then (1 : ℝ) else 0

/-- Exact §6 von Mangoldt sum `T_N(x; y) = ∑_{x < k ≤ y} Λ(k) G_N(k)` (`paper/main.tex` line 997). -/
def omega27TN (N : ℕ) (x y L : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc (Nat.floor x) (Nat.floor y), ArithmeticFunction.vonMangoldt k * omega27GN N L k

/-- Exact §6 main term `M_N(x; y) = ∑_{a ∈ A_N} (𝔖(a N) / a) ∫_x^y du / log((N - u) / a)`
(`paper/main.tex` line 999). -/
def omega27MN (N : ℕ) (x y L : ℝ) : ℝ :=
  ∑ a ∈ omega27MarkSet N L,
    (singularSeries (a * N) / (a : ℝ)) *
      ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹

/-- Vaughan cutoff `U_V = V_V = ⌊x^(1/5)⌋` (`paper/main.tex` line 1004). -/
def omega27U (x : ℝ) : ℕ := Nat.floor (x ^ ((1 : ℝ) / 5))

/-- Truncated divisor-von-Mangoldt coefficient `c_V(r) = ∑_{ℓ ∣ r, ℓ > V} Λ(ℓ)`
(`paper/main.tex` line 1013). -/
def omega27cV (V r : ℕ) : ℝ :=
  ∑ l ∈ r.divisors.filter (V < ·), ArithmeticFunction.vonMangoldt l

lemma omega27cV_nonneg (V r : ℕ) : 0 ≤ omega27cV V r :=
  Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma omega27cV_le_log (V r : ℕ) : omega27cV V r ≤ Real.log (r : ℝ) := by
  by_cases hr : r = 0
  · subst hr; unfold omega27cV; simp
  · unfold omega27cV
    calc (∑ l ∈ r.divisors.filter (V < ·), ArithmeticFunction.vonMangoldt l)
        ≤ ∑ l ∈ r.divisors, ArithmeticFunction.vonMangoldt l :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Real.log (r : ℝ) := ArithmeticFunction.vonMangoldt_sum

/-- Sifted Vaughan Type I term `T₁(F)` (`paper/main.tex` eq. `(6.1)`). -/
def omega27T1 (N : ℕ) (x y L : ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 (omega27U x)).filter (IsZRough (omega27Z L)),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
      ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter
          (fun r => IsZRough (omega27Z L) r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y),
        Real.log (r : ℝ) * omega27GN N L (d * r)

/-- Sifted Vaughan Type I term `T₂(F)` (`paper/main.tex` eq. `(6.1)`). -/
def omega27T2 (N : ℕ) (x y L : ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 (omega27U x)).filter (IsZRough (omega27Z L)),
    ∑ l ∈ (Finset.Icc 1 (omega27U x)).filter (IsZRough (omega27Z L)),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l *
        ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter
            (fun r => IsZRough (omega27Z L) r ∧ Nat.floor x < d * l * r ∧ d * l * r ≤ Nat.floor y),
          omega27GN N L (d * l * r)

/-- Sifted Vaughan Type II term `T₃(F)` (`paper/main.tex` line 1012). -/
def omega27T3 (N : ℕ) (x y L : ℝ) : ℝ :=
  ∑ d ∈ (Finset.Ioc (omega27U x) (Nat.floor y)).filter (IsZRough (omega27Z L)),
    ∑ r ∈ (Finset.Ioc (omega27U x) (Nat.floor y)).filter
        (fun r => IsZRough (omega27Z L) r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * omega27cV (omega27U x) r * omega27GN N L (d * r)

/-- Exact prime-factor multiplicity `Ω(a) = 26` and `a.primeFactorsList.length = 26` for every
mark `a ∈ omega27MarkSet N L` when the 26 bands are pairwise disjoint. -/
lemma mem_omega27MarkSet_cardFactors {N : ℕ} {L : ℝ}
    {a : ℕ} (ha : a ∈ omega27MarkSet N L) :
    ArithmeticFunction.cardFactors a = 26 ∧ a.primeFactorsList.length = 26 := by
  rcases Finset.mem_image.mp ha with ⟨f, hf, rfl⟩
  have hf' : ∀ i : Fin 26, Nat.Prime (f i) := fun i =>
    (mem_omega27Band_iff.mp (Fintype.mem_piFinset.mp hf i)).1
  have hlen : ∀ s : Finset (Fin 26), (∏ i ∈ s, f i).primeFactorsList.length = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have hne1 : f i ≠ 0 := (hf' i).ne_zero
      have hne2 : (∏ j ∈ s, f j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => (hf' j).ne_zero)
      have hperm := Nat.perm_primeFactorsList_mul hne1 hne2
      rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime (hf' i), List.length_singleton, ih, add_comm]
  have h26 : (∏ i : Fin 26, f i).primeFactorsList.length = 26 := by
    simpa using hlen Finset.univ
  refine ⟨?_, h26⟩
  rw [ArithmeticFunction.cardFactors_apply, h26]

/-- **Proposition 6.1(1a) (`G_N(k) ∈ {0, 1}` and `Ω(N - k) = 27`):**
when the 26 bands are pairwise disjoint and `N` is large enough that
`exp(54 * L^0.002) < N / 3`, every `k` with `3 * k ≤ 2 * N` has `omega27GN N L k ∈ {0, 1}`, and
whenever `omega27GN N L k = 1` there exist `a ∈ omega27MarkSet N L` and prime `h` with
`N - k = a * h`, `ArithmeticFunction.cardFactors (N - k) = 27`, and
`(N - k).primeFactorsList.length = 27`. -/
theorem omega27GN_zero_or_one_and_cardFactors {N : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hN_large : Real.exp (54 * L ^ (0.002 : ℝ)) < (N : ℝ) / 3)
    {k : ℕ} (hk : 3 * k ≤ 2 * N) :
    (omega27GN N L k = 0 ∨ omega27GN N L k = 1) ∧
    (0 ≤ omega27GN N L k ∧ omega27GN N L k ≤ 1) ∧
    (omega27GN N L k = 1 →
      ∃ a ∈ omega27MarkSet N L, ∃ h : ℕ, Nat.Prime h ∧ N - k = a * h ∧
        ArithmeticFunction.cardFactors (N - k) = 27 ∧ (N - k).primeFactorsList.length = 27) := by
  have huniq : ∀ a₁ ∈ omega27MarkSet N L, ∀ a₂ ∈ omega27MarkSet N L,
      (k < N ∧ a₁ ∣ (N - k) ∧ Nat.Prime ((N - k) / a₁)) →
      (k < N ∧ a₂ ∣ (N - k) ∧ Nat.Prime ((N - k) / a₂)) → a₁ = a₂ := by
    intro a₁ ha₁ a₂ ha₂ ⟨_, hd₁, hp₁⟩ ⟨_, hd₂, hp₂⟩
    have hprop₁ := mem_omega27MarkSet_props hL hP_disj ha₁
    have hprop₂ := mem_omega27MarkSet_props hL hP_disj ha₂
    set h₁ : ℕ := (N - k) / a₁
    set h₂ : ℕ := (N - k) / a₂
    have heq₁ : a₁ * h₁ = N - k := Nat.mul_div_cancel' hd₁
    have heq₂ : a₂ * h₂ = N - k := Nat.mul_div_cancel' hd₂
    have hNk_ge : (N : ℝ) / 3 ≤ ((N - k : ℕ) : ℝ) := by
      have h3 : N ≤ 3 * (N - k) := by omega
      have h3r : (N : ℝ) ≤ 3 * ((N - k : ℕ) : ℝ) := by exact_mod_cast h3
      linarith
    have ha₁_le : (a₁ : ℝ) ≤ Real.exp (52 * L ^ (0.002 : ℝ)) := by
      refine hprop₁.2.2.2.2.1.trans (Real.exp_le_exp.mpr ?_)
      have hle : (0.001 : ℝ) + 26 / 27000 ≤ (0.002 : ℝ) := by norm_num
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hle) (by norm_num)
    have hh₁_gt : Real.exp (2 * L ^ (0.002 : ℝ)) < (h₁ : ℝ) := by
      have ha₁_pos : (0 : ℝ) < (a₁ : ℝ) := by exact_mod_cast (show 0 < a₁ by omega)
      have hmul : (a₁ : ℝ) * (h₁ : ℝ) = ((N - k : ℕ) : ℝ) := by exact_mod_cast heq₁
      have hprod : (a₁ : ℝ) * Real.exp (2 * L ^ (0.002 : ℝ)) < (a₁ : ℝ) * (h₁ : ℝ) := by
        calc (a₁ : ℝ) * Real.exp (2 * L ^ (0.002 : ℝ))
            ≤ Real.exp (52 * L ^ (0.002 : ℝ)) * Real.exp (2 * L ^ (0.002 : ℝ)) :=
              mul_le_mul_of_nonneg_right ha₁_le (le_of_lt (Real.exp_pos _))
          _ = Real.exp (54 * L ^ (0.002 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          _ < (N : ℝ) / 3 := hN_large
          _ ≤ ((N - k : ℕ) : ℝ) := hNk_ge
          _ = (a₁ : ℝ) * (h₁ : ℝ) := hmul.symm
      exact lt_of_mul_lt_mul_left hprod (le_of_lt ha₁_pos)
    have hh₁_dvd : h₁ ∣ a₂ * h₂ := by rw [heq₂, ← heq₁]; exact dvd_mul_left h₁ a₁
    have hh₁_eq_h₂ : h₁ = h₂ := by
      rcases hp₁.dvd_mul.mp hh₁_dvd with hda₂ | hdh₂
      · exfalso
        have hle := (hprop₂.2.2.2.2.2 h₁ hp₁ hda₂).2
        linarith
      · exact (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hdh₂
    have hmul_eq : a₁ * h₁ = a₂ * h₁ := by rw [heq₁, ← heq₂, hh₁_eq_h₂]
    exact Nat.eq_of_mul_eq_mul_right hp₁.pos hmul_eq
  let S := (omega27MarkSet N L).filter (fun a => k < N ∧ a ∣ (N - k) ∧ Nat.Prime ((N - k) / a))
  have hGN_eq : omega27GN N L k = (S.card : ℝ) := by
    unfold omega27GN; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hScard_le : S.card ≤ 1 := Finset.card_le_one.mpr (fun a₁ ha₁ a₂ ha₂ =>
    huniq a₁ (Finset.mem_filter.mp ha₁).1 a₂ (Finset.mem_filter.mp ha₂).1
      (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2)
  have h01 : omega27GN N L k = 0 ∨ omega27GN N L k = 1 := by
    rw [hGN_eq]
    have : S.card = 0 ∨ S.card = 1 := by omega
    rcases this with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  have hbd : 0 ≤ omega27GN N L k ∧ omega27GN N L k ≤ 1 := by
    rcases h01 with h | h <;> rw [h] <;> norm_num
  refine ⟨h01, hbd, fun h1 => ?_⟩
  rw [hGN_eq] at h1
  have hScard1 : S.card = 1 := by exact_mod_cast h1
  obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  rcases Finset.mem_filter.mp haS with ⟨ha_mem, hkN, hdvd, hpr⟩
  refine ⟨a, ha_mem, (N - k) / a, hpr, (Nat.mul_div_cancel' hdvd).symm, ?_, ?_⟩
  · have ha_len := (mem_omega27MarkSet_cardFactors ha_mem).2
    have ha_ne : a ≠ 0 := by
      have hge2 := (mem_omega27MarkSet_props hL hP_disj ha_mem).2.2.1; omega
    have hperm := Nat.perm_primeFactorsList_mul ha_ne hpr.ne_zero
    rw [← Nat.mul_div_cancel' hdvd, ArithmeticFunction.cardFactors_apply,
        hperm.length_eq, List.length_append, ha_len, Nat.primeFactorsList_prime hpr, List.length_singleton]
  · have ha_len := (mem_omega27MarkSet_cardFactors ha_mem).2
    have ha_ne : a ≠ 0 := by
      have hge2 := (mem_omega27MarkSet_props hL hP_disj ha_mem).2.2.1; omega
    have hperm := Nat.perm_primeFactorsList_mul ha_ne hpr.ne_zero
    rw [← Nat.mul_div_cancel' hdvd, hperm.length_eq, List.length_append,
        ha_len, Nat.primeFactorsList_prime hpr, List.length_singleton]

/-- Helper: expand `∑_{k ∈ Ioc A B} (f * g) k * w k` into a double sum over `(a, b)`. -/
private lemma expand_conv_Ioc (A B : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.Ioc A B, (f * g) k * w k) =
    ∑ a ∈ Finset.Icc 1 B,
      ∑ b ∈ (Finset.Icc 1 B).filter (fun b => A < a * b ∧ a * b ≤ B),
        f a * g b * w (a * b) := by
  have h1 : (∑ k ∈ Finset.Ioc A B, (f * g) k * w k) =
      ∑ k ∈ Finset.Ioc A B, ∑ ab ∈ k.divisorsAntidiagonal, f ab.1 * g ab.2 * w k :=
    Finset.sum_congr rfl (fun k _ => by rw [ArithmeticFunction.mul_apply, Finset.sum_mul])
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun ⟨_, ab⟩ _ => ⟨ab.1, ab.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, ⟨a, b⟩⟩ h
    rcases Finset.mem_sigma.mp h with ⟨hk, hab⟩
    have hmem : a * b = k ∧ k ≠ 0 := Nat.mem_divisorsAntidiagonal.mp hab
    have hkI : A < k ∧ k ≤ B := Finset.mem_Ioc.mp hk
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => hmem.2 (by rw [← hmem.1, h0, zero_mul]))
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => hmem.2 (by rw [← hmem.1, h0, mul_zero]))
    have hale : a ≤ B := (Nat.le_mul_of_pos_right a hb1).trans (hmem.1.le.trans hkI.2)
    have hble : b ≤ B := (Nat.le_mul_of_pos_left b ha1).trans (hmem.1.le.trans hkI.2)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, hale⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hble⟩, by rw [hmem.1]; exact hkI⟩⟩
  · rintro ⟨k₁, ⟨a₁, b₁⟩⟩ h₁ ⟨k₂, ⟨a₂, b₂⟩⟩ h₂ heq
    have ha : a₁ = a₂ := congrArg Sigma.fst heq
    have hb : b₁ = b₂ := by simpa only [Sigma.mk.inj_iff, ha, heq_eq_eq, true_and] using heq
    have hp₁ : a₁ * b₁ = k₁ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h₁).2).1
    have hp₂ : a₂ * b₂ = k₂ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h₂).2).1
    have hk : k₁ = k₂ := by rw [← hp₁, ← hp₂, ha, hb]
    subst hk; subst ha; subst hb; rfl
  · rintro ⟨a, b⟩ h
    rcases Finset.mem_sigma.mp h with ⟨ha, hb⟩
    rcases Finset.mem_filter.mp hb with ⟨_, hlo, hhi⟩
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).1).1
    refine ⟨⟨a * b, (a, b)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt (mul_pos ha1 hb1)⟩⟩, rfl⟩
  · rintro ⟨k, ⟨a, b⟩⟩ h
    have hp : a * b = k := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp h).2).1
    dsimp only; rw [hp]

private lemma sifted_vaughan_T1 {N : ℕ} {x y L : ℝ} (hx1 : 1 ≤ x) (hxy : x ≤ y) :
    (∑ k ∈ Finset.Ioc (Nat.floor x) (Nat.floor y),
        (sift (omega27PZ (omega27Z L)) (upTo (omega27U x) ArithmeticFunction.moebius) *
          sift (omega27PZ (omega27Z L)) ArithmeticFunction.log) k * omega27GN N L k) =
      omega27T1 N x y L := by
  set P := omega27PZ (omega27Z L)
  set U := omega27U x
  have hZ_nn : 0 ≤ omega27Z L := le_of_lt (Real.exp_pos _)
  have hsift_iff : ∀ n : ℕ, n.Coprime P ↔ IsZRough (omega27Z L) n :=
    fun n => (isZRough_iff_coprime_omega27PZ hZ_nn).symm
  rw [expand_conv_Ioc]
  unfold omega27T1
  have hU_le : U ≤ Nat.floor y := by
    have hx15 : x ^ ((1 : ℝ) / 5) ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    exact Nat.floor_mono (hx15.trans hxy)
  have hsub : (Finset.Icc 1 U).filter (IsZRough (omega27Z L)) ⊆ Finset.Icc 1 (Nat.floor y) := by
    intro d hd; rcases Finset.mem_filter.mp hd with ⟨hI, _⟩
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans hU_le⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun d hd => ?_)
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdR⟩
    have hd_leU : d ≤ U := (Finset.mem_Icc.mp hdI).2
    rw [Finset.mul_sum]
    have hsub_r : (Finset.Icc 1 (Nat.floor y)).filter
          (fun r => IsZRough (omega27Z L) r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y) ⊆
        (Finset.Icc 1 (Nat.floor y)).filter (fun r => Nat.floor x < d * r ∧ d * r ≤ Nat.floor y) := by
      intro r hr; rcases Finset.mem_filter.mp hr with ⟨hI, _, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨hI, h1, h2⟩
    rw [← Finset.sum_subset hsub_r]
    · refine Finset.sum_congr rfl (fun r hr => ?_)
      have hrR := (Finset.mem_filter.mp hr).2.1
      change (if d.Coprime P then if d ≤ U then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 else 0) *
          (if r.Coprime P then Real.log (r : ℝ) else 0) * omega27GN N L (d * r) = _
      rw [if_pos ((hsift_iff d).mpr hdR), if_pos hd_leU, if_pos ((hsift_iff r).mpr hrR)]; ring
    · intro r hr hnot
      have hrnotR : ¬ IsZRough (omega27Z L) r := fun hR =>
        hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, hR, (Finset.mem_filter.mp hr).2⟩)
      change (if d.Coprime P then if d ≤ U then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 else 0) *
          (if r.Coprime P then Real.log (r : ℝ) else 0) * omega27GN N L (d * r) = 0
      rw [if_neg (mt (hsift_iff r).mp hrnotR), mul_zero, zero_mul]
  · intro d hd hnot
    have hzero : sift P (upTo U ArithmeticFunction.moebius) d = 0 := by
      change (if d.Coprime P then if d ≤ U then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0 else 0) = 0
      by_cases hc : d.Coprime P
      · rw [if_pos hc]
        have hgt : ¬ d ≤ U := fun hle => hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, hle⟩, (hsift_iff d).mp hc⟩)
        rw [if_neg hgt]
      · rw [if_neg hc]
    exact Finset.sum_eq_zero (fun r _ => by rw [hzero, zero_mul, zero_mul])

private lemma sifted_vaughan_T2 {N : ℕ} {x y L : ℝ} :
    (∑ k ∈ Finset.Ioc (Nat.floor x) (Nat.floor y),
        (sift (omega27PZ (omega27Z L)) (upTo (omega27U x) ArithmeticFunction.moebius) *
          sift (omega27PZ (omega27Z L)) ArithmeticFunction.zeta *
          sift (omega27PZ (omega27Z L)) (upTo (omega27U x) ArithmeticFunction.vonMangoldt)) k * omega27GN N L k) =
      omega27T2 N x y L := by
  set P := omega27PZ (omega27Z L)
  set U := omega27U x
  have hZ_nn : 0 ≤ omega27Z L := le_of_lt (Real.exp_pos _)
  have hsift_iff : ∀ n : ℕ, n.Coprime P ↔ IsZRough (omega27Z L) n :=
    fun n => (isZRough_iff_coprime_omega27PZ hZ_nn).symm
  have hassoc :
      sift P (upTo U ArithmeticFunction.moebius) * sift P ArithmeticFunction.zeta *
        sift P (upTo U ArithmeticFunction.vonMangoldt) =
      (sift P (upTo U ArithmeticFunction.moebius) * sift P (upTo U ArithmeticFunction.vonMangoldt)) *
        sift P ArithmeticFunction.zeta := by ring
  rw [hassoc, expand_conv_Ioc]
  unfold omega27T2
  have hLHS :
      (∑ q ∈ Finset.Icc 1 (Nat.floor y),
        ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => Nat.floor x < q * r ∧ q * r ≤ Nat.floor y),
          (sift P (upTo U ArithmeticFunction.moebius) * sift P (upTo U ArithmeticFunction.vonMangoldt)) q *
            sift P ArithmeticFunction.zeta r * omega27GN N L (q * r)) =
      ∑ q ∈ Finset.Icc 1 (Nat.floor y),
        ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough (omega27Z L) r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y),
          ∑ dl ∈ q.divisorsAntidiagonal.filter (fun dl => dl.1 ≤ U ∧ dl.2 ≤ U ∧ IsZRough (omega27Z L) dl.1 ∧ IsZRough (omega27Z L) dl.2),
            ((ArithmeticFunction.moebius dl.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt dl.2 * omega27GN N L (q * r) := by
    refine Finset.sum_congr rfl (fun q _ => ?_)
    have hsub_r : (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough (omega27Z L) r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y) ⊆
        (Finset.Icc 1 (Nat.floor y)).filter (fun r => Nat.floor x < q * r ∧ q * r ≤ Nat.floor y) := by
      intro r hr; rcases Finset.mem_filter.mp hr with ⟨hI, _, h1, h2⟩; exact Finset.mem_filter.mpr ⟨hI, h1, h2⟩
    rw [← Finset.sum_subset hsub_r]
    · refine Finset.sum_congr rfl (fun r hr => ?_)
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      have hrR : IsZRough (omega27Z L) r := (Finset.mem_filter.mp hr).2.1
      have hzr : sift P ArithmeticFunction.zeta r = 1 := by
        change (if r.Coprime P then ((ArithmeticFunction.zeta r : ℕ) : ℝ) else 0) = 1
        rw [if_pos ((hsift_iff r).mpr hrR), ArithmeticFunction.zeta_apply_ne (by omega)]; simp
      rw [hzr, mul_one, ArithmeticFunction.mul_apply, Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.filter_subset
        (fun dl : ℕ × ℕ => dl.1 ≤ U ∧ dl.2 ≤ U ∧ IsZRough (omega27Z L) dl.1 ∧ IsZRough (omega27Z L) dl.2) _)]
      · refine Finset.sum_congr rfl (fun dl hdl => ?_)
        rcases Finset.mem_filter.mp hdl with ⟨_, hdU, hlU, hdR, hlR⟩
        change (if dl.1.Coprime P then if dl.1 ≤ U then ((ArithmeticFunction.moebius dl.1 : ℤ) : ℝ) else 0 else 0) *
            (if dl.2.Coprime P then if dl.2 ≤ U then ArithmeticFunction.vonMangoldt dl.2 else 0 else 0) *
            omega27GN N L (q * r) = _
        rw [if_pos ((hsift_iff dl.1).mpr hdR), if_pos hdU, if_pos ((hsift_iff dl.2).mpr hlR), if_pos hlU]
      · intro dl hdl hnot
        change (if dl.1.Coprime P then if dl.1 ≤ U then ((ArithmeticFunction.moebius dl.1 : ℤ) : ℝ) else 0 else 0) *
            (if dl.2.Coprime P then if dl.2 ≤ U then ArithmeticFunction.vonMangoldt dl.2 else 0 else 0) *
            omega27GN N L (q * r) = 0
        by_cases hc1 : dl.1.Coprime P
        · by_cases hu1 : dl.1 ≤ U
          · by_cases hc2 : dl.2.Coprime P
            · by_cases hu2 : dl.2 ≤ U
              · exact absurd (Finset.mem_filter.mpr ⟨hdl, hu1, hu2, (hsift_iff _).mp hc1, (hsift_iff _).mp hc2⟩) hnot
              · rw [if_pos hc1, if_pos hu1, if_pos hc2, if_neg hu2, mul_zero, zero_mul]
            · rw [if_neg hc2, mul_zero, zero_mul]
          · rw [if_pos hc1, if_neg hu1, zero_mul, zero_mul]
        · rw [if_neg hc1, zero_mul, zero_mul]
    · intro r hr hnot
      have hrnotR : ¬ IsZRough (omega27Z L) r := fun hR =>
        hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, hR, (Finset.mem_filter.mp hr).2⟩)
      have hzr : sift P ArithmeticFunction.zeta r = 0 := by
        change (if r.Coprime P then ((ArithmeticFunction.zeta r : ℕ) : ℝ) else 0) = 0
        rw [if_neg (mt (hsift_iff r).mp hrnotR)]
      rw [hzr, mul_zero, zero_mul]
  rw [hLHS]
  have hstep :
      (∑ q ∈ Finset.Icc 1 (Nat.floor y),
        ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough (omega27Z L) r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y),
          ∑ dl ∈ q.divisorsAntidiagonal.filter (fun dl => dl.1 ≤ U ∧ dl.2 ≤ U ∧ IsZRough (omega27Z L) dl.1 ∧ IsZRough (omega27Z L) dl.2),
            ((ArithmeticFunction.moebius dl.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt dl.2 * omega27GN N L (q * r)) =
      ∑ d ∈ (Finset.Icc 1 U).filter (IsZRough (omega27Z L)),
        ∑ l ∈ (Finset.Icc 1 U).filter (IsZRough (omega27Z L)),
          ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter
              (fun r => IsZRough (omega27Z L) r ∧ Nat.floor x < d * l * r ∧ d * l * r ≤ Nat.floor y),
            ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l * omega27GN N L (d * l * r) := by
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨⟨_, r⟩, dl⟩ _ => ⟨⟨dl.1, dl.2⟩, r⟩) ?_ ?_ ?_ ?_
    · rintro ⟨⟨q, r⟩, ⟨d, l⟩⟩ h
      rcases Finset.mem_sigma.mp h with ⟨hqr, hdl⟩
      rcases Finset.mem_sigma.mp hqr with ⟨_, hr⟩
      rcases Finset.mem_filter.mp hr with ⟨hrI, hrR, hlo, hhi⟩
      rcases Finset.mem_filter.mp hdl with ⟨hdlA, hdU, hlU, hdR, hlR⟩
      have hmem : d * l = q ∧ q ≠ 0 := Nat.mem_divisorsAntidiagonal.mp hdlA
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => hmem.2 (by rw [← hmem.1, h0, zero_mul]))
      have hl1 : 1 ≤ l := Nat.pos_of_ne_zero (fun h0 => hmem.2 (by rw [← hmem.1, h0, mul_zero]))
      exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdU⟩, hdR⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hlU⟩, hlR⟩⟩,
        Finset.mem_filter.mpr ⟨hrI, hrR, by rw [hmem.1]; exact hlo, by rw [hmem.1]; exact hhi⟩⟩
    · rintro ⟨⟨q₁, r₁⟩, ⟨d₁, l₁⟩⟩ h₁ ⟨⟨q₂, r₂⟩, ⟨d₂, l₂⟩⟩ h₂ heq
      dsimp only at heq
      have hdl : (⟨d₁, l₁⟩ : Σ _ : ℕ, ℕ) = ⟨d₂, l₂⟩ := congrArg Sigma.fst heq
      have hd : d₁ = d₂ := congrArg Sigma.fst hdl
      have hl : l₁ = l₂ := by simpa only [Sigma.mk.inj_iff, hd, heq_eq_eq, true_and] using hdl
      have hr : r₁ = r₂ := by simpa only [Sigma.mk.inj_iff, hdl, heq_eq_eq, true_and] using heq
      have hp₁ : d₁ * l₁ = q₁ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).1).1
      have hp₂ : d₂ * l₂ = q₂ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).1).1
      have hq : q₁ = q₂ := by rw [← hp₁, ← hp₂, hd, hl]
      subst hq; subst hr; subst hd; subst hl; rfl
    · rintro ⟨⟨d, l⟩, r⟩ h
      rcases Finset.mem_sigma.mp h with ⟨hdl, hr⟩
      rcases Finset.mem_sigma.mp hdl with ⟨hd, hl⟩
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdR⟩
      rcases Finset.mem_filter.mp hl with ⟨hlI, hlR⟩
      rcases Finset.mem_filter.mp hr with ⟨hrI, hrR, hlo, hhi⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hlI).1
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrI).1
      have hdl_le : d * l ≤ Nat.floor y := (Nat.le_mul_of_pos_right (d * l) hr1).trans hhi
      refine ⟨⟨⟨d * l, r⟩, (d, l)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hdl_le⟩,
        Finset.mem_filter.mpr ⟨hrI, hrR, hlo, hhi⟩⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt (mul_pos hd1 hl1)⟩,
          (Finset.mem_Icc.mp hdI).2, (Finset.mem_Icc.mp hlI).2, hdR, hlR⟩⟩, rfl⟩
    · rintro ⟨⟨q, r⟩, ⟨d, l⟩⟩ h
      have hp : d * l = q := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).1).1
      dsimp only; rw [hp]
  rw [hstep]
  exact Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun l _ => by rw [Finset.mul_sum]))

private lemma sifted_vaughan_T3 {N : ℕ} {x y L : ℝ} :
    (∑ k ∈ Finset.Ioc (Nat.floor x) (Nat.floor y),
        (sift (omega27PZ (omega27Z L)) ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - upTo (omega27U x) ArithmeticFunction.moebius) *
          sift (omega27PZ (omega27Z L)) ArithmeticFunction.zeta *
          sift (omega27PZ (omega27Z L)) (ArithmeticFunction.vonMangoldt - upTo (omega27U x) ArithmeticFunction.vonMangoldt)) k *
          omega27GN N L k) =
      omega27T3 N x y L := by
  set P := omega27PZ (omega27Z L)
  set U := omega27U x
  have hZ_nn : 0 ≤ omega27Z L := le_of_lt (Real.exp_pos _)
  have hsift_iff : ∀ n : ℕ, n.Coprime P ↔ IsZRough (omega27Z L) n :=
    fun n => (isZRough_iff_coprime_omega27PZ hZ_nn).symm
  rw [mul_assoc, expand_conv_Ioc]
  unfold omega27T3
  have hsub_d : (Finset.Ioc U (Nat.floor y)).filter (IsZRough (omega27Z L)) ⊆ Finset.Icc 1 (Nat.floor y) := by
    intro d hd; rcases Finset.mem_filter.mp hd with ⟨hI, _⟩
    exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hI).1; omega, (Finset.mem_Ioc.mp hI).2⟩
  have hconv_r : ∀ r : ℕ, 1 ≤ r →
      (sift P ArithmeticFunction.zeta *
        sift P (ArithmeticFunction.vonMangoldt - upTo U ArithmeticFunction.vonMangoldt)) r =
      if IsZRough (omega27Z L) r ∧ U < r then omega27cV U r else 0 := by
    intro r hr1
    rw [mul_comm, ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (f := fun l m =>
          sift P (ArithmeticFunction.vonMangoldt - upTo U ArithmeticFunction.vonMangoldt) l *
            sift P ArithmeticFunction.zeta m)]
    by_cases hcond : IsZRough (omega27Z L) r ∧ U < r
    · rw [if_pos hcond]
      unfold omega27cV
      rw [← Finset.sum_subset (Finset.filter_subset (U < ·) r.divisors)]
      · refine Finset.sum_congr rfl (fun l hl => ?_)
        rcases Finset.mem_filter.mp hl with ⟨hlD, hlU⟩
        have hl_dvd : l ∣ r := (Nat.mem_divisors.mp hlD).1
        have hm_pos : 1 ≤ r / l := Nat.div_pos (Nat.le_of_dvd hr1 hl_dvd) (Nat.pos_of_dvd_of_pos hl_dvd hr1)
        have hmul_rl : l * (r / l) = r := Nat.mul_div_cancel' hl_dvd
        have hboth := isZRough_mul_iff.mp (hmul_rl.symm ▸ hcond.1)
        change (if l.Coprime P then ArithmeticFunction.vonMangoldt l -
            (if l ≤ U then ArithmeticFunction.vonMangoldt l else 0) else 0) *
          (if (r / l).Coprime P then ((ArithmeticFunction.zeta (r / l) : ℕ) : ℝ) else 0) = _
        rw [if_pos ((hsift_iff l).mpr hboth.1), if_neg (not_le.mpr hlU),
            if_pos ((hsift_iff (r / l)).mpr hboth.2), ArithmeticFunction.zeta_apply_ne (by omega)]
        simp
      · intro l hl hnot
        have hl_le : l ≤ U := not_lt.mp (fun hgt => hnot (Finset.mem_filter.mpr ⟨hl, hgt⟩))
        change (if l.Coprime P then ArithmeticFunction.vonMangoldt l -
            (if l ≤ U then ArithmeticFunction.vonMangoldt l else 0) else 0) *
          (if (r / l).Coprime P then ((ArithmeticFunction.zeta (r / l) : ℕ) : ℝ) else 0) = 0
        rw [if_pos hl_le, sub_self]; split_ifs <;> simp
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero (fun l hl => ?_)
      have hl_dvd : l ∣ r := (Nat.mem_divisors.mp hl).1
      have hl_le_r : l ≤ r := Nat.le_of_dvd hr1 hl_dvd
      have hmul_rl : l * (r / l) = r := Nat.mul_div_cancel' hl_dvd
      change (if l.Coprime P then ArithmeticFunction.vonMangoldt l -
          (if l ≤ U then ArithmeticFunction.vonMangoldt l else 0) else 0) *
        (if (r / l).Coprime P then ((ArithmeticFunction.zeta (r / l) : ℕ) : ℝ) else 0) = 0
      by_cases hc1 : l.Coprime P
      · by_cases hc2 : (r / l).Coprime P
        · have hrR : IsZRough (omega27Z L) r := by
            rw [← hmul_rl]; exact isZRough_mul_iff.mpr ⟨(hsift_iff _).mp hc1, (hsift_iff _).mp hc2⟩
          have hr_le : r ≤ U := not_lt.mp (fun hgt => hcond ⟨hrR, hgt⟩)
          rw [if_pos hc1, if_pos hc2, if_pos (hl_le_r.trans hr_le), sub_self, zero_mul]
        · rw [if_neg hc2, mul_zero]
      · rw [if_neg hc1, zero_mul]
  rw [← Finset.sum_subset hsub_d]
  · refine Finset.sum_congr rfl (fun d hd => ?_)
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdR⟩
    have hd_gt : U < d := (Finset.mem_Ioc.mp hdI).1
    have hmu : sift P ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - upTo U ArithmeticFunction.moebius) d =
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
      change (if d.Coprime P then ((ArithmeticFunction.moebius d : ℤ) : ℝ) -
          (if d ≤ U then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) else 0) = _
      rw [if_pos ((hsift_iff d).mpr hdR), if_neg (not_le.mpr hd_gt), sub_zero]
    have hsub_r : (Finset.Ioc U (Nat.floor y)).filter
          (fun r => IsZRough (omega27Z L) r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y) ⊆
        (Finset.Icc 1 (Nat.floor y)).filter (fun r => Nat.floor x < d * r ∧ d * r ≤ Nat.floor y) := by
      intro r hr; rcases Finset.mem_filter.mp hr with ⟨hI, _, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hI).1; omega, (Finset.mem_Ioc.mp hI).2⟩, h1, h2⟩
    rw [← Finset.sum_subset hsub_r]
    · refine Finset.sum_congr rfl (fun r hr => ?_)
      rcases Finset.mem_filter.mp hr with ⟨hrI, hrR, _, _⟩
      have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hrI).1; omega
      rw [hmu, hconv_r r hr1, if_pos ⟨hrR, (Finset.mem_Ioc.mp hrI).1⟩]
    · intro r hr hnot
      rcases Finset.mem_filter.mp hr with ⟨hrI, hlo, hhi⟩
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrI).1
      have hnot_cond : ¬ (IsZRough (omega27Z L) r ∧ U < r) := fun ⟨hR, hU⟩ =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hU, (Finset.mem_Icc.mp hrI).2⟩, hR, hlo, hhi⟩)
      rw [hconv_r r hr1, if_neg hnot_cond, mul_zero, zero_mul]
  · intro d hd hnot
    have hzero : sift P ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - upTo U ArithmeticFunction.moebius) d = 0 := by
      change (if d.Coprime P then ((ArithmeticFunction.moebius d : ℤ) : ℝ) -
          (if d ≤ U then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) else 0) = 0
      by_cases hc : d.Coprime P
      · rw [if_pos hc]
        have hd_le : d ≤ U := not_lt.mp (fun hgt =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, (Finset.mem_Icc.mp hd).2⟩, (hsift_iff d).mp hc⟩))
        rw [if_pos hd_le, sub_self]
      · rw [if_neg hc]
    exact Finset.sum_eq_zero (fun r _ => by rw [hzero, zero_mul, zero_mul])

/-- **Proposition 6.1(1b) (Adapted Sifted Vaughan Identity, `paper/main.tex` eq. `(6.1)`):**
for `x ≥ 2`, `y ∈ [x, 2 x]`, `omega27U x < Nat.floor x`, and `0 ≤ omega27GN N L k ≤ 1` on
`Ioc ⌊x⌋ ⌊y⌋`,
`|omega27TN N x y L - (omega27T1 N x y L - omega27T2 N x y L + omega27T3 N x y L)| ≤ 2 * omega27Z L`. -/
theorem omega27_sifted_vaughan {N : ℕ} {x y L : ℝ} (hx2 : 2 ≤ x) (hxy : x ≤ y) (hy2x : y ≤ 2 * x)
    (hUx : omega27U x < Nat.floor x)
    (hGN01 : ∀ k ∈ Finset.Ioc (Nat.floor x) (Nat.floor y), 0 ≤ omega27GN N L k ∧ omega27GN N L k ≤ 1) :
    |omega27TN N x y L - (omega27T1 N x y L - omega27T2 N x y L + omega27T3 N x y L)| ≤
      2 * omega27Z L := by
  have hx1 : 1 ≤ x := by linarith
  have hZ_nn : 0 ≤ omega27Z L := le_of_lt (Real.exp_pos _)
  have hT1 := sifted_vaughan_T1 (N := N) (L := L) hx1 hxy
  have hT2 := sifted_vaughan_T2 (N := N) (x := x) (y := y) (L := L)
  have hT3 := sifted_vaughan_T3 (N := N) (x := x) (y := y) (L := L)
  set P := omega27PZ (omega27Z L)
  set U := omega27U x
  have hcomb : omega27T1 N x y L - omega27T2 N x y L + omega27T3 N x y L =
      ∑ k ∈ Finset.Ioc (Nat.floor x) (Nat.floor y),
        sift P ArithmeticFunction.vonMangoldt k * omega27GN N L k := by
    rw [← hT1, ← hT2, ← hT3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkU : U < k := lt_trans hUx (Finset.mem_Ioc.mp hk).1
    have hv := sifted_vaughan_above P U U k hkU
    linarith [congrArg (· * omega27GN N L k) hv]
  rw [hcomb]
  unfold omega27TN
  rw [← Finset.sum_sub_distrib]
  -- Only `k ∈ Ioc ⌊x⌋ ⌊y⌋` with `¬ k.Coprime P` survive, and `Λ(k) ≠ 0` means `k = p^j` with `p ≤ Z`.
  have hdiff_eq :
      (∑ k ∈ Finset.Ioc (Nat.floor x) (Nat.floor y),
        (ArithmeticFunction.vonMangoldt k * omega27GN N L k -
          sift P ArithmeticFunction.vonMangoldt k * omega27GN N L k)) =
      ∑ k ∈ (Finset.Ioc (Nat.floor x) (Nat.floor y)).filter (fun k => ¬ k.Coprime P ∧ IsPrimePow k),
        ArithmeticFunction.vonMangoldt k * omega27GN N L k := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun k : ℕ => ¬ k.Coprime P ∧ IsPrimePow k) _)]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      have hnc := (Finset.mem_filter.mp hk).2.1
      change _ - (if k.Coprime P then ArithmeticFunction.vonMangoldt k else 0) * _ = _
      rw [if_neg hnc, zero_mul, sub_zero]
    · intro k hk hnot
      change ArithmeticFunction.vonMangoldt k * omega27GN N L k -
        (if k.Coprime P then ArithmeticFunction.vonMangoldt k else 0) * omega27GN N L k = 0
      by_cases hc : k.Coprime P
      · rw [if_pos hc, sub_self]
      · have hnp : ¬ IsPrimePow k := fun hp => hnot (Finset.mem_filter.mpr ⟨hk, hc, hp⟩)
        rw [if_neg hc, ArithmeticFunction.vonMangoldt_apply, if_neg hnp]; ring
  rw [hdiff_eq]
  -- Map each `k = p^j` in `Ioc ⌊x⌋ ⌊y⌋` with `¬ k.Coprime P` injectively to `p = k.minFac ≤ Z`!
  set S_bad := (Finset.Ioc (Nat.floor x) (Nat.floor y)).filter (fun k => ¬ k.Coprime P ∧ IsPrimePow k)
  have hinj : Set.InjOn Nat.minFac (S_bad : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rcases Finset.mem_filter.mp hk₁ with ⟨hI₁, _, hpp₁⟩
    rcases Finset.mem_filter.mp hk₂ with ⟨hI₂, _, hpp₂⟩
    rcases (isPrimePow_nat_iff k₁).mp hpp₁ with ⟨p₁, j₁, hp₁, hj₁, rfl⟩
    rcases (isPrimePow_nat_iff k₂).mp hpp₂ with ⟨p₂, j₂, hp₂, hj₂, rfl⟩
    have hm1 : (p₁ ^ j₁).minFac = p₁ := by
      have hdvd : (p₁ ^ j₁).minFac ∣ p₁ ^ j₁ := Nat.minFac_dvd _
      have hpr := Nat.minFac_prime (Nat.ne_of_gt (one_lt_pow₀ hp₁.one_lt (Nat.ne_of_gt hj₁)))
      exact (Nat.prime_dvd_prime_iff_eq hpr hp₁).mp (hpr.dvd_of_dvd_pow hdvd)
    have hm2 : (p₂ ^ j₂).minFac = p₂ := by
      have hdvd : (p₂ ^ j₂).minFac ∣ p₂ ^ j₂ := Nat.minFac_dvd _
      have hpr := Nat.minFac_prime (Nat.ne_of_gt (one_lt_pow₀ hp₂.one_lt (Nat.ne_of_gt hj₂)))
      exact (Nat.prime_dvd_prime_iff_eq hpr hp₂).mp (hpr.dvd_of_dvd_pow hdvd)
    rw [hm1, hm2] at heq; subst heq
    -- Show `j₁ = j₂`: both `p₁ ^ j₁` and `p₁ ^ j₂` lie in `(⌊x⌋, 2 ⌊x⌋]`? Wait: `(x, 2 x]`!
    have hgt1 : x < ((p₁ ^ j₁ : ℕ) : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hI₁).1
    have hle1 : ((p₁ ^ j₁ : ℕ) : ℝ) ≤ 2 * x :=
      ((Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hI₁).2).trans hy2x
    have hgt2 : x < ((p₁ ^ j₂ : ℕ) : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hI₂).1
    have hle2 : ((p₁ ^ j₂ : ℕ) : ℝ) ≤ 2 * x :=
      ((Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hI₂).2).trans hy2x
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2mul : 2 * (p₁ ^ j₁) ≤ p₁ ^ j₂ := by
          calc 2 * p₁ ^ j₁ ≤ p₁ * p₁ ^ j₁ := Nat.mul_le_mul_right _ hp₁.two_le
            _ = p₁ ^ (j₁ + 1) := by rw [pow_succ']
            _ ≤ p₁ ^ j₂ := Nat.pow_le_pow_right hp₁.pos (by omega)
        have h2r : 2 * ((p₁ ^ j₁ : ℕ) : ℝ) ≤ ((p₁ ^ j₂ : ℕ) : ℝ) := by exact_mod_cast h2mul
        linarith
      · have h2mul : 2 * (p₁ ^ j₂) ≤ p₁ ^ j₁ := by
          calc 2 * p₁ ^ j₂ ≤ p₁ * p₁ ^ j₂ := Nat.mul_le_mul_right _ hp₁.two_le
            _ = p₁ ^ (j₂ + 1) := by rw [pow_succ']
            _ ≤ p₁ ^ j₁ := Nat.pow_le_pow_right hp₁.pos (by omega)
        have h2r : 2 * ((p₁ ^ j₂ : ℕ) : ℝ) ≤ ((p₁ ^ j₁ : ℕ) : ℝ) := by exact_mod_cast h2mul
        linarith
    rw [hj_eq]
  have himg : S_bad.image Nat.minFac ⊆ (Finset.Ioc 0 (Nat.floor (omega27Z L))).filter Nat.Prime := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    rcases Finset.mem_filter.mp hk with ⟨_, hnc, hpp⟩
    rcases (isPrimePow_nat_iff k).mp hpp with ⟨p, j, hp, hj, rfl⟩
    have hm : (p ^ j).minFac = p := by
      have hpr := Nat.minFac_prime (Nat.ne_of_gt (one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hj)))
      exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow (Nat.minFac_dvd _))
    rw [hm]
    have hpZ : (p : ℝ) ≤ omega27Z L := by
      have hnr : ¬ IsZRough (omega27Z L) (p ^ j) := fun hr => hnc ((isZRough_iff_coprime_omega27PZ hZ_nn).mp hr)
      unfold IsZRough at hnr; push Not at hnr
      rcases hnr with ⟨q', hq'_pr, hq'_dvd, hq'_le⟩
      have hqp : q' = p := (Nat.prime_dvd_prime_iff_eq hq'_pr hp).mp (hq'_pr.dvd_of_dvd_pow hq'_dvd)
      rwa [← hqp]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos, (Nat.le_floor_iff hZ_nn).mpr hpZ⟩, hp⟩
  have hsum_nn : 0 ≤ ∑ k ∈ S_bad, ArithmeticFunction.vonMangoldt k * omega27GN N L k :=
    Finset.sum_nonneg (fun k hk => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (hGN01 k (Finset.mem_filter.mp hk).1).1)
  rw [abs_of_nonneg hsum_nn]
  have hle1 : (∑ k ∈ S_bad, ArithmeticFunction.vonMangoldt k * omega27GN N L k) ≤
      ∑ k ∈ S_bad, Real.log ((k.minFac : ℕ) : ℝ) := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hG1 := (hGN01 k (Finset.mem_filter.mp hk).1).2
    have hL : ArithmeticFunction.vonMangoldt k = Real.log ((k.minFac : ℕ) : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply, if_pos (Finset.mem_filter.mp hk).2.2]
    rw [hL]
    exact mul_le_of_le_one_right (Real.log_nonneg (by exact_mod_cast Nat.minFac_pos k)) hG1
  have hle2 : (∑ k ∈ S_bad, Real.log ((k.minFac : ℕ) : ℝ)) ≤ Chebyshev.theta (omega27Z L) := by
    rw [← Finset.sum_image (f := fun p : ℕ => Real.log (p : ℝ)) (by intro a ha b hb h; exact hinj ha hb h)]
    unfold Chebyshev.theta
    exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
  have hlog4 : Real.log 4 ≤ 2 := by
    have h1 : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by
      have := Real.exp_one_gt_d9; nlinarith
    have h2 := Real.log_le_log (by norm_num) h1
    rw [Real.log_pow, Real.log_exp] at h2; norm_num at h2; exact h2
  calc (∑ k ∈ S_bad, ArithmeticFunction.vonMangoldt k * omega27GN N L k)
      ≤ Chebyshev.theta (omega27Z L) := hle1.trans hle2
    _ ≤ Real.log 4 * omega27Z L := Chebyshev.theta_le_log4_mul_x hZ_nn
    _ ≤ 2 * omega27Z L := mul_le_mul_of_nonneg_right hlog4 hZ_nn

end SiftedVaughanSection

/-! ## Section 2: Bonferroni Truncated Roughness Sieve (`Lemma 4.4`) & `S₀`, `S₁` (`Lemma 4.6`) -/

section BonferroniAndLemma46

/-- Elementary alternating binomial identity:
`∑_{j = 0}^R (-1)^j * C(m, j) = (-1)^R * C(m - 1, R)` for every `m ≥ 1` and `R : ℕ`. -/
private lemma alternating_choose_sum {m : ℕ} (hm : 1 ≤ m) (R : ℕ) :
    (∑ j ∈ Finset.range (R + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ)) =
      (-1 : ℝ) ^ R * (Nat.choose (m - 1) R : ℝ) := by
  induction R with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : (Nat.choose m (r + 1) : ℝ) = (Nat.choose (m - 1) r : ℝ) + (Nat.choose (m - 1) (r + 1) : ℝ) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, Nat.choose_succ_succ]
      push_cast; ring
    rw [hpascal]; ring

/-- **Aquila Lemma 4.4 (Bonferroni Truncated Roughness Sieve):**
for any `n ≥ 1`, squarefree `P ≥ 1`, and cutoff `R : ℕ`,
`|(if n.Coprime P then 1 else 0) - ∑_{r ∣ gcd n P, ω(r) ≤ R} μ(r)| ≤ #{r ∣ gcd n P : ω(r) = R + 1}`. -/
theorem bonferroni_rough_sieve {n P : ℕ} (hn : 1 ≤ n) (hP_sq : Squarefree P) (R : ℕ) :
    |(if Nat.Coprime n P then (1 : ℝ) else 0) -
      ∑ r ∈ (Nat.gcd n P).divisors.filter (fun r => r.primeFactors.card ≤ R),
        ((ArithmeticFunction.moebius r : ℤ) : ℝ)| ≤
      (((Nat.gcd n P).divisors.filter (fun r => r.primeFactors.card = R + 1)).card : ℝ) := by
  set g : ℕ := Nat.gcd n P
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left P (by omega)
  have hg_sq : Squarefree g := hP_sq.squarefree_of_dvd (Nat.gcd_dvd_right n P)
  set S : Finset ℕ := g.primeFactors
  -- Bijection between subsets `T ⊆ S` and `r ∈ g.divisors` via `T ↦ ∏ p ∈ T, p`.
  have hprod_mem : ∀ T ∈ S.powerset, (∏ p ∈ T, p) ∈ g.divisors ∧
      (∏ p ∈ T, p).primeFactors = T ∧
      ((ArithmeticFunction.moebius (∏ p ∈ T, p) : ℤ) : ℝ) = (-1 : ℝ) ^ T.card := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hT_pr : ∀ p ∈ T, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hTS hp)
    have hprod_dvd_S : (∏ p ∈ T, p) ∣ (∏ p ∈ S, p) := Finset.prod_dvd_prod_of_subset T S id hTS
    have hprod_dvd_g : (∏ p ∈ T, p) ∣ g := hprod_dvd_S.trans (Nat.prod_primeFactors_dvd g)
    have hpf : (∏ p ∈ T, p).primeFactors = T := by
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hq_dvd, _⟩
        rcases (Prime.dvd_finset_prod_iff hq.prime _).mp hq_dvd with ⟨p, hpT, hqp⟩
        rwa [(Nat.prime_dvd_prime_iff_eq hq (hT_pr p hpT)).mp hqp]
      · intro hqT
        exact ⟨hT_pr q hqT, Finset.dvd_prod_of_mem id hqT,
          Finset.prod_ne_zero_iff.mpr (fun p hp => (hT_pr p hp).ne_zero)⟩
    have hsqT : Squarefree (∏ p ∈ T, p) := hg_sq.squarefree_of_dvd hprod_dvd_g
    have hlenT : (∏ p ∈ T, p).primeFactorsList.length = T.card := by
      clear hprod_dvd_S hprod_dvd_g hpf hsqT hT hTS
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp]
        have hpr := hT_pr p (Finset.mem_insert_self _ _)
        have hne2 : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hT_pr q (Finset.mem_insert_of_mem hq)).ne_zero)
        rw [(Nat.perm_primeFactorsList_mul hpr.ne_zero hne2).length_eq, List.length_append,
            Nat.primeFactorsList_prime hpr, List.length_singleton, ih (fun q hq => hT_pr q (Finset.mem_insert_of_mem hq)), add_comm]
    have hmu : ((ArithmeticFunction.moebius (∏ p ∈ T, p) : ℤ) : ℝ) = (-1 : ℝ) ^ T.card := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsqT, ArithmeticFunction.cardFactors_apply, hlenT]
      push_cast; rfl
    exact ⟨Nat.mem_divisors.mpr ⟨hprod_dvd_g, Nat.ne_of_gt hg_pos⟩, hpf, hmu⟩
  have hbij_set : ∀ (P_card : ℕ → Prop) [DecidablePred P_card],
      (g.divisors.filter (fun r => P_card r.primeFactors.card)) =
        (S.powerset.filter (fun T => P_card T.card)).image (fun T => ∏ p ∈ T, p) := by
    intro P_card _
    ext r
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hrD, hPr⟩
      have hr_dvd : r ∣ g := (Nat.mem_divisors.mp hrD).1
      have hr_sq : Squarefree r := hg_sq.squarefree_of_dvd hr_dvd
      have hsub : r.primeFactors ⊆ S := Nat.primeFactors_mono hr_dvd (Nat.ne_of_gt hg_pos)
      refine ⟨r.primeFactors, ⟨hsub, hPr⟩, ?_⟩
      exact Nat.prod_primeFactors_of_squarefree hr_sq
    · rintro ⟨T, ⟨hTS, hPT⟩, rfl⟩
      have hm := hprod_mem T (Finset.mem_powerset.mpr hTS)
      exact ⟨hm.1, by rw [hm.2.1]; exact hPT⟩
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    dsimp only at heq
    have h1 := (hprod_mem T₁ hT₁).2.1
    have h2 := (hprod_mem T₂ hT₂).2.1
    rw [← h1, ← h2, heq]
  -- Evaluate both `∑_{r ∣ g, ω(r) ≤ R} μ(r)` and `#{r ∣ g : ω(r) = R + 1}` in terms of `m = S.card`.
  have hsum_eq : (∑ r ∈ g.divisors.filter (fun r => r.primeFactors.card ≤ R),
        ((ArithmeticFunction.moebius r : ℤ) : ℝ)) =
      ∑ j ∈ Finset.range (R + 1), (-1 : ℝ) ^ j * (Nat.choose S.card j : ℝ) := by
    have hset_le : g.divisors.filter (fun r => r.primeFactors.card ≤ R) =
        (S.powerset.filter (fun T => T.card ≤ R)).image (fun T => ∏ p ∈ T, p) := by
      convert hbij_set (· ≤ R)
    rw [hset_le, Finset.sum_image (fun T₁ h₁ T₂ h₂ h =>
      hinj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 h)]
    have h1 : (∑ T ∈ S.powerset.filter (fun T => T.card ≤ R),
          ((ArithmeticFunction.moebius (∏ p ∈ T, p) : ℤ) : ℝ)) =
        ∑ T ∈ S.powerset.filter (fun T => T.card ≤ R), (-1 : ℝ) ^ T.card :=
      Finset.sum_congr rfl (fun T hT => (hprod_mem T (Finset.mem_filter.mp hT).1).2.2)
    rw [h1]
    have hgroup : (∑ T ∈ S.powerset.filter (fun T => T.card ≤ R), (-1 : ℝ) ^ T.card) =
        ∑ j ∈ Finset.range (R + 1), ∑ T ∈ S.powersetCard j, (-1 : ℝ) ^ j := by
      have hunion : S.powerset.filter (fun T => T.card ≤ R) =
          (Finset.range (R + 1)).biUnion (fun j => S.powersetCard j) := by
        ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hTS, hle⟩; exact ⟨T.card, by omega, hTS, rfl⟩
        · rintro ⟨j, hj, hTS, hcard⟩; exact ⟨hTS, by omega⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range (R + 1) : Set ℕ) (fun j => S.powersetCard j) := by
        intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro T h₁ h₂
        exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
      rw [hunion, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun T hT => by
        rw [(Finset.mem_powersetCard.mp hT).2]))
    rw [hgroup]
    refine Finset.sum_congr rfl (fun j _ => by
      rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm])
  have hcard_eq : ((g.divisors.filter (fun r => r.primeFactors.card = R + 1)).card : ℝ) =
      (Nat.choose S.card (R + 1) : ℝ) := by
    have hset_eq : g.divisors.filter (fun r => r.primeFactors.card = R + 1) =
        (S.powerset.filter (fun T => T.card = R + 1)).image (fun T => ∏ p ∈ T, p) := by
      convert hbij_set (· = R + 1)
    rw [hset_eq, Finset.card_image_of_injOn (fun T₁ h₁ T₂ h₂ h =>
      hinj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 h)]
    have heq : S.powerset.filter (fun T => T.card = R + 1) = S.powersetCard (R + 1) := by
      ext T; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard]
  rw [hsum_eq, hcard_eq]
  by_cases hg1 : g = 1
  · have hcop : Nat.Coprime n P := hg1
    have hS0 : S.card = 0 := by simp [S, hg1]
    rw [if_pos hcop, hS0]
    have hsum1 : (∑ j ∈ Finset.range (R + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos R)) h0
    rw [hsum1, sub_self, abs_zero]; exact Nat.cast_nonneg _
  · have hncop : ¬ Nat.Coprime n P := hg1
    have hSpos : 1 ≤ S.card := by
      have hne : S.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      exact Finset.card_pos.mpr hne
    rw [if_neg hncop, zero_sub, abs_neg, alternating_choose_sum hSpos R, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hle : Nat.choose (S.card - 1) R ≤ Nat.choose S.card (R + 1) := by
      have hm1 : S.card = (S.card - 1) + 1 := by omega
      conv_rhs => rw [hm1, Nat.choose_succ_succ]
      omega
    exact_mod_cast hle

/-- Unconditional Mertens reciprocal-prime sum bound from `mertens_first_nat`:
for every `X ≥ 2`, `∑_{2 ≤ p ≤ ⌊X⌋, prime} 1 / p ≤ Real.log (Real.log X) + 12`. -/
lemma mertens_inv_prime_le {X : ℝ} (hX : 2 ≤ X) :
    (∑ p ∈ (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime, (p : ℝ)⁻¹) ≤
      Real.log (Real.log X) + 12 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; have := Real.exp_one_lt_d9; nlinarith
      nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hlogX_pos : 0 < Real.log X := by linarith
  by_cases hX4 : X < 4
  · have hfl_le : Nat.floor X ≤ 3 := Nat.le_of_lt_succ ((Nat.floor_lt (by linarith)).mpr (by norm_num; linarith))
    have hsum_le : (∑ p ∈ (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime, (p : ℝ)⁻¹) ≤ 2 := by
      calc (∑ p ∈ (Finset.Icc 2 (Nat.floor X)).filter Nat.Prime, (p : ℝ)⁻¹)
          ≤ ∑ _p ∈ Finset.Icc 2 3, (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
              have hI := (Finset.mem_filter.mp hp).1
              exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans hfl_le⟩)
              (fun _ _ _ => by norm_num) |>.trans'
              (Finset.sum_le_sum (fun p hp => inv_le_one_of_one_le₀ (by
                exact_mod_cast (show 1 ≤ p by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega))))
        _ = 2 := by norm_num
    have hll_ge : -1 ≤ Real.log (Real.log X) := by
      have h1 : Real.exp (-1 : ℝ) ≤ (1 : ℝ) / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
      have := Real.log_le_log (Real.exp_pos _) (h1.trans (hlog2_ge.trans hlogX_ge))
      rwa [Real.log_exp] at this
    linarith
  · push Not at hX4
    -- Split at `2` and `3..⌊X⌋` using `abel_sum_Ioc_real` on `f(n) = 1_{prime n} * (log n / n)` and `g(n) = 1 / log n`!
    set N : ℕ := Nat.floor X
    have hN4 : 4 ≤ N := Nat.le_floor (by exact_mod_cast hX4)
    let f : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) / (n : ℝ) else 0
    let F : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, f n
    have hF_bd : ∀ k : ℕ, 1 ≤ k → |F k - Real.log (k : ℝ)| ≤ 5 := by
      intro k hk
      have hFeq : F k = ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
        unfold F f; rw [Finset.sum_filter]
      rw [hFeq]; exact mertens_first_nat k hk
    have hsplit : (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (p : ℝ)⁻¹) =
        (1 : ℝ) / 2 + ∑ n ∈ Finset.Ioc 2 N, f n * (Real.log (n : ℝ))⁻¹ := by
      have h1 : (Finset.Icc 2 N).filter Nat.Prime = insert 2 ((Finset.Ioc 2 N).filter Nat.Prime) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h2, hN⟩, hpr⟩
          by_cases hp2 : p = 2
          · exact Or.inl hp2
          · exact Or.inr ⟨⟨by omega, hN⟩, hpr⟩
        · rintro (rfl | ⟨⟨h2, hN⟩, hpr⟩)
          · exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
          · exact ⟨⟨by omega, hN⟩, hpr⟩
      rw [h1, Finset.sum_insert (by simp)]
      congr 1
      · norm_num
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        dsimp only [f]
        split_ifs with hpr
        · have hlogn : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hpr.one_lt))
          field_simp [hlogn]
        · simp
    rw [hsplit, abel_sum_Ioc_real f (fun n => (Real.log (n : ℝ))⁻¹) (by omega)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hlogN_le_X : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log X) :=
      Real.log_le_log hlogN_pos (Real.log_le_log hN_pos (Nat.floor_le (by linarith)))
    have hneg_ll2 : -Real.log (Real.log 2) ≤ 1 := by
      have h1 : Real.exp (-1 : ℝ) ≤ (1 : ℝ) / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
      have := Real.log_le_log (Real.exp_pos _) (h1.trans hlog2_ge)
      rw [Real.log_exp] at this; linarith
    have h5log2 : 5 / Real.log 2 ≤ 10 := by
      rw [div_le_iff₀ hlog2_pos]; linarith
    have hcancel_exact :
        F N * (Real.log (N : ℝ))⁻¹ + 5 * ((Real.log 2)⁻¹ - (Real.log (N : ℝ))⁻¹) ≤ 1 + 5 / Real.log 2 := by
      have hFN : F N ≤ Real.log (N : ℝ) + 5 := by linarith [(abs_le.mp (hF_bd N (by omega))).2]
      have h1 : F N * (Real.log (N : ℝ))⁻¹ ≤ 1 + 5 * (Real.log (N : ℝ))⁻¹ := by
        calc F N * (Real.log (N : ℝ))⁻¹ ≤ (Real.log (N : ℝ) + 5) * (Real.log (N : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hFN (by positivity)
          _ = 1 + 5 * (Real.log (N : ℝ))⁻¹ := by field_simp [ne_of_gt hlogN_pos]
      have h5div : 5 * (Real.log 2)⁻¹ = 5 / Real.log 2 := by ring
      linarith
    have hF2_val : F 2 * (Real.log ((2 : ℕ) : ℝ))⁻¹ = (1 : ℝ) / 2 := by
      have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
      have hF2 : F 2 = Real.log 2 / 2 := by
        unfold F; rw [hIcc2, Finset.sum_pair (by decide)]
        dsimp only [f]; norm_num [Nat.prime_two]
      rw [hF2, Nat.cast_ofNat]; field_simp [ne_of_gt hlog2_pos]
    have habel_exact :
        (∑ n ∈ Finset.Ico 2 N, F n * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)) ≤
        Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2) + 5 * ((Real.log 2)⁻¹ - (Real.log (N : ℝ))⁻¹) := by
      have hmono : ∀ n ∈ Finset.Ico 2 N, 0 ≤ (Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
        have ha : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show n ≤ n + 1 by omega))
        linarith [(inv_le_inv₀ (lt_of_lt_of_le ha hle) ha).mpr hle]
      have h1 : (∑ n ∈ Finset.Ico 2 N, F n * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)) ≤
          (∑ n ∈ Finset.Ico 2 N, (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) +
          5 * ∑ n ∈ Finset.Ico 2 N, ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
        have hFn : F n ≤ Real.log (n : ℝ) + 5 := by linarith [(abs_le.mp (hF_bd n (by omega))).2]
        have ha : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        have hb : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
        have hlog_step : Real.log (n : ℝ) * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) ≤
            Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
          have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
          rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb)] at h
          have heq : Real.log (n : ℝ) * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) =
              1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by field_simp [ne_of_gt ha, ne_of_gt hb]
          linarith
        linarith [mul_le_mul_of_nonneg_right hFn (hmono n hn)]
      have htele : ∀ (g : ℕ → ℝ) (k : ℕ), 2 ≤ k →
          (∑ n ∈ Finset.Ico 2 k, (g (n + 1) - g n)) = g k - g 2 := by
        intro g k hk
        induction k, hk using Nat.le_induction with
        | base => simp
        | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring
      have htele1 := htele (fun n => Real.log (Real.log (n : ℝ))) N (by omega)
      have htele2 : (∑ n ∈ Finset.Ico 2 N, ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)) =
          (Real.log 2)⁻¹ - (Real.log (N : ℝ))⁻¹ := by
        have h := htele (fun n => -(Real.log (n : ℝ))⁻¹) N (by omega)
        have hrew : (∑ n ∈ Finset.Ico 2 N, (-(Real.log ((n + 1 : ℕ) : ℝ))⁻¹ - -(Real.log (n : ℝ))⁻¹)) =
            ∑ n ∈ Finset.Ico 2 N, ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        rw [← hrew, h]; simp only [Nat.cast_ofNat]; ring
      rw [htele1, htele2] at h1; simp only [Nat.cast_ofNat] at h1; exact h1
    change (1 : ℝ) / 2 + (F N * (Real.log (N : ℝ))⁻¹ - F 2 * (Real.log ((2 : ℕ) : ℝ))⁻¹ +
        ∑ n ∈ Finset.Ico 2 N, F n * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)) ≤ _
    linarith

/-- Unconditional Mertens bound on `∑_{3 ≤ p ≤ ⌊X⌋, prime} (p - 1)⁻¹ ≤ Real.log (Real.log X) + 13`. -/
lemma mertens_inv_prime_sub_one_le {X : ℝ} (hX : 2 ≤ X) :
    (∑ p ∈ (Finset.Icc 3 (Nat.floor X)).filter Nat.Prime, ((p : ℝ) - 1)⁻¹) ≤
      Real.log (Real.log X) + 13 := by
  have hdiff : ∀ p ∈ (Finset.Icc 3 (Nat.floor X)).filter Nat.Prime,
      ((p : ℝ) - 1)⁻¹ = (p : ℝ)⁻¹ + (((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹) := by
    intro p hp
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub]; ring
  rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib]
  have h1 : (∑ p ∈ (Finset.Icc 3 (Nat.floor X)).filter Nat.Prime, (p : ℝ)⁻¹) ≤
      Real.log (Real.log X) + 12 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)).trans
      (mertens_inv_prime_le hX)
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩, hpr⟩
  have h2 : (∑ p ∈ (Finset.Icc 3 (Nat.floor X)).filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹)) ≤ 1 := by
    have hsub : (Finset.Icc 3 (Nat.floor X)).filter Nat.Prime ⊆ Finset.Icc 2 (Nat.floor X) := by
      intro p hp; rcases Finset.mem_filter.mp hp with ⟨hI, _⟩
      exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩
    have hnn : ∀ n ∈ Finset.Icc 2 (Nat.floor X), 0 ≤ ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - 1 ≤ n by omega)
      linarith [(inv_le_inv₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))).mpr hle]
    have htele : ∀ K : ℕ, 2 ≤ K →
        (∑ n ∈ Finset.Icc 2 K, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹)) = 1 - (K : ℝ)⁻¹ := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        simp only [Nat.add_sub_cancel]; ring
    by_cases hN2 : 2 ≤ Nat.floor X
    · calc (∑ p ∈ (Finset.Icc 3 (Nat.floor X)).filter Nat.Prime, (((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹))
          ≤ ∑ n ∈ Finset.Icc 2 (Nat.floor X), (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hnn n hn)
        _ = 1 - (Nat.floor X : ℝ)⁻¹ := htele _ hN2
        _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (Nat.floor X : ℝ)⁻¹ by positivity]
    · have : Nat.floor X < 3 := by omega
      have hemp : (Finset.Icc 3 (Nat.floor X)).filter Nat.Prime = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p hp; simp only [Finset.mem_Icc] at hp; omega
      rw [hemp, Finset.sum_empty]; norm_num
  linarith

/-- Rough totient Möbius sums `S₀` and `S₁` (`Aquila2026` Lemma 4.6, line 3005). -/
def typeIS0 (N U : ℕ) (Z : ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 U).filter (fun d => IsZRough Z d ∧ Nat.Coprime d N),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d.totient : ℝ)

def typeIS1 (N U : ℕ) (Z : ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 U).filter (fun d => IsZRough Z d ∧ Nat.Coprime d N),
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ) / (d.totient : ℝ)

/-- Multiplicative function `g = f * 1` of Aquila Lemma 4.6:
`g(e) = ∏_{p ∣ e} (if p ≤ Z ∨ p ∣ N then 1 else -(p - 1)⁻¹)` for `e ≥ 1`, `g(0) = 0`. -/
private def gFun (N : ℕ) (Z : ℝ) (e : ℕ) : ℝ :=
  if e = 0 then 0 else
    ∏ p ∈ e.primeFactors, if (p : ℝ) ≤ Z ∨ p ∣ N then (1 : ℝ) else -((p : ℝ) - 1)⁻¹

/-- Multiplicative function `f(d) = 1_{R_Z(d) ∧ (d, N)=1} * μ(d) * d / φ(d)` of Aquila Lemma 4.6. -/
private def fFun (N : ℕ) (Z : ℝ) (d : ℕ) : ℝ :=
  if d ≠ 0 ∧ IsZRough Z d ∧ Nat.Coprime d N then
    ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (d : ℝ) / (d.totient : ℝ)
  else 0

private lemma gFun_one (N : ℕ) (Z : ℝ) : gFun N Z 1 = 1 := by
  unfold gFun; simp

private lemma gFun_mul_coprime {N : ℕ} {Z : ℝ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    gFun N Z (a * b) = gFun N Z a * gFun N Z b := by
  unfold gFun
  rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, Nat.primeFactors_mul ha hb]
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]; intro p hpa hpb
    have hpr := Nat.prime_of_mem_primeFactors hpa
    have hd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
    rw [hcop.gcd_eq_one] at hd; exact hpr.ne_one (Nat.dvd_one.mp hd)
  exact Finset.prod_union hdisj

private lemma gFun_prime_pow {N : ℕ} {Z : ℝ} {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    gFun N Z (p ^ k) = if (p : ℝ) ≤ Z ∨ p ∣ N then (1 : ℝ) else -((p : ℝ) - 1)⁻¹ := by
  unfold gFun
  rw [if_neg (pow_ne_zero k hp.ne_zero), Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]

/-- Exact Möbius inversion `f = g * μ` (`∑_{t ∣ d} g(d / t) μ(t) = f(d)`) for all `d ≥ 1`. -/
private lemma gFun_conv_moebius_eq_fFun (N : ℕ) (Z : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    (∑ t ∈ d.divisors, gFun N Z (d / t) * ((ArithmeticFunction.moebius t : ℤ) : ℝ)) = fFun N Z d := by
  -- Use `Nat.recOnPosPrimePosCoprime` to prove by multiplicativity!
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    simp [gFun_one, fFun, isZRough_one]
  | prime_pow p k hp hk =>
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    -- Only `j = 0` (`μ(1) = 1`) and `j = 1` (`μ(p) = -1`) survive!
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simp only [Function.Embedding.coeFn_mk, pow_zero, Nat.div_one, pow_one,
        ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
        Int.cast_one, Int.cast_neg, mul_one, mul_neg]
      have hdiv1 : p ^ k / p = p ^ (k - 1) := by
        have : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        rw [this, Nat.mul_div_cancel _ hp.pos]
      rw [hdiv1]
      by_cases hk1 : k = 1
      · subst hk1
        have hgp : gFun N Z p = if (p : ℝ) ≤ Z ∨ p ∣ N then (1 : ℝ) else -((p : ℝ) - 1)⁻¹ := by
          simpa using gFun_prime_pow (N := N) (Z := Z) hp (le_refl 1)
        simp only [Nat.sub_self, pow_zero, pow_one, gFun_one]
        rw [hgp]
        unfold fFun
        by_cases hcond : (p : ℝ) ≤ Z ∨ p ∣ N
        · rw [if_pos hcond, add_neg_cancel]
          have hnot : ¬ (p ≠ 0 ∧ IsZRough Z p ∧ Nat.Coprime p N) := by
            rintro ⟨_, hR, hcop⟩
            rcases hcond with hle | hdvd
            · linarith [hR p hp dvd_rfl]
            · exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd))
          rw [if_neg hnot]
        · rw [if_neg hcond]; push Not at hcond
          have hyes : p ≠ 0 ∧ IsZRough Z p ∧ Nat.Coprime p N :=
            ⟨hp.ne_zero, fun q hq hqp => by rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp]; exact hcond.1,
             hp.coprime_iff_not_dvd.mpr hcond.2⟩
          rw [if_pos hyes, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp]
          have hp1 : (p : ℝ) - 1 ≠ 0 := by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
            linarith
          rw [Nat.cast_sub hp.one_le, Nat.cast_one]; push_cast; field_simp [hp1]; ring
      · have hk2 : 2 ≤ k := by omega
        rw [gFun_prime_pow hp (by omega), gFun_prime_pow hp (by omega), add_neg_cancel]
        unfold fFun
        split_ifs with hcond
        · have hnsq : ¬ Squarefree (p ^ k) := fun hsq => by
            have hd2 : p * p ∣ p ^ k := by
              rw [← sq]; exact Nat.pow_dvd_pow p hk2
            exact hp.not_isUnit (hsq p hd2)
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
        · rfl
    · intro j hj hnot
      have hj2 : 2 ≤ j := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; omega
      have hnsq : ¬ Squarefree (p ^ j) := fun hsq =>
        hp.not_isUnit (hsq p (by rw [← sq]; exact Nat.pow_dvd_pow p hj2))
      simp only [Function.Embedding.coeFn_mk]
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  | coprime a b ha hb hcop iha ihb =>
    -- Both sides are multiplicative on coprime pairs `(a, b)`!
    have hLHS : (∑ t ∈ (a * b).divisors, gFun N Z (a * b / t) * ((ArithmeticFunction.moebius t : ℤ) : ℝ)) =
        (∑ t₁ ∈ a.divisors, gFun N Z (a / t₁) * ((ArithmeticFunction.moebius t₁ : ℤ) : ℝ)) *
        (∑ t₂ ∈ b.divisors, gFun N Z (b / t₂) * ((ArithmeticFunction.moebius t₂ : ℤ) : ℝ)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine (Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
      · rintro ⟨t₁, t₂⟩ h
        rcases Finset.mem_product.mp h with ⟨ht₁, ht₂⟩
        exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp ht₁).1 (Nat.mem_divisors.mp ht₂).1,
          mul_ne_zero (by omega) (by omega)⟩
      · rintro ⟨t₁, t₂⟩ h₁ ⟨s₁, s₂⟩ h₂ heq
        dsimp only at heq
        rcases Finset.mem_product.mp h₁ with ⟨ht₁, ht₂⟩
        rcases Finset.mem_product.mp h₂ with ⟨hs₁, hs₂⟩
        have htd₁ : t₁ ∣ s₁ * s₂ := heq ▸ dvd_mul_right t₁ t₂
        have hsd₁ : s₁ ∣ t₁ * t₂ := heq.symm ▸ dvd_mul_right s₁ s₂
        have h1 : t₁ = s₁ := Nat.dvd_antisymm
          ((hcop.coprime_dvd_left (Nat.mem_divisors.mp ht₁).1 |>.coprime_dvd_right (Nat.mem_divisors.mp hs₂).1).dvd_of_dvd_mul_right htd₁)
          ((hcop.coprime_dvd_left (Nat.mem_divisors.mp hs₁).1 |>.coprime_dvd_right (Nat.mem_divisors.mp ht₂).1).dvd_of_dvd_mul_right hsd₁)
        have h2 : t₂ = s₂ := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ht₁).1 (by omega)) (by rw [← h1] at heq; exact heq)
        exact Prod.ext h1 h2
      · intro t ht
        have htd : t ∣ a * b := (Nat.mem_divisors.mp ht).1
        refine ⟨(Nat.gcd t a, Nat.gcd t b), Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right t a, by omega⟩,
           Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right t b, by omega⟩⟩, ?_⟩
        exact (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr htd
      · rintro ⟨t₁, t₂⟩ h
        rcases Finset.mem_product.mp h with ⟨ht₁, ht₂⟩
        have hd₁ := (Nat.mem_divisors.mp ht₁).1
        have hd₂ := (Nat.mem_divisors.mp ht₂).1
        have hcop_t : Nat.Coprime t₁ t₂ := (hcop.coprime_dvd_left hd₁).coprime_dvd_right hd₂
        have hq₁_ne : a / t₁ ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hd₁) (Nat.pos_of_dvd_of_pos hd₁ (by omega)))
        have hq₂_ne : b / t₂ ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hd₂) (Nat.pos_of_dvd_of_pos hd₂ (by omega)))
        have hdiv_eq : a * b / (t₁ * t₂) = (a / t₁) * (b / t₂) := by
          have h1 : (a / t₁) * (b / t₂) * (t₁ * t₂) = a * b := by
            calc (a / t₁) * (b / t₂) * (t₁ * t₂) = ((a / t₁) * t₁) * ((b / t₂) * t₂) := by ring
              _ = a * b := by rw [Nat.div_mul_cancel hd₁, Nat.div_mul_cancel hd₂]
          rw [← h1, Nat.mul_div_cancel _ (mul_pos (Nat.pos_of_dvd_of_pos hd₁ (by omega)) (Nat.pos_of_dvd_of_pos hd₂ (by omega)))]
        have hcop_q : Nat.Coprime (a / t₁) (b / t₂) :=
          (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁)).coprime_dvd_right (Nat.div_dvd_of_dvd hd₂)
        have hmu_mul : ((ArithmeticFunction.moebius (t₁ * t₂) : ℤ) : ℝ) =
            ((ArithmeticFunction.moebius t₁ : ℤ) : ℝ) * ((ArithmeticFunction.moebius t₂ : ℤ) : ℝ) := by
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_t]; push_cast; rfl
        rw [hdiv_eq, gFun_mul_coprime hq₁_ne hq₂_ne hcop_q, hmu_mul]; ring
    rw [hLHS, iha (by omega), ihb (by omega)]
    unfold fFun
    have hcop_iff : Nat.Coprime (a * b) N ↔ Nat.Coprime a N ∧ Nat.Coprime b N := Nat.coprime_mul_iff_left
    by_cases hcond : a * b ≠ 0 ∧ IsZRough Z (a * b) ∧ Nat.Coprime (a * b) N
    · have ha_c : a ≠ 0 ∧ IsZRough Z a ∧ Nat.Coprime a N :=
        ⟨by omega, (isZRough_mul_iff.mp hcond.2.1).1, (hcop_iff.mp hcond.2.2).1⟩
      have hb_c : b ≠ 0 ∧ IsZRough Z b ∧ Nat.Coprime b N :=
        ⟨by omega, (isZRough_mul_iff.mp hcond.2.1).2, (hcop_iff.mp hcond.2.2).2⟩
      rw [if_pos ha_c, if_pos hb_c, if_pos hcond,
          ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Nat.totient_mul hcop]
      push_cast; ring
    · rw [if_neg hcond]
      by_cases ha_c : a ≠ 0 ∧ IsZRough Z a ∧ Nat.Coprime a N
      · have hnb : ¬ (b ≠ 0 ∧ IsZRough Z b ∧ Nat.Coprime b N) := fun hb_c =>
          hcond ⟨mul_ne_zero ha_c.1 hb_c.1, isZRough_mul_iff.mpr ⟨ha_c.2.1, hb_c.2.1⟩,
            hcop_iff.mpr ⟨ha_c.2.2, hb_c.2.2⟩⟩
        rw [if_neg hnb, mul_zero]
      · rw [if_neg ha_c, zero_mul]

/-- Exact convolution identities for `S₀` and `S₁` in terms of `gFun`, `m0Sum`, and `m1Sum`:
`S₀ = ∑_{e ≤ U} (g(e)/e) * m₀(U/e)` and `S₁ = ∑_{e ≤ U} (g(e)/e) * (log e * m₀(U/e) + m₁(U/e))`. -/
private lemma typeIS0_typeIS1_convolution (N U : ℕ) (Z : ℝ) :
    typeIS0 N U Z = ∑ e ∈ Finset.Icc 1 U, (gFun N Z e / (e : ℝ)) * m0Sum ((U : ℝ) / (e : ℝ)) ∧
    typeIS1 N U Z = ∑ e ∈ Finset.Icc 1 U,
      (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + m1Sum ((U : ℝ) / (e : ℝ))) := by
  have hfl : ∀ e ∈ Finset.Icc 1 U, Nat.floor ((U : ℝ) / (e : ℝ)) = U / e := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    exact Nat.floor_div_eq_div (K := ℝ) U e
  -- General identity for `∑_{d ≤ U} (fFun d / d) * W(d)` where `f = g * μ`!
  have hgen : ∀ W : ℕ → ℝ,
      (∑ d ∈ Finset.Icc 1 U, (fFun N Z d / (d : ℝ)) * W d) =
      ∑ e ∈ Finset.Icc 1 U, ∑ t ∈ Finset.Icc 1 (U / e),
        (gFun N Z e / (e : ℝ)) * (((ArithmeticFunction.moebius t : ℤ) : ℝ) / (t : ℝ)) * W (e * t) := by
    intro W
    have h1 : (∑ d ∈ Finset.Icc 1 U, (fFun N Z d / (d : ℝ)) * W d) =
        ∑ d ∈ Finset.Icc 1 U, ∑ t ∈ d.divisors,
          (gFun N Z (d / t) * ((ArithmeticFunction.moebius t : ℤ) : ℝ) / (d : ℝ)) * W d := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [← gFun_conv_moebius_eq_fFun N Z (Finset.mem_Icc.mp hd).1, Finset.sum_div, Finset.sum_mul]
    rw [h1, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨d, t⟩ _ => ⟨d / t, t⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, t⟩ h
      rcases Finset.mem_sigma.mp h with ⟨hd, ht⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdU : d ≤ U := (Finset.mem_Icc.mp hd).2
      have htd : t ∣ d := (Nat.mem_divisors.mp ht).1
      have ht1 : 1 ≤ t := Nat.pos_of_dvd_of_pos htd (by omega)
      have he1 : 1 ≤ d / t := Nat.div_pos (Nat.le_of_dvd (by omega) htd) (by omega)
      have heU : d / t ≤ U := (Nat.div_le_self d t).trans hdU
      have ht_le : t ≤ U / (d / t) := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, Nat.div_mul_cancel htd]; exact hdU)
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨he1, heU⟩, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩⟩
    · rintro ⟨d₁, t₁⟩ h₁ ⟨d₂, t₂⟩ h₂ heq
      have he : d₁ / t₁ = d₂ / t₂ := congrArg Sigma.fst heq
      have ht : t₁ = t₂ := by simpa only [Sigma.mk.inj_iff, he, heq_eq_eq, true_and] using heq
      have h1' : t₁ ∣ d₁ := (Nat.mem_divisors.mp (Finset.mem_sigma.mp h₁).2).1
      have h2' : t₂ ∣ d₂ := (Nat.mem_divisors.mp (Finset.mem_sigma.mp h₂).2).1
      have hd : d₁ = d₂ := by rw [← Nat.div_mul_cancel h1', ← Nat.div_mul_cancel h2', he, ht]
      exact Sigma.ext hd (heq_of_eq ht)
    · rintro ⟨e, t⟩ h
      rcases Finset.mem_sigma.mp h with ⟨he, ht⟩
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have het_le : e * t ≤ U := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < e)).mp (Finset.mem_Icc.mp ht).2; linarith [mul_comm e t]
      refine ⟨⟨e * t, t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, het_le⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left t e, by nlinarith⟩⟩, ?_⟩
      ext
      · exact Nat.mul_div_cancel e (by omega)
      · rfl
    · rintro ⟨d, t⟩ h
      have htd : t ∣ d := (Nat.mem_divisors.mp (Finset.mem_sigma.mp h).2).1
      have hd_eq : (d / t) * t = d := Nat.div_mul_cancel htd
      dsimp only
      rw [hd_eq]
      have hcast : (d : ℝ) = ((d / t : ℕ) : ℝ) * (t : ℝ) := by exact_mod_cast hd_eq.symm
      rw [hcast]; ring
  have hS0_eq : typeIS0 N U Z = ∑ d ∈ Finset.Icc 1 U, (fFun N Z d / (d : ℝ)) * 1 := by
    unfold typeIS0
    symm
    rw [← Finset.sum_subset (Finset.filter_subset (fun d : ℕ => IsZRough Z d ∧ Nat.Coprime d N) _)]
    · refine Finset.sum_congr rfl (fun d hd => ?_)
      rcases Finset.mem_filter.mp hd with ⟨hI, hR, hcop⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hI).1
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      unfold fFun; rw [if_pos ⟨by omega, hR, hcop⟩]; field_simp [hd_ne]
    · intro d hd hnot
      unfold fFun
      have hnc : ¬ (d ≠ 0 ∧ IsZRough Z d ∧ Nat.Coprime d N) := fun ⟨_, hR, hc⟩ =>
        hnot (Finset.mem_filter.mpr ⟨hd, hR, hc⟩)
      rw [if_neg hnc]; simp
  have hS1_eq : typeIS1 N U Z = ∑ d ∈ Finset.Icc 1 U, (fFun N Z d / (d : ℝ)) * Real.log (d : ℝ) := by
    unfold typeIS1
    symm
    rw [← Finset.sum_subset (Finset.filter_subset (fun d : ℕ => IsZRough Z d ∧ Nat.Coprime d N) _)]
    · refine Finset.sum_congr rfl (fun d hd => ?_)
      rcases Finset.mem_filter.mp hd with ⟨hI, hR, hcop⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hI).1
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      unfold fFun; rw [if_pos ⟨by omega, hR, hcop⟩]; field_simp [hd_ne]
    · intro d hd hnot
      unfold fFun
      have hnc : ¬ (d ≠ 0 ∧ IsZRough Z d ∧ Nat.Coprime d N) := fun ⟨_, hR, hc⟩ =>
        hnot (Finset.mem_filter.mpr ⟨hd, hR, hc⟩)
      rw [if_neg hnc]; simp
  refine ⟨?_, ?_⟩
  · rw [hS0_eq, hgen (fun _ => 1)]
    refine Finset.sum_congr rfl (fun e he => ?_)
    unfold m0Sum; rw [hfl e he, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => by ring)
  · rw [hS1_eq, hgen (fun d => Real.log (d : ℝ))]
    refine Finset.sum_congr rfl (fun e he => ?_)
    unfold m0Sum m1Sum
    rw [hfl e he, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have he_ne : (e : ℝ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by have := (Finset.mem_Icc.mp he).1; omega)
    have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by have := (Finset.mem_Icc.mp ht).1; omega)
    rw [Nat.cast_mul, Real.log_mul he_ne ht_ne]; ring

private lemma sum_Icc_one_eq_mul_range (x : ℝ) (M : ℕ) :
    (∑ j ∈ Finset.Icc 1 M, x ^ j) = x * ∑ k ∈ Finset.range M, x ^ k := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, mul_add, pow_succ']

/-- Finite prime-factorization Euler product identity:
for any multiplicative `h : ℕ → ℝ` with `h 1 = 1` and `h (p^k) = c p * r p ^ k` for `k ≥ 1`,
and any finite set `S` of primes and exponent cap `M`:
`∏_{p ∈ S} (1 + c p * ∑_{j=1}^M r p ^ j) = ∑_{e ∈ S_box(S, M)} h(e)`. -/
private lemma finite_euler_product_eq_sum (S : Finset ℕ) (M : ℕ) (c r : ℕ → ℝ) :
    (∏ p ∈ S, (1 + c p * ∑ j ∈ Finset.Icc 1 M, r p ^ j)) =
      ∑ f ∈ Fintype.piFinset (fun _ : S => Finset.range (M + 1)),
        ∏ p : S, if f p = 0 then (1 : ℝ) else c p.1 * r p.1 ^ (f p) := by
  have h1 : (∏ p : S, (1 + c p.1 * ∑ j ∈ Finset.Icc 1 M, r p.1 ^ j)) =
      ∏ p ∈ S, (1 + c p * ∑ j ∈ Finset.Icc 1 M, r p ^ j) :=
    Finset.prod_coe_sort S (fun p => 1 + c p * ∑ j ∈ Finset.Icc 1 M, r p ^ j)
  rw [← h1]
  have hfactor : ∀ p : S,
      (1 + c p.1 * ∑ j ∈ Finset.Icc 1 M, r p.1 ^ j) =
      ∑ j ∈ Finset.range (M + 1), if j = 0 then (1 : ℝ) else c p.1 * r p.1 ^ j := by
    intro p
    rw [Finset.sum_range_succ', if_pos rfl, add_comm]
    congr 1
    rw [sum_Icc_one_eq_mul_range, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [if_neg (Nat.succ_ne_zero k), pow_succ']; ring
  simp_rw [hfactor]
  exact Finset.prod_univ_sum (t := fun _ : S => Finset.range (M + 1))
    (f := fun (p : S) (j : ℕ) => if j = 0 then (1 : ℝ) else c p.1 * r p.1 ^ j)

/-- Pointwise Euler-factor bound used in `rankin_gFun_finite_bound`. -/
private lemma rankin_euler_factor_le {N p M : ℕ} {Z σ : ℝ} (hp : Nat.Prime p)
    (hZ : 10 ≤ Z) (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1 / Real.log Z) (hσ_half : σ ≤ 1 / 4) :
    1 + (if (p : ℝ) ≤ Z ∨ p ∣ N then (1 : ℝ) else ((p : ℝ) - 1)⁻¹) *
        (∑ j ∈ Finset.Icc 1 M, (((p : ℝ) ^ (1 - σ))⁻¹) ^ j) ≤
      Real.exp (if p ≤ 8 then (2 : ℝ)
        else if (p : ℝ) ≤ Z then 6 / (p : ℝ)
        else if p ∣ N then 4 * Z ^ (-(1 : ℝ) / 2)
        else 8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ))) := by
  have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1s_gt1 : (1 : ℝ) < (p : ℝ) ^ (1 - σ) := Real.one_lt_rpow (by linarith) (by linarith)
  set rp : ℝ := ((p : ℝ) ^ (1 - σ))⁻¹
  have hr_lt1 : rp < 1 := inv_lt_one_of_one_lt₀ hp1s_gt1
  have hr_nn : 0 ≤ rp := by positivity
  have hsum_geom : (∑ j ∈ Finset.Icc 1 M, rp ^ j) ≤ ((p : ℝ) ^ (1 - σ) - 1)⁻¹ := by
    rw [sum_Icc_one_eq_mul_range, geom_sum_eq (ne_of_lt hr_lt1)]
    have hnum : 1 - rp ^ M ≤ 1 := by linarith [pow_nonneg hr_nn M]
    have hrew : (rp ^ M - 1) / (rp - 1) = (1 - rp ^ M) / (1 - rp) := by
      have h1' : rp - 1 = -(1 - rp) := by ring
      have h2' : rp ^ M - 1 = -(1 - rp ^ M) := by ring
      rw [h1', h2', neg_div_neg_eq]
    rw [hrew]
    calc rp * ((1 - rp ^ M) / (1 - rp))
        ≤ rp * (1 / (1 - rp)) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (by linarith)) hr_nn
      _ = ((p : ℝ) ^ (1 - σ) - 1)⁻¹ := by
          dsimp only [rp]; field_simp [(by linarith : (p : ℝ) ^ (1 - σ) ≠ 0), (by linarith : (p : ℝ) ^ (1 - σ) - 1 ≠ 0)]
  set cp : ℝ := if (p : ℝ) ≤ Z ∨ p ∣ N then (1 : ℝ) else ((p : ℝ) - 1)⁻¹
  have hc_nn : 0 ≤ cp := by
    dsimp only [cp]; split_ifs
    · norm_num
    · exact inv_nonneg.mpr (by linarith)
  have hstep : 1 + cp * ∑ j ∈ Finset.Icc 1 M, rp ^ j ≤ Real.exp (cp * ((p : ℝ) ^ (1 - σ) - 1)⁻¹) :=
    (by linarith [mul_le_mul_of_nonneg_left hsum_geom hc_nn] :
      1 + cp * ∑ j ∈ Finset.Icc 1 M, rp ^ j ≤ cp * ((p : ℝ) ^ (1 - σ) - 1)⁻¹ + 1).trans
      (Real.add_one_le_exp _)
  refine hstep.trans (Real.exp_le_exp.mpr ?_)
  by_cases hp8 : p ≤ 8
  · rw [if_pos hp8]
    have hpZ : (p : ℝ) ≤ Z := by
      have hp8r : (p : ℝ) ≤ 8 := by exact_mod_cast hp8
      linarith
    dsimp only [cp]; rw [if_pos (Or.inl hpZ), one_mul]
    have h234 : (3 : ℝ) / 2 ≤ (p : ℝ) ^ (1 - σ) := by
      have h1 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (p : ℝ) ^ (1 - σ) :=
        (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      have hpow4 : ((3 : ℝ) / 2) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
      have hle := le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4
      linarith
    have hinv := (inv_le_inv₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by linarith : (1 : ℝ) / 2 ≤ (p : ℝ) ^ (1 - σ) - 1)
    norm_num at hinv; exact hinv
  · rw [if_neg hp8]
    have hp9 : (9 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 9 ≤ p by omega)
    by_cases hpZ : (p : ℝ) ≤ Z
    · rw [if_pos hpZ]; dsimp only [cp]; rw [if_pos (Or.inl hpZ), one_mul]
      have hps_le : (p : ℝ) ^ σ ≤ 3 := by
        rw [Real.rpow_def_of_pos hp_pos]
        have hlog_le : Real.log (p : ℝ) ≤ Real.log Z := Real.log_le_log hp_pos hpZ
        have hmul : Real.log (p : ℝ) * σ ≤ 1 := by
          calc Real.log (p : ℝ) * σ ≤ Real.log Z * (1 / Real.log Z) :=
                mul_le_mul hlog_le hσ_le (le_of_lt hσ_pos) (le_of_lt hlogZ_pos)
            _ = 1 := by field_simp [ne_of_gt hlogZ_pos]
        exact (Real.exp_le_exp.mpr hmul).trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
      have hp1s_ge : (p : ℝ) / 3 ≤ (p : ℝ) ^ (1 - σ) := by
        have hmul : (p : ℝ) ^ (1 - σ) * (p : ℝ) ^ σ = (p : ℝ) := by
          rw [← Real.rpow_add hp_pos]; simp
        rw [div_le_iff₀ (by norm_num)]
        have := mul_le_mul_of_nonneg_left hps_le (Real.rpow_nonneg (le_of_lt hp_pos) (1 - σ))
        linarith
      have hden_ge : (p : ℝ) / 6 ≤ (p : ℝ) ^ (1 - σ) - 1 := by linarith
      have hinv := (inv_le_inv₀ (by linarith) (by linarith : 0 < (p : ℝ) / 6)).mpr hden_ge
      rwa [inv_div] at hinv
    · rw [if_neg hpZ]; push Not at hpZ
      by_cases hpN : p ∣ N
      · rw [if_pos hpN]; dsimp only [cp]; rw [if_pos (Or.inr hpN), one_mul]
        have hZ_half : Z ^ ((1 : ℝ) / 2) ≤ (p : ℝ) ^ (1 - σ) :=
          (Real.rpow_le_rpow (by linarith) (le_of_lt hpZ) (by norm_num)).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        have hZ_ge2 : (2 : ℝ) ≤ Z ^ ((1 : ℝ) / 2) := by
          have h := Real.rpow_le_rpow (by norm_num) (by linarith : (4 : ℝ) ≤ Z) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          have h4h : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
                ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        have hinv := (inv_le_inv₀ (by linarith) (by linarith : 0 < Z ^ ((1 : ℝ) / 2) / 2)).mpr (by linarith : Z ^ ((1 : ℝ) / 2) / 2 ≤ (p : ℝ) ^ (1 - σ) - 1)
        rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg (by linarith)] at hinv
        linarith [show (0 : ℝ) ≤ Z ^ (-(1 : ℝ) / 2) by positivity]
      · rw [if_neg hpN]; dsimp only [cp]; rw [if_neg (not_or.mpr ⟨not_le.mpr hpZ, hpN⟩)]
        have hsqrt_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ (1 - σ) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hsqrt_ge3 : 3 ≤ Real.sqrt (p : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (le_of_lt hp_pos)]; linarith
        have hden1 : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
        have hden2 : Real.sqrt (p : ℝ) / 2 ≤ (p : ℝ) ^ (1 - σ) - 1 := by linarith
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hprod_le : ((p : ℝ) - 1)⁻¹ * ((p : ℝ) ^ (1 - σ) - 1)⁻¹ ≤ 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          have h1 := (inv_le_inv₀ hp1_pos (by linarith : 0 < (p : ℝ) / 2)).mpr hden1
          have h2 := (inv_le_inv₀ (by linarith) (by linarith : 0 < Real.sqrt (p : ℝ) / 2)).mpr hden2
          rw [inv_div] at h1 h2
          calc ((p : ℝ) - 1)⁻¹ * ((p : ℝ) ^ (1 - σ) - 1)⁻¹
              ≤ (2 / (p : ℝ)) * (2 / Real.sqrt (p : ℝ)) :=
                mul_le_mul h1 h2 (inv_nonneg.mpr (by linarith)) (by positivity)
            _ = 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        have htele_pt : 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
            8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
          have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hsub]
          have hsm_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
          have hsm1_pos : 0 < Real.sqrt ((p : ℝ) - 1) := Real.sqrt_pos.mpr hp1_pos
          have hsm1_le : Real.sqrt ((p : ℝ) - 1) ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
          have hident : 1 / Real.sqrt ((p : ℝ) - 1) - 1 / Real.sqrt (p : ℝ) =
              1 / (Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 1) * (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1))) := by
            have hsq : (Real.sqrt (p : ℝ) - Real.sqrt ((p : ℝ) - 1)) * (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)) = 1 := by
              have := Real.sq_sqrt (le_of_lt hp_pos)
              have := Real.sq_sqrt (le_of_lt hp1_pos)
              nlinarith
            field_simp [ne_of_gt hsm_pos, ne_of_gt hsm1_pos, (by linarith : Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1) ≠ 0)]
            linarith
          rw [hident]
          have hden : Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 1) * (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)) ≤
              2 * ((p : ℝ) * Real.sqrt (p : ℝ)) := by
            have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (le_of_lt hp_pos)
            have h1 : Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 1) ≤ (p : ℝ) := by
              nlinarith [mul_le_mul_of_nonneg_left hsm1_le (le_of_lt hsm_pos)]
            have h2 : Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1) ≤ 2 * Real.sqrt (p : ℝ) := by linarith
            nlinarith [mul_le_mul h1 h2 (by linarith) (by positivity)]
          have hinv := one_div_le_one_div_of_le (by positivity) hden
          calc 4 / ((p : ℝ) * Real.sqrt (p : ℝ))
              = 8 * (1 / (2 * ((p : ℝ) * Real.sqrt (p : ℝ)))) := by ring
            _ ≤ 8 * (1 / (Real.sqrt (p : ℝ) * Real.sqrt ((p : ℝ) - 1) * (Real.sqrt (p : ℝ) + Real.sqrt ((p : ℝ) - 1)))) :=
                mul_le_mul_of_nonneg_left hinv (by norm_num)
        exact hprod_le.trans htele_pt

/-- Finite smooth-box Rankin bound for `gFun N Z`:
for `Z ≥ 10`, `0 < σ ≤ min (1 / log Z) (1 / 4)`, and `ω(N) * Z^(-1/2) ≤ 1`:
`∑_{1 ≤ e ≤ E} |gFun N Z e| / e^(1 - σ) ≤ exp 100 * (log Z)^6` uniformly in `E : ℕ`! -/
private lemma rankin_gFun_finite_bound {N : ℕ} (hN1 : 1 ≤ N) {Z σ : ℝ}
    (hZ : 10 ≤ Z) (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1 / Real.log Z) (hσ_half : σ ≤ 1 / 4)
    (hωN : (N.primeFactors.card : ℝ) * Z ^ (-(1 : ℝ) / 2) ≤ 1)
    (E : ℕ) :
    (∑ e ∈ Finset.Icc 1 E, |gFun N Z e| / (e : ℝ) ^ (1 - σ)) ≤
      Real.exp 100 * (Real.log Z) ^ 6 := by
  have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith)
  by_cases hE0 : E = 0
  · rw [hE0]; simp; positivity
  set P : ℕ := max E (max (Nat.floor Z) N)
  set S : Finset ℕ := (Finset.Icc 2 P).filter Nat.Prime
  set M : ℕ := E
  let Φ : (S → ℕ) → ℕ := fun f => ∏ p : S, p.1 ^ (f p)
  have hΦ_inj : Set.InjOn Φ (Fintype.piFinset (fun _ : S => Finset.range (M + 1)) : Set (S → ℕ)) := by
    intro f₁ _ f₂ _ heq
    funext p
    have hpr : Nat.Prime p.1 := (Finset.mem_filter.mp p.2).2
    have hfac : ∀ f : S → ℕ, (Φ f).factorization p.1 = f p := by
      intro f; unfold Φ
      rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (Finset.mem_filter.mp q.2).2.ne_zero),
          Finsupp.finset_sum_apply, Finset.sum_eq_single p]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hpr.factorization_self, mul_one]
      · intro q _ hqp
        have hq_pr : Nat.Prime q.1 := (Finset.mem_filter.mp q.2).2
        have hne : q.1 ≠ p.1 := fun h => hqp (Subtype.ext h)
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_pr.factorization,
            Finsupp.single_eq_of_ne hne.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [← hfac f₁, ← hfac f₂, heq]
  have hsub : Finset.Icc 1 E ⊆ (Fintype.piFinset (fun _ : S => Finset.range (M + 1))).image Φ := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have heE : e ≤ E := (Finset.mem_Icc.mp he).2
    refine Finset.mem_image.mpr ⟨fun p : S => e.factorization p.1, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr (fun p => Finset.mem_range.mpr ?_)
      have hpr := (Finset.mem_filter.mp p.2).2
      have hpow : 2 ^ e.factorization p.1 ≤ p.1 ^ e.factorization p.1 := Nat.pow_le_pow_left hpr.two_le _
      have hdvd : p.1 ^ e.factorization p.1 ≤ e := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd e p.1)
      have hlt : e.factorization p.1 < 2 ^ e.factorization p.1 := Nat.lt_two_pow_self
      omega
    · unfold Φ
      have hfac_eq := Nat.prod_factorization_pow_eq_self (show e ≠ 0 by omega)
      have hsupp : e.factorization.support ⊆ S := by
        intro p hp
        rw [Nat.support_factorization] at hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp_le : p ≤ e := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hp_le.trans (heE.trans (le_max_left _ _))⟩, hpr⟩
      conv_rhs => rw [← hfac_eq, Finsupp.prod]
      have h1 : (∏ p : S, p.1 ^ e.factorization p.1) = ∏ p ∈ S, p ^ e.factorization p :=
        Finset.prod_coe_sort S (fun p => p ^ e.factorization p)
      rw [h1]
      exact (Finset.prod_subset hsupp (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, pow_zero])).symm
  let c : ℕ → ℝ := fun p => if (p : ℝ) ≤ Z ∨ p ∣ N then (1 : ℝ) else ((p : ℝ) - 1)⁻¹
  let r : ℕ → ℝ := fun p => ((p : ℝ) ^ (1 - σ))⁻¹
  have hsum_le_prod : (∑ e ∈ Finset.Icc 1 E, |gFun N Z e| / (e : ℝ) ^ (1 - σ)) ≤
      ∏ p ∈ S, (1 + c p * ∑ j ∈ Finset.Icc 1 M, r p ^ j) := by
    rw [finite_euler_product_eq_sum S M c r]
    have hterm_eq : ∀ f ∈ Fintype.piFinset (fun _ : S => Finset.range (M + 1)),
        |gFun N Z (Φ f)| / ((Φ f : ℕ) : ℝ) ^ (1 - σ) =
        ∏ p : S, if f p = 0 then (1 : ℝ) else c p.1 * r p.1 ^ (f p) := by
      intro f _
      have hΦ_pos : 0 < Φ f := Finset.prod_pos (fun p _ => pow_pos (Finset.mem_filter.mp p.2).2.pos _)
      have hg_abs : |gFun N Z (Φ f)| = ∏ p : S, if f p = 0 then (1 : ℝ) else c p.1 := by
        unfold gFun; rw [if_neg (Nat.ne_of_gt hΦ_pos), Finset.abs_prod]
        have hpf : (Φ f).primeFactors = (Finset.univ.filter (fun p : S => f p ≠ 0)).image Subtype.val := by
          ext q; simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hq, hq_dvd, _⟩
            rcases (Prime.dvd_finset_prod_iff hq.prime _).mp hq_dvd with ⟨p, _, hqp⟩
            have hpr := (Finset.mem_filter.mp p.2).2
            have heq : q = p.1 := (Nat.prime_dvd_prime_iff_eq hq hpr).mp (hq.dvd_of_dvd_pow hqp)
            have hne : f p ≠ 0 := fun h0 => by rw [h0, pow_zero] at hqp; exact hq.ne_one (Nat.dvd_one.mp hqp)
            exact ⟨p, hne, heq.symm⟩
          · rintro ⟨p, hne, rfl⟩
            exact ⟨(Finset.mem_filter.mp p.2).2,
              dvd_trans (dvd_pow_self p.1 hne) (Finset.dvd_prod_of_mem _ (Finset.mem_univ p)), Nat.ne_of_gt hΦ_pos⟩
        rw [hpf, Finset.prod_image (fun a _ b _ h => Subtype.ext h),
            ← Finset.prod_subset (Finset.filter_subset (fun p : S => f p ≠ 0) Finset.univ)]
        · refine Finset.prod_congr rfl (fun p hp => ?_)
          rw [if_neg (Finset.mem_filter.mp hp).2]; dsimp only [c]
          split_ifs
          · simp
          · have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp p.2).2.two_le
            rw [abs_neg, abs_of_pos (inv_pos.mpr (by linarith))]
        · intro p _ hnot
          have hp0 : f p = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
          rw [if_pos hp0]
      have hden : (((Φ f : ℕ) : ℝ) ^ (1 - σ))⁻¹ = ∏ p : S, if f p = 0 then (1 : ℝ) else r p.1 ^ (f p) := by
        unfold Φ; push_cast
        rw [← Real.finset_prod_rpow Finset.univ (fun p : S => (p.1 : ℝ) ^ f p) (fun p _ => by positivity),
            ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        by_cases h0 : f p = 0
        · simp [h0]
        · rw [if_neg h0]; dsimp only [r]
          rw [← Real.rpow_natCast (p.1 : ℝ) (f p), ← Real.rpow_mul (Nat.cast_nonneg _),
              ← Real.rpow_natCast ((p.1 : ℝ) ^ (1 - σ))⁻¹ (f p), Real.inv_rpow (by positivity),
              ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm ((f p : ℝ)) (1 - σ)]
      rw [div_eq_mul_inv, hg_abs, hden, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p _ => by split_ifs <;> simp)
    calc (∑ e ∈ Finset.Icc 1 E, |gFun N Z e| / (e : ℝ) ^ (1 - σ))
        ≤ ∑ e ∈ (Fintype.piFinset (fun _ : S => Finset.range (M + 1))).image Φ,
            |gFun N Z e| / (e : ℝ) ^ (1 - σ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ f ∈ Fintype.piFinset (fun _ : S => Finset.range (M + 1)),
            |gFun N Z (Φ f)| / ((Φ f : ℕ) : ℝ) ^ (1 - σ) :=
          Finset.sum_image (fun a ha b hb h => hΦ_inj ha hb h)
      _ = _ := Finset.sum_congr rfl hterm_eq
  -- Step 2: Pointwise upper bound on each Euler factor via `rankin_euler_factor_le`!
  let w : ℕ → ℝ := fun p =>
    if p ≤ 8 then (2 : ℝ)
    else if (p : ℝ) ≤ Z then 6 / (p : ℝ)
    else if p ∣ N then 4 * Z ^ (-(1 : ℝ) / 2)
    else 8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ))
  have hfac_le : ∀ p ∈ S, 1 + c p * ∑ j ∈ Finset.Icc 1 M, r p ^ j ≤ Real.exp (w p) := fun p hp =>
    rankin_euler_factor_le (Finset.mem_filter.mp hp).2 hZ hσ_pos hσ_le hσ_half
  -- Step 3: Sum `w p` over `S` to get `≤ 100 + 6 * log (log Z)`!
  have hsum_w : (∑ p ∈ S, w p) ≤ 100 + 6 * Real.log (Real.log Z) := by
    have hpt_le : ∀ p ∈ S, w p ≤
        (if p ≤ 8 then (2 : ℝ) else 0) +
        (if (p : ℝ) ≤ Z then 6 / (p : ℝ) else 0) +
        (if p ∣ N then 4 * Z ^ (-(1 : ℝ) / 2) else 0) +
        8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
      intro p hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have htele_nn : 0 ≤ 1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ) := by
        have hle : Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ Real.sqrt (p : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (show p - 1 ≤ p by omega))
        linarith [one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) hle]
      have h6_nn : 0 ≤ 6 / (p : ℝ) := by positivity
      have h4_nn : 0 ≤ 4 * Z ^ (-(1 : ℝ) / 2) := by positivity
      dsimp only [w]
      split_ifs <;> linarith
    have hsum1 := Finset.sum_le_sum hpt_le
    simp only [Finset.sum_add_distrib] at hsum1
    have hB1 : (∑ p ∈ S, if p ≤ 8 then (2 : ℝ) else 0) ≤ 16 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub8 : S.filter (· ≤ 8) ⊆ Finset.Icc 1 8 := fun p hp =>
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1; omega,
          (Finset.mem_filter.mp hp).2⟩
      have hc : (S.filter (· ≤ 8)).card ≤ 8 := (Finset.card_le_card hsub8).trans (by rw [Nat.card_Icc])
      have hcr : ((S.filter (· ≤ 8)).card : ℝ) ≤ 8 := by exact_mod_cast hc
      linarith
    have hB2 : (∑ p ∈ S, if (p : ℝ) ≤ Z then 6 / (p : ℝ) else 0) ≤ 6 * Real.log (Real.log Z) + 72 := by
      rw [← Finset.sum_filter]
      have hsubZ : S.filter (fun p : ℕ => (p : ℝ) ≤ Z) ⊆ (Finset.Icc 2 (Nat.floor Z)).filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hpZ⟩
        rcases Finset.mem_filter.mp hpS with ⟨hI, hpr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Nat.le_floor_iff (by linarith)).mpr hpZ⟩, hpr⟩
      have hrew : (∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ Z), 6 / (p : ℝ)) =
          6 * ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ Z), (p : ℝ)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun p _ => div_eq_mul_inv _ _)
      rw [hrew]
      have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsubZ (fun _ _ _ => by positivity)).trans
        (mertens_inv_prime_le (by linarith : 2 ≤ Z))
      linarith
    have hB3 : (∑ p ∈ S, if p ∣ N then 4 * Z ^ (-(1 : ℝ) / 2) else 0) ≤ 4 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsubN : S.filter (· ∣ N) ⊆ N.primeFactors := fun p hp =>
        Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,
          (Finset.mem_filter.mp hp).2, by omega⟩
      have hc : ((S.filter (· ∣ N)).card : ℝ) ≤ (N.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsubN
      calc ((S.filter (· ∣ N)).card : ℝ) * (4 * Z ^ (-(1 : ℝ) / 2))
          ≤ (N.primeFactors.card : ℝ) * (4 * Z ^ (-(1 : ℝ) / 2)) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = 4 * ((N.primeFactors.card : ℝ) * Z ^ (-(1 : ℝ) / 2)) := by ring
        _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hωN (by norm_num)
        _ = 4 := mul_one 4
    have hB4 : (∑ p ∈ S, 8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ))) ≤ 8 := by
      rw [← Finset.mul_sum]
      have hsubP : S ⊆ Finset.Icc 2 P := Finset.filter_subset _ _
      have htele : ∀ K : ℕ, 1 ≤ K →
          (∑ m ∈ Finset.Icc 2 K, (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ))) =
          1 - 1 / Real.sqrt (K : ℝ) := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          by_cases hm1 : m = 1
          · subst hm1; norm_num
          · rw [Finset.sum_Icc_succ_top (by omega), ih]
            simp only [Nat.add_sub_cancel]; ring
      have hnn : ∀ m ∈ Finset.Icc 2 P, 0 ≤ 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) := by
        intro m hm
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hle : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (show m - 1 ≤ m by omega))
        linarith [one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) hle]
      have hP1 : 1 ≤ P := le_trans (by omega : 1 ≤ E) (le_max_left _ _)
      have hle : (∑ p ∈ S, (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ))) ≤ 1 := by
        calc (∑ p ∈ S, (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)))
            ≤ ∑ m ∈ Finset.Icc 2 P, (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubP (fun m hm _ => hnn m hm)
          _ = 1 - 1 / Real.sqrt (P : ℝ) := htele P hP1
          _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (P : ℝ) by positivity]
      linarith
    -- `16 + 72 + 4 + 8 = 100`
    linarith
  have hprod_le : (∏ p ∈ S, (1 + c p * ∑ j ∈ Finset.Icc 1 M, r p ^ j)) ≤ Real.exp (∑ p ∈ S, w p) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) hfac_le
    have hpr := (Finset.mem_filter.mp hp).2
    have hc_nn : 0 ≤ c p := by
      dsimp only [c]; split_ifs
      · norm_num
      · refine inv_nonneg.mpr ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        linarith
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 M, r p ^ j := Finset.sum_nonneg (fun _ _ => by dsimp only [r]; positivity)
    linarith [mul_nonneg hc_nn hsum_nn]
  calc (∑ e ∈ Finset.Icc 1 E, |gFun N Z e| / (e : ℝ) ^ (1 - σ))
      ≤ Real.exp (∑ p ∈ S, w p) := hsum_le_prod.trans hprod_le
    _ ≤ Real.exp (100 + 6 * Real.log (Real.log Z)) := Real.exp_le_exp.mpr hsum_w
    _ = Real.exp 100 * (Real.log Z) ^ 6 := by
        rw [Real.exp_add, show (6 : ℝ) * Real.log (Real.log Z) = ((6 : ℕ) : ℝ) * Real.log (Real.log Z) by norm_num,
            ← Real.log_pow, Real.exp_log (pow_pos hlogZ_pos 6)]


/-- Exact finite Euler product identity for `gFun N Z` at even `N ≥ 2` and `Z ≥ 10`:
for every `P ≥ max (Nat.floor Z) N`,
`∏_{2 ≤ p ≤ P, prime} (if p ≤ Z ∨ p ∣ N then p/(p-1) else 1 - (p-1)^(-2))` equals
`(2 * ∏_{3 ≤ p ≤ P, prime} (1 - (p-1)^(-2))) * (∏_{p ∣ N, p > 2} (p-1)/(p-2)) / sieveFactorZ Z N`. -/
private lemma gFun_finite_euler_identity {N P : ℕ} {Z : ℝ} (hN2 : 2 ≤ N) (hNeven : Even N)
    (hZ : 10 ≤ Z) (hPZ : Nat.floor Z ≤ P) (hPN : N ≤ P) :
    (∏ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
        if (p : ℝ) ≤ Z ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1) else 1 - ((p : ℝ) - 1)⁻¹ ^ 2) =
      (2 * ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - ((p : ℝ) - 1)⁻¹ ^ 2)) *
        (∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) /
          sieveFactorZ Z N := by
  have h2dvdN : 2 ∣ N := even_iff_two_dvd.mp hNeven
  have hsplit2 : (Finset.Icc 2 P).filter Nat.Prime = insert 2 ((Finset.Icc 3 P).filter Nat.Prime) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h2, hP⟩, hpr⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · exact Or.inr ⟨⟨by omega, hP⟩, hpr⟩
    · rintro (rfl | ⟨⟨h3, hP⟩, hpr⟩)
      · exact ⟨⟨le_rfl, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hP⟩, hpr⟩
  rw [hsplit2, Finset.prod_insert (by simp)]
  have hfac2 : (if ((2 : ℕ) : ℝ) ≤ Z ∨ 2 ∣ N then ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) else 1 - (((2 : ℕ) : ℝ) - 1)⁻¹ ^ 2) = 2 := by
    rw [if_pos (Or.inr h2dvdN)]; norm_num
  rw [hfac2]
  -- Now compare the product over `S₃ := (Icc 3 P).filter Nat.Prime`!
  set S₃ : Finset ℕ := (Finset.Icc 3 P).filter Nat.Prime
  set S_N : Finset ℕ := (Finset.Icc 3 (Nat.floor Z)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N)
  have hS_N_sub : S_N ⊆ S₃ := by
    intro p hp; rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans hPZ⟩, hpr⟩
  have hNpf_sub : N.primeFactors.filter (2 < ·) ⊆ S₃ := by
    intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpf, hp2⟩
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hle : p ≤ N := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpf)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle.trans hPN⟩, hpr⟩
  have hsieve_pos : 0 < sieveFactorZ Z N := by
    unfold sieveFactorZ
    refine Finset.prod_pos (fun p hp => ?_)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have h1 : ((p : ℝ) - 1)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
    linarith
  -- Multiply both sides by `sieveFactorZ Z N` and combine all three products over `S₃`!
  rw [eq_div_iff (ne_of_gt hsieve_pos)]
  have hS_N_eq : sieveFactorZ Z N =
      ∏ p ∈ S₃, if (p : ℝ) ≤ Z ∧ ¬ p ∣ N then (1 - ((p : ℝ) - 1)⁻¹) else 1 := by
    unfold sieveFactorZ
    rw [← Finset.prod_subset hS_N_sub]
    · refine Finset.prod_congr rfl (fun p hp => ?_)
      rcases Finset.mem_filter.mp hp with ⟨hI, _, hnd⟩
      rw [if_pos ⟨(Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hI).2, hnd⟩]
    · intro p hp hnot
      have hnc : ¬ ((p : ℝ) ≤ Z ∧ ¬ p ∣ N) := fun ⟨hZ', hnd⟩ =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1,
          (Nat.le_floor_iff (by linarith)).mpr hZ'⟩, (Finset.mem_filter.mp hp).2, hnd⟩)
      rw [if_neg hnc]
  have hNpf_eq : (∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      ∏ p ∈ S₃, if p ∣ N then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    rw [← Finset.prod_subset hNpf_sub]
    · refine Finset.prod_congr rfl (fun p hp => ?_)
      rw [if_pos (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)]
    · intro p hp hnot
      have hnd : ¬ p ∣ N := fun hd =>
        hnot (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp).2, hd, by omega⟩,
          by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega⟩)
      rw [if_neg hnd]
  rw [hS_N_eq, hNpf_eq, mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith
  by_cases hpN : p ∣ N
  · by_cases hpZ : (p : ℝ) ≤ Z <;>
    · simp only [hpN, hpZ, or_true, not_true_eq_false, and_false, ↓reduceIte, mul_one]
      field_simp [hp1_ne, hp2_ne]; ring
  · by_cases hpZ : (p : ℝ) ≤ Z
    · simp only [hpN, hpZ, or_false, not_false_eq_true, and_self, ↓reduceIte, mul_one]
      field_simp [hp1_ne]; ring
    · simp only [hpN, hpZ, or_self, false_and, ↓reduceIte, mul_one]

/-- Quantitative Euler-product approximation for `∑_{e ≤ E} gFun N Z e / e`:
for even `N ≥ 2`, `Z ≥ 10`, `0 < σ ≤ min (1 / log Z) (1 / 4)`, `ω(N) * Z^(-1/2) ≤ 1`, and `E ≥ 1`:
`|∑_{e ∈ Icc 1 E} gFun N Z e / e - singularSeries N / sieveFactorZ Z N| ≤ exp 100 * (log Z)^6 * E^(-σ)`. -/
private lemma gFun_euler_approx {N E : ℕ} {Z σ : ℝ} (hN2 : 2 ≤ N) (hNeven : Even N) (hE1 : 1 ≤ E)
    (hZ : 10 ≤ Z) (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1 / Real.log Z) (hσ_half : σ ≤ 1 / 4)
    (hωN : (N.primeFactors.card : ℝ) * Z ^ (-(1 : ℝ) / 2) ≤ 1) :
    |(∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) - singularSeries N / sieveFactorZ Z N| ≤
      Real.exp 100 * (Real.log Z) ^ 6 * (E : ℝ) ^ (-σ) := by
  -- For any `P ≥ max E (max ⌊Z⌋ N)` and `M ≥ E`, bound `|∑_{e ≤ E} g(e)/e - ∏_{p ≤ P} (1 + g(p) ∑_{j=1}^M p^-j)|`.
  have hfinite_approx : ∀ (P M : ℕ), max E (max (Nat.floor Z) N) ≤ P → E ≤ M →
      |(∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) -
        ∏ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
          (1 + gFun N Z p * ∑ j ∈ Finset.Icc 1 M, ((p : ℝ)⁻¹) ^ j)| ≤
      Real.exp 100 * (Real.log Z) ^ 6 * (E : ℝ) ^ (-σ) := by
    intro P M hP hM
    set S : Finset ℕ := (Finset.Icc 2 P).filter Nat.Prime
    let Φ : (S → ℕ) → ℕ := fun f => ∏ p : S, p.1 ^ (f p)
    have hΦ_inj : Set.InjOn Φ (Fintype.piFinset (fun _ : S => Finset.range (M + 1)) : Set (S → ℕ)) := by
      intro f₁ _ f₂ _ heq; funext p
      have hpr := (Finset.mem_filter.mp p.2).2
      have hfac : ∀ f : S → ℕ, (Φ f).factorization p.1 = f p := by
        intro f; unfold Φ
        rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (Finset.mem_filter.mp q.2).2.ne_zero),
            Finsupp.finset_sum_apply, Finset.sum_eq_single p]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hpr.factorization_self, mul_one]
        · intro q _ hqp
          have hq_pr := (Finset.mem_filter.mp q.2).2
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_pr.factorization,
              Finsupp.single_eq_of_ne (fun h => hqp (Subtype.ext h.symm)), mul_zero]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [← hfac f₁, ← hfac f₂, heq]
    set B : Finset ℕ := (Fintype.piFinset (fun _ : S => Finset.range (M + 1))).image Φ
    have hE_sub_B : Finset.Icc 1 E ⊆ B := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have heE : e ≤ E := (Finset.mem_Icc.mp he).2
      refine Finset.mem_image.mpr ⟨fun p : S => e.factorization p.1, ?_, ?_⟩
      · refine Fintype.mem_piFinset.mpr (fun p => Finset.mem_range.mpr ?_)
        have hpr := (Finset.mem_filter.mp p.2).2
        have hpow : 2 ^ e.factorization p.1 ≤ p.1 ^ e.factorization p.1 := Nat.pow_le_pow_left hpr.two_le _
        have hdvd : p.1 ^ e.factorization p.1 ≤ e := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd e p.1)
        have hlt : e.factorization p.1 < 2 ^ e.factorization p.1 := Nat.lt_two_pow_self
        omega
      · unfold Φ
        have hfac_eq := Nat.prod_factorization_pow_eq_self (show e ≠ 0 by omega)
        have hsupp : e.factorization.support ⊆ S := by
          intro p hp; rw [Nat.support_factorization] at hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hp_le : p ≤ e := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, hp_le.trans (heE.trans ((le_max_left _ _).trans hP))⟩, hpr⟩
        conv_rhs => rw [← hfac_eq, Finsupp.prod]
        have h1 : (∏ p : S, p.1 ^ e.factorization p.1) = ∏ p ∈ S, p ^ e.factorization p :=
          Finset.prod_coe_sort S (fun p => p ^ e.factorization p)
        rw [h1]
        exact (Finset.prod_subset hsupp (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, pow_zero])).symm
    have hprod_eq_B : (∏ p ∈ S, (1 + gFun N Z p * ∑ j ∈ Finset.Icc 1 M, ((p : ℝ)⁻¹) ^ j)) =
        ∑ e ∈ B, gFun N Z e / (e : ℝ) := by
      rw [finite_euler_product_eq_sum S M (gFun N Z) (fun p => (p : ℝ)⁻¹)]
      rw [Finset.sum_image (fun a ha b hb h => hΦ_inj ha hb h)]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      have hΦ_pos : 0 < Φ f := Finset.prod_pos (fun p _ => pow_pos (Finset.mem_filter.mp p.2).2.pos _)
      have hg_eq : gFun N Z (Φ f) = ∏ p : S, if f p = 0 then (1 : ℝ) else gFun N Z p.1 := by
        unfold gFun; rw [if_neg (Nat.ne_of_gt hΦ_pos)]
        have hpf : (Φ f).primeFactors = (Finset.univ.filter (fun p : S => f p ≠ 0)).image Subtype.val := by
          ext q; simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hq, hq_dvd, _⟩
            rcases (Prime.dvd_finset_prod_iff hq.prime _).mp hq_dvd with ⟨p, _, hqp⟩
            have hpr := (Finset.mem_filter.mp p.2).2
            have heq : q = p.1 := (Nat.prime_dvd_prime_iff_eq hq hpr).mp (hq.dvd_of_dvd_pow hqp)
            have hne : f p ≠ 0 := fun h0 => by rw [h0, pow_zero] at hqp; exact hq.ne_one (Nat.dvd_one.mp hqp)
            exact ⟨p, hne, heq.symm⟩
          · rintro ⟨p, hne, rfl⟩
            exact ⟨(Finset.mem_filter.mp p.2).2,
              dvd_trans (dvd_pow_self p.1 hne) (Finset.dvd_prod_of_mem _ (Finset.mem_univ p)), Nat.ne_of_gt hΦ_pos⟩
        rw [hpf, Finset.prod_image (fun a _ b _ h => Subtype.ext h),
            ← Finset.prod_subset (Finset.filter_subset (fun p : S => f p ≠ 0) Finset.univ)]
        · refine Finset.prod_congr rfl (fun p hp => ?_)
          have hpr := (Finset.mem_filter.mp p.2).2
          rw [if_neg (Finset.mem_filter.mp hp).2, if_neg hpr.ne_zero, hpr.primeFactors, Finset.prod_singleton]
        · intro p _ hnot
          have hp0 : f p = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
          rw [if_pos hp0]
      have hden : ((Φ f : ℕ) : ℝ)⁻¹ = ∏ p : S, if f p = 0 then (1 : ℝ) else ((p.1 : ℝ)⁻¹) ^ (f p) := by
        unfold Φ; push_cast
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl (fun p _ => by by_cases h0 : f p = 0 <;> simp [h0])
      rw [div_eq_mul_inv, hg_eq, hden, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun p _ => by split_ifs <;> simp)
    rw [hprod_eq_B]
    have hdiff : (∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) - ∑ e ∈ B, gFun N Z e / (e : ℝ) =
        -(∑ e ∈ B \ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) := by
      have hsp := Finset.sum_sdiff hE_sub_B (f := fun e => gFun N Z e / (e : ℝ))
      linarith
    rw [hdiff, abs_neg]
    -- Every `e ∈ B \ Icc 1 E` has `E < e ≤ E_max` where `E_max := P ^ (S.card * M)`!
    set E_max : ℕ := max E (P ^ (S.card * M))
    have hB_le : ∀ e ∈ B, 1 ≤ e ∧ e ≤ E_max := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨f, hf, rfl⟩
      have h1 : 1 ≤ Φ f := Nat.succ_le_of_lt (Finset.prod_pos (fun (p : S) _ => pow_pos (Finset.mem_filter.mp p.2).2.pos _))
      have h2 : Φ f ≤ P ^ (S.card * M) := by
        unfold Φ
        calc (∏ p : S, p.1 ^ f p)
            ≤ ∏ _p : S, P ^ M := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => by
              have hpP : p.1 ≤ P := (Finset.mem_Icc.mp (Finset.mem_filter.mp p.2).1).2
              have hfM : f p ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp hf p))
              exact (Nat.pow_le_pow_left hpP _).trans (Nat.pow_le_pow_right (by omega : 1 ≤ P) hfM))
          _ = (P ^ M) ^ S.card := by simp
          _ = P ^ (S.card * M) := by rw [← pow_mul, mul_comm]
      exact ⟨h1, h2.trans (le_max_right _ _)⟩
    have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE1
    have htail_le : |∑ e ∈ B \ Finset.Icc 1 E, gFun N Z e / (e : ℝ)| ≤
        (E : ℝ) ^ (-σ) * ∑ e ∈ Finset.Icc 1 E_max, |gFun N Z e| / (e : ℝ) ^ (1 - σ) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsub_sdiff : B \ Finset.Icc 1 E ⊆ Finset.Icc 1 E_max := fun e he => by
        have h := hB_le e (Finset.mem_sdiff.mp he).1; exact Finset.mem_Icc.mpr h
      refine (Finset.sum_le_sum (fun e he => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_sdiff (fun _ _ _ => by positivity))
      rcases Finset.mem_sdiff.mp he with ⟨heB, henot⟩
      have he1 : 1 ≤ e := (hB_le e heB).1
      have he_gt : E < e := by
        by_contra hle; push Not at hle; exact henot (Finset.mem_Icc.mpr ⟨he1, hle⟩)
      have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
      rw [abs_div, abs_of_pos he_pos]
      have hpow_le : (e : ℝ) ^ (-σ) ≤ (E : ℝ) ^ (-σ) := by
        rw [Real.rpow_neg (le_of_lt he_pos), Real.rpow_neg (le_of_lt hE_pos)]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos he_pos σ) (Real.rpow_pos_of_pos hE_pos σ)).mpr
          (Real.rpow_le_rpow (le_of_lt hE_pos) (by exact_mod_cast le_of_lt he_gt) (le_of_lt hσ_pos))
      have he_split : (e : ℝ)⁻¹ = (e : ℝ) ^ (-σ) * ((e : ℝ) ^ (1 - σ))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt he_pos), ← Real.rpow_add he_pos, ← Real.rpow_neg_one (e : ℝ)]
        congr 1; ring
      calc |gFun N Z e| / (e : ℝ)
          = |gFun N Z e| * ((e : ℝ) ^ (-σ) * ((e : ℝ) ^ (1 - σ))⁻¹) := by rw [div_eq_mul_inv, he_split]
        _ ≤ |gFun N Z e| * ((E : ℝ) ^ (-σ) * ((e : ℝ) ^ (1 - σ))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (by positivity)) (abs_nonneg _)
        _ = (E : ℝ) ^ (-σ) * (|gFun N Z e| / (e : ℝ) ^ (1 - σ)) := by ring
    have hrk := rankin_gFun_finite_bound (by omega : 1 ≤ N) hZ hσ_pos hσ_le hσ_half hωN E_max
    calc |∑ e ∈ B \ Finset.Icc 1 E, gFun N Z e / (e : ℝ)|
        ≤ (E : ℝ) ^ (-σ) * ∑ e ∈ Finset.Icc 1 E_max, |gFun N Z e| / (e : ℝ) ^ (1 - σ) := htail_le
      _ ≤ (E : ℝ) ^ (-σ) * (Real.exp 100 * (Real.log Z) ^ 6) :=
          mul_le_mul_of_nonneg_left hrk (Real.rpow_nonneg (le_of_lt hE_pos) _)
      _ = Real.exp 100 * (Real.log Z) ^ 6 * (E : ℝ) ^ (-σ) := by ring
  -- Step 2: Take `M → ∞` for fixed `P ≥ max E (max ⌊Z⌋ N)`!
  have hP_approx : ∀ P : ℕ, max E (max (Nat.floor Z) N) ≤ P →
      |(∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) -
        (2 * ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - ((p : ℝ) - 1)⁻¹ ^ 2)) *
          (∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) / sieveFactorZ Z N| ≤
      Real.exp 100 * (Real.log Z) ^ 6 * (E : ℝ) ^ (-σ) := by
    intro P hP
    rw [← gFun_finite_euler_identity hN2 hNeven hZ ((le_max_left _ _).trans ((le_max_right _ _).trans hP))
      ((le_max_right _ _).trans ((le_max_right _ _).trans hP))]
    -- Show `M ↦ ∏_{p ∈ S} (1 + gFun(p) ∑_{j=1}^M p^-j)` tends to `∏_{p ∈ S} (if p ≤ Z ∨ p ∣ N then p/(p-1) else 1 - (p-1)^-2)`!
    have htend_M : Filter.Tendsto (fun M : ℕ =>
        |(∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) -
          ∏ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
            (1 + gFun N Z p * ∑ j ∈ Finset.Icc 1 M, ((p : ℝ)⁻¹) ^ j)|)
        Filter.atTop
        (nhds |(∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) -
          ∏ p ∈ (Finset.Icc 2 P).filter Nat.Prime,
            if (p : ℝ) ≤ Z ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1) else 1 - ((p : ℝ) - 1)⁻¹ ^ 2|) := by
      refine (continuous_abs.continuousAt.tendsto).comp (tendsto_const_nhds.sub ?_)
      refine tendsto_finset_prod _ (fun p hp => ?_)
      have hpr := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hgeom_tend : Filter.Tendsto (fun M : ℕ => ∑ j ∈ Finset.Icc 1 M, ((p : ℝ)⁻¹) ^ j)
          Filter.atTop (nhds (((p : ℝ) - 1)⁻¹)) := by
        have hrew : ∀ M : ℕ, (∑ j ∈ Finset.Icc 1 M, ((p : ℝ)⁻¹) ^ j) =
            ((p : ℝ) - 1)⁻¹ * (1 - ((p : ℝ)⁻¹) ^ M) := fun M => by
          rw [sum_Icc_one_eq_mul_range, geom_sum_eq (ne_of_lt hinv_lt1)]
          have h1mp : 1 - (p : ℝ) ≠ 0 := by linarith
          field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0), h1mp]; ring
        simp_rw [hrew]
        have h0 : Filter.Tendsto (fun M : ℕ => ((p : ℝ)⁻¹) ^ M) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt1
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub h0).const_mul ((p : ℝ) - 1)⁻¹
      have hlim_eq : 1 + gFun N Z p * ((p : ℝ) - 1)⁻¹ =
          if (p : ℝ) ≤ Z ∨ p ∣ N then (p : ℝ) / ((p : ℝ) - 1) else 1 - ((p : ℝ) - 1)⁻¹ ^ 2 := by
        have hgp : gFun N Z p = if (p : ℝ) ≤ Z ∨ p ∣ N then (1 : ℝ) else -((p : ℝ) - 1)⁻¹ := by
          simpa using gFun_prime_pow (N := N) (Z := Z) hpr (le_refl 1)
        rw [hgp]
        split_ifs
        · field_simp [(by linarith : (p : ℝ) - 1 ≠ 0)]; ring
        · ring
      rw [← hlim_eq]
      exact tendsto_const_nhds.add (hgeom_tend.const_mul _)
    exact le_of_tendsto htend_M (Filter.eventually_atTop.mpr ⟨E, fun M hM => hfinite_approx P M hP hM⟩)
  -- Step 3: Take `P → ∞`: `∏_{3 ≤ p ≤ P, prime} (1 - (p-1)^(-2)) → twinPrimeConst`!
  have htend_P : Filter.Tendsto (fun P : ℕ =>
      |(∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) -
        (2 * ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - ((p : ℝ) - 1)⁻¹ ^ 2)) *
          (∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)) / sieveFactorZ Z N|)
      Filter.atTop
      (nhds |(∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) - singularSeries N / sieveFactorZ Z N|) := by
    have htwin : Filter.Tendsto (fun P : ℕ =>
        ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - ((p : ℝ) - 1)⁻¹ ^ 2))
        Filter.atTop (nhds twinPrimeConst) := by
      unfold twinPrimeConst
      have hrew : ∀ P : ℕ,
          (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - ((p : ℝ) - 1)⁻¹ ^ 2)) =
          Real.exp (∑ p ∈ Finset.range (P + 1),
            if Nat.Prime p ∧ 2 < p then Real.log (1 - ((p : ℝ) - 1)⁻¹ ^ 2) else 0) := fun P => by
        rw [← Finset.sum_filter]
        have hset : (Finset.range (P + 1)).filter (fun p => Nat.Prime p ∧ 2 < p) =
            (Finset.Icc 3 P).filter Nat.Prime := by
          ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h2⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3, by omega⟩
        rw [hset, Real.exp_sum]
        refine Finset.prod_congr rfl (fun p hp => ?_)
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpos : 0 < 1 - ((p : ℝ) - 1)⁻¹ ^ 2 := by
          have h1 : ((p : ℝ) - 1)⁻¹ ≤ 1 / 2 := by
            rw [one_div]; exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
          have h1_nn : 0 ≤ ((p : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
          have hsq : ((p : ℝ) - 1)⁻¹ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith) h1
          have h14 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
          linarith
        exact (Real.exp_log hpos).symm
      simp_rw [hrew]
      exact (Real.continuous_exp.continuousAt.tendsto).comp
        (summable_log_twinPrime_term.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
    unfold singularSeries
    exact (continuous_abs.continuousAt.tendsto).comp
      (tendsto_const_nhds.sub (((htwin.const_mul 2).mul_const _).div_const _))
  exact le_of_tendsto htend_P
    (Filter.eventually_atTop.mpr ⟨max E (max (Nat.floor Z) N), fun P hP => hP_approx P hP⟩)

/-- Helper combining the `S₀` pieces of `aquila_lemma46_S0_S1` so each proof stays well under 200k heartbeats. -/
private lemma aquila_lemma46_S0_combine {N U E : ℕ} {Z L B C₀ K_rk C : ℝ}
    (hL_pos : 0 < L) (hL1 : 1 ≤ L) (hU_pos : (0 : ℝ) < (U : ℝ)) (hlogU_le : Real.log (U : ℝ) ≤ L)
    (hC₀_nn : 0 ≤ C₀) (hK_nn : 0 ≤ K_rk)
    (hC_ge : K_rk * 20 ^ (B + 4) * C₀ + 2 * K_rk ≤ C)
    (hS0_conv : typeIS0 N U Z = ∑ e ∈ Finset.Icc 1 U, (gFun N Z e / (e : ℝ)) * m0Sum ((U : ℝ) / (e : ℝ)))
    (hsum_g_lo : (∑ e ∈ Finset.Icc 1 E, |gFun N Z e| / (e : ℝ)) ≤ K_rk * L ^ (2 : ℝ))
    (hsum_g_hi : (∑ e ∈ Finset.Ioc E U, |gFun N Z e| / (e : ℝ)) ≤ K_rk * L ^ (-(B + 4)))
    (hE_le_U : E ≤ U)
    (hUe_lo : ∀ e ∈ Finset.Icc 1 E,
      2 ≤ (U : ℝ) / (e : ℝ) ∧ L / 20 ≤ Real.log ((U : ℝ) / (e : ℝ)) ∧
      (Real.log ((U : ℝ) / (e : ℝ))) ^ (-(B + 4)) ≤ 20 ^ (B + 4) * L ^ (-(B + 4)))
    (hm0 : ∀ y : ℝ, 2 ≤ y → |m0Sum y| ≤ C₀ * (Real.log y) ^ (-(B + 4))) :
    |typeIS0 N U Z| ≤ C * L ^ (-B) := by
  have hsplit_U : Finset.Icc 1 U = Finset.Icc 1 E ∪ Finset.Ioc E U := by
    ext e; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj_U : Disjoint (Finset.Icc 1 E) (Finset.Ioc E U) := by
    rw [Finset.disjoint_left]; intro e h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hS0_conv, hsplit_U, Finset.sum_union hdisj_U]
  have hlo : |∑ e ∈ Finset.Icc 1 E, (gFun N Z e / (e : ℝ)) * m0Sum ((U : ℝ) / (e : ℝ))| ≤
      K_rk * 20 ^ (B + 4) * C₀ * L ^ (-B) := by
    have h1 : |∑ e ∈ Finset.Icc 1 E, (gFun N Z e / (e : ℝ)) * m0Sum ((U : ℝ) / (e : ℝ))| ≤
        (C₀ * 20 ^ (B + 4) * L ^ (-(B + 4))) * ∑ e ∈ Finset.Icc 1 E, |gFun N Z e| / (e : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun e he => ?_))
      have hUe := hUe_lo e he
      have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp he).1
      have hm0e : |m0Sum ((U : ℝ) / (e : ℝ))| ≤ C₀ * 20 ^ (B + 4) * L ^ (-(B + 4)) := by
        calc |m0Sum ((U : ℝ) / (e : ℝ))|
            ≤ C₀ * (Real.log ((U : ℝ) / (e : ℝ))) ^ (-(B + 4)) := hm0 _ hUe.1
          _ ≤ C₀ * (20 ^ (B + 4) * L ^ (-(B + 4))) := mul_le_mul_of_nonneg_left hUe.2.2 hC₀_nn
          _ = C₀ * 20 ^ (B + 4) * L ^ (-(B + 4)) := by ring
      rw [abs_mul, abs_div, abs_of_pos he_pos, mul_comm (|gFun N Z e| / (e : ℝ))]
      exact mul_le_mul_of_nonneg_right hm0e (by positivity)
    have hpow : L ^ (-(B + 4)) * L ^ (2 : ℝ) ≤ L ^ (-B) := by
      rw [← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc _ ≤ (C₀ * 20 ^ (B + 4) * L ^ (-(B + 4))) * (K_rk * L ^ (2 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left hsum_g_lo (by positivity))
      _ = K_rk * 20 ^ (B + 4) * C₀ * (L ^ (-(B + 4)) * L ^ (2 : ℝ)) := by ring
      _ ≤ K_rk * 20 ^ (B + 4) * C₀ * L ^ (-B) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hhi : |∑ e ∈ Finset.Ioc E U, (gFun N Z e / (e : ℝ)) * m0Sum ((U : ℝ) / (e : ℝ))| ≤
      2 * K_rk * L ^ (-B) := by
    have h1 : |∑ e ∈ Finset.Ioc E U, (gFun N Z e / (e : ℝ)) * m0Sum ((U : ℝ) / (e : ℝ))| ≤
        (2 * L) * ∑ e ∈ Finset.Ioc E U, |gFun N Z e| / (e : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun e he => ?_))
      have he1 : 1 ≤ e := by have := (Finset.mem_Ioc.mp he).1; omega
      have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
      have heU : e ≤ U := (Finset.mem_Ioc.mp he).2
      have hUe1 : 1 ≤ (U : ℝ) / (e : ℝ) := (one_le_div he_pos).mpr (by exact_mod_cast heU)
      have hm0e : |m0Sum ((U : ℝ) / (e : ℝ))| ≤ 2 * L := by
        have hlog : Real.log ((U : ℝ) / (e : ℝ)) ≤ L :=
          (Real.log_le_log (by linarith) (div_le_self (le_of_lt hU_pos) (by exact_mod_cast he1))).trans hlogU_le
        linarith [m0Sum_abs_le hUe1]
      rw [abs_mul, abs_div, abs_of_pos he_pos, mul_comm (|gFun N Z e| / (e : ℝ))]
      exact mul_le_mul_of_nonneg_right hm0e (by positivity)
    have hpow : L * L ^ (-(B + 4)) ≤ L ^ (-B) := by
      conv_lhs => arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc _ ≤ (2 * L) * (K_rk * L ^ (-(B + 4))) := h1.trans (mul_le_mul_of_nonneg_left hsum_g_hi (by positivity))
      _ = 2 * K_rk * (L * L ^ (-(B + 4))) := by ring
      _ ≤ 2 * K_rk * L ^ (-B) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have htri := abs_add_le
    (∑ e ∈ Finset.Icc 1 E, (gFun N Z e / (e : ℝ)) * m0Sum ((U : ℝ) / (e : ℝ)))
    (∑ e ∈ Finset.Ioc E U, (gFun N Z e / (e : ℝ)) * m0Sum ((U : ℝ) / (e : ℝ)))
  have hsum_bd : K_rk * 20 ^ (B + 4) * C₀ * L ^ (-B) + 2 * K_rk * L ^ (-B) ≤ C * L ^ (-B) := by
    have : K_rk * 20 ^ (B + 4) * C₀ * L ^ (-B) + 2 * K_rk * L ^ (-B) =
        (K_rk * 20 ^ (B + 4) * C₀ + 2 * K_rk) * L ^ (-B) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (le_of_lt hL_pos) _)
  exact htri.trans (by linarith)

/-- Helper combining the `S₁` pieces of `aquila_lemma46_S0_S1` so each proof stays well under 200k heartbeats. -/
private lemma aquila_lemma46_S1_combine {N U E : ℕ} {Z L B C₀ C₁ K_rk C : ℝ}
    (hL_pos : 0 < L) (hL1 : 1 ≤ L) (hU_pos : (0 : ℝ) < (U : ℝ)) (hlogU_le : Real.log (U : ℝ) ≤ L)
    (hE_le_U : E ≤ U) (hC₀_nn : 0 ≤ C₀) (hC₁_nn : 0 ≤ C₁) (hK_nn : 0 ≤ K_rk)
    (hC_ge : K_rk * 20 ^ (B + 4) * (C₀ + C₁) + 6 * K_rk + K_rk ≤ C)
    (hS1_conv : typeIS1 N U Z = ∑ e ∈ Finset.Icc 1 U,
      (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + m1Sum ((U : ℝ) / (e : ℝ))))
    (hsum_g_lo : (∑ e ∈ Finset.Icc 1 E, |gFun N Z e| / (e : ℝ)) ≤ K_rk * L ^ (2 : ℝ))
    (hsum_g_hi : (∑ e ∈ Finset.Ioc E U, |gFun N Z e| / (e : ℝ)) ≤ K_rk * L ^ (-(B + 4)))
    (hUe_lo : ∀ e ∈ Finset.Icc 1 E,
      2 ≤ (U : ℝ) / (e : ℝ) ∧ L / 20 ≤ Real.log ((U : ℝ) / (e : ℝ)) ∧
      (Real.log ((U : ℝ) / (e : ℝ))) ^ (-(B + 4)) ≤ 20 ^ (B + 4) * L ^ (-(B + 4)))
    (hm0 : ∀ y : ℝ, 2 ≤ y → |m0Sum y| ≤ C₀ * (Real.log y) ^ (-(B + 4)))
    (hm1 : ∀ y : ℝ, 2 ≤ y → |m1Sum y + 1| ≤ C₁ * (Real.log y) ^ (-(B + 4)))
    (heul : |(∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) - singularSeries N / sieveFactorZ Z N| ≤
      K_rk * L ^ (-B)) :
    |typeIS1 N U Z + singularSeries N / sieveFactorZ Z N| ≤ C * L ^ (-B) := by
  have hsplit_U : Finset.Icc 1 U = Finset.Icc 1 E ∪ Finset.Ioc E U := by
    ext e; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj_U : Disjoint (Finset.Icc 1 E) (Finset.Ioc E U) := by
    rw [Finset.disjoint_left]; intro e h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hS1_conv, hsplit_U, Finset.sum_union hdisj_U]
  have hrew :
      (∑ e ∈ Finset.Icc 1 E, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + m1Sum ((U : ℝ) / (e : ℝ)))) +
        (∑ e ∈ Finset.Ioc E U, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + m1Sum ((U : ℝ) / (e : ℝ)))) +
        singularSeries N / sieveFactorZ Z N =
      (∑ e ∈ Finset.Icc 1 E, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + (m1Sum ((U : ℝ) / (e : ℝ)) + 1))) +
        (∑ e ∈ Finset.Ioc E U, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + m1Sum ((U : ℝ) / (e : ℝ)))) -
        ((∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) - singularSeries N / sieveFactorZ Z N) := by
    have h1 : (∑ e ∈ Finset.Icc 1 E, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + (m1Sum ((U : ℝ) / (e : ℝ)) + 1))) =
        (∑ e ∈ Finset.Icc 1 E, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + m1Sum ((U : ℝ) / (e : ℝ)))) +
        ∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    linarith
  rw [hrew]
  have hlo : |∑ e ∈ Finset.Icc 1 E, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + (m1Sum ((U : ℝ) / (e : ℝ)) + 1))| ≤
      K_rk * 20 ^ (B + 4) * (C₀ + C₁) * L ^ (-B) := by
    have h1 : |∑ e ∈ Finset.Icc 1 E, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + (m1Sum ((U : ℝ) / (e : ℝ)) + 1))| ≤
        ((C₀ + C₁) * 20 ^ (B + 4) * L ^ (-(B + 3))) * ∑ e ∈ Finset.Icc 1 E, |gFun N Z e| / (e : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun e he => ?_))
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
      have he_le_U : e ≤ U := (Finset.mem_Icc.mp he).2.trans hE_le_U
      have hUe := hUe_lo e he
      have hloge_le : Real.log (e : ℝ) ≤ L :=
        (Real.log_le_log he_pos (by exact_mod_cast he_le_U)).trans hlogU_le
      have hloge_nn : 0 ≤ Real.log (e : ℝ) := Real.log_nonneg (by exact_mod_cast he1)
      have hm0e : |Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ))| ≤ C₀ * 20 ^ (B + 4) * L ^ (-(B + 3)) := by
        rw [abs_mul, abs_of_nonneg hloge_nn]
        have hpow : L * L ^ (-(B + 4)) = L ^ (-(B + 3)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]; congr 1; ring
        calc Real.log (e : ℝ) * |m0Sum ((U : ℝ) / (e : ℝ))|
            ≤ L * (C₀ * (20 ^ (B + 4) * L ^ (-(B + 4)))) :=
              mul_le_mul hloge_le ((hm0 _ hUe.1).trans (mul_le_mul_of_nonneg_left hUe.2.2 hC₀_nn)) (abs_nonneg _) (le_of_lt hL_pos)
          _ = C₀ * 20 ^ (B + 4) * (L * L ^ (-(B + 4))) := by ring
          _ = C₀ * 20 ^ (B + 4) * L ^ (-(B + 3)) := by rw [hpow]
      have hm1e : |m1Sum ((U : ℝ) / (e : ℝ)) + 1| ≤ C₁ * 20 ^ (B + 4) * L ^ (-(B + 3)) := by
        have hpow : L ^ (-(B + 4)) ≤ L ^ (-(B + 3)) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        calc |m1Sum ((U : ℝ) / (e : ℝ)) + 1|
            ≤ C₁ * (20 ^ (B + 4) * L ^ (-(B + 4))) :=
              (hm1 _ hUe.1).trans (mul_le_mul_of_nonneg_left hUe.2.2 hC₁_nn)
          _ = C₁ * 20 ^ (B + 4) * L ^ (-(B + 4)) := by ring
          _ ≤ C₁ * 20 ^ (B + 4) * L ^ (-(B + 3)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      have htot : |Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + (m1Sum ((U : ℝ) / (e : ℝ)) + 1)| ≤
          (C₀ + C₁) * 20 ^ (B + 4) * L ^ (-(B + 3)) := by
        have htri := abs_add_le (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ))) (m1Sum ((U : ℝ) / (e : ℝ)) + 1)
        have hadd : C₀ * 20 ^ (B + 4) * L ^ (-(B + 3)) + C₁ * 20 ^ (B + 4) * L ^ (-(B + 3)) =
            (C₀ + C₁) * 20 ^ (B + 4) * L ^ (-(B + 3)) := by ring
        linarith
      rw [abs_mul, abs_div, abs_of_pos he_pos, mul_comm (|gFun N Z e| / (e : ℝ))]
      exact mul_le_mul_of_nonneg_right htot (by positivity)
    have hpow : L ^ (-(B + 3)) * L ^ (2 : ℝ) ≤ L ^ (-B) := by
      rw [← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc _ ≤ ((C₀ + C₁) * 20 ^ (B + 4) * L ^ (-(B + 3))) * (K_rk * L ^ (2 : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left hsum_g_lo (by positivity))
      _ = K_rk * 20 ^ (B + 4) * (C₀ + C₁) * (L ^ (-(B + 3)) * L ^ (2 : ℝ)) := by ring
      _ ≤ K_rk * 20 ^ (B + 4) * (C₀ + C₁) * L ^ (-B) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hhi : |∑ e ∈ Finset.Ioc E U, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + m1Sum ((U : ℝ) / (e : ℝ)))| ≤
      6 * K_rk * L ^ (-B) := by
    have h1 : |∑ e ∈ Finset.Ioc E U, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + m1Sum ((U : ℝ) / (e : ℝ)))| ≤
        (6 * L ^ (2 : ℝ)) * ∑ e ∈ Finset.Ioc E U, |gFun N Z e| / (e : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun e he => ?_))
      have he1 : 1 ≤ e := by have := (Finset.mem_Ioc.mp he).1; omega
      have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
      have heU : e ≤ U := (Finset.mem_Ioc.mp he).2
      have hUe1 : 1 ≤ (U : ℝ) / (e : ℝ) := (one_le_div he_pos).mpr (by exact_mod_cast heU)
      have hloge_le : Real.log (e : ℝ) ≤ L := (Real.log_le_log he_pos (by exact_mod_cast heU)).trans hlogU_le
      have hloge_nn : 0 ≤ Real.log (e : ℝ) := Real.log_nonneg (by exact_mod_cast he1)
      have hlogUe_le : Real.log ((U : ℝ) / (e : ℝ)) ≤ L :=
        (Real.log_le_log (by linarith) (div_le_self (le_of_lt hU_pos) (by exact_mod_cast he1))).trans hlogU_le
      have hlogUe_nn : 0 ≤ Real.log ((U : ℝ) / (e : ℝ)) := Real.log_nonneg hUe1
      have hm0e : |Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ))| ≤ 2 * L ^ (2 : ℝ) := by
        rw [abs_mul, abs_of_nonneg hloge_nn, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hm0' : |m0Sum ((U : ℝ) / (e : ℝ))| ≤ 2 * L := by linarith [m0Sum_abs_le hUe1]
        nlinarith [mul_le_mul hloge_le hm0' (abs_nonneg _) (le_of_lt hL_pos)]
      have hm1e : |m1Sum ((U : ℝ) / (e : ℝ))| ≤ 4 * L ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h1' := m1Sum_abs_le hUe1
        have hsq : (1 + Real.log ((U : ℝ) / (e : ℝ))) ^ 2 ≤ (2 * L) ^ 2 := sq_le_sq' (by linarith) (by linarith)
        nlinarith
      have htot : |Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + m1Sum ((U : ℝ) / (e : ℝ))| ≤ 6 * L ^ (2 : ℝ) := by
        have htri := abs_add_le (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ))) (m1Sum ((U : ℝ) / (e : ℝ)))
        linarith
      rw [abs_mul, abs_div, abs_of_pos he_pos, mul_comm (|gFun N Z e| / (e : ℝ))]
      exact mul_le_mul_of_nonneg_right htot (by positivity)
    have hpow : L ^ (2 : ℝ) * L ^ (-(B + 4)) ≤ L ^ (-B) := by
      rw [← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc _ ≤ (6 * L ^ (2 : ℝ)) * (K_rk * L ^ (-(B + 4))) := h1.trans (mul_le_mul_of_nonneg_left hsum_g_hi (by positivity))
      _ = 6 * K_rk * (L ^ (2 : ℝ) * L ^ (-(B + 4))) := by ring
      _ ≤ 6 * K_rk * L ^ (-B) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have htri1 := abs_sub
    ((∑ e ∈ Finset.Icc 1 E, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + (m1Sum ((U : ℝ) / (e : ℝ)) + 1))) +
      (∑ e ∈ Finset.Ioc E U, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + m1Sum ((U : ℝ) / (e : ℝ)))))
    ((∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) - singularSeries N / sieveFactorZ Z N)
  have htri2 := abs_add_le
    (∑ e ∈ Finset.Icc 1 E, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + (m1Sum ((U : ℝ) / (e : ℝ)) + 1)))
    (∑ e ∈ Finset.Ioc E U, (gFun N Z e / (e : ℝ)) * (Real.log (e : ℝ) * m0Sum ((U : ℝ) / (e : ℝ)) + m1Sum ((U : ℝ) / (e : ℝ))))
  have hsum_bd : K_rk * 20 ^ (B + 4) * (C₀ + C₁) * L ^ (-B) + 6 * K_rk * L ^ (-B) + K_rk * L ^ (-B) ≤
      C * L ^ (-B) := by
    have : K_rk * 20 ^ (B + 4) * (C₀ + C₁) * L ^ (-B) + 6 * K_rk * L ^ (-B) + K_rk * L ^ (-B) =
        (K_rk * 20 ^ (B + 4) * (C₀ + C₁) + 6 * K_rk + K_rk) * L ^ (-B) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (le_of_lt hL_pos) _)
  linarith

/-- **Aquila Lemma 4.6 (`S₀` and `S₁`):** derived 100% from `MobiusPNTBound`!
For every `B > 0`, there exist `C ≥ 0` and `L₀ ≥ 2` such that for every even `N ≥ 2` and
`x, L` with `L₀ ≤ L`, `Real.exp L ≤ x`, `Real.log x ≤ 2 * L`, `Real.log (N : ℝ) ≤ 2 * L`,
`U = omega27U x`, and `Z = omega27Z L`:
`|typeIS0 N U Z| ≤ C * L ^ (-B)` and `|typeIS1 N U Z + singularSeries N / sieveFactorZ Z N| ≤ C * L ^ (-B)`. -/
theorem aquila_lemma46_S0_S1 (hPNT : MobiusPNTBound) {B : ℝ} (hB : 0 < B) :
    ∃ (C L₀ : ℝ), 0 ≤ C ∧ 2 ≤ L₀ ∧
      ∀ {N : ℕ}, 2 ≤ N → Even N → ∀ {x L : ℝ},
        L₀ ≤ L → Real.exp L ≤ x → Real.log x ≤ 2 * L → Real.log (N : ℝ) ≤ 2 * L →
        |typeIS0 N (omega27U x) (omega27Z L)| ≤ C * L ^ (-B) ∧
        |typeIS1 N (omega27U x) (omega27Z L) +
          singularSeries N / sieveFactorZ (omega27Z L) N| ≤ C * L ^ (-B) := by
  obtain ⟨C₀, hC₀_nn, hm0⟩ := mobius_m0_bound hPNT (B := B + 4) (by linarith)
  obtain ⟨C₁, hC₁_nn, hm1⟩ := mobius_m1_bound hPNT (B := B + 4) (by linarith)
  obtain ⟨L_exp1, _, hL_exp1⟩ := exists_exp_neg_rpow_le_rpow_neg (c := (1 : ℝ) / 20) (α := (0.76 : ℝ))
    (by norm_num) (by norm_num) (B + 6)
  obtain ⟨L_exp2, _, hL_exp2⟩ := exists_exp_neg_rpow_le_rpow_neg (c := (1 : ℝ) / 2) (α := (0.24 : ℝ))
    (by norm_num) (by norm_num) 2
  let L₀ : ℝ := max (max L_exp1 L_exp2) (max 10000 (4 ^ (5 : ℕ)))
  have hL₀_2 : 2 ≤ L₀ := le_trans (by norm_num) ((le_max_left _ _).trans (le_max_right _ _))
  let K_rk : ℝ := Real.exp 100
  let C : ℝ := K_rk * (20 ^ (B + 4) * (2 * C₀ + C₁) + 20)
  refine ⟨C, L₀, by positivity, hL₀_2, ?_⟩
  intro N hN2 hNeven x L hL hx_exp hlogx hlogN
  have hL_10000 : 10000 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos L) hx_exp
  set Z : ℝ := omega27Z L
  set U : ℕ := omega27U x
  set σ : ℝ := L ^ (-(0.24 : ℝ))
  have hL024_ge4 : (4 : ℝ) ≤ L ^ (0.24 : ℝ) := by
    have h1 : (4 : ℝ) ^ (5 : ℕ) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
    have hr := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 0.24)
    rw [← Real.rpow_natCast (4 : ℝ) 5, ← Real.rpow_mul (by norm_num)] at hr
    have h41 : (4 : ℝ) ^ (1 : ℝ) ≤ (4 : ℝ) ^ ((5 : ℝ) * 0.24) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h41; exact h41.trans hr
  have hZ_ge10 : 10 ≤ Z := by
    unfold Z omega27Z
    have h1 : (10 : ℝ) ≤ Real.exp 4 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hp4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
      rw [h4]; norm_num at hp4; linarith
    exact h1.trans (Real.exp_le_exp.mpr hL024_ge4)
  have hlogZ : Real.log Z = L ^ (0.24 : ℝ) := Real.log_exp _
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hL_pos _
  have hσ_eq : σ = 1 / Real.log Z := by
    dsimp only [σ]; rw [hlogZ, Real.rpow_neg (le_of_lt hL_pos), one_div]
  have hσ_half : σ ≤ 1 / 4 := by
    rw [hσ_eq, hlogZ, one_div, one_div]; exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr hL024_ge4
  have hωN : (N.primeFactors.card : ℝ) * Z ^ (-(1 : ℝ) / 2) ≤ 1 := by
    have hcard : (N.primeFactors.card : ℝ) ≤ 4 * L := by
      linarith [primeFactors_card_le_two_log (by omega : 1 ≤ N)]
    have hZneg : Z ^ (-(1 : ℝ) / 2) = Real.exp (-((1 : ℝ) / 2 * L ^ (0.24 : ℝ))) := by
      unfold Z omega27Z; rw [← Real.exp_mul]; congr 1; ring
    have h2 := hL_exp2 L (((le_max_right L_exp1 L_exp2).trans (le_max_left _ _)).trans hL)
    rw [hZneg]
    calc (N.primeFactors.card : ℝ) * Real.exp (-((1 : ℝ) / 2 * L ^ (0.24 : ℝ)))
        ≤ (4 * L) * L ^ (-(2 : ℝ)) := mul_le_mul hcard h2 (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = 4 / L := by
          rw [Real.rpow_neg (le_of_lt hL_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [ne_of_gt hL_pos]
      _ ≤ 1 := by rw [div_le_one hL_pos]; linarith
  have hU_ge_exp : Real.exp (L / 6) ≤ (U : ℝ) := by
    have hx15 : Real.exp (L / 5) ≤ x ^ ((1 : ℝ) / 5) := by
      have h1 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos L)) hx_exp (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.exp_mul] at h1; simpa [div_eq_mul_inv] using h1
    have hU_gt : Real.exp (L / 5) - 1 < (U : ℝ) := by
      dsimp only [U, omega27U]
      have := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 5)); linarith
    have hgap : Real.exp (L / 6) + 1 ≤ Real.exp (L / 5) := by
      have h1 : Real.exp (L / 30) ≥ 2 := by linarith [Real.add_one_le_exp (L / 30)]
      have h2 : Real.exp (L / 5) = Real.exp (L / 6) * Real.exp (L / 30) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : (1 : ℝ) ≤ Real.exp (L / 6) := Real.one_le_exp (by linarith)
      nlinarith
    linarith
  have hU_pos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hU_ge_exp
  have hlogU_le : Real.log (U : ℝ) ≤ L := by
    have hU_le_x : (U : ℝ) ≤ x ^ ((1 : ℝ) / 5) := Nat.floor_le (Real.rpow_nonneg (le_of_lt hx_pos) _)
    have h1 := Real.log_le_log hU_pos hU_le_x
    rw [Real.log_rpow hx_pos] at h1; linarith
  set E : ℕ := Nat.floor (Real.sqrt (U : ℝ))
  have hE_ge_exp : Real.exp (L / 15) ≤ (E : ℝ) := by
    have hsqrt_ge : Real.exp (L / 12) ≤ Real.sqrt (U : ℝ) := by
      rw [Real.le_sqrt (le_of_lt (Real.exp_pos _)) (le_of_lt hU_pos), sq, ← Real.exp_add]
      have : L / 12 + L / 12 = L / 6 := by ring
      rw [this]; exact hU_ge_exp
    have hE_gt : Real.exp (L / 12) - 1 < (E : ℝ) := by
      dsimp only [E]
      have := Nat.lt_floor_add_one (Real.sqrt (U : ℝ)); linarith
    have hgap : Real.exp (L / 15) + 1 ≤ Real.exp (L / 12) := by
      have h1 : Real.exp (L / 60) ≥ 2 := by linarith [Real.add_one_le_exp (L / 60)]
      have h2 : Real.exp (L / 12) = Real.exp (L / 15) * Real.exp (L / 60) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : (1 : ℝ) ≤ Real.exp (L / 15) := Real.one_le_exp (by linarith)
      nlinarith
    linarith
  have hE1 : 1 ≤ E := by
    have : (1 : ℝ) ≤ Real.exp (L / 15) := Real.one_le_exp (by linarith)
    exact_mod_cast (this.trans hE_ge_exp)
  have hE_le_U : E ≤ U := by
    have h1 : (E : ℝ) ≤ Real.sqrt (U : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (U : ℝ) ≤ (U : ℝ) := by
      rw [Real.sqrt_le_left (le_of_lt hU_pos)]
      have : (1 : ℝ) ≤ (U : ℝ) := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ L / 6)]
      nlinarith
    exact_mod_cast (h1.trans h2)
  have hE_negσ : (E : ℝ) ^ (-σ) ≤ L ^ (-(B + 6)) := by
    have h1 : (Real.exp (L / 15)) ^ (-σ) = Real.exp (-(L ^ (0.76 : ℝ) / 15)) := by
      rw [← Real.exp_mul]; congr 1; dsimp only [σ]
      have hmul : L * L ^ (-(0.24 : ℝ)) = L ^ (0.76 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL_pos]; norm_num
      linarith [show L / 15 * -L ^ (-(0.24 : ℝ)) = -(L * L ^ (-(0.24 : ℝ)) / 15) by ring]
    have hle1 : (E : ℝ) ^ (-σ) ≤ (Real.exp (L / 15)) ^ (-σ) := by
      rw [Real.rpow_neg (Nat.cast_nonneg E), Real.rpow_neg (le_of_lt (Real.exp_pos _))]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hE1) σ)
        (Real.rpow_pos_of_pos (Real.exp_pos _) σ)).mpr
        (Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) hE_ge_exp (le_of_lt hσ_pos))
    have hle2 : Real.exp (-(L ^ (0.76 : ℝ) / 15)) ≤ Real.exp (-((1 : ℝ) / 20 * L ^ (0.76 : ℝ))) :=
      Real.exp_le_exp.mpr (by have := Real.rpow_pos_of_pos hL_pos (0.76 : ℝ); linarith)
    exact hle1.trans (h1.symm ▸ hle2.trans (hL_exp1 L (((le_max_left L_exp1 L_exp2).trans (le_max_left _ _)).trans hL)))
  have hlogZ6_le : (Real.log Z) ^ 6 ≤ L ^ (2 : ℝ) := by
    rw [hlogZ, ← Real.rpow_natCast (L ^ (0.24 : ℝ)) 6, ← Real.rpow_mul (le_of_lt hL_pos)]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  -- Two basic Rankin consequences on `Icc 1 E` and `Ioc E U`:
  have hsum_g_all : (∑ e ∈ Finset.Icc 1 U, |gFun N Z e| / (e : ℝ)) ≤ K_rk * L ^ (2 : ℝ) := by
    have h1 : (∑ e ∈ Finset.Icc 1 U, |gFun N Z e| / (e : ℝ)) ≤
        ∑ e ∈ Finset.Icc 1 U, |gFun N Z e| / (e : ℝ) ^ (1 - σ) := by
      refine Finset.sum_le_sum (fun e he => ?_)
      have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp he).1
      have hpow : (e : ℝ) ^ (1 - σ) ≤ (e : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (e : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le he1 (by linarith)
      exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos (by linarith) _) hpow
    have hrk := rankin_gFun_finite_bound (by omega : 1 ≤ N) hZ_ge10 hσ_pos (le_of_eq hσ_eq) hσ_half hωN U
    exact h1.trans (hrk.trans (mul_le_mul_of_nonneg_left hlogZ6_le (by positivity)))
  have hsum_g_lo : (∑ e ∈ Finset.Icc 1 E, |gFun N Z e| / (e : ℝ)) ≤ K_rk * L ^ (2 : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp he).1,
      (Finset.mem_Icc.mp he).2.trans hE_le_U⟩) (fun _ _ _ => by positivity)).trans hsum_g_all
  have hsum_g_hi : (∑ e ∈ Finset.Ioc E U, |gFun N Z e| / (e : ℝ)) ≤ K_rk * L ^ (-(B + 4)) := by
    have h1 : (∑ e ∈ Finset.Ioc E U, |gFun N Z e| / (e : ℝ)) ≤
        (E : ℝ) ^ (-σ) * ∑ e ∈ Finset.Icc 1 U, |gFun N Z e| / (e : ℝ) ^ (1 - σ) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum (fun e he => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp he).1; omega,
          (Finset.mem_Ioc.mp he).2⟩) (fun _ _ _ => by positivity))
      have he_gt : E < e := (Finset.mem_Ioc.mp he).1
      have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
      have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE1
      have hpow_le : (e : ℝ) ^ (-σ) ≤ (E : ℝ) ^ (-σ) := by
        rw [Real.rpow_neg (le_of_lt he_pos), Real.rpow_neg (le_of_lt hE_pos)]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos he_pos σ) (Real.rpow_pos_of_pos hE_pos σ)).mpr
          (Real.rpow_le_rpow (le_of_lt hE_pos) (by exact_mod_cast le_of_lt he_gt) (le_of_lt hσ_pos))
      have he_split : (e : ℝ)⁻¹ = (e : ℝ) ^ (-σ) * ((e : ℝ) ^ (1 - σ))⁻¹ := by
        rw [← Real.rpow_neg (le_of_lt he_pos), ← Real.rpow_add he_pos, ← Real.rpow_neg_one (e : ℝ)]
        congr 1; ring
      calc |gFun N Z e| / (e : ℝ)
          = |gFun N Z e| * ((e : ℝ) ^ (-σ) * ((e : ℝ) ^ (1 - σ))⁻¹) := by rw [div_eq_mul_inv, he_split]
        _ ≤ |gFun N Z e| * ((E : ℝ) ^ (-σ) * ((e : ℝ) ^ (1 - σ))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (by positivity)) (abs_nonneg _)
        _ = (E : ℝ) ^ (-σ) * (|gFun N Z e| / (e : ℝ) ^ (1 - σ)) := by ring
    have hrk := (rankin_gFun_finite_bound (by omega : 1 ≤ N) hZ_ge10 hσ_pos (le_of_eq hσ_eq) hσ_half hωN U).trans
      (mul_le_mul_of_nonneg_left hlogZ6_le (by positivity))
    have hpow : L ^ (-(B + 6)) * L ^ (2 : ℝ) = L ^ (-(B + 4)) := by
      rw [← Real.rpow_add hL_pos]; congr 1; ring
    calc (∑ e ∈ Finset.Ioc E U, |gFun N Z e| / (e : ℝ))
        ≤ (E : ℝ) ^ (-σ) * (K_rk * L ^ (2 : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left hrk (Real.rpow_nonneg (Nat.cast_nonneg E) _))
      _ ≤ L ^ (-(B + 6)) * (K_rk * L ^ (2 : ℝ)) := mul_le_mul_of_nonneg_right hE_negσ (by positivity)
      _ = K_rk * (L ^ (-(B + 6)) * L ^ (2 : ℝ)) := by ring
      _ = K_rk * L ^ (-(B + 4)) := by rw [hpow]
  -- For `e ∈ Icc 1 E`, `U / e ≥ √U ≥ exp(L / 12) ≥ 2`, so `log(U/e) ≥ L / 12 ≥ L / 20`!
  have hUe_lo : ∀ e ∈ Finset.Icc 1 E,
      2 ≤ (U : ℝ) / (e : ℝ) ∧ L / 20 ≤ Real.log ((U : ℝ) / (e : ℝ)) ∧
      (Real.log ((U : ℝ) / (e : ℝ))) ^ (-(B + 4)) ≤ 20 ^ (B + 4) * L ^ (-(B + 4)) := by
    intro e he
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp he).1
    have he_le : (e : ℝ) ≤ Real.sqrt (U : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp he).2).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hUe_ge_sqrt : Real.sqrt (U : ℝ) ≤ (U : ℝ) / (e : ℝ) := by
      rw [le_div_iff₀ he_pos]
      calc Real.sqrt (U : ℝ) * (e : ℝ) ≤ Real.sqrt (U : ℝ) * Real.sqrt (U : ℝ) :=
            mul_le_mul_of_nonneg_left he_le (Real.sqrt_nonneg _)
        _ = (U : ℝ) := Real.mul_self_sqrt (le_of_lt hU_pos)
    have hsqrt_ge : Real.exp (L / 12) ≤ Real.sqrt (U : ℝ) := by
      rw [Real.le_sqrt (le_of_lt (Real.exp_pos _)) (le_of_lt hU_pos), sq, ← Real.exp_add]
      have : L / 12 + L / 12 = L / 6 := by ring
      rw [this]; exact hU_ge_exp
    have hge2 : (2 : ℝ) ≤ (U : ℝ) / (e : ℝ) := by
      have : (2 : ℝ) ≤ Real.exp (L / 12) := by linarith [Real.add_one_le_exp (L / 12)]
      linarith
    have hlog_ge : L / 20 ≤ Real.log ((U : ℝ) / (e : ℝ)) := by
      have h1 := Real.log_le_log (Real.exp_pos _) (hsqrt_ge.trans hUe_ge_sqrt)
      rw [Real.log_exp] at h1; linarith
    have hpow : (Real.log ((U : ℝ) / (e : ℝ))) ^ (-(B + 4)) ≤ 20 ^ (B + 4) * L ^ (-(B + 4)) := by
      have hpos1 : 0 < L / 20 := by linarith
      have hpos2 : 0 < Real.log ((U : ℝ) / (e : ℝ)) := lt_of_lt_of_le hpos1 hlog_ge
      rw [Real.rpow_neg (le_of_lt hpos2), Real.rpow_neg (le_of_lt hL_pos)]
      have hinv := (inv_le_inv₀ (Real.rpow_pos_of_pos hpos2 _) (Real.rpow_pos_of_pos hpos1 _)).mpr
        (Real.rpow_le_rpow (le_of_lt hpos1) hlog_ge (by linarith : 0 ≤ B + 4))
      have heq : ((L / 20) ^ (B + 4))⁻¹ = 20 ^ (B + 4) * (L ^ (B + 4))⁻¹ := by
        rw [Real.div_rpow (le_of_lt hL_pos) (by norm_num), inv_div, div_eq_mul_inv]
      rwa [heq] at hinv
    exact ⟨hge2, hlog_ge, hpow⟩
  obtain ⟨hS0_conv, hS1_conv⟩ := typeIS0_typeIS1_convolution N U Z
  refine ⟨?_, ?_⟩
  · -- Bound `|S₀|` via `aquila_lemma46_S0_combine`:
    have hC_ge : K_rk * 20 ^ (B + 4) * C₀ + 2 * K_rk ≤ C := by
      have h1 : 0 ≤ K_rk * 20 ^ (B + 4) * (C₀ + C₁) := by positivity
      have h2 : 0 ≤ K_rk := by positivity
      dsimp only [C]; linarith
    exact aquila_lemma46_S0_combine hL_pos hL1 hU_pos hlogU_le hC₀_nn (by positivity)
      hC_ge hS0_conv hsum_g_lo hsum_g_hi hE_le_U hUe_lo hm0
  · -- Bound `|S₁ + singularSeries N / sieveFactorZ Z N|` via `aquila_lemma46_S1_combine`:
    have heul : |(∑ e ∈ Finset.Icc 1 E, gFun N Z e / (e : ℝ)) - singularSeries N / sieveFactorZ Z N| ≤
        K_rk * L ^ (-B) := by
      have h1 := gFun_euler_approx hN2 hNeven hE1 hZ_ge10 hσ_pos (le_of_eq hσ_eq) hσ_half hωN
      have hpow : L ^ (2 : ℝ) * L ^ (-(B + 6)) ≤ L ^ (-B) := by
        rw [← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc _ ≤ K_rk * (Real.log Z) ^ 6 * (E : ℝ) ^ (-σ) := h1
        _ ≤ K_rk * L ^ (2 : ℝ) * L ^ (-(B + 6)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlogZ6_le (by positivity)) hE_negσ
              (Real.rpow_nonneg (Nat.cast_nonneg E) _) (by positivity)
        _ = K_rk * (L ^ (2 : ℝ) * L ^ (-(B + 6))) := by ring
        _ ≤ K_rk * L ^ (-B) := mul_le_mul_of_nonneg_left hpow (by positivity)
    have hC_ge : K_rk * 20 ^ (B + 4) * (C₀ + C₁) + 6 * K_rk + K_rk ≤ C := by
      have h1 : 0 ≤ K_rk * 20 ^ (B + 4) * C₀ := by positivity
      have h2 : 0 ≤ K_rk := by positivity
      dsimp only [C]; linarith
    exact aquila_lemma46_S1_combine hL_pos hL1 hU_pos hlogU_le hE_le_U hC₀_nn hC₁_nn (by positivity)
      hC_ge hS1_conv hsum_g_lo hsum_g_hi hUe_lo hm0 hm1 heul

end BonferroniAndLemma46

/-! ## Section 3: Type I Progression Evaluation & Proposition 6.1(2) -/

section TypeIProgressionAndEstimate

/-- Elementary symmetric power-sum inequality:
`k! * ∑_{T ∈ S.powersetCard k} ∏_{p ∈ T} f p ≤ (∑_{p ∈ S} f p) ^ k` for nonnegative `f`. -/
private lemma powersetCard_prod_sum_le (S : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ p ∈ S, 0 ≤ f p) (k : ℕ) :
    ((Nat.factorial k : ℕ) : ℝ) * (∑ T ∈ S.powersetCard k, ∏ p ∈ T, f p) ≤ (∑ p ∈ S, f p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * (∑ T ∈ S.powersetCard (k + 1), ∏ q ∈ T, f q) ≤
        (∑ p ∈ S, f p) * (∑ T' ∈ S.powersetCard k, ∏ q ∈ T', f q) := by
      have hLHS : ((k + 1 : ℕ) : ℝ) * (∑ T ∈ S.powersetCard (k + 1), ∏ q ∈ T, f q) =
          ∑ T ∈ S.powersetCard (k + 1), ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hcard : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
        have hconst : (∑ _p ∈ T, ∏ q ∈ T, f q) = ((k + 1 : ℕ) : ℝ) * ∏ q ∈ T, f q := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
        rw [← hconst]
        refine Finset.sum_congr rfl (fun p hp => (Finset.mul_prod_erase T f hp).symm)
      have hswap : (∑ T ∈ S.powersetCard (k + 1), ∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q) =
          ∑ p ∈ S, f p * ∑ T ∈ (S.powersetCard (k + 1)).filter (p ∈ ·), ∏ q ∈ T.erase p, f q := by
        have h1 : ∀ T ∈ S.powersetCard (k + 1),
            (∑ p ∈ T, f p * ∏ q ∈ T.erase p, f q) =
            ∑ p ∈ S, if p ∈ T then f p * ∏ q ∈ T.erase p, f q else 0 := fun T hT => by
          rw [← Finset.sum_subset (Finset.mem_powersetCard.mp hT).1]
          · exact Finset.sum_congr rfl (fun p hp => (if_pos hp).symm)
          · intro p _ hnot; exact if_neg hnot
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [← Finset.sum_filter, Finset.mul_sum]
      rw [hLHS, hswap, Finset.sum_mul]
      refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left ?_ (hf p hp))
      have hinj : Set.InjOn (fun T : Finset ℕ => T.erase p)
          (((S.powersetCard (k + 1)).filter (p ∈ ·)) : Set (Finset ℕ)) := by
        intro T₁ h₁ T₂ h₂ heq
        dsimp only at heq
        have hp₁ : p ∈ T₁ := (Finset.mem_filter.mp h₁).2
        have hp₂ : p ∈ T₂ := (Finset.mem_filter.mp h₂).2
        rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, heq]
      have hsub : ((S.powersetCard (k + 1)).filter (p ∈ ·)).image (fun T => T.erase p) ⊆ S.powersetCard k := by
        intro T' hT'
        rcases Finset.mem_image.mp hT' with ⟨T, hT, rfl⟩
        rcases Finset.mem_filter.mp hT with ⟨hTpc, hpT⟩
        rcases Finset.mem_powersetCard.mp hTpc with ⟨hTS, hTcard⟩
        exact Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset p T).trans hTS,
          by rw [Finset.card_erase_of_mem hpT, hTcard]; omega⟩
      calc (∑ T ∈ (S.powersetCard (k + 1)).filter (p ∈ ·), ∏ q ∈ T.erase p, f q)
          = ∑ T' ∈ ((S.powersetCard (k + 1)).filter (p ∈ ·)).image (fun T => T.erase p), ∏ q ∈ T', f q :=
            (Finset.sum_image (f := fun T' => ∏ q ∈ T', f q) (fun a ha b hb h => hinj ha hb h)).symm
        _ ≤ ∑ T' ∈ S.powersetCard k, ∏ q ∈ T', f q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun T' hT' _ =>
              Finset.prod_nonneg (fun q hq => hf q ((Finset.mem_powersetCard.mp hT').1 hq)))
    have hfac_cast : ((Nat.factorial (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((Nat.factorial k : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac_cast, mul_assoc, pow_succ']
    calc ((k + 1 : ℕ) : ℝ) * (((Nat.factorial k : ℕ) : ℝ) * ∑ T ∈ S.powersetCard (k + 1), ∏ q ∈ T, f q)
        = ((Nat.factorial k : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ T ∈ S.powersetCard (k + 1), ∏ q ∈ T, f q) := by ring
      _ ≤ ((Nat.factorial k : ℕ) : ℝ) * ((∑ p ∈ S, f p) * ∑ T' ∈ S.powersetCard k, ∏ q ∈ T', f q) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ p ∈ S, f p) * (((Nat.factorial k : ℕ) : ℝ) * ∑ T' ∈ S.powersetCard k, ∏ q ∈ T', f q) := by ring
      _ ≤ (∑ p ∈ S, f p) * (∑ p ∈ S, f p) ^ k :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)

/-- Exact divisor-sum truncation bounds for a squarefree product of primes `P_S = ∏_{p ∈ S} p`:
for any nonnegative weight `w : ℕ → ℝ` with `M_S = ∑_{p ∈ S} w p` and cutoff `R : ℕ`:
1. The `(R + 1)`-level Bonferroni sum is `≤ 4^(-(R+1)) * exp(4 * M_S)`.
2. Truncating `∏_{p ∈ S} (1 - w p)` to `ω(r) ≤ R` has error `≤ 2 * 4^(-(R+1)) * exp(4 * M_S)`. -/
private lemma squarefree_prod_truncation_bounds (S : Finset ℕ) (hS_pr : ∀ p ∈ S, Nat.Prime p)
    {w : ℕ → ℝ} (hw : ∀ p ∈ S, 0 ≤ w p) (R : ℕ) :
    let P_S : ℕ := ∏ p ∈ S, p
    let M_S : ℝ := ∑ p ∈ S, w p
    (∑ r ∈ P_S.divisors.filter (fun r => r.primeFactors.card = R + 1), ∏ p ∈ r.primeFactors, w p) ≤
      ((4 : ℝ) ^ (R + 1))⁻¹ * Real.exp (4 * M_S) ∧
    |(∏ p ∈ S, (1 - w p)) -
      ∑ r ∈ P_S.divisors.filter (fun r => r.primeFactors.card ≤ R),
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) * ∏ p ∈ r.primeFactors, w p| ≤
      2 * ((4 : ℝ) ^ (R + 1))⁻¹ * Real.exp (4 * M_S) := by
  intro P_S M_S
  have hP_pos : 0 < P_S := Finset.prod_pos (fun p hp => (hS_pr p hp).pos)
  have hP_pf : P_S.primeFactors = S := by
    ext q; simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hq_dvd, _⟩
      rcases (Prime.dvd_finset_prod_iff hq.prime _).mp hq_dvd with ⟨p, hpS, hqp⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hS_pr p hpS)).mp hqp]
    · intro hqS
      exact ⟨hS_pr q hqS, Finset.dvd_prod_of_mem id hqS, Nat.ne_of_gt hP_pos⟩
  have hP_sq : Squarefree P_S := by
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) → Squarefree (∏ p ∈ T, p) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hp ih =>
        intro hpr
        rw [Finset.prod_insert hp, Nat.squarefree_mul_iff]
        have hp_pr := hpr p (Finset.mem_insert_self _ _)
        refine ⟨Nat.Coprime.prod_right (fun q hq => ?_), hp_pr.squarefree,
          ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))⟩
        exact (Nat.coprime_primes hp_pr (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hp (heq ▸ hq))
    exact haux S hS_pr
  have hprod_mem : ∀ T ∈ S.powerset, (∏ p ∈ T, p) ∈ P_S.divisors ∧
      (∏ p ∈ T, p).primeFactors = T ∧
      ((ArithmeticFunction.moebius (∏ p ∈ T, p) : ℤ) : ℝ) = (-1 : ℝ) ^ T.card := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hT_pr : ∀ p ∈ T, Nat.Prime p := fun p hp => hS_pr p (hTS hp)
    have hposT : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hT_pr p hp).pos)
    have hdvd : (∏ p ∈ T, p) ∣ P_S := Finset.prod_dvd_prod_of_subset T S id hTS
    have hpf : (∏ p ∈ T, p).primeFactors = T := by
      ext q; simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hq_dvd, _⟩
        rcases (Prime.dvd_finset_prod_iff hq.prime _).mp hq_dvd with ⟨p, hpT, hqp⟩
        rwa [(Nat.prime_dvd_prime_iff_eq hq (hT_pr p hpT)).mp hqp]
      · intro hqT; exact ⟨hT_pr q hqT, Finset.dvd_prod_of_mem id hqT, Nat.ne_of_gt hposT⟩
    have hlen : (∏ p ∈ T, p).primeFactorsList.length = T.card := by
      clear hT hTS hdvd hpf hposT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp]
        have hp_pr := hT_pr p (Finset.mem_insert_self _ _)
        have hne2 : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hT_pr q (Finset.mem_insert_of_mem hq)).ne_zero)
        rw [(Nat.perm_primeFactorsList_mul hp_pr.ne_zero hne2).length_eq, List.length_append,
            Nat.primeFactorsList_prime hp_pr, List.length_singleton,
            ih (fun q hq => hT_pr q (Finset.mem_insert_of_mem hq)), add_comm]
    have hmu : ((ArithmeticFunction.moebius (∏ p ∈ T, p) : ℤ) : ℝ) = (-1 : ℝ) ^ T.card := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree (hP_sq.squarefree_of_dvd hdvd),
          ArithmeticFunction.cardFactors_apply, hlen]; push_cast; rfl
    exact ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.ne_of_gt hP_pos⟩, hpf, hmu⟩
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
    intro T₁ h₁ T₂ h₂ heq; dsimp only at heq
    rw [← (hprod_mem T₁ h₁).2.1, ← (hprod_mem T₂ h₂).2.1, heq]
  have hbij : ∀ (P_card : ℕ → Prop) [DecidablePred P_card],
      P_S.divisors.filter (fun r => P_card r.primeFactors.card) =
        (S.powerset.filter (fun T => P_card T.card)).image (fun T => ∏ p ∈ T, p) := by
    intro P_card _; ext r
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨hrD, hPr⟩
      have hd := (Nat.mem_divisors.mp hrD).1
      have hsub : r.primeFactors ⊆ S := hP_pf ▸ Nat.primeFactors_mono hd (Nat.ne_of_gt hP_pos)
      exact ⟨r.primeFactors, ⟨hsub, hPr⟩, Nat.prod_primeFactors_of_squarefree (hP_sq.squarefree_of_dvd hd)⟩
    · rintro ⟨T, ⟨hTS, hPT⟩, rfl⟩
      have hm := hprod_mem T (Finset.mem_powerset.mpr hTS)
      exact ⟨hm.1, by rw [hm.2.1]; exact hPT⟩
  have hM_nn : 0 ≤ M_S := Finset.sum_nonneg hw
  have hk_bd : ∀ k : ℕ, (∑ T ∈ S.powersetCard k, ∏ p ∈ T, w p) ≤ ((4 : ℝ) ^ k)⁻¹ * Real.exp (4 * M_S) := by
    intro k
    have hfac_pos : (0 : ℝ) < ((Nat.factorial k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h1 := powersetCard_prod_sum_le S hw k
    have h2 : (∑ T ∈ S.powersetCard k, ∏ p ∈ T, w p) ≤ M_S ^ k / ((Nat.factorial k : ℕ) : ℝ) :=
      (le_div_iff₀' hfac_pos).mpr h1
    have h3 := Real.pow_div_factorial_le_exp (4 * M_S) (by positivity) k
    have h4 : M_S ^ k / ((Nat.factorial k : ℕ) : ℝ) = ((4 : ℝ) ^ k)⁻¹ * ((4 * M_S) ^ k / ((Nat.factorial k : ℕ) : ℝ)) := by
      rw [mul_pow]; field_simp [(by positivity : (4 : ℝ) ^ k ≠ 0), ne_of_gt hfac_pos]
    calc (∑ T ∈ S.powersetCard k, ∏ p ∈ T, w p)
        ≤ M_S ^ k / ((Nat.factorial k : ℕ) : ℝ) := h2
      _ = ((4 : ℝ) ^ k)⁻¹ * ((4 * M_S) ^ k / ((Nat.factorial k : ℕ) : ℝ)) := h4
      _ ≤ ((4 : ℝ) ^ k)⁻¹ * Real.exp (4 * M_S) := mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨?_, ?_⟩
  · have hset : P_S.divisors.filter (fun r => r.primeFactors.card = R + 1) =
        (S.powerset.filter (fun T => T.card = R + 1)).image (fun T => ∏ p ∈ T, p) := by
      convert hbij (· = R + 1)
    rw [hset, Finset.sum_image (fun a ha b hb h => hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h)]
    have hrew : (∑ T ∈ S.powerset.filter (fun T => T.card = R + 1), ∏ p ∈ (∏ q ∈ T, q).primeFactors, w p) =
        ∑ T ∈ S.powersetCard (R + 1), ∏ p ∈ T, w p := by
      have hpc : S.powerset.filter (fun T => T.card = R + 1) = S.powersetCard (R + 1) := by
        ext T; simp [Finset.mem_powersetCard]
      rw [hpc]
      refine Finset.sum_congr rfl (fun T hT => by
        rw [(hprod_mem T (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1)).2.1])
    rw [hrew]; exact hk_bd (R + 1)
  · -- Expand `∏_{p ∈ S} (1 - w p) = ∑_{T ∈ S.powerset} (-1)^|T| ∏_{p ∈ T} w p`!
    have hexpand : (∏ p ∈ S, (1 - w p)) = ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, w p := by
      have hrew : (∏ p ∈ S, (1 - w p)) = ∏ p ∈ S, (-w p + 1) :=
        Finset.prod_congr rfl (fun p _ => by ring)
      rw [hrew, Finset.prod_add]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      simp only [Finset.prod_const_one, mul_one, Finset.prod_neg]
    have htrunc : (∑ r ∈ P_S.divisors.filter (fun r => r.primeFactors.card ≤ R),
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) * ∏ p ∈ r.primeFactors, w p) =
        ∑ T ∈ S.powerset.filter (fun T => T.card ≤ R), (-1 : ℝ) ^ T.card * ∏ p ∈ T, w p := by
      have hset : P_S.divisors.filter (fun r => r.primeFactors.card ≤ R) =
          (S.powerset.filter (fun T => T.card ≤ R)).image (fun T => ∏ p ∈ T, p) := by
        convert hbij (· ≤ R)
      rw [hset, Finset.sum_image (fun a ha b hb h => hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h)]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      have hm := hprod_mem T (Finset.mem_filter.mp hT).1
      rw [hm.2.1, hm.2.2]
    rw [hexpand, htrunc]
    have hdiff : (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, w p) -
        (∑ T ∈ S.powerset.filter (fun T => T.card ≤ R), (-1 : ℝ) ^ T.card * ∏ p ∈ T, w p) =
        ∑ T ∈ S.powerset.filter (fun T => R < T.card), (-1 : ℝ) ^ T.card * ∏ p ∈ T, w p := by
      have hsp := Finset.sum_filter_add_sum_filter_not S.powerset (fun T => T.card ≤ R)
        (fun T => (-1 : ℝ) ^ T.card * ∏ p ∈ T, w p)
      have hnot : S.powerset.filter (fun T => ¬ T.card ≤ R) = S.powerset.filter (fun T => R < T.card) := by
        ext T; simp only [Finset.mem_filter, not_le]
      rw [hnot] at hsp; linarith
    rw [hdiff]
    have hgroup : |∑ T ∈ S.powerset.filter (fun T => R < T.card), (-1 : ℝ) ^ T.card * ∏ p ∈ T, w p| ≤
        ∑ k ∈ Finset.Icc (R + 1) S.card, ∑ T ∈ S.powersetCard k, ∏ p ∈ T, w p := by
      have h1 : |∑ T ∈ S.powerset.filter (fun T => R < T.card), (-1 : ℝ) ^ T.card * ∏ p ∈ T, w p| ≤
          ∑ T ∈ S.powerset.filter (fun T => R < T.card), ∏ p ∈ T, w p := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun T hT => ?_))
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Finset.prod_nonneg (fun p hp => hw p ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp)))]
      have hunion : S.powerset.filter (fun T => R < T.card) =
          (Finset.Icc (R + 1) S.card).biUnion (fun k => S.powersetCard k) := by
        ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_Icc, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hTS, hgt⟩; exact ⟨T.card, ⟨by omega, Finset.card_le_card hTS⟩, hTS, rfl⟩
        · rintro ⟨k, ⟨hk1, _⟩, hTS, hcard⟩; exact ⟨hTS, by omega⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Icc (R + 1) S.card : Set ℕ) (fun k => S.powersetCard k) := by
        intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro T h₁ h₂
        exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
      exact h1.trans (by rw [hunion, Finset.sum_biUnion hdisj])
    have hgeom : (∑ k ∈ Finset.Icc (R + 1) S.card, ((4 : ℝ) ^ k)⁻¹) ≤ 2 * ((4 : ℝ) ^ (R + 1))⁻¹ := by
      by_cases hle : R + 1 ≤ S.card
      · set m : ℕ := S.card - R
        have hrew : (∑ k ∈ Finset.Icc (R + 1) S.card, ((4 : ℝ) ^ k)⁻¹) =
            ((4 : ℝ) ^ (R + 1))⁻¹ * ∑ j ∈ Finset.range m, ((4 : ℝ)⁻¹) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ => k - (R + 1)) ?_ ?_ ?_ ?_
          · intro k hk; dsimp only; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
          · intro k₁ h₁ k₂ h₂ h; dsimp only at h; have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega
          · intro j hj; refine ⟨j + (R + 1), Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, ?_⟩; dsimp only; omega
          · intro k hk
            dsimp only
            have hk1 : R + 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [← inv_pow, ← inv_pow, ← pow_add, show R + 1 + (k - (R + 1)) = k by omega]
        rw [hrew, geom_sum_eq (by norm_num : (4 : ℝ)⁻¹ ≠ 1)]
        have hbound : (((4 : ℝ)⁻¹) ^ m - 1) / ((4 : ℝ)⁻¹ - 1) ≤ 2 := by
          have hnn : 0 ≤ ((4 : ℝ)⁻¹) ^ m := by positivity
          have hrew2 : (((4 : ℝ)⁻¹) ^ m - 1) / ((4 : ℝ)⁻¹ - 1) = (4 / 3 : ℝ) * (1 - ((4 : ℝ)⁻¹) ^ m) := by ring
          rw [hrew2]; linarith
        calc ((4 : ℝ) ^ (R + 1))⁻¹ * ((((4 : ℝ)⁻¹) ^ m - 1) / ((4 : ℝ)⁻¹ - 1))
            ≤ ((4 : ℝ) ^ (R + 1))⁻¹ * 2 := mul_le_mul_of_nonneg_left hbound (by positivity)
          _ = 2 * ((4 : ℝ) ^ (R + 1))⁻¹ := mul_comm _ _
      · have hemp : Finset.Icc (R + 1) S.card = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]; positivity
    calc |∑ T ∈ S.powerset.filter (fun T => R < T.card), (-1 : ℝ) ^ T.card * ∏ p ∈ T, w p|
        ≤ ∑ k ∈ Finset.Icc (R + 1) S.card, ∑ T ∈ S.powersetCard k, ∏ p ∈ T, w p := hgroup
      _ ≤ ∑ k ∈ Finset.Icc (R + 1) S.card, ((4 : ℝ) ^ k)⁻¹ * Real.exp (4 * M_S) :=
          Finset.sum_le_sum (fun k _ => hk_bd k)
      _ = (∑ k ∈ Finset.Icc (R + 1) S.card, ((4 : ℝ) ^ k)⁻¹) * Real.exp (4 * M_S) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * ((4 : ℝ) ^ (R + 1))⁻¹) * Real.exp (4 * M_S) :=
          mul_le_mul_of_nonneg_right hgeom (le_of_lt (Real.exp_pos _))
      _ = 2 * ((4 : ℝ) ^ (R + 1))⁻¹ * Real.exp (4 * M_S) := by ring

/-- Exact Euler-product totient formula for squarefree integers `r ≥ 1`:
`(r.totient : ℝ)⁻¹ = ∏_{p ∈ r.primeFactors} ((p : ℝ) - 1)⁻¹`. -/
private lemma inv_totient_eq_prod_of_squarefree {r : ℕ} (hr : 1 ≤ r) (hsq : Squarefree r) :
    ((r.totient : ℕ) : ℝ)⁻¹ = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1)⁻¹ := by
  induction r using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp
  | prime_pow p k hp hk =>
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      exact hp.not_isUnit (hsq p (by rw [← sq]; exact Nat.pow_dvd_pow p hk2))
    subst hk1
    rw [pow_one, Nat.totient_prime hp, hp.primeFactors, Finset.prod_singleton,
        Nat.cast_sub hp.one_le, Nat.cast_one]
  | coprime a b ha hb hcop iha ihb =>
    have hsqa : Squarefree a := hsq.squarefree_of_dvd (dvd_mul_right a b)
    have hsqb : Squarefree b := hsq.squarefree_of_dvd (dvd_mul_left b a)
    have hdisj : Disjoint a.primeFactors b.primeFactors := by
      rw [Finset.disjoint_left]; intro p hpa hpb
      have hpr := Nat.prime_of_mem_primeFactors hpa
      have hd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
      rw [hcop.gcd_eq_one] at hd; exact hpr.ne_one (Nat.dvd_one.mp hd)
    rw [Nat.totient_mul hcop, Nat.cast_mul, mul_inv, iha (by omega) hsqa, ihb (by omega) hsqb,
        Nat.primeFactors_mul (by omega) (by omega), Finset.prod_union hdisj]

/-- For every `n ≥ 1` that is `Z`-rough (`IsZRough Z n`) with `Z ≥ 10` and `4 * n.primeFactors.card ≤ Z`,
`(n : ℝ) / 2 ≤ (n.totient : ℝ)`. -/
private lemma zRough_totient_ge_half {n : ℕ} {Z : ℝ} (hn : 1 ≤ n) (hZ : 10 ≤ Z)
    (hR : IsZRough Z n) (hcard : 4 * (n.primeFactors.card : ℝ) ≤ Z) :
    (n : ℝ) / 2 ≤ (n.totient : ℝ) := by
  have hrat : (n : ℝ) / (n.totient : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    clear hR hcard
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => simp
    | prime_pow p k hp hk =>
      rw [Nat.totient_prime_pow hp hk, Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
      have hpow : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow]; field_simp [hp1, hp_ne]
    | coprime a b ha hb hcop iha ihb =>
      have hdisj : Disjoint a.primeFactors b.primeFactors := by
        rw [Finset.disjoint_left]; intro p hpa hpb
        have hpr := Nat.prime_of_mem_primeFactors hpa
        have hd := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
        rw [hcop.gcd_eq_one] at hd; exact hpr.ne_one (Nat.dvd_one.mp hd)
      rw [Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
          iha (by omega), ihb (by omega), Nat.primeFactors_mul (by omega) (by omega), Finset.prod_union hdisj]
  have hprod_le : (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) ≤ 2 := by
    have hpt : ∀ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤ Real.exp (2 / Z) := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpZ : Z < (p : ℝ) := hR p hpr (Nat.dvd_of_mem_primeFactors hp)
      have h1 : (p : ℝ) / ((p : ℝ) - 1) = 1 + ((p : ℝ) - 1)⁻¹ := by
        field_simp [(by linarith : (p : ℝ) - 1 ≠ 0)]; ring
      have h2 : ((p : ℝ) - 1)⁻¹ ≤ 2 / Z := by
        have hden : Z / 2 ≤ (p : ℝ) - 1 := by linarith
        have hinv := (inv_le_inv₀ (by linarith) (by linarith : 0 < Z / 2)).mpr hden
        rwa [inv_div] at hinv
      exact (by linarith : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 / Z + 1).trans (Real.add_one_le_exp _)
    calc (∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1))
        ≤ ∏ _p ∈ n.primeFactors, Real.exp (2 / Z) :=
          Finset.prod_le_prod (fun p hp => by
            have hpr := Nat.prime_of_mem_primeFactors hp
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
            exact div_nonneg (by linarith) (by linarith)) hpt
      _ = Real.exp ((n.primeFactors.card : ℝ) * (2 / Z)) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp ((1 : ℝ) / 2) := by
          refine Real.exp_le_exp.mpr ?_
          rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < Z)]; linarith
      _ ≤ 2 := by
          have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]
            have h21 : (2 : ℕ) * ((1 : ℝ) / 2) = 1 := by norm_num
            rw [h21]; have := Real.exp_one_lt_d9; nlinarith
          nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  have hphi_pos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have h1 : (n : ℝ) ≤ 2 * (n.totient : ℝ) := by
    rw [← div_le_iff₀ hphi_pos, hrat]; exact hprod_le
  linarith

private lemma abs_moebius_le_one (n : ℕ) : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

/-- Modular residue class `c(N, a, m) ∈ [0, m)` solving `a * c ≡ N (mod m)` for `Nat.Coprime a m`. -/
private def typeIResidueClass (N a m : ℕ) : ℕ :=
  if h : m ≠ 0 ∧ Nat.Coprime a m then
    letI : NeZero m := ⟨h.1⟩
    (((ZMod.unitOfCoprime a h.2)⁻¹ : (ZMod m)ˣ) * (N : ZMod m)).val
  else 1

private lemma typeIResidueClass_props {N a m : ℕ} (hm : 1 ≤ m)
    (hcop_a : Nat.Coprime a m) (hcop_N : Nat.Coprime N m) :
    Nat.Coprime (typeIResidueClass N a m) m ∧
    ∀ h : ℕ, a * h ≤ N → (m ∣ (N - a * h) ↔ h % m = typeIResidueClass N a m % m) := by
  have hm0 : m ≠ 0 := by omega
  letI : NeZero m := ⟨hm0⟩
  unfold typeIResidueClass
  rw [dif_pos ⟨hm0, hcop_a⟩]
  set u := ZMod.unitOfCoprime a hcop_a
  set v := ZMod.unitOfCoprime N hcop_N
  set c_z : ZMod m := (u⁻¹ : (ZMod m)ˣ) * (N : ZMod m)
  have hcz_cast : ((c_z.val : ℕ) : ZMod m) = c_z := ZMod.natCast_zmod_val c_z
  have hcop_c : Nat.Coprime c_z.val m := by
    rw [← ZMod.isUnit_iff_coprime, hcz_cast]
    have hNv : (N : ZMod m) = (v : ZMod m) := (ZMod.coe_unitOfCoprime N hcop_N).symm
    change IsUnit (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (N : ZMod m))
    rw [hNv, ← Units.val_mul]
    exact (u⁻¹ * v).isUnit
  refine ⟨hcop_c, fun h hah => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', hcz_cast, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub hah,
      Nat.cast_mul, sub_eq_zero]
  have hau : (a : ZMod m) = (u : ZMod m) := (ZMod.coe_unitOfCoprime a hcop_a).symm
  constructor
  · intro heq
    have h1 := congrArg (fun x : ZMod m => ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * x) heq.symm
    dsimp only at h1
    rw [hau, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h1
    exact h1
  · intro heq
    have h1 := congrArg (fun x : ZMod m => (u : ZMod m) * x) heq
    dsimp only at h1
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, ← hau] at h1
    exact h1.symm

/-- Exact count of primes `h ∈ Ioc hLo hHi` with `m ∣ (N - a * h)` equals
`piAP hHi m c - piAP hLo m c`. -/
private lemma prime_ap_Ioc_eq_piAP_sub {N a m hLo hHi : ℕ} (hm : 1 ≤ m) (hLo2 : 2 ≤ hLo) (hle : hLo ≤ hHi)
    (hHi_le : a * hHi ≤ N) (hcop_a : Nat.Coprime a m) (hcop_N : Nat.Coprime N m) :
    (((Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h))).card : ℝ) =
      piAP (hHi : ℝ) m (typeIResidueClass N a m) - piAP (hLo : ℝ) m (typeIResidueClass N a m) := by
  have hprop := (typeIResidueClass_props hm hcop_a hcop_N).2
  set c := typeIResidueClass N a m
  have hfilt : (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h)) =
      (Finset.Icc 2 hHi).filter (fun h => Nat.Prime h ∧ h % m = c % m) \
      (Finset.Icc 2 hLo).filter (fun h => Nat.Prime h ∧ h % m = c % m) := by
    ext h; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr, hdvd⟩
      have hah : a * h ≤ N := (Nat.mul_le_mul_left a h2).trans hHi_le
      exact ⟨⟨⟨by omega, h2⟩, hpr, (hprop h hah).mp hdvd⟩, fun ⟨⟨_, hle'⟩, _⟩ => by omega⟩
    · rintro ⟨⟨⟨_, h2⟩, hpr, hmod⟩, hnot⟩
      have h1 : hLo < h := by
        by_contra hle'; push Not at hle'
        exact hnot ⟨⟨by have := hpr.two_le; omega, hle'⟩, hpr, hmod⟩
      have hah : a * h ≤ N := (Nat.mul_le_mul_left a h2).trans hHi_le
      exact ⟨⟨h1, h2⟩, hpr, (hprop h hah).mpr hmod⟩
  have hsub : (Finset.Icc 2 hLo).filter (fun h => Nat.Prime h ∧ h % m = c % m) ⊆
      (Finset.Icc 2 hHi).filter (fun h => Nat.Prime h ∧ h % m = c % m) := by
    intro h hh; rcases Finset.mem_filter.mp hh with ⟨hI, hpr, hmod⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans hle⟩, hpr, hmod⟩
  unfold piAP
  rw [Nat.floor_natCast, Nat.floor_natCast, hfilt, Finset.card_sdiff_of_subset hsub,
      Nat.cast_sub (Finset.card_le_card hsub)]

/-- Unweighted Bombieri–Vinogradov application for a family of moduli `M_set ⊆ Icc 1 ⌊Q⌋`:
`|∑_{m ∈ M_set} coeff m * (#{h ∈ Ioc hLo hHi : prime, m ∣ N - a h} - (li(hHi) - li(hLo))/φ(m))| ≤ 2 * C_c * C_BV * hHi / (log hHi)^A`. -/
private lemma typeI_bv_unweighted {A B C_BV : ℝ}
    (hBV_at : ∀ (H Q : ℝ), 2 ≤ H → 1 ≤ Q → Q ≤ H ^ ((1 : ℝ) / 2) / (Real.log H) ^ B →
      ∀ (c : ℕ → ℕ) (z : ℕ → ℝ),
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), Nat.Coprime (c m) m) →
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), 2 ≤ z m ∧ z m ≤ H) →
        ∑ m ∈ Finset.Icc 1 (Nat.floor Q), |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)| ≤
          C_BV * H / (Real.log H) ^ A)
    {N a hLo hHi : ℕ} {Q C_c : ℝ} (hLo2 : 2 ≤ hLo) (hle : hLo ≤ hHi) (hHi_le : a * hHi ≤ N)
    (hQ1 : 1 ≤ Q) (hQ_le : Q ≤ (hHi : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (hHi : ℝ)) ^ B)
    (hCc_nn : 0 ≤ C_c)
    (M_set : Finset ℕ) (hM_sub : M_set ⊆ Finset.Icc 1 (Nat.floor Q))
    (hM_cop : ∀ m ∈ M_set, Nat.Coprime a m ∧ Nat.Coprime N m)
    (coeff : ℕ → ℝ) (hcoeff : ∀ m ∈ M_set, |coeff m| ≤ C_c) :
    |∑ m ∈ M_set, coeff m *
      ((((Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h))).card : ℝ) -
        (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) / (m.totient : ℝ))| ≤
      2 * C_c * C_BV * (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A := by
  let c : ℕ → ℕ := fun m => if m ∈ M_set then typeIResidueClass N a m else 1
  have hc_cop : ∀ m ∈ Finset.Icc 1 (Nat.floor Q), Nat.Coprime (c m) m := by
    intro m hm; dsimp only [c]
    split_ifs with hmem
    · exact (typeIResidueClass_props (Finset.mem_Icc.mp hm).1 (hM_cop m hmem).1 (hM_cop m hmem).2).1
    · exact Nat.coprime_one_left m
  have hHi2 : (2 : ℝ) ≤ (hHi : ℝ) := by exact_mod_cast (show 2 ≤ hHi by omega)
  have hLo2r : (2 : ℝ) ≤ (hLo : ℝ) := by exact_mod_cast hLo2
  have hler : (hLo : ℝ) ≤ (hHi : ℝ) := by exact_mod_cast hle
  have hBV_hi := hBV_at (hHi : ℝ) Q hHi2 hQ1 hQ_le c (fun _ => (hHi : ℝ)) hc_cop (fun _ _ => ⟨hHi2, le_rfl⟩)
  have hBV_lo := hBV_at (hHi : ℝ) Q hHi2 hQ1 hQ_le c (fun _ => (hLo : ℝ)) hc_cop (fun _ _ => ⟨hLo2r, hler⟩)
  have hterm : ∀ m ∈ M_set,
      |coeff m * ((((Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h))).card : ℝ) -
        (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) / (m.totient : ℝ))| ≤
      C_c * (|piAP (hHi : ℝ) m (c m) - liApprox (hHi : ℝ) / (m.totient : ℝ)| +
        |piAP (hLo : ℝ) m (c m) - liApprox (hLo : ℝ) / (m.totient : ℝ)|) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hM_sub hm)).1
    have hcnt := prime_ap_Ioc_eq_piAP_sub hm1 hLo2 hle hHi_le (hM_cop m hm).1 (hM_cop m hm).2
    have hcm : c m = typeIResidueClass N a m := if_pos hm
    rw [hcnt, ← hcm, abs_mul]
    have htri : |piAP (hHi : ℝ) m (c m) - piAP (hLo : ℝ) m (c m) -
          (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) / (m.totient : ℝ)| ≤
        |piAP (hHi : ℝ) m (c m) - liApprox (hHi : ℝ) / (m.totient : ℝ)| +
        |piAP (hLo : ℝ) m (c m) - liApprox (hLo : ℝ) / (m.totient : ℝ)| := by
      have hrew : piAP (hHi : ℝ) m (c m) - piAP (hLo : ℝ) m (c m) -
            (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) / (m.totient : ℝ) =
          (piAP (hHi : ℝ) m (c m) - liApprox (hHi : ℝ) / (m.totient : ℝ)) -
          (piAP (hLo : ℝ) m (c m) - liApprox (hLo : ℝ) / (m.totient : ℝ)) := by ring
      rw [hrew]; exact abs_sub _ _
    exact mul_le_mul (hcoeff m hm) htri (abs_nonneg _) hCc_nn
  calc |∑ m ∈ M_set, coeff m *
          ((((Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h))).card : ℝ) -
            (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) / (m.totient : ℝ))|
      ≤ ∑ m ∈ M_set, |coeff m *
          ((((Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h))).card : ℝ) -
            (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) / (m.totient : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ M_set, C_c * (|piAP (hHi : ℝ) m (c m) - liApprox (hHi : ℝ) / (m.totient : ℝ)| +
          |piAP (hLo : ℝ) m (c m) - liApprox (hLo : ℝ) / (m.totient : ℝ)|) := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Icc 1 (Nat.floor Q), C_c *
          (|piAP (hHi : ℝ) m (c m) - liApprox (hHi : ℝ) / (m.totient : ℝ)| +
           |piAP (hLo : ℝ) m (c m) - liApprox (hLo : ℝ) / (m.totient : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hM_sub (fun _ _ _ => mul_nonneg hCc_nn (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    _ = C_c * ((∑ m ∈ Finset.Icc 1 (Nat.floor Q), |piAP (hHi : ℝ) m (c m) - liApprox (hHi : ℝ) / (m.totient : ℝ)|) +
          (∑ m ∈ Finset.Icc 1 (Nat.floor Q), |piAP (hLo : ℝ) m (c m) - liApprox (hLo : ℝ) / (m.totient : ℝ)|)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ C_c * (C_BV * (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A + C_BV * (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A) :=
        mul_le_mul_of_nonneg_left (add_le_add hBV_hi hBV_lo) hCc_nn
    _ = 2 * C_c * C_BV * (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A := by ring

/-- Weighted Bombieri–Vinogradov application with `W(t) = Real.log ((N : ℝ) - (a : ℝ) * t)`:
uses the exact FTC + integration-by-parts swap to pull the modulus sum inside `∫_{hLo}^{hHi}`! -/
private lemma typeI_bv_weighted {A B C_BV : ℝ}
    (hBV_at : ∀ (H Q : ℝ), 2 ≤ H → 1 ≤ Q → Q ≤ H ^ ((1 : ℝ) / 2) / (Real.log H) ^ B →
      ∀ (c : ℕ → ℕ) (z : ℕ → ℝ),
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), Nat.Coprime (c m) m) →
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), 2 ≤ z m ∧ z m ≤ H) →
        ∑ m ∈ Finset.Icc 1 (Nat.floor Q), |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)| ≤
          C_BV * H / (Real.log H) ^ A)
    {N a hLo hHi : ℕ} {Q C_c : ℝ} (ha1 : 1 ≤ a) (hLo2 : 2 ≤ hLo) (hle : hLo ≤ hHi)
    (hgap : (1 : ℝ) ≤ (N : ℝ) - (a : ℝ) * (hHi : ℝ))
    (hQ1 : 1 ≤ Q) (hQ_le : Q ≤ (hHi : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (hHi : ℝ)) ^ B)
    (hCc_nn : 0 ≤ C_c)
    (M_set : Finset ℕ) (hM_sub : M_set ⊆ Finset.Icc 1 (Nat.floor Q))
    (hM_cop : ∀ m ∈ M_set, Nat.Coprime a m ∧ Nat.Coprime N m)
    (coeff : ℕ → ℝ) (hcoeff : ∀ m ∈ M_set, |coeff m| ≤ C_c) :
    |∑ m ∈ M_set, coeff m *
      ((∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h)),
          Real.log ((N : ℝ) - (a : ℝ) * (h : ℝ))) -
        (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) / (m.totient : ℝ))| ≤
      2 * Real.log (N : ℝ) * C_c * C_BV * (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hHi_le : a * hHi ≤ N := by
    have : (a : ℝ) * (hHi : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hLo2r : (2 : ℝ) ≤ (hLo : ℝ) := by exact_mod_cast hLo2
  have hHi2r : (2 : ℝ) ≤ (hHi : ℝ) := by exact_mod_cast (show 2 ≤ hHi by omega)
  have hler : (hLo : ℝ) ≤ (hHi : ℝ) := by exact_mod_cast hle
  let W : ℝ → ℝ := fun t => Real.log ((N : ℝ) - (a : ℝ) * t)
  let g : ℝ → ℝ := fun s => (a : ℝ) / ((N : ℝ) - (a : ℝ) * s)
  have hpos_Na : ∀ s ∈ Set.uIcc (hLo : ℝ) (hHi : ℝ), 1 ≤ (N : ℝ) - (a : ℝ) * s := by
    intro s hs; rw [Set.uIcc_of_le hler] at hs
    have : (a : ℝ) * s ≤ (a : ℝ) * (hHi : ℝ) := mul_le_mul_of_nonneg_left hs.2 (le_of_lt ha_pos)
    linarith
  have hg_cont : ContinuousOn g (Set.uIcc (hLo : ℝ) (hHi : ℝ)) := by
    refine continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_
    intro s hs; linarith [hpos_Na s hs]
  have hW_deriv : ∀ s ∈ Set.uIcc (hLo : ℝ) (hHi : ℝ), HasDerivAt W (-g s) s := by
    intro s hs
    have h1 : HasDerivAt (fun t => (N : ℝ) - (a : ℝ) * t) (-(a : ℝ)) s := by
      simpa using (hasDerivAt_const s (N : ℝ)).sub ((hasDerivAt_id s).const_mul (a : ℝ))
    have h2 := h1.log (by linarith [hpos_Na s hs])
    convert h2 using 1; dsimp only [g]; ring
  have hW_ftc : ∀ t ∈ Set.Icc (hLo : ℝ) (hHi : ℝ), W t = W (hHi : ℝ) + ∫ s in t..(hHi : ℝ), g s := by
    intro t ht
    have hsub : Set.uIcc t (hHi : ℝ) ⊆ Set.uIcc (hLo : ℝ) (hHi : ℝ) := by
      rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hler]; exact Set.Icc_subset_Icc_left ht.1
    have hderiv_neg : ∀ s ∈ Set.uIcc t (hHi : ℝ), HasDerivAt (fun u => -W u) (g s) s := fun s hs => by
      simpa using (hW_deriv s (hsub hs)).neg
    have hint : IntervalIntegrable g volume t (hHi : ℝ) := (hg_cont.mono hsub).intervalIntegrable
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_neg hint
    linarith
  -- Step 1: Exact IBP for the `liApprox` integral!
  have hli_ibp : (∫ t in (hLo : ℝ)..(hHi : ℝ), W t * (Real.log t)⁻¹) =
      W (hHi : ℝ) * (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) +
      ∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (liApprox s - liApprox (hLo : ℝ)) := by
    have hinv_cont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc 2 (hHi : ℝ)) :=
      ContinuousOn.inv₀ (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1])))
        (fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1])))
    have hv_deriv : ∀ s ∈ Set.uIcc (hLo : ℝ) (hHi : ℝ),
        HasDerivAt (fun u => liApprox u - liApprox (hLo : ℝ)) (Real.log s)⁻¹ s := by
      intro s hs; rw [Set.uIcc_of_le hler] at hs
      have h1 : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume 2 s :=
        (hinv_cont.mono (by rw [Set.uIcc_of_le (by linarith [hs.1])]; exact Set.Icc_subset_Icc_right hs.2)).intervalIntegrable
      have h2 : ContinuousAt (fun t : ℝ => (Real.log t)⁻¹) s :=
        (Real.continuousAt_log (by linarith [hs.1])).inv₀ (ne_of_gt (Real.log_pos (by linarith [hs.1])))
      simpa [liApprox] using (intervalIntegral.integral_hasDerivAt_right h1
        (Real.measurable_log.inv.stronglyMeasurable.stronglyMeasurableAtFilter) h2).sub_const (liApprox (hLo : ℝ))
    have hu_int : IntervalIntegrable (fun s => -g s) volume (hLo : ℝ) (hHi : ℝ) := hg_cont.neg.intervalIntegrable
    have hv_int : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume (hLo : ℝ) (hHi : ℝ) :=
      (hinv_cont.mono (by rw [Set.uIcc_of_le hler]; exact Set.Icc_subset_Icc_left hLo2r)).intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hW_deriv hv_deriv hu_int hv_int
    have hneg_pull : (∫ s in (hLo : ℝ)..(hHi : ℝ), (-g s) * (liApprox s - liApprox (hLo : ℝ))) =
        -(∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (liApprox s - liApprox (hLo : ℝ))) := by
      rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr (fun s _ => by ring)
    rw [sub_self, mul_zero, sub_zero, hneg_pull] at hibp
    linarith
  -- Step 2: Exact discrete sum identity for each `m ∈ M_set` via indicator swap!
  let c : ℕ → ℕ := fun m => if m ∈ M_set then typeIResidueClass N a m else 1
  have hc_cop : ∀ m ∈ Finset.Icc 1 (Nat.floor Q), Nat.Coprime (c m) m := by
    intro m hm; dsimp only [c]
    split_ifs with hmem
    · exact (typeIResidueClass_props (Finset.mem_Icc.mp hm).1 (hM_cop m hmem).1 (hM_cop m hmem).2).1
    · exact Nat.coprime_one_left m
  have hdisc_swap : ∀ m ∈ M_set,
      (∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h)), W (h : ℝ)) =
      W (hHi : ℝ) * (piAP (hHi : ℝ) m (c m) - piAP (hLo : ℝ) m (c m)) +
      ∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (piAP s m (c m) - piAP (hLo : ℝ) m (c m)) := by
    intro m hm
    set S_m := (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h))
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hM_sub hm)).1
    have hcm : c m = typeIResidueClass N a m := if_pos hm
    have hprop := (typeIResidueClass_props hm1 (hM_cop m hm).1 (hM_cop m hm).2).2
    have hcnt := prime_ap_Ioc_eq_piAP_sub hm1 hLo2 hle hHi_le (hM_cop m hm).1 (hM_cop m hm).2
    rw [← hcm] at hcnt
    have hsum_W : (∑ h ∈ S_m, W (h : ℝ)) =
        W (hHi : ℝ) * (S_m.card : ℝ) + ∑ h ∈ S_m, ∫ s in (h : ℝ)..(hHi : ℝ), g s := by
      have h1 : (∑ h ∈ S_m, W (h : ℝ)) = ∑ h ∈ S_m, (W (hHi : ℝ) + ∫ s in (h : ℝ)..(hHi : ℝ), g s) := by
        refine Finset.sum_congr rfl (fun h hh => ?_)
        have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hh).1
        exact hW_ftc (h : ℝ) ⟨by exact_mod_cast le_of_lt hI.1, by exact_mod_cast hI.2⟩
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hind_eq : ∀ h ∈ S_m,
        (∫ s in (h : ℝ)..(hHi : ℝ), g s) =
        ∫ s in (hLo : ℝ)..(hHi : ℝ), (Set.Ici (h : ℝ)).indicator g s := by
      intro h hh
      have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hh).1
      have hLo_lt : (hLo : ℝ) < (h : ℝ) := by exact_mod_cast hI.1
      have hh_le : (h : ℝ) ≤ (hHi : ℝ) := by exact_mod_cast hI.2
      rw [intervalIntegral.integral_of_le hh_le, intervalIntegral.integral_of_le hler,
          MeasureTheory.setIntegral_indicator measurableSet_Ici]
      have hinter : Set.Ioc (hLo : ℝ) (hHi : ℝ) ∩ Set.Ici (h : ℝ) = Set.Icc (h : ℝ) (hHi : ℝ) := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hLo_lt h1, h2⟩, h1⟩
      rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hind_int : ∀ h ∈ S_m,
        IntervalIntegrable ((Set.Ici (h : ℝ)).indicator g) volume (hLo : ℝ) (hHi : ℝ) := by
      intro h _
      have hg_int : IntegrableOn g (Set.Ioc (hLo : ℝ) (hHi : ℝ)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hler).mp hg_cont.intervalIntegrable
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hler).mpr
        (hg_int.indicator measurableSet_Ici)
    have hpt_eq : ∀ s ∈ Set.uIcc (hLo : ℝ) (hHi : ℝ),
        (∑ h ∈ S_m, (Set.Ici (h : ℝ)).indicator g s) =
        g s * (piAP s m (c m) - piAP (hLo : ℝ) m (c m)) := by
      intro s hs; rw [Set.uIcc_of_le hler] at hs
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have h1 : (∑ h ∈ S_m, (Set.Ici (h : ℝ)).indicator g s) =
          g s * (((S_m.filter (fun h : ℕ => (h : ℝ) ≤ s)).card : ℝ)) := by
        have hrew : (∑ h ∈ S_m, (Set.Ici (h : ℝ)).indicator g s) =
            ∑ h ∈ S_m, if (h : ℝ) ≤ s then g s else 0 :=
          Finset.sum_congr rfl (fun h _ => by simp [Set.indicator])
        rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h1]; congr 1
      have hfilt : S_m.filter (fun h : ℕ => (h : ℝ) ≤ s) =
          (Finset.Icc 2 (Nat.floor s)).filter (fun h => Nat.Prime h ∧ h % m = c m % m) \
          (Finset.Icc 2 hLo).filter (fun h => Nat.Prime h ∧ h % m = c m % m) := by
        ext h; simp only [S_m, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, hpr, hdvd⟩, hhs⟩
          have hah : a * h ≤ N := (Nat.mul_le_mul_left a h2).trans hHi_le
          have hmod : h % m = c m % m := by rw [hcm]; exact (hprop h hah).mp hdvd
          exact ⟨⟨⟨by omega, (Nat.le_floor_iff hs0).mpr hhs⟩, hpr, hmod⟩, fun ⟨⟨_, hle'⟩, _⟩ => by omega⟩
        · rintro ⟨⟨⟨_, h2⟩, hpr, hmod⟩, hnot⟩
          have h1 : hLo < h := by
            by_contra hle'; push Not at hle'
            exact hnot ⟨⟨by have := hpr.two_le; omega, hle'⟩, hpr, hmod⟩
          have hhs : (h : ℝ) ≤ s := (Nat.le_floor_iff hs0).mp h2
          have hhHi : h ≤ hHi := by exact_mod_cast (hhs.trans hs.2)
          have hah : a * h ≤ N := (Nat.mul_le_mul_left a hhHi).trans hHi_le
          have hdvd : m ∣ (N - a * h) := (hprop h hah).mpr (by rwa [← hcm])
          exact ⟨⟨⟨h1, hhHi⟩, hpr, hdvd⟩, hhs⟩
      have hsub : (Finset.Icc 2 hLo).filter (fun h => Nat.Prime h ∧ h % m = c m % m) ⊆
          (Finset.Icc 2 (Nat.floor s)).filter (fun h => Nat.Prime h ∧ h % m = c m % m) := by
        intro h hh; rcases Finset.mem_filter.mp hh with ⟨hI, hpr, hmod⟩
        have hfl : hLo ≤ Nat.floor s := (Nat.le_floor_iff hs0).mpr hs.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans hfl⟩, hpr, hmod⟩
      unfold piAP
      rw [Nat.floor_natCast, hfilt, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    rw [hsum_W, hcnt, Finset.sum_congr rfl hind_eq, ← intervalIntegral.integral_finset_sum hind_int,
        intervalIntegral.integral_congr hpt_eq]
  have hpi_int_of_mem : ∀ m ∈ M_set,
      IntervalIntegrable (fun s => g s * (piAP s m (c m) - piAP (hLo : ℝ) m (c m))) volume (hLo : ℝ) (hHi : ℝ) := by
    intro m hm
    set S_m := (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h))
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hM_sub hm)).1
    have hcm : c m = typeIResidueClass N a m := if_pos hm
    have hprop := (typeIResidueClass_props hm1 (hM_cop m hm).1 (hM_cop m hm).2).2
    have hsum_int : IntervalIntegrable (fun s => ∑ h ∈ S_m, (Set.Ici (h : ℝ)).indicator g s) volume (hLo : ℝ) (hHi : ℝ) := by
      have hg_int : IntegrableOn g (Set.Ioc (hLo : ℝ) (hHi : ℝ)) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hler).mp hg_cont.intervalIntegrable
      clear hcm hprop hm1
      induction S_m using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
      | @insert h s hh ih =>
        have hstep : (fun t => ∑ x ∈ insert h s, (Set.Ici (x : ℝ)).indicator g t) =
            fun t => (Set.Ici (h : ℝ)).indicator g t + ∑ x ∈ s, (Set.Ici (x : ℝ)).indicator g t := by
          funext t; exact Finset.sum_insert hh
        rw [hstep]
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hler).mpr (hg_int.indicator measurableSet_Ici)).add ih
    refine hsum_int.congr (fun s hs => ?_)
    rw [Set.uIoc_of_le hler] at hs
    have hsIcc : s ∈ Set.Icc (hLo : ℝ) (hHi : ℝ) := ⟨le_of_lt hs.1, hs.2⟩
    have hs0 : 0 ≤ s := by linarith [hsIcc.1]
    have h1 : (∑ h ∈ S_m, (Set.Ici (h : ℝ)).indicator g s) =
        g s * (((S_m.filter (fun h : ℕ => (h : ℝ) ≤ s)).card : ℝ)) := by
      have hrew : (∑ h ∈ S_m, (Set.Ici (h : ℝ)).indicator g s) =
          ∑ h ∈ S_m, if (h : ℝ) ≤ s then g s else 0 :=
        Finset.sum_congr rfl (fun h _ => by simp [Set.indicator])
      rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1]; congr 1
    have hfilt : S_m.filter (fun h : ℕ => (h : ℝ) ≤ s) =
        (Finset.Icc 2 (Nat.floor s)).filter (fun h => Nat.Prime h ∧ h % m = c m % m) \
        (Finset.Icc 2 hLo).filter (fun h => Nat.Prime h ∧ h % m = c m % m) := by
      ext h; simp only [S_m, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hpr, hdvd⟩, hhs⟩
        have hah : a * h ≤ N := (Nat.mul_le_mul_left a h2).trans hHi_le
        have hmod : h % m = c m % m := by rw [hcm]; exact (hprop h hah).mp hdvd
        exact ⟨⟨⟨by omega, (Nat.le_floor_iff hs0).mpr hhs⟩, hpr, hmod⟩, fun ⟨⟨_, hle'⟩, _⟩ => by omega⟩
      · rintro ⟨⟨⟨_, h2⟩, hpr, hmod⟩, hnot⟩
        have h1 : hLo < h := by
          by_contra hle'; push Not at hle'
          exact hnot ⟨⟨by have := hpr.two_le; omega, hle'⟩, hpr, hmod⟩
        have hhs : (h : ℝ) ≤ s := (Nat.le_floor_iff hs0).mp h2
        have hhHi : h ≤ hHi := by exact_mod_cast (hhs.trans hsIcc.2)
        have hah : a * h ≤ N := (Nat.mul_le_mul_left a hhHi).trans hHi_le
        have hdvd : m ∣ (N - a * h) := (hprop h hah).mpr (by rwa [← hcm])
        exact ⟨⟨⟨h1, hhHi⟩, hpr, hdvd⟩, hhs⟩
    have hsub : (Finset.Icc 2 hLo).filter (fun h => Nat.Prime h ∧ h % m = c m % m) ⊆
        (Finset.Icc 2 (Nat.floor s)).filter (fun h => Nat.Prime h ∧ h % m = c m % m) := by
      intro h hh; rcases Finset.mem_filter.mp hh with ⟨hI, hpr, hmod⟩
      have hfl : hLo ≤ Nat.floor s := (Nat.le_floor_iff hs0).mpr hsIcc.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2.trans hfl⟩, hpr, hmod⟩
    unfold piAP
    rw [Nat.floor_natCast, hfilt, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have hli_cont_all : ContinuousOn (fun s : ℝ => liApprox s - liApprox (hLo : ℝ)) (Set.uIcc (hLo : ℝ) (hHi : ℝ)) := by
    have hinv_cont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc 2 (hHi : ℝ)) :=
      ContinuousOn.inv₀ (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1])))
        (fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1])))
    have hcont_Ioi : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Ioi 1) :=
      ContinuousOn.inv₀ (Real.continuousOn_log.mono (fun t ht => ne_of_gt (lt_trans zero_lt_one ht)))
        (fun t ht => ne_of_gt (Real.log_pos ht))
    refine ContinuousOn.sub (fun s hs => ?_) continuousOn_const
    rw [Set.uIcc_of_le hler] at hs
    have h1 : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume 2 s :=
      (hinv_cont.mono (by rw [Set.uIcc_of_le (by linarith [hs.1])]; exact Set.Icc_subset_Icc_right hs.2)).intervalIntegrable
    have h2 : ContinuousAt (fun t : ℝ => (Real.log t)⁻¹) s :=
      (Real.continuousAt_log (by linarith [hs.1])).inv₀ (ne_of_gt (Real.log_pos (by linarith [hs.1])))
    exact (intervalIntegral.integral_hasDerivAt_right h1
      (Real.measurable_log.inv.stronglyMeasurable.stronglyMeasurableAtFilter) h2).continuousAt.continuousWithinAt
  -- Step 3: Subtract `hli_ibp`, pull `∑_{m ∈ M_set}` inside `∫_{hLo}^{hHi}`, and apply `hBV_at`!
  let Δ : ℕ → ℝ → ℝ := fun m s => piAP s m (c m) - liApprox s / (m.totient : ℝ)
  have hΔ_int : ∀ m ∈ M_set, IntervalIntegrable (fun s => coeff m * (g s * (Δ m s - Δ m (hLo : ℝ)))) volume (hLo : ℝ) (hHi : ℝ) := by
    intro m hm
    have hg_li : IntervalIntegrable (fun s => g s * ((liApprox s - liApprox (hLo : ℝ)) / (m.totient : ℝ))) volume (hLo : ℝ) (hHi : ℝ) :=
      (hg_cont.mul (hli_cont_all.div_const _)).intervalIntegrable
    have hrew : (fun s => coeff m * (g s * (Δ m s - Δ m (hLo : ℝ)))) =
        fun s => coeff m * (g s * (piAP s m (c m) - piAP (hLo : ℝ) m (c m)) -
          g s * ((liApprox s - liApprox (hLo : ℝ)) / (m.totient : ℝ))) := by
      funext s; dsimp only [Δ]; ring
    rw [hrew]; exact ((hpi_int_of_mem m hm).sub hg_li).const_mul (coeff m)
  have hmain_eq :
      (∑ m ∈ M_set, coeff m *
        ((∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h)), W (h : ℝ)) -
          (∫ t in (hLo : ℝ)..(hHi : ℝ), W t * (Real.log t)⁻¹) / (m.totient : ℝ))) =
      W (hHi : ℝ) * (∑ m ∈ M_set, coeff m * (Δ m (hHi : ℝ) - Δ m (hLo : ℝ))) +
      ∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (∑ m ∈ M_set, coeff m * (Δ m s - Δ m (hLo : ℝ))) := by
    have hterm_eq : ∀ m ∈ M_set,
        coeff m * ((∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h)), W (h : ℝ)) -
          (∫ t in (hLo : ℝ)..(hHi : ℝ), W t * (Real.log t)⁻¹) / (m.totient : ℝ)) =
        W (hHi : ℝ) * (coeff m * (Δ m (hHi : ℝ) - Δ m (hLo : ℝ))) +
        ∫ s in (hLo : ℝ)..(hHi : ℝ), coeff m * (g s * (Δ m s - Δ m (hLo : ℝ))) := by
      intro m hm
      rw [hdisc_swap m hm, hli_ibp, add_div, ← intervalIntegral.integral_div]
      have hli_int : IntervalIntegrable (fun s => g s * (liApprox s - liApprox (hLo : ℝ)) / (m.totient : ℝ)) volume (hLo : ℝ) (hHi : ℝ) :=
        ((hg_cont.mul hli_cont_all).div_const _).intervalIntegrable
      have hsub_int : (∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (piAP s m (c m) - piAP (hLo : ℝ) m (c m))) -
          (∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (liApprox s - liApprox (hLo : ℝ)) / (m.totient : ℝ)) =
          ∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (Δ m s - Δ m (hLo : ℝ)) := by
        rw [← intervalIntegral.integral_sub (hpi_int_of_mem m hm) hli_int]
        refine intervalIntegral.integral_congr (fun s _ => by dsimp only [Δ]; ring)
      rw [intervalIntegral.integral_const_mul]
      have hcalc : coeff m * (W (hHi : ℝ) * (piAP (hHi : ℝ) m (c m) - piAP (hLo : ℝ) m (c m)) +
          (∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (piAP s m (c m) - piAP (hLo : ℝ) m (c m))) -
          (W (hHi : ℝ) * (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) / (m.totient : ℝ) +
            ∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (liApprox s - liApprox (hLo : ℝ)) / (m.totient : ℝ))) =
          W (hHi : ℝ) * (coeff m * (Δ m (hHi : ℝ) - Δ m (hLo : ℝ))) +
          coeff m * ((∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (piAP s m (c m) - piAP (hLo : ℝ) m (c m))) -
            ∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (liApprox s - liApprox (hLo : ℝ)) / (m.totient : ℝ)) := by
        dsimp only [Δ]; ring
      rw [hcalc, hsub_int]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← intervalIntegral.integral_finset_sum hΔ_int]
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring))
  -- Step 4: Bound `|∑_{m ∈ M_set} coeff m * (Δ m s - Δ m hLo)| ≤ 2 * C_c * C_BV * hHi / (log hHi)^A` at every `s ∈ [hLo, hHi]`!
  let B_err : ℝ := 2 * C_c * C_BV * (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A
  have hΔ_bd : ∀ s ∈ Set.Icc (hLo : ℝ) (hHi : ℝ),
      |∑ m ∈ M_set, coeff m * (Δ m s - Δ m (hLo : ℝ))| ≤ B_err := by
    intro s hs
    have hBVs := hBV_at (hHi : ℝ) Q hHi2r hQ1 hQ_le c (fun _ => s) hc_cop (fun _ _ => ⟨by linarith [hs.1], hs.2⟩)
    have hBVlo := hBV_at (hHi : ℝ) Q hHi2r hQ1 hQ_le c (fun _ => (hLo : ℝ)) hc_cop (fun _ _ => ⟨hLo2r, hler⟩)
    calc |∑ m ∈ M_set, coeff m * (Δ m s - Δ m (hLo : ℝ))|
        ≤ ∑ m ∈ M_set, |coeff m * (Δ m s - Δ m (hLo : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ M_set, C_c * (|Δ m s| + |Δ m (hLo : ℝ)|) := Finset.sum_le_sum (fun m hm => by
          rw [abs_mul]; exact mul_le_mul (hcoeff m hm) (abs_sub _ _) (abs_nonneg _) hCc_nn)
      _ ≤ ∑ m ∈ Finset.Icc 1 (Nat.floor Q), C_c * (|Δ m s| + |Δ m (hLo : ℝ)|) :=
          Finset.sum_le_sum_of_subset_of_nonneg hM_sub (fun _ _ _ => mul_nonneg hCc_nn (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      _ = C_c * ((∑ m ∈ Finset.Icc 1 (Nat.floor Q), |Δ m s|) + (∑ m ∈ Finset.Icc 1 (Nat.floor Q), |Δ m (hLo : ℝ)|)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ C_c * (C_BV * (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A + C_BV * (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left (add_le_add hBVs hBVlo) hCc_nn
      _ = B_err := by dsimp only [B_err]; ring
  have hW_Hi_nn : 0 ≤ W (hHi : ℝ) := Real.log_nonneg hgap
  have hW_Lo_le : W (hLo : ℝ) ≤ Real.log (N : ℝ) := by
    refine Real.log_le_log (by linarith [hpos_Na (hLo : ℝ) (Set.left_mem_uIcc)]) ?_
    linarith [mul_nonneg (le_of_lt ha_pos) (Nat.cast_nonneg hLo)]
  have hg_nn : ∀ s ∈ Set.Ioc (hLo : ℝ) (hHi : ℝ), 0 ≤ g s := fun s hs =>
    div_nonneg (le_of_lt ha_pos) (by linarith [hpos_Na s (Set.Ioc_subset_Icc_self hs |> fun h => Set.uIcc_of_le hler ▸ h)])
  have hint_bd : |∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (∑ m ∈ M_set, coeff m * (Δ m s - Δ m (hLo : ℝ)))| ≤
      (W (hLo : ℝ) - W (hHi : ℝ)) * B_err := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hler
      (f := fun s => g s * (∑ m ∈ M_set, coeff m * (Δ m s - Δ m (hLo : ℝ))))
    have h2 : (∫ s in (hLo : ℝ)..(hHi : ℝ), |g s * (∑ m ∈ M_set, coeff m * (Δ m s - Δ m (hLo : ℝ)))|) ≤
        ∫ s in (hLo : ℝ)..(hHi : ℝ), g s * B_err := by
      have hint_lhs : IntervalIntegrable (fun s => |g s * (∑ m ∈ M_set, coeff m * (Δ m s - Δ m (hLo : ℝ)))|) volume (hLo : ℝ) (hHi : ℝ) := by
        have hsum := IntervalIntegrable.sum M_set hΔ_int
        have hrew : (fun s => |g s * (∑ m ∈ M_set, coeff m * (Δ m s - Δ m (hLo : ℝ)))|) =
            fun s => |(∑ m ∈ M_set, fun t => coeff m * (g t * (Δ m t - Δ m (hLo : ℝ)))) s| := by
          funext s; congr 1; rw [Finset.sum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
        rw [hrew]; exact hsum.abs
      refine intervalIntegral.integral_mono_on hler hint_lhs (hg_cont.mul continuousOn_const).intervalIntegrable (fun s hs => ?_)
      have hgs_nn : 0 ≤ g s := div_nonneg (le_of_lt ha_pos) (by linarith [hpos_Na s (Set.uIcc_of_le hler ▸ hs)])
      rw [abs_mul, abs_of_nonneg hgs_nn]
      exact mul_le_mul_of_nonneg_left (hΔ_bd s hs) hgs_nn
    have h3 : (∫ s in (hLo : ℝ)..(hHi : ℝ), g s * B_err) = (W (hLo : ℝ) - W (hHi : ℝ)) * B_err := by
      rw [intervalIntegral.integral_mul_const]
      have hftc := hW_ftc (hLo : ℝ) ⟨le_rfl, hler⟩
      have hg_eq : (∫ s in (hLo : ℝ)..(hHi : ℝ), g s) = W (hLo : ℝ) - W (hHi : ℝ) := by linarith
      rw [hg_eq]
    exact h1.trans (h2.trans (le_of_eq h3))
  rw [hmain_eq]
  have hBerr_nn : 0 ≤ B_err := (abs_nonneg _).trans (hΔ_bd (hHi : ℝ) ⟨hler, le_rfl⟩)
  have htri := abs_add_le
    (W (hHi : ℝ) * (∑ m ∈ M_set, coeff m * (Δ m (hHi : ℝ) - Δ m (hLo : ℝ))))
    (∫ s in (hLo : ℝ)..(hHi : ℝ), g s * (∑ m ∈ M_set, coeff m * (Δ m s - Δ m (hLo : ℝ))))
  have hpart1 : |W (hHi : ℝ) * (∑ m ∈ M_set, coeff m * (Δ m (hHi : ℝ) - Δ m (hLo : ℝ)))| ≤ W (hHi : ℝ) * B_err := by
    rw [abs_mul, abs_of_nonneg hW_Hi_nn]
    exact mul_le_mul_of_nonneg_left (hΔ_bd (hHi : ℝ) ⟨hler, le_rfl⟩) hW_Hi_nn
  calc _ ≤ W (hHi : ℝ) * B_err + (W (hLo : ℝ) - W (hHi : ℝ)) * B_err := by linarith
    _ = W (hLo : ℝ) * B_err := by ring
    _ ≤ Real.log (N : ℝ) * B_err := mul_le_mul_of_nonneg_right hW_Lo_le hBerr_nn
    _ = 2 * Real.log (N : ℝ) * C_c * C_BV * (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A := by dsimp only [B_err]; ring

/-- Elementary arithmetic-progression count upper bound on `Ioc hLo hHi`:
`#{h ∈ Ioc hLo hHi : m ∣ (N - a * h)} ≤ (hHi - hLo) / m + 1` whenever `1 ≤ m` and `Nat.Coprime a m`. -/
private lemma typeI_ap_count_le {N a m hLo hHi : ℕ} (hm : 1 ≤ m) (hle : hLo ≤ hHi)
    (hHi_le : a * hHi ≤ N) (hcop_a : Nat.Coprime a m) (hcop_N : Nat.Coprime N m) :
    (((Finset.Ioc hLo hHi).filter (fun h => m ∣ (N - a * h))).card : ℝ) ≤
      ((hHi - hLo : ℕ) : ℝ) / (m : ℝ) + 1 := by
  set S := (Finset.Ioc hLo hHi).filter (fun h => m ∣ (N - a * h))
  have hprop := (typeIResidueClass_props hm hcop_a hcop_N).2
  set c := typeIResidueClass N a m
  have hinj : Set.InjOn (fun h : ℕ => (h - (hLo + 1)) / m) (S : Set ℕ) := by
    intro h₁ hh₁ h₂ hh₂ heq
    dsimp only at heq
    rcases Finset.mem_filter.mp hh₁ with ⟨hI₁, hd₁⟩
    rcases Finset.mem_filter.mp hh₂ with ⟨hI₂, hd₂⟩
    have hmod₁ : h₁ % m = c % m := (hprop h₁ ((Nat.mul_le_mul_left a (Finset.mem_Ioc.mp hI₁).2).trans hHi_le)).mp hd₁
    have hmod₂ : h₂ % m = c % m := (hprop h₂ ((Nat.mul_le_mul_left a (Finset.mem_Ioc.mp hI₂).2).trans hHi_le)).mp hd₂
    have hgt₁ : hLo + 1 ≤ h₁ := (Finset.mem_Ioc.mp hI₁).1
    have hgt₂ : hLo + 1 ≤ h₂ := (Finset.mem_Ioc.mp hI₂).1
    have hrem : (h₁ - (hLo + 1)) % m = (h₂ - (hLo + 1)) % m := by
      letI : NeZero m := ⟨by omega⟩
      rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_sub hgt₁, Nat.cast_sub hgt₂]
      have h12 : (h₁ : ZMod m) = (h₂ : ZMod m) := (ZMod.natCast_eq_natCast_iff' h₁ h₂ m).mpr (hmod₁.trans hmod₂.symm)
      rw [h12]
    have hsub_eq : h₁ - (hLo + 1) = h₂ - (hLo + 1) := by
      rw [← Nat.div_add_mod (h₁ - (hLo + 1)) m, ← Nat.div_add_mod (h₂ - (hLo + 1)) m, heq, hrem]
    omega
  have hsub : S.image (fun h : ℕ => (h - (hLo + 1)) / m) ⊆ Finset.range ((hHi - hLo) / m + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨h, hh, rfl⟩
    have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hh).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  have hcard : S.card ≤ (hHi - hLo) / m + 1 := by
    calc S.card = (S.image (fun h : ℕ => (h - (hLo + 1)) / m)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((hHi - hLo) / m + 1)).card := Finset.card_le_card hsub
      _ = (hHi - hLo) / m + 1 := Finset.card_range _
  have hdiv_le : (((hHi - hLo) / m : ℕ) : ℝ) ≤ ((hHi - hLo : ℕ) : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hm)]
    exact_mod_cast Nat.div_mul_le_self (hHi - hLo) m
  have hcr : (S.card : ℝ) ≤ (((hHi - hLo) / m : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  linarith

/-- Grouped Type I coefficient `ϱ₂(q) = ∑_{d*l = q, d ≤ U, l ≤ U, Z-rough} μ(d) Λ(l)`. -/
private def typeIRho2 (U : ℕ) (Z : ℝ) (q : ℕ) : ℝ :=
  ∑ dl ∈ q.divisorsAntidiagonal.filter (fun dl => dl.1 ≤ U ∧ dl.2 ≤ U ∧ IsZRough Z dl.1 ∧ IsZRough Z dl.2),
    ((ArithmeticFunction.moebius dl.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt dl.2

/-- Pointwise bound `|ϱ₂(q)| ≤ 2 * L` and `A_V(N) ≤ 4 * L^2`. -/
private lemma typeIRho2_abs_and_AV {N U : ℕ} {Z L : ℝ} (hL1 : 1 ≤ L) (hZ10 : 10 ≤ Z)
    (hU1 : 1 ≤ U) (hlogU : Real.log (U : ℝ) ≤ L) (hcard_Z : 16 * L ≤ Z) :
    (∀ q ∈ Finset.Icc 1 (U ^ 2), |typeIRho2 U Z q| ≤ 2 * L) ∧
    (0 ≤ ∑ l ∈ (Finset.Icc 1 U).filter (fun l => IsZRough Z l ∧ Nat.Coprime l N),
        ArithmeticFunction.vonMangoldt l / (l.totient : ℝ) ∧
      (∑ l ∈ (Finset.Icc 1 U).filter (fun l => IsZRough Z l ∧ Nat.Coprime l N),
        ArithmeticFunction.vonMangoldt l / (l.totient : ℝ)) ≤ 4 * L ^ 2) := by
  have hphi_half : ∀ n : ℕ, 1 ≤ n → n ≤ U ^ 2 → IsZRough Z n → (n : ℝ) / 2 ≤ (n.totient : ℝ) := by
    intro n hn1 hnU hRn
    have hlogn : Real.log (n : ℝ) ≤ 2 * L := by
      calc Real.log (n : ℝ) ≤ Real.log ((U : ℝ) ^ 2) := Real.log_le_log (Nat.cast_pos.mpr hn1) (by exact_mod_cast hnU)
        _ = 2 * Real.log (U : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * L := by linarith
    exact zRough_totient_ge_half hn1 hZ10 hRn (by linarith [primeFactors_card_le_two_log hn1])
  have hharm : (∑ n ∈ Finset.Icc 1 U, ((n : ℝ))⁻¹) ≤ 2 * L := by
    have h1 := ConcreteOmega27RE2Mobius.harmonic_sum_le_one_add_log (K := U) (by omega)
    linarith
  have hrho_bd : ∀ q ∈ Finset.Icc 1 (U ^ 2), |typeIRho2 U Z q| ≤ 2 * L := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqU : q ≤ U ^ 2 := (Finset.mem_Icc.mp hq).2
    unfold typeIRho2
    have h1 : |∑ dl ∈ q.divisorsAntidiagonal.filter (fun dl => dl.1 ≤ U ∧ dl.2 ≤ U ∧ IsZRough Z dl.1 ∧ IsZRough Z dl.2),
          ((ArithmeticFunction.moebius dl.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt dl.2| ≤
        ∑ dl ∈ q.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt dl.2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun dl _ => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      nlinarith [abs_moebius_le_one dl.1, ArithmeticFunction.vonMangoldt_nonneg (n := dl.2)]
    have h2 : (∑ dl ∈ q.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt dl.2) = Real.log (q : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun _ l => ArithmeticFunction.vonMangoldt l)]
      have hswap : (∑ d ∈ q.divisors, ArithmeticFunction.vonMangoldt (q / d)) =
          ∑ l ∈ q.divisors, ArithmeticFunction.vonMangoldt l := Nat.sum_div_divisors q _
      rw [hswap, ArithmeticFunction.vonMangoldt_sum]
    have h3 : Real.log (q : ℝ) ≤ 2 * L := by
      calc Real.log (q : ℝ) ≤ Real.log ((U : ℝ) ^ 2) := Real.log_le_log (Nat.cast_pos.mpr hq1) (by exact_mod_cast hqU)
        _ = 2 * Real.log (U : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * L := by linarith
    exact h1.trans (h2.symm ▸ h3)
  set S_U := (Finset.Icc 1 U).filter (fun d => IsZRough Z d ∧ Nat.Coprime d N)
  have hAV_nn : 0 ≤ ∑ l ∈ S_U, ArithmeticFunction.vonMangoldt l / (l.totient : ℝ) :=
    Finset.sum_nonneg (fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
  have hAV_le : (∑ l ∈ S_U, ArithmeticFunction.vonMangoldt l / (l.totient : ℝ)) ≤ 4 * L ^ 2 := by
    have h1 : (∑ l ∈ S_U, ArithmeticFunction.vonMangoldt l / (l.totient : ℝ)) ≤
        ∑ l ∈ Finset.Icc 1 U, (2 * L) * (l : ℝ)⁻¹ := by
      refine (Finset.sum_le_sum (fun l hl => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
      rcases Finset.mem_filter.mp hl with ⟨hlI, hlR, _⟩
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hlI).1
      have hlU : l ≤ U := (Finset.mem_Icc.mp hlI).2
      have hphi := hphi_half l hl1 (hlU.trans (Nat.le_self_pow (by decide : 2 ≠ 0) U)) hlR
      have hLam : ArithmeticFunction.vonMangoldt l ≤ L :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          ((Real.log_le_log (Nat.cast_pos.mpr hl1) (by exact_mod_cast hlU)).trans hlogU)
      have hinv : ((l.totient : ℕ) : ℝ)⁻¹ ≤ 2 * (l : ℝ)⁻¹ := by
        have h := (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))
          (by have : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl1; linarith : 0 < (l : ℝ) / 2)).mpr hphi
        rwa [inv_div, div_eq_mul_inv] at h
      rw [div_eq_mul_inv]
      calc ArithmeticFunction.vonMangoldt l * ((l.totient : ℕ) : ℝ)⁻¹
          ≤ L * (2 * (l : ℝ)⁻¹) := mul_le_mul hLam hinv (by positivity) (by linarith)
        _ = 2 * L * (l : ℝ)⁻¹ := by ring
    calc _ ≤ (2 * L) * ∑ l ∈ Finset.Icc 1 U, (l : ℝ)⁻¹ := by rwa [← Finset.mul_sum] at h1
      _ ≤ (2 * L) * (2 * L) := mul_le_mul_of_nonneg_left hharm (by linarith)
      _ = 4 * L ^ 2 := by ring
  exact ⟨hrho_bd, hAV_nn, hAV_le⟩

/-- Overlap bound `|∑_{q ≤ U^2} ϱ₂(q)/φ(q) - typeIS0 * A_V(N)| ≤ 24 * L^3 / Z`. -/
private lemma typeIRho2_overlap_bound {N U : ℕ} {Z L : ℝ} (hL1 : 1 ≤ L) (hZ10 : 10 ≤ Z)
    (hU1 : 1 ≤ U) (hlogU : Real.log (U : ℝ) ≤ L) (hcard_Z : 16 * L ≤ Z) :
    |(∑ q ∈ (Finset.Icc 1 (U ^ 2)).filter (fun q => IsZRough Z q ∧ Nat.Coprime q N),
        typeIRho2 U Z q / (q.totient : ℝ)) -
      typeIS0 N U Z * (∑ l ∈ (Finset.Icc 1 U).filter (fun l => IsZRough Z l ∧ Nat.Coprime l N),
        ArithmeticFunction.vonMangoldt l / (l.totient : ℝ))| ≤ 24 * L ^ 3 / Z := by
  have hphi_half : ∀ n : ℕ, 1 ≤ n → n ≤ U ^ 2 → IsZRough Z n → (n : ℝ) / 2 ≤ (n.totient : ℝ) := by
    intro n hn1 hnU hRn
    have hlogn : Real.log (n : ℝ) ≤ 2 * L := by
      calc Real.log (n : ℝ) ≤ Real.log ((U : ℝ) ^ 2) := Real.log_le_log (Nat.cast_pos.mpr hn1) (by exact_mod_cast hnU)
        _ = 2 * Real.log (U : ℝ) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * L := by linarith
    exact zRough_totient_ge_half hn1 hZ10 hRn (by linarith [primeFactors_card_le_two_log hn1])
  have hharm : (∑ n ∈ Finset.Icc 1 U, ((n : ℝ))⁻¹) ≤ 2 * L := by
    have h1 := ConcreteOmega27RE2Mobius.harmonic_sum_le_one_add_log (K := U) (by omega)
    linarith
  set S_U := (Finset.Icc 1 U).filter (fun d => IsZRough Z d ∧ Nat.Coprime d N)
  have hgroup : (∑ q ∈ (Finset.Icc 1 (U ^ 2)).filter (fun q => IsZRough Z q ∧ Nat.Coprime q N),
        typeIRho2 U Z q / (q.totient : ℝ)) =
      ∑ d ∈ S_U, ∑ l ∈ S_U,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l).totient : ℝ) := by
    have h1 : ∀ q ∈ (Finset.Icc 1 (U ^ 2)).filter (fun q => IsZRough Z q ∧ Nat.Coprime q N),
        typeIRho2 U Z q / (q.totient : ℝ) =
        ∑ dl ∈ q.divisorsAntidiagonal.filter (fun dl => dl.1 ≤ U ∧ dl.2 ≤ U ∧ IsZRough Z dl.1 ∧ IsZRough Z dl.2),
          ((ArithmeticFunction.moebius dl.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt dl.2 / (q.totient : ℝ) := by
      intro q _; unfold typeIRho2; rw [Finset.sum_div]
    rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨_, dl⟩ _ => ⟨dl.1, dl.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨q, ⟨d, l⟩⟩ h
      rcases Finset.mem_sigma.mp h with ⟨hq, hdl⟩
      rcases Finset.mem_filter.mp hq with ⟨_, _, hqN⟩
      rcases Finset.mem_filter.mp hdl with ⟨hdlA, hdU, hlU, hdR, hlR⟩
      have hmem := Nat.mem_divisorsAntidiagonal.mp hdlA
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => hmem.2 (by rw [← hmem.1, h0, zero_mul]))
      have hl1 : 1 ≤ l := Nat.pos_of_ne_zero (fun h0 => hmem.2 (by rw [← hmem.1, h0, mul_zero]))
      have hcop := Nat.coprime_mul_iff_left.mp (hmem.1.symm ▸ hqN)
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdU⟩, hdR, hcop.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hlU⟩, hlR, hcop.2⟩⟩
    · rintro ⟨q₁, ⟨d₁, l₁⟩⟩ h₁ ⟨q₂, ⟨d₂, l₂⟩⟩ h₂ heq
      dsimp only at heq
      have hd : d₁ = d₂ := congrArg Sigma.fst heq
      have hl : l₁ = l₂ := by simpa only [Sigma.mk.inj_iff, hd, heq_eq_eq, true_and] using heq
      have hp₁ : d₁ * l₁ = q₁ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).1).1
      have hp₂ : d₂ * l₂ = q₂ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).1).1
      have hq : q₁ = q₂ := by rw [← hp₁, ← hp₂, hd, hl]
      subst hq; subst hd; subst hl; rfl
    · rintro ⟨d, l⟩ h
      rcases Finset.mem_sigma.mp h with ⟨hd, hl⟩
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdR, hdN⟩
      rcases Finset.mem_filter.mp hl with ⟨hlI, hlR, hlN⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hlI).1
      have hdl_le : d * l ≤ U ^ 2 := by rw [sq]; exact Nat.mul_le_mul (Finset.mem_Icc.mp hdI).2 (Finset.mem_Icc.mp hlI).2
      refine ⟨⟨d * l, (d, l)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hdl_le⟩,
        isZRough_mul_iff.mpr ⟨hdR, hlR⟩, Nat.coprime_mul_iff_left.mpr ⟨hdN, hlN⟩⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt (mul_pos hd1 hl1)⟩,
          (Finset.mem_Icc.mp hdI).2, (Finset.mem_Icc.mp hlI).2, hdR, hlR⟩⟩, rfl⟩
    · rintro ⟨q, ⟨d, l⟩⟩ h
      have hp : d * l = q := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).1).1
      dsimp only; rw [hp]
  have hfact : typeIS0 N U Z * (∑ l ∈ S_U, ArithmeticFunction.vonMangoldt l / (l.totient : ℝ)) =
      ∑ d ∈ S_U, ∑ l ∈ S_U,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l / ((d.totient : ℝ) * (l.totient : ℝ)) := by
    unfold typeIS0
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l _ => by ring)
  rw [hgroup, hfact, ← Finset.sum_sub_distrib]
  have hsub_eq : (∑ d ∈ S_U, ((∑ l ∈ S_U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l).totient : ℝ)) -
      (∑ l ∈ S_U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l / ((d.totient : ℝ) * (l.totient : ℝ))))) =
      ∑ p ∈ (S_U ×ˢ S_U).filter (fun p => ¬ Nat.Coprime p.1 p.2 ∧ IsPrimePow p.2),
        ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2 *
          ((((p.1 * p.2).totient : ℕ) : ℝ)⁻¹ - ((p.1.totient : ℝ) * (p.2.totient : ℝ))⁻¹) := by
    have h1 : (∑ d ∈ S_U, ((∑ l ∈ S_U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l / ((d * l).totient : ℝ)) -
        (∑ l ∈ S_U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l / ((d.totient : ℝ) * (l.totient : ℝ))))) =
        ∑ p ∈ S_U ×ˢ S_U, ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2 *
          ((((p.1 * p.2).totient : ℕ) : ℝ)⁻¹ - ((p.1.totient : ℝ) * (p.2.totient : ℝ))⁻¹) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl (fun l _ => by ring)
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun ⟨d, l⟩ hp hnot => ?_)
    by_cases hcop : Nat.Coprime d l
    · rw [Nat.totient_mul hcop, Nat.cast_mul, sub_self, mul_zero]
    · have hnp : ¬ IsPrimePow l := fun hpp => hnot (Finset.mem_filter.mpr ⟨hp, hcop, hpp⟩)
      rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnp, mul_zero, zero_mul]
  rw [hsub_eq]
  set Bad := (S_U ×ˢ S_U).filter (fun p => ¬ Nat.Coprime p.1 p.2 ∧ IsPrimePow p.2)
  have hbad_div : ∀ p ∈ Bad, p.2.minFac ∣ p.1 ∧ Z < (p.2.minFac : ℝ) ∧ 1 ≤ p.1 / p.2.minFac ∧ p.1 / p.2.minFac ≤ U := by
    intro ⟨d, l⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hncop, hpp⟩
    rcases Finset.mem_product.mp hprod with ⟨hd, hl⟩
    rcases Finset.mem_filter.mp hd with ⟨hdI, _, _⟩
    rcases Finset.mem_filter.mp hl with ⟨_, hlR, _⟩
    rcases (isPrimePow_nat_iff l).mp hpp with ⟨q, k, hq, hk, rfl⟩
    have hmf : (q ^ k).minFac = q := by
      have h1 := Nat.minFac_prime (show q ^ k ≠ 1 by exact Nat.ne_of_gt (one_lt_pow₀ hq.one_lt (by omega)))
      have h2 := Nat.minFac_dvd (q ^ k)
      exact (Nat.prime_dvd_prime_iff_eq h1 hq).mp (h1.dvd_of_dvd_pow h2)
    rw [hmf]
    have hqd : q ∣ d := by
      by_contra hnd
      exact hncop ((hq.coprime_iff_not_dvd.mpr hnd).symm.pow_right k)
    have hqZ : Z < (q : ℝ) := hlR q hq (dvd_pow_self q (by omega))
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    exact ⟨hqd, hqZ, Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hq.pos, (Nat.div_le_self d q).trans (Finset.mem_Icc.mp hdI).2⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1 / p.2.minFac, p.2)) (Bad : Set (ℕ × ℕ)) := by
    intro ⟨d₁, l₁⟩ h₁ ⟨d₂, l₂⟩ h₂ heq
    dsimp only at heq
    have hdiv₁ : l₁.minFac ∣ d₁ := (hbad_div (d₁, l₁) h₁).1
    have hdiv₂ : l₂.minFac ∣ d₂ := (hbad_div (d₂, l₂) h₂).1
    have hl : l₁ = l₂ := congrArg Prod.snd heq
    have hq : d₁ / l₁.minFac = d₂ / l₂.minFac := congrArg Prod.fst heq
    have hd : d₁ = d₂ := by rw [← Nat.div_mul_cancel hdiv₁, ← Nat.div_mul_cancel hdiv₂, hq, hl]
    exact Prod.ext hd hl
  have himg_sub : Bad.image (fun p : ℕ × ℕ => (p.1 / p.2.minFac, p.2)) ⊆ Finset.Icc 1 U ×ˢ Finset.Icc 1 U := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨d, l⟩, hdl, rfl⟩
    have hb := hbad_div _ hdl
    have hlI := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hdl).1).2).1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2⟩, hlI⟩
  have hpt_bd : ∀ p ∈ Bad,
      |((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2 *
        ((((p.1 * p.2).totient : ℕ) : ℝ)⁻¹ - ((p.1.totient : ℝ) * (p.2.totient : ℝ))⁻¹)| ≤
      (6 * L / Z) * ((p.1 / p.2.minFac : ℕ) : ℝ)⁻¹ * (p.2 : ℝ)⁻¹ := by
    intro ⟨d, l⟩ hp
    have hb := hbad_div (d, l) hp
    dsimp only at hb
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hd, hl⟩
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdR, _⟩
    rcases Finset.mem_filter.mp hl with ⟨hlI, hlR, _⟩
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hlI).1
    have hdU : d ≤ U := (Finset.mem_Icc.mp hdI).2
    have hlU : l ≤ U := (Finset.mem_Icc.mp hlI).2
    have hphi_d := hphi_half d hd1 (hdU.trans (Nat.le_self_pow (by decide : 2 ≠ 0) U)) hdR
    have hphi_l := hphi_half l hl1 (hlU.trans (Nat.le_self_pow (by decide : 2 ≠ 0) U)) hlR
    have hphi_dl := hphi_half (d * l) (by nlinarith) (by rw [sq]; exact Nat.mul_le_mul hdU hlU) (isZRough_mul_iff.mpr ⟨hdR, hlR⟩)
    have hinv_dl : (((d * l).totient : ℕ) : ℝ)⁻¹ ≤ 2 / ((d : ℝ) * (l : ℝ)) := by
      have hpos : 0 < ((d * l : ℕ) : ℝ) / 2 := by positivity
      have h := (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by nlinarith))) hpos).mpr hphi_dl
      rw [inv_div, Nat.cast_mul] at h; exact h
    have hinv_d_l : ((d.totient : ℝ) * (l.totient : ℝ))⁻¹ ≤ 4 / ((d : ℝ) * (l : ℝ)) := by
      have hprod : ((d : ℝ) * (l : ℝ)) / 4 ≤ (d.totient : ℝ) * (l.totient : ℝ) := by
        have := mul_le_mul hphi_d hphi_l (by positivity) (Nat.cast_nonneg _)
        linarith
      have h := (inv_le_inv₀ (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))
        (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))) (by positivity)).mpr hprod
      rwa [inv_div] at h
    have hdiff_abs : |(((d * l).totient : ℕ) : ℝ)⁻¹ - ((d.totient : ℝ) * (l.totient : ℝ))⁻¹| ≤ 6 / ((d : ℝ) * (l : ℝ)) := by
      have hnn1 : (0 : ℝ) ≤ (((d * l).totient : ℕ) : ℝ)⁻¹ := by positivity
      have hnn2 : (0 : ℝ) ≤ ((d.totient : ℝ) * (l.totient : ℝ))⁻¹ := by positivity
      have hadd6 : 2 / ((d : ℝ) * (l : ℝ)) + 4 / ((d : ℝ) * (l : ℝ)) = 6 / ((d : ℝ) * (l : ℝ)) := by ring
      rw [abs_le]; constructor <;> linarith
    have hmu := abs_moebius_le_one d
    have hLam : ArithmeticFunction.vonMangoldt l ≤ L :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_log (Nat.cast_pos.mpr hl1) (by exact_mod_cast hlU)).trans hlogU)
    have hd_split : (d : ℝ) = ((d / l.minFac : ℕ) : ℝ) * (l.minFac : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hb.1).symm
    have hinv_mf : (l.minFac : ℝ)⁻¹ ≤ Z⁻¹ := (inv_le_inv₀ (by linarith) (by linarith)).mpr (le_of_lt hb.2.1)
    rw [abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * ArithmeticFunction.vonMangoldt l *
            |(((d * l).totient : ℕ) : ℝ)⁻¹ - ((d.totient : ℝ) * (l.totient : ℝ))⁻¹|
        ≤ 1 * L * (6 / ((d : ℝ) * (l : ℝ))) :=
          mul_le_mul (mul_le_mul hmu hLam ArithmeticFunction.vonMangoldt_nonneg zero_le_one) hdiff_abs (abs_nonneg _) (by linarith)
      _ = 6 * L * (l.minFac : ℝ)⁻¹ * ((d / l.minFac : ℕ) : ℝ)⁻¹ * (l : ℝ)⁻¹ := by
          rw [hd_split]; ring
      _ ≤ 6 * L * Z⁻¹ * ((d / l.minFac : ℕ) : ℝ)⁻¹ * (l : ℝ)⁻¹ := by gcongr
      _ = (6 * L / Z) * ((d / l.minFac : ℕ) : ℝ)⁻¹ * (l : ℝ)⁻¹ := by ring
  calc |∑ p ∈ Bad, ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2 *
          ((((p.1 * p.2).totient : ℕ) : ℝ)⁻¹ - ((p.1.totient : ℝ) * (p.2.totient : ℝ))⁻¹)|
      ≤ ∑ p ∈ Bad, (6 * L / Z) * ((p.1 / p.2.minFac : ℕ) : ℝ)⁻¹ * (p.2 : ℝ)⁻¹ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_bd)
    _ = ∑ x ∈ Bad.image (fun p : ℕ × ℕ => (p.1 / p.2.minFac, p.2)), (6 * L / Z) * (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ :=
        (Finset.sum_image (f := fun x : ℕ × ℕ => (6 * L / Z) * (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹)
          (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ x ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 U, (6 * L / Z) * (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
    _ = (6 * L / Z) * (∑ d' ∈ Finset.Icc 1 U, (d' : ℝ)⁻¹) * (∑ l ∈ Finset.Icc 1 U, (l : ℝ)⁻¹) := by
        rw [Finset.sum_product]
        calc (∑ x ∈ Finset.Icc 1 U, ∑ y ∈ Finset.Icc 1 U, 6 * L / Z * (x : ℝ)⁻¹ * (y : ℝ)⁻¹)
            = ∑ x ∈ Finset.Icc 1 U, (6 * L / Z * (x : ℝ)⁻¹) * ∑ y ∈ Finset.Icc 1 U, (y : ℝ)⁻¹ :=
                Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
          _ = (∑ x ∈ Finset.Icc 1 U, 6 * L / Z * (x : ℝ)⁻¹) * ∑ y ∈ Finset.Icc 1 U, (y : ℝ)⁻¹ :=
                (Finset.sum_mul _ _ _).symm
          _ = 6 * L / Z * (∑ x ∈ Finset.Icc 1 U, (x : ℝ)⁻¹) * ∑ y ∈ Finset.Icc 1 U, (y : ℝ)⁻¹ := by
                rw [← Finset.mul_sum]
    _ ≤ (6 * L / Z) * (2 * L) * (2 * L) := by
        have h1 := mul_le_mul hharm hharm (Finset.sum_nonneg (fun _ _ => by positivity)) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * L / Z)
        linarith
    _ = 24 * L ^ 3 / Z := by ring

/-- Change of variables `u = N - a * t` and integer-endpoint snap `(hLo, hHi) → (L_a, H_a)` for
both the unweighted (`liApprox`) and weighted (`log(N - a * t) / log t`) Type I integrals. -/
private lemma typeI_integral_snap_and_cov {N a hLo hHi : ℕ} {x y : ℝ}
    (ha1 : 1 ≤ a) (hx4 : 4 ≤ x) (hxy : x < y) (hN4x : (N : ℝ) = 4 * x)
    (hLa3 : (3 : ℝ) ≤ ((N : ℝ) - y) / (a : ℝ))
    (hhLo : hLo = Nat.ceil (((N : ℝ) - y) / (a : ℝ)) - 1)
    (hhHi : hHi = Nat.ceil (((N : ℝ) - x) / (a : ℝ)) - 1) :
    |(liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) -
      (a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹| ≤ 4 ∧
    |(∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) -
      (a : ℝ)⁻¹ * ∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹| ≤
      4 * Real.log (N : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  set L_a : ℝ := ((N : ℝ) - y) / (a : ℝ)
  set H_a : ℝ := ((N : ℝ) - x) / (a : ℝ)
  have hLH : L_a < H_a := div_lt_div_of_pos_right (by linarith) ha_pos
  have hceil_Lo : 3 ≤ Nat.ceil L_a := by exact_mod_cast (hLa3.trans (Nat.le_ceil L_a))
  have hceil_Hi : 3 ≤ Nat.ceil H_a := by exact_mod_cast (hLa3.trans ((le_of_lt hLH).trans (Nat.le_ceil H_a)))
  have hhLo_bounds : L_a - 1 ≤ (hLo : ℝ) ∧ (hLo : ℝ) ≤ L_a := by
    rw [hhLo, Nat.cast_sub (by omega), Nat.cast_one]
    exact ⟨by linarith [Nat.le_ceil L_a], by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ L_a)]⟩
  have hhHi_bounds : H_a - 1 ≤ (hHi : ℝ) ∧ (hHi : ℝ) ≤ H_a := by
    rw [hhHi, Nat.cast_sub (by omega), Nat.cast_one]
    exact ⟨by linarith [Nat.le_ceil H_a], by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ H_a)]⟩
  have hLo2 : (2 : ℝ) ≤ (hLo : ℝ) := by linarith
  have hhLo_le_Hi : (hLo : ℝ) ≤ (hHi : ℝ) := by
    have : Nat.ceil L_a ≤ Nat.ceil H_a := Nat.ceil_mono (le_of_lt hLH)
    rw [hhLo, hhHi]; exact_mod_cast (show Nat.ceil L_a - 1 ≤ Nat.ceil H_a - 1 by omega)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h21 : (2 : ℕ) * ((1 : ℝ) / 2) = 1 := by norm_num
      rw [h21]; have := Real.exp_one_lt_d9; nlinarith
    have h1 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hcov : ∀ f : ℝ → ℝ, (∫ t in L_a..H_a, f ((N : ℝ) - (a : ℝ) * t)) = (a : ℝ)⁻¹ * ∫ u in x..y, f u := by
    intro f
    have h1 := intervalIntegral.integral_comp_mul_left (fun v => f ((N : ℝ) - v)) (ne_of_gt ha_pos) (a := L_a) (b := H_a)
    have h2 := intervalIntegral.integral_comp_sub_left f (N : ℝ) (a := (a : ℝ) * L_a) (b := (a : ℝ) * H_a)
    have haL : (a : ℝ) * L_a = (N : ℝ) - y := mul_div_cancel₀ _ (ne_of_gt ha_pos)
    have haH : (a : ℝ) * H_a = (N : ℝ) - x := mul_div_cancel₀ _ (ne_of_gt ha_pos)
    rw [haL, haH] at h1 h2
    have hsub1 : (N : ℝ) - ((N : ℝ) - x) = x := by ring
    have hsub2 : (N : ℝ) - ((N : ℝ) - y) = y := by ring
    rw [hsub1, hsub2] at h2
    have hrew : (∫ t in L_a..H_a, f ((N : ℝ) - (a : ℝ) * t)) =
        (a : ℝ)⁻¹ • ∫ v in ((N : ℝ) - y)..((N : ℝ) - x), f ((N : ℝ) - v) := by
      simpa [smul_eq_mul] using h1
    rw [hrew, smul_eq_mul, h2]
  have hsnap : ∀ (F : ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ContinuousOn F (Set.Icc (hLo : ℝ) H_a) →
      (∀ t ∈ Set.Icc (hLo : ℝ) H_a, |F t| ≤ M) →
      |(∫ t in (hLo : ℝ)..(hHi : ℝ), F t) - ∫ t in L_a..H_a, F t| ≤ 2 * M := by
    intro F M hM hF_cont hF_bd
    have hint : ∀ u v : ℝ, (hLo : ℝ) ≤ u → u ≤ v → v ≤ H_a → IntervalIntegrable F volume u v := fun u v hu huv hv =>
      (hF_cont.mono (by rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Icc hu hv)).intervalIntegrable
    have hsplit1 : (∫ t in (hLo : ℝ)..H_a, F t) = (∫ t in (hLo : ℝ)..(hHi : ℝ), F t) + ∫ t in (hHi : ℝ)..H_a, F t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint (hLo : ℝ) (hHi : ℝ) le_rfl hhLo_le_Hi hhHi_bounds.2)
        (hint (hHi : ℝ) H_a hhLo_le_Hi hhHi_bounds.2 le_rfl)).symm
    have hsplit2 : (∫ t in (hLo : ℝ)..H_a, F t) = (∫ t in (hLo : ℝ)..L_a, F t) + ∫ t in L_a..H_a, F t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint (hLo : ℝ) L_a le_rfl hhLo_bounds.2 (le_of_lt hLH))
        (hint L_a H_a hhLo_bounds.2 (le_of_lt hLH) le_rfl)).symm
    have hdiff : (∫ t in (hLo : ℝ)..(hHi : ℝ), F t) - ∫ t in L_a..H_a, F t =
        (∫ t in (hLo : ℝ)..L_a, F t) - ∫ t in (hHi : ℝ)..H_a, F t := by linarith
    have hbd_seg : ∀ u v : ℝ, (hLo : ℝ) ≤ u → u ≤ v → v ≤ H_a → v - u ≤ 1 → |∫ t in u..v, F t| ≤ M := by
      intro u v hu huv hv hlen
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) huv (f := F)
      have h2 : (∫ t in u..v, |F t|) ≤ ∫ _t in u..v, M :=
        intervalIntegral.integral_mono_on huv (hint u v hu huv hv).abs intervalIntegrable_const
          (fun t ht => hF_bd t ⟨hu.trans ht.1, ht.2.trans hv⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      exact h1.trans (h2.trans (by nlinarith))
    rw [hdiff]
    have h1 := hbd_seg (hLo : ℝ) L_a le_rfl hhLo_bounds.2 (le_of_lt hLH) (by linarith)
    have h2 := hbd_seg (hHi : ℝ) H_a hhLo_le_Hi hhHi_bounds.2 le_rfl (by linarith)
    have htri := abs_sub (∫ t in (hLo : ℝ)..L_a, F t) (∫ t in (hHi : ℝ)..H_a, F t)
    linarith
  have hinv_cont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc 2 H_a) :=
    ContinuousOn.inv₀ (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1])))
      (fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1])))
  have hinv_bd : ∀ t ∈ Set.Icc (hLo : ℝ) H_a, |(Real.log t)⁻¹| ≤ 2 := by
    intro t ht
    have hlog_ge : (1 : ℝ) / 2 ≤ Real.log t := hlog2_ge.trans (Real.log_le_log (by norm_num) (by linarith [ht.1]))
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    have h := (inv_le_inv₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlog_ge
    norm_num at h; exact h
  refine ⟨?_, ?_⟩
  · have hli_eq : liApprox (hHi : ℝ) - liApprox (hLo : ℝ) = ∫ t in (hLo : ℝ)..(hHi : ℝ), (Real.log t)⁻¹ := by
      unfold liApprox
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hinv_cont.mono (by rw [Set.uIcc_of_le hLo2]; exact Set.Icc_subset_Icc_right (hhLo_bounds.2.trans (le_of_lt hLH)))).intervalIntegrable)
        ((hinv_cont.mono (by rw [Set.uIcc_of_le hhLo_le_Hi]; exact Set.Icc_subset_Icc hLo2 hhHi_bounds.2)).intervalIntegrable)
      linarith
    have hcov1 : (∫ t in L_a..H_a, (Real.log t)⁻¹) =
        (a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹ := by
      have hrew : (∫ t in L_a..H_a, (Real.log t)⁻¹) =
          ∫ t in L_a..H_a, (Real.log (((N : ℝ) - ((N : ℝ) - (a : ℝ) * t)) / (a : ℝ)))⁻¹ := by
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        have : ((N : ℝ) - ((N : ℝ) - (a : ℝ) * t)) / (a : ℝ) = t := by field_simp [ne_of_gt ha_pos]; ring
        rw [this]
      rw [hrew]; exact hcov (fun u => (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹)
    rw [hli_eq, ← hcov1]
    have h := hsnap (fun t => (Real.log t)⁻¹) 2 (by norm_num) (hinv_cont.mono (Set.Icc_subset_Icc_left hLo2)) hinv_bd
    linarith
  · have hcov2 : (∫ t in L_a..H_a, Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) =
        (a : ℝ)⁻¹ * ∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹ := by
      have hrew : (∫ t in L_a..H_a, Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) =
          ∫ t in L_a..H_a, Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log (((N : ℝ) - ((N : ℝ) - (a : ℝ) * t)) / (a : ℝ)))⁻¹ := by
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        have : ((N : ℝ) - ((N : ℝ) - (a : ℝ) * t)) / (a : ℝ) = t := by field_simp [ne_of_gt ha_pos]; ring
        rw [this]
      rw [hrew]; exact hcov (fun u => Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹)
    rw [← hcov2]
    have hW_cont : ContinuousOn (fun t : ℝ => Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) (Set.Icc (hLo : ℝ) H_a) := by
      refine ContinuousOn.mul (Real.continuousOn_log.comp (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_)
        (hinv_cont.mono (Set.Icc_subset_Icc_left hLo2))
      intro t ht
      have h1 : (a : ℝ) * t ≤ (a : ℝ) * H_a := mul_le_mul_of_nonneg_left ht.2 (le_of_lt ha_pos)
      have haH : (a : ℝ) * H_a = (N : ℝ) - x := mul_div_cancel₀ _ (ne_of_gt ha_pos)
      exact ne_of_gt (by linarith)
    have hW_bd : ∀ t ∈ Set.Icc (hLo : ℝ) H_a, |Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹| ≤ 2 * Real.log (N : ℝ) := by
      intro t ht
      have h1 : (a : ℝ) * t ≤ (a : ℝ) * H_a := mul_le_mul_of_nonneg_left ht.2 (le_of_lt ha_pos)
      have haH : (a : ℝ) * H_a = (N : ℝ) - x := mul_div_cancel₀ _ (ne_of_gt ha_pos)
      have hge1 : (1 : ℝ) ≤ (N : ℝ) - (a : ℝ) * t := by linarith
      have hleN : (N : ℝ) - (a : ℝ) * t ≤ (N : ℝ) := by linarith [mul_nonneg (le_of_lt ha_pos) (show 0 ≤ t by linarith [ht.1])]
      have hlog_bd : |Real.log ((N : ℝ) - (a : ℝ) * t)| ≤ Real.log (N : ℝ) := by
        rw [abs_of_nonneg (Real.log_nonneg hge1)]; exact Real.log_le_log (by linarith) hleN
      rw [abs_mul]
      have h2 := mul_le_mul hlog_bd (hinv_bd t ht) (abs_nonneg _) (Real.log_nonneg (by linarith))
      linarith
    have h := hsnap (fun t => Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) (2 * Real.log (N : ℝ))
      (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ))]) hW_cont hW_bd
    linarith

/-- Prime-product roughness modulus `P_{aN} = ∏_{3 ≤ p ≤ ⌊Z⌋, prime, p ∤ a*N} p`. -/
private def typeIPaN (Z : ℝ) (a N : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 3 (Nat.floor Z)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ a * N), p

/-- Exact arithmetic rewrite for a single mark `a ∈ omega27MarkSet N L` and `Z`-rough modulus `q ≤ Q_max`:
1. If `¬ Nat.Coprime q N`, the inner `r`-sum vanishes identically.
2. If `Nat.Coprime q N`, it equals the prime sum over `h ∈ Ioc hLo hHi` with `q ∣ (N - a * h)` and
   `Nat.Coprime (N - a * h) (typeIPaN Z a N)`. -/
private lemma typeI_single_a_rewrite {N a Q_max q hLo hHi : ℕ} {x y Z L : ℝ}
    (hNeven : Even N) (hL1 : 1 ≤ L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (ha : a ∈ omega27MarkSet N L) (hx4 : 4 ≤ x) (hxy : x < y)
    (hZ_gt_a : Real.exp (2 * L ^ (0.002 : ℝ)) < Z)
    (hLa_gt : max Z (Q_max : ℝ) < ((N : ℝ) - y) / (a : ℝ))
    (hhLo : hLo = Nat.ceil (((N : ℝ) - y) / (a : ℝ)) - 1)
    (hhHi : hHi = Nat.ceil (((N : ℝ) - x) / (a : ℝ)) - 1)
    (hq1 : 1 ≤ q) (hqQ : q ≤ Q_max) (hqR : IsZRough Z q) (W : ℕ → ℝ) :
    (¬ Nat.Coprime q N →
      (∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y ∧
          q * r < N ∧ a ∣ (N - q * r) ∧ Nat.Prime ((N - q * r) / a)), W (q * r)) = 0) ∧
    (Nat.Coprime q N →
      Nat.Coprime q a ∧
      (∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y ∧
          q * r < N ∧ a ∣ (N - q * r) ∧ Nat.Prime ((N - q * r) / a)), W (q * r)) =
      ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) (typeIPaN Z a N)),
        W (N - a * h)) := by
  have hprops := mem_omega27MarkSet_props hL1 hP_disj ha
  have ha_cop_N : Nat.Coprime a N := hprops.2.1
  have ha2 : 2 ≤ a := hprops.2.2.1
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_cop_a : Nat.Coprime q a := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set p := (Nat.gcd q a).minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne
    have hpq : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left q a)
    have hpa : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right q a)
    have h1 : Z < (p : ℝ) := hqR p hp hpq
    have h2 : (p : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ)) := (hprops.2.2.2.2.2 p hp hpa).2
    linarith
  have hZ_pos : 0 < Z := lt_trans (Real.exp_pos _) hZ_gt_a
  have hLa_pos : 0 < ((N : ℝ) - y) / (a : ℝ) := lt_of_lt_of_le hZ_pos (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hLa_gt))
  have hceil_Lo_pos : 1 ≤ Nat.ceil (((N : ℝ) - y) / (a : ℝ)) := Nat.ceil_pos.mpr hLa_pos
  have hceil_Hi_pos : 1 ≤ Nat.ceil (((N : ℝ) - x) / (a : ℝ)) :=
    Nat.ceil_pos.mpr (lt_trans hLa_pos (div_lt_div_of_pos_right (by linarith) ha_pos))
  have hIoc_iff : ∀ h : ℕ, h ∈ Finset.Ioc hLo hHi ↔
      ((N : ℝ) - y) / (a : ℝ) ≤ (h : ℝ) ∧ (h : ℝ) < ((N : ℝ) - x) / (a : ℝ) := by
    intro h; rw [Finset.mem_Ioc, hhLo, hhHi]
    have h1 : Nat.ceil (((N : ℝ) - y) / (a : ℝ)) - 1 < h ↔ Nat.ceil (((N : ℝ) - y) / (a : ℝ)) ≤ h := by omega
    have h2 : h ≤ Nat.ceil (((N : ℝ) - x) / (a : ℝ)) - 1 ↔ h < Nat.ceil (((N : ℝ) - x) / (a : ℝ)) := by omega
    rw [h1, h2, Nat.ceil_le, Nat.lt_ceil]
  have hxy_iff : ∀ k : ℕ, Nat.floor x < k ∧ k ≤ Nat.floor y ↔ x < (k : ℝ) ∧ (k : ℝ) ≤ y := by
    intro k; rw [Nat.floor_lt (by linarith), Nat.le_floor_iff (by linarith)]
  refine ⟨fun hncop => ?_, fun hcop_qN => ⟨hq_cop_a, ?_⟩⟩
  · refine Finset.sum_eq_zero (fun r hr => ?_)
    exfalso
    rcases Finset.mem_filter.mp hr with ⟨_, _, hlo, hhi, hltN, hdvd_a, hpr_h⟩
    have hxy_k := (hxy_iff (q * r)).mp ⟨hlo, hhi⟩
    set h : ℕ := (N - q * r) / a
    have hah_eq : a * h = N - q * r := Nat.mul_div_cancel' hdvd_a
    have hh_ge : ((N : ℝ) - y) / (a : ℝ) ≤ (h : ℝ) := by
      rw [div_le_iff₀ ha_pos]
      have h1 : (h : ℝ) * (a : ℝ) = (N : ℝ) - ((q * r : ℕ) : ℝ) := by
        have hcast : ((a * h : ℕ) : ℝ) = ((N - q * r : ℕ) : ℝ) := by exact_mod_cast hah_eq
        rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hltN)] at hcast
        linarith
      linarith
    set p := (Nat.gcd q N).minFac
    have hp : Nat.Prime p := Nat.minFac_prime (fun h => hncop (Nat.coprime_iff_gcd_eq_one.mpr h))
    have hpq : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left q N)
    have hpN : p ∣ N := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right q N)
    have hp_dvd_qr : p ∣ q * r := dvd_mul_of_dvd_left hpq r
    have hp_dvd_ah : p ∣ a * h := by rw [hah_eq]; exact Nat.dvd_sub hpN hp_dvd_qr
    have hp_ndvd_a : ¬ p ∣ a := fun hpa =>
      hp.ne_one (Nat.dvd_one.mp (hq_cop_a.gcd_eq_one ▸ Nat.dvd_gcd hpq hpa))
    have hp_dvd_h : p ∣ h := (hp.dvd_mul.mp hp_dvd_ah).resolve_left hp_ndvd_a
    have hp_eq_h : p = h := (Nat.prime_dvd_prime_iff_eq hp hpr_h).mp hp_dvd_h
    have hp_le : (p : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast (Nat.le_of_dvd (by omega) hpq).trans hqQ
    have hQ_lt : (Q_max : ℝ) < ((N : ℝ) - y) / (a : ℝ) := lt_of_le_of_lt (le_max_right _ _) hLa_gt
    rw [hp_eq_h] at hp_le; linarith
  · -- Exact bijection `r ↦ h = (N - q * r) / a`!
    refine Finset.sum_bij (fun r _ => (N - q * r) / a) ?_ ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, hrR, hlo, hhi, hltN, hdvd_a, hpr_h⟩
      have hxy_k := (hxy_iff (q * r)).mp ⟨hlo, hhi⟩
      set h : ℕ := (N - q * r) / a
      have hah_eq : a * h = N - q * r := Nat.mul_div_cancel' hdvd_a
      have hNah_eq : N - a * h = q * r := by omega
      have hhr : (a : ℝ) * (h : ℝ) = (N : ℝ) - ((q * r : ℕ) : ℝ) := by
        have h1 : a * h + q * r = N := by omega
        have h2 : ((a * h : ℕ) : ℝ) + ((q * r : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_mul] at h2; linarith
      have hh_Ioc : h ∈ Finset.Ioc hLo hHi := (hIoc_iff h).mpr
        ⟨(div_le_iff₀ ha_pos).mpr (by linarith), (lt_div_iff₀ ha_pos).mpr (by linarith)⟩
      have hcop_PaN : Nat.Coprime (N - a * h) (typeIPaN Z a N) := by
        rw [hNah_eq]
        refine Nat.Coprime.prod_right (fun p hp => ?_)
        rcases Finset.mem_filter.mp hp with ⟨hI, hpr_p, _⟩
        have hpZ : (p : ℝ) ≤ Z := (Nat.le_floor_iff (le_of_lt hZ_pos)).mp (Finset.mem_Icc.mp hI).2
        have hnd : ¬ p ∣ q * r := fun hd => by
          have hqrR : IsZRough Z (q * r) := isZRough_mul_iff.mpr ⟨hqR, hrR⟩
          linarith [hqrR p hpr_p hd]
        exact (hpr_p.coprime_iff_not_dvd.mpr hnd).symm
      exact Finset.mem_filter.mpr ⟨hh_Ioc, hpr_h, hNah_eq ▸ dvd_mul_right q r, hcop_PaN⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have h1 := Finset.mem_filter.mp hr₁
      have h2 := Finset.mem_filter.mp hr₂
      have hah₁ : a * ((N - q * r₁) / a) = N - q * r₁ := Nat.mul_div_cancel' h1.2.2.2.2.2.1
      have hah₂ : a * ((N - q * r₂) / a) = N - q * r₂ := Nat.mul_div_cancel' h2.2.2.2.2.2.1
      have hqr_eq : q * r₁ = q * r₂ := by
        have heq_sub : N - q * r₁ = N - q * r₂ := by rw [← hah₁, ← hah₂, heq]
        have hlt₁ : q * r₁ < N := h1.2.2.2.2.1
        have hlt₂ : q * r₂ < N := h2.2.2.2.2.1
        omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hqr_eq
    · intro h hh
      rcases Finset.mem_filter.mp hh with ⟨hIoc, hpr_h, hq_dvd, hcop_PaN⟩
      have hh_bd := (hIoc_iff h).mp hIoc
      have hah_lo : (N : ℝ) - y ≤ (a : ℝ) * (h : ℝ) := (div_le_iff₀ ha_pos).mp hh_bd.1 |> fun t => by linarith
      have hah_hi : (a : ℝ) * (h : ℝ) < (N : ℝ) - x := (lt_div_iff₀ ha_pos).mp hh_bd.2 |> fun t => by linarith
      have hah_ltN : a * h < N := by
        have : ((a * h : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hNah_pos : 0 < N - a * h := by omega
      have hNah_xy : x < ((N - a * h : ℕ) : ℝ) ∧ ((N - a * h : ℕ) : ℝ) ≤ y := by
        have h1 : ((N - a * h : ℕ) : ℝ) = (N : ℝ) - (a : ℝ) * (h : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hah_ltN), Nat.cast_mul]
        rw [h1]; exact ⟨by linarith, by linarith⟩
      set r : ℕ := (N - a * h) / q
      have hqr_eq : q * r = N - a * h := Nat.mul_div_cancel' hq_dvd
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hqr_eq; omega)
      have hry : r ≤ Nat.floor y := (Nat.le_floor_iff (by linarith)).mpr (by
        have h1 : (r : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left r (by omega)
        linarith [hqr_eq ▸ hNah_xy.2])
      have hrR : IsZRough Z r := by
        intro p hp hpr_dvd
        by_contra hleZ; push Not at hleZ
        have hp_dvd_Nah : p ∣ N - a * h := hqr_eq ▸ dvd_mul_of_dvd_right hpr_dvd q
        by_cases hp2 : p = 2
        · subst hp2
          have h2N : 2 ∣ N := even_iff_two_dvd.mp hNeven
          have h2ah : 2 ∣ a * h := by
            have : a * h = N - (N - a * h) := by omega
            rw [this]; exact Nat.dvd_sub h2N hp_dvd_Nah
          have h2nd_a : ¬ 2 ∣ a := fun h2a =>
            Nat.prime_two.ne_one (Nat.dvd_one.mp (ha_cop_N.gcd_eq_one ▸ Nat.dvd_gcd h2a h2N))
          have h2h : 2 ∣ h := (Nat.prime_two.dvd_mul.mp h2ah).resolve_left h2nd_a
          have hh2 : h = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr_h).mp h2h).symm
          have hZ_lt : Z < ((N : ℝ) - y) / (a : ℝ) := lt_of_le_of_lt (le_max_left _ _) hLa_gt
          have h2_lt : (2 : ℝ) < Z := by
            have : (1 : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ)) := Real.one_le_exp (by positivity)
            have : (2 : ℝ) < Real.exp (2 * L ^ (0.002 : ℝ)) := by
              have hL002 : (1 : ℝ) ≤ L ^ (0.002 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
              have := Real.add_one_le_exp (2 * L ^ (0.002 : ℝ)); linarith
            linarith
          rw [hh2] at hh_bd; norm_num at hh_bd; linarith
        · have hp3 : 3 ≤ p := by have := hp.two_le; omega
          by_cases hpaN : p ∣ a * N
          · rcases hp.dvd_mul.mp hpaN with hpa | hpN
            · have hp_dvd_ah : p ∣ a * h := dvd_mul_of_dvd_left hpa h
              have hpN : p ∣ N := by
                have : N = (N - a * h) + a * h := by omega
                rw [this]; exact Nat.dvd_add hp_dvd_Nah hp_dvd_ah
              exact hp.ne_one (Nat.dvd_one.mp (ha_cop_N.gcd_eq_one ▸ Nat.dvd_gcd hpa hpN))
            · have hp_dvd_ah : p ∣ a * h := by
                have : a * h = N - (N - a * h) := by omega
                rw [this]; exact Nat.dvd_sub hpN hp_dvd_Nah
              have hp_nd_a : ¬ p ∣ a := fun hpa =>
                hp.ne_one (Nat.dvd_one.mp (ha_cop_N.gcd_eq_one ▸ Nat.dvd_gcd hpa hpN))
              have hp_eq_h : p = h := (Nat.prime_dvd_prime_iff_eq hp hpr_h).mp ((hp.dvd_mul.mp hp_dvd_ah).resolve_left hp_nd_a)
              have hZ_lt : Z < ((N : ℝ) - y) / (a : ℝ) := lt_of_le_of_lt (le_max_left _ _) hLa_gt
              rw [hp_eq_h] at hleZ; linarith
          · have hp_mem : p ∈ (Finset.Icc 3 (Nat.floor Z)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ a * N) :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, (Nat.le_floor_iff (le_of_lt hZ_pos)).mpr hleZ⟩, hp, hpaN⟩
            have hp_dvd_P : p ∣ typeIPaN Z a N := Finset.dvd_prod_of_mem id hp_mem
            exact hp.ne_one (Nat.dvd_one.mp (hcop_PaN.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_Nah hp_dvd_P))
      have hNqr : N - q * r = a * h := by omega
      have hdiv_eq : (N - q * r) / a = h := by rw [hNqr, Nat.mul_div_cancel_left h (by omega)]
      have hqr_ltN : q * r < N := by
        have : 0 < a * h := Nat.mul_pos (by omega) hpr_h.pos
        omega
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hry⟩, hrR,
        ((hxy_iff (q * r)).mpr (hqr_eq ▸ hNah_xy)).1, ((hxy_iff (q * r)).mpr (hqr_eq ▸ hNah_xy)).2,
        hqr_ltN, hNqr ▸ dvd_mul_right a h, hdiv_eq ▸ hpr_h⟩, hdiv_eq⟩
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, _, _, _, hltN, hdvd_a, _⟩
      have hah : a * ((N - q * r) / a) = N - q * r := Nat.mul_div_cancel' hdvd_a
      have heq : N - a * ((N - q * r) / a) = q * r := by omega
      rw [heq]

/-- Helper: Bonferroni truncation bound for a fixed mark `a` and general nonnegative weight `W_h`. -/
private lemma typeI_single_a_bonferroni {N a hLo hHi R_I : ℕ} {Z x C_c M_W : ℝ}
    (ha_pos : (0 : ℝ) < (a : ℝ)) (hLo_le_Hi : hLo ≤ hHi) (hHi_le_N : a * hHi ≤ N)
    (hgap : (1 : ℝ) ≤ (N : ℝ) - (a : ℝ) * (hHi : ℝ))
    (hlen_le : ((hHi - hLo : ℕ) : ℝ) ≤ 2 * (x / (a : ℝ)))
    (hCc_nn : 0 ≤ C_c) (hMW : 0 ≤ M_W) (hPaN_pos : 0 < typeIPaN Z a N) (hPaN_sq : Squarefree (typeIPaN Z a N))
    (Q_set : Finset ℕ) (hQ1 : ∀ q ∈ Q_set, 1 ≤ q)
    (hQ_cop_r : ∀ q ∈ Q_set, ∀ r ∈ (typeIPaN Z a N).divisors,
      Nat.Coprime q r ∧ Nat.Coprime (q * r) a ∧ Nat.Coprime (q * r) N)
    (coeff : ℕ → ℝ) (hcoeff : ∀ q ∈ Q_set, |coeff q| ≤ C_c)
    (W_h : ℕ → ℝ) (hWh : ∀ h ∈ Finset.Ioc hLo hHi, 0 ≤ W_h h ∧ W_h h ≤ M_W) :
    let P_aN := typeIPaN Z a N
    let R_set := P_aN.divisors.filter (fun r => r.primeFactors.card ≤ R_I)
    let R_rem := P_aN.divisors.filter (fun r => r.primeFactors.card = R_I + 1)
    |(∑ q ∈ Q_set, coeff q * ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN), W_h h) -
     (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
        ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), W_h h)| ≤
    M_W * C_c * (2 * (x / (a : ℝ)) * (∑ q ∈ Q_set, (q : ℝ)⁻¹) * (∑ r ∈ R_rem, (r : ℝ)⁻¹) +
      (Q_set.card : ℝ) * (R_rem.card : ℝ)) := by
  intro P_aN R_set R_rem
  have hNah_pos : ∀ h ∈ Finset.Ioc hLo hHi, 0 < N - a * h := by
    intro h hI
    have h1 : (a : ℝ) * (h : ℝ) ≤ (a : ℝ) * (hHi : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Ioc.mp hI).2) (le_of_lt ha_pos)
    have h2 : a * h < N := by exact_mod_cast (show ((a * h : ℕ) : ℝ) < (N : ℝ) by push_cast; linarith)
    omega
  have hdiff_q : ∀ q ∈ Q_set,
      (∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN), W_h h) -
      (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
        ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), W_h h) =
      ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h)),
        W_h h * ((if Nat.Coprime (N - a * h) P_aN then (1 : ℝ) else 0) -
          ∑ r ∈ (Nat.gcd (N - a * h) P_aN).divisors.filter (fun r => r.primeFactors.card ≤ R_I),
            ((ArithmeticFunction.moebius r : ℤ) : ℝ)) := by
    intro q hq
    have hterm1 : (∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN), W_h h) =
        ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h)),
          W_h h * (if Nat.Coprime (N - a * h) P_aN then (1 : ℝ) else 0) := by
      have hrew : (∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h)),
            W_h h * (if Nat.Coprime (N - a * h) P_aN then (1 : ℝ) else 0)) =
          ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h)),
            if Nat.Coprime (N - a * h) P_aN then W_h h else 0 :=
        Finset.sum_congr rfl (fun _ _ => by split_ifs <;> simp)
      rw [hrew, ← Finset.sum_filter]
      congr 1; ext h; simp only [Finset.mem_filter]; tauto
    have hterm2 : (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), W_h h) =
        ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h)),
          W_h h * ∑ r ∈ (Nat.gcd (N - a * h) P_aN).divisors.filter (fun r => r.primeFactors.card ≤ R_I),
            ((ArithmeticFunction.moebius r : ℤ) : ℝ) := by
      have h1 : ∀ r ∈ R_set,
          ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
            (∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), W_h h) =
          ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h)),
            if r ∣ (N - a * h) then ((ArithmeticFunction.moebius r : ℤ) : ℝ) * W_h h else 0 := by
        intro r hr
        have hqr_cop := (hQ_cop_r q hq r (Finset.mem_filter.mp hr).1).1
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hf : ((Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h))).filter (fun h => r ∣ (N - a * h)) =
            (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)) := by
          ext h; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨hI, hpr, hqd⟩, hrd⟩; exact ⟨hI, hpr, hqr_cop.mul_dvd_of_dvd_of_dvd hqd hrd⟩
          · rintro ⟨hI, hpr, hqrd⟩; exact ⟨⟨hI, hpr, dvd_trans (dvd_mul_right q r) hqrd⟩, dvd_trans (dvd_mul_left r q) hqrd⟩
        rw [hf]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h hh => ?_)
      have hpos := hNah_pos h (Finset.mem_filter.mp hh).1
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hf : R_set.filter (fun r => r ∣ (N - a * h)) =
          (Nat.gcd (N - a * h) P_aN).divisors.filter (fun r => r.primeFactors.card ≤ R_I) := by
        ext r; simp only [R_set, Finset.mem_filter, Nat.mem_divisors]
        have hg_ne : Nat.gcd (N - a * h) P_aN ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hpos)
        constructor
        · rintro ⟨⟨⟨hrP, _⟩, hcard⟩, hrN⟩; exact ⟨⟨Nat.dvd_gcd hrN hrP, hg_ne⟩, hcard⟩
        · rintro ⟨⟨hrg, _⟩, hcard⟩
          exact ⟨⟨⟨dvd_trans hrg (Nat.gcd_dvd_right _ _), Nat.ne_of_gt hPaN_pos⟩, hcard⟩,
            dvd_trans hrg (Nat.gcd_dvd_left _ _)⟩
      rw [hf]; refine Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hterm1, hterm2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun _ _ => by ring)
  have hq_bd : ∀ q ∈ Q_set,
      |(∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN), W_h h) -
       (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), W_h h)| ≤
      M_W * ∑ r ∈ R_rem, (2 * (x / (a : ℝ)) / ((q : ℝ) * (r : ℝ)) + 1) := by
    intro q hq
    rw [hdiff_q q hq]
    have h1 : |∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h)),
          W_h h * ((if Nat.Coprime (N - a * h) P_aN then (1 : ℝ) else 0) -
            ∑ r ∈ (Nat.gcd (N - a * h) P_aN).divisors.filter (fun r => r.primeFactors.card ≤ R_I),
              ((ArithmeticFunction.moebius r : ℤ) : ℝ))| ≤
        M_W * ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h)),
          (((Nat.gcd (N - a * h) P_aN).divisors.filter (fun r => r.primeFactors.card = R_I + 1)).card : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun h hh => ?_))
      have hI := (Finset.mem_filter.mp hh).1
      rw [abs_mul, abs_of_nonneg (hWh h hI).1]
      exact mul_le_mul (hWh h hI).2 (bonferroni_rough_sieve (hNah_pos h hI) hPaN_sq R_I) (abs_nonneg _) hMW
    have h2 : (∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h)),
          (((Nat.gcd (N - a * h) P_aN).divisors.filter (fun r => r.primeFactors.card = R_I + 1)).card : ℝ)) ≤
        ∑ r ∈ R_rem, (2 * (x / (a : ℝ)) / ((q : ℝ) * (r : ℝ)) + 1) := by
      have hswap : (∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h)),
            (((Nat.gcd (N - a * h) P_aN).divisors.filter (fun r => r.primeFactors.card = R_I + 1)).card : ℝ)) =
          ∑ r ∈ R_rem, (((Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h))).card : ℝ) := by
        have hrew1 : ∀ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h)),
            (((Nat.gcd (N - a * h) P_aN).divisors.filter (fun r => r.primeFactors.card = R_I + 1)).card : ℝ) =
            ∑ r ∈ R_rem, if r ∣ (N - a * h) then (1 : ℝ) else 0 := by
          intro h hh
          have hpos := hNah_pos h (Finset.mem_filter.mp hh).1
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext r; simp only [R_rem, Finset.mem_filter, Nat.mem_divisors]
          have hg_ne : Nat.gcd (N - a * h) P_aN ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hpos)
          constructor
          · rintro ⟨⟨hrg, _⟩, hc⟩
            exact ⟨⟨⟨dvd_trans hrg (Nat.gcd_dvd_right _ _), Nat.ne_of_gt hPaN_pos⟩, hc⟩, dvd_trans hrg (Nat.gcd_dvd_left _ _)⟩
          · rintro ⟨⟨⟨hrP, _⟩, hc⟩, hrN⟩; exact ⟨⟨Nat.dvd_gcd hrN hrP, hg_ne⟩, hc⟩
        rw [Finset.sum_congr rfl hrew1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun r hr => ?_)
        have hqr_cop := (hQ_cop_r q hq r (Finset.mem_filter.mp hr).1).1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext h; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hI, hpr, hqd⟩, hrd⟩; exact ⟨hI, hpr, hqr_cop.mul_dvd_of_dvd_of_dvd hqd hrd⟩
        · rintro ⟨hI, hpr, hqrd⟩; exact ⟨⟨hI, hpr, dvd_trans (dvd_mul_right q r) hqrd⟩, dvd_trans (dvd_mul_left r q) hqrd⟩
      rw [hswap]
      refine Finset.sum_le_sum (fun r hr => ?_)
      have hqr := hQ_cop_r q hq r (Finset.mem_filter.mp hr).1
      have hq1_r : 1 ≤ q := hQ1 q hq
      have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hr).1).1 hPaN_pos
      have hsub : (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)) ⊆
          (Finset.Ioc hLo hHi).filter (fun h => (q * r) ∣ (N - a * h)) := fun h hh =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2.2⟩
      have hc1 : (((Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h))).card : ℝ) ≤
          (((Finset.Ioc hLo hHi).filter (fun h => (q * r) ∣ (N - a * h))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hc2 := typeI_ap_count_le (N := N) (a := a) (m := q * r) (by nlinarith) hLo_le_Hi hHi_le_N hqr.2.1.symm hqr.2.2.symm
      have hdiv : ((hHi - hLo : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) ≤ 2 * (x / (a : ℝ)) / ((q : ℝ) * (r : ℝ)) := by
        rw [Nat.cast_mul]; exact div_le_div_of_nonneg_right hlen_le (by positivity)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hMW)
  have hrew_sub :
      (∑ q ∈ Q_set, coeff q * ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN), W_h h) -
      (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
        ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), W_h h) =
      ∑ q ∈ Q_set, coeff q *
        ((∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN), W_h h) -
         (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), W_h h)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [mul_sub]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
  rw [hrew_sub]
  calc _ ≤ ∑ q ∈ Q_set, C_c * (M_W * ∑ r ∈ R_rem, (2 * (x / (a : ℝ)) / ((q : ℝ) * (r : ℝ)) + 1)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q hq => ?_))
          rw [abs_mul]; exact mul_le_mul (hcoeff q hq) (hq_bd q hq) (abs_nonneg _) hCc_nn
    _ = M_W * C_c * (2 * (x / (a : ℝ)) * (∑ q ∈ Q_set, (q : ℝ)⁻¹) * (∑ r ∈ R_rem, (r : ℝ)⁻¹) +
          (Q_set.card : ℝ) * (R_rem.card : ℝ)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc, mul_comm C_c M_W]; congr 1
          have h1 : ∀ q ∈ Q_set, (∑ r ∈ R_rem, (2 * (x / (a : ℝ)) / ((q : ℝ) * (r : ℝ)) + 1)) =
              2 * (x / (a : ℝ)) * (q : ℝ)⁻¹ * (∑ r ∈ R_rem, (r : ℝ)⁻¹) + (R_rem.card : ℝ) := by
            intro q _; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl (fun r _ => by ring)
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          calc (∑ q ∈ Q_set, 2 * (x / (a : ℝ)) * (q : ℝ)⁻¹ * ∑ r ∈ R_rem, (r : ℝ)⁻¹)
              = (∑ q ∈ Q_set, 2 * (x / (a : ℝ)) * (q : ℝ)⁻¹) * ∑ r ∈ R_rem, (r : ℝ)⁻¹ :=
                  (Finset.sum_mul _ _ _).symm
            _ = 2 * (x / (a : ℝ)) * (∑ q ∈ Q_set, (q : ℝ)⁻¹) * ∑ r ∈ R_rem, (r : ℝ)⁻¹ := by
                  rw [← Finset.mul_sum]

/-- Sieve truncation properties of `P_aN = typeIPaN Z a N` and `sieveFactorZ Z (a * N)` for `typeI_single_a_eval`. -/
private lemma typeI_single_a_sieve_trunc {Z L : ℝ} {a N R_I : ℕ}
    (hL1 : 1 ≤ L) (hZ10 : 10 ≤ Z) (hZ_log : Real.log Z ≤ L) :
    let P_aN := typeIPaN Z a N
    let R_set := P_aN.divisors.filter (fun r => r.primeFactors.card ≤ R_I)
    let R_rem := P_aN.divisors.filter (fun r => r.primeFactors.card = R_I + 1)
    0 < P_aN ∧ Squarefree P_aN ∧
    (∀ r ∈ P_aN.divisors, Squarefree r ∧ 1 ≤ r ∧ Nat.Coprime r (a * N) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ r → (p : ℝ) ≤ Z)) ∧
    (∀ r ∈ P_aN.divisors, (r : ℝ) ≤ Z ^ r.primeFactors.card) ∧
    (∑ r ∈ R_rem, (r : ℝ)⁻¹) ≤ ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 ∧
    (R_rem.card : ℝ) ≤ Z ^ (R_I + 1) ∧
    |sieveFactorZ Z (a * N) -
      ∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)| ≤
      2 * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 ∧
    |sieveFactorZ Z (a * N)| ≤ 1 := by
  intro P_aN R_set R_rem
  set S_aN := (Finset.Icc 3 (Nat.floor Z)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ a * N)
  have hS_pr : ∀ p ∈ S_aN, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hPaN_pos : 0 < P_aN := Finset.prod_pos (fun p hp => (hS_pr p hp).pos)
  have hPaN_sq : Squarefree P_aN := by
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) → Squarefree (∏ p ∈ T, p) := by
      intro T; induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hp ih =>
        intro hpr; rw [Finset.prod_insert hp, Nat.squarefree_mul_iff]
        have hp_pr := hpr p (Finset.mem_insert_self _ _)
        refine ⟨Nat.Coprime.prod_right (fun q hq =>
          (Nat.coprime_primes hp_pr (hpr q (Finset.mem_insert_of_mem hq))).mpr (fun heq => hp (heq ▸ hq))),
          hp_pr.squarefree, ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))⟩
    exact haux S_aN hS_pr
  have hPaN_div_props : ∀ r ∈ P_aN.divisors, Squarefree r ∧ 1 ≤ r ∧ Nat.Coprime r (a * N) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ r → (p : ℝ) ≤ Z) := by
    intro r hr
    have hr_dvd : r ∣ P_aN := (Nat.mem_divisors.mp hr).1
    have hsq := hPaN_sq.squarefree_of_dvd hr_dvd
    have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd hPaN_pos
    have hcop_P : Nat.Coprime P_aN (a * N) := Nat.Coprime.prod_left (fun p hp =>
      (hS_pr p hp).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hp).2.2)
    have hcop_r : Nat.Coprime r (a * N) := hcop_P.coprime_dvd_left hr_dvd
    have hleZ : ∀ p : ℕ, Nat.Prime p → p ∣ r → (p : ℝ) ≤ Z := fun p hp hpr_dvd => by
      rcases (Prime.dvd_finset_prod_iff hp.prime _).mp (dvd_trans hpr_dvd hr_dvd) with ⟨q, hqS, hpq⟩
      have heq := (Nat.prime_dvd_prime_iff_eq hp (hS_pr q hqS)).mp hpq
      subst heq
      exact (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hqS).1).2
    exact ⟨hsq, hr1, hcop_r, hleZ⟩
  have hr_le_Zpow : ∀ r ∈ P_aN.divisors, (r : ℝ) ≤ Z ^ r.primeFactors.card := by
    intro r hr
    have hp := hPaN_div_props r hr
    have hprod : r = ∏ p ∈ r.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hp.1).symm
    conv_lhs => rw [hprod]
    push_cast
    calc (∏ p ∈ r.primeFactors, (p : ℝ))
        ≤ ∏ _p ∈ r.primeFactors, Z := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
            (fun p hpm => hp.2.2.2 p (Nat.prime_of_mem_primeFactors hpm) (Nat.dvd_of_mem_primeFactors hpm))
      _ = Z ^ r.primeFactors.card := by rw [Finset.prod_const]
  have hM_inv : (∑ p ∈ S_aN, (p : ℝ)⁻¹) ≤ Real.log L + 12 := by
    have hsub : S_aN ⊆ (Finset.Icc 2 (Nat.floor Z)).filter Nat.Prime := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩, hpr⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (mertens_inv_prime_le (by linarith : 2 ≤ Z))
    have hloglog : Real.log (Real.log Z) ≤ Real.log L := Real.log_le_log (Real.log_pos (by linarith)) hZ_log
    linarith
  have hM_tot : (∑ p ∈ S_aN, ((p : ℝ) - 1)⁻¹) ≤ Real.log L + 13 := by
    have hsub : S_aN ⊆ (Finset.Icc 3 (Nat.floor Z)).filter Nat.Prime := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _⟩; exact Finset.mem_filter.mpr ⟨hI, hpr⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      exact inv_nonneg.mpr (by linarith))).trans (mertens_inv_prime_sub_one_le (by linarith : 2 ≤ Z))
    have hloglog : Real.log (Real.log Z) ≤ Real.log L := Real.log_le_log (Real.log_pos (by linarith)) hZ_log
    linarith
  have hR_rem_inv : (∑ r ∈ R_rem, (r : ℝ)⁻¹) ≤ ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 := by
    have h1 := (squarefree_prod_truncation_bounds S_aN hS_pr (w := fun p => (p : ℝ)⁻¹) (fun _ _ => by positivity) R_I).1
    have hrew : (∑ r ∈ R_rem, (r : ℝ)⁻¹) = ∑ r ∈ R_rem, ∏ p ∈ r.primeFactors, (p : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hsq := (hPaN_div_props r (Finset.mem_filter.mp hr).1).1
      have hprod : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      rw [hprod, ← Finset.prod_inv_distrib]
    have hexp : Real.exp (4 * ∑ p ∈ S_aN, (p : ℝ)⁻¹) ≤ Real.exp 52 * L ^ 4 := by
      have h4 : 4 * (∑ p ∈ S_aN, (p : ℝ)⁻¹) ≤ 52 + 4 * Real.log L := by linarith
      calc Real.exp (4 * ∑ p ∈ S_aN, (p : ℝ)⁻¹)
          ≤ Real.exp (52 + 4 * Real.log L) := Real.exp_le_exp.mpr h4
        _ = Real.exp 52 * Real.exp (((4 : ℕ) : ℝ) * Real.log L) := by rw [Real.exp_add]; norm_num
        _ = Real.exp 52 * L ^ 4 := by rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) 4)]
    rw [hrew]
    exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp (by positivity))
  have hR_rem_card : (R_rem.card : ℝ) ≤ Z ^ (R_I + 1) := by
    have hsub : R_rem ⊆ Finset.Icc 1 (Nat.floor (Z ^ (R_I + 1))) := fun r hr => by
      have hrp := hPaN_div_props r (Finset.mem_filter.mp hr).1
      have hle := hr_le_Zpow r (Finset.mem_filter.mp hr).1
      rw [(Finset.mem_filter.mp hr).2] at hle
      exact Finset.mem_Icc.mpr ⟨hrp.2.1, (Nat.le_floor_iff (by positivity)).mpr hle⟩
    have hc : R_rem.card ≤ Nat.floor (Z ^ (R_I + 1)) :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have hR_set_comp : |sieveFactorZ Z (a * N) -
      ∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)| ≤
      2 * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 := by
    have h1 := (squarefree_prod_truncation_bounds S_aN hS_pr (w := fun p => ((p : ℝ) - 1)⁻¹) (fun p hp => by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      exact inv_nonneg.mpr (by linarith)) R_I).2
    have hrew : (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) =
        ∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) * ∏ p ∈ r.primeFactors, ((p : ℝ) - 1)⁻¹ := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hrp := hPaN_div_props r (Finset.mem_filter.mp hr).1
      rw [div_eq_mul_inv, inv_totient_eq_prod_of_squarefree hrp.2.1 hrp.1]
    have hexp : Real.exp (4 * ∑ p ∈ S_aN, ((p : ℝ) - 1)⁻¹) ≤ Real.exp 52 * L ^ 4 := by
      have h4 : 4 * (∑ p ∈ S_aN, ((p : ℝ) - 1)⁻¹) ≤ 52 + 4 * Real.log L := by linarith
      calc Real.exp (4 * ∑ p ∈ S_aN, ((p : ℝ) - 1)⁻¹)
          ≤ Real.exp (52 + 4 * Real.log L) := Real.exp_le_exp.mpr h4
        _ = Real.exp 52 * Real.exp (((4 : ℕ) : ℝ) * Real.log L) := by rw [Real.exp_add]; norm_num
        _ = Real.exp 52 * L ^ 4 := by rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith) 4)]
    have hsieve_eq : sieveFactorZ Z (a * N) = ∏ p ∈ S_aN, (1 - ((p : ℝ) - 1)⁻¹) := rfl
    rw [hsieve_eq, hrew]
    calc _ ≤ 2 * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp (4 * ∑ p ∈ S_aN, ((p : ℝ) - 1)⁻¹) := h1
      _ ≤ 2 * ((4 : ℝ) ^ (R_I + 1))⁻¹ * (Real.exp 52 * L ^ 4) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 := by ring
  have hsieve_le1 : |sieveFactorZ Z (a * N)| ≤ 1 := by
    unfold sieveFactorZ
    rw [abs_of_nonneg (Finset.prod_nonneg (fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have h1 : ((p : ℝ) - 1)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith))]
    exact Finset.prod_le_one (fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have h1 : ((p : ℝ) - 1)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith) (fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      linarith [inv_nonneg.mpr (show (0 : ℝ) ≤ (p : ℝ) - 1 by linarith)])
  exact ⟨hPaN_pos, hPaN_sq, hPaN_div_props, hr_le_Zpow, hR_rem_inv, hR_rem_card, hR_set_comp, hsieve_le1⟩

/-- Elementary upper bounds on `|liApprox hHi - liApprox hLo|` and `|∫_{hLo}^{hHi} log(N - a*t) / log t|`. -/
private lemma typeI_single_a_int_bounds {N a hLo hHi : ℕ} {x L : ℝ}
    (ha_pos : (0 : ℝ) < (a : ℝ)) (hL1 : 1 ≤ L) (hlogN : Real.log (N : ℝ) ≤ 2 * L)
    (hLo2 : 2 ≤ hLo) (hLo_le_Hi : hLo ≤ hHi)
    (hgap : (1 : ℝ) ≤ (N : ℝ) - (a : ℝ) * (hHi : ℝ))
    (hHi_le_4xa : (hHi : ℝ) ≤ 4 * x / (a : ℝ)) :
    |liApprox (hHi : ℝ) - liApprox (hLo : ℝ)| ≤ 2 * (4 * x / (a : ℝ)) ∧
    |∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹| ≤
      2 * L * (2 * (4 * x / (a : ℝ))) := by
  have hler : (hLo : ℝ) ≤ (hHi : ℝ) := by exact_mod_cast hLo_le_Hi
  have hLo2r : (2 : ℝ) ≤ (hLo : ℝ) := by exact_mod_cast hLo2
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; have h21 : (2 : ℕ) * ((1 : ℝ) / 2) = 1 := by norm_num
      rw [h21]; have := Real.exp_one_lt_d9; nlinarith
    have := Real.log_le_log (Real.exp_pos _) (by nlinarith [Real.exp_pos ((1 : ℝ) / 2)] : Real.exp ((1 : ℝ) / 2) ≤ 2)
    rwa [Real.log_exp] at this
  have hinv_cont2 : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc 2 (hHi : ℝ)) :=
    ContinuousOn.inv₀ (Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1])))
      (fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1])))
  have hinv_cont : ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc (hLo : ℝ) (hHi : ℝ)) :=
    hinv_cont2.mono (Set.Icc_subset_Icc_left hLo2r)
  refine ⟨?_, ?_⟩
  · have h1 : liApprox (hHi : ℝ) - liApprox (hLo : ℝ) = ∫ t in (hLo : ℝ)..(hHi : ℝ), (Real.log t)⁻¹ := by
      unfold liApprox
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hinv_cont2.mono (by rw [Set.uIcc_of_le hLo2r]; exact Set.Icc_subset_Icc_right hler)).intervalIntegrable)
        ((hinv_cont.mono (by rw [Set.uIcc_of_le hler])).intervalIntegrable)
      linarith
    rw [h1]
    have h2 : |∫ t in (hLo : ℝ)..(hHi : ℝ), (Real.log t)⁻¹| ≤ ∫ _t in (hLo : ℝ)..(hHi : ℝ), (2 : ℝ) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hler).trans
        (intervalIntegral.integral_mono_on hler (hinv_cont.mono (by rw [Set.uIcc_of_le hler])).intervalIntegrable.abs
          intervalIntegrable_const (fun t ht => ?_))
      have hlog_ge : (1 : ℝ) / 2 ≤ Real.log t := hlog2_ge.trans (Real.log_le_log (by norm_num) (le_trans hLo2r ht.1))
      rw [abs_of_pos (inv_pos.mpr (by linarith))]
      have h := (inv_le_inv₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlog_ge
      norm_num at h; exact h
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith [Nat.cast_nonneg (α := ℝ) hLo]
  · have hcont : ContinuousOn (fun t : ℝ => Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) (Set.Icc (hLo : ℝ) (hHi : ℝ)) := by
      refine ContinuousOn.mul (Real.continuousOn_log.comp (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) ?_) hinv_cont
      intro t ht
      have : (a : ℝ) * t ≤ (a : ℝ) * (hHi : ℝ) := mul_le_mul_of_nonneg_left ht.2 (le_of_lt ha_pos)
      exact ne_of_gt (by linarith)
    have h2 : |∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹| ≤
        ∫ _t in (hLo : ℝ)..(hHi : ℝ), (4 * L) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hler).trans
        (intervalIntegral.integral_mono_on hler (hcont.mono (by rw [Set.uIcc_of_le hler])).intervalIntegrable.abs
          intervalIntegrable_const (fun t ht => ?_))
      have h1 : (a : ℝ) * t ≤ (a : ℝ) * (hHi : ℝ) := mul_le_mul_of_nonneg_left ht.2 (le_of_lt ha_pos)
      have hlog_ge : (1 : ℝ) / 2 ≤ Real.log t := hlog2_ge.trans (Real.log_le_log (by norm_num) (le_trans hLo2r ht.1))
      have hinv_le : |(Real.log t)⁻¹| ≤ 2 := by
        rw [abs_of_pos (inv_pos.mpr (by linarith))]
        have h := (inv_le_inv₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlog_ge
        norm_num at h; exact h
      have hlog_bd : |Real.log ((N : ℝ) - (a : ℝ) * t)| ≤ 2 * L := by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact (Real.log_le_log (by linarith) (by linarith [mul_nonneg (le_of_lt ha_pos) (show 0 ≤ t by linarith [ht.1])])).trans hlogN
      rw [abs_mul]; nlinarith [mul_le_mul hlog_bd hinv_le (abs_nonneg _) (by linarith)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have h3 : ((hHi : ℝ) - (hLo : ℝ)) * (4 * L) ≤ (4 * x / (a : ℝ)) * (4 * L) :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) hLo]) (by linarith)
    linarith

/-- Weighted (`W(k) = log k`) combination step extracted from `typeI_single_a_eval` to stay well under 200k heartbeats. -/
private lemma typeI_single_a_eval_weighted_combine {A_BV B_BV C_BV : ℝ} (hCBV_nn : 0 ≤ C_BV)
    (hBV_at : ∀ (H Q : ℝ), 2 ≤ H → 1 ≤ Q → Q ≤ H ^ ((1 : ℝ) / 2) / (Real.log H) ^ B_BV →
      ∀ (c : ℕ → ℕ) (z : ℕ → ℝ),
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), Nat.Coprime (c m) m) →
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), 2 ≤ z m ∧ z m ≤ H) →
        ∑ m ∈ Finset.Icc 1 (Nat.floor Q), |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)| ≤
          C_BV * H / (Real.log H) ^ A_BV)
    {N a Q_max R_I hLo hHi : ℕ} {x y Z L C_c Q₀ : ℝ}
    (ha1 : 1 ≤ a) (hL1 : 1 ≤ L) (hx4 : 4 ≤ x)
    (hN4x : (N : ℝ) = 4 * x) (hlogN : Real.log (N : ℝ) ≤ 2 * L)
    (hLo2 : 2 ≤ hLo) (hLo_le_Hi : hLo ≤ hHi) (hHi_le_N : a * hHi ≤ N)
    (hgap : (1 : ℝ) ≤ (N : ℝ) - (a : ℝ) * (hHi : ℝ))
    (hQ0_ge1 : 1 ≤ Q₀) (hQ0_le : Q₀ ≤ (hHi : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (hHi : ℝ)) ^ B_BV)
    (hCc_nn : 0 ≤ C_c) (P_aN : ℕ) (Q_set R_set M_set : Finset ℕ)
    (hM_sub : M_set ⊆ Finset.Icc 1 (Nat.floor Q₀))
    (hM_cop : ∀ m ∈ M_set, Nat.Coprime a m ∧ Nat.Coprime N m)
    (coeff coeff_m : ℕ → ℝ) (hcoeff_m_bd : ∀ m ∈ M_set, |coeff_m m| ≤ C_c)
    (hsum_M_eq : ∀ F : ℕ → ℝ,
      (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) * F (q * r)) =
      ∑ m ∈ M_set, coeff_m m * F m)
    (hsum_phi_eq : (∑ m ∈ M_set, coeff_m m / (m.totient : ℝ)) =
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)))
    (hBonf_w : |(∑ q ∈ Q_set, coeff q * ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN),
          Real.log ((N - a * h : ℕ) : ℝ)) -
       (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), Real.log ((N - a * h : ℕ) : ℝ))| ≤
      (2 * L) * C_c * (6 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 + (Q_max : ℝ) * Z ^ (R_I + 1)))
    (hBV_pow : (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A_BV ≤ (4 * x / (a : ℝ)) / (L / 2) ^ A_BV)
    (hWint_le : |∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹| ≤
      2 * L * (2 * (4 * x / (a : ℝ))))
    (hQ_phi_abs : |∑ q ∈ Q_set, coeff q / (q.totient : ℝ)| ≤ 6 * C_c * L)
    (hR_set_comp : |sieveFactorZ Z (a * N) -
      ∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)| ≤
      2 * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4)
    (hsieve_le1 : |sieveFactorZ Z (a * N)| ≤ 1)
    (hsnap2 : |(∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) -
      (a : ℝ)⁻¹ * ∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹| ≤ 4 * Real.log (N : ℝ)) :
    |(∑ q ∈ Q_set, coeff q * ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN),
        Real.log ((N - a * h : ℕ) : ℝ)) -
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
        ((a : ℝ)⁻¹ * ∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹)| ≤
    2 * L * (C_c * (
      102 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 +
      (Q_max : ℝ) * Z ^ (R_I + 1) +
      2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ A_BV +
      24 * L)) := by
  have hBV_err := typeI_bv_weighted hBV_at ha1 hLo2 hLo_le_Hi hgap hQ0_ge1 hQ0_le hCc_nn
    M_set hM_sub hM_cop coeff_m hcoeff_m_bd
  have hBV_rew : (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
        ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), Real.log ((N - a * h : ℕ) : ℝ)) -
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) *
        (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) =
      ∑ m ∈ M_set, coeff_m m *
        ((∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h)),
            Real.log ((N : ℝ) - (a : ℝ) * (h : ℝ))) -
          (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) / (m.totient : ℝ)) := by
    have hcast_sum : ∀ m : ℕ,
        (∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h)), Real.log ((N - a * h : ℕ) : ℝ)) =
        ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h)), Real.log ((N : ℝ) - (a : ℝ) * (h : ℝ)) := by
      intro m; refine Finset.sum_congr rfl (fun h hh => ?_)
      have hah : a * h ≤ N := (Nat.mul_le_mul_left a (Finset.mem_Ioc.mp (Finset.mem_filter.mp hh).1).2).trans hHi_le_N
      rw [Nat.cast_sub hah, Nat.cast_mul]
    simp_rw [hcast_sum]
    rw [hsum_M_eq (fun m => ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h)),
        Real.log ((N : ℝ) - (a : ℝ) * (h : ℝ))), ← hsum_phi_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => by ring)
  have hBV_bd : |(∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
        ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), Real.log ((N - a * h : ℕ) : ℝ)) -
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) *
        (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹)| ≤
      2 * L * (C_c * (2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ A_BV)) := by
    rw [hBV_rew]
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
    calc _ ≤ 2 * Real.log (N : ℝ) * C_c * C_BV * (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A_BV := hBV_err
      _ = (2 * Real.log (N : ℝ) * C_c * C_BV) * ((hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A_BV) := by ring
      _ ≤ (2 * (2 * L) * C_c * C_BV) * ((4 * x / (a : ℝ)) / (L / 2) ^ A_BV) :=
          mul_le_mul (by nlinarith [mul_nonneg hCc_nn hCBV_nn]) hBV_pow (by positivity) (by positivity)
      _ = 2 * L * (C_c * (2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ A_BV)) := by ring
  have hRcomp_bd : |(∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) *
        (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) *
          (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) -
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
          (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹)| ≤
      2 * L * (C_c * (96 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4)) := by
    have hfac : (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) *
          (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) *
            (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) -
        (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
            (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) =
        -(∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) *
          (sieveFactorZ Z (a * N) - ∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) *
          (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) := by ring
    rw [hfac, abs_mul, abs_mul, abs_neg]
    calc _ ≤ (6 * C_c * L) * (2 * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4) * (2 * L * (2 * (4 * x / (a : ℝ)))) :=
          mul_le_mul (mul_le_mul hQ_phi_abs hR_set_comp (abs_nonneg _) (by positivity)) hWint_le (abs_nonneg _) (by positivity)
      _ = 2 * L * (C_c * (96 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4)) := by ring
  have hsnap_bd : |(∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
          (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹) -
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
        ((a : ℝ)⁻¹ * ∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹)| ≤
      2 * L * (C_c * (24 * L)) := by
    rw [← mul_sub, abs_mul, abs_mul]
    calc _ ≤ (6 * C_c * L) * 1 * (4 * (2 * L)) :=
          mul_le_mul (mul_le_mul hQ_phi_abs hsieve_le1 (abs_nonneg _) (by positivity))
            (hsnap2.trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = 2 * L * (C_c * (24 * L)) := by ring
  have htri := abs_sub_le
    (∑ q ∈ Q_set, coeff q * ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN),
      Real.log ((N - a * h : ℕ) : ℝ))
    (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
      ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), Real.log ((N - a * h : ℕ) : ℝ))
    ((∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
      ((a : ℝ)⁻¹ * ∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹))
  have htri2 := abs_sub_le
    (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
      ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), Real.log ((N - a * h : ℕ) : ℝ))
    ((∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) *
      (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) *
        (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹))
    ((∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
      ((a : ℝ)⁻¹ * ∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹))
  have htri3 := abs_sub_le
    ((∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) *
      (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) *
        (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹))
    ((∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
      (∫ t in (hLo : ℝ)..(hHi : ℝ), Real.log ((N : ℝ) - (a : ℝ) * t) * (Real.log t)⁻¹))
    ((∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
      ((a : ℝ)⁻¹ * ∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹))
  linarith

/-- Generic product-grouping helper for `M_set = (Q_set ×ˢ R_set).image (fun qr => qr.1 * qr.2)`
and `coeff_m`, taking `Q_set, R_set` as opaque `Finset ℕ` parameters so `whnf` never unfolds `P_aN`. -/
private lemma typeI_coeff_m_props (Q_set R_set : Finset ℕ) (coeff : ℕ → ℝ) (C_c : ℝ)
    (hCc_nn : 0 ≤ C_c) (hcoeff_Q : ∀ q ∈ Q_set, |coeff q| ≤ C_c)
    (hcop_QR : ∀ q ∈ Q_set, ∀ r ∈ R_set, Nat.Coprime q r)
    (hmul_inj : ∀ qr₁ ∈ Q_set ×ˢ R_set, ∀ qr₂ ∈ Q_set ×ˢ R_set, qr₁.1 * qr₁.2 = qr₂.1 * qr₂.2 → qr₁ = qr₂) :
    let M_set := (Q_set ×ˢ R_set).image (fun qr : ℕ × ℕ => qr.1 * qr.2)
    let coeff_m : ℕ → ℝ := fun m =>
      ∑ qr ∈ (Q_set ×ˢ R_set).filter (fun qr => qr.1 * qr.2 = m),
        coeff qr.1 * ((ArithmeticFunction.moebius qr.2 : ℤ) : ℝ)
    (∀ m ∈ M_set, |coeff_m m| ≤ C_c) ∧
    (∀ F : ℕ → ℝ,
      (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) * F (q * r)) =
      ∑ m ∈ M_set, coeff_m m * F m) ∧
    ((∑ m ∈ M_set, coeff_m m / (m.totient : ℝ)) =
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) *
        (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ))) := by
  intro M_set coeff_m
  have hcoeff_m_eq : ∀ qr ∈ Q_set ×ˢ R_set,
      coeff_m (qr.1 * qr.2) = coeff qr.1 * ((ArithmeticFunction.moebius qr.2 : ℤ) : ℝ) := by
    intro qr hqr; dsimp only [coeff_m]
    rw [Finset.sum_eq_single qr]
    · intro qr' hqr' hne
      exfalso; exact hne (hmul_inj qr' (Finset.mem_filter.mp hqr').1 qr hqr (Finset.mem_filter.mp hqr').2)
    · intro hnot; exact absurd ((Finset.mem_filter (p := fun qr₁ => qr₁.1 * qr₁.2 = qr.1 * qr.2)).mpr ⟨hqr, rfl⟩) hnot
  have hcoeff_m_bd : ∀ m ∈ M_set, |coeff_m m| ≤ C_c := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨⟨q, r⟩, hqr, rfl⟩
    rw [hcoeff_m_eq (q, r) hqr, abs_mul]
    calc |coeff q| * |((ArithmeticFunction.moebius r : ℤ) : ℝ)|
        ≤ C_c * 1 := mul_le_mul (hcoeff_Q q (Finset.mem_product.mp hqr).1) (abs_moebius_le_one r) (abs_nonneg _) hCc_nn
      _ = C_c := mul_one C_c
  have hsum_M_eq : ∀ F : ℕ → ℝ,
      (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) * F (q * r)) =
      ∑ m ∈ M_set, coeff_m m * F m := fun F => by
    rw [← Finset.sum_product', Finset.sum_image (fun qr₁ h₁ qr₂ h₂ h => hmul_inj qr₁ h₁ qr₂ h₂ h)]
    refine Finset.sum_congr rfl (fun qr hqr => by rw [hcoeff_m_eq qr hqr])
  have hsum_phi_eq : (∑ m ∈ M_set, coeff_m m / (m.totient : ℝ)) =
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) := by
    have h1 := hsum_M_eq (fun m => ((m.totient : ℕ) : ℝ)⁻¹)
    simp_rw [← div_eq_mul_inv] at h1
    rw [← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Nat.totient_mul (hcop_QR q hq r hr), Nat.cast_mul]; ring
  exact ⟨hcoeff_m_bd, hsum_M_eq, hsum_phi_eq⟩

/-- Unweighted (`W ≡ 1`) combination step extracted from `typeI_single_a_eval` to stay well under 200k heartbeats. -/
private lemma typeI_single_a_eval_unweighted_combine {A_BV B_BV C_BV : ℝ} (hCBV_nn : 0 ≤ C_BV)
    (hBV_at : ∀ (H Q : ℝ), 2 ≤ H → 1 ≤ Q → Q ≤ H ^ ((1 : ℝ) / 2) / (Real.log H) ^ B_BV →
      ∀ (c : ℕ → ℕ) (z : ℕ → ℝ),
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), Nat.Coprime (c m) m) →
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), 2 ≤ z m ∧ z m ≤ H) →
        ∑ m ∈ Finset.Icc 1 (Nat.floor Q), |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)| ≤
          C_BV * H / (Real.log H) ^ A_BV)
    {N a Q_max R_I hLo hHi : ℕ} {x y Z L C_c Q₀ : ℝ}
    (hL1 : 1 ≤ L)
    (hLo2 : 2 ≤ hLo) (hLo_le_Hi : hLo ≤ hHi) (hHi_le_N : a * hHi ≤ N)
    (hQ0_ge1 : 1 ≤ Q₀) (hQ0_le : Q₀ ≤ (hHi : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (hHi : ℝ)) ^ B_BV)
    (hCc_nn : 0 ≤ C_c) (P_aN : ℕ) (Q_set R_set M_set : Finset ℕ)
    (hM_sub : M_set ⊆ Finset.Icc 1 (Nat.floor Q₀))
    (hM_cop : ∀ m ∈ M_set, Nat.Coprime a m ∧ Nat.Coprime N m)
    (coeff coeff_m : ℕ → ℝ) (hcoeff_m_bd : ∀ m ∈ M_set, |coeff_m m| ≤ C_c)
    (hsum_M_eq : ∀ F : ℕ → ℝ,
      (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) * F (q * r)) =
      ∑ m ∈ M_set, coeff_m m * F m)
    (hsum_phi_eq : (∑ m ∈ M_set, coeff_m m / (m.totient : ℝ)) =
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)))
    (hBonf_u : |(∑ q ∈ Q_set, coeff q * ∑ _h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN), (1 : ℝ)) -
       (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          ∑ _h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), (1 : ℝ))| ≤
      1 * C_c * (6 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 + (Q_max : ℝ) * Z ^ (R_I + 1)))
    (hBV_pow : (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A_BV ≤ (4 * x / (a : ℝ)) / (L / 2) ^ A_BV)
    (hli_le : |liApprox (hHi : ℝ) - liApprox (hLo : ℝ)| ≤ 2 * (4 * x / (a : ℝ)))
    (hQ_phi_abs : |∑ q ∈ Q_set, coeff q / (q.totient : ℝ)| ≤ 6 * C_c * L)
    (hR_set_comp : |sieveFactorZ Z (a * N) -
      ∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)| ≤
      2 * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4)
    (hsieve_le1 : |sieveFactorZ Z (a * N)| ≤ 1)
    (hsnap1 : |(liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) -
      (a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹| ≤ 4) :
    |(∑ q ∈ Q_set, coeff q * ∑ _h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN), (1 : ℝ)) -
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
        ((a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹)| ≤
    C_c * (
      102 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 +
      (Q_max : ℝ) * Z ^ (R_I + 1) +
      2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ A_BV +
      24 * L) := by
  have hBV_err := typeI_bv_unweighted hBV_at hLo2 hLo_le_Hi hHi_le_N hQ0_ge1 hQ0_le hCc_nn
    M_set hM_sub hM_cop coeff_m hcoeff_m_bd
  have hBV_rew : (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
        ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), (1 : ℝ)) -
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) *
        (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) =
      ∑ m ∈ M_set, coeff_m m *
        ((((Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h))).card : ℝ) -
          (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) / (m.totient : ℝ)) := by
    have h1 := hsum_M_eq (fun m => (((Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ m ∣ (N - a * h))).card : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1 ⊢
    rw [h1, ← hsum_phi_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => by ring)
  have hBV_bd : |(∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
        ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), (1 : ℝ)) -
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) *
        (liApprox (hHi : ℝ) - liApprox (hLo : ℝ))| ≤
      C_c * (2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ A_BV) := by
    rw [hBV_rew]
    calc _ ≤ 2 * C_c * C_BV * (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A_BV := hBV_err
      _ = (2 * C_c * C_BV) * ((hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A_BV) := by ring
      _ ≤ (2 * C_c * C_BV) * ((4 * x / (a : ℝ)) / (L / 2) ^ A_BV) :=
          mul_le_mul_of_nonneg_left hBV_pow (mul_nonneg (mul_nonneg (by norm_num) hCc_nn) hCBV_nn)
      _ = C_c * (2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ A_BV) := by ring
  have hRcomp_bd : |(∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) *
        (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) * (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) -
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) * (liApprox (hHi : ℝ) - liApprox (hLo : ℝ))| ≤
      C_c * (96 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4) := by
    have hfac : (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) *
          (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) * (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) -
        (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) * (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) =
        -(∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) *
          (sieveFactorZ Z (a * N) - ∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) *
          (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) := by ring
    rw [hfac, abs_mul, abs_mul, abs_neg]
    have h6nn : 0 ≤ 6 * C_c * L := by nlinarith only [hCc_nn, hL1]
    have h2nn : 0 ≤ 2 * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 := by
      have : 0 < (4 : ℝ) ^ (R_I + 1) := by positivity
      have : 0 ≤ Real.exp 52 := le_of_lt (Real.exp_pos 52)
      have : 0 ≤ L ^ 4 := pow_nonneg (by linarith only [hL1]) 4
      positivity
    calc _ ≤ (6 * C_c * L) * (2 * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4) * (2 * (4 * x / (a : ℝ))) :=
          mul_le_mul (mul_le_mul hQ_phi_abs hR_set_comp (abs_nonneg _) h6nn) hli_le (abs_nonneg _) (mul_nonneg h6nn h2nn)
      _ = C_c * (96 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4) := by ring
  have hsnap_bd : |(∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) * (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)) -
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
        ((a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹)| ≤ C_c * (24 * L) := by
    rw [← mul_sub, abs_mul, abs_mul]
    have h6nn : 0 ≤ 6 * C_c * L := by nlinarith only [hCc_nn, hL1]
    calc _ ≤ (6 * C_c * L) * 1 * 4 :=
          mul_le_mul (mul_le_mul hQ_phi_abs hsieve_le1 (abs_nonneg _) h6nn) hsnap1 (abs_nonneg _) (by linarith only [h6nn])
      _ = C_c * (24 * L) := by ring
  have htri4 : ∀ u1 u2 u3 u4 u5 : ℝ, |u1 - u5| ≤ |u1 - u2| + |u2 - u3| + |u3 - u4| + |u4 - u5| := fun u1 u2 u3 u4 u5 => by
    have h1 := abs_sub_le u1 u2 u5
    have h2 := abs_sub_le u2 u3 u5
    have h3 := abs_sub_le u3 u4 u5
    linarith only [h1, h2, h3]
  refine (htri4 _
    (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
      ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), (1 : ℝ))
    ((∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) *
      (∑ r ∈ R_set, ((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) * (liApprox (hHi : ℝ) - liApprox (hLo : ℝ)))
    ((∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) * (liApprox (hHi : ℝ) - liApprox (hLo : ℝ))) _).trans ?_
  have hring : 1 * C_c * (6 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 + (Q_max : ℝ) * Z ^ (R_I + 1)) +
      C_c * (2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ A_BV) +
      C_c * (96 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4) +
      C_c * (24 * L) =
      C_c * (102 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 +
        (Q_max : ℝ) * Z ^ (R_I + 1) + 2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ A_BV + 24 * L) := by ring
  linarith only [hBonf_u, hBV_bd, hRcomp_bd, hsnap_bd, hring]

/-- Per-mark `a` unified Type I progression evaluation (both unweighted `W ≡ 1` and weighted `W(k) = log k`).
Combines Bonferroni truncation, Bombieri–Vinogradov, `r`-sum completion to `sieveFactorZ Z (a * N)`,
and endpoint snap + change of variables `u = N - a * t`. -/
private lemma typeI_single_a_eval {A_BV B_BV C_BV : ℝ} (hCBV_nn : 0 ≤ C_BV) (hABV_pos : 0 < A_BV)
    (hBV_at : ∀ (H Q : ℝ), 2 ≤ H → 1 ≤ Q → Q ≤ H ^ ((1 : ℝ) / 2) / (Real.log H) ^ B_BV →
      ∀ (c : ℕ → ℕ) (z : ℕ → ℝ),
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), Nat.Coprime (c m) m) →
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), 2 ≤ z m ∧ z m ≤ H) →
        ∑ m ∈ Finset.Icc 1 (Nat.floor Q), |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)| ≤
          C_BV * H / (Real.log H) ^ A_BV)
    {N a Q_max R_I : ℕ} {x y Z L C_c : ℝ}
    (hNeven : Even N) (hL1 : 1 ≤ L) (hZ10 : 10 ≤ Z) (hx4 : 4 ≤ x) (hxy : x < y) (hy2x : y ≤ 2 * x)
    (hN4x : (N : ℝ) = 4 * x) (hlogN : Real.log (N : ℝ) ≤ 2 * L) (hZ_log : Real.log Z ≤ L)
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (ha : a ∈ omega27MarkSet N L)
    (hZ_gt_a : Real.exp (2 * L ^ (0.002 : ℝ)) < Z)
    (hQmax1 : 1 ≤ Q_max) (hlogQmax : Real.log (Q_max : ℝ) ≤ 2 * L) (hcard_Z : 16 * L ≤ Z)
    (hLa_gt : max (max Z (Q_max : ℝ)) 3 < ((N : ℝ) - y) / (a : ℝ))
    (hQ0_le : (Q_max : ℝ) * Z ^ R_I ≤
      ((Nat.ceil (((N : ℝ) - x) / (a : ℝ)) - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) /
        (Real.log ((Nat.ceil (((N : ℝ) - x) / (a : ℝ)) - 1 : ℕ) : ℝ)) ^ B_BV)
    (hlogH_ge : L / 2 ≤ Real.log ((Nat.ceil (((N : ℝ) - x) / (a : ℝ)) - 1 : ℕ) : ℝ))
    (hCc_nn : 0 ≤ C_c)
    (coeff : ℕ → ℝ) (hcoeff : ∀ q ∈ Finset.Icc 1 Q_max, |coeff q| ≤ C_c) :
    let Q_set := (Finset.Icc 1 Q_max).filter (fun q => IsZRough Z q ∧ Nat.Coprime q N)
    let Err_a : ℝ := C_c * (
        102 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 +
        (Q_max : ℝ) * Z ^ (R_I + 1) +
        2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ A_BV +
        24 * L)
    |(∑ q ∈ (Finset.Icc 1 Q_max).filter (IsZRough Z), coeff q *
        ∑ _r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y ∧
          q * r < N ∧ a ∣ (N - q * r) ∧ Nat.Prime ((N - q * r) / a)), (1 : ℝ)) -
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
        ((a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹)| ≤ Err_a ∧
    |(∑ q ∈ (Finset.Icc 1 Q_max).filter (IsZRough Z), coeff q *
        ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y ∧
          q * r < N ∧ a ∣ (N - q * r) ∧ Nat.Prime ((N - q * r) / a)), Real.log ((q * r : ℕ) : ℝ)) -
      (∑ q ∈ Q_set, coeff q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
        ((a : ℝ)⁻¹ * ∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹)| ≤ 2 * L * Err_a := by
  intro Q_set Err_a
  have hprops := mem_omega27MarkSet_props hL1 hP_disj ha
  have ha2 : 2 ≤ a := hprops.2.2.1
  have ha1 : 1 ≤ a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hLa3 : (3 : ℝ) ≤ ((N : ℝ) - y) / (a : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hLa_gt)
  have hLa_gt' : max Z (Q_max : ℝ) < ((N : ℝ) - y) / (a : ℝ) := lt_of_le_of_lt (le_max_left _ _) hLa_gt
  set L_a : ℝ := ((N : ℝ) - y) / (a : ℝ)
  set H_a : ℝ := ((N : ℝ) - x) / (a : ℝ)
  set hLo : ℕ := Nat.ceil L_a - 1
  set hHi : ℕ := Nat.ceil H_a - 1
  have hLH : L_a < H_a := div_lt_div_of_pos_right (by linarith) ha_pos
  have hceil_Lo3 : 3 ≤ Nat.ceil L_a := by exact_mod_cast (hLa3.trans (Nat.le_ceil L_a))
  have hceil_Hi3 : 3 ≤ Nat.ceil H_a := by exact_mod_cast (hLa3.trans ((le_of_lt hLH).trans (Nat.le_ceil H_a)))
  have hLo2 : 2 ≤ hLo := by omega
  have hLo_le_Hi : hLo ≤ hHi := by
    have : Nat.ceil L_a ≤ Nat.ceil H_a := Nat.ceil_mono (le_of_lt hLH); omega
  have hhLo_ge : L_a - 1 ≤ (hLo : ℝ) := by
    dsimp only [hLo]; rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [Nat.le_ceil L_a]
  have hhHi_lt_Ha : (hHi : ℝ) < H_a := by
    dsimp only [hHi]; rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ H_a)]
  have hgap : (1 : ℝ) ≤ (N : ℝ) - (a : ℝ) * (hHi : ℝ) := by
    have h1 : (a : ℝ) * (hHi : ℝ) < (a : ℝ) * H_a := mul_lt_mul_of_pos_left hhHi_lt_Ha ha_pos
    have haH : (a : ℝ) * H_a = (N : ℝ) - x := mul_div_cancel₀ _ (ne_of_gt ha_pos)
    linarith
  have hHi_le_N : a * hHi ≤ N := by
    have : ((a * hHi : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hHi_le_4xa : (hHi : ℝ) ≤ 4 * x / (a : ℝ) := by
    have h1 : H_a ≤ 4 * x / (a : ℝ) := div_le_div_of_nonneg_right (by linarith) (le_of_lt ha_pos)
    linarith
  have hlen_le : ((hHi - hLo : ℕ) : ℝ) ≤ 2 * (x / (a : ℝ)) := by
    rw [Nat.cast_sub hLo_le_Hi]
    have hdiff : H_a - L_a = (y - x) / (a : ℝ) := by dsimp only [H_a, L_a]; ring
    have hyx : (y - x) / (a : ℝ) ≤ x / (a : ℝ) := div_le_div_of_nonneg_right (by linarith) (le_of_lt ha_pos)
    have h1_le : (1 : ℝ) ≤ x / (a : ℝ) := by
      have hLa_le : L_a ≤ 3 * x / (a : ℝ) := div_le_div_of_nonneg_right (by linarith) (le_of_lt ha_pos)
      have h3x : (3 : ℝ) ≤ 3 * (x / (a : ℝ)) := by
        calc (3 : ℝ) ≤ L_a := hLa3
          _ ≤ 3 * x / (a : ℝ) := hLa_le
          _ = 3 * (x / (a : ℝ)) := by ring
      linarith
    linarith
  -- Step 1: Sieve truncation properties from `typeI_single_a_sieve_trunc` and injectivity on `Q_set ×ˢ R_set`!
  set P_aN := typeIPaN Z a N
  set R_set := P_aN.divisors.filter (fun r => r.primeFactors.card ≤ R_I)
  set R_rem := P_aN.divisors.filter (fun r => r.primeFactors.card = R_I + 1)
  obtain ⟨hPaN_pos, hPaN_sq, hPaN_div_props, hr_le_Zpow, hR_rem_inv, hR_rem_card, hR_set_comp, hsieve_le1⟩ :=
    typeI_single_a_sieve_trunc (a := a) (N := N) (R_I := R_I) hL1 hZ10 hZ_log
  have hQ_cop_r : ∀ q ∈ Q_set, ∀ r ∈ P_aN.divisors,
      Nat.Coprime q r ∧ Nat.Coprime (q * r) a ∧ Nat.Coprime (q * r) N := by
    intro q hq r hr
    rcases Finset.mem_filter.mp hq with ⟨_, hqR, hqN⟩
    have hrp := hPaN_div_props r hr
    have hqr : Nat.Coprime q r := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      set p := (Nat.gcd q r).minFac
      have hp : Nat.Prime p := Nat.minFac_prime hne
      have h1 : Z < (p : ℝ) := hqR p hp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left q r))
      have h2 : (p : ℝ) ≤ Z := hrp.2.2.2 p hp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right q r))
      linarith
    have hqa : Nat.Coprime q a := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      set p := (Nat.gcd q a).minFac
      have hp : Nat.Prime p := Nat.minFac_prime hne
      have h1 : Z < (p : ℝ) := hqR p hp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left q a))
      have h2 : (p : ℝ) ≤ Real.exp (2 * L ^ (0.002 : ℝ)) :=
        (hprops.2.2.2.2.2 p hp (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right q a))).2
      linarith
    have hra : Nat.Coprime r a := (Nat.coprime_mul_iff_right.mp hrp.2.2.1).1
    have hrN : Nat.Coprime r N := (Nat.coprime_mul_iff_right.mp hrp.2.2.1).2
    exact ⟨hqr, Nat.coprime_mul_iff_left.mpr ⟨hqa, hra⟩, Nat.coprime_mul_iff_left.mpr ⟨hqN, hrN⟩⟩
  have hmul_inj : ∀ qr₁ ∈ Q_set ×ˢ R_set, ∀ qr₂ ∈ Q_set ×ˢ R_set, qr₁.1 * qr₁.2 = qr₂.1 * qr₂.2 → qr₁ = qr₂ := by
    intro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq; dsimp only at heq
    rcases Finset.mem_product.mp h₁ with ⟨hq₁, hr₁⟩
    rcases Finset.mem_product.mp h₂ with ⟨hq₂, hr₂⟩
    have hc12 := (hQ_cop_r q₁ hq₁ r₂ (Finset.mem_filter.mp hr₂).1).1
    have hc21 := (hQ_cop_r q₂ hq₂ r₁ (Finset.mem_filter.mp hr₁).1).1
    have hq_eq : q₁ = q₂ := Nat.dvd_antisymm
      (hc12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right q₁ r₁))
      (hc21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right q₂ r₂))
    have hq1_pos : 0 < q₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq₁).1).1
    exact Prod.ext hq_eq (Nat.eq_of_mul_eq_mul_left hq1_pos (hq_eq ▸ heq))
  -- Step 2: Bounds on `∑_{q ∈ Q_set} 1/q`, `∑_{q ∈ Q_set} |coeff q|/φ(q)`!
  have hsum_inv_q : (∑ q ∈ Q_set, (q : ℝ)⁻¹) ≤ 3 * L := by
    have hsub : Q_set ⊆ Finset.Icc 1 Q_max := Finset.filter_subset (fun q => IsZRough Z q ∧ Nat.Coprime q N) _
    have h1 : (∑ q ∈ Q_set, (q : ℝ)⁻¹) ≤ ∑ q ∈ Finset.Icc 1 Q_max, (q : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => inv_nonneg.mpr (Nat.cast_nonneg q))
    have h2 := ConcreteOmega27RE2Mobius.harmonic_sum_le_one_add_log (K := Q_max) (by omega)
    linarith
  have hsum_coeff_phi : (∑ q ∈ Q_set, |coeff q| / (q.totient : ℝ)) ≤ 6 * C_c * L := by
    have hterm : ∀ q ∈ Q_set, |coeff q| / (q.totient : ℝ) ≤ (2 * C_c) * (q : ℝ)⁻¹ := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqR, _⟩
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
      have hlogq : Real.log (q : ℝ) ≤ 2 * L :=
        (Real.log_le_log (Nat.cast_pos.mpr hq1) (by exact_mod_cast (Finset.mem_Icc.mp hqI).2)).trans hlogQmax
      have hphi := zRough_totient_ge_half hq1 hZ10 hqR (by linarith [primeFactors_card_le_two_log hq1])
      have hinv : ((q.totient : ℕ) : ℝ)⁻¹ ≤ 2 * (q : ℝ)⁻¹ := by
        have h := (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))
          (by have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1; linarith : 0 < (q : ℝ) / 2)).mpr hphi
        rwa [inv_div, div_eq_mul_inv] at h
      rw [div_eq_mul_inv]
      calc |coeff q| * ((q.totient : ℕ) : ℝ)⁻¹
          ≤ C_c * (2 * (q : ℝ)⁻¹) := mul_le_mul (hcoeff q hqI) hinv (by positivity) hCc_nn
        _ = 2 * C_c * (q : ℝ)⁻¹ := by ring
    calc (∑ q ∈ Q_set, |coeff q| / (q.totient : ℝ))
        ≤ ∑ q ∈ Q_set, (2 * C_c) * (q : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = (2 * C_c) * ∑ q ∈ Q_set, (q : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * C_c) * (3 * L) := mul_le_mul_of_nonneg_left hsum_inv_q (by linarith)
      _ = 6 * C_c * L := by ring
  -- Step 3: Bonferroni truncation bound via `typeI_single_a_bonferroni`!
  have hBonf_gen : ∀ (W_h : ℕ → ℝ) (M_W : ℝ), 0 ≤ M_W →
      (∀ h ∈ Finset.Ioc hLo hHi, 0 ≤ W_h h ∧ W_h h ≤ M_W) →
      |(∑ q ∈ Q_set, coeff q * ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN), W_h h) -
       (∑ q ∈ Q_set, ∑ r ∈ R_set, coeff q * ((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ (q * r) ∣ (N - a * h)), W_h h)| ≤
      M_W * C_c * (6 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 + (Q_max : ℝ) * Z ^ (R_I + 1)) := by
    intro W_h M_W hMW hWh
    have hB0 := typeI_single_a_bonferroni (R_I := R_I) ha_pos hLo_le_Hi hHi_le_N hgap hlen_le hCc_nn hMW hPaN_pos hPaN_sq
      Q_set (fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1) hQ_cop_r
      coeff (fun q hq => hcoeff q (Finset.mem_filter.mp hq).1) W_h hWh
    have hQcard : (Q_set.card : ℝ) ≤ (Q_max : ℝ) := by
      have hc : Q_set.card ≤ Q_max := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast hc
    refine hB0.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul hQcard hR_rem_card (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (mul_nonneg hMW hCc_nn))
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hsum_inv_q (by positivity : 0 ≤ 2 * (x / (a : ℝ)))) hR_rem_inv
      (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    linarith
  -- Step 4: Prepare `M_set := (Q_set ×ˢ R_set).image (fun qr => qr.1 * qr.2)` and `coeff_m` for BV!
  set Q₀ : ℝ := (Q_max : ℝ) * Z ^ R_I
  have hQ0_ge1 : 1 ≤ Q₀ := by
    have h1 : (1 : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hQmax1
    have h2 : (1 : ℝ) ≤ Z ^ R_I := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  set M_set := (Q_set ×ˢ R_set).image (fun qr : ℕ × ℕ => qr.1 * qr.2)
  have hM_sub : M_set ⊆ Finset.Icc 1 (Nat.floor Q₀) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨q, r⟩, hqr, rfl⟩
    rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hqQ : (q : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    have hr1 : 1 ≤ r := (hPaN_div_props r (Finset.mem_filter.mp hr).1).2.1
    have hrZ : (r : ℝ) ≤ Z ^ R_I :=
      (hr_le_Zpow r (Finset.mem_filter.mp hr).1).trans (pow_le_pow_right₀ (by linarith) (Finset.mem_filter.mp hr).2)
    refine Finset.mem_Icc.mpr ⟨by nlinarith, (Nat.le_floor_iff (by linarith)).mpr ?_⟩
    rw [Nat.cast_mul]; exact mul_le_mul hqQ hrZ (Nat.cast_nonneg r) (Nat.cast_nonneg Q_max)
  have hM_cop : ∀ m ∈ M_set, Nat.Coprime a m ∧ Nat.Coprime N m := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨⟨q, r⟩, hqr, rfl⟩
    rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
    have h := hQ_cop_r q hq r (Finset.mem_filter.mp hr).1
    exact ⟨h.2.1.symm, h.2.2.symm⟩
  let coeff_m : ℕ → ℝ := fun m =>
    ∑ qr ∈ (Q_set ×ˢ R_set).filter (fun qr => qr.1 * qr.2 = m),
      coeff qr.1 * ((ArithmeticFunction.moebius qr.2 : ℤ) : ℝ)
  obtain ⟨hcoeff_m_bd, hsum_M_eq, hsum_phi_eq⟩ := typeI_coeff_m_props Q_set R_set coeff C_c hCc_nn
    (fun q hq => hcoeff q (Finset.mem_filter.mp hq).1)
    (fun q hq r hr => (hQ_cop_r q hq r (Finset.mem_filter.mp hr).1).1) hmul_inj
  -- Integral bounds & `typeI_integral_snap_and_cov`!
  have hsnap := typeI_integral_snap_and_cov ha1 hx4 hxy hN4x hLa3 rfl rfl
  obtain ⟨hli_le, hWint_le⟩ := typeI_single_a_int_bounds ha_pos hL1 hlogN hLo2 hLo_le_Hi hgap hHi_le_4xa
  have hQ_phi_abs : |∑ q ∈ Q_set, coeff q / (q.totient : ℝ)| ≤ 6 * C_c * L := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun q _ => by
      rw [abs_div, abs_of_nonneg (a := (q.totient : ℝ)) (Nat.cast_nonneg q.totient)])).trans hsum_coeff_phi)
  have hBV_pow : (hHi : ℝ) / (Real.log (hHi : ℝ)) ^ A_BV ≤ (4 * x / (a : ℝ)) / (L / 2) ^ A_BV := by
    have hpow : (L / 2) ^ A_BV ≤ (Real.log (hHi : ℝ)) ^ A_BV :=
      Real.rpow_le_rpow (by linarith only [hL1]) hlogH_ge (le_of_lt hABV_pos)
    exact div_le_div₀ (div_nonneg (by linarith only [hx4]) (le_of_lt ha_pos)) hHi_le_4xa
      (Real.rpow_pos_of_pos (by linarith only [hL1]) _) hpow
  -- Step 5: Rewrite outer `q`-sum to `Q_set` and combine all 4 errors for both unweighted & weighted!
  have houter_rew : ∀ W : ℕ → ℝ,
      (∑ q ∈ (Finset.Icc 1 Q_max).filter (IsZRough Z), coeff q *
        ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y ∧
          q * r < N ∧ a ∣ (N - q * r) ∧ Nat.Prime ((N - q * r) / a)), W (q * r)) =
      ∑ q ∈ Q_set, coeff q *
        ∑ h ∈ (Finset.Ioc hLo hHi).filter (fun h => Nat.Prime h ∧ q ∣ (N - a * h) ∧ Nat.Coprime (N - a * h) P_aN),
          W (N - a * h) := fun W => by
    have hsub : Q_set ⊆ (Finset.Icc 1 Q_max).filter (IsZRough Z) := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hI, hR, _⟩; exact Finset.mem_filter.mpr ⟨hI, hR⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun q hq => ?_)
      rcases Finset.mem_filter.mp hq with ⟨hI, hR, hcop⟩
      have hrw := (typeI_single_a_rewrite hNeven hL1 hP_disj ha hx4 hxy hZ_gt_a hLa_gt' rfl rfl
        (Finset.mem_Icc.mp hI).1 (Finset.mem_Icc.mp hI).2 hR W).2 hcop
      rw [hrw.2]
    · intro q hq hnot
      rcases Finset.mem_filter.mp hq with ⟨hI, hR⟩
      have hncop : ¬ Nat.Coprime q N := fun hc => hnot (Finset.mem_filter.mpr ⟨hI, hR, hc⟩)
      have h0 := (typeI_single_a_rewrite hNeven hL1 hP_disj ha hx4 hxy hZ_gt_a hLa_gt' rfl rfl
        (Finset.mem_Icc.mp hI).1 (Finset.mem_Icc.mp hI).2 hR W).1 hncop
      rw [h0, mul_zero]
  refine ⟨?_, ?_⟩
  · -- Unweighted case (`W ≡ 1`):
    rw [houter_rew (fun _ => (1 : ℝ))]
    exact typeI_single_a_eval_unweighted_combine hCBV_nn hBV_at hL1
      hLo2 hLo_le_Hi hHi_le_N hQ0_ge1 hQ0_le hCc_nn P_aN Q_set R_set M_set hM_sub hM_cop
      coeff coeff_m hcoeff_m_bd hsum_M_eq hsum_phi_eq
      (hBonf_gen (fun _ => (1 : ℝ)) 1 zero_le_one (fun _ _ => ⟨zero_le_one, le_rfl⟩))
      hBV_pow hli_le hQ_phi_abs hR_set_comp hsieve_le1 hsnap.1
  · -- Weighted case (`W(k) = Real.log k`):
    rw [houter_rew (fun k => Real.log (k : ℝ))]
    have hWh : ∀ h ∈ Finset.Ioc hLo hHi, 0 ≤ Real.log ((N - a * h : ℕ) : ℝ) ∧ Real.log ((N - a * h : ℕ) : ℝ) ≤ 2 * L := by
      intro h hh
      have hI := Finset.mem_Ioc.mp hh
      have hah_le : a * h ≤ a * hHi := Nat.mul_le_mul_left a hI.2
      have h1 : (1 : ℝ) ≤ (N : ℝ) - (a : ℝ) * (h : ℝ) := by
        have hle' : (a : ℝ) * (h : ℝ) ≤ (a : ℝ) * (hHi : ℝ) := by exact_mod_cast hah_le
        linarith only [hle', hgap]
      have hcast : ((N - a * h : ℕ) : ℝ) = (N : ℝ) - (a : ℝ) * (h : ℝ) := by
        rw [Nat.cast_sub (hah_le.trans hHi_le_N), Nat.cast_mul]
      rw [hcast]
      have hah_nn : 0 ≤ (a : ℝ) * (h : ℝ) := mul_nonneg (le_of_lt ha_pos) (Nat.cast_nonneg h)
      refine ⟨Real.log_nonneg h1, (Real.log_le_log (by linarith only [h1]) (by linarith only [hah_nn])).trans hlogN⟩
    exact typeI_single_a_eval_weighted_combine hCBV_nn hBV_at ha1 hL1 hx4 hN4x hlogN
      hLo2 hLo_le_Hi hHi_le_N hgap hQ0_ge1 hQ0_le hCc_nn P_aN Q_set R_set M_set hM_sub hM_cop
      coeff coeff_m hcoeff_m_bd hsum_M_eq hsum_phi_eq
      (hBonf_gen (fun h => Real.log ((N - a * h : ℕ) : ℝ)) (2 * L) (by linarith only [hL1]) hWh)
      hBV_pow hWint_le hQ_phi_abs hR_set_comp hsieve_le1 hsnap.2

/-- Swap `omega27T1` to an outer sum over marks `a ∈ omega27MarkSet N L`, splitting `log r = log(d * r) - log d`. -/
private lemma omega27T1_swap_markSet (N : ℕ) (x y L : ℝ) :
    let Z := omega27Z L
    let U := omega27U x
    omega27T1 N x y L = ∑ a ∈ omega27MarkSet N L,
      ((∑ d ∈ (Finset.Icc 1 U).filter (IsZRough Z), ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y ∧
            d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a)), Real.log ((d * r : ℕ) : ℝ)) -
       (∑ d ∈ (Finset.Icc 1 U).filter (IsZRough Z), (((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ)) *
          ∑ _r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y ∧
            d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a)), (1 : ℝ))) := by
  intro Z U
  unfold omega27T1 omega27GN
  have h1 : ∀ d ∈ (Finset.Icc 1 U).filter (IsZRough Z),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        (∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y),
          Real.log (r : ℝ) * ∑ a ∈ omega27MarkSet N L, if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then (1 : ℝ) else 0) =
      ∑ a ∈ omega27MarkSet N L,
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y ∧
            d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a)), Real.log ((d * r : ℕ) : ℝ) -
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ)) *
          ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y ∧
            d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a)), (1 : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hfilt : ((Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y)).filter
          (fun r => d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a)) =
        (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y ∧
          d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a)) := by
      ext r; simp only [Finset.mem_filter]; tauto
    have hite : (∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Real.log (r : ℝ) *
            if d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a) then (1 : ℝ) else 0)) =
        ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y ∧
          d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a)),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (r : ℝ) := by
      conv_rhs => rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => by split_ifs <;> ring)
    rw [hite, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    rw [Nat.cast_mul, Real.log_mul hd_ne hr_ne]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => by rw [Finset.sum_sub_distrib])

/-- Group `omega27T2` by `q = d * l` and swap to an outer sum over marks `a ∈ omega27MarkSet N L`. -/
private lemma omega27T2_swap_markSet (N : ℕ) (x y L : ℝ) :
    let Z := omega27Z L
    let U := omega27U x
    omega27T2 N x y L = ∑ a ∈ omega27MarkSet N L,
      ∑ q ∈ (Finset.Icc 1 (U ^ 2)).filter (IsZRough Z), typeIRho2 U Z q *
        ∑ _r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y ∧
          q * r < N ∧ a ∣ (N - q * r) ∧ Nat.Prime ((N - q * r) / a)), (1 : ℝ) := by
  intro Z U
  unfold omega27T2
  have hgroup : (∑ d ∈ (Finset.Icc 1 U).filter (IsZRough Z),
        ∑ l ∈ (Finset.Icc 1 U).filter (IsZRough Z),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt l *
            ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * l * r ∧ d * l * r ≤ Nat.floor y),
              omega27GN N L (d * l * r)) =
      ∑ q ∈ (Finset.Icc 1 (U ^ 2)).filter (IsZRough Z), typeIRho2 U Z q *
        ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y),
          omega27GN N L (q * r) := by
    have hRHS : ∀ q ∈ (Finset.Icc 1 (U ^ 2)).filter (IsZRough Z),
        typeIRho2 U Z q *
          (∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y),
            omega27GN N L (q * r)) =
        ∑ dl ∈ q.divisorsAntidiagonal.filter (fun dl => dl.1 ≤ U ∧ dl.2 ≤ U ∧ IsZRough Z dl.1 ∧ IsZRough Z dl.2),
          ((ArithmeticFunction.moebius dl.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt dl.2 *
            ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y),
              omega27GN N L (q * r) := by
      intro q _; unfold typeIRho2; rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl hRHS, Finset.sum_sigma', Finset.sum_sigma']
    refine (Finset.sum_bij (fun ⟨_, dl⟩ _ => ⟨dl.1, dl.2⟩) ?_ ?_ ?_ ?_).symm
    · rintro ⟨q, ⟨d, l⟩⟩ h
      rcases Finset.mem_sigma.mp h with ⟨_, hdl⟩
      rcases Finset.mem_filter.mp hdl with ⟨hdlA, hdU, hlU, hdR, hlR⟩
      have hmem := Nat.mem_divisorsAntidiagonal.mp hdlA
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => hmem.2 (by rw [← hmem.1, h0, zero_mul]))
      have hl1 : 1 ≤ l := Nat.pos_of_ne_zero (fun h0 => hmem.2 (by rw [← hmem.1, h0, mul_zero]))
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdU⟩, hdR⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl1, hlU⟩, hlR⟩⟩
    · rintro ⟨q₁, ⟨d₁, l₁⟩⟩ h₁ ⟨q₂, ⟨d₂, l₂⟩⟩ h₂ heq; dsimp only at heq
      have hd : d₁ = d₂ := congrArg Sigma.fst heq
      have hl : l₁ = l₂ := by simpa only [Sigma.mk.inj_iff, hd, heq_eq_eq, true_and] using heq
      have hp₁ : d₁ * l₁ = q₁ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).1).1
      have hp₂ : d₂ * l₂ = q₂ := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).1).1
      have hq : q₁ = q₂ := by rw [← hp₁, ← hp₂, hd, hl]
      subst hq; subst hd; subst hl; rfl
    · rintro ⟨d, l⟩ h
      rcases Finset.mem_sigma.mp h with ⟨hd, hl⟩
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdR⟩
      rcases Finset.mem_filter.mp hl with ⟨hlI, hlR⟩
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hlI).1
      have hdl_le : d * l ≤ U ^ 2 := by rw [sq]; exact Nat.mul_le_mul (Finset.mem_Icc.mp hdI).2 (Finset.mem_Icc.mp hlI).2
      refine ⟨⟨d * l, (d, l)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hdl_le⟩,
        isZRough_mul_iff.mpr ⟨hdR, hlR⟩⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt (mul_pos hd1 hl1)⟩,
          (Finset.mem_Icc.mp hdI).2, (Finset.mem_Icc.mp hlI).2, hdR, hlR⟩⟩, rfl⟩
    · rintro ⟨q, ⟨d, l⟩⟩ h
      have hp : d * l = q := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).1).1
      dsimp only; rw [hp]
  rw [hgroup]
  unfold omega27GN
  have h1 : ∀ q ∈ (Finset.Icc 1 (U ^ 2)).filter (IsZRough Z),
      typeIRho2 U Z q * (∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y),
        ∑ a ∈ omega27MarkSet N L, if q * r < N ∧ a ∣ (N - q * r) ∧ Nat.Prime ((N - q * r) / a) then (1 : ℝ) else 0) =
      ∑ a ∈ omega27MarkSet N L, typeIRho2 U Z q *
        ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y ∧
          q * r < N ∧ a ∣ (N - q * r) ∧ Nat.Prime ((N - q * r) / a)), (1 : ℝ) := by
    intro q _
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    congr 1
    have hfilt : ((Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y)).filter
          (fun r => q * r < N ∧ a ∣ (N - q * r) ∧ Nat.Prime ((N - q * r) / a)) =
        (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y ∧
          q * r < N ∧ a ∣ (N - q * r) ∧ Nat.Prime ((N - q * r) / a)) := by
      ext r; simp only [Finset.mem_filter]; tauto
    conv_rhs => rw [← hfilt, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

/-- Elementary bounds on the two `u ∈ [x, y]` main-term integrals in `typeI_per_a_combine`. -/
private lemma typeI_per_a_int_bounds {N a : ℕ} {x y L : ℝ}
    (ha_pos : (0 : ℝ) < (a : ℝ)) (hx4 : 4 ≤ x) (hxy : x < y) (hy2x : y ≤ 2 * x)
    (hN4x : (N : ℝ) = 4 * x) (hlogN : Real.log (N : ℝ) ≤ 2 * L) (hL1 : 1 ≤ L)
    (hLa3 : (3 : ℝ) < ((N : ℝ) - y) / (a : ℝ)) :
    |(a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹| ≤ 2 * (x / (a : ℝ)) ∧
    |(a : ℝ)⁻¹ * ∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹| ≤ 4 * L * (x / (a : ℝ)) := by
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; have h21 : (2 : ℕ) * ((1 : ℝ) / 2) = 1 := by norm_num
      rw [h21]; have := Real.exp_one_lt_d9; nlinarith
    have := Real.log_le_log (Real.exp_pos _) (by nlinarith [Real.exp_pos ((1 : ℝ) / 2)] : Real.exp ((1 : ℝ) / 2) ≤ 2)
    rwa [Real.log_exp] at this
  have hlog_ge : ∀ u ∈ Set.Icc x y, (1 : ℝ) / 2 ≤ Real.log (((N : ℝ) - u) / (a : ℝ)) := by
    intro u hu
    have h1 : (2 : ℝ) ≤ ((N : ℝ) - u) / (a : ℝ) := by
      have h2 : ((N : ℝ) - y) / (a : ℝ) ≤ ((N : ℝ) - u) / (a : ℝ) := div_le_div_of_nonneg_right (by linarith [hu.2]) (le_of_lt ha_pos)
      linarith
    exact hlog2_ge.trans (Real.log_le_log (by norm_num) h1)
  have hcont0 : ContinuousOn (fun u : ℝ => (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹) (Set.Icc x y) := by
    refine ContinuousOn.inv₀ (Real.continuousOn_log.comp ((continuousOn_const.sub continuousOn_id).div_const _) ?_) ?_
    · intro u hu; exact ne_of_gt (div_pos (by linarith [hu.2]) ha_pos)
    · intro u hu; exact ne_of_gt (by linarith [hlog_ge u hu])
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
    have hint_le : |∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹| ≤ 2 * x := by
      have h1 : |∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹| ≤ ∫ _u in x..y, (2 : ℝ) :=
        (intervalIntegral.abs_integral_le_integral_abs (le_of_lt hxy)).trans
          (intervalIntegral.integral_mono_on (le_of_lt hxy)
            (hcont0.mono (by rw [Set.uIcc_of_le (le_of_lt hxy)])).intervalIntegrable.abs intervalIntegrable_const (fun u hu => by
              have hlg := hlog_ge u hu
              rw [abs_of_pos (inv_pos.mpr (by linarith))]
              have h := (inv_le_inv₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlg
              norm_num at h; exact h))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
    calc (a : ℝ)⁻¹ * |∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹|
        ≤ (a : ℝ)⁻¹ * (2 * x) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 2 * (x / (a : ℝ)) := by ring
  · rw [abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
    have hcont1 : ContinuousOn (fun u : ℝ => Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹) (Set.Icc x y) :=
      ContinuousOn.mul (Real.continuousOn_log.mono (fun u hu => ne_of_gt (by linarith [hu.1]))) hcont0
    have hint_le : |∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹| ≤ 4 * L * x := by
      have h1 : |∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹| ≤ ∫ _u in x..y, (4 * L) :=
        (intervalIntegral.abs_integral_le_integral_abs (le_of_lt hxy)).trans
          (intervalIntegral.integral_mono_on (le_of_lt hxy)
            (hcont1.mono (by rw [Set.uIcc_of_le (le_of_lt hxy)])).intervalIntegrable.abs intervalIntegrable_const (fun u hu => by
              have hlg := hlog_ge u hu
              have hinv : |(Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹| ≤ 2 := by
                rw [abs_of_pos (inv_pos.mpr (by linarith))]
                have h := (inv_le_inv₀ (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)).mpr hlg
                norm_num at h; exact h
              have hlu : |Real.log u| ≤ 2 * L := by
                rw [abs_of_nonneg (Real.log_nonneg (by linarith [hu.1]))]
                exact (Real.log_le_log (by linarith [hu.1]) (by linarith [hu.2])).trans hlogN
              rw [abs_mul]; nlinarith [mul_le_mul hlu hinv (abs_nonneg _) (by linarith)]))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1; nlinarith
    calc (a : ℝ)⁻¹ * |∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹|
        ≤ (a : ℝ)⁻¹ * (4 * L * x) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 4 * L * (x / (a : ℝ)) := by ring

/-- Parameter-threshold inequalities for `hHi_a` and `Q₀` at a single mark `a ∈ omega27MarkSet N L`. -/
private lemma typeI_per_a_Q0_bounds {B_BV x y L Z : ℝ} {N U R_I a : ℕ}
    (hBBV_pos : 0 < B_BV) (hL10000 : 10000 ≤ L) (hx4 : 4 ≤ x) (hxy : x < y) (hy2x : y ≤ 2 * x)
    (hN4x : (N : ℝ) = 4 * x) (hx_eq_exp : Real.exp L = x) (hlogN : Real.log (N : ℝ) ≤ 2 * L)
    (hZ10 : 10 ≤ Z) (hU2_le : ((U ^ 2 : ℕ) : ℝ) ≤ x ^ ((2 : ℝ) / 5))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (ha : a ∈ omega27MarkSet N L)
    (hZ_pow_le : Z ^ (R_I + 1) ≤ Real.exp (L / 100))
    (hexp_a_le : Real.exp (52 * L ^ (0.002 : ℝ)) ≤ Real.exp (L / 100))
    (hL_BBV_le : L ^ B_BV ≤ Real.exp (L / 40)) :
    let hHi_a : ℕ := Nat.ceil (((N : ℝ) - x) / (a : ℝ)) - 1
    max (max Z ((U ^ 2 : ℕ) : ℝ)) 3 < ((N : ℝ) - y) / (a : ℝ) ∧
    max (max Z (U : ℝ)) 3 < ((N : ℝ) - y) / (a : ℝ) ∧
    L / 2 ≤ Real.log (hHi_a : ℝ) ∧
    ((U ^ 2 : ℕ) : ℝ) * Z ^ R_I ≤ (hHi_a : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (hHi_a : ℝ)) ^ B_BV ∧
    (U : ℝ) * Z ^ R_I ≤ (hHi_a : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (hHi_a : ℝ)) ^ B_BV := by
  intro hHi_a
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hprops := mem_omega27MarkSet_props hL1 hP_disj ha
  have ha2 : 2 ≤ a := hprops.2.2.1
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_le : (a : ℝ) ≤ Real.exp (L / 100) := by
    have h1 : (a : ℝ) ≤ Real.exp (52 * L ^ (0.002 : ℝ)) := hprops.2.2.2.2.1.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) (by norm_num)))
    exact h1.trans hexp_a_le
  have hLa_ge_exp : Real.exp (99 * L / 100) ≤ ((N : ℝ) - y) / (a : ℝ) := by
    have h1 : 2 * x ≤ (N : ℝ) - y := by linarith
    have h2 : Real.exp (99 * L / 100) * (a : ℝ) ≤ x := by
      calc Real.exp (99 * L / 100) * (a : ℝ)
          ≤ Real.exp (99 * L / 100) * Real.exp (L / 100) := mul_le_mul_of_nonneg_left ha_le (le_of_lt (Real.exp_pos _))
        _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
        _ = x := hx_eq_exp
    rw [le_div_iff₀ ha_pos]; linarith
  have hLa_gt_U2 : max (max Z ((U ^ 2 : ℕ) : ℝ)) 3 < ((N : ℝ) - y) / (a : ℝ) := by
    have hZ_lt : Z < Real.exp (99 * L / 100) := by
      have h2 : Z ≤ Z ^ (R_I + 1) := le_self_pow₀ (by linarith) (by omega)
      exact (h2.trans hZ_pow_le).trans_lt (Real.exp_lt_exp.mpr (by linarith))
    have hU2_lt : ((U ^ 2 : ℕ) : ℝ) < Real.exp (99 * L / 100) := by
      calc ((U ^ 2 : ℕ) : ℝ) ≤ x ^ ((2 : ℝ) / 5) := hU2_le
        _ = Real.exp (2 * L / 5) := by rw [← hx_eq_exp, ← Real.exp_mul]; congr 1; ring
        _ < Real.exp (99 * L / 100) := Real.exp_lt_exp.mpr (by linarith)
    have h3_lt : (3 : ℝ) < Real.exp (99 * L / 100) := by linarith [Real.add_one_le_exp (99 * L / 100)]
    exact lt_of_lt_of_le (max_lt (max_lt hZ_lt hU2_lt) h3_lt) hLa_ge_exp
  have hLa_gt_U : max (max Z (U : ℝ)) 3 < ((N : ℝ) - y) / (a : ℝ) := by
    have hU_le : (U : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) U
    exact lt_of_le_of_lt (max_le_max_right 3 (max_le_max_left Z hU_le)) hLa_gt_U2
  have hHa_ge : Real.exp (99 * L / 100) ≤ ((N : ℝ) - x) / (a : ℝ) :=
    hLa_ge_exp.trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt ha_pos))
  have hHa_pos : 0 < ((N : ℝ) - x) / (a : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hHa_ge
  have hhHi_ge_exp : Real.exp (98 * L / 100) ≤ (hHi_a : ℝ) := by
    have hceil3 : 3 ≤ Nat.ceil (((N : ℝ) - x) / (a : ℝ)) := by
      have h3 : (3 : ℝ) ≤ Real.exp (99 * L / 100) := by linarith [Real.add_one_le_exp (99 * L / 100)]
      exact_mod_cast (h3.trans (hHa_ge.trans (Nat.le_ceil _)))
    have hsub : ((N : ℝ) - x) / (a : ℝ) - 1 ≤ (hHi_a : ℝ) := by
      dsimp only [hHi_a]; rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [Nat.le_ceil (((N : ℝ) - x) / (a : ℝ))]
    have hgap : Real.exp (98 * L / 100) + 1 ≤ Real.exp (99 * L / 100) := by
      have h1 : (2 : ℝ) ≤ Real.exp (L / 100) := by linarith [Real.add_one_le_exp (L / 100)]
      have h2 : Real.exp (99 * L / 100) = Real.exp (98 * L / 100) * Real.exp (L / 100) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : (1 : ℝ) ≤ Real.exp (98 * L / 100) := Real.one_le_exp (by linarith)
      nlinarith
    linarith
  have hlogH_ge : L / 2 ≤ Real.log (hHi_a : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hhHi_ge_exp
    rw [Real.log_exp] at h1; linarith
  have hlogH_le : Real.log (hHi_a : ℝ) ≤ 2 * L := by
    have h1 : (hHi_a : ℝ) ≤ (N : ℝ) := by
      have hHa_le : ((N : ℝ) - x) / (a : ℝ) ≤ (N : ℝ) := by
        rw [div_le_iff₀ ha_pos]; have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
        nlinarith
      have hceil1 : 1 ≤ Nat.ceil (((N : ℝ) - x) / (a : ℝ)) := Nat.ceil_pos.mpr hHa_pos
      dsimp only [hHi_a]; rw [Nat.cast_sub hceil1, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (le_of_lt hHa_pos)]
    exact (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hhHi_ge_exp) h1).trans hlogN
  have hQ0_le_U2 : ((U ^ 2 : ℕ) : ℝ) * Z ^ R_I ≤ (hHi_a : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (hHi_a : ℝ)) ^ B_BV := by
    have hZRI_le : Z ^ R_I ≤ Real.exp (L / 100) :=
      (pow_le_pow_right₀ (by linarith [hZ10]) (Nat.le_succ R_I)).trans hZ_pow_le
    have hLHS : ((U ^ 2 : ℕ) : ℝ) * Z ^ R_I ≤ Real.exp (41 * L / 100) := by
      have h1 : ((U ^ 2 : ℕ) : ℝ) ≤ Real.exp (40 * L / 100) := by
        calc ((U ^ 2 : ℕ) : ℝ) ≤ x ^ ((2 : ℝ) / 5) := hU2_le
          _ = Real.exp (40 * L / 100) := by rw [← hx_eq_exp, ← Real.exp_mul]; congr 1; ring
      calc ((U ^ 2 : ℕ) : ℝ) * Z ^ R_I ≤ Real.exp (40 * L / 100) * Real.exp (L / 100) :=
            mul_le_mul h1 hZRI_le (by positivity) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (41 * L / 100) := by rw [← Real.exp_add]; congr 1; ring
    have hRHS_num : Real.exp (49 * L / 100) ≤ (hHi_a : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) hhHi_ge_exp (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.exp_mul] at h1; convert h1 using 2; ring
    have hlogH_pow : (Real.log (hHi_a : ℝ)) ^ B_BV ≤ Real.exp (L / 20) := by
      have h2pow : (2 : ℝ) ^ B_BV ≤ Real.exp (L / 40) := by
        have h2L : (2 : ℝ) ≤ L := by linarith
        exact (Real.rpow_le_rpow (by norm_num) h2L (le_of_lt hBBV_pos)).trans hL_BBV_le
      calc (Real.log (hHi_a : ℝ)) ^ B_BV ≤ (2 * L) ^ B_BV :=
            Real.rpow_le_rpow (by linarith) hlogH_le (le_of_lt hBBV_pos)
        _ = (2 : ℝ) ^ B_BV * L ^ B_BV := Real.mul_rpow (by norm_num) (le_of_lt hL_pos)
        _ ≤ Real.exp (L / 40) * Real.exp (L / 40) := mul_le_mul h2pow hL_BBV_le (by positivity) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (L / 20) := by rw [← Real.exp_add]; congr 1; ring
    have hRHS_ge : Real.exp (44 * L / 100) ≤ (hHi_a : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (hHi_a : ℝ)) ^ B_BV := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      calc Real.exp (44 * L / 100) * (Real.log (hHi_a : ℝ)) ^ B_BV
          ≤ Real.exp (44 * L / 100) * Real.exp (L / 20) := mul_le_mul_of_nonneg_left hlogH_pow (le_of_lt (Real.exp_pos _))
        _ = Real.exp (49 * L / 100) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ (hHi_a : ℝ) ^ ((1 : ℝ) / 2) := hRHS_num
    exact hLHS.trans ((Real.exp_le_exp.mpr (by linarith)).trans hRHS_ge)
  have hQ0_le_U : (U : ℝ) * Z ^ R_I ≤ (hHi_a : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (hHi_a : ℝ)) ^ B_BV := by
    have hU_le : (U : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) U
    exact (mul_le_mul_of_nonneg_right hU_le (by positivity)).trans hQ0_le_U2
  exact ⟨hLa_gt_U2, hLa_gt_U, hlogH_ge, hQ0_le_U2, hQ0_le_U⟩

/-- Algebraic combination of the 3 `Err_a` error terms for a single mark `a` in `typeI_per_a_combine`. -/
private lemma typeI_per_a_err_comb {A_I C_BV x L Z : ℝ} {U R_I a : ℕ}
    (hCBV_nn : 0 ≤ C_BV) (hL1 : 1 ≤ L) (hx4 : 4 ≤ x) (hZ10 : 10 ≤ Z)
    (ha_pos : (0 : ℝ) < (a : ℝ)) (hU_le_U2 : (U : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ))
    (h4_inv : ((4 : ℝ) ^ (R_I + 1))⁻¹ ≤ L ^ (-(A_I + 12))) :
    2 * L * (1 * (102 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 +
      (U : ℝ) * Z ^ (R_I + 1) + 2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ (A_I + 4) + 24 * L)) +
    L * (102 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 +
      (U : ℝ) * Z ^ (R_I + 1) + 2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ (A_I + 4) + 24 * L) +
    (2 * L) * (102 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 +
      ((U ^ 2 : ℕ) : ℝ) * Z ^ (R_I + 1) + 2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ (A_I + 4) + 24 * L) ≤
    (510 * Real.exp 52 + 40 * 2 ^ (A_I + 4) * C_BV) * (x / (a : ℝ)) * L ^ (-A_I) +
    6 * L * ((U ^ 2 : ℕ) : ℝ) * Z ^ (R_I + 1) + 120 * L ^ 2 := by
  have hL_pos : 0 < L := by linarith
  have hpow_L_4 : L ^ 4 * ((4 : ℝ) ^ (R_I + 1))⁻¹ ≤ L ^ (-(A_I + 8)) := by
    have h1 : L ^ 4 * L ^ (-(A_I + 12)) = L ^ (-(A_I + 8)) := by
      rw [← Real.rpow_natCast L 4, ← Real.rpow_add hL_pos]; congr 1; push_cast; ring
    calc L ^ 4 * ((4 : ℝ) ^ (R_I + 1))⁻¹ ≤ L ^ 4 * L ^ (-(A_I + 12)) := mul_le_mul_of_nonneg_left h4_inv (by positivity)
      _ = L ^ (-(A_I + 8)) := h1
  have hpow_L_2 : L ^ 2 * L ^ (-(A_I + 8)) ≤ L ^ (-A_I) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hpow_BV : L ^ 2 / (L / 2) ^ (A_I + 4) ≤ 2 ^ (A_I + 4) * L ^ (-A_I) := by
    rw [Real.div_rpow (le_of_lt hL_pos) (by norm_num), div_div_eq_mul_div, mul_comm (L ^ 2), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_natCast L 2, ← Real.rpow_sub hL_pos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hxa_nn : 0 ≤ x / (a : ℝ) := div_nonneg (by linarith) (le_of_lt ha_pos)
  have h1 : 510 * L ^ 2 * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 ≤
      510 * Real.exp 52 * (x / (a : ℝ)) * L ^ (-A_I) := by
    have hc_nn : 0 ≤ 510 * Real.exp 52 * (x / (a : ℝ)) := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _))) hxa_nn
    calc 510 * L ^ 2 * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4
        = 510 * Real.exp 52 * (x / (a : ℝ)) * (L ^ 2 * (L ^ 4 * ((4 : ℝ) ^ (R_I + 1))⁻¹)) := by ring
      _ ≤ 510 * Real.exp 52 * (x / (a : ℝ)) * (L ^ 2 * L ^ (-(A_I + 8))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_L_4 (sq_nonneg L)) hc_nn
      _ ≤ 510 * Real.exp 52 * (x / (a : ℝ)) * L ^ (-A_I) := mul_le_mul_of_nonneg_left hpow_L_2 hc_nn
  have h2 : 40 * L * C_BV * (x / (a : ℝ)) / (L / 2) ^ (A_I + 4) ≤
      40 * 2 ^ (A_I + 4) * C_BV * (x / (a : ℝ)) * L ^ (-A_I) := by
    have hL_le_L2 : L ≤ L ^ 2 := by nlinarith
    have hc_nn : 0 ≤ 40 * C_BV * (x / (a : ℝ)) := mul_nonneg (mul_nonneg (by norm_num) hCBV_nn) hxa_nn
    calc 40 * L * C_BV * (x / (a : ℝ)) / (L / 2) ^ (A_I + 4)
        ≤ 40 * L ^ 2 * C_BV * (x / (a : ℝ)) / (L / 2) ^ (A_I + 4) :=
          div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hCBV_nn hxa_nn]) (Real.rpow_nonneg (by linarith) _)
      _ = 40 * C_BV * (x / (a : ℝ)) * (L ^ 2 / (L / 2) ^ (A_I + 4)) := by ring
      _ ≤ 40 * C_BV * (x / (a : ℝ)) * (2 ^ (A_I + 4) * L ^ (-A_I)) := mul_le_mul_of_nonneg_left hpow_BV hc_nn
      _ = 40 * 2 ^ (A_I + 4) * C_BV * (x / (a : ℝ)) * L ^ (-A_I) := by ring
  have h4 : 3 * L * (U : ℝ) * Z ^ (R_I + 1) + 2 * L * ((U ^ 2 : ℕ) : ℝ) * Z ^ (R_I + 1) ≤
      6 * L * ((U ^ 2 : ℕ) : ℝ) * Z ^ (R_I + 1) := by
    have hLZ : 0 ≤ L * Z ^ (R_I + 1) := mul_nonneg (le_of_lt hL_pos) (pow_nonneg (by linarith) _)
    nlinarith
  have hring :
      2 * L * (1 * (102 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 +
        (U : ℝ) * Z ^ (R_I + 1) + 2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ (A_I + 4) + 24 * L)) +
      L * (102 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 +
        (U : ℝ) * Z ^ (R_I + 1) + 2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ (A_I + 4) + 24 * L) +
      (2 * L) * (102 * L * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 +
        ((U ^ 2 : ℕ) : ℝ) * Z ^ (R_I + 1) + 2 * C_BV * (4 * x / (a : ℝ)) / (L / 2) ^ (A_I + 4) + 24 * L) =
      510 * L ^ 2 * (x / (a : ℝ)) * ((4 : ℝ) ^ (R_I + 1))⁻¹ * Real.exp 52 * L ^ 4 +
      (3 * L * (U : ℝ) * Z ^ (R_I + 1) + 2 * L * ((U ^ 2 : ℕ) : ℝ) * Z ^ (R_I + 1)) +
      40 * L * C_BV * (x / (a : ℝ)) / (L / 2) ^ (A_I + 4) + 120 * L ^ 2 := by ring
  have hring_rhs : (510 * Real.exp 52 + 40 * 2 ^ (A_I + 4) * C_BV) * (x / (a : ℝ)) * L ^ (-A_I) =
      510 * Real.exp 52 * (x / (a : ℝ)) * L ^ (-A_I) + 40 * 2 ^ (A_I + 4) * C_BV * (x / (a : ℝ)) * L ^ (-A_I) := by ring
  rw [hring, hring_rhs]; linarith only [h1, h2, h4]

/-- Per-mark `a ∈ omega27MarkSet N L` combination of the 3 `typeI_single_a_eval` bounds with
`typeIS0`, `typeIS1`, `typeIRho2`, and `singularSeries (a * N)`. Takes `x L Z U R_I` as explicit parameters
to avoid unfolding asymptotic threshold definitions. -/
private lemma typeI_per_a_combine {A_I B_BV C_BV C_46 x y L Z : ℝ} {N U R_I a : ℕ}
    (hAI : 0 < A_I) (hBBV_pos : 0 < B_BV) (hCBV_nn : 0 ≤ C_BV) (hC46_nn : 0 ≤ C_46)
    (hBV_at : ∀ (H Q : ℝ), 2 ≤ H → 1 ≤ Q → Q ≤ H ^ ((1 : ℝ) / 2) / (Real.log H) ^ B_BV →
      ∀ (c : ℕ → ℕ) (z : ℕ → ℝ),
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), Nat.Coprime (c m) m) →
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), 2 ≤ z m ∧ z m ≤ H) →
        ∑ m ∈ Finset.Icc 1 (Nat.floor Q), |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)| ≤
          C_BV * H / (Real.log H) ^ (A_I + 4))
    (hNeven : Even N) (hL10000 : 10000 ≤ L) (hx4 : 4 ≤ x) (hxy : x < y) (hy2x : y ≤ 2 * x)
    (hN4x : (N : ℝ) = 4 * x) (hx_eq_exp : Real.exp L = x) (hlogN : Real.log (N : ℝ) ≤ 2 * L)
    (hZ10 : 10 ≤ Z) (hZ_log : Real.log Z ≤ L) (hcard_Z : 16 * L ≤ Z)
    (hZ_gt_a : Real.exp (2 * L ^ (0.002 : ℝ)) < Z)
    (hU1 : 1 ≤ U) (hlogU : Real.log (U : ℝ) ≤ L) (hlogU2 : Real.log ((U ^ 2 : ℕ) : ℝ) ≤ 2 * L)
    (hU2_le : ((U ^ 2 : ℕ) : ℝ) ≤ x ^ ((2 : ℝ) / 5))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (ha : a ∈ omega27MarkSet N L)
    (h4_inv : ((4 : ℝ) ^ (R_I + 1))⁻¹ ≤ L ^ (-(A_I + 12)))
    (hZ_pow_le : Z ^ (R_I + 1) ≤ Real.exp (L / 100))
    (hexp_a_le : Real.exp (52 * L ^ (0.002 : ℝ)) ≤ Real.exp (L / 100))
    (hL_BBV_le : L ^ B_BV ≤ Real.exp (L / 40))
    (hS0_bd : |typeIS0 N U Z| ≤ C_46 * L ^ (-(A_I + 6)))
    (hS1_bd : |typeIS1 N U Z + singularSeries N / sieveFactorZ Z N| ≤ C_46 * L ^ (-(A_I + 6)))
    (hrho_bd : ∀ q ∈ Finset.Icc 1 (U ^ 2), |typeIRho2 U Z q| ≤ 2 * L)
    (hrho_phi_bd : |∑ q ∈ (Finset.Icc 1 (U ^ 2)).filter (fun q => IsZRough Z q ∧ Nat.Coprime q N),
        typeIRho2 U Z q / (q.totient : ℝ)| ≤ (4 * C_46 + 24) * L ^ (-(A_I + 4))) :
    |(((∑ d ∈ (Finset.Icc 1 U).filter (IsZRough Z), ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y ∧
            d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a)), Real.log ((d * r : ℕ) : ℝ)) -
       (∑ d ∈ (Finset.Icc 1 U).filter (IsZRough Z), (((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ)) *
          ∑ _r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < d * r ∧ d * r ≤ Nat.floor y ∧
            d * r < N ∧ a ∣ (N - d * r) ∧ Nat.Prime ((N - d * r) / a)), (1 : ℝ))) -
      (∑ q ∈ (Finset.Icc 1 (U ^ 2)).filter (IsZRough Z), typeIRho2 U Z q *
        ∑ _r ∈ (Finset.Icc 1 (Nat.floor y)).filter (fun r => IsZRough Z r ∧ Nat.floor x < q * r ∧ q * r ≤ Nat.floor y ∧
          q * r < N ∧ a ∣ (N - q * r) ∧ Nat.Prime ((N - q * r) / a)), (1 : ℝ))) -
     (singularSeries (a * N) / (a : ℝ)) * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹| ≤
    (600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10)) * (x / (a : ℝ)) * L ^ (-A_I) +
    6 * L * ((U ^ 2 : ℕ) : ℝ) * Z ^ (R_I + 1) + 120 * L ^ 2 := by
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hprops := mem_omega27MarkSet_props hL1 hP_disj ha
  have ha2 : 2 ≤ a := hprops.2.2.1
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hLa_gt_U2, hLa_gt_U, hlogH_ge, hQ0_le_U2, hQ0_le_U⟩ :=
    typeI_per_a_Q0_bounds hBBV_pos hL10000 hx4 hxy hy2x hN4x hx_eq_exp hlogN hZ10 hU2_le
      hP_disj ha hZ_pow_le hexp_a_le hL_BBV_le
  have hEval1 := (typeI_single_a_eval hCBV_nn (by linarith : 0 < A_I + 4) hBV_at hNeven hL1 hZ10 hx4 hxy hy2x
    hN4x hlogN hZ_log hP_disj ha hZ_gt_a hU1 (by linarith : Real.log (U : ℝ) ≤ 2 * L) hcard_Z
    hLa_gt_U hQ0_le_U hlogH_ge zero_le_one (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
    (fun d _ => abs_moebius_le_one d)).2
  have hEval2 := (typeI_single_a_eval hCBV_nn (by linarith : 0 < A_I + 4) hBV_at hNeven hL1 hZ10 hx4 hxy hy2x
    hN4x hlogN hZ_log hP_disj ha hZ_gt_a hU1 (by linarith : Real.log (U : ℝ) ≤ 2 * L) hcard_Z
    hLa_gt_U hQ0_le_U hlogH_ge (le_of_lt hL_pos) (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ))
    (fun d hd => by
      rw [abs_mul]
      have hmu := abs_moebius_le_one d
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hlogd : |Real.log (d : ℝ)| ≤ L := by
        rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hd1))]
        exact (Real.log_le_log (Nat.cast_pos.mpr hd1) (by exact_mod_cast (Finset.mem_Icc.mp hd).2)).trans hlogU
      nlinarith [abs_nonneg (Real.log (d : ℝ))])).1
  have hEval3 := (typeI_single_a_eval hCBV_nn (by linarith : 0 < A_I + 4) hBV_at hNeven hL1 hZ10 hx4 hxy hy2x
    hN4x hlogN hZ_log hP_disj ha hZ_gt_a (by nlinarith : 1 ≤ U ^ 2) hlogU2 hcard_Z
    hLa_gt_U2 hQ0_le_U2 hlogH_ge (by linarith) (typeIRho2 U Z) hrho_bd).1
  obtain ⟨hI0_bd, hI1_bd⟩ := typeI_per_a_int_bounds ha_pos hx4 hxy hy2x hN4x hlogN hL1
    (lt_of_le_of_lt (le_max_right _ _) hLa_gt_U2)
  have hsieve_le1 : |sieveFactorZ Z (a * N)| ≤ 1 :=
    (typeI_single_a_sieve_trunc (a := a) (N := N) (R_I := R_I) hL1 hZ10 hZ_log).2.2.2.2.2.2.2
  have hsing_ratio : singularSeries (a * N) = singularSeries N * (sieveFactorZ Z (a * N) / sieveFactorZ Z N) := by
    have ha_odd : ¬ 2 ∣ a := fun h2a =>
      Nat.prime_two.ne_one (Nat.dvd_one.mp (hprops.2.1.gcd_eq_one ▸ Nat.dvd_gcd h2a (even_iff_two_dvd.mp hNeven)))
    have ha_leZ : ∀ p : ℕ, Nat.Prime p → p ∣ a → (p : ℝ) ≤ Z := fun p hp hpa =>
      (hprops.2.2.2.2.2 p hp hpa).2.trans (le_of_lt hZ_gt_a)
    have hN_ne : N ≠ 0 := by intro h0; subst h0; simp at hN4x; linarith
    exact (singularSeries_mul_sieveFactorZ_ratio (by omega) hN_ne ha_odd hprops.2.1 ha_leZ).symm
  have hU_le_U2 : (U : ℝ) ≤ ((U ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) U
  have hM_err1 : |typeIS0 N U Z * sieveFactorZ Z (a * N) *
      ((a : ℝ)⁻¹ * ∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹)| ≤
      4 * C_46 * (x / (a : ℝ)) * L ^ (-A_I) := by
    rw [abs_mul, abs_mul]
    have hpow : L ^ (-(A_I + 6)) * L ≤ L ^ (-A_I) := by
      conv_lhs => arg 2; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [])
    have hC46_nn' : 0 ≤ C_46 * L ^ (-(A_I + 6)) := mul_nonneg hC46_nn (Real.rpow_nonneg (le_of_lt hL_pos) _)
    calc _ ≤ (C_46 * L ^ (-(A_I + 6))) * 1 * (4 * L * (x / (a : ℝ))) :=
          mul_le_mul (mul_le_mul hS0_bd hsieve_le1 (abs_nonneg _) hC46_nn') hI1_bd (abs_nonneg _) (by linarith only [hC46_nn'])
      _ = 4 * C_46 * (x / (a : ℝ)) * (L ^ (-(A_I + 6)) * L) := by ring
      _ ≤ 4 * C_46 * (x / (a : ℝ)) * L ^ (-A_I) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg (by norm_num) hC46_nn) (div_nonneg (by linarith only [hx4]) (le_of_lt ha_pos)))
  have hM_err2 : |(typeIS1 N U Z + singularSeries N / sieveFactorZ Z N) * sieveFactorZ Z (a * N) *
      ((a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹)| ≤
      2 * C_46 * (x / (a : ℝ)) * L ^ (-A_I) := by
    rw [abs_mul, abs_mul]
    have hpow : L ^ (-(A_I + 6)) ≤ L ^ (-A_I) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [])
    have hC46_nn' : 0 ≤ C_46 * L ^ (-(A_I + 6)) := mul_nonneg hC46_nn (Real.rpow_nonneg (le_of_lt hL_pos) _)
    calc _ ≤ (C_46 * L ^ (-(A_I + 6))) * 1 * (2 * (x / (a : ℝ))) :=
          mul_le_mul (mul_le_mul hS1_bd hsieve_le1 (abs_nonneg _) hC46_nn') hI0_bd (abs_nonneg _) (by linarith only [hC46_nn'])
      _ = 2 * C_46 * (x / (a : ℝ)) * L ^ (-(A_I + 6)) := by ring
      _ ≤ 2 * C_46 * (x / (a : ℝ)) * L ^ (-A_I) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg (by norm_num) hC46_nn) (div_nonneg (by linarith only [hx4]) (le_of_lt ha_pos)))
  have hM_err3 : |(∑ q ∈ (Finset.Icc 1 (U ^ 2)).filter (fun q => IsZRough Z q ∧ Nat.Coprime q N),
        typeIRho2 U Z q / (q.totient : ℝ)) * sieveFactorZ Z (a * N) *
      ((a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹)| ≤
      (8 * C_46 + 48) * (x / (a : ℝ)) * L ^ (-A_I) := by
    rw [abs_mul, abs_mul]
    have hpow : L ^ (-(A_I + 4)) ≤ L ^ (-A_I) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [])
    have hC_nn' : 0 ≤ (4 * C_46 + 24) * L ^ (-(A_I + 4)) := mul_nonneg (by linarith only [hC46_nn]) (Real.rpow_nonneg (le_of_lt hL_pos) _)
    calc _ ≤ ((4 * C_46 + 24) * L ^ (-(A_I + 4))) * 1 * (2 * (x / (a : ℝ))) :=
          mul_le_mul (mul_le_mul hrho_phi_bd hsieve_le1 (abs_nonneg _) hC_nn') hI0_bd (abs_nonneg _) (by linarith only [hC_nn'])
      _ = (8 * C_46 + 48) * (x / (a : ℝ)) * L ^ (-(A_I + 4)) := by ring
      _ ≤ (8 * C_46 + 48) * (x / (a : ℝ)) * L ^ (-A_I) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (by linarith only [hC46_nn]) (div_nonneg (by linarith only [hx4]) (le_of_lt ha_pos)))
  have hErr_comb := typeI_per_a_err_comb hCBV_nn hL1 hx4 hZ10 ha_pos hU_le_U2 h4_inv
  have hS0_def : (∑ q ∈ (Finset.Icc 1 U).filter (fun q => IsZRough Z q ∧ Nat.Coprime q N),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ)) = typeIS0 N U Z := rfl
  have hS1_def : (∑ q ∈ (Finset.Icc 1 U).filter (fun q => IsZRough Z q ∧ Nat.Coprime q N),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) * Real.log (q : ℝ) / (q.totient : ℝ)) = typeIS1 N U Z := rfl
  rw [hS0_def] at hEval1; rw [hS1_def] at hEval2
  have htri6 : ∀ (s1 s2 s3 m1 m2 m3 c0 : ℝ),
      |((s1 - s2) - s3) - c0| ≤ |s1 - m1| + |s2 - m2| + |s3 - m3| + |m1| + |m2 + c0| + |m3| := by
    intro s1 s2 s3 m1 m2 m3 c0
    have heq : ((s1 - s2) - s3) - c0 = (s1 - m1) - (s2 - m2) - (s3 - m3) + m1 - (m2 + c0) - m3 := by ring
    rw [heq]
    have h1 := abs_sub ((s1 - m1) - (s2 - m2) - (s3 - m3) + m1 - (m2 + c0)) m3
    have h2 := abs_sub ((s1 - m1) - (s2 - m2) - (s3 - m3) + m1) (m2 + c0)
    have h3 := abs_add_le ((s1 - m1) - (s2 - m2) - (s3 - m3)) m1
    have h4 := abs_sub ((s1 - m1) - (s2 - m2)) (s3 - m3)
    have h5 := abs_sub (s1 - m1) (s2 - m2)
    linarith only [h1, h2, h3, h4, h5]
  have hsing_eq : typeIS1 N U Z * sieveFactorZ Z (a * N) *
        ((a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹) +
      (singularSeries (a * N) / (a : ℝ)) * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹ =
      (typeIS1 N U Z + singularSeries N / sieveFactorZ Z N) * sieveFactorZ Z (a * N) *
        ((a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹) := by
    rw [hsing_ratio]; ring
  have hpos_xL : 0 ≤ (x / (a : ℝ)) * L ^ (-A_I) := mul_nonneg (div_nonneg (by linarith only [hx4]) (le_of_lt ha_pos)) (Real.rpow_nonneg (le_of_lt hL_pos) _)
  have hC_Slack : (510 * Real.exp 52 + 40 * 2 ^ (A_I + 4) * C_BV + 14 * C_46 + 48) ≤
      600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10) := by
    have he52 : 0 ≤ Real.exp 52 := le_of_lt (Real.exp_pos 52)
    have h2BV : 0 ≤ (2 : ℝ) ^ (A_I + 4) * C_BV := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hCBV_nn
    linarith only [he52, h2BV, hC46_nn]
  have hfinal_mul := mul_le_mul_of_nonneg_right hC_Slack hpos_xL
  have hring_c : (510 * Real.exp 52 + 40 * 2 ^ (A_I + 4) * C_BV) * (x / (a : ℝ)) * L ^ (-A_I) +
      4 * C_46 * (x / (a : ℝ)) * L ^ (-A_I) + 2 * C_46 * (x / (a : ℝ)) * L ^ (-A_I) +
      (8 * C_46 + 48) * (x / (a : ℝ)) * L ^ (-A_I) =
      (510 * Real.exp 52 + 40 * 2 ^ (A_I + 4) * C_BV + 14 * C_46 + 48) * ((x / (a : ℝ)) * L ^ (-A_I)) := by ring
  have hring_rhs : 600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10) * ((x / (a : ℝ)) * L ^ (-A_I)) =
      600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10) * (x / (a : ℝ)) * L ^ (-A_I) := by ring
  refine (htri6 _ _ _
    (typeIS0 N U Z * sieveFactorZ Z (a * N) * ((a : ℝ)⁻¹ * ∫ u in x..y, Real.log u * (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹))
    (typeIS1 N U Z * sieveFactorZ Z (a * N) * ((a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹))
    ((∑ q ∈ (Finset.Icc 1 (U ^ 2)).filter (fun q => IsZRough Z q ∧ Nat.Coprime q N), typeIRho2 U Z q / (q.totient : ℝ)) *
      sieveFactorZ Z (a * N) * ((a : ℝ)⁻¹ * ∫ u in x..y, (Real.log (((N : ℝ) - u) / (a : ℝ)))⁻¹)) _).trans ?_
  rw [hsing_eq]
  linarith only [hEval1, hEval2, hEval3, hM_err1, hM_err2, hM_err3, hErr_comb, hfinal_mul, hring_c, hring_rhs]

/-- Final assembly of `omega27_typeI_estimate` summing `typeI_per_a_combine` over `a ∈ omega27MarkSet N L`,
with `x y L Z C_I` and `N U R_I` passed as parameters to prevent `whnf` from unfolding `L₀`/`N₀`. -/
private lemma typeI_final_sum_bound {A_I B_BV C_BV C_46 x y L Z C_I : ℝ} {N U R_I : ℕ}
    (hAI : 0 < A_I) (hBBV_pos : 0 < B_BV) (hCBV_nn : 0 ≤ C_BV) (hC46_nn : 0 ≤ C_46)
    (hBV_at : ∀ (H Q : ℝ), 2 ≤ H → 1 ≤ Q → Q ≤ H ^ ((1 : ℝ) / 2) / (Real.log H) ^ B_BV →
      ∀ (c : ℕ → ℕ) (z : ℕ → ℝ),
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), Nat.Coprime (c m) m) →
        (∀ m ∈ Finset.Icc 1 (Nat.floor Q), 2 ≤ z m ∧ z m ≤ H) →
        ∑ m ∈ Finset.Icc 1 (Nat.floor Q), |piAP (z m) m (c m) - liApprox (z m) / (m.totient : ℝ)| ≤
          C_BV * H / (Real.log H) ^ (A_I + 4))
    (hNeven : Even N) (hL10000 : 10000 ≤ L) (hx4 : 4 ≤ x) (hxy : x < y) (hy2x : y ≤ 2 * x)
    (hN4x : (N : ℝ) = 4 * x) (hx_eq_exp : Real.exp L = x) (hlogN : Real.log (N : ℝ) ≤ 2 * L)
    (hZ_def : Z = omega27Z L) (hU_def : U = omega27U x)
    (hZ10 : 10 ≤ Z) (hZ_log : Real.log Z ≤ L) (hZ_inv_le : Z⁻¹ ≤ L ^ (-(A_I + 10)))
    (hcard_Z : 16 * L ≤ Z) (hZ_gt_a : Real.exp (2 * L ^ (0.002 : ℝ)) < Z)
    (hU1 : 1 ≤ U) (hlogU : Real.log (U : ℝ) ≤ L) (hlogU2 : Real.log ((U ^ 2 : ℕ) : ℝ) ≤ 2 * L)
    (hU2_le : ((U ^ 2 : ℕ) : ℝ) ≤ x ^ ((2 : ℝ) / 5))
    (hP_disj : Pairwise (fun i₁ i₂ : Fin 26 => Disjoint (omega27Band N L i₁) (omega27Band N L i₂)))
    (hsum_inv_a : (∑ a ∈ omega27MarkSet N L, (a : ℝ)⁻¹) ≤ 1)
    (hAN_card : ((omega27MarkSet N L).card : ℝ) ≤ Real.exp (52 * L ^ (0.002 : ℝ)))
    (h4_inv : ((4 : ℝ) ^ (R_I + 1))⁻¹ ≤ L ^ (-(A_I + 12)))
    (hZ_pow_le : Z ^ (R_I + 1) ≤ Real.exp (L / 100))
    (hexp_a_le : Real.exp (52 * L ^ (0.002 : ℝ)) ≤ Real.exp (L / 100))
    (hexp_neg40 : Real.exp (-(L / 40)) ≤ L ^ (-max B_BV (A_I + 10)))
    (hL_BBV_le : L ^ B_BV ≤ Real.exp (L / 40))
    (hS0_bd : |typeIS0 N U Z| ≤ C_46 * L ^ (-(A_I + 6)))
    (hS1_bd : |typeIS1 N U Z + singularSeries N / sieveFactorZ Z N| ≤ C_46 * L ^ (-(A_I + 6)))
    (hCI_ge : 600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10) + 200 ≤ C_I) :
    |(omega27T1 N x y L - omega27T2 N x y L) - omega27MN N x y L| ≤ C_I * x * L ^ (-A_I) := by
  have hL_pos : 0 < L := by linarith only [hL10000]
  have hL1 : 1 ≤ L := by linarith only [hL10000]
  have hpart1 : (∑ a ∈ omega27MarkSet N L, (600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10)) * (x / (a : ℝ)) * L ^ (-A_I)) ≤
      (600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10)) * x * L ^ (-A_I) := by
    have hrew : (∑ a ∈ omega27MarkSet N L, (600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10)) * (x / (a : ℝ)) * L ^ (-A_I)) =
        ((600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10)) * x * L ^ (-A_I)) * ∑ a ∈ omega27MarkSet N L, (a : ℝ)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => by ring)
    rw [hrew]
    calc _ ≤ ((600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10)) * x * L ^ (-A_I)) * 1 :=
          mul_le_mul_of_nonneg_left hsum_inv_a (by positivity)
      _ = _ := mul_one _
  have hpart2 : ((omega27MarkSet N L).card : ℝ) * (6 * L * ((U ^ 2 : ℕ) : ℝ) * Z ^ (R_I + 1)) +
      ((omega27MarkSet N L).card : ℝ) * (120 * L ^ 2) ≤ 200 * x * L ^ (-A_I) := by
    have hexp_bd : Real.exp (-(L / 40)) ≤ L ^ (-(A_I + 10)) :=
      hexp_neg40.trans (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_right _ _)))
    have hL2_inv : L ^ 2 * Real.exp (-(L / 40)) ≤ L ^ (-A_I) := by
      have h1 : L ^ 2 * L ^ (-(A_I + 10)) ≤ L ^ (-A_I) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith only [])
      exact (mul_le_mul_of_nonneg_left hexp_bd (sq_nonneg L)).trans h1
    have hU2_exp : ((U ^ 2 : ℕ) : ℝ) ≤ Real.exp (40 * L / 100) := by
      calc ((U ^ 2 : ℕ) : ℝ) ≤ x ^ ((2 : ℝ) / 5) := hU2_le
        _ = Real.exp (40 * L / 100) := by rw [← hx_eq_exp, ← Real.exp_mul]; congr 1; ring
    have hprod_le : ((omega27MarkSet N L).card : ℝ) * ((U ^ 2 : ℕ) : ℝ) * Z ^ (R_I + 1) ≤ x * Real.exp (-(L / 40)) := by
      calc ((omega27MarkSet N L).card : ℝ) * ((U ^ 2 : ℕ) : ℝ) * Z ^ (R_I + 1)
          ≤ Real.exp (L / 100) * Real.exp (40 * L / 100) * Real.exp (L / 100) :=
            mul_le_mul (mul_le_mul (hAN_card.trans hexp_a_le) hU2_exp (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
              hZ_pow_le (pow_nonneg (by linarith only [hZ10]) _) (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
        _ = Real.exp (42 * L / 100) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (L - L / 40) := Real.exp_le_exp.mpr (by linarith only [hL10000])
        _ = x * Real.exp (-(L / 40)) := by rw [sub_eq_add_neg, Real.exp_add, hx_eq_exp]
    have hcard_le : ((omega27MarkSet N L).card : ℝ) ≤ x * Real.exp (-(L / 40)) := by
      calc ((omega27MarkSet N L).card : ℝ) ≤ Real.exp (L / 100) := hAN_card.trans hexp_a_le
        _ ≤ Real.exp (L - L / 40) := Real.exp_le_exp.mpr (by linarith only [hL10000])
        _ = x * Real.exp (-(L / 40)) := by rw [sub_eq_add_neg, Real.exp_add, hx_eq_exp]
    have hL12 : L ≤ L ^ 2 := by nlinarith only [hL1]
    have ht1 : ((omega27MarkSet N L).card : ℝ) * (6 * L * ((U ^ 2 : ℕ) : ℝ) * Z ^ (R_I + 1)) ≤ 6 * x * L ^ (-A_I) := by
      calc _ = 6 * L * (((omega27MarkSet N L).card : ℝ) * ((U ^ 2 : ℕ) : ℝ) * Z ^ (R_I + 1)) := by ring
        _ ≤ 6 * L ^ 2 * (x * Real.exp (-(L / 40))) :=
            mul_le_mul (by linarith only [hL12]) hprod_le
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (by linarith only [hZ10]) _))
              (mul_nonneg (by norm_num) (sq_nonneg L))
        _ = 6 * x * (L ^ 2 * Real.exp (-(L / 40))) := by ring
        _ ≤ 6 * x * L ^ (-A_I) := mul_le_mul_of_nonneg_left hL2_inv (by linarith only [hx4])
    have ht2 : ((omega27MarkSet N L).card : ℝ) * (120 * L ^ 2) ≤ 120 * x * L ^ (-A_I) := by
      calc _ ≤ (x * Real.exp (-(L / 40))) * (120 * L ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by norm_num) (sq_nonneg L))
        _ = 120 * x * (L ^ 2 * Real.exp (-(L / 40))) := by ring
        _ ≤ 120 * x * L ^ (-A_I) := mul_le_mul_of_nonneg_left hL2_inv (by linarith only [hx4])
    have hnn : 0 ≤ x * L ^ (-A_I) := mul_nonneg (by linarith only [hx4]) (Real.rpow_nonneg (le_of_lt hL_pos) _)
    linarith only [ht1, ht2, hnn]
  have hT1_swap := omega27T1_swap_markSet N x y L
  have hT2_swap := omega27T2_swap_markSet N x y L
  obtain ⟨hrho_bd, hAV_nn, hAV_le⟩ := typeIRho2_abs_and_AV (N := N) hL1 hZ10 hU1 hlogU hcard_Z
  have hoverlap_bd := typeIRho2_overlap_bound (N := N) hL1 hZ10 hU1 hlogU hcard_Z
  have hrho_phi_bd : |∑ q ∈ (Finset.Icc 1 (U ^ 2)).filter (fun q => IsZRough Z q ∧ Nat.Coprime q N),
        typeIRho2 U Z q / (q.totient : ℝ)| ≤ (4 * C_46 + 24) * L ^ (-(A_I + 4)) := by
    have htri := abs_sub_le
      (∑ q ∈ (Finset.Icc 1 (U ^ 2)).filter (fun q => IsZRough Z q ∧ Nat.Coprime q N), typeIRho2 U Z q / (q.totient : ℝ))
      (typeIS0 N U Z * ∑ l ∈ (Finset.Icc 1 U).filter (fun l => IsZRough Z l ∧ Nat.Coprime l N),
        ArithmeticFunction.vonMangoldt l / (l.totient : ℝ)) 0
    rw [sub_zero, sub_zero] at htri
    have h1 : |typeIS0 N U Z * ∑ l ∈ (Finset.Icc 1 U).filter (fun l => IsZRough Z l ∧ Nat.Coprime l N),
          ArithmeticFunction.vonMangoldt l / (l.totient : ℝ)| ≤ 4 * C_46 * L ^ (-(A_I + 4)) := by
      rw [abs_mul, abs_of_nonneg hAV_nn]
      have hpow : L ^ (-(A_I + 6)) * L ^ 2 = L ^ (-(A_I + 4)) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]; congr 1; push_cast; ring
      have hC46L : 0 ≤ C_46 * L ^ (-(A_I + 6)) := mul_nonneg hC46_nn (Real.rpow_nonneg (le_of_lt hL_pos) _)
      calc |typeIS0 N U Z| * _ ≤ (C_46 * L ^ (-(A_I + 6))) * (4 * L ^ 2) := mul_le_mul hS0_bd hAV_le hAV_nn hC46L
        _ = 4 * C_46 * (L ^ (-(A_I + 6)) * L ^ 2) := by ring
        _ = 4 * C_46 * L ^ (-(A_I + 4)) := by rw [hpow]
    have h2 : 24 * L ^ 3 / Z ≤ 24 * L ^ (-(A_I + 4)) := by
      have hpow : L ^ 3 * L ^ (-(A_I + 10)) ≤ L ^ (-(A_I + 4)) := by
        rw [← Real.rpow_natCast L 3, ← Real.rpow_add hL_pos]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith only [])
      calc 24 * L ^ 3 / Z = 24 * L ^ 3 * Z⁻¹ := div_eq_mul_inv _ _
        _ ≤ 24 * L ^ 3 * L ^ (-(A_I + 10)) := mul_le_mul_of_nonneg_left hZ_inv_le (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hL_pos) 3))
        _ = 24 * (L ^ 3 * L ^ (-(A_I + 10))) := by ring
        _ ≤ 24 * L ^ (-(A_I + 4)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    linarith only [htri, hoverlap_bd, h1, h2]
  have hper_a := fun (a : ℕ) (ha : a ∈ omega27MarkSet N L) => typeI_per_a_combine hAI hBBV_pos hCBV_nn hC46_nn hBV_at hNeven
    hL10000 hx4 hxy hy2x hN4x hx_eq_exp hlogN hZ10 hZ_log hcard_Z hZ_gt_a hU1 hlogU hlogU2 hU2_le
    hP_disj ha h4_inv hZ_pow_le hexp_a_le hL_BBV_le hS0_bd hS1_bd hrho_bd hrho_phi_bd
  dsimp only at hT1_swap hT2_swap
  rw [← hZ_def, ← hU_def] at hT1_swap hT2_swap
  rw [hT1_swap, hT2_swap]
  unfold omega27MN
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hper_a).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hnn : 0 ≤ x * L ^ (-A_I) := mul_nonneg (by linarith only [hx4]) (Real.rpow_nonneg (le_of_lt hL_pos) _)
  have hmul := mul_le_mul_of_nonneg_right hCI_ge hnn
  have hring1 : (600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10) + 200) * (x * L ^ (-A_I)) =
      600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10) * x * L ^ (-A_I) + 200 * x * L ^ (-A_I) := by ring
  have hring2 : C_I * (x * L ^ (-A_I)) = C_I * x * L ^ (-A_I) := by ring
  linarith only [hpart1, hpart2, hmul, hring1, hring2]

/-- **Proposition 6.1(2) (`paper/main.tex` eq. (6.2), Aquila Prop. 4.3):**
From `MobiusPNTBound` and `BombieriVinogradovInput`, for every `A_I > 0` there exist `C_I ≥ 0`
and `N₀ ≥ 8` such that for every even `N ≥ N₀`, with `x = N / 4` and `L = Real.log x`,
uniformly for all `y ∈ (x, 2 * x]`:
`|(omega27T1 N x y L - omega27T2 N x y L) - omega27MN N x y L| ≤ C_I * x * L ^ (-A_I)`. -/
theorem omega27_typeI_estimate
    (hPNT : MobiusPNTBound) (hBV : BombieriVinogradovInput)
    {A_I : ℝ} (hAI : 0 < A_I) :
    ∃ (C_I : ℝ) (N₀ : ℕ), 0 ≤ C_I ∧ 8 ≤ N₀ ∧
      ∀ {N : ℕ}, N₀ ≤ N → Even N →
        ∀ {y : ℝ}, (N : ℝ) / 4 < y → y ≤ 2 * ((N : ℝ) / 4) →
          |(omega27T1 N ((N : ℝ) / 4) y (Real.log ((N : ℝ) / 4)) -
            omega27T2 N ((N : ℝ) / 4) y (Real.log ((N : ℝ) / 4))) -
            omega27MN N ((N : ℝ) / 4) y (Real.log ((N : ℝ) / 4))| ≤
          C_I * ((N : ℝ) / 4) * (Real.log ((N : ℝ) / 4)) ^ (-A_I) := by
  -- Gather all analytic inputs and asymptotic thresholds!
  obtain ⟨C_46, L_46, hC46_nn, _, h46⟩ := aquila_lemma46_S0_S1 hPNT (B := A_I + 6) (by linarith)
  obtain ⟨B_BV, C_BV, hBBV_pos, hCBV_nn, hBV_at⟩ := hBV (A_I + 4) (by linarith)
  obtain ⟨L_band, _, hband⟩ := omega27Band_mertens_threshold 2 (by norm_num)
  obtain ⟨L_Z1, _, hLZ1⟩ := exists_exp_neg_rpow_le_rpow_neg (c := 1) (α := (0.24 : ℝ)) zero_lt_one (by norm_num) (A_I + 10)
  obtain ⟨L_Z2, _, hLZ2⟩ := Goldbach.ReturnMomentHistory.Proposition44Discharged.exists_const_mul_rpow_le_rpow 100 0.002 0.24 (by norm_num) (by norm_num)
  obtain ⟨L_e1, _, hLe1⟩ := Goldbach.ReturnMomentHistory.Proposition44Discharged.exists_const_mul_rpow_le_rpow (20000 * (A_I + 15)) 0.25 1 (by positivity) (by norm_num)
  obtain ⟨L_e2, _, hLe2⟩ := exists_exp_neg_rpow_le_rpow_neg (c := (1 : ℝ) / 40) (α := (1 : ℝ)) (by norm_num) zero_lt_one (max B_BV (A_I + 10))
  obtain ⟨L_log, _, hLlog⟩ := Goldbach.ReturnMomentHistory.Proposition44Discharged.exists_const_mul_rpow_le_rpow 100 0.01 0.24 (by norm_num) (by norm_num)
  let L₀ : ℝ := max (max (max L_46 L_band) (max L_Z1 L_Z2)) (max (max L_e1 L_e2) (max L_log 10000))
  have hL₀_10000 : 10000 ≤ L₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let N₀ : ℕ := max 8 (Nat.ceil (4 * Real.exp L₀))
  let C_I : ℝ := 1000 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10)
  refine ⟨C_I, N₀, by positivity, le_max_left _ _, ?_⟩
  intro N hN hNeven y hxy hy2x
  set x : ℝ := (N : ℝ) / 4
  set L : ℝ := Real.log x
  have hx_ge : Real.exp L₀ ≤ x := by
    have h1 : 4 * Real.exp L₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 8 _).trans hN)
    dsimp only [x]; linarith
  have hL_ge : L₀ ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hx_ge; rwa [Real.log_exp] at this
  have hL10000 : 10000 ≤ L := hL₀_10000.trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hx_eq_exp : Real.exp L = x := Real.exp_log (lt_of_lt_of_le (Real.exp_pos _) hx_ge)
  have hx4 : 4 ≤ x := by
    have h1 : (4 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    linarith
  have hN4x : (N : ℝ) = 4 * x := by dsimp only [x]; ring
  have hlogN : Real.log (N : ℝ) ≤ 2 * L := by
    rw [hN4x, Real.log_mul (by norm_num) (by linarith)]
    have hlog4 : Real.log 4 ≤ 4 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
    linarith
  set Z : ℝ := omega27Z L
  set U : ℕ := omega27U x
  set R_I : ℕ := Nat.ceil ((A_I + 12) * Real.log L) + 10
  have hZ10 : 10 ≤ Z := by
    unfold Z omega27Z
    have hL024 : (4 : ℝ) ≤ L ^ (0.24 : ℝ) := by
      have h1 : (4 : ℝ) ^ (5 : ℕ) ≤ L := by norm_num; linarith
      have hr := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 0.24)
      rw [← Real.rpow_natCast (4 : ℝ) 5, ← Real.rpow_mul (by norm_num)] at hr
      have h41 : (4 : ℝ) ^ (1 : ℝ) ≤ (4 : ℝ) ^ ((5 : ℝ) * 0.24) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h41; exact h41.trans hr
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h10 : (10 : ℝ) ≤ Real.exp 4 := by
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hp4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
      rw [h4]; norm_num at hp4; linarith
    exact h10.trans (Real.exp_le_exp.mpr hL024)
  have hZ_log : Real.log Z ≤ L := by
    unfold Z omega27Z; rw [Real.log_exp]
    calc L ^ (0.24 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  have hZ_inv_le : Z⁻¹ ≤ L ^ (-(A_I + 10)) := by
    unfold Z omega27Z; rw [← Real.exp_neg]
    have h := hLZ1 L (((le_max_left L_Z1 L_Z2).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL_ge))
    rwa [one_mul] at h
  have hcard_Z : 16 * L ≤ Z := by
    have h1 : L ^ (A_I + 10) ≤ Z := by
      rw [Real.rpow_neg (le_of_lt hL_pos)] at hZ_inv_le
      exact (inv_le_inv₀ (by linarith) (Real.rpow_pos_of_pos hL_pos _)).mp hZ_inv_le
    have h2 : L ^ (2 : ℝ) ≤ L ^ (A_I + 10) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
    nlinarith
  have hZ_gt_a : Real.exp (2 * L ^ (0.002 : ℝ)) < Z := by
    unfold Z omega27Z
    have h := hLZ2 L (((le_max_right L_Z1 L_Z2).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL_ge))
    exact Real.exp_lt_exp.mpr (by have := Real.rpow_pos_of_pos hL_pos (0.002 : ℝ); linarith)
  have hU1 : 1 ≤ U := by
    have hx15 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := Real.one_le_rpow (by linarith) (by norm_num)
    exact Nat.le_floor (by exact_mod_cast hx15)
  have hU_le_x15 : (U : ℝ) ≤ x ^ ((1 : ℝ) / 5) := Nat.floor_le (by positivity)
  have hlogU : Real.log (U : ℝ) ≤ L := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr hU1) hU_le_x15
    rw [Real.log_rpow (by linarith), show Real.log x = L from rfl] at h1; linarith
  have hlogU2 : Real.log ((U ^ 2 : ℕ) : ℝ) ≤ 2 * L := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; linarith
  have hU2_le : ((U ^ 2 : ℕ) : ℝ) ≤ x ^ ((2 : ℝ) / 5) := by
    rw [Nat.cast_pow]
    calc (U : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 5)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le_x15 2
      _ = x ^ ((2 : ℝ) / 5) := by rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 5)) 2, ← Real.rpow_mul (by linarith)]; norm_num
  -- Band properties (`hP_disj`, `∑ 1/a ≤ 1`, `#A_N ≤ exp(52 L^0.002)`):
  obtain ⟨hP_disj, _, hband_mass, _⟩ := hband (by omega : 1 ≤ N)
    (((le_max_right L_46 L_band).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL_ge)) hlogN
  have hsum_inv_a : (∑ a ∈ omega27MarkSet N L, (a : ℝ)⁻¹) ≤ 1 := by
    unfold omega27MarkSet
    rw [Finset.sum_image (fun f hf g hg h => prod_omega27Band_injOn hP_disj hf hg h)]
    have hrew : (∑ f ∈ Fintype.piFinset (fun i : Fin 26 => omega27Band N L i), ((∏ i : Fin 26, f i : ℕ) : ℝ)⁻¹) =
        ∏ i : Fin 26, omega27BandMass N L i := by
      unfold omega27BandMass
      rw [Finset.prod_univ_sum (t := fun i : Fin 26 => omega27Band N L i) (f := fun _ p => (p : ℝ)⁻¹)]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      push_cast; rw [← Finset.prod_inv_distrib]
    rw [hrew]
    exact Finset.prod_le_one (fun i _ => by linarith [(hband_mass i).1]) (fun i _ => le_of_lt (hband_mass i).2)
  have hAN_card : ((omega27MarkSet N L).card : ℝ) ≤ Real.exp (52 * L ^ (0.002 : ℝ)) := by
    have hsub : omega27MarkSet N L ⊆ Finset.Icc 1 (Nat.floor (Real.exp (52 * L ^ (0.002 : ℝ)))) := fun a ha => by
      have hp := mem_omega27MarkSet_props hL1 hP_disj ha
      have ha_le : (a : ℝ) ≤ Real.exp (52 * L ^ (0.002 : ℝ)) := hp.2.2.2.2.1.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)) (by norm_num)))
      exact Finset.mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff (le_of_lt (Real.exp_pos _))).mpr ha_le⟩
    have hc : (omega27MarkSet N L).card ≤ Nat.floor (Real.exp (52 * L ^ (0.002 : ℝ))) :=
      (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (le_of_lt (Real.exp_pos _)))
  -- Quantitative bounds on `4^(-(R_I+1))` and `Z^(R_I+1)`!
  have h4_inv : ((4 : ℝ) ^ (R_I + 1))⁻¹ ≤ L ^ (-(A_I + 12)) := by
    have hRI_ge : (A_I + 12) * Real.log L ≤ ((R_I + 1 : ℕ) : ℝ) := by
      dsimp only [R_I]; push_cast; linarith [Nat.le_ceil ((A_I + 12) * Real.log L)]
    have he4 : Real.exp 1 ≤ 4 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
    have h1 : Real.exp ((A_I + 12) * Real.log L) ≤ (4 : ℝ) ^ (R_I + 1) := by
      calc Real.exp ((A_I + 12) * Real.log L)
          ≤ Real.exp ((R_I + 1 : ℕ) : ℝ) := Real.exp_le_exp.mpr hRI_ge
        _ = (Real.exp 1) ^ (R_I + 1) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ (4 : ℝ) ^ (R_I + 1) := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he4 _
    have hlhs : Real.exp ((A_I + 12) * Real.log L) = L ^ (A_I + 12) := by
      rw [Real.rpow_def_of_pos hL_pos, mul_comm]
    rw [hlhs] at h1
    rw [Real.rpow_neg (le_of_lt hL_pos)]
    exact (inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos hL_pos _)).mpr h1
  have hZ_pow_le : Z ^ (R_I + 1) ≤ Real.exp (L / 100) := by
    unfold Z omega27Z; rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hlogL_le : Real.log L ≤ 100 * L ^ (0.01 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (0.01 : ℝ))
      rw [Real.log_rpow hL_pos] at h1; linarith
    have hRI_le : ((R_I + 1 : ℕ) : ℝ) ≤ (A_I + 12) * Real.log L + 12 := by
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
      dsimp only [R_I]; push_cast; linarith [Nat.ceil_lt_add_one (mul_nonneg (by linarith : 0 ≤ A_I + 12) hlogL_nn)]
    have hRI_rpow : ((R_I + 1 : ℕ) : ℝ) ≤ 200 * (A_I + 15) * L ^ (0.01 : ℝ) := by
      have hL001 : (1 : ℝ) ≤ L ^ (0.01 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      nlinarith
    have hmul : ((R_I + 1 : ℕ) : ℝ) * L ^ (0.24 : ℝ) ≤ 200 * (A_I + 15) * L ^ (0.25 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hRI_rpow (Real.rpow_nonneg (le_of_lt hL_pos) (0.24 : ℝ))
      have h2 : L ^ (0.01 : ℝ) * L ^ (0.24 : ℝ) = L ^ (0.25 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
      rw [mul_assoc, h2] at h1; exact h1
    have h3 := hLe1 L (((le_max_left L_e1 L_e2).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL_ge))
    rw [Real.rpow_one] at h3; linarith
  have hexp_a_le : Real.exp (52 * L ^ (0.002 : ℝ)) ≤ Real.exp (L / 100) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := hLZ2 L (((le_max_right L_Z1 L_Z2).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hL_ge))
    have h2 := hLe1 L (((le_max_left L_e1 L_e2).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL_ge))
    rw [Real.rpow_one] at h2
    have h3 : L ^ (0.24 : ℝ) ≤ L ^ (0.25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h4 : (0 : ℝ) ≤ L ^ (0.002 : ℝ) := Real.rpow_nonneg (le_of_lt hL_pos) _
    nlinarith
  have hexp_neg40 : Real.exp (-(L / 40)) ≤ L ^ (-max B_BV (A_I + 10)) := by
    have h := hLe2 L (((le_max_right L_e1 L_e2).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL_ge))
    rw [Real.rpow_one] at h
    convert h using 2; ring
  have hL_BBV_le : L ^ B_BV ≤ Real.exp (L / 40) := by
    have h1 : Real.exp (-(L / 40)) ≤ L ^ (-B_BV) := hexp_neg40.trans
      (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_left _ _)))
    rw [Real.exp_neg, Real.rpow_neg (le_of_lt hL_pos)] at h1
    exact (inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos hL_pos _)).mp h1
  obtain ⟨hS0_bd, hS1_bd⟩ := h46 (by omega : 2 ≤ N) hNeven
    (((le_max_left L_46 L_band).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hL_ge))
    (le_of_eq hx_eq_exp) (by linarith) hlogN
  have hCI_ge : 600 * (Real.exp 52 + 2 ^ (A_I + 4) * C_BV + C_46 + 10) + 200 ≤ C_I := by
    dsimp only [C_I]
    have : 0 ≤ Real.exp 52 := by positivity
    have : 0 ≤ 2 ^ (A_I + 4) * C_BV := by positivity
    linarith
  exact typeI_final_sum_bound hAI hBBV_pos hCBV_nn hC46_nn hBV_at hNeven hL10000 hx4 hxy hy2x
    hN4x hx_eq_exp hlogN rfl rfl hZ10 hZ_log hZ_inv_le hcard_Z hZ_gt_a hU1 hlogU hlogU2 hU2_le
    hP_disj hsum_inv_a hAN_card h4_inv hZ_pow_le hexp_a_le hexp_neg40 hL_BBV_le hS0_bd hS1_bd hCI_ge

end TypeIProgressionAndEstimate

end

end ConcreteOmega27TypeI

#print axioms ConcreteOmega27TypeI.omega27GN_zero_or_one_and_cardFactors
#print axioms ConcreteOmega27TypeI.omega27_sifted_vaughan
#print axioms ConcreteOmega27TypeI.bonferroni_rough_sieve
#print axioms ConcreteOmega27TypeI.mertens_inv_prime_le
#print axioms ConcreteOmega27TypeI.aquila_lemma46_S0_S1
#print axioms ConcreteOmega27TypeI.omega27_typeI_estimate
