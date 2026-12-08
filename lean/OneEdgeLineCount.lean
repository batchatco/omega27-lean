import Lemma31AndCor32Concrete

/-! Fixed-list application of Corollary 3.2 to the two directions in Proposition 4.5. -/
noncomputable section
open scoped BigOperators
open RootCountAndLineEquidist Lemma31AndCor32Concrete

namespace OneEdgeLineCount

def prescribedLine (D b : ℕ) (h k : ℤ) (p : ℕ) : ℤ × ℤ :=
  if p ∣ D * b then (1, 0) else (h, k)

private lemma squarefree_dvd_int {D : ℕ} {k : ℤ} (hD : Squarefree D)
    (hf : ∀ p ∈ D.primeFactors, (k : ZMod p) = 0) : (D : ℤ) ∣ k := by
  apply Int.natCast_dvd.mpr
  rw [← Nat.prod_primeFactors_of_squarefree hD]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).2 hpq)
  · intro p hp
    exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp (hf p hp))

private lemma first_row_nonzero {H : ℤ} {u v p S : ℕ} (hu : 1 ≤ u) (huv : Nat.Coprime u v)
    (hp : p ∈ S.primeFactors) (hSH : Nat.Coprime S H.natAbs) (hu0 : (u : ZMod p) = 0) :
    (detH_c H hu huv : ZMod p) ≠ 0 := by
  intro hc0
  have hdet := congrArg (fun z : ℤ => (z : ZMod p)) (detHCompletion_spec H hu huv).2.2.2.1
  have h0 : (H : ZMod p) = 0 := by simpa [hu0, hc0] using hdet.symm
  exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (hSH.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)))
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd H p).mp h0))

/-- The two simultaneous row equations for (1,0) and (h,k), with their actual list moduli. -/
def edgeConditions (D a b u : ℕ) (c h k : ℤ) : Prop :=
  (∀ p ∈ (D*a*b).primeFactors, p ∣ D*b → (u : ZMod p) = 0) ∧
  (∀ p ∈ (D*a*b).primeFactors, p ∣ D*a → (u : ZMod p) * (h : ZMod p) +
      (c : ZMod p) * (k : ZMod p) = 0)

theorem edgeConditions_iff {D a b u v : ℕ} {H h k : ℤ} (hu : 1 ≤ u)
    (huv : Nat.Coprime u v) (hsq : Squarefree (D*a*b)) (hSH : Nat.Coprime (D*a*b) H.natAbs) :
    edgeConditions D a b u (detH_c H hu huv) h k ↔
      (D : ℤ) ∣ k ∧ ∀ p ∈ (D*a*b).primeFactors,
        (u : ZMod p) * ((prescribedLine D b h k p).1 : ZMod p) +
          (detH_c H hu huv : ZMod p) * ((prescribedLine D b h k p).2 : ZMod p) = 0 := by
  have hDS : D ∣ D*a*b := (dvd_mul_right D a).trans (dvd_mul_right (D*a) b)
  have hab : Nat.Coprime a b :=
    (Nat.coprime_of_squarefree_mul hsq).coprime_dvd_left (dvd_mul_left a D)
  constructor
  · rintro ⟨hold, hnew⟩
    constructor
    · apply squarefree_dvd_int (hsq.squarefree_of_dvd hDS)
      intro p hpD
      have hpd := Nat.dvd_of_mem_primeFactors hpD
      have hpS := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hpD, hpd.trans hDS, hsq.ne_zero⟩
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hpD⟩
      have hrow := hold p hpS (hpd.trans (dvd_mul_right D b))
      have hzero := hnew p hpS (hpd.trans (dvd_mul_right D a))
      rw [hrow, zero_mul, zero_add] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (first_row_nonzero hu huv hpS hSH hrow)
    · intro p hp
      by_cases hpb : p ∣ D*b
      · simpa [prescribedLine, hpb] using hold p hp hpb
      · have hpa : p ∣ D*a := ((Nat.prime_of_mem_primeFactors hp).dvd_mul.mp
            (Nat.dvd_of_mem_primeFactors hp)).resolve_right
              (fun h => hpb (h.trans (dvd_mul_left b D)))
        simpa [prescribedLine, hpb] using hnew p hp hpa
  · rintro ⟨hDk, hline⟩
    constructor
    · intro p hp hpb
      simpa [prescribedLine, hpb] using hline p hp
    · intro p hp hpa
      by_cases hpb : p ∣ D*b
      · have hpp := Nat.prime_of_mem_primeFactors hp
        have hpD : p ∣ D := by
          by_contra hpd
          have ha := (hpp.dvd_mul.mp hpa).resolve_left hpd
          have hb := (hpp.dvd_mul.mp hpb).resolve_left hpd
          exact (hpp.coprime_iff_not_dvd.mp (hab.coprime_dvd_left ha)) hb
        have hk0 : (k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr
          ((Int.natCast_dvd_natCast.mpr hpD).trans hDk)
        have hu0 : (u : ZMod p) = 0 := by simpa [prescribedLine, hpb] using hline p hp
        simp [hu0, hk0]
      · simpa [prescribedLine, hpb] using hline p hp

/-- Roots in the geometric box satisfying each of the two endpoint conditions. -/
def edgeRoots (U V : ℝ) (H : ℤ) (D a b : ℕ) (h k : ℤ) (I₁ I₂ I₃ : ℝ → Prop) :
    Finset (ℕ × ℕ) := by
  classical
  exact (Finset.Icc 1 (Nat.floor (16*U)) ×ˢ Finset.Icc 1 (Nat.floor (16*V))).filter fun uv =>
    I₁ ((uv.1 : ℝ) / U) ∧ I₂ ((uv.2 : ℝ) / V) ∧
      ∃ (hu : 1 ≤ uv.1) (hc : Nat.Coprime uv.1 uv.2),
        I₃ ((detH_c H hu hc : ℝ) / (uv.1 : ℝ)) ∧ edgeConditions D a b uv.1 (detH_c H hu hc) h k

/-- The count is empty on incompatibility. For compatible directions it is exactly the
root set from Corollary 3.2 with one assigned line for each distinct prime. -/
theorem edgeRoots_eq (U V : ℝ) (H : ℤ) (D a b : ℕ) (h k : ℤ)
    (I₁ I₂ I₃ : ℝ → Prop) [DecidablePred I₁] [DecidablePred I₂] [DecidablePred I₃]
    (hsq : Squarefree (D*a*b)) (hSH : Nat.Coprime (D*a*b) H.natAbs) :
    edgeRoots U V H D a b h k I₁ I₂ I₃ =
      if (D : ℤ) ∣ k then cor32RootSet U V H (D*a*b) (prescribedLine D b h k) I₁ I₂ I₃ else ∅ := by
  classical
  ext uv
  by_cases hDk : (D : ℤ) ∣ k
  · simp only [hDk, if_true, edgeRoots, cor32RootSet, Finset.mem_filter]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun hu => exists_congr fun hc =>
        and_congr_right fun _ => by simp only [edgeConditions_iff hu hc hsq hSH, hDk, true_and]
  · simp only [hDk, if_false, Finset.notMem_empty, iff_false, edgeRoots, Finset.mem_filter]
    rintro ⟨_, _, _, hu, hc, _, hedge⟩
    exact hDk ((edgeConditions_iff hu hc hsq hSH).mp hedge).1

/-- Proposition 4.5 on a single half-open box and one fixed choice of lists and endpoint.
The determinant with (1,0) is k. The implied constant depends only on C_H. -/
theorem oneEdge_box_count (C_H : ℝ) (hCH : 0 < C_H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U V : ℝ} {H h k : ℤ} {D a b : ℕ},
    2 ≤ U → 2 ≤ V → H ≠ 0 → (H.natAbs : ℝ) ≤ C_H * U * V →
    Squarefree (D*a*b) → Nat.Coprime (D*a*b) H.natAbs → Nat.Coprime h.natAbs k.natAbs →
    ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}, 1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 →
      1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 → 0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
      |((edgeRoots U V H D a b h k (· ∈ Set.Ico a₁ b₁)
        (· ∈ Set.Ico a₂ b₂) (· ∈ Set.Ico a₃ b₃)).card : ℝ) -
        (if (D : ℤ) ∣ k then U * V * (b₁-a₁) * (b₂-a₂) * (b₃-a₃) /
          ((Real.pi^2 / 6) * ∏ p ∈ (D*a*b).primeFactors, ((p : ℝ)+1)) else 0)| ≤
        C * U * V * ((D*a*b : ℕ) : ℝ)^4 * (H.natAbs.divisors.card : ℝ) *
          (min U V)^(-(1:ℝ)/32) := by
  classical
  obtain ⟨C, hC, hcount⟩ := cor32_concrete C_H hCH
  refine ⟨C, hC, ?_⟩
  intro U V H h k D a b hU hV hH hsize hsq hSH hprim a₁ b₁ a₂ b₂ a₃ b₃
    hlo1 hab1 hhi1 hlo2 hab2 hhi2 hlo3 hab3 hhi3
  letI : NeZero (D*a*b) := ⟨hsq.ne_zero⟩
  rw [edgeRoots_eq U V H D a b h k _ _ _ hsq hSH]
  by_cases hDk : (D : ℤ) ∣ k
  · simp only [hDk, if_true]
    have hnonzero : ∀ p ∈ (D*a*b).primeFactors,
        ((prescribedLine D b h k p).1 : ZMod p) ≠ 0 ∨ ((prescribedLine D b h k p).2 : ZMod p) ≠ 0 := by
      intro p hp
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      by_cases hold : p ∣ D*b
      · simp [prescribedLine, hold]
      · simp only [prescribedLine, hold, if_false]
        by_cases hh : (h : ZMod p) = 0
        · right
          intro hk
          have hph := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd h p).mp hh)
          have hpk := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk)
          exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
            (hprim.coprime_dvd_left hph)) hpk
        · exact Or.inl hh
    exact hcount hU hV hH hsize hsq hSH hnonzero hlo1 hab1 hhi1 hlo2 hab2 hhi2 hlo3 hab3 hhi3
      (fun _ h₁ h₂ => ⟨h₁.le, h₂⟩) (fun _ ht => ⟨ht.1, ht.2.le⟩)
      (fun _ h₁ h₂ => ⟨h₁.le, h₂⟩) (fun _ ht => ⟨ht.1, ht.2.le⟩)
      (fun _ h₁ h₂ => ⟨h₁.le, h₂⟩) (fun _ ht => ⟨ht.1, ht.2.le⟩)
  · simp only [hDk, if_false, Finset.card_empty, Nat.cast_zero, sub_zero, abs_zero]
    have hW : 0 ≤ min U V := le_min (by linarith) (by linarith)
    positivity
end OneEdgeLineCount

#print axioms OneEdgeLineCount.edgeRoots_eq
#print axioms OneEdgeLineCount.oneEdge_box_count
