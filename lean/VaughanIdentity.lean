import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring

/-! The pointwise convolution identity used in Proposition 6.1.
Take the sieve modulus to be the product of the primes up to the roughness cutoff. -/

namespace Goldbach.SiftedVaughan

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Keep the coefficients through the inclusive cutoff. -/
def upTo (D : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ D then f n else 0, by simp⟩

/-- Restrict an arithmetic function to integers coprime to the sieve modulus. -/
def sift (P : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime P then f n else 0, by simp⟩

private theorem sift_apply (P : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    sift P f n = if n.Coprime P then f n else 0 := rfl

private theorem sift_mul (P : ℕ) (f g : ArithmeticFunction ℝ) :
    sift P (f * g) = sift P f * sift P g := by
  ext n
  change (if n.Coprime P then (f * g) n else 0) = _
  trans ∑ ab ∈ n.divisorsAntidiagonal, if n.Coprime P then f ab.1 * g ab.2 else 0
  · by_cases h : n.Coprime P <;> simp [h, mul_apply]
  rw [mul_apply]
  apply Finset.sum_congr rfl
  intro ab hab
  rw [← (Nat.mem_divisorsAntidiagonal.mp hab).1]
  simp only [sift_apply]
  by_cases ha : ab.1.Coprime P
  · rw [if_pos ha]
    by_cases hb : ab.2.Coprime P
    · rw [if_pos hb, if_pos (Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩)]
    · rw [if_neg hb, if_neg (fun h => hb (Nat.coprime_mul_iff_left.mp h).2), mul_zero]
  · rw [if_neg ha, if_neg (fun h => ha (Nat.coprime_mul_iff_left.mp h).1), zero_mul]

private theorem vaughan (U V : ℕ) :
    upTo U μ * log - upTo U μ * ζ * upTo V Λ +
        ((μ : ArithmeticFunction ℝ) - upTo U μ) * ζ * (Λ - upTo V Λ) =
      Λ - upTo V Λ := by
  rw [← zeta_mul_vonMangoldt]
  calc
    _ = ((μ : ArithmeticFunction ℝ) * ζ) * (Λ - upTo V Λ) := by ring
    _ = _ := by rw [coe_moebius_mul_coe_zeta, one_mul]

/-- For every row above the von Mangoldt cutoff, the three sifted terms have signs +, −, +. -/
theorem sifted_vaughan_above (P U V n : ℕ) (hn : V < n) :
    ((sift P (upTo U μ) * sift P log) n -
      (sift P (upTo U μ) * sift P ζ * sift P (upTo V Λ)) n +
      (sift P ((μ : ArithmeticFunction ℝ) - upTo U μ) * sift P ζ *
        sift P (Λ - upTo V Λ)) n) = sift P Λ n := by
  simp only [← sift_mul]
  by_cases h : n.Coprime P
  · have hrow := DFunLike.congr_fun (vaughan U V) n
    change (upTo U μ * log) n - (upTo U μ * ζ * upTo V Λ) n +
        (((μ : ArithmeticFunction ℝ) - upTo U μ) * ζ * (Λ - upTo V Λ)) n =
      Λ n - upTo V Λ n at hrow
    have hV : upTo V Λ n = 0 := if_neg (not_le.mpr hn)
    simpa only [sift_apply, if_pos h, hV, sub_zero] using hrow
  · simp [sift_apply, h]

#print axioms sifted_vaughan_above

end Goldbach.SiftedVaughan
