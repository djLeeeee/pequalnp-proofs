import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_149

lemma digits_two_mul_sum (a : ℕ) :
    (Nat.digits 2 (2 * a)).sum = (Nat.digits 2 a).sum := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Nat.digits_eq_cons_digits_div (by norm_num) (by omega : (2 * a) ≠ 0)]
    have hdiv : 2 * a / 2 = a := by omega
    have hmod : 2 * a % 2 = 0 := by omega
    rw [hdiv, hmod]
    simp

lemma digits_mul_pow_two_sum (a j : ℕ) :
    (Nat.digits 2 (a * 2 ^ j)).sum = (Nat.digits 2 a).sum := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [show a * 2 ^ (j + 1) = 2 * (a * 2 ^ j) by ring]
      rw [digits_two_mul_sum, ih]

lemma digits_two_add_le (a b : ℕ) :
    (Nat.digits 2 (a + b)).sum ≤
      (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  suffices h : ∀ N, ∀ a b : ℕ, a + b = N →
      (Nat.digits 2 (a + b)).sum ≤
        (Nat.digits 2 a).sum + (Nat.digits 2 b).sum by
    exact h (a + b) a b rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · simp
    · simp
    · simp
    · have hA : a + 1 ≠ 0 := by omega
      have hB : b + 1 ≠ 0 := by omega
      have hAB : (a + 1) + (b + 1) ≠ 0 := by omega
      rw [Nat.digits_eq_cons_digits_div (by norm_num) hAB]
      rw [Nat.digits_eq_cons_digits_div (by norm_num) hA]
      rw [Nat.digits_eq_cons_digits_div (by norm_num) hB]
      simp only [List.sum_cons]
      let c := ((a + 1) % 2 + (b + 1) % 2) / 2
      have hc : c ≤ 1 := by omega
      have hdiv : ((a + 1) + (b + 1)) / 2 = (a + 1) / 2 + (b + 1) / 2 + c := by
        omega
      have hmod : ((a + 1) + (b + 1)) % 2 = ((a + 1) % 2 + (b + 1) % 2) % 2 := by
        omega
      have hlt1 : (a + 1) / 2 + (b + 1) / 2 + c < N := by omega
      have hlt2 : (b + 1) / 2 + c < N := by omega
      have ih1 := ih ((a + 1) / 2 + (b + 1) / 2 + c) hlt1
        ((a + 1) / 2) ((b + 1) / 2 + c) (by ring)
      have ih2 := ih ((b + 1) / 2 + c) hlt2 ((b + 1) / 2) c rfl
      have hc' : (Nat.digits 2 c).sum ≤ c := Nat.digit_sum_le 2 c
      have hbits : ((a + 1) % 2 + (b + 1) % 2) % 2 + c ≤
          (a + 1) % 2 + (b + 1) % 2 := by
        omega
      rw [hdiv, hmod]
      rw [show (a + 1) / 2 + (b + 1) / 2 + c =
          (a + 1) / 2 + ((b + 1) / 2 + c) by ring]
      omega

lemma digits_sum_le {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    (Nat.digits 2 (∑ i ∈ s, f i)).sum ≤
      ∑ i ∈ s, (Nat.digits 2 (f i)).sum := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      calc
        (Nat.digits 2 (f a + ∑ i ∈ s, f i)).sum
            ≤ (Nat.digits 2 (f a)).sum +
                (Nat.digits 2 (∑ i ∈ s, f i)).sum := digits_two_add_le _ _
        _ ≤ (Nat.digits 2 (f a)).sum + ∑ i ∈ s, (Nat.digits 2 (f i)).sum := by
          gcongr

end PEqualNP.Outside.L_gct_149

open PEqualNP.Outside.L_gct_149 in
theorem PEqualNP.Outside.L_gct_149 : (∀ (n : ℕ) (α : Fin n → ℕ), (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧ 2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n) := by
  intro n α
  constructor
  · calc
      (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum
          ≤ ∑ j, (Nat.digits 2 (α j * 2 ^ (j : ℕ))).sum :=
            digits_sum_le Finset.univ (fun j => α j * 2 ^ (j : ℕ))
      _ = ∑ j, (Nat.digits 2 (α j)).sum := by
            apply Finset.sum_congr rfl
            intro j _
            exact digits_mul_pow_two_sum (α j) (j : ℕ)
      _ ≤ ∑ j, α j := by
            apply Finset.sum_le_sum
            intro j _
            exact Nat.digit_sum_le 2 (α j)
  · calc
      2 * ∑ j, α j * 2 ^ (j : ℕ)
          = ∑ j, α j * (2 * 2 ^ (j : ℕ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ ≤ ∑ j, α j * 2 ^ n := by
            apply Finset.sum_le_sum
            intro j _
            apply Nat.mul_le_mul_left
            have h : 2 * 2 ^ (j : ℕ) = 2 ^ ((j : ℕ) + 1) := by
              rw [pow_succ]
              ring
            rw [h]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (∑ j, α j) * 2 ^ n := by rw [Finset.sum_mul]
