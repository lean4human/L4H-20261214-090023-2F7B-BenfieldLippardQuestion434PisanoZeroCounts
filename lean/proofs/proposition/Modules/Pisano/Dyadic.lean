import Mathlib

namespace PisanoDyadic

open Matrix

def companionInt (K : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![K, 1; 1, 0]

/-- The matrix multiplying the dyadic factor after each squaring. -/
def liftMatrix (k : ℤ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => companionInt (2 * k)
  | n + 1 => liftMatrix k n + ((2 : ℤ) ^ n * k) • (liftMatrix k n)^2

theorem square_companion (K : ℤ) :
    companionInt K ^ 2 = 1 + K • companionInt K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companionInt, pow_two, add_comm]

theorem matrix_lift (k : ℤ) (n : ℕ) :
    companionInt (2 * k) ^ (2 ^ (n + 1)) = 1 + ((2 : ℤ) ^ n * (2 * k)) • liftMatrix k n := by
  induction n with
  | zero => simpa [liftMatrix] using square_companion (2 * k)
  | succ n ih =>
      rw [pow_succ (2 : ℕ) (n + 1), pow_mul, ih, liftMatrix, pow_succ (2 : ℤ) n]
      simp only [pow_two, add_mul, mul_add, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      rw [show (2 : ℤ) ^ n * 2 * (2 * k) =
        (2 : ℤ) ^ n * (2 * k) + (2 : ℤ) ^ n * (2 * k) by ring]
      rw [show (2 : ℤ) ^ n * (2 * k) * ((2 : ℤ) ^ n * (2 * k)) =
        ((2 : ℤ) ^ n * (2 * k) + (2 : ℤ) ^ n * (2 * k)) * ((2 : ℤ) ^ n * k) by ring]
      rw [add_smul]
      abel

theorem odd_lift_entry (k : ℤ) (n : ℕ) : Odd (liftMatrix k n 1 0) := by
  induction n with
  | zero => simp [liftMatrix, companionInt]
  | succ n ih =>
      simp only [liftMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      apply ih.add_even
      cases n with
      | zero =>
          -- In the first step the square of the companion has an even lower-left entry.
          simp [liftMatrix, companionInt, pow_two]
      | succ n =>
          rw [pow_succ (2 : ℤ) n]
          exact ((even_two.mul_left (2 ^ n)).mul_right k).mul_right _

end PisanoDyadic
