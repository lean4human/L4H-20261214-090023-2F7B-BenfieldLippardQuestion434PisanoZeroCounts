import Pisano.Core
import Pisano.Dyadic

namespace PisanoDyadic

open Matrix
open D5.S1.Recurrence
open D5.S1.Recurrence.Pisano.BenfieldLippardQuestion432
open PisanoCore

theorem map_power (m n : ℕ) (K : ℤ) :
    (Int.castRingHom (ZMod m)).mapMatrix (m := Fin 2) (companionInt K ^ n) =
      (LucasEvenDescent.companion (K : ZMod m) (-1) ^ n).val := by
  rw [map_pow, Units.val_pow_eq_pow_val]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companionInt, LucasEvenDescent.companion, RingHom.mapMatrix]

theorem power_eq_one_of_dvd (k : ℤ) (m n : ℕ)
    (h : (m : ℤ) ∣ (2 : ℤ) ^ n * (2 * k)) :
    kPeriod (2 * k) m ∣ 2 ^ (n + 1) := by
  apply (power_one_iff (2 * k) m _).mp
  apply Units.ext
  rw [← map_power, matrix_lift, map_add, map_one, Units.val_one]
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ n * (2 * k)) m).2 h
  suffices (Int.castRingHom (ZMod m)).mapMatrix
      (((2 : ℤ) ^ n * (2 * k)) • liftMatrix k n) = 0 by rw [this, add_zero]
  ext i j
  change (((((2 : ℤ) ^ n * (2 * k)) • liftMatrix k n) i j : ℤ) : ZMod m) = 0
  rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, hz, zero_mul]

theorem rank_dvd_power_iff (k : ℤ) (m n : ℕ) :
    rank (2 * k) m ∣ 2 ^ (n + 1) ↔
      (m : ℤ) ∣ ((2 : ℤ) ^ n * (2 * k)) * liftMatrix k n 1 0 := by
  rw [← power_entry_zero_iff, ← map_power, matrix_lift]
  change ((((1 + ((2 : ℤ) ^ n * (2 * k)) • liftMatrix k n) : Matrix (Fin 2) (Fin 2) ℤ)
      1 0 : ℤ) : ZMod m) = 0 ↔ _
  simp only [Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add,
    Matrix.smul_apply, smul_eq_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem rank_not_dvd_one (K : ℤ) (e : ℕ) (he : 0 < e) :
    ¬rank K (2^e) ∣ 1 := by
  rw [← power_entry_zero_iff, pow_one]
  have hm : 1 < (2 : ℕ)^e := one_lt_pow₀ (by decide) (Nat.ne_of_gt he)
  let _ : Fact (1 < (2 : ℕ)^e) := ⟨hm⟩
  change (1 : ZMod (2^e)) ≠ 0
  exact one_ne_zero

theorem gcd_power (K : ℤ) (e : ℕ) :
    (2 ^ e).gcd K.natAbs = 2 ^ padicValNat 2 ((2 ^ e).gcd K.natAbs) ∧
    padicValNat 2 ((2 ^ e).gcd K.natAbs) ≤ e := by
  obtain ⟨a, ha, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Nat.gcd_dvd_left (2^e) K.natAbs)
  rw [h, padicValNat.prime_pow]
  exact ⟨rfl, ha⟩

theorem gcd_exponent_eq_iff (K : ℤ) (e : ℕ) :
    padicValNat 2 ((2 ^ e).gcd K.natAbs) = e ↔ (2 : ℤ)^e ∣ K := by
  have hg := (gcd_power K e).1
  have hcast : (2 : ℤ)^e = ((2^e : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast, Int.natCast_dvd]
  constructor
  · intro h
    rw [h] at hg
    rw [← hg]
    exact Nat.gcd_dvd_right _ _
  · intro h
    rw [Nat.gcd_eq_left h, padicValNat.prime_pow]

theorem dyadic_rank_period (K : ℤ) (e : ℕ) (he : 0 < e) (hK : Even K) :
    let c := e + 1 - padicValNat 2 ((2^e).gcd K.natAbs)
    rank K (2^e) = 2^c ∧ kPeriod K (2^e) = 2^c := by
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hK
  let a := padicValNat 2 ((2^e).gcd (2*k).natAbs)
  obtain ⟨hg, hae⟩ := gcd_power (2*k) e
  change (2^e).gcd (2*k).natAbs = 2^a at hg
  change a ≤ e at hae
  change rank (2*k) (2^e) = 2^(e+1-a) ∧ kPeriod (2*k) (2^e) = 2^(e+1-a)
  rw [show e + 1 - a = e - a + 1 by omega]
  have hqdiv : (2 : ℤ)^a ∣ 2*k := by
    have h : (2^a : ℕ) ∣ (2*k).natAbs := hg ▸ Nat.gcd_dvd_right (2^e) (2*k).natAbs
    exact_mod_cast Int.natCast_dvd.mpr h
  obtain ⟨q, hq⟩ := hqdiv
  have hp : kPeriod (2*k) (2^e) ∣ 2^(e-a+1) := by
    apply power_eq_one_of_dvd
    push_cast
    rw [hq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hae]
    exact dvd_mul_right _ _
  -- The preceding power has a nonzero lower-left entry modulo the same modulus.
  have hprev : ¬rank (2*k) (2^e) ∣ 2^(e-a) := by
    by_cases ha : a = e
    · rw [ha, Nat.sub_self, pow_zero]
      exact rank_not_dvd_one _ _ he
    let n := e - a - 1
    have hn : e - a = n + 1 := by dsimp [n]; omega
    have heq : e = n + a + 1 := by dsimp [n]; omega
    have ho : Odd q := by
      apply Int.not_even_iff_odd.mp
      intro hqeven
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hqeven
      have hd : (2 : ℤ)^(a+1) ∣ 2*k := by
        rw [hq, ht, pow_succ, ← mul_assoc]
        exact dvd_mul_right _ _
      have hdn : (2 : ℕ)^(a+1) ∣ (2*k).natAbs := Int.natCast_dvd.mp (by exact_mod_cast hd)
      have hbad : (2 : ℕ)^(a+1) ∣ (2 : ℕ)^a := by
        rw [← hg]
        exact Nat.dvd_gcd (pow_dvd_pow _ (by omega)) hdn
      have ha' := (padicValNat_dvd_iff_le (by positivity : (2 : ℕ)^a ≠ 0)).mp hbad
      rw [padicValNat.prime_pow] at ha'
      omega
    rw [hn, rank_dvd_power_iff]
    push_cast
    intro hdiv
    rw [hq, ← mul_assoc, ← pow_add, heq, pow_succ, mul_assoc,
      mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0))] at hdiv
    exact Int.not_even_iff_odd.mpr (Int.odd_mul.mpr ⟨ho, odd_lift_entry k n⟩)
      (even_iff_two_dvd.mpr hdiv)
  have hrp := rank_dvd_period_of_pos (2*k) (by positivity : 0 < (2 : ℕ)^e)
  obtain ⟨j, hj, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hrp.trans hp)
  have hj' : ¬j ≤ e-a := fun h => hprev (hr ▸ pow_dvd_pow 2 h)
  rw [show j = e - a + 1 by omega] at hr
  exact ⟨hr, Nat.dvd_antisymm hp (hr ▸ hrp)⟩

end PisanoDyadic
