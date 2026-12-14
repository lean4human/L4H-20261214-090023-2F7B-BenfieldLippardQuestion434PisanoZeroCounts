import Target
import D5.S1.Recurrence.Pisano.BenfieldLippardQuestion432

namespace PisanoCore

open D5.S1.Recurrence.Pisano.BenfieldLippardQuestion432
open D5.S1.Recurrence
open private rank_spec rank_lcm kPeriod_first_return kPeriod_lcm kStep_iterate_eq_kFib
  dvd_kFib_iff_rank_dvd rank_dvd_period kPeriod_eq_matrixPeriod intCast_kFib_eq_lucasU
  from D5.S1.Recurrence.Pisano.BenfieldLippardQuestion432

theorem fib_eq (K : ℤ) (n : ℕ) : question434Fib K n = kFib K n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h h' => simp only [question434Fib, kFib, h, h']

theorem rank_eq (K : ℤ) (m : ℕ) (hm : 0 < m) : question434Rank K m = rank K m := by
  obtain ⟨hpos, hzero, hmin⟩ := rank_spec K m hm
  have hmem : rank K m ∈ {n : ℕ | 0 < n ∧ question434Fib K n % (m : ℤ) = 0} :=
    ⟨hpos, by rw [fib_eq]; exact Int.emod_eq_zero_of_dvd hzero⟩
  apply le_antisymm (Nat.sInf_le hmem)
  obtain ⟨hpos', hzero'⟩ := Nat.sInf_mem ⟨_, hmem⟩
  rw [fib_eq] at hzero'
  exact hmin _ hpos' (Int.dvd_of_emod_eq_zero hzero')

theorem period_eq (K : ℤ) (m : ℕ) (hm : 0 < m) :
    question434Period K m = kPeriod K m := by
  let S := {n : ℕ | 0 < n ∧ question434Fib K n % (m : ℤ) = 0 ∧
    question434Fib K (n + 1) % (m : ℤ) = 1 % (m : ℤ)}
  have hsets : S = {n : ℕ | 0 < n ∧ (kStep K m)^[n] (0, 1) = (0, 1)} := by
    ext n
    simp only [S, Set.mem_ofPred_eq, fib_eq, kStep_iterate_eq_kFib, Prod.mk.injEq]
    have hzero := ZMod.intCast_eq_intCast_iff' (kFib K n) 0 m
    have hone := ZMod.intCast_eq_intCast_iff' (kFib K (n + 1)) 1 m
    simpa using (and_congr_right fun _ : 0 < n => (and_congr hzero hone).symm)
  change sInf S = _
  rw [hsets]
  have h := kPeriod_first_return K m hm
  exact le_antisymm (Nat.sInf_le h.1) (h.2 (Nat.sInf_mem ⟨_, h.1⟩))

theorem zeros_range_eq (K : ℤ) (m : ℕ) (hm : 0 < m) (q : ℕ)
    (h : kPeriod K m = rank K m * q) : question434ZeroCount K m = q := by
  classical
  have hr : 0 < rank K m := (rank_spec K m hm).1
  let E : ℕ ↪ ℕ := ⟨fun n => rank K m * n, fun a b hab => Nat.eq_of_mul_eq_mul_left hr hab⟩
  have hf : (Finset.range (rank K m * q)).filter
      (fun n => question434Fib K n % (m : ℤ) = 0) = (Finset.range q).map E := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, E, fib_eq,
      ← Int.dvd_iff_emod_eq_zero, dvd_kFib_iff_rank_dvd]
    constructor
    · rintro ⟨hlt, j, rfl⟩
      exact ⟨j, Nat.lt_of_mul_lt_mul_left hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hj hr, dvd_mul_right _ _⟩
  unfold question434ZeroCount
  rw [period_eq K m hm, h, hf, Finset.card_map, Finset.card_range]

theorem rank_pos (K : ℤ) {m : ℕ} (hm : 0 < m) : 0 < rank K m :=
  (rank_spec K m hm).1

theorem period_pos (K : ℤ) {m : ℕ} (hm : 0 < m) : 0 < kPeriod K m :=
  (kPeriod_first_return K m hm).1.1

theorem fib_zero_iff (K : ℤ) (m n : ℕ) :
    (kFib K n : ZMod m) = 0 ↔ rank K m ∣ n := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_kFib_iff_rank_dvd]

theorem power_one_iff (K : ℤ) (m n : ℕ) :
    LucasEvenDescent.companion (K : ZMod m) (-1) ^ n = 1 ↔ kPeriod K m ∣ n := by
  rw [kPeriod_eq_matrixPeriod]
  exact orderOf_dvd_iff_pow_eq_one.symm

theorem rank_dvd_period_of_pos (K : ℤ) {m : ℕ} (hm : 0 < m) :
    rank K m ∣ kPeriod K m := rank_dvd_period K hm

theorem rank_lcm_eq (K : ℤ) (m n : ℕ) :
    rank K (m.lcm n) = (rank K m).lcm (rank K n) := rank_lcm K m n

theorem period_lcm_eq (K : ℤ) (m n : ℕ) :
    kPeriod K (m.lcm n) = (kPeriod K m).lcm (kPeriod K n) := kPeriod_lcm K m n

theorem power_entry_zero_iff (K : ℤ) (m n : ℕ) :
    ((LucasEvenDescent.companion (K : ZMod m) (-1)) ^ n).val 1 0 = 0 ↔
      rank K m ∣ n := by
  rw [← fib_zero_iff, intCast_kFib_eq_lucasU, LucasEvenDescent.lucasU, zpow_natCast]

theorem period_dvd_double_rank (K : ℤ) (m : ℕ) (hr : Even (rank K m)) :
    kPeriod K m ∣ rank K m * 2 := by
  -- At an even rank the companion power is scalar and its determinant is one.
  let r := rank K m
  let A := LucasEvenDescent.companion (K : ZMod m) (-1)
  let u := LucasEvenDescent.lucasU (K : ZMod m) (-1) ((r : ℤ) + 1)
  have hz : LucasEvenDescent.lucasU (K : ZMod m) (-1) (r : ℤ) = 0 := by
    rw [← intCast_kFib_eq_lucasU, fib_zero_iff]
  have hs := LucasCompanion.companion_power_shape (K : ZMod m) (-1) (r : ℤ)
  change (A ^ (r : ℤ)).val = _ at hs
  rw [zpow_natCast, hz] at hs
  have hdiag : (A ^ r).val = !![u, 0; 0, u] := by
    simpa only [mul_zero, sub_zero] using hs
  have hdet := LucasCompanion.companion_power_det (K : ZMod m) (-1) (r : ℤ)
  change (A ^ (r : ℤ)).val.det = ((-1 : (ZMod m)ˣ) ^ (r : ℤ)).val at hdet
  rw [zpow_natCast, zpow_natCast, hdiag, Units.val_pow_eq_pow_val] at hdet
  have hr' : Even r := hr
  have hsign : (-1 : ZMod m) ^ r = 1 := hr'.neg_one_pow
  have hmul : u * u = 1 := by
    simpa [Matrix.det_fin_two_of, hsign] using hdet
  apply (power_one_iff K m _).mp
  apply Units.ext
  change (A ^ (r * 2)).val = _
  rw [pow_mul, pow_two, Units.val_mul, hdiag]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hmul]

end PisanoCore
