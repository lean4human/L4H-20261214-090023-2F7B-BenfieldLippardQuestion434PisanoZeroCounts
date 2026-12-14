-- trureturing-ref: 1b8d355aa837ddd4ff25124f62f42df3ba36dcd9
import Target
import Pisano.DyadicRank

open D5.S1.Recurrence.Pisano.BenfieldLippardQuestion432
open PisanoCore PisanoDyadic

private theorem valuation_lcm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    padicValNat 2 (a.lcm b) = max (padicValNat 2 a) (padicValNat 2 b) := by
  simpa [Nat.factorization_def _ Nat.prime_two] using
    congrArg (fun f : ℕ →₀ ℕ => f 2) (Nat.factorization_lcm ha.ne' hb.ne')

private theorem not_four_dvd_iff {a : ℕ} (ha : 0 < a) :
    ¬4 ∣ a ↔ padicValNat 2 a < 2 := by
  rw [show (4 : ℕ) = 2^2 by decide, padicValNat_dvd_iff_le ha.ne', not_le]

theorem wishpool_solution : wishpool_target_prop := by
  intro K e u hK he hu
  let m := (2 : ℕ)^e * u
  let c := e + 1 - padicValNat 2 ((2^e).gcd K.natAbs)
  have hu0 : 0 < u := hu.pos
  have hm : 0 < m := Nat.mul_pos (by positivity) hu0
  have hc : 0 < c := by
    have h := (gcd_power K e).2
    dsimp [c]
    omega
  have hcop : Nat.Coprime (2 ^ e) u :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hu.not_two_dvd_nat).pow_left e
  have hlcm : Nat.lcm (2^e) u = m := hcop.lcm_eq_mul
  obtain ⟨hdyadicRank, hdyadicPeriod⟩ := dyadic_rank_period K e (by omega) hK
  have hR : rank K m = (2^c).lcm (rank K u) := by
    rw [← hlcm, rank_lcm_eq, hdyadicRank]
  have hP : kPeriod K m = (2^c).lcm (kPeriod K u) := by
    rw [← hlcm, period_lcm_eq, hdyadicPeriod]
  have heven : 2 ∣ rank K m := by
    rw [hR]
    exact ((pow_one (2 : ℕ)) ▸ pow_dvd_pow 2 hc).trans (Nat.dvd_lcm_left _ _)
  have hvr : padicValNat 2 (rank K m) =
      max c (padicValNat 2 (rank K u)) := by
    rw [hR, valuation_lcm (by positivity) (rank_pos K hu0), padicValNat.prime_pow]
  have hvp : padicValNat 2 (kPeriod K m) =
      max c (padicValNat 2 (kPeriod K u)) := by
    rw [hP, valuation_lcm (by positivity) (period_pos K hu0), padicValNat.prime_pow]
  obtain ⟨q, hq⟩ := rank_dvd_period_of_pos K hm
  have hcount := zeros_range_eq K m hm q hq
  have hq2 : q ∣ 2 := by
    have hd := period_dvd_double_rank K m (even_iff_two_dvd.mpr heven)
    rwa [hq, Nat.mul_dvd_mul_iff_left (rank_pos K hm)] at hd
  have hcases : q = 1 ∨ q = 2 := (Nat.dvd_prime Nat.prime_two).mp hq2
  let a := max c (padicValNat 2 (rank K u))
  let b := padicValNat 2 (kPeriod K u)
  have hclass : q = if a < b then 2 else 1 := by
    have hcA : c ≤ a := le_max_left _ _
    rcases hcases with h | h
    · have hvalues : max c b = a := by
        rw [h, mul_one] at hq
        exact hvp.symm.trans ((congrArg (padicValNat 2) hq).trans hvr)
      have hab : ¬a < b := by rw [← hvalues]; exact not_lt_of_ge (le_max_right _ _)
      rw [ite_eq_right hab, h]
    · have hvalues : max c b = a + 1 := by
        have hval := congrArg (padicValNat 2) hq
        rw [h, hvp, padicValNat.mul (rank_pos K hm).ne' (by decide), hvr, padicValNat_self] at hval
        exact hval
      have hab : a < b := by
        by_contra! hba
        have hmax : max c b ≤ a := max_le hcA hba
        omega
      rw [ite_eq_left hab, h]
  have hfour : ¬4 ∣ kPeriod K m ↔ (2 : ℤ)^e ∣ K ∧ ¬4 ∣ kPeriod K u := by
    rw [not_four_dvd_iff (period_pos K hm), hvp, max_lt_iff,
      not_four_dvd_iff (period_pos K hu0)]
    have hce : c < 2 ↔ padicValNat 2 ((2^e).gcd K.natAbs) = e := by
      have h := (gcd_power K e).2
      dsimp [c]
      omega
    rw [hce, gcd_exponent_eq_iff]
  have hcomplete : question434ZeroCount K m = 1 ∧ ¬4 ∣ kPeriod K m ↔
      (2 : ℤ)^e ∣ K ∧ ¬4 ∣ kPeriod K u := by
    rw [← hfour]
    refine ⟨And.right, fun hn => ⟨?_, hn⟩⟩
    rw [hcount]
    rcases hcases with h | h
    · exact h
    · exfalso
      apply hn
      obtain ⟨d, hd⟩ := heven
      rw [hq, h, hd, show (2 * d) * 2 = 4 * d by omega]
      exact dvd_mul_right _ _
  change (2 ∣ question434Rank K m) ∧
    question434ZeroCount K m =
      (if max c (padicValNat 2 (question434Rank K u)) < padicValNat 2 (question434Period K u)
       then 2 else 1) ∧
    ((question434ZeroCount K m = 1 ∧ ¬4 ∣ question434Period K m) ↔
      (2 : ℤ)^e ∣ K ∧ ¬4 ∣ question434Period K u)
  rw [rank_eq K m hm, rank_eq K u hu0, period_eq K m hm, period_eq K u hu0]
  exact ⟨heven, hcount.trans hclass, hcomplete⟩
