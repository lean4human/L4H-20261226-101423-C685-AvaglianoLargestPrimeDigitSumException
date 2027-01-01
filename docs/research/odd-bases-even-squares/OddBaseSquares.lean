import Mathlib

namespace AvaglianoOddBases

/-- Replace each base-`b` digit by as many copies of its place value. -/
private def placeValues (b : ℕ) : List ℕ → List ℕ
  | [] => []
  | digit :: tail => List.replicate digit 1 ++ (placeValues b tail).map (b * ·)

private theorem placeValues_length (b : ℕ) (digits : List ℕ) :
    (placeValues b digits).length = digits.sum := by
  induction digits with
  | nil => rfl
  | cons digit tail ih => simp [placeValues, ih]

private theorem placeValues_sum (b : ℕ) (digits : List ℕ) :
    (placeValues b digits).sum = Nat.ofDigits b digits := by
  induction digits with
  | nil => rfl
  | cons digit tail ih =>
    have productSum : ((placeValues b tail).map (b * ·)).sum =
        b * (placeValues b tail).sum := by
      simpa using List.sum_map_mul_left (placeValues b tail) id b
    simp [placeValues, productSum, ih, Nat.ofDigits]

private theorem placeValues_are_powers (b : ℕ) (digits : List ℕ)
    {value : ℕ} (member : value ∈ placeValues b digits) : ∃ i, value = b ^ i := by
  induction digits generalizing value with
  | nil => simp [placeValues] at member
  | cons digit tail ih =>
    simp only [placeValues, List.mem_append, List.mem_replicate, List.mem_map] at member
    rcases member with ⟨_, rfl⟩ | ⟨v, hv, rfl⟩
    · exact ⟨0, by simp⟩
    · obtain ⟨i, rfl⟩ := ih hv
      exact ⟨i + 1, by rw [pow_succ']⟩

private theorem powers_of_digit_sum_two (b m : ℕ) (hs : (b.digits m).sum = 2) :
    ∃ i j, i ≤ j ∧ m = b ^ i + b ^ j := by
  let digits := b.digits m
  have hlen : (placeValues b digits).length = 2 := (placeValues_length b digits).trans hs
  obtain ⟨x, y, values⟩ := List.length_eq_two.mp hlen
  obtain ⟨i, hi⟩ := placeValues_are_powers b digits (value := x) (by simp [values])
  obtain ⟨j, hj⟩ := placeValues_are_powers b digits (value := y) (by simp [values])
  have sum : x + y = m := by
    simpa [values, digits, Nat.ofDigits_digits] using placeValues_sum b digits
  rcases le_total i j with order | order
  · exact ⟨i, j, order, by simpa [hi, hj] using sum.symm⟩
  · exact ⟨j, i, order, by simpa [hi, hj, add_comm] using sum.symm⟩

private theorem common_power_gap {u v : ℕ} (hu : 0 < u) (huv : u < v) (k : ℕ) :
    u ^ (k + 2) + 3 ≤ v ^ (k + 2) := by
  induction k with
  | zero =>
    norm_num
    have prod := Nat.mul_le_mul (show u + 1 ≤ v by omega) (show u + 1 ≤ v by omega)
    nlinarith
  | succ k ih =>
    change u ^ (k + 2 + 1) + 3 ≤ v ^ (k + 2 + 1)
    rw [pow_succ, pow_succ]
    have scaled := Nat.mul_le_mul_right v ih
    have compare := Nat.mul_le_mul_left (u ^ (k + 2)) (show u ≤ v by omega)
    have scaledConstant : 3 ≤ 3 * v := by omega
    calc
      u ^ (k + 2) * u + 3 ≤ u ^ (k + 2) * v + 3 * v :=
        Nat.add_le_add compare scaledConstant
      _ = (u ^ (k + 2) + 3) * v := by rw [add_mul]
      _ ≤ v ^ (k + 2) * v := scaled

private theorem root_square_successor {b t gap : ℕ} (hb : 2 ≤ b) (hgap : 0 < gap)
    (ht : Even t) (eq : t ^ 2 = 1 + b ^ gap) : gap = 1 := by
  have tmin : 2 ≤ t := by
    have hpow := Nat.one_le_pow gap b (by omega)
    by_contra! small
    interval_cases t <;> norm_num at eq <;> omega
  have oddLower : Odd (t - 1) := by
    obtain ⟨w, hw⟩ := ht
    exact ⟨w - 1, by omega⟩
  have rel : (t - 1).Coprime (t + 1) := by
    rw [show t + 1 = 2 + (t - 1) by omega, Nat.coprime_add_self_right]
    exact Nat.coprime_two_right.mpr oddLower
  have product : (t - 1) * (t + 1) = b ^ gap := by
    have preceding : t - 1 + 1 = t := by omega
    nlinarith
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr rel) product
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr rel.symm)
    (by simpa only [mul_comm] using product)
  have uPos : 0 < u := by
    by_contra! h
    have : u = 0 := by omega
    simp [this, hgap.ne'] at hu
    omega
  have uv : u < v := by
    by_contra! ge
    have powLe := Nat.pow_le_pow_left ge gap
    omega
  by_contra! notOne
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ gap by omega)
  have sep := common_power_gap uPos uv k
  rw [Nat.add_comm k 2] at sep
  omega

private theorem nonsquare_predecessor {b t : ℕ} (hb : 2 ≤ b) (eq : t ^ 2 = 1 + b) :
    ¬ ∃ u, b = u ^ 2 := by
  rintro ⟨u, rfl⟩
  have pos : 0 < u := by
    by_contra! zero
    have : u = 0 := by omega
    simp_all
  have lt : u < t := by
    by_contra! ge
    have h := Nat.pow_le_pow_left ge 2
    omega
  have h := Nat.pow_le_pow_left (show u + 1 ≤ t by omega) 2
  nlinarith

/-- All admissible odd bases giving a prime digit sum on an even square. -/
theorem admissible_odd_base_iff (b m : ℕ) (hb : 2 ≤ b) (odd : Odd b) (even : Even m) :
    (b ^ 2 ≤ m ^ 2 ∧ ((Nat.digits b (m ^ 2)).sum).Prime) ↔
      ∃ t e : ℕ, Even t ∧ 2 ≤ t ∧ 0 < e ∧ t ^ 2 = 1 + b ∧ m = t * b ^ e := by
  constructor
  · rintro ⟨admissible, prime⟩
    have evenSquare : Even (m ^ 2) := even.pow_of_ne_zero (by decide)
    have congruence := Nat.modEq_digits_sum 2 b (Nat.odd_iff.mp odd) (m ^ 2)
    have evenSum : Even (b.digits (m ^ 2)).sum :=
      Nat.even_iff.mpr ((show m ^ 2 % 2 = _ from congruence).symm.trans
        (Nat.even_iff.mp evenSquare))
    have two : (b.digits (m ^ 2)).sum = 2 := by
      rcases (Nat.dvd_prime prime).mp (even_iff_two_dvd.mp evenSum) with h | h
      · omega
      · exact h.symm
    obtain ⟨i,j,order,square⟩ := powers_of_digit_sum_two b (m ^ 2) two
    have strict : i < j := by
      by_contra! reverse
      have ij : j = i := by omega
      obtain ⟨u, hu⟩ := even
      obtain ⟨v, hv⟩ := (odd.pow : Odd (b ^ i))
      rw [ij] at square
      have multipleFour : m ^ 2 = 4 * u ^ 2 := by rw [hu]; ring
      omega
    let gap := j - i
    have gapPos : 0 < gap := by dsimp [gap]; omega
    have split : m ^ 2 = b ^ i * (1 + b ^ gap) := by
      have eq : i + gap = j := by dsimp [gap]; omega
      calc
        m ^ 2 = b ^ i + b ^ j := square
        _ = b ^ i * (1 + b ^ gap) := by rw [← eq, pow_add]; ring
    have rel : (b ^ i).Coprime (1 + b ^ gap) := by
      have h : (b ^ gap).Coprime (1 + b ^ gap) := by
        rw [Nat.coprime_add_self_right]
        exact Nat.coprime_one_right _
      exact (h.symm.coprime_dvd_right (dvd_pow_self b gapPos.ne')).symm.pow_left i
    obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr rel) split.symm
    obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr rel.symm)
      (by simpa only [mul_comm] using split.symm)
    have tEven : Even t := by
      by_contra oddT
      have tSquareOdd : Odd (t ^ 2) := (Nat.not_even_iff_odd.mp oddT).pow
      have otherOdd : Odd (b ^ gap) := odd.pow
      obtain ⟨u, hu⟩ := tSquareOdd
      obtain ⟨v, hv⟩ := otherOdd
      omega
    have gapOne := root_square_successor hb gapPos tEven ht.symm
    have rootEq : t ^ 2 = 1 + b := by simpa [gapOne] using ht.symm
    have iEven : Even i := by
      by_contra oddI
      have iRel : i.Coprime 2 := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp oddI)
      obtain ⟨u, hu, _⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow iRel hs
      exact nonsquare_predecessor hb rootEq ⟨u, hu⟩
    obtain ⟨e, eEq⟩ := iEven
    have root : m = t * b ^ e := by
      apply Nat.pow_left_injective (n := 2) (by decide)
      change m ^ 2 = (t * b ^ e) ^ 2
      rw [split, gapOne, pow_one, ← rootEq, eEq, pow_add, mul_pow]
      ring
    have tMin : 2 ≤ t := by
      by_contra! small
      interval_cases t <;> norm_num at rootEq <;> omega
    have positive : 0 < e := by
      by_contra! zero
      have eq : e = 0 := by omega
      have bm : b ≤ m := by
        by_contra! inv
        have h := Nat.pow_lt_pow_left inv (show (2 : ℕ) ≠ 0 by decide)
        omega
      have mEq : m = t := by simpa [eq] using root
      have bound := Nat.pow_le_pow_left (show b ≤ t by omega) 2
      nlinarith
    exact ⟨t,e,tEven,tMin,positive,rootEq,root⟩
  · rintro ⟨t,e,_tEven,tMin,ePos,rootEq,rfl⟩
    have hbPos : 0 < b := by omega
    have basePow : b ≤ b ^ e := by
      simpa using Nat.pow_le_pow_right hbPos (show 1 ≤ e by omega)
    have small : b ≤ t * b ^ e := by
      have product := Nat.mul_le_mul_right (b ^ e) (show 1 ≤ t by omega)
      omega
    refine ⟨Nat.pow_le_pow_left small 2, ?_⟩
    have square : (t * b ^ e) ^ 2 = b ^ (2 * e) * (1 + b) := by
      rw [mul_pow, rootEq, ← pow_mul, mul_comm e 2, mul_comm]
    rw [square, Nat.digits_base_pow_mul (by omega : 1 < b) (by omega : 0 < 1 + b)]
    have ones : Nat.digits b (1 + b) = [1,1] := by
      conv_lhs => rw [show 1 + b = 1 + b * 1 by simp]
      rw [Nat.digits_add b (by omega) 1 1 (by omega) (by simp)]
      rw [Nat.digits_of_lt b 1 (by decide) (by omega)]
    rw [ones]
    simpa using Nat.prime_two

#print axioms admissible_odd_base_iff

end AvaglianoOddBases
