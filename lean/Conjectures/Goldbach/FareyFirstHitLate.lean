import Conjectures.Goldbach.FareyLateFirstHitFactorSwitch
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

/-!
# Farey late first hits

Research file for `L-goldbach-farey-first-hit-late`.  The first step is an exact
reindexing of the frozen count, before applying a dimension-two upper-bound sieve.
-/

open scoped BigOperators
open Finset

namespace Conjectures.Goldbach

/-- The natural cube-root floor cutoff is equivalent to the cubed inequality. -/
lemma fareyLate_floor_cubeRoot_lt_iff {n f : ℕ} :
    ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < f ↔ n < f ^ 3 := by
  have hroot (a : ℕ) :
      (((a ^ 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) = (a : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  constructor
  · intro h
    have hr : (n : ℝ) ^ (1 / 3 : ℝ) < (f : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast h)
    have hr' := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hr
      (by norm_num : (0 : ℝ) < 3)
    have hr'' : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) < (f : ℝ) ^ (3 : ℝ) := hr'
    have hnroot : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    have hfroot : (f : ℝ) ^ (3 : ℝ) = ((f ^ 3 : ℕ) : ℝ) := by
      norm_num [Real.rpow_natCast]
    rw [hnroot, hfroot] at hr''
    exact_mod_cast hr''
  · intro h
    have hr : (n : ℝ) ^ (1 / 3 : ℝ) < (f : ℝ) := by
      have hr' := Real.rpow_lt_rpow (by positivity)
        (by exact_mod_cast h : (n : ℝ) < (f ^ 3 : ℕ)) (by norm_num : (0 : ℝ) < 1 / 3)
      simpa only [hroot] using hr'
    exact (Nat.floor_lt (Real.rpow_nonneg (by positivity) _)).2 hr

/-- In the full numerator window, the frozen late count is exactly twice the
semiprime count.  No sieve inequality is used here. -/
lemma fareyLate_card_eq_two_sum (n : ℕ) (hn : 64 ≤ n) :
    let I := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
    let P := (Finset.range (n + 1)).filter
      (fun p => p.Prime ∧ n < p ^ 3 ∧ p ^ 2 ≤ n)
    let Q := fun p => (Finset.Icc p n).filter
      (fun q => q.Prime ∧ p * q ∈ I ∧ (p * q).Coprime n ∧ p ≤ (n - p * q).minFac)
    (I.filter (fun u => u.Coprime n ∧
      ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac ∧
      (u * (n - u)).minFac ≤ Nat.sqrt n)).card =
      2 * ∑ p ∈ P, (Q p).card := by
  dsimp only
  let I := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
  let f := fun u : ℕ => (u * (n - u)).minFac
  let P := (Finset.range (n + 1)).filter
    (fun p => p.Prime ∧ n < p ^ 3 ∧ p ^ 2 ≤ n)
  let Q := fun p => (Finset.Icc p n).filter
    (fun q => q.Prime ∧ p * q ∈ I ∧ (p * q).Coprime n ∧ p ≤ (n - p * q).minFac)
  have hmark (u b : ℕ) (hc : u.Coprime n) (hb : b = 1 ∨ b = n - 1) :
      ((Finset.range n).filter (fun a => (a * u) % n = b)).Nonempty := by
    obtain ⟨a, ha_lt, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
    have ha' : (a * u) % n = 1 := by simpa only [Nat.mul_comm] using ha
    rcases hb with rfl | rfl
    · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_range.2 ha_lt, ha'⟩⟩
    · refine ⟨(n - 1) * a % n, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩⟩
      calc
        (((n - 1) * a % n) * u) % n = ((n - 1) * (a * u)) % n := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]
        _ = (n - 1) % n := by rw [Nat.mul_mod, ha']; simp
        _ = n - 1 := Nat.mod_eq_of_lt (by omega)
  have hL : (I.filter (fun u => u.Coprime n ∧
      ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < f u ∧ f u ≤ Nat.sqrt n)) =
      I.filter (fun u => u.Coprime n ∧
        ((Finset.range n).filter (fun a => (a * u) % n = 1)).Nonempty ∧
        n < (f u) ^ 3 ∧ (f u) ^ 2 ≤ n) := by
    apply Finset.filter_congr
    intro u hu
    by_cases hc : u.Coprime n
    · simp only [hc, hmark u 1 hc (Or.inl rfl), true_and]
      rw [fareyLate_floor_cubeRoot_lt_iff, Nat.le_sqrt]
      simp only [pow_two]
    · simp only [hc, false_and]
  rw [hL]
  have hmain := Conjectures.Goldbach.FareyLateFirstHitFactorSwitch n (Finset.range n) hn
  change (I.filter (fun u => u.Coprime n ∧
    ((Finset.range n).filter (fun a => (a * u) % n = 1)).Nonempty ∧
    n < (f u) ^ 3 ∧ (f u) ^ 2 ≤ n)).card = _
  rw [hmain]
  have hQ (p b : ℕ) (hb : b = 1 ∨ b = n - 1) :
      (Finset.Icc p n).filter (fun q => q.Prime ∧ p * q ∈ I ∧
        (p * q).Coprime n ∧ p ≤ (n - p * q).minFac ∧
        ((Finset.range n).filter (fun a => (a * (p * q)) % n = b)).Nonempty) = Q p := by
    apply Finset.filter_congr
    intro q hq
    by_cases hc : (p * q).Coprime n
    · simp only [hc, hmark (p * q) b hc hb, and_true]
    · simp only [hc, false_and]
  calc
    _ = ∑ p ∈ P, 2 * (Q p).card := by
      apply Finset.sum_congr rfl
      intro p hp
      dsimp only
      change ((Finset.Icc p n).filter (fun q => q.Prime ∧ p * q ∈ I ∧
        (p * q).Coprime n ∧ p ≤ (n - p * q).minFac ∧
        ((Finset.range n).filter (fun a => (a * (p * q)) % n = 1)).Nonempty)).card +
        ((Finset.Icc p n).filter (fun q => q.Prime ∧ p * q ∈ I ∧
        (p * q).Coprime n ∧ p ≤ (n - p * q).minFac ∧
        ((Finset.range n).filter (fun a => (a * (p * q)) % n = n - 1)).Nonempty)).card =
          2 * (Q p).card
      rw [hQ p 1 (Or.inl rfl), hQ p (n - 1) (Or.inr rfl)]
      omega
    _ = _ := by
      change (∑ p ∈ P, 2 * (Q p).card) = 2 * ∑ p ∈ P, (Q p).card
      rw [Finset.mul_sum]

/-- Every late semiprime coordinate survives the unweighted dimension-two
sieve by all primes below `p`. -/
lemma fareyLate_card_le_unweighted_sieve (n p : ℕ) (hn : 64 ≤ n) (hp : p.Prime) :
    let I := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
    let Q := (Finset.Icc p n).filter
      (fun q => q.Prime ∧ p * q ∈ I ∧ (p * q).Coprime n ∧ p ≤ (n - p * q).minFac)
    Q.card ≤ ((Finset.Icc p (n / p)).filter
      (fun q => (primorial (p - 1)).Coprime (q * (n - p * q)))).card := by
  dsimp only
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hqI, hqprime, hpqI, hcop, hmin⟩ := Finset.mem_filter.mp hq
  have hpq : p ≤ q := (Finset.mem_Icc.mp hqI).1
  have hp0 : 0 < p := hp.pos
  have hpqn : p * q ≤ n := by
    have h := (Finset.mem_Icc.mp hpqI).2
    omega
  have hqdiv : q ≤ n / p := (Nat.le_div_iff_mul_le hp0).2 (by
    simpa only [Nat.mul_comm] using hpqn)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hpq, hqdiv⟩, Nat.coprime_of_dvd ?_⟩
  intro r hr hrP
  have hrp : r < p := by
    have hle : r ≤ p - 1 := hr.dvd_primorial_iff.mp hrP
    omega
  have hrq : ¬r ∣ q := by
    intro hd
    rcases (Nat.dvd_prime hqprime).mp hd with h | h
    · exact hr.ne_one h
    · omega
  have hrsub : ¬r ∣ n - p * q := by
    intro hd
    exact (not_le_of_gt hrp) (hmin.trans (Nat.minFac_le_of_dvd hr.two_le hd))
  intro hd
  exact (hr.dvd_mul.mp hd).elim hrq hrsub

open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337

/-- Residue classes removed by the scaled late-band polynomial. -/
def FareyLateRoot (n p d : ℕ) :=
  {q : ZMod d // q * ((n : ZMod d) - p * q) = 0}

/-- Number of local roots of `q * (n - p*q)`. -/
noncomputable def fareyLateRootCount (n p d : ℕ) : ℕ := Nat.card (FareyLateRoot n p d)

/-- Scaling by `p` identifies the late-band roots with the standard Goldbach
roots whenever `p` is coprime to the modulus. -/
lemma fareyLateRootCount_eq (n p d : ℕ) (hpd : p.Coprime d) :
    fareyLateRootCount n p d = goldbachSieveRootCount n d := by
  have hpunit : IsUnit (p : ZMod d) := (ZMod.isUnit_iff_coprime p d).2 hpd
  obtain ⟨u, hu⟩ := hpunit
  let e : FareyLateRoot n p d ≃ GoldbachSieveRoot n d := by
    apply Equiv.subtypeEquiv (Units.mulLeft u)
    intro q
    change q * ((n : ZMod d) - p * q) = 0 ↔
      (u * q) * ((n : ZMod d) - u * q) = 0
    rw [hu]
    have hpunit' : IsUnit (p : ZMod d) := ⟨u, hu⟩
    rw [show (p : ZMod d) * q * ((n : ZMod d) - p * q) =
      p * (q * ((n : ZMod d) - p * q)) by ring, hpunit'.mul_right_eq_zero]
  unfold fareyLateRootCount goldbachSieveRootCount
  exact Nat.card_congr e

lemma fareyLateRootCount_eq_filter_card (n p d : ℕ) [NeZero d] :
    fareyLateRootCount n p d =
      (Finset.univ.filter (fun q : ZMod d => q * ((n : ZMod d) - p * q) = 0)).card := by
  classical
  unfold fareyLateRootCount FareyLateRoot
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Uniform interval remainder for the scaled late-band polynomial. -/
lemma fareyLate_polynomial_count_density_discrepancy (n p d : ℕ)
    (hp : p.Prime) [NeZero d] (hpd : p.Coprime d) :
    |(((Finset.Icc p (n / p)).filter (fun q => d ∣ q * (n - p * q))).card : ℝ) -
      goldbachSieveDensity n d * ((Finset.Icc p (n / p)).card : ℝ)| ≤
        fareyLateRootCount n p d := by
  classical
  let N := n / p + 1 - p
  have hI : Finset.Icc p (n / p) = Finset.Ico p (p + N) := by
    ext q
    simp only [N, Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hfilter : (Finset.Icc p (n / p)).filter (fun q => d ∣ q * (n - p * q)) =
      (Finset.Ico p (p + N)).filter
        (fun q : ℕ => (q : ZMod d) * ((n : ZMod d) - p * q) = 0) := by
    rw [hI]
    apply Finset.filter_congr
    intro q hq
    have hqdiv : q ≤ n / p := by
      by_cases h : n / p + 1 ≤ p
      · have hN : N = 0 := Nat.sub_eq_zero_of_le h
        rw [hN] at hq
        have hlo := (Finset.mem_Ico.mp hq).1
        have hhi := (Finset.mem_Ico.mp hq).2
        omega
      · have hle : p ≤ n / p + 1 := by omega
        have hN : p + N = n / p + 1 := Nat.add_sub_of_le hle
        rw [hN] at hq
        exact Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hq).2
    have hpqn : p * q ≤ n := by
      have h := (Nat.le_div_iff_mul_le hp.pos).1 hqdiv
      simpa only [Nat.mul_comm] using h
    rw [← Nat.cast_mul, ← Nat.cast_sub hpqn, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  have hcard : (Finset.Icc p (n / p)).card = N := by
    simp [N]
  rw [goldbachSieveDensity_apply, ← fareyLateRootCount_eq n p d hpd,
    fareyLateRootCount_eq_filter_card, hfilter, hcard]
  simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, mul_div_assoc, mul_comm] using
    zmod_predicate_Ico_discrepancy d
      (fun x : ZMod d => x * ((n : ZMod d) - p * x) = 0) p N

/-- The unweighted dimension-two Selberg sieve for one late prime `p`. -/
noncomputable def fareyLateSieve (n p P : ℕ) (hn : 2 ∣ n) (hP : Squarefree P) :
    BoundingSieve :=
  PrimePairSieve.imageSieve (Finset.Icc p (n / p)) (fun q => q * (n - p * q)) P hP
    (goldbachSieveDensity n) (goldbachSieveDensity_isMultiplicative n)
    (fun r hr _ => goldbachSieveDensity_prime_pos n r hr)
    (fun r hr _ => goldbachSieveDensity_prime_lt_one n r hr (fun _ => hn))

lemma fareyLateSieve_siftedSum (n p P : ℕ) (hn : 2 ∣ n) (hP : Squarefree P) :
    (fareyLateSieve n p P hn hP).siftedSum =
      (((Finset.Icc p (n / p)).filter
        (fun q => P.Coprime (q * (n - p * q)))).card : ℝ) := by
  exact PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _

lemma fareyLateSieve_normalizer (n p P z : ℕ) (hn : 2 ∣ n) (hP : Squarefree P) :
    SelbergOptimal.normalizer (fareyLateSieve n p P hn hP) z =
      GoldbachSelberg.denominator n P z := by
  unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
  apply Finset.sum_congr rfl
  intro d hd
  rw [BoundingSieve.selbergTerms_apply]
  rfl

lemma fareyLateSieve_rem_bound (n p P d : ℕ) (hn : 2 ∣ n) (hP : Squarefree P)
    (hp : p.Prime) [NeZero d] (hpd : p.Coprime d) :
    |(fareyLateSieve n p P hn hP).rem d| ≤ fareyLateRootCount n p d := by
  rw [fareyLateSieve, PrimePairSieve.imageSieve_rem]
  exact fareyLate_polynomial_count_density_discrepancy n p d hp hpd

lemma fareyLateSieve_rem_lcm_bound (n p P : ℕ) (hn : 2 ∣ n) (hP : Squarefree P)
    (hp : p.Prime) (hpP : ¬p ∣ P) (a : ℕ) (ha : a ∈ P.divisors)
    (b : ℕ) (hb : b ∈ P.divisors) :
    |(fareyLateSieve n p P hn hP).rem (Nat.lcm a b)| ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  have haP : a ∣ P := Nat.dvd_of_mem_divisors ha
  have hbP : b ∣ P := Nat.dvd_of_mem_divisors hb
  have habP : Nat.lcm a b ∣ P := Nat.lcm_dvd haP hbP
  have hpd : p.Coprime (Nat.lcm a b) := hp.coprime_iff_not_dvd.mpr
    (fun hd => hpP (hd.trans habP))
  letI : NeZero (Nat.lcm a b) := ⟨(hP.squarefree_of_dvd habP).ne_zero⟩
  letI : NeZero a := ⟨(hP.squarefree_of_dvd haP).ne_zero⟩
  letI : NeZero b := ⟨(hP.squarefree_of_dvd hbP).ne_zero⟩
  calc
    _ ≤ (fareyLateRootCount n p (Nat.lcm a b) : ℝ) :=
      fareyLateSieve_rem_bound n p P _ hn hP hp hpd
    _ = (goldbachSieveRootCount n (Nat.lcm a b) : ℝ) := by
      exact_mod_cast fareyLateRootCount_eq n p _ hpd
    _ ≤ ((goldbachSieveRootCount n a * goldbachSieveRootCount n b : ℕ) : ℝ) := by
      exact_mod_cast goldbachSieveRootCount_lcm_le n a b
    _ ≤ (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
      rw [Nat.cast_mul]
      apply mul_le_mul
      · exact_mod_cast goldbachSieveRootCount_le_two_pow n a
          (hP.squarefree_of_dvd haP)
      · exact_mod_cast goldbachSieveRootCount_le_two_pow n b
          (hP.squarefree_of_dvd hbP)
      · positivity
      · positivity

/-- Explicit optimized Selberg upper bound for one `Q_p`, before estimating
its denominator and summing over `p`. -/
lemma fareyLate_card_le_selberg (n p z : ℕ) (hn : 64 ≤ n) (heven : Even n)
    (hp : p.Prime) (hz : 1 ≤ z) :
    let I := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
    let Q := (Finset.Icc p n).filter
      (fun q => q.Prime ∧ p * q ∈ I ∧ (p * q).Coprime n ∧ p ≤ (n - p * q).minFac)
    (Q.card : ℝ) ≤
      ((Finset.Icc p (n / p)).card : ℝ) /
        GoldbachSelberg.denominator n (primorial (p - 1)) z +
      (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 := by
  dsimp only
  let P := primorial (p - 1)
  have hP : Squarefree P := squarefree_primorial _
  have hpP : ¬p ∣ P := by
    have hp0 := hp.pos
    rw [hp.dvd_primorial_iff]
    omega
  let s := fareyLateSieve n p P (even_iff_two_dvd.mp heven) hP
  have hs := SelbergOptimal.siftedSum_le_log_error s hz
    (fun a ha b hb => fareyLateSieve_rem_lcm_bound n p P
      (even_iff_two_dvd.mp heven) hP hp hpP a ha b hb)
  have hsum : s.siftedSum = (((Finset.Icc p (n / p)).filter
      (fun q => P.Coprime (q * (n - p * q)))).card : ℝ) :=
    fareyLateSieve_siftedSum n p P (even_iff_two_dvd.mp heven) hP
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator n P z :=
    fareyLateSieve_normalizer n p P z (even_iff_two_dvd.mp heven) hP
  have hmass : s.totalMass = ((Finset.Icc p (n / p)).card : ℝ) := rfl
  rw [hsum, hmass, hnorm] at hs
  have hQ := fareyLate_card_le_unweighted_sieve n p hn hp
  have hQR : (((Finset.Icc p n).filter (fun q => q.Prime ∧
      p * q ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3) ∧ (p * q).Coprime n ∧
      p ≤ (n - p * q).minFac)).card : ℝ) ≤
      (((Finset.Icc p (n / p)).filter
        (fun q => P.Coprime (q * (n - p * q)))).card : ℝ) := by
    exact_mod_cast hQ
  exact hQR.trans hs

end Conjectures.Goldbach
