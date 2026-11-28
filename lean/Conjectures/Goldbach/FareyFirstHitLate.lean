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

/-- A central-window integer whose least prime factor passes the cube-root
cutoff is either prime or an ordered product of two primes passing the same
cutoff. -/
lemma fareyLate_prime_or_semiprime {n m : ℕ} (hn : 64 ≤ n)
    (hm : m ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3))
    (hrough : n < m.minFac ^ 3) :
    m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ m = p * q ∧
      n < p ^ 3 ∧ n < q ^ 3 := by
  have hm22 : 22 ≤ m := by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have h3m : n ≤ 3 * m := by
      have h := (Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 3)).mp hm1
      omega
    omega
  have hmn : m < n := by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have h3m : 3 * m ≤ 2 * n := by
      have h := (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mp hm2
      omega
    omega
  by_cases hmp : m.Prime
  · exact Or.inl hmp
  · right
    let p := m.minFac
    let q := m / p
    change n < p ^ 3 at hrough
    have hp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have hpd : p ∣ m := Nat.minFac_dvd _
    have hm_eq : m = p * q := (Nat.mul_div_cancel' hpd).symm
    have hqpos : 0 < q := by
      have hpm : p ≤ m := Nat.le_of_dvd (by omega) hpd
      exact Nat.div_pos hpm hp.pos
    have hq1 : q ≠ 1 := by
      intro hq
      apply hmp
      rw [hm_eq, hq, mul_one]
      exact hp
    have hq2 : 2 ≤ q := by omega
    have hp_le {d : ℕ} (hdm : d ∣ m) (hd : 1 < d) : p ≤ d := by
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      exact (Nat.minFac_le_of_dvd hr.two_le (hrd.trans hdm)).trans
        (Nat.le_of_dvd (by omega) hrd)
    have hq : q.Prime := by
      by_contra hqnp
      obtain ⟨d, hdq, hd2, hdlt⟩ := (Nat.not_prime_iff_exists_dvd_lt hq2).mp hqnp
      have hdm : d ∣ m := hdq.trans (Nat.div_dvd_of_dvd hpd)
      have hdge : p ≤ d := hp_le hdm (by omega)
      have hqd2 : 2 ≤ q / d := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
        obtain ⟨k, hk⟩ := hdq
        rw [hk] at hdlt ⊢
        rcases k with _ | _ | k
        · simp at hdlt
        · simp at hdlt
        · calc
            2 * d ≤ (k + 2) * d := Nat.mul_le_mul_right d (by omega)
            _ = d * (k + 2) := Nat.mul_comm _ _
      have hqdd : q / d ∣ m := (Nat.div_dvd_of_dvd hdq).trans (Nat.div_dvd_of_dvd hpd)
      have hqdge : p ≤ q / d := hp_le hqdd (by omega)
      have hq_eq : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
      have hcube : p ^ 3 ≤ m := by
        rw [hm_eq, hq_eq]
        have hmul : p * (p * p) ≤ p * (d * (q / d)) :=
          Nat.mul_le_mul_left p (Nat.mul_le_mul hdge hqdge)
        have hpow : p ^ 3 = p * (p * p) := by ring
        rwa [hpow]
      exact lt_irrefl n (hrough.trans_le (hcube.trans hmn.le))
    have hpq : p ≤ q := hp_le (Nat.div_dvd_of_dvd hpd) (by omega)
    have hprough : n < p ^ 3 := hrough
    have hqrough : n < q ^ 3 := hprough.trans_le (Nat.pow_le_pow_left hpq 3)
    exact ⟨p, q, hp, hq, hpq, hm_eq, hprough, hqrough⟩

/-- Ordered rough-semiprime indicator in the central window. -/
noncomputable def fareyLateA (n m : ℕ) : ℕ := by
  classical
  exact if m ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3) ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ m = p * q ∧
        n < p ^ 3 ∧ n < q ^ 3 then 1 else 0

/-- Prime indicator in the central window. -/
noncomputable def fareyLateB (n m : ℕ) : ℕ :=
  if m ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3) ∧ m.Prime then 1 else 0

lemma fareyLateA_eq_one_of_rough {n m : ℕ} (hn : 64 ≤ n)
    (hm : m ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3))
    (hrough : n < m.minFac ^ 3) (hmp : ¬m.Prime) :
    fareyLateA n m = 1 := by
  unfold fareyLateA
  rw [if_pos]
  exact ⟨hm, fareyLate_prime_or_semiprime hn hm hrough |>.resolve_left hmp⟩

lemma fareyLateB_eq_one {n m : ℕ}
    (hm : m ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3)) (hmp : m.Prime) :
    fareyLateB n m = 1 := by
  exact if_pos ⟨hm, hmp⟩

lemma fareyLate_complement_central {n m : ℕ} (hn : 64 ≤ n)
    (hm : m ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3)) :
    n - m ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3) := by
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
  have hlo : n ≤ 3 * m := by
    have h := (Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 3)).mp hm1
    omega
  have hhi : 3 * m ≤ 2 * n := by
    have h := (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mp hm2
    omega
  rw [Finset.mem_Icc]
  constructor
  · rw [Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 3)]
    omega
  · rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 3)]
    omega

lemma fareyLate_complement_rough {n p q : ℕ}
    (hp3 : n < p ^ 3) (hmin : p ≤ (n - p * q).minFac) :
    n < (n - p * q).minFac ^ 3 :=
  hp3.trans_le (Nat.pow_le_pow_left hmin 3)

lemma fareyLate_complement_A_or_B {n p q : ℕ} (hn : 64 ≤ n)
    (hpqI : p * q ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3))
    (hp3 : n < p ^ 3) (hmin : p ≤ (n - p * q).minFac) :
    fareyLateB n (n - p * q) = 1 ∨ fareyLateA n (n - p * q) = 1 := by
  have hkI := fareyLate_complement_central hn hpqI
  have hk3 := fareyLate_complement_rough hp3 hmin
  by_cases hk : (n - p * q).Prime
  · exact Or.inl (fareyLateB_eq_one hkI hk)
  · exact Or.inr (fareyLateA_eq_one_of_rough hn hkI hk3 hk)

lemma fareyLate_central_bounds {n u : ℕ} (hn : 64 ≤ n)
    (hu : u ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3)) :
    22 ≤ u ∧ u < n ∧ 22 ≤ n - u ∧ n - u < n := by
  obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp hu
  have hlo : n ≤ 3 * u := by
    have h := (Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 3)).mp hu1
    omega
  have hhi : 3 * u ≤ 2 * n := by
    have h := (Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mp hu2
    omega
  omega

lemma fareyLate_minFac_le_left {n u : ℕ} (hn : 64 ≤ n)
    (hu : u ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3)) :
    (u * (n - u)).minFac ≤ u.minFac := by
  have hb := fareyLate_central_bounds hn hu
  apply Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : u ≠ 1)).two_le
  exact (Nat.minFac_dvd u).trans (dvd_mul_right u (n - u))

lemma fareyLate_minFac_le_right {n u : ℕ} (hn : 64 ≤ n)
    (hu : u ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3)) :
    (u * (n - u)).minFac ≤ (n - u).minFac := by
  have hb := fareyLate_central_bounds hn hu
  apply Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : n - u ≠ 1)).two_le
  exact (Nat.minFac_dvd (n - u)).trans (dvd_mul_left (n - u) u)

lemma fareyLate_sqrt_lt_of_central_prime {n u : ℕ} (hn : 64 ≤ n)
    (hu : u ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3)) :
    Nat.sqrt n < u := by
  obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp hu
  have hlo : n ≤ 3 * u := by
    have h := (Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 3)).mp hu1
    omega
  have hb := fareyLate_central_bounds hn hu
  rw [Nat.sqrt_lt]
  nlinarith

/-- Both sides of a late hit are rough, hence lie in `A ∪ B`; at least one
side is genuinely semiprime (`A`), since two central-window primes would put
the least factor beyond the square-root cutoff. -/
lemma fareyLate_hit_sides {n u : ℕ} (hn : 64 ≤ n)
    (hu : u ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3))
    (hrough : n < (u * (n - u)).minFac ^ 3)
    (hlate : (u * (n - u)).minFac ≤ Nat.sqrt n) :
    (fareyLateA n u = 1 ∨ fareyLateB n u = 1) ∧
      (fareyLateA n (n - u) = 1 ∨ fareyLateB n (n - u) = 1) ∧
      (fareyLateA n u = 1 ∨ fareyLateA n (n - u) = 1) := by
  have hk := fareyLate_complement_central hn hu
  have hb := fareyLate_central_bounds hn hu
  have hu3 : n < u.minFac ^ 3 := hrough.trans_le
    (Nat.pow_le_pow_left (fareyLate_minFac_le_left hn hu) 3)
  have hk3 : n < (n - u).minFac ^ 3 := hrough.trans_le
    (Nat.pow_le_pow_left (fareyLate_minFac_le_right hn hu) 3)
  have huAB : fareyLateA n u = 1 ∨ fareyLateB n u = 1 := by
    by_cases hup : u.Prime
    · exact Or.inr (fareyLateB_eq_one hu hup)
    · exact Or.inl (fareyLateA_eq_one_of_rough hn hu hu3 hup)
  have hkAB : fareyLateA n (n - u) = 1 ∨ fareyLateB n (n - u) = 1 := by
    by_cases hkp : (n - u).Prime
    · exact Or.inr (fareyLateB_eq_one hk hkp)
    · exact Or.inl (fareyLateA_eq_one_of_rough hn hk hk3 hkp)
  refine ⟨huAB, hkAB, ?_⟩
  by_cases hAu : fareyLateA n u = 1
  · exact Or.inl hAu
  by_cases hAk : fareyLateA n (n - u) = 1
  · exact Or.inr hAk
  have hup : u.Prime := by
    by_contra hnp
    exact hAu (fareyLateA_eq_one_of_rough hn hu hu3 hnp)
  have hkp : (n - u).Prime := by
    by_contra hnp
    exact hAk (fareyLateA_eq_one_of_rough hn hk hk3 hnp)
  have hF : (u * (n - u)).minFac.Prime := Nat.minFac_prime (by
    have hmul : 22 * 22 ≤ u * (n - u) := Nat.mul_le_mul hb.1 hb.2.2.1
    omega)
  rcases (Nat.Prime.dvd_mul hF).mp (Nat.minFac_dvd _) with hFd | hFd
  · have hFu : (u * (n - u)).minFac = u := by
      rcases (Nat.dvd_prime hup).mp hFd with h | h
      · exact (hF.ne_one h).elim
      · exact h
    have hs := fareyLate_sqrt_lt_of_central_prime hn hu
    omega
  · have hFk : (u * (n - u)).minFac = n - u := by
      rcases (Nat.dvd_prime hkp).mp hFd with h | h
      · exact (hF.ne_one h).elim
      · exact h
    have hs := fareyLate_sqrt_lt_of_central_prime hn hk
    omega

/-- Ordered `A * A` and `A * B` targets on all complements `m + (n-m) = n`. -/
noncomputable def fareyLateTA (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 0 n).filter (fun m => fareyLateA n m = 1 ∧ fareyLateA n (n - m) = 1)

noncomputable def fareyLateTB (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 0 n).filter (fun m => fareyLateA n m = 1 ∧ fareyLateB n (n - m) = 1)

lemma fareyLateA_eq_zero_or_one (n m : ℕ) : fareyLateA n m = 0 ∨ fareyLateA n m = 1 := by
  unfold fareyLateA
  split <;> simp

lemma fareyLateB_eq_zero_or_one (n m : ℕ) : fareyLateB n m = 0 ∨ fareyLateB n m = 1 := by
  unfold fareyLateB
  split <;> simp

lemma fareyLateA_mul_B (n m : ℕ) :
    fareyLateA n m * fareyLateB n (n - m) =
      if fareyLateA n m = 1 ∧ fareyLateB n (n - m) = 1 then 1 else 0 := by
  rcases fareyLateA_eq_zero_or_one n m with hA | hA <;>
    rcases fareyLateB_eq_zero_or_one n (n - m) with hB | hB <;>
      simp [hA, hB]

lemma fareyLateA_mul_A (n m : ℕ) :
    fareyLateA n m * fareyLateA n (n - m) =
      if fareyLateA n m = 1 ∧ fareyLateA n (n - m) = 1 then 1 else 0 := by
  rcases fareyLateA_eq_zero_or_one n m with hA | hA <;>
    rcases fareyLateA_eq_zero_or_one n (n - m) with hB | hB <;>
      simp [hA, hB]

lemma fareyLateTB_card (n : ℕ) :
    (fareyLateTB n).card = ∑ m ∈ Finset.Icc 0 n, fareyLateA n m * fareyLateB n (n - m) := by
  classical
  simp only [fareyLateTB, Finset.card_filter, fareyLateA_mul_B]

lemma fareyLateTA_card (n : ℕ) :
    (fareyLateTA n).card = ∑ m ∈ Finset.Icc 0 n, fareyLateA n m * fareyLateA n (n - m) := by
  classical
  simp only [fareyLateTA, Finset.card_filter, fareyLateA_mul_A]

/-- The exact late-hit set embeds with multiplicity at most two into the
ordered `A*B` part and at most once into the ordered `A*A` part. -/
lemma fareyLate_card_le_AB_model (n : ℕ) (hn : 64 ≤ n) :
    let I := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
    let H := I.filter (fun u => u.Coprime n ∧
      ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac ∧
      (u * (n - u)).minFac ≤ Nat.sqrt n)
    H.card ≤ 2 * (fareyLateTB n).card + (fareyLateTA n).card := by
  classical
  dsimp only
  let I := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
  let H := I.filter (fun u => u.Coprime n ∧
    ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac ∧
    (u * (n - u)).minFac ≤ Nat.sqrt n)
  let HA := H.filter (fun u => fareyLateA n u = 1)
  let H0 := H.filter (fun u => ¬fareyLateA n u = 1)
  have hsides {u : ℕ} (hu : u ∈ H) :
      (fareyLateA n u = 1 ∨ fareyLateB n u = 1) ∧
        (fareyLateA n (n - u) = 1 ∨ fareyLateB n (n - u) = 1) ∧
        (fareyLateA n u = 1 ∨ fareyLateA n (n - u) = 1) := by
    obtain ⟨huI, hcop, hr, hl⟩ := Finset.mem_filter.mp hu
    exact fareyLate_hit_sides hn huI (fareyLate_floor_cubeRoot_lt_iff.mp hr) hl
  have hA : HA.card ≤ (fareyLateTA n ∪ fareyLateTB n).card := by
    apply Finset.card_le_card_of_injOn (fun u => u)
    · intro u hu
      obtain ⟨huH, hAu⟩ := Finset.mem_filter.mp hu
      have huI := (Finset.mem_filter.mp huH).1
      have hb := fareyLate_central_bounds hn huI
      have hu0 : u ∈ Finset.Icc 0 n := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
      have hs := hsides huH
      apply Finset.mem_union.mpr
      rcases hs.2.1 with hAk | hBk
      · exact Or.inl (Finset.mem_filter.mpr ⟨hu0, hAu, hAk⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hu0, hAu, hBk⟩)
    · intro u hu v hv huv
      exact huv
  have h0 : H0.card ≤ (fareyLateTB n).card := by
    apply Finset.card_le_card_of_injOn (fun u => n - u)
    · intro u hu
      change n - u ∈ fareyLateTB n
      obtain ⟨huH, hAu⟩ := Finset.mem_filter.mp hu
      have huI := (Finset.mem_filter.mp huH).1
      have hb := fareyLate_central_bounds hn huI
      have hs := hsides huH
      have hBu : fareyLateB n u = 1 := hs.1.resolve_left hAu
      have hAk : fareyLateA n (n - u) = 1 := hs.2.2.resolve_left hAu
      have hu_le : u ≤ n := by omega
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hAk, ?_⟩
      rwa [Nat.sub_sub_self hu_le]
    · intro u hu v hv huv
      have huI := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
      have hvI := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
      have hub := fareyLate_central_bounds hn huI
      have hvb := fareyLate_central_bounds hn hvI
      change n - u = n - v at huv
      omega
  have hsplit : HA.card + H0.card = H.card := by
    exact Finset.card_filter_add_card_filter_not (fun u => fareyLateA n u = 1)
  calc
    H.card = HA.card + H0.card := hsplit.symm
    _ ≤ ((fareyLateTA n).card + (fareyLateTB n).card) + (fareyLateTB n).card :=
      Nat.add_le_add (hA.trans (Finset.card_union_le _ _)) h0
    _ = 2 * (fareyLateTB n).card + (fareyLateTA n).card := by omega

/-- Frozen late count bounded directly by `2 * (A*B)(n) + (A*A)(n)`. -/
lemma fareyLate_card_le_convolution (n : ℕ) (hn : 64 ≤ n) :
    let I := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
    let H := I.filter (fun u => u.Coprime n ∧
      ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac ∧
      (u * (n - u)).minFac ≤ Nat.sqrt n)
    H.card ≤
      2 * (∑ m ∈ Finset.Icc 0 n, fareyLateA n m * fareyLateB n (n - m)) +
        ∑ m ∈ Finset.Icc 0 n, fareyLateA n m * fareyLateA n (n - m) := by
  rw [← fareyLateTB_card, ← fareyLateTA_card]
  exact fareyLate_card_le_AB_model n hn

/-- Exact centering identity.  The final term is the only residual consisting
solely of centered sequences; the three cross terms must remain in the main
continuous model or be estimated separately. -/
lemma fareyLate_centered_algebra (a b ca cb : ℝ) :
    let ea := a - ca
    let eb := b - cb
    2 * a * b + a * a =
      (2 * ca * cb + ca * ca + 2 * ca * eb + 2 * ea * cb + 2 * ca * ea) +
        ea * (2 * eb + ea) := by
  dsimp only
  ring

lemma fareyLate_sum_centered_algebra (S : Finset ℕ) (a b ca cb : ℕ → ℝ) :
    2 * (∑ i ∈ S, a i * b i) + (∑ i ∈ S, a i * a i) =
      (∑ i ∈ S, (2 * ca i * cb i + ca i * ca i +
        2 * ca i * (b i - cb i) + 2 * (a i - ca i) * cb i +
        2 * ca i * (a i - ca i))) +
      ∑ i ∈ S, (a i - ca i) * (2 * (b i - cb i) + (a i - ca i)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [mul_assoc] using fareyLate_centered_algebra (a i) (b i) (ca i) (cb i)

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

/-- Discarding the roughness of `n-p*q` gives a plain prime-counting upper
bound.  This relaxation loses a logarithm and is not sufficient for the target. -/
lemma fareyLate_card_le_primeCounting (n p : ℕ) (hp : p.Prime) :
    let I := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
    let Q := (Finset.Icc p n).filter
      (fun q => q.Prime ∧ p * q ∈ I ∧ (p * q).Coprime n ∧ p ≤ (n - p * q).minFac)
    Q.card ≤ Nat.primeCounting (n / p) := by
  dsimp only
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hqI, hqprime, hpqI, hcop, hmin⟩ := Finset.mem_filter.mp hq
  have hpqn : p * q ≤ n := by
    have h := (Finset.mem_Icc.mp hpqI).2
    omega
  have hqdiv : q ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).2 (by
    simpa only [Nat.mul_comm] using hpqn)
  exact Nat.mem_primesLE.mpr ⟨hqdiv, hqprime⟩

/-- The whole frozen late count is bounded by a one-dimensional weighted prime
sum.  The roughness condition is essential for the desired logarithmic scale. -/
lemma fareyLate_card_le_two_sum_primeCounting (n : ℕ) (hn : 64 ≤ n) :
    let I := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
    let P := (Finset.range (n + 1)).filter
      (fun p => p.Prime ∧ n < p ^ 3 ∧ p ^ 2 ≤ n)
    (I.filter (fun u => u.Coprime n ∧
      ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (u * (n - u)).minFac ∧
      (u * (n - u)).minFac ≤ Nat.sqrt n)).card ≤
      2 * ∑ p ∈ P, Nat.primeCounting (n / p) := by
  dsimp only
  rw [fareyLate_card_eq_two_sum n hn]
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro p hp
  exact fareyLate_card_le_primeCounting n p (Finset.mem_filter.mp hp).2.1

/-- Wheel containing only primes below `p` which do not divide the target. -/
def fareyLatePrimeWheel (n p : ℕ) : ℕ :=
  ∏ r ∈ (p - 1).primesLE.filter (fun r => ¬r ∣ n), r

lemma fareyLatePrimeWheel_squarefree (n p : ℕ) : Squarefree (fareyLatePrimeWheel n p) := by
  classical
  unfold fareyLatePrimeWheel
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    change IsRelPrime a b
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes
      (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp ha).1)
      (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hb).1)).mpr hab
  · intro a ha
    exact (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp ha).1).squarefree

lemma mem_fareyLatePrimeWheel_of_prime_dvd {n p r : ℕ}
    (hr : r.Prime) (hrP : r ∣ fareyLatePrimeWheel n p) :
    r ∈ (p - 1).primesLE.filter (fun r => ¬r ∣ n) := by
  classical
  unfold fareyLatePrimeWheel at hrP
  rw [hr.prime.dvd_finsetProd_iff] at hrP
  obtain ⟨a, ha, hra⟩ := hrP
  have haP : a.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp ha).1
  have hra' : r = a := by
    rcases (Nat.dvd_prime haP).mp hra with h | h
    · exact (hr.ne_one h).elim
    · exact h
  simpa only [hra'] using ha

lemma fareyLatePrimeWheel_not_two_dvd {n p : ℕ} (hn : Even n) :
    ¬2 ∣ fareyLatePrimeWheel n p := by
  intro hd
  have hm := mem_fareyLatePrimeWheel_of_prime_dvd Nat.prime_two hd
  exact (Finset.mem_filter.mp hm).2 (even_iff_two_dvd.mp hn)

lemma fareyLatePrimeWheel_not_self_dvd {n p : ℕ} (hp : p.Prime) :
    ¬p ∣ fareyLatePrimeWheel n p := by
  intro hd
  have hm := mem_fareyLatePrimeWheel_of_prime_dvd hp hd
  have hle := Nat.mem_primesLE.mp (Finset.mem_filter.mp hm).1 |>.1
  have hp0 := hp.pos
  omega

/-- Conditional prime-support density: one forbidden nonzero residue class. -/
noncomputable def fareyLatePrimeDensity : ArithmeticFunction ℝ where
  toFun d := (d.totient : ℝ)⁻¹
  map_zero' := by simp

@[simp] lemma fareyLatePrimeDensity_apply (d : ℕ) :
    fareyLatePrimeDensity d = (d.totient : ℝ)⁻¹ := rfl

lemma fareyLatePrimeDensity_isMultiplicative :
    fareyLatePrimeDensity.IsMultiplicative := by
  constructor
  · simp
  · intro a b hab
    simp only [fareyLatePrimeDensity_apply, Nat.totient_mul hab, Nat.cast_mul]
    exact mul_inv _ _

/-- Prime-supported sequence for one late prime `p`. -/
def fareyLatePrimeSupport (n p : ℕ) : Finset ℕ :=
  (Finset.Icc p (n / p)).filter
    (fun q => q.Prime ∧ p * q ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3) ∧
      (p * q).Coprime n)

/-- The conditional prime-support Selberg model. -/
noncomputable def fareyLatePrimeSieve (n p : ℕ) (hn : Even n) (hp : p.Prime) :
    BoundingSieve :=
  let P := fareyLatePrimeWheel n p
  PrimePairSieve.imageSieve (fareyLatePrimeSupport n p) (fun q => n - p * q)
    P (fareyLatePrimeWheel_squarefree n p) fareyLatePrimeDensity
    fareyLatePrimeDensity_isMultiplicative
    (fun r hr _ => by
      have htot : 0 < r.totient := Nat.totient_pos.mpr hr.pos
      simp only [fareyLatePrimeDensity_apply]
      exact inv_pos.mpr (by exact_mod_cast htot))
    (fun r hr hrP => by
      have hm := mem_fareyLatePrimeWheel_of_prime_dvd hr hrP
      have hrn : ¬r ∣ n := (Finset.mem_filter.mp hm).2
      have hr2 : r ≠ 2 := by
        intro h
        subst r
        exact hrn (even_iff_two_dvd.mp hn)
      have hr3 : 3 ≤ r := by
        have := hr.two_le
        omega
      simp only [fareyLatePrimeDensity_apply, Nat.totient_prime hr,
        Nat.cast_sub hr.one_le, Nat.cast_one]
      apply inv_lt_one_of_one_lt₀
      have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      linarith)

lemma fareyLatePrimeWheel_coprime_iff (n p q : ℕ) (hn : 64 ≤ n) (hp : p.Prime)
    (hpqI : p * q ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3))
    (hcop : (p * q).Coprime n) :
    (fareyLatePrimeWheel n p).Coprime (n - p * q) ↔ p ≤ (n - p * q).minFac := by
  have hpqn : p * q ≤ n := by
    have h := (Finset.mem_Icc.mp hpqI).2
    omega
  have hfq : 1 < n - p * q := by
    have h := (Finset.mem_Icc.mp hpqI).2
    omega
  constructor
  · intro hc
    by_contra hnot
    have hlt : (n - p * q).minFac < p := Nat.lt_of_not_ge hnot
    let r := (n - p * q).minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ n - p * q := Nat.minFac_dvd _
    by_cases hrn : r ∣ n
    · have hrpq : r ∣ p * q := by
        have hn_eq : n - p * q + p * q = n := Nat.sub_add_cancel hpqn
        have hrn' : r ∣ n - p * q + p * q := hn_eq.symm ▸ hrn
        exact (Nat.dvd_add_iff_left hrd).mpr (by simpa only [Nat.add_comm] using hrn')
      have hr1 : r ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd hrpq hrn
      exact hr.ne_one (Nat.dvd_one.mp hr1)
    · have hm : r ∈ (p - 1).primesLE.filter (fun r => ¬r ∣ n) := by
        apply Finset.mem_filter.mpr
        refine ⟨Nat.mem_primesLE.mpr ⟨?_, hr⟩, hrn⟩
        have hp0 := hp.pos
        omega
      have hrP : r ∣ fareyLatePrimeWheel n p := Finset.dvd_prod_of_mem id hm
      have hr1 : r ∣ 1 := by
        rw [← hc.gcd_eq_one]
        exact Nat.dvd_gcd hrP hrd
      exact hr.ne_one (Nat.dvd_one.mp hr1)
  · intro hmin
    apply Nat.coprime_of_dvd
    intro r hr hrP
    have hm := mem_fareyLatePrimeWheel_of_prime_dvd hr hrP
    have hle := Nat.mem_primesLE.mp (Finset.mem_filter.mp hm).1 |>.1
    have hrp : r < p := by
      have hp0 := hp.pos
      omega
    intro hd
    exact (not_le_of_gt hrp) (hmin.trans (Nat.minFac_le_of_dvd hr.two_le hd))

/-- The conditional prime-supported sieve is exactly `Q_p`, not merely a
superset of it. -/
lemma fareyLatePrimeSieve_siftedSum (n p : ℕ) (hn : 64 ≤ n) (heven : Even n)
    (hp : p.Prime) :
    (fareyLatePrimeSieve n p heven hp).siftedSum =
      (((Finset.Icc p n).filter (fun q => q.Prime ∧
        p * q ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3) ∧ (p * q).Coprime n ∧
        p ≤ (n - p * q).minFac)).card : ℝ) := by
  unfold fareyLatePrimeSieve
  rw [PrimePairSieve.imageSieve_siftedSum]
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
  ext q
  simp only [fareyLatePrimeSupport, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hpq, hqdiv⟩, hqprime, hpqI, hcop⟩, hwheel⟩
    exact ⟨⟨hpq, hqdiv.trans (Nat.div_le_self n p)⟩, hqprime, hpqI, hcop,
      (fareyLatePrimeWheel_coprime_iff n p q hn hp (Finset.mem_Icc.mpr hpqI) hcop).mp hwheel⟩
  · rintro ⟨⟨hpq, hqn⟩, hqprime, hpqI, hcop, hmin⟩
    have hpqn : p * q ≤ n := by
      have h := hpqI.2
      omega
    have hqdiv : q ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).2 (by
      simpa only [Nat.mul_comm] using hpqn)
    exact ⟨⟨⟨hpq, hqdiv⟩, hqprime, hpqI, hcop⟩,
      (fareyLatePrimeWheel_coprime_iff n p q hn hp (Finset.mem_Icc.mpr hpqI) hcop).mpr hmin⟩

/-- The remainder is precisely a prime-counting discrepancy in the divisibility
class `p * q ≡ n (mod d)`, with expected density `1 / φ(d)`. -/
lemma fareyLatePrimeSieve_rem (n p d : ℕ) (heven : Even n) (hp : p.Prime) :
    BoundingSieve.rem (s := fareyLatePrimeSieve n p heven hp) d =
      (((fareyLatePrimeSupport n p).filter (fun q => d ∣ n - p * q)).card : ℝ) -
        (d.totient : ℝ)⁻¹ * ((fareyLatePrimeSupport n p).card : ℝ) := by
  simp only [fareyLatePrimeSieve, PrimePairSieve.imageSieve_rem,
    fareyLatePrimeDensity_apply]

/-- The optimal Selberg upper bound for the exact prime-supported model.  No
bounded error envelope is imposed: the genuine `errSum` is retained.

Numerical caution: this conditional one-dimensional Selberg normalization is
not presently a viable route to the frozen constant.  With exact truncated
normalizers at `n = 10^8` and `z = (n/p)^(3/4)`, even undercounting prime masses
by truncating the prime table gives `2 * Σ |A_p| / G_p` about `3.844` times
`n / (log n)^2`.  The exact remainder interface below is therefore kept as a
research tool, not asserted to close the `7/4` budget. -/
lemma fareyLate_card_le_prime_selberg (n p z : ℕ) (hn : 64 ≤ n)
    (heven : Even n) (hp : p.Prime) (hz : 1 ≤ z) :
    (((Finset.Icc p n).filter (fun q => q.Prime ∧
      p * q ∈ Finset.Icc ((n + 2) / 3) ((2 * n) / 3) ∧ (p * q).Coprime n ∧
      p ≤ (n - p * q).minFac)).card : ℝ) ≤
      ((fareyLatePrimeSupport n p).card : ℝ) /
          SelbergOptimal.normalizer (fareyLatePrimeSieve n p heven hp) z +
        BoundingSieve.errSum (s := fareyLatePrimeSieve n p heven hp)
          (BoundingSieve.lambdaSquared
            (SelbergOptimal.optimalWeight (fareyLatePrimeSieve n p heven hp) z)) := by
  rw [← fareyLatePrimeSieve_siftedSum n p hn heven hp]
  exact SelbergOptimal.siftedSum_le _ hz

/-- The sharp normalized Selberg weight bound on the truncated support. -/
lemma fareyLate_abs_optimalWeight_le_one (s : BoundingSieve) {z d : ℕ}
    (hz : 1 ≤ z) (hd : d ∣ s.prodPrimes) (hdz : d ≤ z) :
    |SelbergOptimal.optimalWeight s z d| ≤ 1 := by
  rw [SelbergOptimal.optimalWeight_formula s z d hd]
  convert SelbergOptimal.abs_normalized_complement_le_one s hz hd using 1
  unfold SelbergOptimal.complementNormalizer
  congr 1
  ring

/-- The exact remainder sum is bounded by ordered pairs of truncated divisors.
This is the finite interface to which averaged prime-distribution estimates can
be applied, without imposing an elementary remainder envelope. -/
lemma fareyLatePrimeSieve_errSum_le_pair_sum (n p z : ℕ)
    (heven : Even n) (hp : p.Prime) (hz : 1 ≤ z) :
    let s := fareyLatePrimeSieve n p heven hp
    BoundingSieve.errSum (s := s) (BoundingSieve.lambdaSquared
      (SelbergOptimal.optimalWeight s z)) ≤
      ∑ a ∈ s.prodPrimes.divisors.filter (fun a => a ≤ z),
        ∑ b ∈ s.prodPrimes.divisors.filter (fun b => b ≤ z),
          |BoundingSieve.rem (s := s) (Nat.lcm a b)| := by
  dsimp only
  let s := fareyLatePrimeSieve n p heven hp
  let D := s.prodPrimes.divisors
  let Dz := D.filter (fun d => d ≤ z)
  calc
    _ ≤ ∑ a ∈ D, ∑ b ∈ D,
        |SelbergOptimal.optimalWeight s z a| * |SelbergOptimal.optimalWeight s z b| *
          |BoundingSieve.rem (s := s) (Nat.lcm a b)| :=
      SelbergError.errSum_lambdaSquared_le s _
    _ = ∑ a ∈ Dz, ∑ b ∈ D,
        |SelbergOptimal.optimalWeight s z a| * |SelbergOptimal.optimalWeight s z b| *
          |BoundingSieve.rem (s := s) (Nat.lcm a b)| := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a haD haDz
      have haz : z < a := by
        simpa only [Dz, Finset.mem_filter, haD, true_and, not_le] using haDz
      rw [SelbergOptimal.optimalWeight_eq_zero_of_lt s haz]
      simp
    _ = ∑ a ∈ Dz, ∑ b ∈ Dz,
        |SelbergOptimal.optimalWeight s z a| * |SelbergOptimal.optimalWeight s z b| *
          |BoundingSieve.rem (s := s) (Nat.lcm a b)| := by
      apply Finset.sum_congr rfl
      intro a ha
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b hbD hbDz
      have hbz : z < b := by
        simpa only [Dz, Finset.mem_filter, hbD, true_and, not_le] using hbDz
      rw [SelbergOptimal.optimalWeight_eq_zero_of_lt s hbz]
      simp
    _ ≤ ∑ a ∈ Dz, ∑ b ∈ Dz, |BoundingSieve.rem (s := s) (Nat.lcm a b)| := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have hwa := fareyLate_abs_optimalWeight_le_one s hz
        (Nat.dvd_of_mem_divisors ha'.1) ha'.2
      have hwb := fareyLate_abs_optimalWeight_le_one s hz
        (Nat.dvd_of_mem_divisors hb'.1) hb'.2
      calc
        _ ≤ 1 * 1 * |BoundingSieve.rem (s := s) (Nat.lcm a b)| := by
          gcongr
        _ = _ := by ring

end Conjectures.Goldbach
