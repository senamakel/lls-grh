import LLS.Nonresidue

/-!
# Executable search for the least quadratic non-residue

For a prime modulus, Euler's criterion identifies the nonsquares. The search checks candidates
in increasing order and stops at the first match. Under GRH, Corollary 1.2 supplies a witness
within the squared bit-length bound for primes at least five. The case of three is computed.
-/

namespace LLS

/-- Cap the squared bit length at the largest nonzero representative. -/
def nonresidueSearchBound (p : ℕ) : ℕ :=
  min (p - 1) ((p.log2 + 1) ^ 2)

/-- For prime `p`, test for a nonsquare modulo `p` by square-and-multiply modular exponentiation. -/
def isNonresidue (p n : ℕ) : Bool :=
  n % p != 0 && Nat.powMod n (p / 2) p != 1

private def searchFrom (p start : ℕ) : ℕ → Option ℕ
  | 0 => none
  | count + 1 =>
    if isNonresidue p start then some start else searchFrom p (start + 1) count

/-- Search from two through `bound` in ascending order, including both endpoints. -/
def findNonresidueUpTo (p bound : ℕ) : Option ℕ :=
  searchFrom p 2 (bound - 1)

/-- Return the first quadratic non-residue within the squared bit-length bound for a prime modulus. -/
def findNonresidue (p : ℕ) : Option ℕ :=
  findNonresidueUpTo p (nonresidueSearchBound p)

theorem isNonresidue_iff {p n : ℕ} (hp : p.Prime) :
    isNonresidue p n = true ↔ ¬ IsSquare (n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hz : n % p = 0 ↔ (n : ZMod p) = 0 := by
    rw [← ZMod.val_natCast, ← (ZMod.val_injective p).eq_iff]
    simp
  have he : Nat.powMod n (p / 2) p = 1 ↔ (n : ZMod p) ^ (p / 2) = 1 := by
    rw [Nat.powMod_def, ← ZMod.val_natCast, ← (ZMod.val_injective p).eq_iff,
      ZMod.val_one, Nat.cast_pow]
  by_cases h : (n : ZMod p) = 0
  · simp [isNonresidue, hz.mpr h, h]
  · simp [isNonresidue, hz, he, h, ZMod.euler_criterion p h]

private theorem searchFrom_eq_find? (p start count : ℕ) :
    searchFrom p start count = (List.range' start count).find? (isNonresidue p) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    cases h : isNonresidue p start <;> simp [searchFrom, List.range'_succ, h, ih]

/-- A successful search returns precisely the least positive nonsquare in the interval. -/
theorem findNonresidueUpTo_eq_some_iff {p bound n : ℕ} (hp : p.Prime) :
    findNonresidueUpTo p bound = some n ↔
      2 ≤ n ∧ n ≤ bound ∧ ¬ IsSquare (n : ZMod p) ∧
        ∀ m, 2 ≤ m → m < n → IsSquare (m : ZMod p) := by
  classical
  simp only [findNonresidueUpTo, searchFrom_eq_find?, List.find?_range'_eq_some, List.mem_range'_1,
    Bool.not_eq_true', ← Bool.not_eq_true, isNonresidue_iff hp, not_not]
  grind

/-- Bounded-search completeness in both directions, including the empty interval. -/
theorem findNonresidueUpTo_isSome_iff {p bound : ℕ} (hp : p.Prime) :
    (findNonresidueUpTo p bound).isSome ↔
      ∃ n : ℕ, 2 ≤ n ∧ n ≤ bound ∧ ¬ IsSquare (n : ZMod p) := by
  simp only [findNonresidueUpTo, searchFrom_eq_find?, List.find?_isSome, List.mem_range'_1,
    isNonresidue_iff hp]
  grind

/-- A successful search, even with an arbitrary upper bound, returns the least nonsquare.
Its canonical representative is prime because a product of squares is a square. -/
theorem findNonresidueUpTo_spec {p bound n : ℕ} (hp : p.Prime)
    (hn : findNonresidueUpTo p bound = some n) :
    2 ≤ n ∧ n ≤ bound ∧ n < p ∧ n.Prime ∧
      ¬ IsSquare (n : ZMod p) ∧ ∀ m < n, IsSquare (m : ZMod p) := by
  obtain ⟨hn₂, hb, hns, hmin⟩ := (findNonresidueUpTo_eq_some_iff hp).mp hn
  have hall (m : ℕ) (hm : m < n) : IsSquare (m : ZMod p) := by
    by_cases h : 2 ≤ m
    · exact hmin m h hm
    · interval_cases m <;> simp
  have hlt : n < p := by
    by_contra! h
    have hrep := hall (n % p) ((Nat.mod_lt _ hp.pos).trans_le h)
    exact hns (by simpa only [ZMod.natCast_mod] using hrep)
  refine ⟨hn₂, hb, hlt, Nat.prime_iff_not_exists_mul_eq.mpr ⟨hn₂, ?_⟩, hns, hall⟩
  rintro ⟨a, b, ha, hb', rfl⟩
  exact hns (by simpa using (hall a ha).mul (hall b hb'))

/-- For a prime modulus, the output is the least nonsquare among all natural numbers,
and lies within the search bound. -/
theorem findNonresidue_eq_some_iff {p n : ℕ} (hp : p.Prime) :
    findNonresidue p = some n ↔
      n ≤ nonresidueSearchBound p ∧ ¬ IsSquare (n : ZMod p) ∧
        ∀ m < n, IsSquare (m : ZMod p) := by
  constructor
  · intro hn
    obtain ⟨_, hb, _, _, hns, hmin⟩ := findNonresidueUpTo_spec hp hn
    exact ⟨hb, hns, hmin⟩
  · rintro ⟨hb, hns, hmin⟩
    apply (findNonresidueUpTo_eq_some_iff hp).mpr
    refine ⟨?_, hb, hns, fun m _ hm ↦ hmin m hm⟩
    by_contra! h
    interval_cases n <;> simp at hns

theorem log_sq_le_sq_bitLength {p : ℕ} (hp : 0 < p) :
    Real.log p ^ 2 ≤ ((p.log2 + 1 : ℕ) : ℝ) ^ 2 := by
  let k := p.log2 + 1
  have hpow : (p : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_log2_self.le
  have hlog := Real.log_le_log (by exact_mod_cast hp) hpow
  rw [Real.log_pow] at hlog
  have htwo : Real.log 2 ≤ 1 := by
    calc Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
         _ = 1 := by norm_num
  have h : Real.log p ≤ (k : ℝ) := by
    exact hlog.trans (by simpa using mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg k))
  have hpos := Real.log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ p)
  exact pow_le_pow_left₀ hpos h 2

theorem findNonresidue_three : findNonresidue 3 = some 2 := by decide

#guard findNonresidueUpTo 3 1 == none
#guard findNonresidueUpTo 23 4 == none
#guard findNonresidueUpTo 23 5 == some 5

/-- The bounded search succeeds for every odd prime given Corollary 1.2. -/
theorem findNonresidue_succeeds
    (existsBelowLogSq : LeastNonresidueBelowLogSq)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) : (findNonresidue p).isSome := by
  by_cases h3 : p = 3
  · subst p
    simp [findNonresidue_three]
  obtain ⟨k, hk⟩ := hodd
  have hp2 := hp.two_le
  obtain ⟨n, _, hlog, hns⟩ := existsBelowLogSq p hp (by omega)
  apply (findNonresidueUpTo_isSome_iff hp).2
  -- Reduce the witness to its canonical representative before applying the cap at p - 1.
  have hrep : ¬ IsSquare (((n % p : ℕ) : ZMod p)) := by
    simpa only [ZMod.natCast_mod] using hns
  have hlow : 2 ≤ n % p := by
    by_contra! h
    interval_cases n % p <;> simp at hrep
  have hbit : n ≤ (p.log2 + 1) ^ 2 := by
    exact_mod_cast hlog.trans (log_sq_le_sq_bitLength hp.pos)
  have hlt := Nat.mod_lt n hp.pos
  exact ⟨n % p, hlow, le_min (by omega) ((Nat.mod_le n p).trans hbit), hrep⟩

/-- Under GRH, the bounded search succeeds for every odd prime. -/
theorem findNonresidue_succeeds_of_GRH
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) : (findNonresidue p).isSome :=
  findNonresidue_succeeds (leastNonresidueBelowLogSq_of_GRH hGRH) hp hodd

/-- Under GRH, the finder returns a prime representative of the least nonsquare for every odd prime. -/
theorem findNonresidue_spec_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∃ n : ℕ, findNonresidue p = some n ∧ 2 ≤ n ∧ n < p ∧ n.Prime ∧
      ¬ IsSquare (n : ZMod p) ∧ ∀ m < n, IsSquare (m : ZMod p) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (findNonresidue_succeeds_of_GRH hGRH hp hodd)
  obtain ⟨h₂, _, hlt, hprime, hns, hmin⟩ := findNonresidueUpTo_spec hp hn
  exact ⟨n, hn, h₂, hlt, hprime, hns, hmin⟩

end LLS
