import Init.Data.Nat.PowMod
import Init.Data.List.Nat.Range
import LLS.Nonresidue

namespace LLS

/-- Last candidate: the smaller of the largest nonzero representative and the squared bit length. -/
def nonresidueSearchBound (p : Nat) : Nat :=
  min (p - 1) ((p.log2 + 1) ^ 2)

/-- Euler's criterion using square-and-multiply modular exponentiation for a nonzero class. -/
def isNonresidue (p n : Nat) : Bool :=
  n % p != 0 && Nat.powMod n (p / 2) p != 1

/-- Search 2 through bound in ascending order, including both endpoints. -/
def findNonresidueUpTo (p bound : Nat) : Option Nat :=
  (List.range' 2 (bound - 1)).find? (isNonresidue p)

/-- Return the first quadratic nonresidue within the bit-length bound for a prime modulus. -/
def findNonresidue (p : Nat) : Option Nat :=
  findNonresidueUpTo p (nonresidueSearchBound p)

theorem isNonresidue_iff {p n : ℕ} (hp : p.Prime) :
    isNonresidue p n = true ↔ ¬ IsSquare (n : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  have hz : n % p = 0 ↔ (n : ZMod p) = 0 := by
    rw [← ZMod.val_natCast, ← (ZMod.val_injective p).eq_iff]
    simp
  have he : Nat.powMod n (p / 2) p = 1 ↔ (n : ZMod p) ^ (p / 2) = 1 := by
    rw [Nat.powMod_def, ← ZMod.val_natCast, ← (ZMod.val_injective p).eq_iff,
      ZMod.val_one, Nat.cast_pow]
  by_cases h : (n : ZMod p) = 0
  · simp [isNonresidue, hz.mpr h, h]
  · simp [isNonresidue, hz, he, h, ZMod.euler_criterion p h]

/-- A successful search returns precisely the least positive nonsquare in the interval. -/
theorem findNonresidueUpTo_eq_some_iff {p bound n : ℕ} (hp : p.Prime) :
    findNonresidueUpTo p bound = some n ↔
      2 ≤ n ∧ n ≤ bound ∧ ¬ IsSquare (n : ZMod p) ∧
        ∀ m, 2 ≤ m → m < n → IsSquare (m : ZMod p) := by
  classical
  simp only [findNonresidueUpTo, List.find?_range'_eq_some, List.mem_range'_1,
    Bool.not_eq_true', ← Bool.not_eq_true, isNonresidue_iff hp, not_not]
  grind

/-- Bounded-search completeness in both directions, including the empty interval. -/
theorem findNonresidueUpTo_isSome_iff {p bound : ℕ} (hp : p.Prime) :
    (findNonresidueUpTo p bound).isSome ↔
      ∃ n : ℕ, 2 ≤ n ∧ n ≤ bound ∧ ¬ IsSquare (n : ZMod p) := by
  simp only [findNonresidueUpTo, List.find?_isSome, List.mem_range'_1, isNonresidue_iff hp]
  grind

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

end LLS
