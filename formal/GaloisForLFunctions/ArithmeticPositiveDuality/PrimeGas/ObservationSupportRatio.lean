import Mathlib.Data.Nat.Totient
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.Associated

/-!
# The prime support visible in a change of totient ratio

For a finite set of primes the ratio of the products of p-1 and p
determines that set. Its reciprocal is an integer only for the empty
set, the singleton 2, or the pair 2 and 3. In passing from b to ab the
change in the totient ratio sees just the primes of a absent from b.
-/

open Finset

namespace GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition

def supportChange (a b : ℕ+) := a.val.primeFactors \ b.val.primeFactors

namespace SupportRatio

def Primes (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p
def bases (s : Finset ℕ) := ∏ p ∈ s, p
def reduced (s : Finset ℕ) := ∏ p ∈ s, (p - 1)

variable {s t : Finset ℕ} {p c : ℕ}

theorem change_primes (a b : ℕ+) : Primes (supportChange a b) :=
  fun _ hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1

theorem Primes.bases_pos (h : Primes s) : 0 < bases s :=
  Finset.prod_pos fun p hp => (h p hp).pos

theorem Primes.reduced_pos (h : Primes s) : 0 < reduced s :=
  Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (h p hp).one_lt

theorem Primes.erase (h : Primes s) (a : ℕ) : Primes (s.erase a) :=
  fun p hp => h p (mem_of_mem_erase hp)

private theorem divides (h : Primes s) (pr : p.Prime) (d : p ∣ bases s) : p ∈ s := by
  obtain ⟨q, hq, k⟩ := pr.prime.exists_mem_finset_dvd d
  have eq := ((h q hq).eq_one_or_self_of_dvd p k).resolve_left pr.ne_one
  exact eq.symm ▸ hq

/-- The largest prime on either side of a ratio identity must occur on both sides. -/
private theorem transfer (h : Primes s) (g : Primes t)
    (e : bases s * reduced t = bases t * reduced s)
    (hp : p ∈ s) (top : ∀ q ∈ s, q ≤ p) : p ∈ t := by
  have d : p ∣ bases s := dvd_prod_of_mem (fun i => i) hp
  have k : p ∣ bases t * reduced s := e ▸ dvd_mul_of_dvd_left d _
  rcases (h _ hp).dvd_mul.mp k with dt | ds
  · exact divides g (h _ hp) dt
  obtain ⟨q, hq, pq⟩ := (h _ hp).prime.exists_mem_finset_dvd ds
  have lo := Nat.le_of_dvd (Nat.sub_pos_of_lt (h _ hq).one_lt) pq
  have hi := top q hq
  have pp := (h _ hp).pos
  omega

theorem ratio_injective (h : Primes s) (g : Primes t)
    (e : bases s * reduced t = bases t * reduced s) : s = t := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases empty : s ∪ t = ∅
    · exact (union_eq_empty.mp empty).1.trans (union_eq_empty.mp empty).2.symm
    have ne := nonempty_iff_ne_empty.mpr empty
    let q := (s ∪ t).max' ne
    have l (i : ℕ) (hi : i ∈ s) : i ≤ q := le_max' _ _ (mem_union.mpr (Or.inl hi))
    have r (i : ℕ) (hi : i ∈ t) : i ≤ q := le_max' _ _ (mem_union.mpr (Or.inr hi))
    have both : q ∈ s ∧ q ∈ t := by
      rcases mem_union.mp (max'_mem _ ne) with hs | ht
      · exact ⟨hs, transfer h g e hs l⟩
      · exact ⟨transfer g h e.symm ht r, ht⟩
    have pp := h q both.1
    have small : bases (s.erase q) * reduced (t.erase q) =
        bases (t.erase q) * reduced (s.erase q) := by
      apply Nat.mul_left_cancel (Nat.mul_pos pp.pos (Nat.sub_pos_of_lt pp.one_lt))
      rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm q (q - 1) (bases (t.erase q))]
      unfold bases reduced
      rw [mul_prod_erase _ (fun i => i) both.1, mul_prod_erase _ (fun i => i - 1) both.2,
        mul_prod_erase _ (fun i => i) both.2, mul_prod_erase _ (fun i => i - 1) both.1]
      exact e
    have same := ih _ (erase_ssubset both.1) (h.erase q) (g.erase q) small
    exact (insert_erase both.1).symm.trans ((congrArg (insert q) same).trans (insert_erase both.2))

private theorem even_reduced (h : Primes s) (two : 2 ∉ s) (ne : s.Nonempty) :
    2 ∣ reduced s := by
  obtain ⟨q, hq⟩ := ne
  have odd := (h _ hq).even_sub_one (fun e => two (e ▸ hq))
  exact dvd_trans (even_iff_two_dvd.mp odd) (dvd_prod_of_mem (fun i => i - 1) hq)

/-- After removing 2, the remaining primes are odd. Two of them would put
two factors of 2 in the reduced product. -/
private theorem odd_case (h : Primes s) (two : 2 ∉ s)
    (e : c * reduced s = 2 * bases s) : (s = ∅ ∧ c = 2) ∨ (s = {3} ∧ c = 3) := by
  by_cases empty : s = ∅
  · exact Or.inl ⟨empty, by simpa only [empty, bases, reduced, prod_empty, mul_one] using e⟩
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr empty
  have ne : q ≠ 2 := fun e => two (e ▸ hq)
  have even := even_iff_two_dvd.mp ((h _ hq).even_sub_one ne)
  have singleton : s.erase q = ∅ := by
    by_contra more
    have d := even_reduced (h.erase q) (fun p => two (mem_of_mem_erase p))
      (nonempty_iff_ne_empty.mpr more)
    have four : 2 * 2 ∣ reduced s := by
      unfold reduced
      rw [← mul_prod_erase s (fun i => i - 1) hq]
      exact Nat.mul_dvd_mul even d
    have k : 2*2 ∣ 2 * bases s := by rw [← e]; exact dvd_mul_of_dvd_right four _
    exact two (divides h Nat.prime_two (Nat.dvd_of_mul_dvd_mul_left (by decide) k))
  have eq : s = {q} := by rw [← insert_erase hq, singleton]; rfl
  rw [eq, bases, reduced, prod_singleton, prod_singleton] at e
  have d : q-1 ∣ 2*q := by rw [← e]; exact Nat.dvd_mul_left _ _
  have q2 := (h _ hq).two_le
  have small : q-1 ∣ 2 := by
    have dvd := Nat.dvd_sub d (Nat.dvd_mul_left (q - 1) 2)
    rwa [show 2*q - 2*(q-1) = 2 by omega] at dvd
  have lo := Nat.le_of_dvd (by decide : 0 < 2) small
  have q3 : q = 3 := by omega
  rw [q3] at eq e
  exact Or.inr ⟨eq, by omega⟩

theorem integral_iff (h : Primes s) :
    c * reduced s = bases s ↔
      (s = ∅ ∧ c = 1) ∨ (s = {2} ∧ c = 2) ∨ (s = {2,3} ∧ c = 3) := by
  constructor
  · intro e
    by_cases ht : 2 ∈ s
    · have reducedEq : reduced s = reduced (s.erase 2) := by
        unfold reduced
        rw [← mul_prod_erase s (fun i => i - 1) ht, show 2-1 = (1 : ℕ) by rfl, one_mul]
      have baseEq : bases s = 2 * bases (s.erase 2) := (mul_prod_erase s (fun i => i) ht).symm
      rw [reducedEq, baseEq] at e
      rcases odd_case (h.erase 2) (notMem_erase _ _) e with ⟨eq, v⟩ | ⟨eq, v⟩
      · exact Or.inr (Or.inl ⟨by rw [← insert_erase ht, eq]; rfl, v⟩)
      · exact Or.inr (Or.inr ⟨by rw [← insert_erase ht, eq], v⟩)
    · have z : s = ∅ := by
        by_contra ne
        have d := even_reduced h ht (nonempty_iff_ne_empty.mpr ne)
        exact ht (divides h Nat.prime_two (by rw [← e]; exact dvd_mul_of_dvd_right d _))
      exact Or.inl ⟨z, by simpa only [z, reduced, bases, prod_empty, mul_one] using e⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [reduced, bases]

/-- The cancellation identity for two nested supports. -/
theorem totient_change (a b : ℕ+) :
    (a*b).val.totient * bases (supportChange a b) =
      a.val * b.val.totient * reduced (supportChange a b) := by
  let u := supportChange a b
  let v := b.val.primeFactors
  have vpos : 0 < bases v := Primes.bases_pos (fun _ h => Nat.prime_of_mem_primeFactors h)
  have union : (a*b).val.primeFactors = u ∪ v := by
    rw [PNat.mul_coe, Nat.primeFactors_mul a.ne_zero b.ne_zero]
    exact sdiff_union_self_eq_union.symm
  have dis : Disjoint u v := sdiff_disjoint
  have eq := Nat.totient_mul_prod_primeFactors (a*b).val
  rw [union, prod_union dis, prod_union dis] at eq
  have eb : b.val.totient * bases v = b.val * reduced v :=
    Nat.totient_mul_prod_primeFactors _
  apply Nat.mul_right_cancel vpos
  change (a*b).val.totient * bases u * bases v = a.val * b.val.totient * reduced u * bases v
  calc
    _ = (a*b).val * (reduced u * reduced v) := (mul_assoc _ _ _).trans eq
    _ = a.val * (b.val * reduced v) * reduced u := by
      rw [PNat.mul_coe, mul_comm (reduced u), ← mul_assoc, mul_assoc a.val b.val]
    _ = _ := by rw [← eb, ← mul_assoc, mul_right_comm (a.val * b.val.totient)]

#print axioms ratio_injective
#print axioms integral_iff
#print axioms totient_change

end SupportRatio
end GaloisForLFunctions.ArithmeticPositiveDuality.PrimeGas.ObservationComposition
