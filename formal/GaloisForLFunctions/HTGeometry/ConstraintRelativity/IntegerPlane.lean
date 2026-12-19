import GaloisForLFunctions.HTGeometry.ConstraintRelativity.PrimeLaw

/-!
# The planar trace

The trace of one coordinate on 0, 2, −2 is the unique monogenic order
with contacts 2, 4, 2. With successive contacts p and p² for a larger
prime, none of the orders is monogenic over the integers.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {p : ℕ} {D : Subalgebra ℤ (Fin 3 → ℤ)}

def planar := generated (triple (2 : ℤ) 2 0 1 (-1))

theorem planar_slope : GeneratesPairs (2 : ℤ) 2 (-1) := by
  rw [pair_units (by norm_num),Int.isUnit_iff,Int.isUnit_iff]
  norm_num

theorem planar_pairs : Pairs (2 : ℤ) 2 planar :=
  generates_iff.mpr planar_slope

theorem planar_test (x u v : ℤ) :
    triple (2 : ℤ) 2 x u v ∈ planar ↔ (2 : ℤ) ∣ v+u := by
  rw [planar,normalized_law planar_slope,law_triple,least_domain (by norm_num),
    Ideal.mem_span_singleton,neg_one_mul,sub_neg_eq_add]

theorem transfer_outside : triple (2 : ℤ) 2 0 1 0 ∉ planar := by
  rw [planar_test]
  norm_num

theorem monogenic_prime (hp : p.Prime) (h : Pairs (p : ℤ) p D) :
    Monogenic D ↔ p = 2 ∧ D = planar := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨s,hs⟩ := normalize_generator h
    rw [hs] at h
    have h₁ := hp.two_le
    have hn := (Nat.prime_iff_prime_int.mp hp).ne_zero
    have h₂ := (pair_units (mul_ne_zero hn hn)).mp (generates_iff.mp h)
    rw [Int.isUnit_iff,Int.isUnit_iff] at h₂
    obtain ⟨hs₁,hs₂⟩ := h₂
    rcases hs₁ with rfl|rfl
    · rw [mul_one] at hs₂
      omega
    rw [mul_neg_one] at hs₂
    have he : p = 2 := by omega
    subst p
    exact ⟨rfl,hs⟩
  rintro ⟨_,rfl⟩
  exact ⟨_,rfl⟩

theorem two_choices :
    Pairs (2 : ℤ) 2 D ↔ D = law (valid_top 2 2 0) ∨ D = planar := by
  refine ⟨fun h => ?_,?_⟩
  · let f := atPrime Nat.prime_two
    obtain ⟨q,hq⟩ := f.surjective ⟨D,h⟩
    obtain ⟨r,hr⟩ := f.surjective ⟨planar,planar_pairs⟩
    have hq' : (f q).val = D := congrArg Subtype.val hq
    have hr' : (f r).val = planar := congrArg Subtype.val hr
    have hn : r ≠ 0 := by
      rw [ne_eq,← atPrime_transfer Nat.prime_two]
      change triple (2 : ℤ) 2 0 1 0 ∉ (f r).val
      rw [hr']
      exact transfer_outside
    by_cases hz : q = 0
    · left
      rw [test_maximal h,← hq']
      exact (atPrime_transfer Nat.prime_two q).mpr hz
    have he : q = r := by fin_cases q <;> fin_cases r <;> first | rfl | contradiction
    exact Or.inr (hq'.symm.trans (he.symm ▸ hr'))
  · rintro (rfl|rfl)
    · exact law_pairs _
    exact planar_pairs

end
end HTGeometry.ConstraintRelativity.ThreeBranches
