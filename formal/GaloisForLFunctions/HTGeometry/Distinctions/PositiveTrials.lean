import GaloisForLFunctions.HTGeometry.Distinctions.MinimalPositiveSupports

/-!
# A group-independent finite test for monotone support constraints

Every nonzero nonnegative solution contains the support of a
positive integer solution from a finite list depending on the
equations alone. Conversely, multiply any such integer table by
a positive weight in the group to recover its support.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Balance

open Finset

variable {J K R : Type*} [Fintype J] [AddCommGroup R] {A : K → J → ℤ}
  {x z : J → R} {y : J → ℤ} {i j : J} {k : K}

variable [Fintype K]

def probes (A : K → J → ℤ) : Finset (J → ℤ) :=
  let u := trials A (Nat.card J)
  u ∪ u.image Neg.neg

def Qualifies (A : K → J → ℤ) (w : J → ℤ) :=
  Balanced A w ∧ (∀ j, 0 ≤ w j) ∧ (used w).Nonempty

omit [Fintype K] in
theorem Balanced.negative (s : Balanced A y) : Balanced A (-y) := by
  intro k
  have e : test (A k) (-y) = -test (A k) y := by
    simp only [test,Pi.neg_apply,smul_neg,sum_neg_distrib]
  rw [e,s,neg_zero]

omit [Fintype J] in
theorem used_negative (y : J → ℤ) : used (-y) = used y :=
  Set.ext fun _ => neg_ne_zero

variable [LinearOrder R] [IsOrderedAddMonoid R]

theorem Ray.probe (h : Ray A x) : ∃ y ∈ probes A, Qualifies A y ∧ used y = used x := by
  obtain ⟨y,t,s,u,l⟩ := signed_trial h.1 h.2.1 h.2.2.1 (Set.ncard_le_card _)
  obtain ⟨j,b⟩ := u
  rcases lt_or_gt_of_ne (show y j ≠ 0 from b) with e|e
  · have m : used (-y) ⊆ used x := by rw [used_negative]; exact l
    have p : ∃ i, 0 < (-y) i := ⟨j,neg_pos.mpr e⟩
    obtain ⟨q,r⟩ := h.full_support s.negative m p
    exact ⟨_,mem_union.mpr (Or.inr (mem_image_of_mem Neg.neg t)),
      ⟨s.negative,q,by rw [r]; exact h.2.2.1⟩,r⟩
  obtain ⟨q,r⟩ := h.full_support s l ⟨j,e⟩
  exact ⟨_,mem_union.mpr (Or.inl t),⟨s,q,⟨j,b⟩⟩,r⟩

theorem positive_probe (s : Balanced A x) (p : ∀ i, 0 ≤ x i) (u : (used x).Nonempty) :
    ∃ y ∈ probes A, Qualifies A y ∧ used y ⊆ used x := by
  obtain ⟨z,h,l⟩ := minimal_support s p u
  obtain ⟨y,d,q,t⟩ := h.probe
  exact ⟨_,d,q,t.le.trans l⟩

omit [Fintype K] in
theorem Qualifies.realize [Nontrivial R] (q : Qualifies A y) :
    ∃ x : J → R, Balanced A x ∧ (∀ i, 0 ≤ x i) ∧ used x = used y := by
  obtain ⟨r,p⟩ := exists_gt (0 : R)
  refine ⟨_,q.1.replace_unit r,fun i => zsmul_nonneg p.le (q.2.1 i),Set.ext fun i => ?_⟩
  change y i • r ≠ 0 ↔ y i ≠ 0
  exact ⟨fun t e => t (by rw [e,zero_smul]),
    fun e => (zsmul_pos p (lt_of_le_of_ne (q.2.1 i) (Ne.symm e))).ne'⟩

theorem finite_test [Nontrivial R] (A : K → J → ℤ) (D : Set J) :
    (∃ x : J → R, Balanced A x ∧ (∀ i, 0 ≤ x i) ∧ (used x).Nonempty ∧ used x ⊆ D) ↔
    ∃ y ∈ probes A, Qualifies A y ∧ used y ⊆ D := by
  constructor
  · rintro ⟨x,s,p,u,d⟩
    obtain ⟨y,t,q,l⟩ := positive_probe s p u
    exact ⟨y,t,q,l.trans d⟩
  rintro ⟨y,_,q,l⟩
  obtain ⟨x,s,p,e⟩ := q.realize (R := R)
  exact ⟨x,s,p,e.symm ▸ q.2.2,e.le.trans l⟩

#print axioms Ray.probe
#print axioms positive_probe
#print axioms Qualifies.realize
#print axioms finite_test

end Balance

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
