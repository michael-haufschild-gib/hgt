import GaloisForLFunctions.HTGeometry.ConstraintRelativity.TwoSiteDetermination

/-!
# Minimum joint dimension over a fixed two-site observation

Every joint law mapping onto the congruent pairs has dimension at
least dim R + dim I. Equality holds exactly when that pair determines
all sites. At equality every pair identifies the abstract algebra
with R ×_{R/I} R. The positions of the other sites still vary.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Configuration
open Module RelativeDuality Continuation
noncomputable section
variable {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]
  {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)]
  {A L H : Subalgebra k B} {π : (i : ι) → B →ₐ[k] D i}

namespace Pairs
variable {R : Type*} [CommRing R] {I : Ideal R} {A : Subalgebra R (ι → R)}
  {o e l i j : ι} {p q : ι → End R I}


/-- The common algebra read by any pair. -/
def matching (I : Ideal R) : Subalgebra R (R × R) where
  carrier := {x | x.2 - x.1 ∈ I}
  zero_mem' := by change (0 : R) - 0 ∈ I;rw [sub_zero];exact I.zero_mem
  one_mem' := by change (1 : R) - 1 ∈ I;rw [sub_self];exact I.zero_mem
  algebraMap_mem' x := by change x - x ∈ I;rw [sub_self];exact I.zero_mem
  add_mem' := by
    intro a b ha hb
    change a.2+b.2-(a.1+b.1) ∈ I
    rw [add_sub_add_comm]
    exact I.add_mem ha hb
  mul_mem' := by
    intro a b ha hb
    change a.2*b.2-a.1*b.1 ∈ I
    rw [show a.2*b.2-a.1*b.1 = a.2*(b.2-b.1)+(a.2-a.1)*b.1 by ring]
    exact I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_right _ ha)

def two (h : SamePairs I A) (hne : i ≠ j) : A →ₐ[R] matching I where
  toFun a := ⟨(a.val i,a.val j),(h i j hne _ _).mp ⟨a.val,a.property,rfl,rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem two_onto (h : SamePairs I A) (hne : i ≠ j) : Function.Surjective (two h hne) := by
  rintro ⟨⟨x,y⟩,hxy⟩
  obtain ⟨a,ha,ho,he⟩ := (h i j hne x y).mpr hxy
  exact ⟨⟨a,ha⟩,Subtype.ext (Prod.ext ho he)⟩

theorem two_injective (h : SamePairs I A) (hne : i ≠ j) :
    Function.Injective (two h hne) ↔ Determines A i j := by
  constructor
  · intro ht a ha hi hj
    have he : two h hne ⟨a,ha⟩ = two h hne 0 := Subtype.ext (Prod.ext hi hj)
    exact congrArg Subtype.val (ht he)
  · intro ht a b he
    have hv := congrArg Subtype.val he
    exact Subtype.ext (ext ht a.property b.property (congrArg Prod.fst hv) (congrArg Prod.snd hv))

def pairEquiv (h : SamePairs I A) (hne : i ≠ j) (ht : Determines A i j) :
    A ≃ₐ[R] matching I :=
  AlgEquiv.ofBijective (two h hne) ⟨(two_injective h hne).mpr ht,two_onto h hne⟩

/-- The value at the first site and the increment to the second. -/
def increment (I : Ideal R) : matching I ≃ₗ[R] R × I where
  toFun a := (a.val.1,⟨a.val.2-a.val.1,a.property⟩)
  invFun b := ⟨(b.1,b.2.val+b.1),by
    change b.2.val+b.1-b.1 ∈ I
    rw [add_sub_cancel_right]
    exact b.2.property⟩
  left_inv a := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
  right_inv b := Prod.ext rfl (Subtype.ext (add_sub_cancel_right _ _))
  map_add' a b := Prod.ext rfl (Subtype.ext (add_sub_add_comm _ _ _ _))
  map_smul' c a := Prod.ext rfl (Subtype.ext (smul_sub c _ _).symm)

variable (k) [Algebra k R] [FiniteDimensional k R] [Fintype ι]

omit [Fintype ι] in
theorem matching_size (I : Ideal R) :
    finrank k (matching I) = finrank k R + finrank k I := by
  haveI : FiniteDimensional k I := inferInstanceAs (FiniteDimensional k (I.restrictScalars k))
  rw [((increment I).restrictScalars k).finrank_eq,Module.finrank_prod]

theorem lower (h : SamePairs I A) (hne : i ≠ j) :
    finrank k R + finrank k I ≤ finrank k A := by
  haveI : FiniteDimensional k A := inferInstanceAs (FiniteDimensional k (A.restrictScalars k))
  rw [← matching_size k]
  exact LinearMap.finrank_le_finrank_of_surjective
    (f := (two h hne).toLinearMap.restrictScalars k) (two_onto h hne)

theorem at_minimum (h : SamePairs I A) (hne : i ≠ j) :
    finrank k A = finrank k R + finrank k I ↔ Determines A i j := by
  haveI : FiniteDimensional k A := inferInstanceAs (FiniteDimensional k (A.restrictScalars k))
  haveI : FiniteDimensional k (matching I) := inferInstanceAs
    (FiniteDimensional k ((matching I).restrictScalars k))
  rw [← matching_size k,← two_injective h hne]
  constructor
  · intro hm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (two h hne).toLinearMap.restrictScalars k) hm).mpr (two_onto h hne)
  · intro ht
    exact ((pairEquiv h hne ((two_injective h hne).mp ht)).toLinearEquiv.restrictScalars k).finrank_eq

theorem minimum_class (hne : o ≠ e) (ho : o ≠ l) (he : e ≠ l) :
    SamePairs I A ∧ finrank k A = finrank k R + finrank k I ↔
      ∃ (h : SquareZero I), ∃! p : ι → End R I, Normal p o e ∧ A = law h p := by
  rw [← classification hne ho he]
  exact and_congr_right fun h => at_minimum k h hne

end Pairs

end
end HTGeometry.ConstraintRelativity.Detector.Configuration
