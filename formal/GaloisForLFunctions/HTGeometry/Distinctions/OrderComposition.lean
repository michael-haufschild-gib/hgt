import GaloisForLFunctions.HTGeometry.Distinctions.OrderIncidence

/-!
# The order on complete families of visible changes

The full space of experiments is the order of sets of nonzero
changes whose complements are closed under composition. We work
with this concrete representation and keep the connection to the
original experiment on reports.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I J : Type*} {C P Q M N : Set (Set I)} {B : Set (Set J)}
  {S T D E : Set I} {p q : Bit I}

abbrev Change (I : Type*) := ↥(evenFinite I)

namespace Change

instance : Zero (Change I) := ⟨⟨∅,(evenLinear I).1⟩⟩
instance : Add (Change I) :=
  ⟨fun x y => ⟨_,(evenLinear I).2 x.property y.property⟩⟩
instance : Neg (Change I) := ⟨id⟩

theorem add_val (x y : Change I) : (x+y).val = toggle x.val y.val := rfl

theorem twice (x : Change I) : x+x = 0 := Subtype.ext (toggle_same _)

instance : AddCommGroup (Change I) where
  zero_add _ := Subtype.ext (zero_toggle _)
  add_zero _ := Subtype.ext (toggle_zero _)
  add_assoc _ _ _ := Subtype.ext (toggle_assoc _ _ _)
  add_comm _ _ := Subtype.ext (toggle_commute _ _)
  neg_add_cancel := twice
  nsmul := nsmulRec
  zsmul := zsmulRec

def link (i j : I) : Change I := ⟨_,((orth_pair Set.univ i j).mpr rfl).1⟩

theorem link_self (i : I) : link i i = 0 := Subtype.ext (toggle_same _)

theorem link_add (i j k : I) : link i j + link j k = link i k :=
  Subtype.ext (join_diff _ _ _)

theorem link_val {i j : I} (n : i ≠ j) : (link i j).val = {i,j} := Maps.singleton_sum n

/-- Atomic questions suffice to read addition of any two points. -/
theorem composition (h : Completes C) (a : C.Nonempty) (x y z : Change I) :
    x+y = z ↔ ∀ M, Irreducible C M →
      (M ⊆ zone z.val ↔ (M ⊆ zone x.val ↔ M ⊆ zone y.val)) := by
  constructor
  · rintro rfl M m
    obtain ⟨p,rfl,_⟩ := (recover_question h a).mp (.inr m)
    rw [read_response,read_response,read_response,add_val,
      response_change p x.property y.property]
    tauto
  intro w
  apply Subtype.ext
  apply (separate_changes (x+y).property z.property).mpr
  intro p
  by_cases k : p = 0
  · rw [k,response_zero]
    exact iff_of_false (fun t => t.elim) (fun t => t.elim)
  have t := w _ ((minimal_response h a p).mpr k)
  rw [read_response,read_response,read_response] at t
  rw [add_val,response_change p x.property y.property]
  tauto

end Change

def Families (I : Type*) :=
  {U : Set (Change I) | 0 ∉ U ∧ ∀ x ∉ U, ∀ y ∉ U, x+y ∉ U}

def toChanges (M : Set (Set I)) := {x : Change I | x.val ∈ M}

theorem change_legal (K : Set (Set I)) (k : legal K) :
    toChanges (evenFinite I \ K) ∈ Families I := by
  have e (x : Change I) : x ∉ toChanges (evenFinite I \ K) ↔ x.val ∈ K :=
    ⟨fun t => by_contra fun n => t ⟨x.property,n⟩,fun w v => v.2 w⟩
  exact ⟨(e _).mpr k.1.1,fun _ x _ y => (e _).mpr (k.1.2 ((e _).mp x) ((e _).mp y))⟩

theorem legal_change (U : Set (Change I)) (k : U ∈ Families I) :
    ∃ K, legal K ∧ toChanges (evenFinite I \ K) = U := by
  let K := (Subtype.val : Change I → Set I) '' Uᶜ
  have t (x : Change I) : x.val ∈ K ↔ x ∉ U :=
    ⟨fun ⟨_,h,e⟩ => (Subtype.ext e) ▸ h,fun n => ⟨x,n,rfl⟩⟩
  refine ⟨K,⟨⟨(t 0).mpr k.1,?_⟩,?_⟩,?_⟩
  · rintro _ _ ⟨x,i,rfl⟩ ⟨y,j,rfl⟩
    exact (t (x+y)).mpr (k.2 _ i _ j)
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  ext x
  exact (and_iff_right x.property).trans ((not_congr (t x)).trans not_not)

theorem toChanges_le (h : Completes C) (a : C.Nonempty) (u : M ∈ Catalog C) :
    toChanges M ⊆ toChanges N ↔ M ⊆ N :=
  ⟨fun t D d => @t ⟨D,(in_bounds h a u).1 d⟩ d,fun k _ w => k w⟩

def changeOrder (h : Completes C) (a : C.Nonempty) : ↥(Catalog C) ≃o ↥(Families I) := by
  let f : ↥(Catalog C) → ↥(Families I) := fun m => ⟨toChanges m.val,by
    obtain ⟨K,k,t,s⟩ := (classification h a).mp m.property
    rw [s]; exact change_legal _ ⟨k,t⟩⟩
  have l (m n) : f m ≤ f n ↔ m ≤ n := toChanges_le h a m.property
  exact OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff f l) (by
    intro U
    obtain ⟨K,k,t⟩ := legal_change _ U.property
    exact ⟨⟨_,of_legal h a k⟩,Subtype.ext t⟩)

#print axioms Change.twice
#print axioms Change.link_add
#print axioms Change.composition
#print axioms change_legal
#print axioms legal_change
#print axioms changeOrder

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
