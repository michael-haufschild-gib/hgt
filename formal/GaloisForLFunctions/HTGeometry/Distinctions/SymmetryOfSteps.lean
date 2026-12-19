import GaloisForLFunctions.HTGeometry.Distinctions.RecoveryStars

/-!
# Symmetries of the recovery relation

Preserving the outcome on triples suffices to preserve every
family. Transport of the maximal failing families recovers
an equivalence of the points.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

namespace Elementary

open Loss Records

variable {B C : Type*} [BooleanAlgebra B] [BooleanAlgebra C] {x y z : B}

variable {p q r s : Point B} {u v w : Step B} {S T : Set (Step B)}

variable {f : Step B ≃ Step C} {e : Point B ≃ Point C}

def Symmetry (f : Step B ≃ Step C) := ∀ S, Adequate (f '' S) ↔ Adequate S

def Triples (f : Step B ≃ Step C) := ∀ u v w, Adequate {f u,f v,f w} ↔ Adequate {u,v,w}

def Relabels (f : Step B ≃ Step C) (e : Point B ≃ Point C) :=
  ∀ p, f '' star p = star (e p)

theorem triple_criterion (a : Nonempty (Point B)) (b : Nonempty (Point C)) :
    Symmetry f ↔ Triples f := by
  constructor
  · intro h u v w
    have k := h {u,v,w}
    rwa [Set.image_insert_eq,Set.image_pair] at k
  intro k S
  rw [triple_test b,triple_test a]
  constructor
  · rintro ⟨_,⟨u,t,rfl⟩,_,⟨v,l,rfl⟩,_,⟨w,m,rfl⟩,h⟩
    exact ⟨_,t,_,l,_,m,(k _ _ _).mp h⟩
  rintro ⟨u,t,v,l,w,m,h⟩
  exact ⟨_,⟨_,t,rfl⟩,_,⟨_,l,rfl⟩,_,⟨_,m,rfl⟩,(k _ _ _).mpr h⟩

theorem Symmetry.symm (h : Symmetry f) : Symmetry f.symm := by
  intro T
  rw [← h,f.image_symm_image]

theorem Symmetry.maximal (h : Symmetry f) (k : MaximalFailure S) :
    MaximalFailure (f '' S) := by
  refine ⟨mt (h _).mp k.1,fun T l n => ?_⟩
  have r : S ⊆ f.symm '' T := by
    rw [← Set.image_subset_image_iff f.injective,f.image_symm_image]
    exact l
  have m := k.2 _ r (mt (h.symm _).mp n)
  rw [← Set.image_subset_image_iff f.symm.injective,f.symm_image_image]
  exact m

def Symmetry.families (h : Symmetry f) :
    {S : Set (Step B) // MaximalFailure S} ≃ {S : Set (Step C) // MaximalFailure S} where
  toFun S := ⟨_,h.maximal S.property⟩
  invFun S := ⟨_,h.symm.maximal S.property⟩
  left_inv S := Subtype.ext (f.symm_image_image S.val)
  right_inv S := Subtype.ext (f.image_symm_image S.val)

variable (a : AtLeastThree (Point B)) (b : AtLeastThree (Point C))

def Symmetry.lift (h : Symmetry f) :=
  ((recoveredPoints a).trans h.families).trans (recoveredPoints b).symm

theorem Symmetry.relabels (h : Symmetry f) : Relabels f (h.lift a b) :=
  fun p => congrArg Subtype.val ((recoveredPoints b).apply_symm_apply
    (h.families (recoveredPoints a p))).symm

theorem Relabels.carries (k : Relabels f e) (p : Point B) (u : Step B) :
    e p ∈ endpoints (f u) ↔ p ∈ endpoints u := by
  rw [← incident,← incident,← k]
  exact ⟨fun ⟨v,t,l⟩ => f.injective l ▸ t,fun l => ⟨_,l,rfl⟩⟩

include a b in
theorem Relabels.preserves (k : Relabels f e) : Symmetry f := by
  intro S
  by_cases n : S.Nonempty
  · have i := inhabited n
    have j : Nonempty (Point C) := ⟨e i.some⟩
    rw [by_atoms i,by_atoms j]
    constructor
    · intro h p
      obtain ⟨_,⟨u,t,rfl⟩,l⟩ := h (e p)
      exact ⟨u,t,mt (k.carries p u).mpr l⟩
    intro h q
    obtain ⟨p,rfl⟩ := e.surjective q
    obtain ⟨u,t,l⟩ := h p
    exact ⟨_,⟨_,t,rfl⟩,mt (k.carries p u).mp l⟩
  have z : S = ∅ := by_contra fun m => n (Set.nonempty_iff_ne_empty.mpr m)
  have t : f '' S = ∅ := by
    ext u
    exact ⟨fun ⟨_,m,_⟩ => (n ⟨_,m⟩).elim,fun l => l.elim⟩
  rw [z] at t ⊢
  rw [t]
  exact iff_of_false (no_empty b.1) (no_empty a.1)

include a b in
theorem symmetry_iff :
    Symmetry f ↔ ∃! e : Point B ≃ Point C, Relabels f e := by
  refine ⟨fun h => ⟨_,h.relabels a b,fun e k => ?_⟩,fun ⟨_,t,_⟩ => t.preserves a b⟩
  exact Equiv.ext fun p => (star_inclusion b).mp ((k p).symm.trans (h.relabels a b p)).le

#print axioms triple_criterion
#print axioms Symmetry.maximal
#print axioms Symmetry.relabels
#print axioms Relabels.carries
#print axioms Relabels.preserves
#print axioms symmetry_iff

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
