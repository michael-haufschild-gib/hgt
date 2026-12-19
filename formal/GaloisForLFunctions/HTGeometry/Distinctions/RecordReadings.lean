import GaloisForLFunctions.HTGeometry.Distinctions.CutTests
import GaloisForLFunctions.HTGeometry.Distinctions.UnionCompatibility

/-!
# Every nonblank optimum record is exactly one first distinction

The inputs to one union map are the incidence sets of the positions
of a single record. These sets are precisely the elementary changes
of a first distinction. Its information content and its record recover
each other.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Records

variable {E X Y Z : Type*} {C : Set (Set E)} {f : X → Y} {g : X → Z}

def supports (f : X → Y) := {s | Elementary f s}

theorem support_pair (p q : X) : {p,q} ∈ supports f ↔ f p ≠ f q :=
  ⟨fun k => (possible_pair _ _).mp k.2.1,pair_elementary⟩

theorem supports_eq : supports f = supports g ↔ SameInformation f g := by
  constructor
  · intro e p q
    have t : {p,q} ∈ supports f ↔ {p,q} ∈ supports g := by rw [e]
    rwa [support_pair,support_pair,not_iff_not] at t
  intro h
  ext s
  change Elementary f s ↔ Elementary g s
  have k (x y : X) : f x ≠ f y ↔ g x ≠ g y := not_congr (h x y)
  simp only [elementary_iff,k]

theorem support_nonempty : (supports f).Nonempty ↔ ¬Silent f := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨p,q,n,_⟩ := elementary_iff.mp h
    exact detected.mpr ⟨p,q,n⟩
  intro h
  obtain ⟨p,q,n⟩ := detected.mp h
  exact ⟨_,pair_elementary n⟩

def addresses (C : Set (Set E)) (r : Set E) := incident C '' r

def pool (D : Set (Set X)) (A : Set D) : Set X := {x | ∃ a ∈ A, x ∈ a.val}

theorem pool_supports (f : X → Y) : pool (supports f) = extent (f := f) := rfl

theorem slots_of_cut (e : E ≃ Slot X) (S : Set X) :
    (fun x => (e x).val) '' front e S = supports (question S) := by
  ext s
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨p,q,n,w⟩ := Set.ncard_eq_two.mp (e x).property
    have l : link e n = x := e.symm_apply_eq.mpr (Subtype.ext w.symm)
    change (e x).val ∈ supports (question S)
    rw [w,support_pair]
    rw [← l,link_front] at h
    exact fun k => h (Iff.of_eq k)
  intro h
  obtain ⟨p,q,n,rfl⟩ := elementary_iff.mp h
  have m : p ≠ q := fun k => n (congrArg (question S) k)
  exact ⟨link e m,(link_front e m S).mpr (fun k => n (propext k)),
    congrArg Subtype.val (e.apply_symm_apply (duo m))⟩

theorem first_of_cut {S : Set X} (e : E ≃ Slot X) (k : (front e S).Nonempty) :
    First (question S) := by
  obtain ⟨x,⟨p,_,u⟩,q,_,v⟩ := k
  exact question_first.mpr ⟨⟨p,u⟩,q,v⟩

theorem Robust.address_eq (h : Robust C) : Function.Injective (addresses C) := by
  intro r s k
  ext x
  constructor
  · intro u
    obtain ⟨y,v,w⟩ := (show incident C x ∈ addresses C s by rw [← k]; exact ⟨x,u,rfl⟩)
    exact h.separates w ▸ v
  intro u
  obtain ⟨y,v,w⟩ := (show incident C x ∈ addresses C r by rw [k]; exact ⟨x,u,rfl⟩)
  exact h.separates w ▸ v

namespace Optimal
variable [Finite E] (o : Optimal C)
include o

theorem reading {r : Set E} (i : r ∈ C) (j : r.Nonempty) :
    ∃ S : Set (Place C), First (question S) ∧ addresses C r = supports (question S) := by
  have w : r ∈ cuts o.2.1.slots := o.recover ▸ i
  obtain ⟨S,rfl⟩ := w
  exact ⟨S,first_of_cut o.2.1.slots j,slots_of_cut o.2.1.slots S⟩

theorem row {f : Place C → Y} (h : First f) :
    ∃! r : Set E, r ∈ C ∧ r.Nonempty ∧ addresses C r = supports f := by
  obtain ⟨p,_,_⟩ := detected.mp h.1
  let S := {x | f x = f p}
  let r := front o.2.1.slots S
  have a : addresses C r = supports f := (slots_of_cut o.2.1.slots S).trans
    (supports_eq.mpr (h.cut p)).symm
  have b : r ∈ C := o.recover.symm ▸ (show r ∈ cuts o.2.1.slots from ⟨S,rfl⟩)
  have m := support_nonempty.mpr h.1
  rw [← a] at m
  obtain ⟨_,x,k,_⟩ := m
  exact ⟨r,⟨b,⟨x,k⟩,a⟩,fun _ v => o.2.1.1.address_eq (v.2.2.trans a.symm)⟩

theorem recovered {r : Set E} :
    r ∈ C ∧ r.Nonempty ↔
      ∃ f : Place C → Prop, First f ∧ addresses C r = supports f := by
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨S,k,u⟩ := o.reading i j
    exact ⟨_,k,u⟩
  rintro ⟨f,h,w⟩
  obtain ⟨t,⟨i,j,u⟩,_⟩ := o.row h
  exact (o.2.1.1.address_eq (u.trans w.symm)) ▸ And.intro i j

end Optimal

#print axioms supports_eq
#print axioms slots_of_cut
#print axioms Robust.address_eq
#print axioms Optimal.reading
#print axioms Optimal.row
#print axioms Optimal.recovered

end Records

end GaloisForLFunctions.HTGeometry.Distinctions
