import GaloisForLFunctions.HTGeometry.Distinctions.SymmetryOfSteps

/-!
# All relabellings of elementary losses

Every permutation of the recovered atoms induces exactly one
permutation of the steps. Every symmetry of the triple test
arises this way once there are at least three atoms.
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

theorem image_size (e : Point B ≃ Point C) (u : Step B) :
    (e '' endpoints u).ncard = 2 := by
  obtain ⟨p,q,n,rfl⟩ := presentation u
  rw [merge_ends,Set.image_pair,Set.ncard_pair (mt (fun h : e p = e q => e.injective h) n)]

def move (e : Point B ≃ Point C) (u : Step B) : Step C :=
  (positions C).symm ⟨_,image_size e u⟩

theorem moved (e : Point B ≃ Point C) (u : Step B) :
    endpoints (move e u) = e '' endpoints u :=
  congrArg Subtype.val ((positions C).apply_symm_apply ⟨_,image_size e u⟩)

theorem move_back (e : Point B ≃ Point C) (u : Step B) : move e.symm (move e u) = u := by
  apply determined
  rw [moved,moved,e.symm_image_image]

def transport (e : Point B ≃ Point C) : Step B ≃ Step C :=
  ⟨move e,move e.symm,move_back e,move_back e.symm⟩

theorem transported (e : Point B ≃ Point C) (u : Step B) :
    endpoints (transport e u) = e '' endpoints u := moved e u

theorem on_merge (e : Point B ≃ Point C) (n : p ≠ q) :
    transport e (merge n) = merge (mt (fun h : e p = e q => e.injective h) n) := by
  apply determined
  rw [transported,merge_ends,merge_ends,Set.image_pair]

theorem transport_stars (e : Point B ≃ Point C) : Relabels (transport e) e := by
  intro p
  ext v
  constructor
  · rintro ⟨u,t,rfl⟩
    rw [incident,transported]
    exact ⟨_,incident.mp t,rfl⟩
  obtain ⟨u,rfl⟩ := (transport e).surjective v
  rw [incident,transported]
  rintro ⟨q,t,k⟩
  exact ⟨_,incident.mpr (e.injective k ▸ t),rfl⟩

theorem Relabels.only (k : Relabels f e) : f = transport e := by
  apply Equiv.ext
  intro u
  apply determined
  ext q
  obtain ⟨p,rfl⟩ := e.surjective q
  rw [k.carries,(transport_stars e).carries]

variable (a : AtLeastThree (Point B)) (b : AtLeastThree (Point C))

include a b in
theorem rigid :
    Triples f ↔ ∃! e : Point B ≃ Point C, f = transport e := by
  rw [← triple_criterion a.1 b.1,symmetry_iff a b]
  have k (e : Point B ≃ Point C) : Relabels f e ↔ f = transport e :=
    ⟨Relabels.only,fun l => l.symm ▸ transport_stars e⟩
  simp only [k]

def allSymmetries : (Point B ≃ Point C) ≃ {f : Step B ≃ Step C // Triples f} where
  toFun e := ⟨_,(rigid a b).mpr ⟨e,rfl,fun j t => by
    apply Equiv.ext
    intro p
    apply (star_inclusion b).mp
    rw [← transport_stars j,← t,transport_stars e]
  ⟩⟩
  invFun f := ((rigid a b).mp f.property).choose
  left_inv e := ((rigid a b).mp ((triple_criterion a.1 b.1).mp
    ((transport_stars e).preserves a b))).choose_spec.2 e rfl |>.symm
  right_inv f := Subtype.ext ((rigid a b).mp f.property).choose_spec.1.symm

#print axioms transport
#print axioms transported
#print axioms on_merge
#print axioms transport_stars
#print axioms Relabels.only
#print axioms rigid
#print axioms allSymmetries

end Elementary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
