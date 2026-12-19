import GaloisForLFunctions.HTGeometry.Distinctions.PrescribedSigns

/-!
# Classification of all natural observable operations

The free data are a finite ordered list of distinct active
labels, a subset of the active labels, and a subset of the
strict predecessors of each active label. The list itself
need not be supplied to the operation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I X Y : Type u} {F : I → X → X} {G : I → Y → Y}
  {f g : X → X} {q : X → Y} {x : X} {v w : List I} {i j : I}
variable {P : Scope I} {T : Rule P}

structure Profile (I : Type u) where
  order : List I
  total : Set I
  front : I → Set I
  distinct : order.Nodup
  supported : total ⊆ letters order
  bounded : ∀ i, front i ⊆ earlier order i
  absent : ∀ i ∉ letters order, front i = total

theorem Profile.ext {p r : Profile I} (a : p.order = r.order) (b : p.total = r.total)
    (c : p.front = r.front) : p = r := by
  cases p; cases r
  cases a; cases b; cases c
  rfl

def orderOf (w : List I) := (sameOrder_of_list w).choose

theorem order_spec (w : List I) : (orderOf w).Nodup ∧ SameOrder w (orderOf w) :=
  (sameOrder_of_list w).choose_spec

def profile (w : List I) : Profile I where
  order := orderOf w
  total := parity w
  front := signs w
  distinct := (order_spec w).1
  supported := (parity_below w).trans (order_spec w).2.1.le
  bounded i := (parity_below (prior i w)).trans (congrFun (order_spec w).2.2 i).le
  absent _ b := signs_missing (fun e => b ((order_spec w).2.1.le e))

theorem order_iff : orderOf w = orderOf v ↔ SameOrder w v := by
  have a := (order_spec w).2
  have b := (order_spec v).2
  constructor
  · intro e
    exact ⟨a.1.trans ((congrArg letters e).trans b.1.symm),
      a.2.trans ((congrArg earlier e).trans b.2.symm)⟩
  intro t
  exact order_unique (order_spec w).1 (order_spec v).1
    ⟨a.1.symm.trans (t.1.trans b.1),a.2.symm.trans (t.2.trans b.2)⟩

theorem profile_iff : profile w = profile v ↔ word (visible I) w = word (visible I) v := by
  rw [criterion]
  constructor
  · intro t
    have a := order_iff.mp (show orderOf w = orderOf v from congrArg Profile.order t)
    exact ⟨a.1,a.2,congrArg Profile.total t,congrArg Profile.front t⟩
  rintro ⟨a,b,c,d⟩
  exact Profile.ext (order_iff.mpr ⟨a,b⟩) c d

theorem every_profile (p : Profile I) : ∃ w, profile w = p := by
  obtain ⟨w,t,e,l⟩ := complete_signs p.distinct p.bounded p.supported p.absent
  have a := (order_spec w).2
  refine ⟨w,Profile.ext ?_ e l⟩
  exact order_unique (order_spec w).1 p.distinct ⟨a.1.symm.trans t.1,a.2.symm.trans t.2⟩

def spelling (T : Rule (visible I)) := (value T).property.choose

theorem spells {T : Rule (visible I)} (t : Natural T) : word _ (spelling T) = T :=
  recovered t (Subtype.ext (value T).property.choose_spec)

def laws (I : Type u) := {T : Rule (visible I) // Natural T}

def describe (T : laws I) := profile (spelling T.val)

def realize (p : Profile I) : laws I := ⟨_,natural_word _ (every_profile p).choose⟩

theorem describes (w : List I) : describe (I := I) ⟨_,natural_word _ w⟩ = profile w :=
  profile_iff.mpr (spells (natural_word _ _))

theorem realize_profile (w : List I) : (realize (profile w)).val = word _ w :=
  profile_iff.mp (every_profile _).choose_spec

def classification (I : Type u) : laws I ≃ Profile I where
  toFun := describe
  invFun := realize
  left_inv T := Subtype.ext ((realize_profile _).trans (spells T.property))
  right_inv p := (describes _).trans (every_profile p).choose_spec

theorem two_tests {T S : Rule (visible I)} (a : Natural T) (b : Natural S) :
    T = S ↔ ∀ F : I → Two.{u} → Two.{u}, T _ F (two_visible F) = S _ F (two_visible F) := by
  refine ⟨fun e _ => by rw [e],fun t => ?_⟩
  have h : Tested (spelling T) (spelling S) := by
    intro F
    change word (visible I) (spelling T) _ F (two_visible F) =
      word (visible I) (spelling S) _ F (two_visible F)
    rw [spells a,spells b,t]
  have k := criterion.mpr (show Same (spelling T) (spelling S) from
    ⟨h.letters_eq,funext fun i => (h.before i).letters_eq,h.parity_eq,
      funext fun i => (h.before i).parity_eq⟩)
  exact (spells a).symm.trans (k.trans (spells b))

#print axioms order_iff
#print axioms profile_iff
#print axioms every_profile
#print axioms spells
#print axioms classification
#print axioms two_tests

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
