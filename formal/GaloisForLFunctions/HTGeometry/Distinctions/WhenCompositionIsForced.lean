import GaloisForLFunctions.HTGeometry.Distinctions.LawsOfFirstMoves

/-!
# Exactly when successive answers force a law

For an arbitrary family of tests, separation is necessary
and sufficient for the two-stage rule to have a unique
outcome. Any failure gives an irreversible first movement
which cannot be seen by a single test.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Experiments

open Readings.Incidence.Changes

variable {X Y : Type*} {H : Set (Set X)} {D E : Set X} {f g k : X → X} {x y : X}
  {M : Set (X → X)}

def Separates (H : Set (Set X)) :=
  ∀ x y, (∀ D ∈ H, x ∈ D ↔ y ∈ D) → x = y

def allowed (H : Set (Set X)) := {f | Admissible H f}

def Closed (M : Set (X → X)) :=
  id ∈ M ∧ ∀ f ∈ M, ∀ g ∈ M, f ∘ g ∈ M

theorem closed (H : Set (Set X)) : Closed (allowed H) :=
  ⟨fun _ m => m,fun _ a _ b D m => b _ (a D m)⟩

theorem outcome (s : Separates H) :
    After H f g k ↔ k = f ∘ g := by
  refine ⟨fun h => ?_,by rintro rfl _ _; rfl⟩
  funext x
  exact s _ _ fun D m => Set.ext_iff.mp (h D m) x

theorem unique (s : Separates H) (p : Admissible H f) (q : Admissible H g) :
    ∃! k, Admissible H k ∧ After H f g k :=
  ⟨_,⟨(closed H).2 _ p _ q,(outcome s).mpr rfl⟩,fun _ t => (outcome s).mp t.2⟩

def send (x y : X) (z : X) := if z = x then y else z

theorem sends (x y : X) : send x y x = y := if_pos rfl

theorem unchanged (d : x ≠ y) (z : X) : send y z x = x := if_neg d

theorem send_moved (d : x ≠ y) : moved (send x y) = {x} := by
  ext z
  refine ⟨fun t => by_contra fun n => t (unchanged n _),?_⟩
  intro b
  have l : z = x := b
  subst z
  exact fun e => d ((sends x y).symm.trans e).symm

theorem send_first (d : x ≠ y) (a : Admissible H (send x y)) : FirstMove H (send x y) := by
  refine ⟨a,fun t => d (((sends x y).symm.trans (congrFun t x)).symm),?_⟩
  rw [send_moved d]
  intro f _ n k z m
  have e : z = x := m
  subst z
  intro l
  apply n
  funext t
  exact by_contra fun b => b (by rw [show t = x from k b]; exact l)

theorem repeated (d : x ≠ y) (m : ∀ D ∈ H, x ∈ D ↔ y ∈ D) :
    FirstMove H (send x y) ∧ After H id id (send x y) ∧ ¬ Function.Injective (send x y) := by
  have t : After H id id (send x y) := by
    intro D p
    apply Set.ext
    intro z
    change send x y z ∈ D ↔ z ∈ D
    by_cases h : z = x
    · rw [h,sends]
      exact (m _ p).symm
    rw [unchanged h]
  refine ⟨send_first d (fun D p => by rw [t D p]; exact p),t,fun a => d (a ?_)⟩
  rw [sends,unchanged d.symm]

theorem exact_law :
    (∀ f g, Admissible H f → Admissible H g → ∃! k, Admissible H k ∧ After H f g k)
      ↔ Separates H := by
  refine ⟨fun h x y t => by_contra fun n => ?_,fun s _ _ => unique s⟩
  have u : Admissible H id := (closed H).1
  obtain ⟨p,q,_⟩ := repeated n t
  exact p.2.1 ((h id id u u).unique ⟨p.1,q⟩ ⟨u,fun _ _ => rfl⟩)

#print axioms closed
#print axioms outcome
#print axioms unique
#print axioms send_moved
#print axioms send_first
#print axioms repeated
#print axioms exact_law

end Statements.Experiments

end GaloisForLFunctions.HTGeometry.Distinctions
