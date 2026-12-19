import GaloisForLFunctions.HTGeometry.Distinctions.ChoosingByTheReport
import GaloisForLFunctions.HTGeometry.Distinctions.MeetingReports

/-!
# All responses from the overlap pattern of the reports

Retain whole classes with no disagreement on overlaps,
cover every sample and include all classes that fit.
Such collections are in bijection with calibrated
responses, for any number of readings and answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}

variable {H K : I → Set (Set Z)} {R : Sample X Z → Set Z}

def certified (F : I → X → Z) (T : Sample X Z → Set Z) (i : I) :=
  {U | Owns T (F i) U}

theorem certified_consistent (F : I → X → Z) (T) : Consistent F (certified F T) := by
  intro i j U V m n t
  obtain ⟨A,u,v⟩ := meets_iff.mp t
  exact (m A u).symm.trans (n A v)

theorem Available.complete (t : Available F T) : Complete F (certified F T) :=
  t.owner

theorem Complete.available (p : Complete F H) (l : H ≤ certified F T) :
    Available F T := by
  apply available_iff.mpr
  intro A
  obtain ⟨i,m⟩ := p A
  exact ⟨i,l i m⟩

theorem Available.plan (t : Available F T) : Plan F (certified F T) := by
  refine ⟨certified_consistent _ _,t.complete,?_⟩
  intro i U p A h
  obtain ⟨j,k⟩ := t.owner A
  have s := p j _ k (meets_iff.mpr ⟨A,h,rfl⟩)
  exact (k _ rfl).trans s.symm

theorem representable :
    Consistent F H ∧ Complete F H ↔
      Complete F H ∧ ∃ T, H ≤ certified F T := by
  refine ⟨fun ⟨l,t⟩ => ?_,?_⟩
  · choose r h using t
    refine ⟨(fun A => ⟨_,h A⟩),fun A => report (F (r A)) A,?_⟩
    intro i U v A p
    exact l (r A) i _ _ (h A) v (meets_iff.mpr ⟨A,rfl,p⟩)
  rintro ⟨d,T,p⟩
  exact ⟨fun i j _ _ a b => certified_consistent F T i j _ _ (p i a) (p j b),d⟩

theorem Complete.unique (t : Complete F H)
    (p : H ≤ certified F T) (q : H ≤ certified F R) : T = R := by
  funext A
  obtain ⟨i,k⟩ := t A
  exact (p i k A rfl).trans (q i k A rfl).symm

theorem Plan.exact (h : Plan F H) (p : H ≤ certified F T) : certified F T = H := by
  refine le_antisymm (fun i U w => h.2.2 i U ?_) p
  exact fun j _ t => certified_consistent F T i j _ _ w (p j t)

theorem classify_response :
    Plan F H ↔ ∃! T, Available F T ∧ certified F T = H := by
  refine ⟨fun h => ?_,fun ⟨T,⟨p,e⟩,_⟩ => e ▸ p.plan⟩
  obtain ⟨d,T,l⟩ := representable.mp ⟨h.1,h.2.1⟩
  exact ⟨T,⟨d.available l,h.exact l⟩,fun R s => d.unique s.2.ge l⟩

theorem rigidity_test :
    Rigid F ↔ ∀ H, Plan F H → ∃ i, ∀ U, U ∈ H i := by
  constructor
  · intro t H h
    obtain ⟨T,⟨k,rfl⟩,_⟩ := classify_response.mp h
    obtain ⟨i,rfl⟩ := t T k
    exact ⟨i,fun _ _ e => e⟩
  intro t T h
  obtain ⟨i,p⟩ := t _ h.plan
  exact ⟨i,funext fun A => p _ A rfl⟩

#print axioms certified_consistent
#print axioms Available.complete
#print axioms Complete.available
#print axioms Available.plan
#print axioms representable
#print axioms Complete.unique
#print axioms Plan.exact
#print axioms classify_response
#print axioms rigidity_test

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
