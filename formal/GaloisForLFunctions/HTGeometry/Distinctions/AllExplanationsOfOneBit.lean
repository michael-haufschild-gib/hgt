import GaloisForLFunctions.HTGeometry.Distinctions.IndispensableClasses
import Mathlib.Order.Preorder.Finite

/-!
# All explanations when maximal samples suffice

Every subfamily closed under taking the other side and
lying between the two bounds is an explanation. The
finiteness condition may be imposed on classes alone.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Incomplete

variable {X Y Q P W : Type*} {x y : X} {A B T U : Set X}
  {M H N : Set (Set X)} {a b : Q → Set X} {c : P → Set X} {i j k l : Q}


def Covered (M : Set (Set X)) := M ⊆ below (frontier M)

theorem finite_covered (s : M.Finite) : Covered M := by
  intro A t
  obtain ⟨B,p,u,v⟩ := s.exists_le_maximal t
  exact ⟨B,⟨u,fun _ k l => Set.Subset.antisymm (v k l) l⟩,p⟩

theorem Explains.covered (h : Explains M H) (t : H.Finite) : Covered M := by
  intro A u
  obtain ⟨B,k,w⟩ := show A ∈ below H from h.2.le u
  obtain ⟨T,p,l,b⟩ := t.exists_le_maximal k
  refine ⟨T,⟨h.sub l,fun S m v => ?_⟩,w.trans p⟩
  obtain ⟨D,f,g⟩ := show S ∈ below H from h.2.le m
  exact Set.Subset.antisymm (g.trans (b f (v.trans g))) v

theorem Covered.recognition (s : Covered M) :
    (∃ H, Explains M H) ↔ Down M ∧ ∀ A ∈ frontier M, Aᶜ ∈ M := by
  refine ⟨fun ⟨_,h⟩ => ⟨h.down,fun A p => h.sub (h.1 (h.boundary p))⟩,fun h => ?_⟩
  apply recognized_local.mpr
  refine ⟨h.1,fun A p => ?_⟩
  obtain ⟨B,d,k⟩ := s p
  exact ⟨B,d.1,h.2 _ d,k⟩

theorem Covered.interval (s : Covered M) (h : ∃ H, Explains M H) :
    Explains M H ↔ Paired H ∧ forced M ⊆ H ∧ H ⊆ largest M := by
  obtain ⟨N,k⟩ := h
  refine ⟨fun t => ⟨t.1,t.lower,t.upper⟩,fun t => ⟨t.1,Set.Subset.antisymm ?_ ?_⟩⟩
  · exact s.trans (below_mono (fun _ p => t.2.1 (.inl p)))
  rintro _ ⟨A,p,q⟩
  exact k.down (t.2.2 p).1 q

theorem Covered.least (s : Covered M) (h : ∃ H, Explains M H) :
    Irredundant M (forced M) := by
  apply irredundant.mpr
  obtain ⟨N,t⟩ := h
  exact ⟨(s.interval ⟨N,t⟩).mpr ⟨paired_forced _,Set.Subset.rfl,t.lower.trans t.upper⟩,rfl⟩

theorem unique (h : ∃ H, Explains M H) :
    (∃! H, Explains M H) ↔ forced M = largest M := by
  have a : Explains M (largest M) := ⟨paired_largest _,recognized.mp h⟩
  refine ⟨fun l => Set.Subset.antisymm (a.lower) (fun B t => ?_),
    fun e => ⟨_,a,fun H k => Set.Subset.antisymm k.upper (e.ge.trans k.lower)⟩⟩
  rw [← indispensable h]
  intro H k
  exact l.unique a k ▸ t


#print axioms finite_covered
#print axioms Explains.covered
#print axioms Covered.recognition
#print axioms Covered.interval
#print axioms Covered.least
#print axioms unique

end Incomplete

end GaloisForLFunctions.HTGeometry.Distinctions
