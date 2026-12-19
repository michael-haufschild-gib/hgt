import GaloisForLFunctions.HTGeometry.Distinctions.WitnessOrder
import GaloisForLFunctions.HTGeometry.Distinctions.CubeDistances

/-!
# A quantifier characterization valid on any set of places

Equality of the two witness orders on disjoint regions is
exactly the full cube condition on every fixed face. For finite
places the condition on the original family suffices.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Cubes

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {U V W o : Set I} {j : I}

variable {E F L M N P Q : Set I}

def Hereditary (C : Set (Set I)) := ∀ D S, Independent (face C D S)

def Commuting (C : Set (Set I)) :=
  ∀ A B, Disjoint A B → rooms (possible C B) A = possible (rooms C A) B

theorem avoids_fixed (a : A ∈ shattered (face C D S)) : Disjoint A D := by
  apply Set.disjoint_left.mpr
  intro i h k
  apply excludes (o := S) (C := C) (A := A) _ h
  intro T
  obtain ⟨U,⟨m,g⟩,r⟩ := a T
  exact ⟨U,⟨m,by rintro _ rfl; exact g _ k⟩,r⟩

theorem witness_orders : Commuting C ↔ Hereditary C := by
  constructor
  · intro p D S A a
    have h := avoids_fixed a
    let B := (D ∪ A)ᶜ
    have t : Disjoint A B := Set.disjoint_left.mpr fun _ m n => n (.inr m)
    have e : (A ∪ B)ᶜ = D := by
      ext i
      simp only [B,Set.mem_compl_iff,Set.mem_union]
      exact ⟨fun n => (not_not.mp (fun g => n (.inr g))).resolve_right
        (fun k => n (.inl k)),fun d u => u.elim (Set.disjoint_right.mp h d) (fun v => v (.inl d))⟩
    have v := (order_at t).mp (p _ _ t) S
    rw [e] at v
    exact v a
  exact fun p _ _ t => (order_at t).mpr fun S => fun u => p _ S u

theorem Hereditary.global (p : Hereditary C) : Independent C := by
  have e : face C ∅ ∅ = C := Set.Subset.antisymm Set.inter_subset_left
    (fun _ t => ⟨t,fun _ a => a.elim⟩)
  exact e ▸ p ∅ ∅

theorem finite_witness [Finite I] : Commuting C ↔ Independent C :=
  witness_orders.trans ⟨Hereditary.global,fun t _ _ => face_inherits t (Set.toFinite _) _⟩

theorem commutation_erasure [Fintype I] [AddCommGroup R] [Nontrivial R] :
    Commuting C ↔ ∀ i, Erasures.ExistsAt C ({i} : Set I)ᶜ R :=
  finite_witness.trans Erasures.singles_iff.symm

#print axioms avoids_fixed
#print axioms witness_orders
#print axioms Hereditary.global
#print axioms finite_witness
#print axioms commutation_erasure

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
