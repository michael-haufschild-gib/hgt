import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeCriterion
import GaloisForLFunctions.HTGeometry.Distinctions.ReferenceAnswers

/-!
# From uncertainty in readings to compatibility and exchange

Three routes start directly with arbitrary histories and readings.
They all produce the same system of experiments on a finite set
of indispensable readings. The final criterion uses only inclusion
and the fibres of the union of the least visible changes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Experiments

open Observations

variable {I : Type*} {C P Q K L M : Set (Set I)} {S T D E : Set I}

def System (C : Set (Set I)) :=
  (∀ M, M ∈ smallCatalog C ↔ ∃! r : Setoid I, M = edges r) ∧
  (∀ M ∈ Catalog C, ∀ D ∈ M, ∃ T, Irreducible C T ∧ T ⊆ M ∧ D ∈ T) ∧
  (∀ M ∈ Catalog C, (Irreducible C M ↔ FirstFamily C (least M)) ∧
    (Irreducible C M ↔ M.Nonempty ∧ Reversals (least M)) ∧
    (Irreducible C M ↔ M.Nonempty ∧ Rigid (least M))) ∧
  (∀ M, Irreducible C M ↔ ∃ S, First (question S) ∧ M = singleTest S) ∧
  (∀ M, Irreducible C M → ∀ P ∈ Catalog C, least M = least P → M = P)

theorem system (h : Completes C) (a : C.Nonempty) : System C :=
  ⟨fun _ => full_order h a,fun _ p _ d => (generated h a p).mp d,
    fun _ p => ⟨ordered_iff h a p,reversals_iff h a p,exchange_iff h a p⟩,
    fun _ => irreducible_iff h a,fun _ v _ p => reconstruct h a v p⟩

theorem even_system (I : Type*) [Finite I] : System (evenReports I) :=
  system (even_completes I) ⟨∅,show Even (∅ : Set I).ncard by rw [Set.ncard_empty]; exact ⟨0,rfl⟩⟩

theorem intrinsic (h : Completes C) (a : C.Nonempty) (p : Completes P) (q : P.Nonempty) :
    Catalog C = Catalog P :=
  Set.ext fun _ => (classification h a).trans (classification p q).symm

variable {X R : Type*} {F : I → Setoid X} {A : Set I} {U : Set X} {o : X}

theorem from_omission (b : Branches F A U) (u : U.Finite) (p : o ∈ U) :
    (∀ D, ∃ y ∈ U, pattern F A o y = D) ∧
    (∀ T, Needs (coarse F o) A T ↔ T = evenEvent F A o ∨ T = (evenEvent F A o)ᶜ) ∧
    System (reports F A o (evenEvent F A o)) := by
  haveI : Finite A := b.finite p u
  exact ⟨fun _ => b.realize p (Set.toFinite _),b.coarsened p,by rw [b.report p]; exact even_system _⟩

theorem from_core [Finite X] (p : o ∈ core F A) :
    System (reports F A o (evenEvent F A o)) :=
  (from_omission (greatest F A).1 (Set.toFinite _) p).2.2

theorem from_truth [Finite X] (h : Needs F A U) (o : X) :
    System (reports F A o (evenEvent F A o)) :=
  (from_omission h.branches (Set.toFinite _) (Set.mem_univ o)).2.2

theorem from_population [Fintype X] [AddCommGroup R] {w : X → R} (h : Detects F w A) :
    ∃ B ⊆ A, B.Finite ∧ Essential F w B ∧ (live F w B).Nonempty ∧
      ∀ o ∈ live F w B, System (reports F B o (evenEvent F B o)) := by
  obtain ⟨B,l,t,d⟩ := h.reduce
  exact ⟨B,l,t,d,d.1,fun _ p => from_core (d.persists p)⟩

theorem from_sign [Fintype X] [AddCommGroup R] [IsAddTorsionFree R] {w : X → R}
    (d : Essential F w A) (v : total w (block F A o) ≠ 0) : System (side F w A o) := by
  haveI : Finite A := d.finite
  rw [d.side_eq v]
  exact even_system _

#print axioms system
#print axioms intrinsic
#print axioms from_omission
#print axioms from_core
#print axioms from_truth
#print axioms from_population
#print axioms from_sign

end Experiments

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
