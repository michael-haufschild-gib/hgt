import GaloisForLFunctions.HTGeometry.Distinctions.CompletenessByDoubling

/-!
# Two kinds of failure on the same doubled logic

Every incomplete logic has disjoint changes with an extension
and no minimal one after doubling. In the atomic case there is
also a disjoint family with no extension at all.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Readings.Incidence.Unions

open Loss Elementary

variable {B : Type*} [BooleanAlgebra B] {x y z r s : B} {u v w : Loss B}
  {S T : Set (Loss B)}

theorem left_atom {C : Type*} [BooleanAlgebra C] (a : IsAtom x) :
    IsAtom ((x,⊥) : B × C) := by
  refine ⟨fun e => a.1 (congrArg Prod.fst e),?_⟩
  intro p h
  have d := le_bot_iff.mp h.le.2
  have e : p.1 ≠ x := fun k => h.ne (Prod.ext k d)
  exact Prod.ext ((a.le_iff.mp h.le.1).resolve_right e) d

theorem square_atomic [IsAtomic B] : IsAtomic (B × B) := by
  apply (isAtomic_iff _).mpr
  rintro ⟨x,y⟩
  by_cases h : x = ⊥
  · by_cases g : y = ⊥
    · exact .inl (Prod.ext h g)
    obtain ⟨z,a,k⟩ := find_atom g
    have t : IsAtom ((⊥,z) : B × B) :=
      ((OrderIso.prodComm : B × B ≃o B × B).isAtom_iff (z,⊥)).mpr (left_atom a)
    exact .inr ⟨_,t,bot_le,k⟩
  obtain ⟨z,a,k⟩ := find_atom h
  exact .inr ⟨_,left_atom a,k,bot_le⟩

def BoundedFailure (B : Type*) [BooleanAlgebra B] :=
  ∃ S : Set (Loss B), S.Pairwise Apart ∧ (∀ u ∈ S, u.Binary) ∧
    (∃ w : Loss B, w.Binary ∧ w ∈ upperBounds S) ∧ ¬ ∃ w, MinimalUpper S w

def NoExtension (B : Type*) [BooleanAlgebra B] :=
  ∃ S : Set (Loss B), S.Pairwise Apart ∧ (∀ u ∈ S, u.Binary) ∧
    ¬ ∃ w : Loss B, w.Binary ∧ w ∈ upperBounds S

theorem bounded_failure : BoundedFailure B ↔ ¬ BoundedJoins B := by
  constructor
  · rintro ⟨S,_,_,⟨w,b,l⟩,n⟩ h
    exact n (h S w b l)
  intro n
  by_contra k
  apply n
  intro S w b l
  obtain ⟨T,t,m,e,_⟩ := disjoint_reduction (coherent_below b l)
  have q : w ∈ upperBounds T := e.symm ▸ l
  obtain ⟨v,a,g,s⟩ := not_not.mp fun r => k ⟨T,t,m,⟨w,b,q⟩,r⟩
  exact ⟨v,a,e ▸ g,fun z d f => s z d (e.symm ▸ f)⟩

theorem failure : NoExtension B ↔ ¬ Extendible B := by
  constructor
  · rintro ⟨S,a,b,n⟩ h
    exact n (h _ (disjoint_coherence a b))
  intro n
  by_contra k
  apply n
  intro S t
  obtain ⟨T,a,b,e,_⟩ := disjoint_reduction t
  rw [← e]
  exact not_not.mp fun l => k ⟨T,a,b,l⟩

theorem both_failures [IsAtomic B] (n : ¬ CompleteInside (⊤ : B)) :
    BoundedFailure (B × B) ∧ NoExtension (B × B) := by
  letI : IsAtomic (B × B) := square_atomic
  exact ⟨bounded_failure.mpr (mt bounded_double.mp n),
    failure.mpr (fun e => n (double.mp (atomic_upgrade.mpr e)))⟩

#print axioms left_atom
#print axioms square_atomic
#print axioms bounded_failure
#print axioms failure
#print axioms both_failures

end Statements.Readings.Incidence.Unions

end GaloisForLFunctions.HTGeometry.Distinctions
