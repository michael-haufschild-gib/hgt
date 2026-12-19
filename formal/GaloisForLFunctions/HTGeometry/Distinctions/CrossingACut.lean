import GaloisForLFunctions.HTGeometry.Distinctions.WhichFillingsReturn

/-!
# Matching disjoint families across a cut

A prescribed observation can add disjoint pieces to an
answer by confusing them with disjoint pieces of that
answer. The relevant existence condition asks for the
supremum of every family transferable in this way.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

universe v

variable {B : Type v} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

variable {I : Type v} {p q : I → B} {d : B} {U V : Set B}

/-- A packing of nonzero parts inside a statement. -/
def Packing (p : I → B) (x : B) :=
  (∀ i, p i ≠ ⊥ ∧ p i ≤ x) ∧ Pairwise fun i j => Disjoint (p i) (p j)

/-- A cut carrying equally indexed packings on both sides
must admit the join on either side. -/
def Crossing (B : Type v) [BooleanAlgebra B] :=
  ∀ (I : Type v) (p q : I → B) (x : B), Packing p x → Packing q xᶜ →
    ∃ z, IsLUB (Set.range q) z

theorem join_original {J : Type*} {f : J → B} :
    Realized (⨆ j, principal (f j)) ↔ ∃ z, IsLUB (Set.range f) z := by
  constructor
  · rintro ⟨z,e⟩
    refine ⟨z,?_,?_⟩
    · rintro _ ⟨j,rfl⟩
      rw [← principal_le_principal,← e]
      exact le_iSup (fun i => principal (f i)) j
    intro t m
    rw [← principal_le_principal,← e]
    exact iSup_le fun j => principal_le_principal.mpr (m (Set.mem_range_self j))
  rintro ⟨z,m,n⟩
  refine ⟨z,le_antisymm (iSup_le fun j => principal_le_principal.mpr
    (m (Set.mem_range_self j))) (from_above.mpr ?_)⟩
  intro t k
  apply principal_le_principal.mpr
  apply n
  rintro _ ⟨j,rfl⟩
  exact principal_le_principal.mp ((le_iSup (fun i => principal (f i)) j).trans k)

theorem Crossing.join (h : Crossing B) (l : Packing p x) (r : Packing q xᶜ) :
    Realized (⨆ i, principal (q i)) := join_original.mpr (h _ _ _ _ l r)

theorem old_disjoint : Disjoint (principal x) (principal y) ↔ Disjoint x y := by
  rw [disjoint_iff,← prime_inf,Profiles.Cuts.zero_iff,disjoint_iff]

#print axioms join_original
#print axioms Crossing.join
#print axioms old_disjoint

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
