import GaloisForLFunctions.HTGeometry.Distinctions.MinimalBinaryUpperBound

/-!
# Finite families and complete logics

Each upper answer of a joint binary extension is forced when
the extension is least. Finite families and complete algebras
supply these bounds automatically.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Readings

open Feasible

variable {S T : Set (Loss B)} {F : Set (Loss C)} {a p q m : B}

variable {i j k : Item B} {e : Item B ≃ Item C} {f : B ≃o C}

namespace Incidence

variable {g : Equiv.Perm (Item B)} {l : B ≃o B} {t : Item B ≃ family B}

variable {f₁ f₂ : B ≃o B} {t' : Item B ≃ family B}

namespace Unions

variable {f : B → B}

def reports (S : Set (Loss B)) (x : B) := insert x ((fun u : Loss B => u.may x) '' S)

theorem pointwise : Hull S f ↔ ∀ x, IsLUB (reports S x) (f x) := by
  have l (x y : B) : y ∈ upperBounds (reports S x) ↔ x ≤ y ∧ ∀ u ∈ S, u.may x ≤ y := by
    constructor
    · exact fun h => ⟨h (.inl rfl),fun _ t => h (.inr ⟨_,t,rfl⟩)⟩
    rintro ⟨k,l⟩ _ (rfl|⟨u,t,rfl⟩)
    · exact k
    exact l u t
  simp only [Hull,isLUB_iff_le_iff,l]

theorem hull_iff : (∃ f, Hull S f) ↔ ∀ x, ∃ y, IsLUB (reports S x) y := by
  refine ⟨fun ⟨_,t⟩ x => ⟨_,pointwise.mp t x⟩,fun t => ?_⟩
  exact ⟨fun x => (t x).choose,pointwise.mpr fun x => (t x).choose_spec⟩

theorem finite_hull (k : S.Finite) : ∃ f, Hull S f := by
  induction S, k using Set.Finite.induction_on with
  | empty =>
    exact ⟨id,fun _ _ => ⟨fun t => ⟨t,fun _ r => r.elim⟩,fun t => t.1⟩⟩
  | @insert u S _ _ ih =>
    obtain ⟨f,l⟩ := ih
    refine ⟨fun x => u.may x ⊔ f x,fun x y => ?_⟩
    rw [sup_le_iff,l]
    refine ⟨fun ⟨a,b,c⟩ => ⟨b,?_⟩,fun ⟨a,b⟩ =>
      ⟨b _ (.inl rfl),a,fun v t => b v (.inr t)⟩⟩
    rintro _ (rfl|t)
    · exact a
    exact c _ t

def Joins (B : Type*) [BooleanAlgebra B] := ∀ S : Set (Loss B),
  Coherent S → ∃ w, MinimalUpper S w

theorem finite_join (k : S.Finite) :
    (∃! w : Loss B, w.Binary ∧ IsLUB S w) ↔ Coherent S :=
  unique_upper.trans (and_iff_left (finite_hull k))

theorem complete_hull {A : Type*} [CompleteBooleanAlgebra A] (S : Set (Loss A)) :
    Hull S (fun x => sSup (reports S x)) := pointwise.mpr fun _ => isLUB_sSup _

theorem complete_joins (A : Type*) [CompleteBooleanAlgebra A] : Joins A :=
  fun S k => exists_iff.mpr ⟨k,_,complete_hull S⟩

#print axioms pointwise
#print axioms hull_iff
#print axioms finite_hull
#print axioms finite_join
#print axioms complete_hull
#print axioms complete_joins

end Unions

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
