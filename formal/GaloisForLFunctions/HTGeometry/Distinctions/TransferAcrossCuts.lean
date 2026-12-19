import GaloisForLFunctions.HTGeometry.Distinctions.ExchangesNameSubsets

/-!
# All excesses inject across the cut

In an atomic logic each new atom in a joint upper answer
is carried there by some reversal. Agreement makes distinct
new atoms come from distinct old ones. This characterizes
universal gluing in terms of named subsets alone.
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

namespace Atoms

open Elementary

variable {P Q : Set (Point B)} {i j : Point B}

def incoming (S : Set (Loss B)) (x : B) :=
  {i : Point B | i ∉ points x ∧ ∃ u ∈ S, i.val ≤ u.may x}

theorem source (t : i ∈ incoming S x) (k : Coherent S) :
    ∃ z : points x, ∃ u ∈ S, u.turn i.val = z.val.val := by
  obtain ⟨n,u,a,b⟩ := t
  have d : Disjoint i.val x := not_not.mp (mt (atomic_hit i.property).mpr n)
  have p : IsAtom (u.turn i.val) := ((k.binary a).orderIso.isAtom_iff _).mpr i.property
  exact ⟨⟨⟨_,p⟩,transferred (k.binary a) b d⟩,u,a,rfl⟩

def fromInside (k : Coherent S) (x : B) (p : incoming S x) :=
  (source p.property k).choose

theorem carried (k : Coherent S) (x : B) (p : incoming S x) :
    ∃ u ∈ S, u.turn p.val.val = (fromInside k x p).val.val :=
  (source p.property k).choose_spec

theorem source_injective (k : Coherent S) (x : B) : Function.Injective (fromInside k x) := by
  intro p q t
  obtain ⟨u,m,e⟩ := carried k x p
  obtain ⟨v,n,g⟩ := carried k x q
  have r : Cross u v := k u m v n
  have w := r.binary (k.binary m) (k.binary n)
  have l := r.permutes.least.mp (show r.permutes.joint ≤ r.permutes.joint from le_rfl)
  have d (y : incoming S x) : Disjoint y.val.val (fromInside k x y).val.val :=
    Disjoint.mono le_rfl (contains.mp (fromInside k x y).property)
      (not_not.mp (mt (atomic_hit y.val.property).mpr y.property.1))
  have a := same_image l.1 w (x := p.val.val) (by rw [e]; exact d p)
  have b := same_image l.2 w (x := q.val.val) (by rw [g]; exact d q)
  apply Subtype.ext
  apply Subtype.ext
  apply w.orderIso.injective
  rw [Binary.acts,Binary.acts,← a,← b,e,g,t]

theorem named_incoming (m : Transferable B) (k : Coherent S) (x : B) :
    Represented (incoming S x) :=
  m x _ (fun _ p => p.1) ⟨_,source_injective k x⟩

theorem incoming_bound [IsAtomic B] (t : points z = incoming S x) (y : B) :
    x ⊔ z ≤ y ↔ x ≤ y ∧ ∀ u ∈ S, u.may x ≤ y := by
  rw [sup_le_iff,← inclusion (x := z),t]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,fun u k => ?_⟩
    apply inclusion.mp
    intro i n
    by_cases d : i ∈ points x
    · exact inclusion.mpr a d
    exact b ⟨d,u,k,n⟩
  rintro ⟨a,b⟩
  refine ⟨a,?_⟩
  rintro i ⟨_,u,m,t⟩
  exact t.trans (b u m)

theorem gluing [IsAtomic B] : Joins B ↔ Transferable B := by
  refine ⟨transferable,fun m S a => exists_iff.mpr ⟨a,?_⟩⟩
  exact ⟨fun x => x ⊔ (named_incoming m a x).choose,
    fun x y => incoming_bound (named_incoming m a x).choose_spec y⟩

#print axioms source
#print axioms source_injective
#print axioms named_incoming
#print axioms incoming_bound
#print axioms gluing

end Atoms

end Unions

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
