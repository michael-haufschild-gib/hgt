import GaloisForLFunctions.HTGeometry.Distinctions.CoherentSuprema

/-!
# A minimal binary upper bound is already least

If one of its upper answers exceeds a proposed bound, the
excess is a region where every input loss is exact. Cutting
this region away decreases the proposed upper bound.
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

def MinimalUpper (S : Set (Loss B)) (w : Loss B) :=
  w.Binary ∧ w ∈ upperBounds S ∧ ∀ v ≤ w, v ∈ upperBounds S → w ≤ v

theorem coherent_below (a : w.Binary) (l : w ∈ upperBounds S) : Coherent S := by
  intro u m v n
  have p := a.down (l m)
  have q := a.down (l n)
  exact ((upper_binary p q).mpr ⟨_,a,l m,l n⟩).cross p q

theorem excess (a : w.Binary) (l : u ≤ w) (t : u.may x ≤ y) :
    u.ExactOn (w.may x ⊓ yᶜ) := by
  intro z r
  have d : Disjoint z (u.may x) := Disjoint.mono (r.trans inf_le_right) t disjoint_compl_left
  have g := transferred a (r.trans inf_le_left) (Disjoint.mono le_rfl (u.above x) d)
  have b : u.may z ≤ x ⊔ z := (order.mp l z).trans
    ((w.turn_join z).ge.trans (sup_le_sup g le_rfl))
  exact fixed.mpr ((inf_eq_left.mpr ((u.slide _ _).mpr d).le_compl_right).ge.trans
    (with_alternative.mp b))

theorem MinimalUpper.exact (k : MinimalUpper S w) (t : ∀ u ∈ S, u.ExactOn r) :
    w.ExactOn r := by
  have m : w ≤ w.restrict rᶜ := k.2.2 _ (w.restrict_le _) fun u a =>
    restrict_greatest.mpr ⟨k.2.1 a,exact_outside.mpr (by rw [compl_compl]; exact t u a)⟩
  have n := exact_outside.mp (restrict_greatest.mp m).2
  rwa [compl_compl] at n

theorem MinimalUpper.hull (k : MinimalUpper S w) : Hull S w.may := by
  intro x y
  refine ⟨fun b => ⟨(w.above x).trans b,fun u a => (order.mp (k.2.1 a) x).trans b⟩,?_⟩
  rintro ⟨p,q⟩
  have m := k.exact (r := w.may x ⊓ yᶜ) fun u t => excess k.1 (k.2.1 t) (q _ t)
  have d : Disjoint (w.may (w.may x ⊓ yᶜ)) x :=
    by rw [(m _ le_rfl).eq]; exact Disjoint.mono inf_le_right p disjoint_compl_left
  exact without.mpr (((w.slide _ _).mp d).eq_bot_of_le inf_le_left)

theorem MinimalUpper.least (k : MinimalUpper S w) : IsLUB S w :=
  k.hull.least (coherent_below k.1 k.2.1)

theorem exists_iff :
    (∃ w, MinimalUpper S w) ↔ Coherent S ∧ ∃ f, Hull S f := by
  constructor
  · rintro ⟨w,t⟩
    exact ⟨coherent_below t.1 t.2.1,_,t.hull⟩
  rintro ⟨k,f,p⟩
  exact ⟨_,p.binary k,(p.least k).1,fun _ _ m => (p.least k).2 m⟩

theorem unique_upper :
    (∃! w : Loss B, w.Binary ∧ IsLUB S w) ↔ Coherent S ∧ ∃ f, Hull S f := by
  rw [← exists_iff]
  constructor
  · rintro ⟨w,⟨a,k⟩,_⟩
    exact ⟨w,a,k.1,fun _ _ m => k.2 m⟩
  rintro ⟨w,m⟩
  exact ⟨_,⟨m.1,m.least⟩,fun _ v => v.2.unique m.least⟩

#print axioms coherent_below
#print axioms excess
#print axioms MinimalUpper.exact
#print axioms MinimalUpper.hull
#print axioms MinimalUpper.least
#print axioms exists_iff
#print axioms unique_upper

end Unions

end Incidence

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
