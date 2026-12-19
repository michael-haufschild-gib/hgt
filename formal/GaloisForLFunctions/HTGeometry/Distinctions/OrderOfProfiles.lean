import GaloisForLFunctions.HTGeometry.Distinctions.OneBitReadings

/-!
# Order from one-bit profiles

Keep only a family of unary predicates on a set. Whenever
these are the truth readings of all regional tests, inclusion
of the observed profiles gives implication. Constant predicates
can be deleted throughout.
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

/-- Both constant predicates are deleted. -/
def table (S : Set (Loss B)) : Set (Set (Item B)) :=
  {D | D ∈ yes '' S ∧ D ≠ ∅ ∧ D ≠ Set.univ}

def Entails {X : Type*} (H : Set (Set X)) (x y : X) :=
  ∀ D ∈ H, x ∈ D → y ∈ D

def Faithful (S : Set (Loss B)) :=
  ∀ i j, Entails (table S) i j → i ≤ j

theorem read : Entails (table S) i j ↔ ∀ u ∈ S, i ∈ yes u → j ∈ yes u := by
  constructor
  · intro a u m l
    by_contra n
    have b : yes u ≠ ∅ := fun t => Set.notMem_empty _ (t ▸ l)
    have c : yes u ≠ Set.univ := fun t => n (t.symm ▸ Set.mem_univ _)
    exact n (a _ ⟨⟨_,m,rfl⟩,b,c⟩ l)
  rintro a _ ⟨⟨u,m,rfl⟩,_⟩
  exact a _ m

theorem forward (h : i ≤ j) : Entails (table S) i j :=
  read.mpr fun u _ l => yes_iff.mpr (top_unique ((yes_iff.mp l).ge.trans
    (u.mono (show i.val ≤ j.val from h))))

theorem Faithful.order (h : Faithful S) : Entails (table S) i j ↔ i ≤ j :=
  ⟨h _ _,forward⟩

theorem proper_parts (h : Wide x) (t : ∀ r < x, r ≤ y) : x ≤ y := by
  obtain ⟨p,q,a,b,d,g⟩ := Profiles.divisible.mp h
  have l : p < x := lt_of_le_of_ne (le_sup_left.trans g.le)
    (fun e => b (d.symm.eq_bot_of_le (le_sup_right.trans (g.le.trans e.ge))))
  have m : q < x := lt_of_le_of_ne (le_sup_right.trans g.le)
    (fun e => a (d.eq_bot_of_le (le_sup_left.trans (g.le.trans e.ge))))
  exact g.ge.trans (sup_le (t p l) (t q m))

theorem regional (h : Answers.regional S) : Faithful S := by
  intro i j k
  apply proper_parts i.property.1 (y := j.val)
  intro p l
  have a := (erasure.mp (read.mp k _ (h pᶜ) (erasure.mpr (by rw [compl_compl]; exact l)))).le
  rwa [compl_compl] at a

theorem all (B : Type*) [BooleanAlgebra B] : Faithful (Set.univ : Set (Loss B)) :=
  regional Answers.all_regional

theorem erasures (B : Type*) [BooleanAlgebra B] : Faithful (Set.range (forget (B := B))) :=
  regional Answers.regions_only

theorem visible (h : Ample B) : yes u ∈ table S ↔ u ∈ S ∧ u ≠ ⊥ ∧ u ≠ forget ⊤ := by
  change yes u ∈ yes '' S ∧ _ ↔ _
  rw [(injective h).mem_set_image,Ne,Ne,all_false h,all_true h]

theorem profile {X Y : Type*} {H : Set (Set X)} {G : Set (Set Y)}
    {g : X ≃ Y} (k : Blocks.Carries g H G) {x y : X} (t : Entails G (g x) (g y)) :
    Entails H x y :=
  fun D m l => g.injective.mem_set_image.mp (t _ ((k D).mpr m) ⟨_,l,rfl⟩)

theorem relabelling (a : Faithful S) (b : Faithful F)
    (g : Blocks.Carries e (table S) (table F)) (i j : Item B) :
    e i ≤ e j ↔ i ≤ j := by
  rw [← a.order,← b.order]
  exact ⟨profile g,fun t => profile g.symm (by rwa [e.symm_apply_apply,e.symm_apply_apply])⟩

#print axioms read
#print axioms Faithful.order
#print axioms proper_parts
#print axioms regional
#print axioms all
#print axioms erasures
#print axioms visible
#print axioms relabelling

end Readings

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
