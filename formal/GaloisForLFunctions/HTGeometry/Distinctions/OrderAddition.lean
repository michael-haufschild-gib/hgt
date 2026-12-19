import GaloisForLFunctions.HTGeometry.Distinctions.IntrinsicOrder
import GaloisForLFunctions.HTGeometry.Distinctions.AdditiveMaps

/-!
# The abelian operation inside the unlabelled order

The top and the coatoms inherit a unique addition from the order.
An atom lies below the sum exactly when it lies below both summands
or below neither. This description involves no naming of the source
or of either side of any question.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

variable {P : Type*} [CompleteLattice P] {X : Type*}

abbrev Question (P : Type*) [CompleteLattice P] := {p : P // p = ⊤ ∨ IsCoatom p}

def thirdQuestion (p q r : Question P) : Prop :=
  ∀ a : Atom P, a.val ≤ r.val ↔ (a.val ≤ p.val ↔ a.val ≤ q.val)

theorem third_iff (p q r : Question P) :
    thirdQuestion p q r ↔ plot r.val = toggle (plot p.val) (plot q.val) := by
  rw [Set.ext_iff]
  unfold thirdQuestion
  apply forall_congr'
  intro a
  simp only [mem_toggle,plot,Set.mem_setOf_eq]
  tauto

theorem plot_injective (h : IsAtomistic P) : Function.Injective (@plot P _) :=
  fun _ _ e => le_antisymm ((plot_iff h _ _).mp e.ge) ((plot_iff h _ _).mp e.le)

theorem question_exists (h : Intrinsic P) (p q : Question P) :
    ∃! r, thirdQuestion p q r := by
  obtain ⟨r,i,w⟩ := (intrinsic_algebra.mp h).2.2.2 _ ⟨p.val,p.property,rfl⟩ _
    ⟨q.val,q.property,rfl⟩
  exact ⟨⟨r,i⟩,(third_iff p q _).mpr w,fun _ v =>
    Subtype.ext (plot_injective h.1 (((third_iff _ _ _).mp v).trans w.symm))⟩

def Intrinsic.add (h : Intrinsic P) (p q : Question P) : Question P :=
  (question_exists h p q).choose

theorem Intrinsic.plot_add (h : Intrinsic P) (p q : Question P) :
    plot (h.add p q).val = toggle (plot p.val) (plot q.val) :=
  (third_iff _ _ _).mp (question_exists h p q).choose_spec.1

/-- The same operation in every presentation of the order. -/
def questions (f : P ≃o Setoid X) : Question P ≃ Bit X where
  toFun p := ⟨f p.val,top_or_coatom.mp (by
    rw [f.isCoatom_iff]
    rcases p.property with e|i
    · exact .inl (by rw [e,f.map_top])
    exact .inr i)⟩
  invFun b := ⟨f.symm b.obs,by
    rw [f.symm.isCoatom_iff]
    exact (top_or_coatom.mpr b.small).imp_left fun e => by rw [e,f.symm.map_top]⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv b := Bit.ext fun x y => by
    change f (f.symm b.obs) x y ↔ _
    rw [f.apply_symm_apply]

theorem third_in_chart (f : P ≃o Setoid X) (p q r : Question P) :
    thirdQuestion p q r ↔ questions f r = questions f p + questions f q := by
  have g {x y : X} (n : x ≠ y) (s : Question P) :
      (link (numbering f) n).val ≤ s.val ↔ (questions f s).obs x y := by
    rw [← f.le_iff_le,← numbered f,link,Equiv.apply_symm_apply,collapse_le]
    exact Iff.rfl
  constructor
  · intro i
    apply Bit.ext
    intro x y
    by_cases n : x = y
    · subst y
      exact iff_of_true ((questions f r).obs.refl _) ((questions f p + questions f q).obs.refl _)
    rw [Bit.add_at,← g n,← g n,← g n]
    exact i _
  intro i a
  apply every_link (numbering f) (P := fun z =>
    z.val ≤ r.val ↔ (z.val ≤ p.val ↔ z.val ≤ q.val)) _ a
  intro x y n
  rw [g,g,g,i,Bit.add_at]

theorem Intrinsic.add_in_chart (h : Intrinsic P) (f : P ≃o Setoid X) (p q : Question P) :
    questions f (h.add p q) = questions f p + questions f q :=
  (third_in_chart f _ _ _).mp (question_exists h p q).choose_spec.1

theorem Intrinsic.add_assoc (h : Intrinsic P) (p q r : Question P) :
    h.add (h.add p q) r = h.add p (h.add q r) := by
  apply (questions h.recover).injective
  simp only [h.add_in_chart,_root_.add_assoc]

theorem Intrinsic.add_comm (h : Intrinsic P) (p q : Question P) : h.add p q = h.add q p := by
  apply (questions h.recover).injective
  rw [h.add_in_chart,h.add_in_chart,_root_.add_comm]

def blankQuestion (P : Type*) [CompleteLattice P] : Question P := ⟨⊤,.inl rfl⟩

theorem Intrinsic.zero (h : Intrinsic P) (p : Question P) : h.add p (blankQuestion P) = p := by
  apply Subtype.ext
  apply plot_injective h.1
  rw [h.plot_add,blankQuestion,plot_top,toggle_zero]

theorem Intrinsic.twice (h : Intrinsic P) (p : Question P) : h.add p p = blankQuestion P := by
  apply Subtype.ext
  apply plot_injective h.1
  rw [h.plot_add,toggle_same,blankQuestion,plot_top]

#print axioms third_iff
#print axioms question_exists
#print axioms Intrinsic.plot_add
#print axioms questions
#print axioms third_in_chart
#print axioms Intrinsic.add_in_chart
#print axioms Intrinsic.add_assoc
#print axioms Intrinsic.add_comm
#print axioms Intrinsic.zero
#print axioms Intrinsic.twice

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
