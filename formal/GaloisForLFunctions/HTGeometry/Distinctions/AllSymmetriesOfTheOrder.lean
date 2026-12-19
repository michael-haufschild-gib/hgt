import GaloisForLFunctions.HTGeometry.Distinctions.OrderOfTheObservableStates

/-!
# Every symmetry of the ordered colours gives a possible change

A union is the least upper bound of its members. Its action, even on infinite collections, follows from invariance of the order alone.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {g : Complete M} {e f : Equiv.Perm (Closed M)} {R W : Closed M}

theorem Symmetry.above (h : Symmetry M e) : e R ≤ W ↔ R ≤ e.symm W := by
  rw [← h.1 R (e.symm W),Equiv.apply_symm_apply]

/-- The action on unions of any arity is determined by the order. -/
theorem Induces.pooled (h : Symmetry M e) (t : Induces g F e) (A : Set (Set X)) :
    close g (⋃₀ (F '' A)) = e (close g (⋃₀ A)) := by
  have l (R : Closed M) : close g (⋃₀ (F '' A)) ≤ R ↔ e (close g (⋃₀ A)) ≤ R := by
    rw [is_upper,h.above,is_upper]
    constructor
    · intro a S b
      exact h.above.mp ((t S) ▸ a _ ⟨S,b,rfl⟩)
    rintro a _ ⟨S,b,rfl⟩
    rw [t]
    exact h.above.mpr (a S b)
  exact le_antisymm ((l _).mpr le_rfl) ((l _).mp le_rfl)

theorem Induces.permitted (h : Symmetry M e) (t : Induces g F e) : Permitted M F := by
  intro A
  rw [← colour g, t.pooled h, h.2, colour]

theorem Induces.covers (t : Induces g F e) : Covers M F := by
  intro S
  refine ⟨(e.symm (close g S)).val,(close_equal g).mp ?_⟩
  rw [t,back,Equiv.apply_symm_apply]

/-- No separation of the original points is needed for this classification. -/
theorem order_classification (g : Complete M) :
    Permitted M F ∧ Covers M F ↔ ∃! e, Symmetry M e ∧ Induces g F e := by
  constructor
  · rintro ⟨h,c⟩
    obtain ⟨e,t⟩ := h.induced c g
    exact ⟨e,⟨h.symmetry c t,t⟩,fun _ a => a.2.unique t⟩
  rintro ⟨e,⟨h,t⟩,_⟩
  exact ⟨t.permitted h,t.covers⟩

theorem order_finite (g : Complete M) (k : Few M) :
    Permitted M F ↔ ∃! e, Symmetry M e ∧ Induces g F e := by
  rw [← order_classification]
  exact ⟨fun h => ⟨h,h.covers k⟩,And.left⟩

def lift (g : Complete M) (e : Equiv.Perm (Closed M)) (S : Set X) := (e (close g S)).val

theorem lift_acts (g : Complete M) (e : Equiv.Perm (Closed M)) :
    Induces g (lift g e) e := fun _ => back _ _

theorem Induces.same (t : Induces g F e) (b : Induces g G f) :
    Same M F G ↔ e = f := by
  refine ⟨fun h => t.unique ?_,?_⟩
  · exact fun S => ((close_equal g).mpr (h S)).trans (b S)
  rintro rfl S
  exact (close_equal g).mp ((t S).trans (b S).symm)

theorem Induces.comp (t : Induces g F e) (b : Induces g G f) :
    Induces g (F ∘ G) (f.trans e) := fun S => (t (G S)).trans (congrArg _ (b S))

theorem Induces.law (t : Induces g F e) (b : Induces g G f) :
    After M F G H ↔ Induces g H (f.trans e) := by
  rw [after_iff]
  have l := t.comp b
  exact ⟨fun q S => ((close_equal g).mpr (q S)).trans (l S),
    fun q S => (close_equal g).mp ((q S).trans (l S).symm)⟩

#print axioms Symmetry.above
#print axioms Induces.pooled
#print axioms Induces.permitted
#print axioms Induces.covers
#print axioms order_classification
#print axioms order_finite
#print axioms lift_acts
#print axioms Induces.same
#print axioms Induces.comp
#print axioms Induces.law

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
