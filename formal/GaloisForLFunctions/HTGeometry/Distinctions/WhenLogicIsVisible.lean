import GaloisForLFunctions.HTGeometry.Distinctions.ReconstructionFromAnswers
import GaloisForLFunctions.HTGeometry.Distinctions.SmallStatementOrders

/-!
# Reading the reconstruction threshold from the observations

In a nondegenerate language some label is isolated by an
informative test yet fails to be isolated by another. This
condition needs no access to the size or order of the source.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Answers

variable {X Y : Type*} {A : Set (Setoid B)} {R T : Setoid B} {S : Set (Loss B)}

def Rich {X : Type*} (A : Set (Setoid X)) := ∃ x, Small A x ∧ ¬Zero A x

theorem zero_iff (h : Wide (⊤ : B)) (k : regional S) :
    Zero (answers '' S) x ↔ x = ⊥ := by
  refine ⟨fun t => ?_,?_⟩
  · have m := (isolated_forget h).mp (t _ ⟨_,k _,rfl⟩)
    rwa [compl_top,le_bot_iff] at m
  rintro rfl _ ⟨u,_,rfl⟩
  exact isolated_bound.mpr (by rw [compl_bot]; exact forget_top _)

theorem rich_iff (k : regional S) : Rich (answers '' S) ↔ Ample B := by
  constructor
  · rintro ⟨x,a,d⟩
    have c := (small_test k).mp a
    exact ⟨_,c,fun t => d ((zero_iff (c.up le_top) k).mpr (compl_eq_top.mp t))⟩
  intro h
  obtain ⟨x,b,n⟩ := h
  refine ⟨xᶜ,(small_test k).mpr ?_,mt (zero_iff (b.up le_top) k).mp (mt compl_eq_bot.mp n)⟩
  rwa [compl_compl]

theorem Preserves.small {D : Set (Setoid X)} {E : Set (Setoid Y)}
    {e : X ≃ Y} (h : Preserves e D E) (x : X) (k : Small D x) : Small E (e x) := by
  obtain ⟨R,t,⟨a,b,n,l⟩,f⟩ := k
  exact ⟨_,(h R).mpr t,⟨_,_,fun j => n (e.injective j),(shifted e _ _ _).mpr l⟩,
    (isolated e _ _).mpr f⟩

theorem Preserves.rich {D : Set (Setoid X)} {E : Set (Setoid Y)}
    {e : X ≃ Y} (h : Preserves e D E) (k : Rich D) : Rich E := by
  obtain ⟨x,l,n⟩ := k
  exact ⟨_,h.small _ l,mt (h.zero x).mp n⟩

variable {F : Set (Loss C)} {e : B ≃ C}

theorem Preserves.ample (h : Preserves e (answers '' S) (answers '' F))
    (a : regional S) (b : regional F) : Ample B ↔ Ample C := by
  rw [← rich_iff a,← rich_iff b]
  exact ⟨h.rich,h.symm.rich⟩

theorem automatic (h : Ample B) :
    Preserves e (all B) (all C) ↔ ∀ x y, e x ≤ e y ↔ x ≤ y :=
  ⟨fun t => t.order h ((t.ample all_regional all_regional).mp h) all_regional all_regional,
    preserves_all⟩

theorem automatic_basic (h : Ample B) :
    Preserves e (basic B) (basic C) ↔ ∀ x y, e x ≤ e y ↔ x ≤ y :=
  ⟨fun t => t.order h ((t.ample regions_only regions_only).mp h) regions_only regions_only,
    preserves_basic⟩

theorem same_symmetry (h : Ample B) :
    Preserves e (all B) (all C) ↔ Preserves e (basic B) (basic C) := by
  rw [automatic h,automatic_basic h]

#print axioms zero_iff
#print axioms rich_iff
#print axioms Preserves.small
#print axioms Preserves.ample
#print axioms automatic
#print axioms automatic_basic
#print axioms same_symmetry

end Answers

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
