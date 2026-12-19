import GaloisForLFunctions.HTGeometry.Distinctions.AllExternalReadings

/-!
# Geometry and weights of a least population

A difference of histories is the set of separating
coordinates. Such differences add by symmetric difference.
Every direction induces a unique translation with fixed
exterior. The weight character is parity.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

variable {I X R : Type*} [Fintype X] [AddCommGroup R]
  {F : I → Setoid X} {w : X → R} {A B : Set I} {o x y z v : X}
  {i j k : I} {D E : Set A} {C U : Set X}


namespace Tight

variable (t : Tight F w A)
include t

theorem inject (a : o ∈ occupied w) (b : x ∈ occupied w)
    (c : y ∈ occupied w) (e : pattern F A o x = pattern F A o y) : x = y :=
  congrArg Subtype.val (@(t.cube a).1 ⟨x,b⟩ ⟨y,c⟩ e)

theorem add (a : o ∈ occupied w) (b : x ∈ occupied w) (c : y ∈ occupied w) :
    pattern F A x y = toggle (pattern F A o x) (pattern F A o y) := by
  apply Set.ext
  intro i
  rw [mem_toggle]
  exact not_congr (t.labels a b c i)

theorem reverse (a : x ∈ occupied w) (b : y ∈ occupied w) :
    pattern F A x y = pattern F A y x := by
  rw [t.add a b a,anchor,toggle_zero]

theorem weight (a : x ∈ occupied w) (b : y ∈ occupied w) :
    w y = if Even (pattern F A x y).ncard then w x else -w x := by
  have r := t.1.alternating x (pattern F A x y)
  have e := total_isolated (w := w) (C := cell F A x (pattern F A x y))
    (x := y) rfl (fun _ p q => t.inject a b p (Eq.symm q))
  have l := total_isolated (w := w) (C := block F A x)
    (x := x) (fun i _ => (F i).refl _) (fun _ p q => t.separated a p q)
  rw [excess,e,l] at r
  exact r

theorem translate_exists (a : x ∈ occupied w) (D : Set A) :
    ∃ y ∈ occupied w, pattern F A x y = D := by
  obtain ⟨y,b⟩ := (t.cube a).2 D
  exact ⟨_,y.property,b⟩

def translate (t : Tight F w A) (D : Set A) (x : X) :=
  if a : x ∈ occupied w then (t.translate_exists a D).choose else x

theorem translated (a : x ∈ occupied w) (D : Set A) :
    t.translate D x ∈ occupied w ∧ pattern F A x (t.translate D x) = D := by
  rw [translate,dif_pos a]
  exact (t.translate_exists a D).choose_spec

theorem translate_twice (D : Set A) : Function.Involutive (t.translate D) := by
  intro x
  by_cases b : x ∈ occupied w
  · obtain ⟨a,e⟩ := t.translated b D
    obtain ⟨c,g⟩ := t.translated a D
    exact t.inject a c b (g.trans ((t.reverse b a).symm.trans e).symm)
  have h : t.translate D x = x := dif_neg b
  rw [h,h]

theorem translate_comp (D E : Set A) : t.translate D ∘ t.translate E = t.translate (toggle D E) := by
  funext x
  by_cases p : x ∈ occupied w
  · obtain ⟨a,d⟩ := t.translated p (toggle D E)
    obtain ⟨b,g⟩ := t.translated p E
    obtain ⟨c,h⟩ := t.translated b D
    apply t.inject p c a
    rw [t.add b p c,t.reverse b p,g,h,d,toggle_commute]
  rw [Function.comp_apply,translate,translate,translate,dif_neg p,dif_neg p,dif_neg p]

theorem changes_every (p : x ∈ occupied w) (n : D ≠ ∅) : t.translate D x ≠ x :=
  fun e => n (((t.translated p D).2.symm.trans (congrArg _ e)).trans (anchor _ _ _))

theorem translate_any (p : x ∈ occupied w) (q : y ∈ occupied w) :
    ∃! D, t.translate D x = y := by
  refine ⟨pattern F A x y,?_,fun D e => ?_⟩
  · obtain ⟨b,l⟩ := t.translated p (pattern F A x y)
    exact t.inject p b q l
  exact (t.translated p D).2.symm.trans (congrArg _ e)

end Tight


#print axioms Tight.inject
#print axioms Tight.add
#print axioms Tight.reverse
#print axioms Tight.weight
#print axioms Tight.translate_exists
#print axioms Tight.translated
#print axioms Tight.translate_twice
#print axioms Tight.translate_comp
#print axioms Tight.changes_every
#print axioms Tight.translate_any

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
