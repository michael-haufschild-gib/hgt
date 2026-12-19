import GaloisForLFunctions.HTGeometry.Distinctions.SelfPrediction

/-!
# Forgetting or reversing a distinction

The fate of an unnamed question is entirely determined by the
unary change. A surviving question either keeps both answers
or reverses them everywhere. A surjection cannot erase it.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

theorem Uniform.same (h : Uniform f P) (x y : X) :
    (f x ∈ P ↔ x ∈ P) ↔ (f y ∈ P ↔ y ∈ P) := by
  have v := h x y
  tauto

theorem Uniform.square (h : Uniform f P) (x : X) : f (f x) ∈ P ↔ x ∈ P := by
  have v := h x (f x)
  tauto

theorem Uniform.commute (h : Uniform f P) (t : Uniform g P) (x : X) :
    f (g x) ∈ P ↔ g (f x) ∈ P := by
  have a := h x (g x)
  have b := t x (f x)
  tauto

theorem Uniform.fixed (h : Uniform f P) (e : f x = x) (y : X) : f y ∈ P ↔ y ∈ P :=
  (h.same x y).mp (by rw [e])

theorem Predicts.onto (q : Predicts f P) (s : Function.Surjective f) : Uniform f P := by
  rcases dichotomy.mp q with c|t
  · intro x y
    obtain ⟨a,rfl⟩ := s x
    obtain ⟨b,rfl⟩ := s y
    exact iff_of_true (c _ _) (c _ _)
  exact t

def acts (F : I → X → X) (A : Set I) :=
  {f : X → X | ∀ P ∈ questions F A, Predicts f P}

def units (F : I → X → X) (A : Set I) :=
  {f : X → X | ∀ P ∈ questions F A, Uniform f P}

theorem basic (a : i ∈ A) : F i ∈ acts F A := fun _ h => h _ a

theorem in_acts (t : f ∈ units F A) : f ∈ acts F A :=
  fun _ h => dichotomy.mpr (Or.inr (t _ h))

theorem onto_unit (t : f ∈ acts F A) (s : Function.Surjective f) : f ∈ units F A :=
  fun _ h => (t _ h).onto s

theorem comp_acts (s : f ∈ acts F A) (t : g ∈ acts F A) : f ∘ g ∈ acts F A :=
  fun _ h => (s _ h).comp (t _ h)

theorem comp_units (s : f ∈ units F A) (t : g ∈ units F A) : f ∘ g ∈ units F A :=
  fun _ h => (s _ h).comp (t _ h)

namespace Observable

theorem cubic (o : Observable F A) (t : f ∈ acts F A) (x : X) : f (f (f x)) = f x := by
  apply observable_iff.mp o
  intro P p
  rcases dichotomy.mp (t P p) with h|h
  · exact h _ _
  exact h.square _

theorem fixed (o : Observable F A) (t : f ∈ acts F A) (e : f x = x) (y : X) :
    f (f y) = f y := by
  apply observable_iff.mp o
  intro P p
  rcases dichotomy.mp (t P p) with h|h
  · exact h _ _
  exact h.fixed e _

theorem unit_square (o : Observable F A) (t : f ∈ units F A) (x : X) : f (f x) = x :=
  observable_iff.mp o _ _ fun _ p => (t _ p).square _

theorem unit_commute (o : Observable F A) (t : f ∈ units F A) (u : g ∈ units F A)
    (x : X) : f (g x) = g (f x) :=
  observable_iff.mp o _ _ fun _ p => (t _ p).commute (u _ p) _

theorem free (o : Observable F A) (t : f ∈ units F A) (e : f x = x) : f = id :=
  funext fun y => observable_iff.mp o _ _ fun _ p => (t _ p).fixed e y

theorem unit_iff (o : Observable F A) (t : f ∈ acts F A) :
    f ∈ units F A ↔ Function.Surjective f :=
  ⟨fun k y => ⟨f y,o.unit_square k y⟩,onto_unit t⟩

theorem injective_iff (o : Observable F A) (t : f ∈ acts F A) :
    Function.Injective f ↔ Function.Surjective f :=
  ⟨fun a x => ⟨f x,a (o.cubic t x)⟩,fun s _ _ e =>
    (o.unit_square (onto_unit t s) _).symm.trans
      ((congrArg f e).trans (o.unit_square (onto_unit t s) _))⟩

/-- Once a place has been erased, a later unary answer cannot recover it. -/
theorem absorption (o : Observable F A) (t : f ∈ acts F A) (u : g ∈ acts F A)
    (x : X) : f (g (f (f x))) = f (g x) := by
  apply observable_iff.mp o
  intro P p
  rcases dichotomy.mp (t P p) with h|h
  · exact h _ _
  exact (h _ _).mpr (predicts_iff.mp (u P p) _ _ (h.square x))

end Observable

#print axioms Uniform.square
#print axioms Uniform.commute
#print axioms Predicts.onto
#print axioms Observable.cubic
#print axioms Observable.fixed
#print axioms Observable.unit_square
#print axioms Observable.unit_commute
#print axioms Observable.free
#print axioms Observable.injective_iff
#print axioms Observable.absorption

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
