import GaloisForLFunctions.HTGeometry.Distinctions.FiniteSeparation

/-!
# Predicting a question from its own answer

A change is an arbitrary function on states. Try all unary
questions and ask whether the new answer can be calculated from
the old answer to that same question. The states are observable
together when the successful questions distinguish them.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

/-- A question can predict its own next answer. -/
def Predicts (f : X → X) (P : Set X) :=
  ∃ u : Prop → Prop, ∀ x, f x ∈ P ↔ u (x ∈ P)

def questions (F : I → X → X) (A : Set I) :=
  {P | ∀ i ∈ A, Predicts (F i) P}

def answer (F : I → X → X) (A : Set I) (x : X) :=
  {p : questions F A | x ∈ p.val}

/-- The raw input is a family of unary maps. No question is designated. -/
def Observable (F : I → X → X) (A : Set I) :=
  Function.Injective (answer F A)

def Uniform (f : X → X) (P : Set X) :=
  ∀ x y, (f x ∈ P ↔ f y ∈ P) ↔ (x ∈ P ↔ y ∈ P)

def Constant (f : X → X) (P : Set X) :=
  ∀ x y, f x ∈ P ↔ f y ∈ P

theorem same_answer :
    answer F A x = answer F A y ↔ ∀ P ∈ questions F A, (x ∈ P ↔ y ∈ P) :=
  ⟨fun e _ p => Set.ext_iff.mp e ⟨_,p⟩,fun h => Set.ext fun p => h _ p.property⟩

theorem observable_iff : Observable F A ↔
    ∀ x y, (∀ P ∈ questions F A, (x ∈ P ↔ y ∈ P)) → x = y :=
  ⟨fun h _ _ t => h (same_answer.mpr t),fun h _ _ e => h _ _ (same_answer.mp e)⟩

theorem Observable.down (h : Observable F A) (l : B ⊆ A) : Observable F B :=
  observable_iff.mpr fun x y v => observable_iff.mp h x y fun _ t =>
    v _ (fun _ a => t _ (l a))

theorem predicts_iff : Predicts f P ↔
    ∀ x y, (x ∈ P ↔ y ∈ P) → (f x ∈ P ↔ f y ∈ P) := by
  constructor
  · rintro ⟨u,h⟩ x y e
    rw [h,h,e]
  intro t
  exact ⟨fun p => ∃ x, (x ∈ P ↔ p) ∧ f x ∈ P,fun y =>
    ⟨fun h => ⟨y,Iff.rfl,h⟩,fun ⟨x,e,h⟩ => (t x y e).mp h⟩⟩

theorem predicts_forms : Predicts f P ↔
    f ⁻¹' P = ∅ ∨ f ⁻¹' P = Set.univ ∨ f ⁻¹' P = P ∨ f ⁻¹' P = Pᶜ := by
  constructor
  · rintro ⟨u,t⟩
    have k (x : X) : f x ∈ P ↔ if x ∈ P then u True else u False := by
      rw [t]
      by_cases b : x ∈ P <;> simp only [b,if_true,if_false]
    by_cases a : u True <;> by_cases b : u False
    · exact Or.inr (Or.inl (Set.ext fun x => by simp [Set.mem_preimage,k,a,b]))
    · exact Or.inr (Or.inr (Or.inl (Set.ext fun x => by simp [Set.mem_preimage,k,a,b])))
    · exact Or.inr (Or.inr (Or.inr (Set.ext fun x => by simp [Set.mem_preimage,k,a,b])))
    exact Or.inl (Set.ext fun x => by simp [Set.mem_preimage,k,a,b])
  rintro (e|e|e|e)
  · exact ⟨fun _ => False,fun x => Set.ext_iff.mp e x⟩
  · exact ⟨fun _ => True,fun x => Set.ext_iff.mp e x⟩
  · exact ⟨id,fun x => Set.ext_iff.mp e x⟩
  exact ⟨Not,fun x => Set.ext_iff.mp e x⟩

theorem dichotomy : Predicts f P ↔ Constant f P ∨ Uniform f P := by
  constructor
  · intro h
    rcases predicts_forms.mp h with e|e|e|e
    · exact Or.inl fun x y => (Set.ext_iff.mp e x).trans (Set.ext_iff.mp e y).symm
    · exact Or.inl fun x y => (Set.ext_iff.mp e x).trans (Set.ext_iff.mp e y).symm
    · exact Or.inr fun x y => iff_congr (Set.ext_iff.mp e x) (Set.ext_iff.mp e y)
    exact Or.inr fun x y => (iff_congr (Set.ext_iff.mp e x) (Set.ext_iff.mp e y)).trans
      (not_iff_not (a := x ∈ P) (b := y ∈ P))
  rintro (c|u)
  · exact predicts_iff.mpr fun x y _ => c x y
  exact predicts_iff.mpr fun x y => (u x y).mpr

theorem by_order : Predicts f P ↔
    Bit.restrict f (Bit.cut P) = 0 ∨ Bit.restrict f (Bit.cut P) = Bit.cut P := by
  rw [dichotomy]
  have eq (x y : X) :
      (Bit.restrict f (Bit.cut P)).obs x y ↔ (f x ∈ P ↔ f y ∈ P) := asks _ _ _
  have a (x y : X) : (Bit.cut P).obs x y ↔ (x ∈ P ↔ y ∈ P) := asks _ _ _
  refine or_congr ⟨fun c => Bit.ext fun x y => iff_of_true ((eq x y).mpr (c x y))
    (Bit.zero_at _ _),fun e x y => (eq x y).mp (by rw [e]; exact Bit.zero_at _ _)⟩ ?_
  exact ⟨fun u => Bit.ext fun x y => (eq x y).trans ((u _ _).trans (a _ _).symm),
    fun e x y => (eq x y).symm.trans (by rw [e]; exact a _ _)⟩

theorem Predicts.comp (t : Predicts f P) (u : Predicts g P) : Predicts (f ∘ g) P :=
  predicts_iff.mpr fun x y e => predicts_iff.mp t _ _ (predicts_iff.mp u x y e)

theorem Uniform.comp (t : Uniform f P) (u : Uniform g P) : Uniform (f ∘ g) P :=
  fun x y => (t _ _).trans (u x y)

#print axioms observable_iff
#print axioms Observable.down
#print axioms predicts_iff
#print axioms predicts_forms
#print axioms dichotomy
#print axioms by_order
#print axioms Predicts.comp

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
