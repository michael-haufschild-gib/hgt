import GaloisForLFunctions.HTGeometry.Distinctions.FourCompositions

/-!
# Every natural unital binary law is associative

For a question preserved by the first change, its two outer
occurrences in the extra law cancel. Otherwise its constant
answer wins. This suffices for associativity, including systems
with noncommuting erasures.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I X Y : Type u} {F : I → X → X} {G : I → Y → Y}
  {f g : X → X} {q : X → Y} {x : X} {v w : List I} {i j : I}
variable {A : Set I} {P : Set X} {k : X → X}

theorem retain_reads (a : f ∈ acts F A) (b : g ∈ acts F A) : retain f g ∈ acts F A :=
  comp_acts a (comp_acts a (comp_acts b a))

theorem cancel_outer (p : Uniform f P) (g : X → X) (x : X) :
    retain f g x ∈ P ↔ g (f x) ∈ P := p.square _

theorem retain_assoc (t : Observable F A) (a : f ∈ acts F A) (b : g ∈ acts F A)
    (c : k ∈ acts F A) : retain (retain f g) k = retain f (retain g k) := by
  funext x
  apply observable_iff.mp t
  intro P m
  rcases dichotomy.mp (a _ m) with h|h
  · exact h _ _
  rcases dichotomy.mp (b _ m) with r|r
  · exact (cancel_outer h g _).trans ((r _ _).trans (cancel_outer h (retain g k) x).symm)
  have u : Uniform (retain f g) P := h.comp (h.comp (r.comp h))
  rw [cancel_outer u,cancel_outer h (retain g k),cancel_outer r]
  exact predicts_iff.mp (c _ m) _ _ (cancel_outer h _ _)

theorem possible_pair (t : Observable F A) (a : f ∈ acts F A) (b : g ∈ acts F A) :
    visible Two.{u} X (inputs f g) := by
  apply observable_iff.mpr
  intro x y h
  apply observable_iff.mp t
  intro P m
  apply h P
  intro i _
  rcases two_options i with rfl|rfl
  · exact a P m
  exact b P m

def operation (T : Good Two.{u}) (t : Observable F A) (a : f ∈ acts F A) (b : g ∈ acts F A) :=
  T.val X (inputs f g) (possible_pair t a b)

theorem operation_closed (T : Good Two.{u}) (t : Observable F A) (a : f ∈ acts F A)
    (b : g ∈ acts F A) : operation T t a b ∈ acts F A := by
  rcases four T with ⟨e,rfl⟩|⟨e,rfl⟩
  · cases e
    · exact retain_reads a b
    exact comp_acts (f := f) (g := g) a b
  cases e
  · exact retain_reads b a
  exact comp_acts (f := g) (g := f) b a

theorem all_associative (T : Good Two.{u}) (t : Observable F A) (a : f ∈ acts F A)
    (b : g ∈ acts F A) (c : k ∈ acts F A) :
    operation T t (operation_closed T t a b) c = operation T t a (operation_closed T t b c) := by
  rcases four T with ⟨e,rfl⟩|⟨e,rfl⟩
  · cases e
    · exact retain_assoc t a b c
    rfl
  cases e
  · exact (retain_assoc t c b a).symm
  rfl

theorem four_distinct (a b : Two.{u}) (n : a ≠ b) (s t : Bool) :
    (binaryLaw n s = binaryLaw n t ↔ s = t) ∧ binaryLaw n s ≠ binaryLaw n.symm t := by
  constructor
  · refine ⟨fun e => ?_,fun e => by rw [e]⟩
    have k := edge_binary n s
    rw [e,edge_binary] at k
    cases s <;> cases t <;> simp_all
  intro h
  have k := priority_binary n s
  rw [h] at k
  exact precedes_asymm k (priority_binary _ _)

#print axioms retain_reads
#print axioms cancel_outer
#print axioms retain_assoc
#print axioms possible_pair
#print axioms operation_closed
#print axioms all_associative
#print axioms four_distinct

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
