import GaloisForLFunctions.HTGeometry.Distinctions.OrderedGraphLaws

/-!
# The pair experiments are consequences

Testing a reset against a reset gives precedence. Testing a
reversal against a reset reads an edge in that direction.
All unused inputs are left idle. Equality of these responses
decides equality of natural unital operations in every arity.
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
variable {P : Scope I} {T : Rule P}

def pairInput (i j : I) (f : Two.{u} → Two.{u}) := reset (solo i f) j R

def response (T : Good I) (i j : I) (f : Two.{u} → Two.{u}) :=
  T.val _ (pairInput i j f) (two_visible _) R

theorem spelled (T : Good I) (h : visible I X F) :
    T.val X F h = run F (spelling T.val) :=
  congrArg (fun U : Rule (visible I) => U X F h) (spells T.property.1).symm

theorem occurs (T : Good I) (i : I) : i ∈ spelling T.val :=
  parity_below _ ((full T).ge (Set.mem_univ i))

theorem response_eq (T : Good I) (i j : I) (f : Two.{u} → Two.{u}) :
    response T i j f = run (solo i f) (prior j (spelling T.val)) R := by
  rw [response,spelled]
  exact run_reset (occurs T j) _ R R

theorem priority_probe (T : Good I) (i j : I) :
    precedes T i j ↔ response T i j (fun _ => L) = L := by
  rw [response_eq,seen,priority_at]
  rfl

theorem interaction_probe (T : Good I) (i j : I) :
    i ∈ (datum T).front j ↔ response T i j reverseSide = L := by
  rw [response_eq,odd]
  rfl

theorem edge_probe (T : Good I) (i j : I) :
    joins (graph T) i j ↔ response T i j reverseSide = L ∨ response T j i reverseSide = L := by
  rw [graph_iff,interaction_probe,interaction_probe]

theorem pair_ext {T S : Good I}
    (a : ∀ i j, i ≠ j → response T i j (fun _ => L) = response S i j (fun _ => L))
    (b : ∀ i j, i ≠ j → response T i j reverseSide = response S i j reverseSide) : T = S := by
  apply Synthesis.ext
  · intro i j
    by_cases n : i = j
    · subst j
      exact iff_of_false (prior_avoids i _) (prior_avoids i _)
    rw [priority_probe,priority_probe,a _ _ n]
  intro i j
  by_cases n : i = j
  · subst j
    exact iff_of_false (fun v => v.choose rfl) (fun v => v.choose rfl)
  rw [edge_probe,edge_probe,b _ _ n,b _ _ (Ne.symm n)]

theorem pair_criterion {T S : Good I} :
    T = S ↔ ∀ i j, i ≠ j → ∀ f, response T i j f = response S i j f :=
  ⟨by rintro rfl _ _ _ _; rfl,fun h => pair_ext (fun i j n => h i j n _) (fun i j n => h i j n _)⟩

#print axioms response_eq
#print axioms priority_probe
#print axioms interaction_probe
#print axioms edge_probe
#print axioms pair_ext
#print axioms pair_criterion

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
