import GaloisForLFunctions.HTGeometry.Distinctions.ObservableLawClassification

/-!
# Single active input on observable sources

Successive applications of a single readable change stabilize
after the first step up to alternation. Exactly the words having
odd total parity at every label give the required identity.
Repetitions can still change what happens before a reset.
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

theorem single_alternates (c : ∀ x, f (f (f x)) = f x) (i : I) (w : List I) :
    run (solo i f) w = if i ∈ parity w then f else if i ∈ letters w then f ∘ f else id := by
  induction w with
  | nil => simp [letters_nil,run,parity]
  | cons j w h =>
    rw [run,h,letters_cons,Set.mem_insert_iff,parity,mem_toggle,Set.mem_singleton_iff,solo]
    by_cases e : j = i
    · subst j
      by_cases a : i ∈ parity w
      · simp [a]
      by_cases t : i ∈ letters w
      · simp [a,t]
        exact funext c
      simp [a,t]
    simp [e,Ne.symm e]

theorem unital_visible : Unital (word (visible I) w) ↔ parity w = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro i
    apply (odd _ _).mp
    exact (congrFun (h _ i reverseSide (two_visible _)) R).trans (if_neg different.symm)
  intro t X i f p
  have m : f ∈ acts (solo i f) Set.univ := by
    have u := basic (F := solo i f) (Set.mem_univ i)
    rwa [solo,if_pos rfl] at u
  exact (single_alternates (Observable.cubic p m) i w).trans (if_pos (t.ge (Set.mem_univ i)))

abbrev Good (I : Type u) := {T : Rule (visible I) // Natural T ∧ Unital T}

def goodWord (t : parity w = Set.univ) : Good I :=
  ⟨_,natural_word _ w,unital_visible.mpr t⟩

def datum (T : Good I) := profile (spelling T.val)

theorem datum_word (t : parity w = Set.univ) : datum (goodWord t) = profile w :=
  describes w

theorem full (T : Good I) : (datum T).total = Set.univ :=
  unital_visible.mp (show Unital (word (visible I) (spelling T.val)) from
    by rw [spells T.property.1]; exact T.property.2)

theorem all_inputs (T : Good I) : Once (datum T).order :=
  ⟨(datum T).distinct,fun i => (datum T).supported ((full T).ge (Set.mem_univ i))⟩

theorem datum_injective (I : Type u) : Function.Injective (datum (I := I)) := by
  intro T U h
  exact Subtype.ext ((spells T.property.1).symm.trans ((profile_iff.mp h).trans (spells U.property.1)))

theorem good_data (p : Profile I) : (∃ T : Good I, datum T = p) ↔ p.total = Set.univ := by
  constructor
  · rintro ⟨T,rfl⟩
    exact full T
  intro q
  obtain ⟨w,rfl⟩ := every_profile p
  exact ⟨_,datum_word (w := w) q⟩

theorem finite_arity (I : Type u) : Nonempty (Good I) ↔ Finite I := by
  constructor
  · rintro ⟨T⟩
    exact (all_inputs T).finite
  intro a
  obtain ⟨w,h,t⟩ := enumerate (Set.toFinite (Set.univ : Set I))
  exact ⟨goodWord ((parity_once h).trans t)⟩

#print axioms single_alternates
#print axioms unital_visible
#print axioms datum_word
#print axioms full
#print axioms all_inputs
#print axioms datum_injective
#print axioms good_data
#print axioms finite_arity

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
