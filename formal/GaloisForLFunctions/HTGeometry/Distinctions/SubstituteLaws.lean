import GaloisForLFunctions.HTGeometry.Distinctions.PairProbes

/-!
# Substitution into disjoint groups of inputs

Partition the input labels by an arbitrary map. First combine
each fibre, then combine the results. A predictable question
remains predictable throughout, so this is again an operation
of the same kind. Empty fibres and singleton fibres are allowed.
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

variable {J K : Type u} {π : J → I} {H : J → X → X} {D : J → Y → Y}

theorem run_reads {Q : Set X} (t : Q ∈ questions F Set.univ) (w : List I) :
    Predicts (run F w) Q := by
  induction w with
  | nil => exact ⟨id,fun _ => Iff.rfl⟩
  | cons i w h => exact (t i (Set.mem_univ i)).comp h

theorem run_idle (l : ∀ i, F i = id) (w : List I) : run F w = id := by
  induction w with
  | nil => rfl
  | cons i w h => rw [run,l,h]; rfl

theorem idle (T : Good I) (h : visible I X F) (l : ∀ i, F i = id) : T.val _ F h = id :=
  (spelled T h).trans (run_idle l _)

theorem lone (T : Good I) (h : visible I X F) (i : I) (l : ∀ j, j ≠ i → F j = id) :
    T.val _ F h = F i := by
  have s : F = solo i (F i) := by
    funext j
    by_cases e : j = i
    · rw [solo,if_pos e,e]
    rw [solo,if_neg e,l j e]
  have k : visible I X (solo i (F i)) := by rw [← s]; exact h
  exact (spelled T h).trans ((congrArg (fun K => run K (spelling T.val)) s).trans
    ((spelled T k).symm.trans (T.property.2 X i (F i) k)))

abbrev fibre (π : J → I) (i : I) := {j : J // π j = i}

abbrev sectionAt (π : J → I) (x : J) : fibre π (π x) := ⟨x,rfl⟩

def restrictTo (π : J → I) (H : J → X → X) (i : I) (a : fibre π i) := H a.val

theorem restrict_visible (π : J → I) (s : visible J X H) (i : I) :
    visible (fibre π i) X (restrictTo π H i) :=
  observable_iff.mpr fun x y t => observable_iff.mp s x y fun _ g =>
    t _ fun _ _ => g _ (Set.mem_univ _)

abbrev Local (π : J → I) := ∀ i, Good (fibre π i)

def results (U : Local π) (s : visible J X H) (i : I) :=
  (U i).val X (restrictTo π H i) (restrict_visible π s i)

theorem results_visible (U : Local π) (s : visible J X H) : visible I X (results U s) := by
  apply observable_iff.mpr
  intro x y t
  apply observable_iff.mp s
  intro Q q
  apply t Q
  intro i _
  rw [results,spelled]
  exact run_reads (fun _ _ => q _ (Set.mem_univ _)) _

def combine (T : Good I) (U : Local π) : Rule (visible J) :=
  fun X _ s => T.val X _ (results_visible U s)

theorem combine_natural (T : Good I) (U : Local π) : Natural (combine T U) := by
  intro X Y H D s t q k
  apply T.property.1
  intro i _
  exact (U i).property.1 _ _ _ _ _ _ _ (fun _ _ => k _ (Set.mem_univ _))

theorem result_idle (U : Local π) (s : visible J X H) (i : I)
    (l : ∀ j, π j = i → H j = id) : results U s i = id :=
  idle (U i) _ (fun j => l _ j.property)

theorem one_group (T : Good I) (U : Local π) (s : visible J X H) (i : I)
    (l : ∀ j, π j ≠ i → H j = id) : combine T U X H s = results U s i :=
  lone T _ i fun k a => result_idle U s k fun j e => l j fun g => a (e.symm.trans g)

theorem one_active (U : Local π) (s : visible J X H) (a : J)
    (l : ∀ j, π j = π a → j ≠ a → H j = id) : results U s (π a) = H a :=
  lone (U _) _ (sectionAt π a) fun j k => l _ j.property fun e => k (Subtype.ext e)

theorem combine_unital (T : Good I) (U : Local π) : Unital (combine T U) := by
  intro X a f s
  have m (j : J) (n : j ≠ a) : solo a f j = id := if_neg n
  rw [one_group T U s (π a) (fun j e => m j fun l => e (congrArg π l)),
    one_active U s a (fun j _ => m j),solo,if_pos rfl]

def substitute (T : Good I) (U : Local π) : Good J :=
  ⟨_,combine_natural T U,combine_unital T U⟩

#print axioms run_reads
#print axioms lone
#print axioms restrict_visible
#print axioms results_visible
#print axioms combine_natural
#print axioms one_group
#print axioms one_active
#print axioms combine_unital
#print axioms substitute

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
