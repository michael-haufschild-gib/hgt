import GaloisForLFunctions.HTGeometry.Distinctions.InducedLaws

/-!
# Local data sufficient to compare laws

Record the precedence and the interaction of an ordered choice
of two labels. Reversing that choice loses no information,
and matching these data everywhere suffices for equality.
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
variable {A B C : Set I} {a b c : J} {T₁ T₂ : Good I}

def view (T : Good I) (i j : I) := (precedes T i j, joins (graph T) i j)

theorem view_iff (T : Good I) (U : Good J) (i j : I) (a b : J) :
    view T i j = view U a b ↔
    (precedes T i j ↔ precedes U a b) ∧ (joins (graph T) i j ↔ joins (graph U) a b) :=
  ⟨fun e => ⟨Iff.of_eq (congrArg Prod.fst e),Iff.of_eq (congrArg Prod.snd e)⟩,
    fun h => Prod.ext (propext h.1) (propext h.2)⟩

theorem precedes_iff_not (T : Good I) (n : i ≠ j) :
    precedes T i j ↔ ¬ precedes T j i :=
  ⟨precedes_asymm,fun v => (precedes_total ((all_inputs T).2 i) n).resolve_right v⟩

theorem view_rev {T : Good I} {U : Good J} (n : i ≠ j) (m : a ≠ b)
    (v : view T i j = view U a b) : view T j i = view U b a := by
  obtain ⟨p,q⟩ := (view_iff _ _ _ _ _ _).mp v
  apply (view_iff _ _ _ _ _ _).mpr
  exact ⟨(precedes_iff_not T n.symm).trans ((not_congr p).trans (precedes_iff_not U m.symm).symm),
    joins_symm.trans (q.trans joins_symm)⟩

theorem view_self (T : Good I) (i : I) : view T i i = (False,False) :=
  Prod.ext (propext (iff_false_intro fun g => precedes_ne g rfl))
    (propext (iff_false_intro fun g => g.choose rfl))

theorem by_view (e : ∀ i j, i ≠ j → view T₁ i j = view T₂ i j) : T₁ = T₂ := by
  have l (i j : I) : view T₁ i j = view T₂ i j := by
    by_cases n : i = j
    · subst j; rw [view_self,view_self]
    exact e i j n
  exact Synthesis.ext (fun i j => ((view_iff _ _ _ _ _ _).mp (l i j)).1)
    (fun i j => ((view_iff _ _ _ _ _ _).mp (l i j)).2)

theorem view_within (T : Good I) (U : Local π) (a b : fibre π i) :
    view (substitute T U) a.val b.val = view (U i) a b :=
  (view_iff _ _ _ _ _ _).mpr (within T U a b)

theorem view_across (T : Good I) (U : Local π) (n : π a ≠ π b) :
    view (substitute T U) a b = view T (π a) (π b) :=
  (view_iff _ _ _ _ _ _).mpr (across T U n)

theorem view_induced {e : I → J} (u : Function.Injective e) (T : Good J) (i j : I) :
    view (induced u T) i j = view T (e i) (e j) :=
  (view_iff _ _ _ _ _ _).mpr (restriction u T i j)

theorem law_singleton [Subsingleton I] (T U : Good I) : T = U :=
  by_view fun _ _ n => (n (Subsingleton.elim _ _)).elim

#print axioms view_iff
#print axioms view_rev
#print axioms by_view
#print axioms view_within
#print axioms view_across
#print axioms view_induced
#print axioms law_singleton

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
