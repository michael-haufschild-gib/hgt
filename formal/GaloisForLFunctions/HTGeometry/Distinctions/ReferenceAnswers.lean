import GaloisForLFunctions.HTGeometry.Distinctions.LivingSupport

/-!
# Canonical coarsening and the cost of choosing a reference

One obtains a complete binary experiment from any finite branching
family. The undecidable fact is independent of the reference up to
interchanging truth and falsity exactly when every original reading
has at most two answers. Its abstract set of changes is independent
of the reference in all cases.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

open Observations
variable {I X : Type*} {F : I → Setoid X} {A : Set I} {o x y : X}
  {P : Set X} {D : Set A}
variable {U V : Set X}

@[implicit_reducible] def coarse (F : I → Setoid X) (o : X) (i : I) := questionOf {x | ¬F i o x}

theorem coarse_narrow (F : I → Setoid X) (o : X) (i : A) :
    Narrow (coarse F o i.val) := narrow_question _

theorem unchanged (F : I → Setoid X) (A : Set I) (o : X) :
    pattern (coarse F o) A o = pattern F A o := by
  funext x
  ext i
  change (¬questionOf {x | ¬F i.val o x} o x) ↔ ¬F i.val o x
  simp only [asks,Set.mem_setOf_eq,(F _).refl,not_true_eq_false,false_iff,not_not]

namespace Branches
variable (b : Branches F A U)
include b

theorem coarsened [Finite A] (p : o ∈ U) (P : Set X) :
    Needs (coarse F o) A P ↔ P = evenEvent F A o ∨ P = (evenEvent F A o)ᶜ := by
  have s : Function.Surjective (pattern F A o) := by
    intro D
    obtain ⟨y,_,e⟩ := b.realize p (Set.toFinite D)
    exact ⟨y,e⟩
  rw [decisions (coarse_narrow F o) o]
  simp only [evenEvent,unchanged,s,true_and]

theorem first (p : o ∈ U) (i : A) : First (fun x => i ∈ pattern F A o x) := by
  obtain ⟨y,_,t⟩ := b.realize p (Set.finite_singleton i)
  refine question_first.mpr ⟨⟨y,?_⟩,o,?_⟩
  · change i ∈ pattern F A o y
    rw [t]; exact rfl
  exact fun k => k ((F _).refl _)

theorem report [Finite A] (p : o ∈ U) :
    reports F A o (evenEvent F A o) = evenReports A := by
  have w : o ∈ evenEvent F A o := by
    change Even (pattern F A o o).ncard
    rw [anchor,Set.ncard_empty]
    exact ⟨0,rfl⟩
  ext D
  constructor
  · rintro ⟨x,rfl,v⟩
    exact v.mpr w
  intro k
  obtain ⟨y,_,rfl⟩ := b.realize p (Set.toFinite D)
  exact ⟨y,rfl,iff_of_true k w⟩

theorem reference [Finite A] (a : U.Nonempty) :
    (∀ x ∈ U, ∀ y ∈ U, ∀ o ∈ U,
      ((x ∈ evenEvent F A o ↔ y ∈ evenEvent F A o) ↔ y ∈ evenEvent F A x)) ↔
      (∀ i : A, Narrow (Setoid.comap (Subtype.val : U → X) (F i.val))) := by
  constructor
  · intro k i
    obtain ⟨x,h⟩ := a
    obtain ⟨y,c,v,n⟩ := b x h i
    have t : pattern F A x y = {i} := by
      have r := ((two_lifts i _ _).mp (same_remaining i v x))
      rw [anchor,toggle_zero] at r
      exact r.resolve_left (fun e => Set.eq_empty_iff_forall_notMem.mp e i n)
    have z : y ∉ evenEvent F A x := by
      change ¬ Even (pattern F A x y).ncard
      rw [t,Set.ncard_singleton]
      exact Nat.not_even_one
    by_contra u
    obtain ⟨o,m,l⟩ := Maps.three_classes u (x := ⟨x,h⟩) (y := ⟨y,c⟩) n
    have q : pattern F A o.val y = pattern F A o.val x := by
      ext j
      by_cases e : j = i
      · subst j
        exact iff_of_true (fun r => l ((F _).symm r)) (fun r => m ((F _).symm r))
      exact same_remaining i v _ j e
    apply z
    apply (k _ h _ c _ o.property).mp
    change Even (pattern F A o.val x).ncard ↔ Even (pattern F A o.val y).ncard
    rw [q]
  intro n x g y l o p
  have t : pattern F A x y = toggle (pattern F A o x) (pattern F A o y) := by
    ext i
    rw [mem_toggle]
    change (¬F i.val x y) ↔ ¬(¬F i.val o x ↔ ¬F i.val o y)
    exact not_congr ((Maps.narrow_triangle (n i) ⟨o,p⟩ ⟨x,g⟩ ⟨y,l⟩).trans not_iff_not.symm)
  simp only [evenEvent,Set.mem_setOf_eq,t,toggle_even (Set.toFinite _) (Set.toFinite _)]

end Branches

#print axioms unchanged
#print axioms Branches.coarsened
#print axioms Branches.first
#print axioms Branches.report
#print axioms Branches.reference

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
