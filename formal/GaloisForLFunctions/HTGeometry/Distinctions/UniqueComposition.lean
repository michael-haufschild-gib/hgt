import GaloisForLFunctions.HTGeometry.Distinctions.ReversibleLaws

/-!
# The unique composition law for reversible observable inputs

Requiring recovery of each single active input forces the
finite subset to contain every label. This gives both the
arity bound and uniqueness, without any symmetry requirement.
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

theorem listed_solo {D : Set I} (v : Listing (solo i f) D g) :
    g = if i ∈ D then f else id := by
  induction v with
  | nil => exact (if_neg (Set.notMem_empty _)).symm
  | @add j D g n v h =>
    by_cases e : j = i
    · subst j
      rw [solo,if_pos rfl,h,if_neg n,if_pos (Set.mem_insert _ _)]
      rfl
    have l : i ∈ insert j D ↔ i ∈ D := or_iff_right (Ne.symm e)
    rw [solo,if_neg e,h,l]
    rfl

theorem solo_shift (i : I) : reversible I (Cube I) (solo i (shift i)) := by
  refine ⟨observable_iff.mpr ?_,?_⟩
  · intro D E h
    refine Subtype.ext (Set.ext fun j => ?_)
    apply h {U : Cube I | j ∈ U.val}
    intro k _
    by_cases e : k = i
    · rw [solo,if_pos e]
      exact shift_question j i (Set.mem_univ _)
    rw [solo,if_neg e]
    exact ⟨id,fun _ => Iff.rfl⟩
  intro j _ D
  by_cases e : j = i
  · rw [solo,if_pos e]
    exact ⟨_,shift_twice i D⟩
  rw [solo,if_neg e]
  exact ⟨_,rfl⟩

theorem shift_active (i : I) : id ≠ shift i := by
  intro t
  have k := congrArg Subtype.val (congrFun t (start I))
  change (∅ : Set I) = toggle {i} ∅ at k
  rw [toggle_zero] at k
  exact Set.notMem_empty i (k.ge (show i ∈ ({i} : Set I) from rfl))

theorem unital_cube (D : Cube I) : Unital (fromCube D) ↔ D.val = Set.univ := by
  constructor
  · intro h
    refine Set.eq_univ_of_forall fun i => ?_
    by_contra v
    have l : move (solo i (shift i)) D.val = id :=
      (listed_solo (listed _ D.property.1)).trans (if_neg v)
    exact shift_active i (l.symm.trans (h _ i _ (solo_shift i)))
  intro g X i f _
  exact (listed_solo (listed _ D.property.1)).trans (if_pos (g.ge (Set.mem_univ _)))

theorem forced {T : Rule (reversible I)} (h : Natural T) (t : Unital T) :
    Finite I ∧ ∀ (X : Type u) (F : I → X → X) (p : reversible I X F),
      T X F p = move F Set.univ := by
  have l := (unital_cube (onCube T)).mp (by rw [from_on h]; exact t)
  have a := (onCube T).property.1
  rw [l] at a
  refine ⟨Set.finite_univ_iff.mp a,fun X F p => ?_⟩
  calc
    T X F p = fromCube (onCube T) X F p :=
      congrArg (fun t : Rule (reversible I) => t X F p) (from_on h).symm
    _ = move F Set.univ := congrArg (move F) l

theorem existence (I : Type u) : (∃! T : Rule (reversible I), Natural T ∧ Unital T) ↔ Finite I := by
  constructor
  · rintro ⟨_,⟨h,t⟩,_⟩
    exact (forced h t).1
  intro s
  let D : Cube I := ⟨Set.univ,whole (Set.toFinite _)⟩
  exact ⟨_,⟨natural_cube D,(unital_cube D).mpr rfl⟩,fun T k =>
    funext fun X => funext fun F => funext fun p => (forced k.1 k.2).2 X F p⟩

#print axioms listed_solo
#print axioms solo_shift
#print axioms unital_cube
#print axioms forced
#print axioms existence

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
