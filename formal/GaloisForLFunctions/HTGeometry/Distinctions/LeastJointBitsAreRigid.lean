import GaloisForLFunctions.HTGeometry.Distinctions.CoordinatesDeterminedByOneJointBit

/-!
# Minimum joint bits up to a common symmetry

A choice of reference population removes exactly one common symmetry. The resulting coordinates are unique, restrict to every subsystem, and determine every mixed observation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

theorem complete_coordinates {g : Complete M} (i : I) :
    Exhaustive M K ∧ Complete K ↔
      ∃! E, Family M E ∧ E i = Equiv.refl _ ∧ K = jointBit g E := by
  constructor
  · rintro ⟨h,b⟩
    obtain ⟨E,l,_⟩ := h.coordinates g i
    refine ⟨E,⟨l.1,l.origin h.1,l.determines h b⟩,?_⟩
    rintro D ⟨t,a,r⟩
    have u : Coordinates g K i D := r.symm ▸ t.anchored g a
    exact u.unique h.1 l
  rintro ⟨E,⟨h,_,rfl⟩,_⟩
  exact ⟨h.exhaustive g,h.stable g i⟩

/-- All minimum joint records, with no assumptions on the original bit. -/
theorem finite_coordinates [Finite X] [Finite I] (M : Set (Set X))
    (i : I) (K : Set (Set (I × X))) :
    Minimum M K ↔ ∃! E, Family M E ∧ E i = Equiv.refl _ ∧
      K = jointBit (finite_complete M) E := by
  rw [minimum_iff i,← complete_coordinates i]
  exact ⟨fun h => ⟨h,finite_complete _⟩,And.left⟩

/-- The only freedom without a choice of reference copy is one common
change of coordinates. -/
theorem same_joint_bit (g : Complete M) (i : I) (h : Family M E) (t : Family M D) :
    jointBit g E = jointBit g D ↔
      ∃! f, Symmetry M f ∧ ∀ j, (E j).trans f = D j := by
  constructor
  · intro a
    let f := (E i).symm.trans (D i)
    have b (j : I) : (E j).trans f = D j := by
      have q := h.matching g i j
      rw [a] at q
      have l := q.unique ((t.exhaustive g).1 i) (t.matching g i j)
      apply Equiv.ext
      intro R
      have v := congrArg (fun x : Equiv.Perm (Closed M) => D i (x R)) l
      simp only [Equiv.trans_apply,Equiv.apply_symm_apply] at v
      exact v
    refine ⟨f,⟨(h i).inverse.then_do (t i),b⟩,?_⟩
    rintro u ⟨_,w⟩
    apply Equiv.ext
    intro R
    have l := congrArg (fun e : Equiv.Perm (Closed M) => e ((E i).symm R)) (w i)
    rw [Equiv.trans_apply,Equiv.apply_symm_apply] at l
    exact l
  rintro ⟨f,⟨_,w⟩,_⟩
  obtain ⟨P,c,_⟩ := (h.exhaustive g).coordinates g i
  have m (j : I) : (E j).trans (E i).symm = (D j).trans (D i).symm := by
    rw [← w i,← w j]
    apply Equiv.ext
    intro R
    rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.trans_apply,
      Equiv.symm_trans_apply,Equiv.symm_apply_apply]
  have u : Coordinates g (jointBit g D) i P := by
    refine ⟨c.1,fun j => ?_⟩
    rw [(c.2 j).unique ((h.exhaustive g).1 i) (h.matching g i j),m]
    exact t.matching g i j
  exact (c.determines (h.exhaustive g) (h.stable g i)).trans
    (u.determines (t.exhaustive g) (t.stable g i)).symm

def changeIndex (a : J → I) (p : J × X) := (a p.1,p.2)

def restrict (K : Set (Set (I × X))) (a : J → I) :=
  {S : Set (J × X) | changeIndex a '' S ∈ K}

theorem restricts (K : Set (Set (I × X))) (a : J → I) :
    Presents (restrict K a) K (changeIndex a) := fun _ => Iff.rfl

theorem restrict_joint (h : Joint M K) (a : J → I) : Joint M (restrict K a) := by
  intro j S
  rw [← restricts K a,← Set.image_comp]
  exact h (a j) S

theorem Exhaustive.restrict (h : Exhaustive M K) (a : J → I) :
    Exhaustive M (Pool.restrict K a) := by
  refine ⟨restrict_joint h.1 a,fun j U => ?_⟩
  obtain ⟨S,l⟩ := h.2 (a j) (changeIndex a '' U)
  refine ⟨S,(restricts K a).reflects _ _ ?_⟩
  rw [← Set.image_comp]
  exact l

theorem Matches.remap (a : J → I) {j k : J}
    (l : Matches g K (port (a j)) (port (a k)) e) :
    Matches g (Pool.restrict K a) (port j) (port k) e :=
  Matches.restrict (restricts K a) l

theorem jointBit_restrict (g : Complete M) (E : I → Equiv.Perm (Closed M)) (a : J → I) :
    restrict (jointBit g E) a = jointBit g (E ∘ a) := by
  apply Set.ext
  intro S
  change (close g (out _ (changeIndex a '' S))).val ∈ M ↔ _
  rw [out_maps]
  rfl

#print axioms complete_coordinates
#print axioms finite_coordinates
#print axioms same_joint_bit
#print axioms restricts
#print axioms restrict_joint
#print axioms Exhaustive.restrict
#print axioms Matches.remap
#print axioms jointBit_restrict

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
