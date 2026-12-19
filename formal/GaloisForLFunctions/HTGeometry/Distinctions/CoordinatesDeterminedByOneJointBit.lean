import GaloisForLFunctions.HTGeometry.Distinctions.AllJointBitsOfLeastRank

/-!
# Reading coordinates on every copy from a single joint record

Each population in an exhaustive record determines a reference system. Profile equality gives canonical coordinates for every other population. For stable records these coordinates determine the entire joint bit.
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

def Coordinates (g : Complete M) (K : Set (Set (I × X))) (i : I)
    (E : I → Equiv.Perm (Closed M)) :=
  Family M E ∧ ∀ j, Matches g K (port i) (port j) (E j)

theorem Coordinates.unique (h : Joint M K) (l : Coordinates g K i E)
    (t : Coordinates g K i D) : E = D :=
  funext fun j => (l.2 j).unique (h i) (t.2 j)

theorem Coordinates.origin (h : Joint M K) (t : Coordinates g K i E) :
    E i = Equiv.refl (Closed M) := by
  apply (t.2 i).unique (h i)
  intro S
  have l := (t.2 i) S
  have a := (close_equal g).mpr ((h i).reflects _ _ l)
  rw [back] at a
  rw [a]
  exact l

theorem Exhaustive.coordinates (g : Complete M) (t : Exhaustive M K) (i : I) :
    ∃! E, Coordinates g K i E := by
  have b (j : I) : ∃ e, Matches g K (port i) (port j) e :=
    (matched g (t.1 i) (t.2 i) (t.1 j) (t.2 j)).exists
  choose E l using b
  have w : Coordinates g K i E :=
    ⟨fun j => (l j).symmetry (t.1 i) (t.2 i) (t.1 j) (t.2 j),l⟩
  exact ⟨_,w,fun _ r => r.unique t.1 w⟩

theorem Coordinates.relative (t : Exhaustive M K) (l : Coordinates g K i E) (j k : I) :
    Matches g K (port j) (port k) ((E k).trans (E j).symm) :=
  ((l.2 j).reverse (t.1 i) (t.2 i)).chain (l.2 k)

theorem Family.matching (h : Family M E) (g : Complete M) (i j : I) :
    Matches g (jointBit g E) (port i) (port j) ((E j).trans (E i).symm) := by
  intro S
  apply (joins_collect _ _).agree
  rw [h.realizes g,h.realizes g,back,Equiv.trans_apply,Equiv.apply_symm_apply]

theorem Family.anchored (h : Family M E) (g : Complete M) (r : E i = Equiv.refl _) :
    Coordinates g (jointBit g E) i E := by
  refine ⟨h,fun j => ?_⟩
  have l := h.matching g i j
  have w : (E j).trans (E i).symm = E j := Equiv.ext fun _ => by rw [r];rfl
  rwa [w] at l

theorem AllJoins.points (t : AllJoins z) (l : Realizes g z E) :
    z = collect g E := by
  have b (x : I × X) : z {x} = collect g E {x} := by
    obtain ⟨i,x⟩ := x
    have r := l i {x}
    rw [Set.image_singleton] at r
    exact r.trans (by rw [collect,out_one]; exact (back _ _).symm)
  funext U
  have q (R : Closed M) : z U ≤ R ↔ collect g E U ≤ R := by
    rw [t.singletons,(all_collect g E).singletons]
    simp only [b]
  exact le_antisymm ((q _).mpr le_rfl) ((q _).mp le_rfl)

theorem Coordinates.determines (h : Exhaustive M K) (l : Coordinates g K i E)
    (b : Complete K) : K = jointBit g E := by
  obtain ⟨z,t,_⟩ := evaluation g (h.1 i) (h.2 i)
  have r : Realizes g z E := fun j => (t.matches g (h.1 i)).mp (l.2 j)
  exact (t.paint (h.1 i)).trans (congrArg painted ((t.every_join g (h.1 i) b).points r))

theorem Family.stable (h : Family M E) (g : Complete M) (i : I) :
    Complete (jointBit g E) := by
  let K := jointBit g E
  have q := h.exhaustive g
  have eq (U V : Set (I × X)) (m : collect g E U = collect g E V) :
      profile K U = profile K V := (joins_collect _ _).agree m
  apply stable_iff.mp
  intro A B e
  have l {U V : Set (I × X)} (a : profile K U = profile K V) :
      collect g E U = collect g E V := by
    let p (S : Set (I × X)) := (E i).symm (collect g E S)
    have w (S) : collect g E (port i '' (p S).val) = collect g E S := by
      rw [h.realizes g,back]
      exact (E i).apply_symm_apply _
    have u := (close_equal g).mpr
      ((q.1 i).reflects _ _ ((eq _ _ (w U)).trans (a.trans (eq _ _ (w V)).symm)))
    rw [back,back] at u
    exact (E i).symm.injective u
  apply eq
  have r (R : Closed M) : collect g E (⋃₀ A) ≤ R ↔ collect g E (⋃₀ B) ≤ R := by
    rw [all_collect,all_collect]
    constructor
    · intro b S f
      obtain ⟨U,k,w⟩ := e.ge ⟨S,f,rfl⟩
      rw [← l w]
      exact b U k
    intro b S f
    obtain ⟨U,k,w⟩ := e.le ⟨S,f,rfl⟩
    rw [← l w]
    exact b U k
  exact le_antisymm ((r _).mpr le_rfl) ((r _).mp le_rfl)

#print axioms Coordinates.unique
#print axioms Coordinates.origin
#print axioms Exhaustive.coordinates
#print axioms Coordinates.relative
#print axioms Family.matching
#print axioms Family.anchored
#print axioms AllJoins.points
#print axioms Coordinates.determines
#print axioms Family.stable

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
