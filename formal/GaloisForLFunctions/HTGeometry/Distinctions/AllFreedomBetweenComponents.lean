import GaloisForLFunctions.HTGeometry.Distinctions.NoOtherObstructionToGluing

/-!
# All extensions of arbitrary partial specifications

The coordinates of any solution can be changed independently by one symmetry for each component. After fixing one reference, this description contains no redundancy. Between two disconnected populations every minimum two-copy record is possible.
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

variable {B C D' : Set (Set (Bool × X))}

variable {A' : Set (Set (Bool × X))}

variable {req : I → I → Set (Set (Set (Bool × X)))} {k : I}

def adjust (E D : I → Equiv.Perm (Closed M)) := fun i => (E i).trans (D i)

def ConstantAlong (M : Set (Set X)) (req : I → I → Set (Set (Set (Bool × X))))
    (D : I → Equiv.Perm (Closed M)) :=
  ∀ i j, Joined M req i j → D i = D j

theorem Family.adjusted (h : Family M E) (l : Family M D) : Family M (adjust E D) :=
  fun i => (h i).then_do (l i)

theorem same_relative (E D : I → Equiv.Perm (Closed M)) (j k : I) :
    (adjust E D k).trans (adjust E D j).symm = (E k).trans (E j).symm ↔ D j = D k := by
  constructor
  · intro t
    apply Equiv.ext
    intro R
    have a := congrArg (fun e : Equiv.Perm (Closed M) => E j (e ((E k).symm R))) t
    simp only [adjust,Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.apply_symm_apply] at a
    exact ((D j).symm_apply_eq.mp a).symm
  intro t
  apply Equiv.ext
  intro R
  simp only [adjust,Equiv.trans_apply,Equiv.symm_trans_apply,t,Equiv.symm_apply_apply]

/-- The residual changes of coordinates are exactly independent changes on
each component of the specified observations. -/
theorem Fits.adjust_iff [Finite X] (h : Fits M req K)
    (u : Coordinates (finite_complete M) K i E) (w : Family M D) :
    Fits M req (jointBit (finite_complete M) (adjust E D)) ↔ ConstantAlong M req D := by
  let g := finite_complete M
  have t := u.1.adjusted w
  constructor
  · intro v j k p
    obtain ⟨B,s⟩ := p
    have eq := (t.two g j k).symm.trans ((v.obeys s).trans
      ((h.obeys s).symm.trans (u.two h.1 h.2.1 j k)))
    exact (same_relative E D j k).mp
      (link_unique ((t k).then_do (t j).inverse) ((u.1 k).then_do (u.1 j).inverse) eq)
  intro p
  refine ⟨t.exhaustive g,t.stable g i,fun j k B b => ?_⟩
  rw [t.two,(same_relative E D j k).mpr (p _ _ ⟨_,.given b⟩),← u.two h.1 h.2.1,h.2.2 _ _ _ b]

theorem adjust_injective (E : I → Equiv.Perm (Closed M)) :
    Function.Injective (adjust E) := by
  intro D F b
  funext j
  apply Equiv.ext
  intro R
  have a := congrArg (fun v : I → Equiv.Perm (Closed M) => v j ((E j).symm R)) b
  simpa only [adjust,Equiv.trans_apply,Equiv.apply_symm_apply] using a

theorem Fits.all [Finite X] (h : Fits M req K) (u : Coordinates (finite_complete M) K i E) :
    Fits M req L ↔ ∃! D, Family M D ∧ D i = Equiv.refl _ ∧ ConstantAlong M req D ∧
      L = jointBit (finite_complete M) (adjust E D) := by
  constructor
  · intro t
    obtain ⟨W,v,_⟩ := t.1.coordinates (finite_complete M) i
    let D := fun j => (E j).symm.trans (W j)
    have q : Family M D := fun j => (u.1 j).inverse.then_do (v.1 j)
    have b : adjust E D = W := by
      funext j
      apply Equiv.ext
      intro R
      simp only [adjust,D,Equiv.trans_apply,Equiv.symm_apply_apply]
    have e : D i = Equiv.refl _ := by
      unfold D
      rw [u.origin h.1.1,v.origin t.1.1]
      rfl
    have p : L = jointBit (finite_complete M) (adjust E D) := by
      rw [b]
      exact v.determines t.1 t.2.1
    refine ⟨D,⟨q,e,(h.adjust_iff u q).mp (p ▸ t),p⟩,?_⟩
    rintro R ⟨s,z,_,f⟩
    have r : adjust E R i = Equiv.refl _ := by
      rw [adjust,z,u.origin h.1.1]
      rfl
    have y : Coordinates (finite_complete M) L i (adjust E R) :=
      f.symm ▸ (u.1.adjusted s).anchored _ r
    exact adjust_injective E ((y.unique t.1.1 v).trans b.symm)
  rintro ⟨D,⟨q,_,p,rfl⟩,_⟩
  exact (h.adjust_iff u q).mpr p

def Rigid (M : Set (Set X)) :=
    ∀ e, Symmetry M e → e = Equiv.refl (Closed M)

theorem Fits.agree [Finite X] (h : Fits M req K) (l : Fits M req L)
    (p : Joined M req i j) : pair K i j = pair L i j := by
  obtain ⟨B,w⟩ := p
  exact (h.obeys w).trans (l.obeys w).symm

theorem Fits.free_between [Finite X] (h : Fits M req K) (p : ¬ Joined M req i j)
    (t : Minimum M B) : ∃ L, Fits M req L ∧ pair L i j = B := by
  obtain ⟨E,u,_⟩ := h.1.coordinates (finite_complete M) i
  obtain ⟨e,⟨s,rfl⟩,_⟩ := (two_finite _ _).mp t
  let f := (E j).symm.trans e
  let D : I → Equiv.Perm (Closed M) :=
    fun k => if Joined M req k j then f else Equiv.refl _
  have b : Family M D := by
    intro k
    unfold D
    split
    · exact (u.1 j).inverse.then_do s
    exact identity_symmetry _
  have q : ConstantAlong M req D := by
    intro k l a
    have c : Joined M req k j ↔ Joined M req l j :=
      ⟨fun v => a.symm.trans h.flat.1 v,fun v => a.trans h.flat.1 v⟩
    simp only [D,c]
  refine ⟨_,(h.adjust_iff u b).mpr q,?_⟩
  rw [(u.1.adjusted b).two]
  apply congrArg (link _)
  apply Equiv.ext
  intro R
  simp only [adjust,D,if_neg p,if_pos (Joined.refl M req j),u.origin h.1.1,f,
    Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
  rfl

theorem universal_pair [Finite X] (M : Set (Set X))
    (req : I → I → Set (Set (Set (Bool × X)))) (i j : I) :
    (∀ K L, Fits M req K → Fits M req L → pair K i j = pair L i j) ↔
      ¬Flat M req ∨ Joined M req i j ∨ Rigid M := by
  constructor
  · intro all
    by_cases b : Flat M req
    · right
      by_cases q : Joined M req i j
      · exact .inl q
      right
      obtain ⟨K,t⟩ := (exists_fit M req i).mpr b
      intro e s
      let g := finite_complete M
      obtain ⟨L,h,m⟩ := t.free_between q (link_minimum g s)
      obtain ⟨R,l,w⟩ := t.free_between q (link_minimum g (identity_symmetry M))
      exact link_unique s (identity_symmetry _)
        (m.symm.trans ((all L R h l).trans w))
    exact .inl b
  rintro (n|w|r) K L h l
  · exact (n h.flat).elim
  · exact h.agree l w
  obtain ⟨e,⟨s,b⟩,_⟩ := (two_finite _ _).mp (h.trace i j)
  obtain ⟨f,⟨t,a⟩,_⟩ := (two_finite _ _).mp (l.trace i j)
  rw [b,a,r e s,r f t]

theorem unique_fit [Finite X] (M : Set (Set X))
    (req : I → I → Set (Set (Set (Bool × X)))) (i : I) :
    (∃! K, Fits M req K) ↔ Flat M req ∧ ((∀ j, Joined M req i j) ∨ Rigid M) := by
  constructor
  · intro a
    obtain ⟨K,h⟩ := a.exists
    refine ⟨h.flat,?_⟩
    by_cases b : Rigid M
    · exact .inr b
    left
    intro j
    have t := (universal_pair M req i j).mp (fun L R l r => by rw [a.unique l r])
    exact (t.resolve_left (not_not.mpr h.flat)).resolve_right b
  rintro ⟨b,u⟩
  obtain ⟨K,h⟩ := (exists_fit M req i).mpr b
  refine ⟨K,h,fun L l => ?_⟩
  apply (two_determine (finite_complete M) i l.1 l.2.1 h.1 h.2.1).mpr
  intro j
  exact (universal_pair M req i j).mpr (.inr (u.imp_left fun p => p j)) _ _ l h

#print axioms Family.adjusted
#print axioms same_relative
#print axioms Fits.adjust_iff
#print axioms adjust_injective
#print axioms Fits.all
#print axioms Fits.agree
#print axioms Fits.free_between
#print axioms universal_pair
#print axioms unique_fit

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
