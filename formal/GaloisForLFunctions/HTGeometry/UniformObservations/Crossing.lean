import GaloisForLFunctions.HTGeometry.UniformObservations.RadialGeometry

/-!
# The obstruction to distance conservation is local at any chosen centre

Under the pair test opposite pairs have the same total distance from
the centre unless one total is three and the other four. Each such
failure comes from a claw at the centre. Excluding claws at even one
specified centre thus excludes them everywhere.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open Activation

variable {E : Type*} {N : Set (Set E)} {o x y z a b : E}

/-- An ordered triple of compatible alternatives blocked by one point. -/
def Claw (N : Set (Set E)) (o x a b : E) : Prop :=
  Touch N o x ∧ Touch N o a ∧ Touch N o b ∧ ¬ Touch N a b ∧ ¬ Touch N x a ∧ ¬ Touch N x b

/-- A near vertex and a far vertex which have no common near neighbour. -/
def Crossing (N : Set (Set E)) (o x y : E) : Prop :=
  Touch N o x ∧ ¬ Touch N o y ∧ ∀ z, Touch N o z → Touch N z y → ¬ Touch N x z

theorem Crossing.misses (t : Crossing N o x y) : ¬ Touch N x y :=
  fun u => t.2.2 x t.1 u (.inl rfl)

theorem crossing_iff_claw (p : Opposite N o y a b) (n : ¬ Touch N a b) :
    Crossing N o x y ↔ Claw N o x a b := by
  refine ⟨fun t => ⟨t.1,p.left.1,p.right.1,n,t.2.2 a p.left.1 p.left.2,
    t.2.2 b p.right.1 p.right.2⟩,fun t => ?_⟩
  refine ⟨t.1,p.1,fun z u v => ?_⟩
  rcases (p.2 _).mp ⟨u,v⟩ with rfl|rfl
  · exact t.2.2.2.2.1
  exact t.2.2.2.2.2

theorem crossing_iff (p : Opposite N x y a b) :
    Crossing N o x y ↔ distance N o x = 1 ∧ distance N o y = 2 ∧
      distance N o a = 2 ∧ distance N o b = 2 := by
  rw [distance_one,distance_two,distance_two,distance_two]
  constructor
  · intro t
    have n : ¬ Touch N o a := fun g => t.2.2 _ g p.left.2 p.left.1
    exact ⟨⟨fun e => n (e.symm ▸ p.left.1),t.1⟩,t.2.1,n,
      fun g => t.2.2 _ g p.right.2 p.right.1⟩
  · rintro ⟨⟨_,u⟩,v,g,l⟩
    refine ⟨u,v,fun z oz zy xz => ?_⟩
    rcases (p.2 _).mp ⟨xz,zy⟩ with rfl|rfl
    · exact g oz
    exact l oz

theorem Activation.Pairs.dual (p : Pairs N) (u : Opposite N x y a b) :
    Opposite N a b x y := by
  obtain ⟨i,j,q⟩ := p.partner u.1
  have v := p.reciprocal u.1 q
  have e : a ≠ b := by
    rintro rfl
    have fi := (u.2 i).mp v.left
    have fj := (u.2 j).mp v.right
    exact q.1 (.inl ((fi.elim id id).trans (fj.elim id id).symm))
  have n : ¬ Touch N a b := fun t => e (p.noDiamond u.1 u.left.1 u.left.2 u.right.1 u.right.2 t)
  exact p.reciprocal n u

/-- One pair is at total distance two exactly when the centre is one
of the four vertices. All remaining totals lie between three and four. -/
theorem lower_layer (p : Opposite N x y a b) (o : E) :
    2 ≤ distance N o x + distance N o y ∧
    (distance N o x + distance N o y = 2 ↔
      o = x ∨ o = y ∨ o = a ∨ o = b) := by
  by_cases e : o = x
  · subst x
    rw [distance_zero.mpr rfl,distance_two.mpr p.1]
    simp
  by_cases f : o = y
  · subst y
    have n : ¬ Touch N o x := fun g => p.1 g.flip
    rw [distance_zero.mpr rfl,distance_two.mpr n]
    simp
  have i : distance N o x ≠ 0 := mt distance_zero.mp e
  have j : distance N o y ≠ 0 := mt distance_zero.mp f
  have u : (distance N o x = 1 ∧ distance N o y = 1) ↔ o = a ∨ o = b := by
    rw [distance_one,distance_one,and_iff_right e,and_iff_right f,
      touch_symm N o x,p.2]
  rw [or_iff_right e,or_iff_right f,← u]
  omega

theorem distance_mismatch (p : Opposite N x y a b) (q : Opposite N a b x y) (o : E) :
    distance N o x + distance N o y ≠ distance N o a + distance N o b ↔
      Crossing N o x y ∨ Crossing N o y x ∨ Crossing N o a b ∨ Crossing N o b a := by
  rw [crossing_iff p,crossing_iff p.flip,crossing_iff q,crossing_iff q.flip]
  obtain ⟨l,u⟩ := lower_layer p o
  obtain ⟨r,v⟩ := lower_layer q o
  have k : distance N o x + distance N o y = 2 ↔ distance N o a + distance N o b = 2 := by
    rw [u,v]
    rw [← or_assoc,← or_assoc (a := o = a) (b := o = b),or_comm (a := o = x ∨ o = y)]
  have hx := distance_bound N o x
  have hy := distance_bound N o y
  have ha := distance_bound N o a
  have hb := distance_bound N o b
  clear u v
  omega

theorem Activation.Pairs.no_crossing (p : Pairs N)
    (k : ∀ x a b, ¬ Claw N o x a b) (x y : E) : ¬ Crossing N o x y := by
  intro t
  obtain ⟨a,b,h⟩ := p.partner t.2.1
  exact k x a b ((crossing_iff_claw (p.reciprocal t.2.1 h) h.1).mp t)

theorem centre_iff (p : Pairs N) (o : E) :
    (∀ x a b, ¬ Claw N o x a b) ↔ ∃ m, Binary.Responds N m := by
  rw [← single_origin o,and_iff_right p]
  constructor
  · intro k x y a b u
    by_contra n
    have v := p.no_crossing k
    rcases (distance_mismatch u (p.dual u) o).mp n with t|t|t|t <;> exact v _ _ t
  · rintro c x a b ⟨l,r,s,u,v,w⟩
    exact (c.noClaw p l r s).elim v (fun t => t.elim u w)

#print axioms Activation.Pairs.dual
#print axioms crossing_iff_claw
#print axioms distance_mismatch
#print axioms centre_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
