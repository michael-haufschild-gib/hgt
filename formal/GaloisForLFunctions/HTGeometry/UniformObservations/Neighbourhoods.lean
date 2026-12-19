import GaloisForLFunctions.HTGeometry.UniformObservations.ReturnTest

/-!
# Recovering the two equivalences by local geometry

Only the reflexive exclusion graph enters the three conditions.
An induced claw and an induced diamond are forbidden. A pair with
a common neighbour and no edge has another common neighbour.
To recover the two roles, choose an edge. Its common neighbourhood
is a clique and every outside vertex has a unique neighbour there.
The fibres of the resulting retraction give one role. The other
edges, together with the diagonal, give the other.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open LocalTests

variable {E : Type*} {N : Set (Set E)} {x y a b : E}

/-- There is no alternative blocking three pairwise compatible alternatives. -/
def NoClaw (N : Set (Set E)) : Prop :=
  ∀ ⦃o x y z⦄, Touch N o x → Touch N o y → Touch N o z →
    Touch N x y ∨ Touch N y z ∨ Touch N x z

/-- Distinct common blockers of a compatible pair are compatible. -/
def NoDiamond (N : Set (Set E)) : Prop :=
  ∀ ⦃x y a b⦄, ¬ Touch N x y → Touch N x a → Touch N a y →
    Touch N x b → Touch N b y → Touch N a b → a = b

theorem Touch.flip (t : Touch N x y) : Touch N y x := (touch_symm N _ _).mp t

namespace Roles

variable (s : Roles N)
include s

theorem noClaw : NoClaw N := by
  intro o x y z u v w
  have l {a b} (p : s.left o a) (q : s.left o b) : Touch N a b :=
    (s.cover _ _).mpr (.inl (s.left.iseqv.trans (s.left.iseqv.symm p) q))
  have r {a b} (p : s.right o a) (q : s.right o b) : Touch N a b :=
    (s.cover _ _).mpr (.inr (s.right.iseqv.trans (s.right.iseqv.symm p) q))
  rcases (s.cover _ _).mp u with i|i <;> rcases (s.cover _ _).mp v with j|j
  · exact .inl (l i j)
  · rcases (s.cover _ _).mp w with k|k
    · exact .inr (.inr (l i k))
    · exact .inr (.inl (r j k))
  · rcases (s.cover _ _).mp w with k|k
    · exact .inr (.inl (l j k))
    · exact .inr (.inr (r i k))
  · exact .inl (r i j)

private theorem along_left (ne : ¬ Touch N x y)
    (xa : Touch N x a) (ay : Touch N a y) (xb : Touch N x b) (by' : Touch N b y)
    (ab : s.left a b) : a = b := by
  apply s.separate ab
  by_cases h : s.left x a
  · have n : ¬ s.left a y := fun p =>
      ne ((s.cover _ _).mpr (.inl (s.left.iseqv.trans h p)))
    have k : ¬ s.left b y := fun p => n (s.left.iseqv.trans ab p)
    exact s.right.iseqv.trans (((s.cover _ _).mp ay).resolve_left n)
      (s.right.iseqv.symm (((s.cover _ _).mp by').resolve_left k))
  · have k : ¬ s.left x b := fun p => h (s.left.iseqv.trans p (s.left.iseqv.symm ab))
    exact s.right.iseqv.trans (s.right.iseqv.symm (((s.cover _ _).mp xa).resolve_left h))
      (((s.cover _ _).mp xb).resolve_left k)

theorem noDiamond : NoDiamond N := by
  intro x y a b ne xa ay xb by' t
  rcases (s.cover _ _).mp t with u|u
  · exact s.along_left ne xa ay xb by' u
  · exact s.swap.along_left ne xa ay xb by' u

end Roles

namespace Link

variable (i : Link N)

/-- The common neighbourhood of a chosen edge. -/
def line : Set E := {z | Touch N i.src z ∧ Touch N i.dst z}

theorem src_mem : i.src ∈ i.line := ⟨.inl rfl,i.touch.flip⟩
theorem dst_mem : i.dst ∈ i.line := ⟨i.touch,.inl rfl⟩

theorem other (x : E) : ∃ b ∈ i.line, x ≠ b := by
  by_cases e : x = i.src
  · exact ⟨i.dst,i.dst_mem,e.symm ▸ i.ne⟩
  · exact ⟨i.src,i.src_mem,e⟩

theorem clique (d : NoDiamond N) (p : x ∈ i.line) (q : y ∈ i.line) : Touch N x y := by
  by_contra h
  exact i.ne (d h p.1.flip q.1 p.2.flip q.2 i.touch)

theorem on_line (d : NoDiamond N) (p : a ∈ i.line) (q : b ∈ i.line)
    (ne : a ≠ b) (xa : Touch N x a) (xb : Touch N x b) : x ∈ i.line := by
  have t := i.clique d p q
  constructor
  · by_contra h
    exact ne (d h p.1 xa.flip q.1 xb.flip t)
  · by_contra h
    exact ne (d h p.2 xa.flip q.2 xb.flip t)

/-- Reach the chosen clique from every vertex in its component. A square
and the absence of a claw prevent a path from escaping its neighbourhood. -/
theorem projects (d : NoDiamond N) (k : NoClaw N) (sq : Squares N)
    {z : E} (path : Joined N i.src z) : ∃ a ∈ i.line, Touch N z a := by
  induction path with
  | refl => exact ⟨_,i.src_mem,.inl rfl⟩
  | @tail y z _ yz ih =>
    obtain ⟨a,ha,ya⟩ := ih
    by_cases hy : y ∈ i.line
    · exact ⟨y,hy,yz.flip⟩
    by_cases za : Touch N z a
    · exact ⟨a,ha,za⟩
    obtain ⟨b,hb,ab⟩ := i.other a
    have yb : ¬ Touch N y b := fun h => hy (i.on_line d ha hb ab ya h)
    obtain ⟨w,ne,zw,wa⟩ := sq z y a yz.flip ya za
    have wy : ¬ Touch N w y := fun t => ne (d za zw wa yz.flip ya t)
    have wb := ((k ya.flip wa.flip (i.clique d ha hb)).resolve_left
      (fun t => wy t.flip)).resolve_right yb
    exact ⟨w,i.on_line d ha hb ab wa wb,zw⟩

include i in
/-- Fibres and the transverse edges give equivalences. No prior direction
of any edge is needed. -/
theorem gives_roles (d : NoDiamond N) (k : NoClaw N) (sq : Squares N)
    (c : Connected N) : Nonempty (Roles N) := by
  have pick (x : E) : ∃ a ∈ i.line, Touch N x a ∧ (x ∈ i.line → a = x) := by
    by_cases h : x ∈ i.line
    · exact ⟨x,h,.inl rfl,fun _ => rfl⟩
    obtain ⟨a,ha,t⟩ := i.projects d k sq (c _ x)
    exact ⟨a,ha,t,fun hx => (h hx).elim⟩
  choose p mem hit fix using pick
  have uniq {x a} (hx : x ∉ i.line) (ha : a ∈ i.line) (xa : Touch N x a) : p x = a := by
    by_contra h
    exact hx (i.on_line d (mem x) ha h (hit x) xa)
  have fibre {x y} (e : p x = p y) : Touch N x y := by
    have ya : Touch N y (p x) := e.symm ▸ hit y
    by_cases hx : x ∈ i.line
    · rw [fix x hx] at ya
      exact ya.flip
    by_cases hy : y ∈ i.line
    · rw [← fix y hy, ← e]
      exact hit x
    obtain ⟨b,hb,ne⟩ := i.other (p x)
    have xb : ¬ Touch N x b := fun t => ne (uniq hx hb t)
    have yb : ¬ Touch N y b := fun t => ne (e.trans (uniq hy hb t))
    exact (k (hit x).flip ya.flip (i.clique d (mem x) hb)).resolve_right
      (fun h => h.elim yb xb)
  have transverse {x y} (t : Touch N x y) (ne : p x ≠ p y) (hx : x ∈ i.line) :
      y ∈ i.line := by
    by_contra hy
    exact ne ((fix x hx).trans (uniq hy hx t.flip).symm)
  have avoid {x y} (hy : y ∉ i.line) (t : Touch N x y) (ne : p x ≠ p y) :
      ¬ Touch N x (p y) :=
    fun v => ne (uniq (fun hx => hy (transverse t ne hx)) (mem y) v)
  let r : E → E → Prop := fun x y => x = y ∨ Touch N x y ∧ p x ≠ p y
  have re : Equivalence r := by
    refine ⟨fun _ => .inl rfl,?_,?_⟩
    · rintro x y (e|⟨t,ne⟩)
      · exact .inl e.symm
      · exact .inr ⟨t.flip,ne.symm⟩
    · rintro x y z (rfl|⟨u,l⟩) v
      · exact v
      rcases v with rfl|⟨v,m⟩
      · exact .inr ⟨u,l⟩
      by_cases hy : y ∈ i.line
      · have hx := transverse u.flip l.symm hy
        have hz := transverse v m hy
        by_cases e : p x = p z
        · exact .inl ((fix x hx).symm.trans (e.trans (fix z hz)))
        exact .inr ⟨i.clique d hx hz,e⟩
      have xz := (k u.flip v (hit y)).resolve_right
        (fun h => h.elim (avoid hy v.flip m.symm) (avoid hy u l))
      by_cases e : p x = p z
      · have n : ¬ Touch N y (p x) := fun h => l (uniq hy (mem x) h).symm
        have zx : Touch N z (p x) := e.symm ▸ hit z
        exact .inl (d n u.flip (hit x) v zx xz)
      exact .inr ⟨xz,e⟩
  refine ⟨⟨Setoid.ker p,⟨r,re⟩,?_,?_⟩⟩
  · intro x y
    change Touch N x y ↔ p x = p y ∨ r x y
    constructor
    · intro t
      by_cases e : p x = p y
      · exact .inl e
      · exact .inr (.inr ⟨t,e⟩)
    · rintro (e|e|h)
      · exact fibre e
      · exact .inl e
      · exact h.1
  · rintro x y e (q|h)
    · exact q
    exact (h.2 e).elim

end Link

theorem roles_of_local (c : Connected N) (k : NoClaw N) (d : NoDiamond N) (sq : Squares N) :
    Nonempty (Roles N) := by
  by_cases h : Nonempty (Link N)
  · obtain ⟨i⟩ := h
    exact i.gives_roles d k sq c
  have eq (x y) (t : Touch N x y) : x = y := by
    by_contra ne
    exact h ⟨⟨x,y,ne,t⟩⟩
  exact ⟨⟨Setoid.ker id,Setoid.ker id,fun x y =>
    ⟨fun t => .inl (eq x y t),fun p => .inl (p.elim id id)⟩, fun _ _ t _ => t⟩⟩

theorem local_iff (c : Connected N) :
    (∃ T, Admissible N T ∧ Associative T) ↔ NoClaw N ∧ NoDiamond N ∧ Squares N := by
  constructor
  · rintro ⟨T,h,t⟩
    exact ⟨h.roles.noClaw,h.roles.noDiamond,((associative_exists_iff N).mp ⟨T,h,t⟩).2⟩
  · rintro ⟨k,d,sq⟩
    exact (associative_exists_iff N).mpr ⟨(roles_iff N).mp (roles_of_local c k d sq),sq⟩

#print axioms Roles.noDiamond
#print axioms Link.projects
#print axioms roles_of_local
#print axioms local_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
