import GaloisForLFunctions.HTGeometry.UniformObservations.BinaryTrials

/-!
# Composition from an unordered test on pairs and triples

A set lights a compatible pair if it contains every common blocker of
that pair. Ask whether two compatible inputs together ever light a pair
which neither input lights alone. Ask whether three compatible inputs
can light two different pairs with one end in common. Universal yes to
the first and no to the second recover the complete binary geometry.
Neither the number of common blockers nor a direction is specified.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

variable {E : Type*} {N : Set (Set E)} {S : Set E} {x y z a b : E}

def Compatible (N : Set (Set E)) (S : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → Touch N x y → x = y

namespace Activation

/-- A pair lights up once its entire set of common blockers is present. -/
def Lit (N : Set (Set E)) (S : Set E) (a b : E) : Prop :=
  ¬ Touch N a b ∧ ∀ z, Touch N a z → Touch N z b → z ∈ S

/-- Every compatible pair of inputs has some genuinely joint effect. -/
def Pairs (N : Set (Set E)) : Prop :=
  ∀ ⦃x y⦄, ¬ Touch N x y → ∃ a b, Lit N {x,y} a b ∧ ¬ Lit N {x} a b ∧ ¬ Lit N {y} a b

/-- Distinct pairs lit by a compatible triple do not share an end. -/
def Triples (N : Set (Set E)) : Prop :=
  ∀ ⦃x y z⦄, ¬ Touch N x y → ¬ Touch N y z → ¬ Touch N x z →
    ∀ ⦃a b c⦄, Lit N {x,y,z} a b → Lit N {x,y,z} a c → b = c

/-- The entire common neighbourhood is precisely this pair. -/
def Opposite (N : Set (Set E)) (a b x y : E) : Prop :=
  ¬ Touch N a b ∧ ∀ t, (Touch N a t ∧ Touch N t b) ↔ t = x ∨ t = y

theorem Opposite.left (p : Opposite N a b x y) : Touch N a x ∧ Touch N x b :=
  (p.2 _).mpr (.inl rfl)

theorem Opposite.right (p : Opposite N a b x y) : Touch N a y ∧ Touch N y b :=
  (p.2 _).mpr (.inr rfl)

theorem Opposite.flip (p : Opposite N a b x y) : Opposite N b a x y := by
  refine ⟨fun t => p.1 t.flip,fun w => ?_⟩
  rw [← p.2 w,touch_symm N b w,touch_symm N w a,and_comm]

theorem Opposite.lit (p : Opposite N a b x y) (hx : x ∈ S) (hy : y ∈ S) : Lit N S a b := by
  refine ⟨p.1,fun w u v => ?_⟩
  rcases (p.2 _).mp ⟨u,v⟩ with rfl|rfl
  · exact hx
  exact hy

theorem Pairs.partner (h : Pairs N) (ne : ¬ Touch N x y) : ∃ a b, Opposite N a b x y := by
  obtain ⟨a,b,p,u,v⟩ := h ne
  refine ⟨a,b,p.1,fun w => ⟨?_,?_⟩⟩
  · intro g
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using p.2 _ g.1 g.2
  · have both {i j} (all : ∀ z, Touch N a z → Touch N z b → z = i ∨ z = j)
        (missing : ¬ Lit N {j} a b) : Touch N a i ∧ Touch N i b := by
      by_contra n
      apply missing
      refine ⟨p.1,fun z l r => ?_⟩
      exact Set.mem_singleton_iff.mpr ((all z l r).resolve_left (by rintro rfl; exact n ⟨l,r⟩))
    have all (z) (l : Touch N a z) (r : Touch N z b) : z = x ∨ z = y := by
      simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using p.2 z l r
    rintro (rfl|rfl)
    · exact both all v
    exact both (fun z l r => (all z l r).symm) u

/-- Surjectivity of the correspondence forces reciprocity. If x,y are
precisely the blockers of a,b then any pair blocked precisely by a,b
must consist of x,y. This argument needs no finiteness. -/
theorem Pairs.reciprocal (h : Pairs N) (ne : ¬ Touch N x y) (p : Opposite N a b x y) :
    Opposite N x y a b := by
  obtain ⟨u,v,q⟩ := h.partner p.1
  have l := (p.2 u).mp ⟨q.left.1.flip,q.right.1⟩
  have r := (p.2 v).mp ⟨q.left.2,q.right.2.flip⟩
  refine ⟨ne,fun w => ⟨fun t => (q.2 _).mp ⟨?_,?_⟩,?_⟩⟩
  · rcases l with rfl|rfl
    · exact t.1
    exact t.2.flip
  · rcases r with rfl|rfl
    · exact t.1.flip
    exact t.2
  · rintro (rfl|rfl)
    · exact ⟨p.left.1.flip,p.right.1⟩
    exact ⟨p.left.2,p.right.2.flip⟩

theorem Pairs.second (h : Pairs N) (ne : ¬ Touch N x y)
    (xa : Touch N x a) (ay : Touch N a y) : ∃ b, Opposite N a b x y := by
  obtain ⟨u,v,p⟩ := h.partner ne
  rcases ((h.reciprocal ne p).2 a).mp ⟨xa,ay⟩ with rfl|rfl
  · exact ⟨_,p⟩
  exact ⟨_,p.flip⟩

theorem Pairs.noDiamond (h : Pairs N) : NoDiamond N := by
  intro x y a b ne xa ay xb by' t
  obtain ⟨u,p⟩ := h.second ne xa ay
  exact (((h.reciprocal ne p).2 b).mp ⟨xb,by'⟩).resolve_right
    (fun e => p.1 (e ▸ t)) |>.symm

theorem Pairs.squares (h : Pairs N) : LocalTests.Squares N := by
  intro x a y xa ay ne
  obtain ⟨u,p⟩ := h.second ne xa ay
  exact ⟨u,fun e => p.1 (.inl e.symm),p.left.2,p.right.2.flip⟩

theorem Pairs.connected (h : Pairs N) : Connected N := by
  intro x y
  by_cases t : Touch N x y
  · exact Relation.ReflTransGen.single t
  obtain ⟨a,b,p⟩ := h.partner t
  exact (Relation.ReflTransGen.single p.left.1.flip).tail p.right.1

theorem Pairs.noClaw (h : Pairs N) (k : Triples N) : NoClaw N := by
  intro o x y z ox oy oz
  by_contra n
  have xy : ¬ Touch N x y := fun t => n (.inl t)
  have yz : ¬ Touch N y z := fun t => n (.inr (.inl t))
  have xz : ¬ Touch N x z := fun t => n (.inr (.inr t))
  obtain ⟨a,p⟩ := h.second xy ox.flip oy
  obtain ⟨b,q⟩ := h.second xz ox.flip oz
  have e := k xy yz xz (p.lit (by simp) (by simp)) (q.lit (by simp) (by simp))
  subst b
  rcases (p.2 z).mp q.right with u|u
  · exact xz (.inl u.symm)
  exact yz (.inl u.symm)

theorem sufficient (p : Pairs N) (q : Triples N) : ∃ m, Binary.Responds N m :=
  (Binary.exists_iff _).mpr ⟨p.connected,p.noClaw q,p.noDiamond,p.squares⟩

#print axioms Pairs.reciprocal
#print axioms Pairs.noDiamond
#print axioms Pairs.squares
#print axioms Pairs.noClaw
#print axioms sufficient

end Activation
end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
