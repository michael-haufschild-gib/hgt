import GaloisForLFunctions.HTGeometry.Distinctions.Coexistence

/-!
# The components at arbitrary resolution

Every component consists of all elementary changes between two
attained values. A family is jointly possible precisely when its
restriction to each component is a partial matching. Even shared
source points create no extra conditions across components.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

open UniformObservations.Exclusion

variable {X Y : Type*} {f : X → Y} {c d : Y} {a b : Move f}

abbrev Fibre (f : X → Y) (c : Y) := {x // f x = c}

theorem different (n : c ≠ d) (x : Fibre f c) (y : Fibre f d) : f x.val ≠ f y.val :=
  fun h => n (x.property.symm.trans (h.trans y.property))

theorem separate (n : c ≠ d) (x : Fibre f c) (y : Fibre f d) : x.val ≠ y.val :=
  fun e => different n x y (congrArg f e)

/-- Coordinates are used to describe one component after computing the supports. -/
def cell (f : X → Y) (n : c ≠ d) (z : Fibre f c × Fibre f d) : Move f :=
  Move.make (different n z.1 z.2)

variable (n : c ≠ d) (z w : Fibre f c × Fibre f d)

theorem cell_val : (cell f n z).val = {z.1.val,z.2.val} := rfl

theorem cell_palette : (cell f n z).palette = {c,d} := by
  rw [Move.palette,cell_val,Set.image_pair,z.1.property,z.2.property]

theorem cell_injective (f : X → Y) : Function.Injective (cell f n) := by
  intro x y e
  have eq : ({x.1.val,x.2.val} : Set X) = {y.1.val,y.2.val} := congrArg Subtype.val e
  rcases Set.pair_eq_pair_iff.mp eq with l | r
  · exact Prod.ext (Subtype.ext l.1) (Subtype.ext l.2)
  exact (separate n x.1 y.2 r.1).elim

theorem cell_onto (p : a.palette = {c,d}) : ∃ u, cell f n u = a := by
  obtain ⟨x,y,_,k⟩ := a.exists_endpoints
  rw [Move.palette,k,Set.image_pair,Set.pair_eq_pair_iff] at p
  rcases p with ⟨r,s⟩|⟨r,s⟩
  · exact ⟨(⟨x,r⟩,⟨y,s⟩),Subtype.ext k.symm⟩
  exact ⟨(⟨y,s⟩,⟨x,r⟩),Subtype.ext ((Set.pair_comm _ _).trans k.symm)⟩

def component (f : X → Y) (c d : Y) := {a : Move f // a.palette = {c,d}}

def componentChart (f : X → Y) (n : c ≠ d) :
    Fibre f c × Fibre f d ≃ component f c d :=
  Equiv.ofBijective (fun u => ⟨cell f n u,cell_palette n u⟩)
    ⟨fun _ _ h => cell_injective n f (congrArg Subtype.val h),fun a => by
      obtain ⟨u,h⟩ := cell_onto n a.property
      exact ⟨u,Subtype.ext h⟩⟩

theorem cell_touch : Touch (joint f) (cell f n z) (cell f n w) ↔ z.1 = w.1 ∨ z.2 = w.2 := by
  rw [touch_iff,cell_palette,cell_palette,cell_val,cell_val,and_iff_right rfl]
  constructor
  · rintro ⟨x,u,v⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u v
    rcases u with rfl|rfl <;> rcases v with p|p
    · exact .inl (Subtype.ext p)
    · exact (separate n _ _ p).elim
    · exact (separate n _ _ p.symm).elim
    exact .inr (Subtype.ext p)
  rintro (e|e)
  · exact ⟨_,.inl rfl,.inl (congrArg Subtype.val e)⟩
  exact ⟨_,.inr rfl,.inr (congrArg Subtype.val e)⟩

theorem Move.levels (a : Move f) : ∃ c d, c ≠ d ∧ a.palette = {c,d} := by
  obtain ⟨x,y,e,p⟩ := a.exists_endpoints
  exact ⟨_,_,e,by rw [Move.palette,p,Set.image_pair]⟩

theorem joined_iff : Joined (joint f) a b ↔ a.palette = b.palette := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ p ih => exact ih.trans (touch_iff.mp p).1
  intro e
  obtain ⟨_,_,l,t⟩ := a.levels
  obtain ⟨u,rfl⟩ := cell_onto l t
  obtain ⟨v,rfl⟩ := cell_onto l (e.symm.trans t)
  let w := (u.1,v.2)
  exact (Relation.ReflTransGen.single ((cell_touch l u w).mpr (.inl rfl))).tail
    ((cell_touch l w v).mpr (.inr rfl))

/-- Complete separation into components. The same source point may occur
in arbitrarily many components. -/
theorem joint_by_cells (A : Set (Move f)) :
    A ∈ joint f ↔ ∀ (c d : Y) (n : c ≠ d),
      Set.InjOn Prod.fst (cell f n ⁻¹' A) ∧ Set.InjOn Prod.snd (cell f n ⁻¹' A) := by
  rw [flag f A]
  constructor
  · intro h c d n
    exact ⟨fun _ p _ q e => cell_injective n f (h p q ((cell_touch n _ _).mpr (.inl e))),
      fun _ p _ q e => cell_injective n f (h p q ((cell_touch n _ _).mpr (.inr e)))⟩
  intro h a p b q t
  obtain ⟨c,d,n,k⟩ := a.levels
  obtain ⟨u,rfl⟩ := cell_onto n k
  obtain ⟨v,rfl⟩ := cell_onto n ((touch_iff.mp t).1.symm.trans k)
  have l := h c d n
  exact congrArg (cell f n) (((cell_touch n u v).mp t).elim (l.1 p q) (l.2 p q))

theorem First.palette (h : First f) {x y : X} (r : f x ≠ f y) (a : Move f) :
    a.palette = {f x,f y} := by
  obtain ⟨u,v,e,p⟩ := a.exists_endpoints
  rw [Move.palette,p,Set.image_pair,Set.pair_eq_pair_iff]
  rcases h.covers r u with i|i <;> rcases h.covers r v with j|j
  · exact (e (i.trans j.symm)).elim
  · exact .inl ⟨i,j⟩
  · exact .inr ⟨i,j⟩
  exact (e (i.trans j.symm)).elim

theorem first_connected :
    First f ↔ ¬ Silent f ∧ Connected (joint f) := by
  constructor
  · intro h
    obtain ⟨x,y,r⟩ := detected.mp h.1
    exact ⟨h.1,fun a b => joined_iff.mpr ((h.palette r a).trans (h.palette r b).symm)⟩
  rintro ⟨k,h⟩
  obtain ⟨x,y,r⟩ := detected.mp k
  refine first_iff.mpr ⟨x,y,r,fun z => ?_⟩
  by_cases p : f z = f x
  · exact .inl p
  have same := joined_iff.mp (h (Move.make p) (Move.make r))
  change f '' ({z,x} : Set X) = f '' {x,y} at same
  rw [Set.image_pair,Set.image_pair,Set.pair_eq_pair_iff] at same
  exact same.elim (fun a => .inl a.1) (fun a => .inr a.1)

#print axioms cell_injective
#print axioms cell_onto
#print axioms cell_touch
#print axioms joined_iff
#print axioms joint_by_cells
#print axioms first_connected

end GaloisForLFunctions.HTGeometry.Distinctions
