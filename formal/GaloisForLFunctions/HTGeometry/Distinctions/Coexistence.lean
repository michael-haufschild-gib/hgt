import GaloisForLFunctions.HTGeometry.Distinctions.Room
import GaloisForLFunctions.HTGeometry.UniformObservations.Matchings

/-!
# Coexistence follows from the visible supports

For a family of elementary changes, ask if the union of every
subfamily can occur as one visible support. In every cardinality
and at every resolution this is decided by forbidden pairs.
Two changes conflict precisely when they meet and connect the
same two answers. The full record still distinguishes all answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

open UniformObservations.Exclusion

variable {X Y Z : Type*} {f : X → Y} {g : X → Z} {s : Set X}

theorem possible_pair (x y : X) : Possible f {x,y} ↔ f x ≠ f y := by
  refine ⟨fun h => ?_,fun n => (pair_elementary n).2.1⟩
  obtain ⟨z,p,q⟩ := h.crossing (x := x) (.inl rfl)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at p
  rcases p with rfl|rfl
  · exact (q rfl).elim
  exact q

theorem possible_recovers :
    (∀ s, Possible f s ↔ Possible g s) ↔ SameInformation f g := by
  refine ⟨fun h x y => ?_,fun h _ => h.possible⟩
  have t := h {x,y}
  rw [possible_pair,possible_pair,not_iff_not] at t
  exact t

namespace Move

variable {a b : Move f} {x y : X}

/-- Each support determines its own pair of answers. -/
def palette (a : Move f) : Set Y := f '' a.val

theorem partner (p : x ∈ a.val) :
    a.turn x ∈ a.val ∧ f (a.turn x) ≠ f x :=
  ⟨a.realizes.stays p,a.realizes.1 x p⟩

theorem site (p : x ∈ a.val) : a.val = {x,a.turn x} := by
  obtain ⟨_,_,n,r⟩ := a.exists_endpoints
  have u := Elementary.forced n (r ▸ a.realizes)
  rw [r] at p
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at p
  rcases p with rfl|rfl
  · rw [r,u,Equiv.swap_apply_left]
  rw [r,u,Equiv.swap_apply_right,Set.pair_comm]

theorem palette_at (p : x ∈ a.val) : a.palette = {f x,f (a.turn x)} := by
  rw [palette,site p,Set.image_pair]

theorem same_at (p : x ∈ a.val) (q : x ∈ b.val) :
    a.palette = b.palette ↔ f (a.turn x) = f (b.turn x) := by
  rw [palette_at p,palette_at q,Set.pair_eq_pair_iff]
  exact ⟨fun w => w.elim (fun k => k.2) (fun k => ((partner p).2 k.2).elim),
    fun w => .inl ⟨rfl,w⟩⟩

theorem partner_eq (p : x ∈ a.val) (q : x ∈ b.val) (h : a.turn x = b.turn x) :
    a = b :=
  Subtype.ext (by rw [site p,site q,h])

end Move

/-- Forget the decomposition and keep only the region of visible change. -/
def extent (A : Set (Move f)) : Set X := {x | ∃ a ∈ A, x ∈ a.val}

/-- All partial unions can themselves occur. This definition uses no
arity, graph, choice of endpoints, or enumeration of a family. -/
def joint (f : X → Y) : Set (Set (Move f)) :=
  {A | ∀ B ⊆ A, Possible f (extent B)}

variable {A B : Set (Move f)} {a b : Move f} {x : X}

theorem extent_pair (a b : Move f) : extent {a,b} = a.val ∪ b.val := by
  ext x
  simp only [extent,Set.mem_setOf_eq,Set.mem_union,Set.exists_mem_insert,
    Set.mem_singleton_iff,exists_eq_left]

theorem extent_mono (h : A ⊆ B) : extent A ⊆ extent B :=
  fun _ ⟨a,p,q⟩ => ⟨a,h p,q⟩

theorem joint_mono (h : B ∈ joint f) (l : A ⊆ B) : A ∈ joint f :=
  fun _ s => h _ (s.trans l)

theorem unique_at (h : A ∈ joint f) (u : a ∈ A) (v : b ∈ A)
    (p : x ∈ a.val) (q : x ∈ b.val) (e : a.palette = b.palette) : a = b := by
  have r := h {a,b} (Set.pair_subset_iff.mpr ⟨u,v⟩)
  rw [extent_pair,Move.site p,Move.site q] at r
  obtain ⟨k,w⟩ := r
  have eq := (Move.same_at p q).mp e
  have only (z : X) (t : z ∈ ({x,a.turn x} ∪ {x,b.turn x} : Set X))
      (d : f z = f (a.turn x)) : k z = x := by
    have i := w.stays t
    have ne := w.1 _ t
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff] at i
    rcases i with (g|g)|(g|g)
    · exact g
    · exact (ne ((congrArg f g).trans d.symm)).elim
    · exact g
    exact (ne ((congrArg f g).trans (d.trans eq).symm)).elim
  exact Move.partner_eq p q (k.injective ((only _ (.inl (.inr rfl)) rfl).trans
    (only _ (.inr (.inr rfl)) eq.symm).symm))

/-- The local condition supplies distinct destinations within each
answer fibre, even if the family or the source is infinite. -/
theorem possible_extent (h : ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A →
    ∀ ⦃x⦄, x ∈ a.val → x ∈ b.val → a.palette = b.palette → a = b) :
    Possible f (extent A) := by
  apply possible_iff_room.mpr
  have pick (x : extent A) : ∃ a ∈ A, x.val ∈ a.val := x.property
  choose m u v using pick
  let k : extent A → extent A := fun x =>
    ⟨(m x).turn x.val,m x,u x,(Move.partner (v x)).1⟩
  have at_k (x : extent A) : (k x).val ∈ (m x).val := (Move.partner (v x)).1
  have back (x : extent A) : (m x).turn (k x).val = x.val := (m x).involutive _
  refine ⟨k,fun x => (Move.partner (v x)).2,fun x y e r => ?_⟩
  have both : (k x).val ∈ (m y).val := by rw [r]; exact at_k y
  have s : (m x).palette = (m y).palette := by
    apply (Move.same_at (at_k x) both).mpr
    rw [back,r,back]
    exact e
  have same := h (u x) (u y) (at_k x) both s
  exact Subtype.ext ((back x).symm.trans (by rw [same,r,back]))

theorem joint_iff :
    A ∈ joint f ↔ ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A →
      ∀ ⦃x⦄, x ∈ a.val → x ∈ b.val → a.palette = b.palette → a = b :=
  ⟨fun h _ u _ v _ => unique_at h u v,fun h _ sub =>
    possible_extent fun _ u _ v => h (sub u) (sub v)⟩

theorem touch_iff :
    Touch (joint f) a b ↔ a.palette = b.palette ∧ ∃ x, x ∈ a.val ∧ x ∈ b.val := by
  constructor
  · rintro (rfl|t)
    · obtain ⟨x,p⟩ := a.property.1
      exact ⟨rfl,x,p,p⟩
    by_contra k
    apply t
    apply joint_iff.mpr
    intro c u d v x p q e
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl
    · rfl
    · exact (k ⟨e,x,p,q⟩).elim
    · exact (k ⟨e.symm,x,q,p⟩).elim
    rfl
  rintro ⟨e,x,p,q⟩
  by_cases l : a = b
  · exact .inl l
  exact .inr fun g => l (unique_at g (.inl rfl) (.inr rfl) p q e)

theorem flag (f : X → Y) : UniformObservations.Exclusion.Flag (joint f) := by
  intro A
  rw [joint_iff]
  exact ⟨fun h _ u _ v t => by
    obtain ⟨e,_,p,q⟩ := touch_iff.mp t
    exact h u v p q e,
    fun h _ u _ v _ p q e => h u v (touch_iff.mpr ⟨e,_,p,q⟩)⟩

#print axioms possible_recovers
#print axioms unique_at
#print axioms possible_extent
#print axioms joint_iff
#print axioms touch_iff
#print axioms flag

end GaloisForLFunctions.HTGeometry.Distinctions
