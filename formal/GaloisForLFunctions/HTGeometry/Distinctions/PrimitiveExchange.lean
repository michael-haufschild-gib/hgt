import GaloisForLFunctions.HTGeometry.Distinctions.Ambiguity

/-!
# Recovering coexistence from primitive ambiguity

In a first distinction the two notions can be defined independently.
The smallest possible supports with nonunique explanations recover
the entire family of jointly possible changes. No pair exclusion
or shared test enters the explanation problem.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

open UniformObservations.Exclusion

variable {X Y : Type*} {f : X → Y} {A B : Set (Move f)} {a b : Move f}

/-- Both the domain and the image are arbitrary families of moves. -/
def Flip (f : X → Y) (A B : Set (Move f)) : Prop :=
  ∃ s, MinimalAmbiguity f s ∧ A ≠ B ∧ explanations f s = {A,B}

theorem Flip.symm (u : Flip f A B) : Flip f B A := by
  obtain ⟨s,p,q,r⟩ := u
  exact ⟨s,p,q.symm,r.trans (Set.pair_comm _ _)⟩

theorem Flip.sound (u : Flip f A B) :
    MinimalAmbiguity f (extent A) ∧ A ≠ B ∧ explanations f (extent A) = {A,B} := by
  obtain ⟨s,p,q,r⟩ := u
  have v : A ∈ explanations f s := by rw [r]; exact .inl rfl
  rw [v.1]
  exact ⟨p,q,r⟩

theorem Flip.unique (p : Flip f A B) {C} (q : Flip f A C) : B = C := by
  have h := p.sound.2.2.symm.trans q.sound.2.2
  exact (Set.pair_eq_pair_iff.mp h).elim (fun r => r.2) (fun r => (q.sound.2.1 r.1).elim)

theorem joint_pair :
    {a,b} ∈ joint f ↔ Possible f (extent {a,b}) := by
  refine ⟨fun h => h _ Set.Subset.rfl,fun h S sub => ?_⟩
  by_cases u : a ∈ S
  · by_cases v : b ∈ S
    · rwa [Set.Subset.antisymm sub (Set.pair_subset_iff.mpr ⟨u,v⟩)]
    have e : S = {a} := Set.Subset.antisymm
      (fun x p => ((Set.mem_insert_iff.mp (sub p)).resolve_right
        fun k => v ((Set.mem_singleton_iff.mp k) ▸ p))) (Set.singleton_subset_iff.mpr u)
    rw [e,extent_singleton]
    exact a.property.2.1
  by_cases v : b ∈ S
  · have e : S = {b} := Set.Subset.antisymm
      (fun x p => ((Set.mem_insert_iff.mp (sub p)).resolve_left
        fun k => u (k ▸ p))) (Set.singleton_subset_iff.mpr v)
    rw [e,extent_singleton]
    exact b.property.2.1
  have e : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ p =>
    (Set.mem_insert_iff.mp (sub p)).elim (fun r => u (r ▸ p))
      fun r => v ((Set.mem_singleton_iff.mp r) ▸ p)
  rw [e,extent_empty]
  exact possible_empty _

theorem MinimalAmbiguity.free (p : MinimalAmbiguity f (extent {a,b})) :
    ¬ Touch (joint f) a b := by
  rintro (rfl|k)
  · apply p.1.composite
    rw [Set.pair_eq_singleton,extent_singleton]
    exact a.property
  exact k (joint_pair.mpr p.1.1)

theorem cell_extent {c d : Y} (n : c ≠ d) (p q : Fibre f c × Fibre f d) :
    extent {cell f n p,cell f n q} = {p.1.val,q.1.val,p.2.val,q.2.val} := by
  ext
  simp only [extent_pair,cell_val,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem cell_square {c d : Y} (n : c ≠ d) {p q : Fibre f c × Fibre f d}
    (g : ¬ Touch (joint f) (cell f n p) (cell f n q)) :
    Square f (extent {cell f n p,cell f n q}) := by
  rw [cell_touch n] at g
  exact ⟨_,_,_,_,p.1.property.trans q.1.property.symm,p.2.property.trans q.2.property.symm,
    different n p.1 p.2,fun e => g (.inl (Subtype.ext e)),
    fun e => g (.inr (Subtype.ext e)),cell_extent n p q⟩

/-- Two distinct independent changes in a single component have
a minimally ambiguous union, at every resolution. -/
theorem same_component_square (r : a.palette = b.palette)
    (g : ¬ Touch (joint f) a b) : Square f (extent {a,b}) := by
  obtain ⟨_,_,n,e⟩ := a.levels
  obtain ⟨_,rfl⟩ := cell_onto n e
  obtain ⟨_,rfl⟩ := cell_onto n (r.symm.trans e)
  exact cell_square n g

theorem First.free_iff (h : First f) :
    ¬ Touch (joint f) a b ↔ MinimalAmbiguity f (extent {a,b}) :=
  ⟨fun g => h.only_squares.mpr (same_component_square
    (joined_iff.mp ((first_connected.mp h).2 a b)) g),MinimalAmbiguity.free⟩

theorem First.reconstruct (h : First f) :
    A ∈ joint f ↔ ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → a ≠ b →
      MinimalAmbiguity f (extent {a,b}) := by
  rw [flag f A]
  refine ⟨fun k _ p _ q t => h.free_iff.mp fun r => t (k p q r),fun k _ p _ q t => ?_⟩
  by_contra n
  exact (k p q n).free t

theorem First.flip_exists (h : First f) :
    (∃ B, Flip f A B) ↔ ∃ a b, ¬ Touch (joint f) a b ∧ A = {a,b} := by
  constructor
  · rintro ⟨_,u⟩
    obtain ⟨s,p,_,r⟩ := u
    have v : A ∈ explanations f s := by rw [r]; exact .inl rfl
    obtain ⟨x,y,z,w,e,t,i,_,_,rfl⟩ := h.only_squares.mp p
    have j : f x ≠ f w := fun g => i (g.trans t.symm)
    have k : f y ≠ f z := fun g => i (e.trans g)
    have l : f y ≠ f w := fun g => j (e.trans g)
    have m := v.1
    rw [square_fibre e t i j k l,Set.mem_insert_iff,Set.mem_singleton_iff] at v
    rcases v with rfl|rfl <;> exact ⟨_,_,MinimalAmbiguity.free (m.symm ▸ p),rfl⟩
  rintro ⟨a,b,t,rfl⟩
  have k := h.free_iff.mp t
  obtain ⟨P,Q,d,e⟩ := (h.only_squares.mp k).two
  have bnd : {a,b} ∈ explanations f (extent {a,b}) := cover_pair rfl
  rw [e,Set.mem_insert_iff,Set.mem_singleton_iff] at bnd
  rcases bnd with rfl|rfl
  · exact ⟨_,_,k,d,e⟩
  exact ⟨_,_,k,d.symm,e.trans (Set.pair_comm _ _)⟩

#print axioms Flip.symm
#print axioms Flip.unique
#print axioms joint_pair
#print axioms same_component_square
#print axioms First.free_iff
#print axioms First.reconstruct
#print axioms First.flip_exists

end GaloisForLFunctions.HTGeometry.Distinctions
