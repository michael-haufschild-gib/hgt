import GaloisForLFunctions.HTGeometry.Distinctions.ExchangeIdentity

/-!
# What can be recovered from losing the decomposition?

A union may have many inverse images. No validity or minimality test
is imposed on those inverse images. Minimal collisions of the union
map are exactly the minimal ambiguities of a relabelling. This works
for arbitrary answer sets.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y E : Type*} {f : X → Y} {s t : Set X}

def Collision (U : Set E → Set X) (s : Set X) := {A | U A = s}.Nontrivial

def Critical (U : Set E → Set X) (s : Set X) :=
  Collision U s ∧ ∀ t ⊆ s, Collision U t → t = s

def inverseMin (U : Set E → Set X) (s : Set X) : Set (Set E) :=
  {A | U A = s ∧ ∀ B ⊆ A, U B = s → B = A}

/-- A test only on the fibres of a set map. -/
def alternatives (U : Set E → Set X) : Set (Set E) :=
  {A | ∀ B ⊆ A, B.Nontrivial → Collision U (U B)}

theorem Ambiguous.collision (h : Ambiguous f s) : Collision (extent (f := f)) s := by
  obtain ⟨A,u,B,v,k⟩ := h.2
  exact ⟨A,u.1,B,v.1,k⟩

/-- One missing piece covered in full by a different family. -/
theorem collision_iff :
    Collision (extent (f := f)) s ↔
      ∃ B : Set (Move f), extent B = s ∧ ∃ a ∉ B, a.val ⊆ s := by
  constructor
  · rintro ⟨A,h,B,k,n⟩
    change extent A = s at h
    change extent B = s at k
    by_cases r : A ⊆ B
    · obtain ⟨a,u,v⟩ := Set.not_subset.mp (fun w => n (Set.Subset.antisymm r w))
      exact ⟨A,h,a,v,k ▸ inside u⟩
    obtain ⟨a,u,v⟩ := Set.not_subset.mp r
    exact ⟨B,k,a,v,h ▸ inside u⟩
  rintro ⟨B,k,a,v,i⟩
  refine ⟨B,k,insert a B,?_,fun w => v (w.symm ▸ (Set.mem_insert a B))⟩
  change extent (insert a B) = s
  refine Set.Subset.antisymm ?_ (k ▸ extent_mono (Set.subset_insert _ _))
  rintro x ⟨b,u,p⟩
  rcases Set.mem_insert_iff.mp u with rfl|m
  · exact i p
  exact k ▸ inside m p

theorem Collision.enlarge (h : Collision (extent (f := f)) s)
    {A : Set (Move f)} (k : s ⊆ extent A) : Collision (extent (f := f)) (extent A) := by
  obtain ⟨B,w,a,v,i⟩ := collision_iff.mp h
  let R := {b ∈ A | b ≠ a} ∪ B
  refine collision_iff.mpr ⟨R,?_,a,fun p => p.elim (fun u => u.2 rfl) v,i.trans k⟩
  apply Set.Subset.antisymm
  · rintro x ⟨b,u,p⟩
    exact u.elim (fun q => inside q.1 p) (fun q => k (w ▸ inside q p))
  rintro x ⟨b,u,p⟩
  by_cases e : b = a
  · subst b
    have j : x ∈ extent B := by rw [w]; exact i p
    exact extent_mono (Set.subset_union_right (s := {b ∈ A | b ≠ a})) j
  exact ⟨b,.inl ⟨u,e⟩,p⟩

private theorem other_point {a : Move f} {x y : X} {B : Set (Move f)}
    (w : a.val = {x,y}) (b : a ∉ B) (k : extent B = s) (u : x ∈ s) :
    ∃ z ∈ s, f x ≠ f z ∧ z ≠ y := by
  obtain ⟨c,i,j⟩ := show x ∈ extent B by rwa [k]
  refine ⟨c.turn x,k ▸ inside i (Move.partner j).1,(Move.partner j).2.symm,?_⟩
  intro e
  have r : a = c := Subtype.ext (by rw [w,Move.site j,e])
  exact b (r.symm ▸ i)

/-- A missing edge forces two more endpoints, which may coincide
only when the available colours already give a triangle. -/
theorem Collision.shape (h : Collision (extent (f := f)) s) :
    ∃ t ⊆ s, Triangle f t ∨ Square f t := by
  obtain ⟨B,k,a,b,l⟩ := collision_iff.mp h
  obtain ⟨x,y,n,w⟩ := a.exists_endpoints
  have i : x ∈ s := l (by rw [w]; exact .inl rfl)
  have j : y ∈ s := l (by rw [w]; exact .inr rfl)
  obtain ⟨z,u,r,c⟩ := other_point w b k i
  obtain ⟨v,d,t,g⟩ := other_point (w.trans (Set.pair_comm _ _)) b k j
  by_cases p : f y = f z
  · by_cases q : f x = f v
    · exact ⟨{x,v,y,z},Set.insert_subset i (Set.insert_subset d (Set.pair_subset_iff.mpr ⟨j,u⟩)),
        .inr ⟨x,v,y,z,q,p,n,g.symm,c.symm,rfl⟩⟩
    exact ⟨{x,y,v},Set.insert_subset i (Set.pair_subset_iff.mpr ⟨j,d⟩),
      .inl ⟨x,y,v,n,q,t,rfl⟩⟩
  exact ⟨{x,y,z},Set.insert_subset i (Set.pair_subset_iff.mpr ⟨j,u⟩),
    .inl ⟨x,y,z,n,r,p,rfl⟩⟩

theorem critical_iff : Critical (extent (f := f)) s ↔ MinimalAmbiguity f s := by
  constructor
  · rintro ⟨c,m⟩
    obtain ⟨t,u,w⟩ := c.shape
    exact (m _ u (shape_ambiguous w).collision) ▸ minimal_iff.mpr w
  intro h
  refine ⟨h.1.collision,fun t u k => ?_⟩
  obtain ⟨v,i,b⟩ := k.shape
  have e := h.2 _ (i.trans u) (shape_ambiguous b)
  exact Set.Subset.antisymm u (e ▸ i)

theorem First.flip_of_collision (h : First f) {A B : Set (Move f)} :
    Flip f A B ↔ Critical (extent (f := f)) (extent A) ∧ A ≠ B ∧
      A ∈ inverseMin extent (extent A) ∧ B ∈ inverseMin extent (extent A) := by
  constructor
  · intro h
    obtain ⟨i,k,w⟩ := h.sound
    change _ ∧ _ ∧ A ∈ explanations f (extent A) ∧ B ∈ explanations f (extent A)
    rw [w]
    exact ⟨critical_iff.mpr i,k,.inl rfl,.inr rfl⟩
  rintro ⟨i,d,r,s⟩
  have q := critical_iff.mp i
  obtain ⟨V,W,_,e⟩ := (h.only_squares.mp q).two
  change A ∈ explanations f (extent A) at r
  change B ∈ explanations f (extent A) at s
  rw [e,Set.mem_insert_iff,Set.mem_singleton_iff] at r s
  refine ⟨_,q,d,e.trans ?_⟩
  rcases r with rfl|rfl <;> rcases s with rfl|rfl
  · exact (d rfl).elim
  · rfl
  · exact Set.pair_comm _ _
  exact (d rfl).elim

#print axioms collision_iff
#print axioms Collision.enlarge
#print axioms Collision.shape
#print axioms critical_iff
#print axioms First.flip_of_collision

end GaloisForLFunctions.HTGeometry.Distinctions
