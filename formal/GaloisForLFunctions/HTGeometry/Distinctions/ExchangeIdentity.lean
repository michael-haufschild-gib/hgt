import GaloisForLFunctions.HTGeometry.Distinctions.PrimitiveExchange
import GaloisForLFunctions.HTGeometry.Distinctions.FirstChart

/-!
# The reversal from explanations is the geometric exchange

The competing explanations of a primitive change reproduce the
unordered operation from shared exclusion tests. Together with the
attained support they require no choice of which answer comes first.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

open UniformObservations.Exclusion

variable {X Y : Type*} {f : X → Y} {x y : X} {A B : Set (Move f)}
variable {a b : Move f}

namespace First

variable (h : First f) (n : f x ≠ f y)

theorem cross_extent (a b : Move f) :
    extent {h.cross n a b,h.cross n b a} = extent {a,b} := by
  rw [extent_pair,extent_pair,h.cross_val,h.cross_val,h.endpoints n a,h.endpoints n b]
  ext
  simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem cross_changed (t : ¬ Touch (joint f) a b) :
    {a,b} ≠ ({h.cross n a b,h.cross n b a} : Set (Move f)) := by
  intro e
  have k := h.responds n
  apply t
  rcases Set.pair_eq_pair_iff.mp e with w|w
  · exact w.1.symm ▸ (k.reversed.reaches b a).flip
  exact w.2.symm ▸ k.reaches a b

theorem flip_cross (t : ¬ Touch (joint f) a b) :
    Flip f {a,b} {h.cross n a b,h.cross n b a} := by
  obtain ⟨C,g⟩ := h.flip_exists.mpr ⟨a,b,t,rfl⟩
  have u := cover_pair (h.cross_extent n a b)
  rw [g.sound.2.2,Set.mem_insert_iff,Set.mem_singleton_iff] at u
  rwa [u.resolve_left (h.cross_changed n t).symm]

theorem flip_exchange (a b : Move f) :
    Flip f {a,b} B ↔ ¬ Touch (joint f) a b ∧ B = {c | c ∈ h.replaces.exchange s(a,b)} := by
  obtain ⟨_,_,d⟩ := detected.mp h.1
  have e : {c | c ∈ h.replaces.exchange s(a,b)} =
      {h.cross d a b,h.cross d b a} := by
    ext c
    rw [Set.mem_setOf_eq,h.exchange d,Sym2.mem_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  rw [e]
  exact ⟨fun g => ⟨g.sound.1.free,g.unique (h.flip_cross d g.sound.1.free)⟩,
    by rintro ⟨t,rfl⟩; exact h.flip_cross d t⟩

include h

theorem flip_shared (t : ¬ Touch (joint f) a b) :
    Flip f {a,b} B ↔ Shared.Replacement (joint f) a b B := by
  rw [h.flip_exchange,h.replaces.replaces_pair t,and_iff_right t]

/-- The input type of the reversal is determined by the fibres. -/
theorem flip_iff :
    Flip f A B ↔ ∃ a b, A = {a,b} ∧ ¬ Touch (joint f) a b ∧
      B = {c | c ∈ h.replaces.exchange s(a,b)} := by
  constructor
  · intro g
    obtain ⟨a,b,_,rfl⟩ := h.flip_exists.mp ⟨B,g⟩
    exact ⟨a,b,rfl,(h.flip_exchange a b).mp g⟩
  rintro ⟨a,b,rfl,p⟩
  exact (h.flip_exchange a b).mpr p

/-- A region can be recognized by testing arbitrary irredundant covers. -/
theorem region_iff (A : Set (Move f)) :
    Shared.Region (joint f) A ↔ ∀ U V, Flip f U V → U ⊆ A → V ⊆ A := by
  constructor
  · intro r U V m k
    obtain ⟨a,b,t,rfl⟩ := h.flip_exists.mp ⟨V,m⟩
    exact r (k (.inl rfl)) (k (.inr rfl)) t ((h.flip_shared t).mp m)
  intro r x y T u v t w
  exact r _ _ ((h.flip_shared t).mpr w) (Set.pair_subset_iff.mpr ⟨u,v⟩)

end First

#print axioms First.cross_extent
#print axioms First.flip_cross
#print axioms First.flip_exchange
#print axioms First.flip_shared
#print axioms First.flip_iff
#print axioms First.region_iff

end GaloisForLFunctions.HTGeometry.Distinctions
