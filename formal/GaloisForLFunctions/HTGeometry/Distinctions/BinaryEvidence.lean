import GaloisForLFunctions.HTGeometry.Distinctions.BlockRepresentation

/-!
# The binary subcase in every cardinality

A negative witness, closure under disagreement and the complete
family of cuts give equivalent recognition tests. Arbitrary positive
tables can have partitions with more than two classes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Blocks

universe u
variable {X : Type*} {E : Type u} {C : Set (Set E)} {D : Set (Setoid X)}

def binary (X : Type*) := {r : Setoid X | Narrow r}

theorem binary_full (X : Type*) : Full (binary X) := by
  rintro A ⟨x,i⟩
  exact ⟨_,narrow_question A,x,test_yes i⟩

theorem binary_simple (X : Type*) : Simple (binary X) := by
  intro s i t j x k
  exact (narrow_cell i x).trans ((congrArg questionOf k).trans (narrow_cell j x).symm)

theorem Full.exact [Nonempty X] (h : Full D) (l : D ⊆ binary X) : D = binary X := by
  apply Set.Subset.antisymm l
  intro s i
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨t,j,w⟩ := h.at_point (self s x)
  exact binary_simple X (l j) i x w ▸ j

variable (e : E ≃ Slot X)

theorem binary_rows : rows e (binary X) = cuts e := by
  ext a
  constructor
  · rintro ⟨s,i,rfl⟩; exact (apart_cut _ _).mpr i
  rintro ⟨S,rfl⟩
  exact ⟨_,narrow_question S,apart_question e S⟩

theorem Full.all_cuts [Nonempty X] (h : Full D) :
    rows e D = cuts e ↔ D ⊆ binary X := by
  constructor
  · intro k s i
    exact (apart_cut _ _).mp (k ▸ (show apart e s ∈ rows e D from ⟨_,i,rfl⟩))
  intro l
  rw [h.exact l,binary_rows]

theorem Full.negative [Nontrivial X] (m : Third X) (h : Full D) :
    Negative (rows e D) ↔ D ⊆ binary X := by
  let g := h.positive e m
  let c := h.chart e
  let f := c.identify m
  have at_pair (s : Setoid X) (i : s ∈ D) (x y : X) :
      g.read (a := apart e s) ⟨s,i,rfl⟩ (f x) (f y) ↔ s x y := by
    by_cases n : x = y
    · subst y; exact iff_of_true ((g.read _).refl _) (s.refl _)
    have l := f.injective.ne n
    have t : link g.slots l = link e n :=
      g.meet_unique l (g.left l) (g.right l)
        ((link_node e n _).mpr (.inl rfl)) ((link_node e n _).mpr (.inr rfl))
    rw [g.related _ l,t,apart_at,not_not]
  rw [g.negative_iff]
  constructor
  · intro k s i x y z
    rw [← at_pair s i x y,← at_pair s i y z,← at_pair s i x z]
    exact k _ _ _ _ _
  rintro l _ ⟨s,i,rfl⟩ a b d
  obtain ⟨x,rfl⟩ := f.surjective a
  obtain ⟨y,rfl⟩ := f.surjective b
  obtain ⟨z,rfl⟩ := f.surjective d
  rw [at_pair s i,at_pair s i,at_pair s i]
  exact l i x y z

theorem negative_iff (h : Positive C) :
    Negative C ↔ experiments h.slots C ⊆ binary (Place C) := by
  letI := h.many
  have t := (full h).negative h.slots h.third
  rwa [recover_rows h] at t

theorem canonical_cuts (h : Positive C) :
    Negative C ↔ C = cuts h.slots := by
  letI := h.many
  rw [negative_iff h,← (full h).all_cuts h.slots,recover_rows]

theorem recognition :
    Positive C ∧ Negative C ↔ ∃ X : Type u, Nontrivial X ∧ Third X ∧
      ∃ e : E ≃ Slot X, C = cuts e := by
  refine ⟨fun ⟨h,k⟩ => ⟨Place C,h.many,h.third,h.slots,(canonical_cuts h).mp k⟩,?_⟩
  rintro ⟨X,n,m,d,rfl⟩
  rw [← binary_rows]
  exact ⟨(binary_full X).positive d m,((binary_full X).negative d m).mpr (Set.Subset.refl _)⟩

theorem determines (h : Positive C) (k : Negative C) : Determined C := by
  letI := h.many
  rw [determined_iff h,(full h).exact ((negative_iff h).mp k)]
  exact binary_simple _

theorem algebra (h : Positive C) :
    Negative C ↔ ∀ a ∈ C, ∀ b ∈ C, toggle a b ∈ C := by
  constructor
  · intro t
    rw [(canonical_cuts h).mp t]
    exact fun _ i _ j => closed _ i j
  intro l p a i x u v
  have t := l _ i _ p.property.1
  obtain ⟨q,_,w,k⟩ := (h.2.2 p).2 _ t x
    ((mem_toggle).mpr (fun j => v (j.mp u)))
  exact ⟨q,w,fun y r s j => k ⟨r,s⟩ (iff_of_true j r)⟩

theorem finite_agreement [Finite E] [Nonempty E] :
    Positive C ∧ Negative C ↔ Optimal C := by
  rw [Records.representation]
  refine ⟨?_,?_⟩
  · rintro ⟨h,k⟩
    exact ⟨Place C,inferInstance,h.many,h.third,h.slots,(canonical_cuts h).mp k⟩
  rintro ⟨X,_,t,g,k,w⟩
  exact recognition.mpr ⟨X,t,g,k,w⟩

#print axioms binary_simple
#print axioms Full.exact
#print axioms Full.negative
#print axioms canonical_cuts
#print axioms recognition
#print axioms determines
#print axioms algebra
#print axioms finite_agreement

end Blocks

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
