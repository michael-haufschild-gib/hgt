import GaloisForLFunctions.HTGeometry.Distinctions.Components
import GaloisForLFunctions.HTGeometry.UniformObservations.ChartTables
import GaloisForLFunctions.HTGeometry.UniformObservations.ExchangeGeometry

/-!
# Exactly the first distinctions generate one exchange geometry

Names for the two answers give temporary coordinates. Changing their
order leaves the unordered exchange unchanged. A visible observation
admits a single global replacement geometry exactly when it is a first
distinction.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

open UniformObservations.Exclusion

variable {X Y : Type*} {f : X → Y} {x y : X} {A : Set (Move f)}

namespace First

variable (h : First f) (n : f x ≠ f y)

/-- In any cardinality one may use either ordering of the answers. -/
def chart : Move f ≃ Fibre f (f x) × Fibre f (f y) :=
  (Equiv.ofBijective (cell f n) ⟨cell_injective n f,fun a => cell_onto n (h.palette n a)⟩).symm

theorem chart_symm (p) : (h.chart n).symm p = cell f n p := rfl

theorem of_chart (a : Move f) : cell f n (h.chart n a) = a :=
  (h.chart n).symm_apply_apply a

theorem chart_of (p) : h.chart n (cell f n p) = p :=
  (h.chart n).apply_symm_apply p

theorem endpoints (a : Move f) :
    a.val = {(h.chart n a).1.val,(h.chart n a).2.val} :=
  (congrArg Subtype.val (h.of_chart n a)).symm

theorem touches (a b : Move f) :
    Touch (joint f) a b ↔ (h.chart n a).1 = (h.chart n b).1 ∨
      (h.chart n a).2 = (h.chart n b).2 := by
  have t := cell_touch n (h.chart n a) (h.chart n b)
  rwa [h.of_chart,h.of_chart] at t

theorem family : joint f = Reading.arranged (h.chart n) := by
  ext A
  rw [flag f A]
  constructor
  · intro t
    exact ⟨fun _ p _ q e => t p q ((h.touches n _ _).mpr (.inl e)),
      fun _ p _ q e => t p q ((h.touches n _ _).mpr (.inr e))⟩
  rintro ⟨l,r⟩ a u b v t
  exact ((h.touches n a b).mp t).elim (l u v) (r u v)

theorem presents :
    Presents (joint f) (fun a => (h.chart n a).1) (fun a => (h.chart n a).2) := by
  rw [h.family n]
  exact ⟨(h.chart n).injective,fun _ => Iff.rfl⟩

def cross := Reading.cross (h.chart n)

theorem cross_chart (a b : Move f) :
    h.chart n (h.cross n a b) = ((h.chart n a).1,(h.chart n b).2) :=
  Reading.cross_eq _ _ _

theorem cross_val (a b : Move f) :
    (h.cross n a b).val = {(h.chart n a).1.val,(h.chart n b).2.val} := by
  rw [h.endpoints n (h.cross n a b),h.cross_chart]

theorem responds : Binary.Responds (joint f) (h.cross n) := by
  rw [h.family n]
  exact Reading.responds _

include h

theorem replaces : Shared.Replaces (joint f) := by
  obtain ⟨_,_,e⟩ := detected.mp h.1
  exact (Shared.replacement_iff _).mpr ⟨_,h.responds e⟩

theorem common {a b : Move f} :
    Touch (joint f) a b ↔ ∃ z, z ∈ a.val ∧ z ∈ b.val := by
  rw [touch_iff,and_iff_right (joined_iff.mp ((first_connected.mp h).2 a b))]

theorem disjoint :
    A ∈ joint f ↔ ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ A → ∀ ⦃z⦄, z ∈ a.val → z ∈ b.val → a = b := by
  rw [flag f A]
  exact ⟨fun t _ p _ q _ u v => t p q (h.common.mpr ⟨_,u,v⟩),fun t _ p _ q r => by
    obtain ⟨_,u,v⟩ := h.common.mp r
    exact t p q u v⟩

/-- The two outputs are the two other ways to connect the ends. -/
theorem exchange (a b : Move f) :
    h.replaces.exchange s(a,b) = s(h.cross n a b,h.cross n b a) :=
  h.replaces.on_pair (h.responds n) a b

end First

theorem first_iff_exchange :
    First f ↔ ¬ Silent f ∧ Shared.Replaces (joint f) := by
  refine ⟨fun h => ⟨h.1,h.replaces⟩,fun ⟨v,r⟩ => ?_⟩
  obtain ⟨_,k⟩ := r.rectangle
  exact first_connected.mpr ⟨v,k.connected⟩

/-- The largest hereditary family all of whose total supports are visible. -/
theorem universal (f : X → Y) : IsGreatest
    {N : Set (Set (Move f)) |
      (∀ A ∈ N, ∀ B ⊆ A, B ∈ N) ∧ ∀ A ∈ N, Possible f (extent A)} (joint f) :=
  ⟨⟨fun _ h _ s => joint_mono h s,fun A h => h A Set.Subset.rfl⟩,
    fun _ w _ t B l => w.2 B (w.1 _ t B l)⟩

#print axioms First.family
#print axioms First.responds
#print axioms First.replaces
#print axioms First.disjoint
#print axioms First.exchange
#print axioms first_iff_exchange
#print axioms universal

end GaloisForLFunctions.HTGeometry.Distinctions
