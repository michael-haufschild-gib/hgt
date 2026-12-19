import GaloisForLFunctions.HTGeometry.UniformObservations.Passage
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# How many alternatives survive a passage?

Require preservation only when the middle map is injective. For any probe
type K, ask what is accepted by all such decisions that accept somewhere
with K as middle type. The resulting predicate on probes determines an
actual type up to bijection, even for infinite sets. Its finite cardinality
is the number of possible intermediates. No additivity is required.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Passage

universe u

def StableInj (D : Decision.{u}) : Prop :=
  ∀ {X Y Z X' Y' Z' : Type u}
    {A : Incidence X Y} {B : Incidence Y Z} {A' : Incidence X' Y'} {B' : Incidence Y' Z'}
    (f : X → X') (g : Y ↪ Y') (k : Z → Z'),
    (∀ x y, A x y → A' (f x) (g y)) → (∀ y z, B y z → B' (g y) (k z)) →
    ∀ x z, D X Y Z A B x z → D X' Y' Z' A' B' (f x) (k z)

def LiveAt (D : Decision.{u}) (K : Type u) : Prop :=
  ∃ X Z A B x z, D X K Z A B x z

variable {X Y Z : Type u}

/-- An acceptance test indexed by a bare set of alternatives. -/
def accepts (K : Type u) (A : Incidence X Y) (B : Incidence Y Z) (x : X) (z : Z) : Prop :=
  ∀ D : Decision.{u}, StableInj D → LiveAt D K → D X Y Z A B x z

abbrev Middle (A : Incidence X Y) (B : Incidence Y Z) (x : X) (z : Z) :=
  {y : Y // A x y ∧ B y z}

theorem accepts_iff (K : Type u) (A : Incidence X Y) (B : Incidence Y Z) (x : X) (z : Z) :
    accepts K A B x z ↔ Nonempty (K ↪ Middle A B x z) := by
  constructor
  · intro all
    let D : Decision.{u} := fun _ _ _ R S a b => Nonempty (K ↪ Middle R S a b)
    have keep : StableInj D := by
      rintro U V W U' V' W' R S R' S' f g k l r a b ⟨e⟩
      let t : Middle R S a b → Middle R' S' (f a) (k b) :=
        fun v => ⟨g v.val, l _ _ v.property.1, r _ _ v.property.2⟩
      have inj : Function.Injective t :=
        fun _ _ h => Subtype.ext (g.injective (congrArg Subtype.val h))
      exact ⟨e.trans ⟨t, inj⟩⟩
    have live : LiveAt D K := by
      refine ⟨PUnit, PUnit, fun _ _ => True, fun _ _ => True, PUnit.unit, PUnit.unit, ?_⟩
      exact ⟨⟨fun v => ⟨v, trivial, trivial⟩, fun _ _ h => congrArg Subtype.val h⟩⟩
    exact all D keep live
  · rintro ⟨e⟩ D keep ⟨U, W, R, S, a, b, yes⟩
    let g : K ↪ Y := ⟨fun k => (e k).val, fun _ _ h => e.injective (Subtype.ext h)⟩
    exact keep (A' := A) (B' := B) (fun _ => x) g (fun _ => z)
      (fun _ v _ => (e v).property.1) (fun v _ _ => (e v).property.2) a b yes

/-- Two passages have identical probe responses exactly when their intermediate
possibilities are in bijection. -/
theorem same_probes_iff {U V W : Type u} (A : Incidence X Y) (B : Incidence Y Z)
    (x : X) (z : Z) (R : Incidence U V) (S : Incidence V W) (a : U) (b : W) :
    (∀ K : Type u, accepts K A B x z ↔ accepts K R S a b) ↔
      Nonempty (Middle A B x z ≃ Middle R S a b) := by
  simp only [accepts_iff]
  constructor
  · intro h
    obtain ⟨f⟩ := (h _).mp ⟨Function.Embedding.refl _⟩
    obtain ⟨g⟩ := (h _).mpr ⟨Function.Embedding.refl _⟩
    exact f.antisymm g
  · rintro ⟨e⟩ K
    exact ⟨fun ⟨i⟩ => ⟨i.trans e.toEmbedding⟩, fun ⟨i⟩ => ⟨i.trans e.symm.toEmbedding⟩⟩

theorem one_probe (A : Incidence X Y) (B : Incidence Y Z) (x : X) (z : Z) :
    accepts PUnit A B x z ↔ forced A B x z := by
  rw [accepts_iff, forced_iff]
  constructor
  · rintro ⟨f⟩
    exact ⟨_, (f PUnit.unit).property⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨fun _ => ⟨y, hy⟩, fun _ _ _ => Subsingleton.elim _ _⟩⟩

open scoped Classical
noncomputable section

variable [Fintype Y]

/-- Finite probe responses form an initial segment with a unique endpoint. -/
theorem unique_capacity (A : Incidence X Y) (B : Incidence Y Z) (x : X) (z : Z) :
    ∃! n : ℕ, ∀ k : ℕ, accepts (ULift.{u} (Fin k)) A B x z ↔ k ≤ n := by
  have cut (k : ℕ) : accepts (ULift.{u} (Fin k)) A B x z ↔
      k ≤ Fintype.card (Middle A B x z) := by
    rw [accepts_iff, Function.Embedding.nonempty_iff_card_le, Fintype.card_ulift,
      Fintype.card_fin]
  refine ⟨_, cut, fun n hn => le_antisymm ?_ ?_⟩
  · exact (cut n).mp ((hn n).mpr le_rfl)
  · exact (hn _).mp ((cut _).mpr le_rfl)

/-- The largest probe universally accepted, defined independently of a sum. -/
def capacity (A : Incidence X Y) (B : Incidence Y Z) (x : X) (z : Z) : ℕ :=
  Classical.choose (unique_capacity A B x z).exists

theorem capacity_eq (A : Incidence X Y) (B : Incidence Y Z) (x : X) (z : Z) :
    capacity A B x z = Fintype.card (Middle A B x z) := by
  refine (unique_capacity A B x z).unique
    (Classical.choose_spec (unique_capacity A B x z).exists) (fun k => ?_)
  rw [accepts_iff, Function.Embedding.nonempty_iff_card_le, Fintype.card_ulift,
    Fintype.card_fin]

theorem capacity_pos (A : Incidence X Y) (B : Incidence Y Z) (x : X) (z : Z) :
    0 < capacity A B x z ↔ forced A B x z := by
  rw [capacity_eq, Fintype.card_pos_iff, forced_iff]
  exact ⟨fun ⟨y⟩ => ⟨_, y.property⟩, fun ⟨y, h⟩ => ⟨⟨y, h⟩⟩⟩

#print axioms accepts_iff
#print axioms same_probes_iff
#print axioms one_probe
#print axioms unique_capacity
#print axioms capacity_eq
#print axioms capacity_pos

end
end GaloisForLFunctions.HTGeometry.UniformObservations.Passage
