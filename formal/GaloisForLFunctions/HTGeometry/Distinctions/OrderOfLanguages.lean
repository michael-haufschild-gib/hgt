import GaloisForLFunctions.HTGeometry.Distinctions.IntrinsicSplitting

/-!
# Reading the product from any unlabelled copy of the order

Only the order of possible losses is required. Every order
isomorphism automatically preserves compatibility, complementary
factors, and the criterion for reversal to be an order symmetry.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

variable {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q] [OrderBot Q]
  {a b c : P}

theorem map_separate (i : P ≃o Q) :
    Separate (i a) (i b) ↔ Separate a b := by
  constructor
  · intro h d p q
    exact i.injective ((h _ (i.monotone p) (i.monotone q)).trans i.map_bot.symm)
  intro h t
  obtain ⟨d,rfl⟩ := i.surjective t
  intro l m
  rw [h _ (i.le_iff_le.mp l) (i.le_iff_le.mp m),i.map_bot]

omit [OrderBot P] [OrderBot Q] in
theorem map_tests (i : P ≃o Q) :
    (∀ z, z ≤ i a → z ≤ i b → z ≤ i c) ↔ (∀ z, z ≤ a → z ≤ b → z ≤ c) := by
  refine ⟨fun h z l k => i.le_iff_le.mp (h _ (i.monotone l) (i.monotone k)),fun h z => ?_⟩
  obtain ⟨d,rfl⟩ := i.surjective z
  exact fun l m => i.monotone (h d (i.le_iff_le.mp l) (i.le_iff_le.mp m))

omit [OrderBot P] [OrderBot Q] in
theorem map_determines (i : P ≃o Q) :
    Determines (i a) (i b) (i c) ↔ Determines a b c := by
  constructor
  · intro h d l e k u v
    exact i.le_iff_le.mp (h _ (i.monotone l) _ (i.monotone k)
      ((map_tests i).mpr u) ((map_tests i).mpr v))
  intro h d l e k u v
  obtain ⟨r,rfl⟩ := i.surjective d
  obtain ⟨s,rfl⟩ := i.surjective e
  exact i.monotone (h r (i.le_iff_le.mp l) s (i.le_iff_le.mp k)
    ((map_tests i).mp u) ((map_tests i).mp v))

theorem map_split (i : P ≃o Q) :
    Splits (i a) (i b) (i c) ↔ Splits a b c := by
  rw [Splits,Splits,i.le_iff_le,i.le_iff_le,map_separate,map_determines]

def Central (a c : P) := ∃ b, Splits a b c

def BooleanInterval (c : P) := ∀ a ≤ c, Central a c

theorem map_central (i : P ≃o Q) : Central (i a) (i c) ↔ Central a c := by
  refine ⟨?_,fun ⟨b,k⟩ => ⟨_,(map_split i).mpr k⟩⟩
  rintro ⟨z,k⟩
  obtain ⟨b,rfl⟩ := i.surjective z
  exact ⟨_,(map_split i).mp k⟩

theorem map_boolean (i : P ≃o Q) : BooleanInterval (i c) ↔ BooleanInterval c := by
  refine ⟨fun h _ l => (map_central i).mp (h _ (i.monotone l)),fun h z l => ?_⟩
  obtain ⟨d,rfl⟩ := i.surjective z
  exact (map_central i).mpr (h _ (i.le_iff_le.mp l))

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

theorem compatibility_order : Recovers {u,v} ↔ ∃ w, Splits u v w := by
  rw [recovery]
  exact ⟨fun h => ⟨_,h.splits⟩,fun ⟨_,t⟩ => Loss.factors_apart t⟩

theorem central_factor : Central u w ↔ w.Factor u :=
  exists_congr fun _ => Loss.order_only

theorem boolean_interval : BooleanInterval w ↔ Monotone w.turn := by
  rw [Loss.binary,Loss.all_factors]
  simp only [BooleanInterval,central_factor]

variable {C : Type*} [BooleanAlgebra C]

theorem map_recovery (i : Loss B ≃o Loss C) :
    Recovers {i u,i v} ↔ Recovers {u,v} := by
  rw [compatibility_order,compatibility_order]
  refine ⟨?_,fun ⟨z,k⟩ => ⟨_,(map_split i).mpr k⟩⟩
  rintro ⟨t,l⟩
  obtain ⟨z,rfl⟩ := i.surjective t
  exact ⟨_,(map_split i).mp l⟩

theorem map_binary (i : Loss B ≃o Loss C) : (i w).Binary ↔ w.Binary := by
  rw [← Loss.binary,← Loss.binary,← boolean_interval,← boolean_interval,map_boolean]

#print axioms map_split
#print axioms map_central
#print axioms map_boolean
#print axioms compatibility_order
#print axioms central_factor
#print axioms boolean_interval
#print axioms map_recovery
#print axioms map_binary

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
