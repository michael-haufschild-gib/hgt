import GaloisForLFunctions.HTGeometry.Distinctions.SelectingSubfamilies

/-!
# Composition for arbitrary selections of independent observations

The two partial products have a common middle part. Its
reversal acts twice and cancels. This proves the symmetric
difference law without imposing an order of summation.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

universe v

variable {B : Type v} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

variable {I : Type v} {p q : I → B} {d : B} {U V : Set B}

variable {J : Type*} {f : J → Loss B} {g : J → DedekindCut B}

open Readings.Incidence.Unions

variable {S T : Set (Loss B)} {F : B → B}

theorem selection_law (k : Products B) (h : (S ∪ T).Pairwise Apart)
    (p : Hull S u.may) (q : Hull T v.may) (r : Hull ((S \ T) ∪ (T \ S)) w.may) :
    w.turn = u.turn ∘ v.turn := by
  have l : S.Pairwise Apart := fun _ a _ b => h (.inl a) (.inl b)
  have m : T.Pairwise Apart := fun _ a _ b => h (.inr a) (.inr b)
  obtain ⟨u₁,t₁,-⟩ := part_exists k l p (show S \ T ⊆ S from fun _ a => a.1)
  obtain ⟨u₂,t₂,-⟩ := part_exists k l p (show S ∩ T ⊆ S from Set.inter_subset_left)
  obtain ⟨u₃,t₃,-⟩ := part_exists k m q (show T \ S ⊆ T from fun _ a => a.1)
  have e : (S \ T) ∪ (S ∩ T) = S := by
    ext a
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
    grind only
  have f : S ∩ T ∪ (T \ S) = T := by
    ext a
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
    grind only
  have p₁ := (disjoint_union t₁ t₂ (e.symm ▸ p) (e.symm ▸ l)
    (Set.disjoint_left.mpr fun _ a b => a.2 b.2)).2
  have p₂ := (disjoint_union t₂ t₃ (f.symm ▸ q) (f.symm ▸ m)
    (Set.disjoint_left.mpr fun _ a b => b.2 a.1)).2
  have y : (S \ T) ∪ (T \ S) ⊆ S ∪ T := fun _ a =>
    a.elim (fun z => .inl z.1) (fun z => .inr z.1)
  have p₃ := (disjoint_union t₁ t₃ r (fun _ a _ b => h (y a) (y b))
    (Set.disjoint_left.mpr fun _ a b => a.2 b.1)).2
  rw [p₁,p₂,p₃]
  funext x
  exact congrArg u₁.turn (u₂.reversal (u₃.turn x)).symm

theorem selection_faithful (h : (S ∪ T).Pairwise Apart) (p : Hull S u.may)
    (q : Hull T v.may) :
    u.turn = v.turn ↔ ∀ a : Loss B, a ≠ ⊥ → (a ∈ S ↔ a ∈ T) := by
  have m : (T ∪ S).Pairwise Apart := (Set.union_comm S T) ▸ h
  constructor
  · intro e a n
    have t := turn_injective e
    exact ⟨fun b => (product_order p q h).mp t.le _ b n,
      fun b => (product_order q p m).mp t.ge _ b n⟩
  intro t
  exact congrArg turn (le_antisymm ((product_order p q h).mpr fun a b n => (t a n).mp b)
    ((product_order q p m).mpr fun a b n => (t a n).mpr b))

#print axioms selection_law
#print axioms selection_faithful

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
