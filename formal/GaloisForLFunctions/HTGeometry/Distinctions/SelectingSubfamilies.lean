import GaloisForLFunctions.HTGeometry.Distinctions.InfiniteReversal

/-!
# Recovering which components acted

Inside a compatible family, ordering products detects
inclusion of the selected nonidentity components. Splitting
a family gives a factorization of the corresponding reversal.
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

theorem whole_union (p : Hull S u.may) (q : Hull T v.may) (h : u.Apart v) :
    Hull (S ∪ T) h.combine.may := by
  rw [product_doubt]
  intro x y
  rw [h.full,sup_le_iff,product_doubt.mp p,product_doubt.mp q]
  exact ⟨fun t _ m => m.elim (fun a => t.1 _ a) (fun b => t.2 _ b),
    fun t => ⟨fun _ a => t _ (.inl a),fun _ b => t _ (.inr b)⟩⟩

theorem across_union (p : Hull S u.may) (q : Hull T v.may)
    (h : (S ∪ T).Pairwise Apart) (d : Disjoint S T) : u.Apart v :=
  (product_apart p q).mpr fun _ m _ n =>
    h (.inl m) (.inr n) fun e => Set.disjoint_left.mp d (e ▸ m) n

theorem disjoint_union (p : Hull S u.may) (q : Hull T v.may) (r : Hull (S ∪ T) w.may)
    (h : (S ∪ T).Pairwise Apart) (d : Disjoint S T) :
    w.Factor u ∧ w.turn = u.turn ∘ v.turn := by
  have l := across_union p q h d
  have e := unique_product (whole_union p q l) r
  exact ⟨⟨v,l,e⟩,by rw [← e,l.composition]⟩

theorem product_order (p : Hull S u.may) (q : Hull T v.may) (h : (S ∪ T).Pairwise Apart) :
    u ≤ v ↔ ∀ a ∈ S, a ≠ ⊥ → a ∈ T := by
  constructor
  · intro l a m b
    by_contra t
    have e : a ≤ v := ((product_is_join p).1 m).trans l
    have k : a.Apart v := by
      intro x y
      rw [← le_compl_iff_disjoint_left,product_doubt.mp q]
      exact fun z g => (h (.inl m) (.inr g) (fun r => t (r ▸ g)) x y).le_compl_left
    exact b (self_apart.mp (k.symm.down e))
  intro l
  apply (product_is_join p).2
  intro a m
  by_cases n : a = ⊥
  · rw [n]; exact bot_le
  exact (product_is_join q).1 (l _ m n)

theorem part_exists (k : Products B) (h : S.Pairwise Apart)
    (p : Hull S u.may) (l : T ⊆ S) :
    ∃ v : Loss B, Hull T v.may ∧ u.Factor v := by
  obtain ⟨v,q,_⟩ := k T (fun _ a _ b => h (l a) (l b))
  obtain ⟨w,r,_⟩ := k (S \ T) (fun _ a _ b => h a.1 b.1)
  have t : T ∪ (S \ T) = S := (Set.union_comm _ _).trans (Set.sdiff_union_of_subset l)
  have d : Disjoint T (S \ T) := Set.disjoint_left.mpr fun _ m n => n.2 m
  exact ⟨v,q,(disjoint_union q r (t.symm ▸ p) (t.symm ▸ h) d).1⟩

#print axioms whole_union
#print axioms across_union
#print axioms disjoint_union
#print axioms product_order
#print axioms part_exists

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
