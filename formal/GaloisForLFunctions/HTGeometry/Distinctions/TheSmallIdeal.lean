import GaloisForLFunctions.HTGeometry.Distinctions.OneCompleteSide

/-!
# The ideal of small regions

A packing can meet a small region in fewer than the
threshold many places. Two small regions therefore have
a small union. In a completion, regularity gives this for
every smaller family.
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

open Cardinal

variable {κ μ : Cardinal.{v}}

def hits (p : I → B) (x : B) := {i | ¬ Disjoint (p i) x}

theorem SmallSide.hits_lt (k : SmallSide κ x)
    (h : Pairwise fun i j => Disjoint (p i) (p j)) : #(hits p x) < κ := by
  let f (i : hits p x) := p i.val ⊓ x
  exact k _ f ⟨fun i => ⟨mt disjoint_iff.mpr i.property,inf_le_right⟩,fun _ _ n =>
    Disjoint.mono inf_le_left inf_le_left (h (fun e => n (Subtype.ext e)))⟩

theorem small_bottom (t : ℵ₀ ≤ κ) : SmallSide κ (⊥ : B) := by
  intro I p m
  haveI : IsEmpty I := ⟨fun i => (m.1 i).1 (bot_unique (m.1 i).2)⟩
  rw [mk_eq_zero]
  exact aleph0_pos.trans_le t

theorem small_atom (t : ℵ₀ ≤ κ) (l : IsAtom x) : SmallSide κ x := by
  intro I p m
  have b (i) : p i = x := (l.le_iff_eq (m.1 i).1).mp (m.1 i).2
  haveI : Subsingleton I :=
    ⟨fun i j => by_contra fun n => (m.1 i).1 ((m.2 n).eq_bot_of_le ((b i).trans (b j).symm).le)⟩
  exact (lt_aleph0_iff_finite.mpr inferInstance).trans_le t

theorem SmallSide.add (l : SmallSide κ x) (r : SmallSide κ y) (t : ℵ₀ ≤ κ) :
    SmallSide κ (x ⊔ y) := by
  intro I p m
  have e : hits p x ∪ hits p y = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    by_cases h : Disjoint (p i) x
    · exact .inr (fun k => (m.1 i).1 ((h.sup_right k).eq_bot_of_le (m.1 i).2))
    exact .inl h
  have h := (mk_union_le _ _).trans_lt (add_lt_of_lt t (l.hits_lt m.2) (r.hits_lt m.2))
  rwa [e,mk_univ] at h

theorem small_sum {C : Type v} [CompleteBooleanAlgebra C] {f : I → C}
    (b : κ.IsRegular) (l : #I < κ) (k : ∀ i, SmallSide κ (f i)) :
    SmallSide κ (⨆ i, f i) := by
  intro J p m
  have e : (⋃ i, hits p (f i)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro j
    apply Set.mem_iUnion.mpr
    by_contra n
    have t : Disjoint (p j) (⨆ i, f i) :=
      disjoint_iSup_iff.mpr fun i => by_contra fun h => n ⟨i,h⟩
    exact (m.1 j).1 (t.eq_bot_of_le (m.1 j).2)
  have t := (card_iUnion_lt_iff_forall_of_isRegular b l).mpr fun i => (k i).hits_lt m.2
  rwa [e,mk_univ] at t

#print axioms SmallSide.hits_lt
#print axioms small_bottom
#print axioms small_atom
#print axioms SmallSide.add
#print axioms small_sum

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
