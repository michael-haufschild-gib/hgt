import GaloisForLFunctions.HTGeometry.Distinctions.DisjointFirstGap

/-!
# Counting disjoint regions on either side of a cut

A side is small when no packing there reaches the threshold.
A failed join of disjoint parts cannot be split across two
large sides if crossing holds.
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

def SmallSide (κ : Cardinal.{v}) (x : B) :=
  ∀ (I : Type v) (p : I → B), Packing p x → #I < κ

def OneSide (B : Type v) [BooleanAlgebra B] (κ : Cardinal.{v}) :=
  ∀ x : B, SmallSide κ x ∨ SmallSide κ xᶜ

theorem SmallSide.down (k : SmallSide κ x) (m : y ≤ x) : SmallSide κ y :=
  fun _ _ t => k _ _ ⟨fun i => ⟨(t.1 i).1,(t.1 i).2.trans m⟩,t.2⟩

theorem room (k : ¬ SmallSide κ x) (l : #I ≤ κ) : ∃ p : I → B, Packing p x := by
  unfold SmallSide at k
  push Not at k
  obtain ⟨J,q,h,y⟩ := k
  obtain ⟨e⟩ := (le_def _ _).mp (l.trans y)
  exact ⟨q ∘ e,fun i => h.1 (e i),fun _ _ n => h.2 (fun t => n (e.injective t))⟩

theorem Crossing.pieces (h : Crossing B) (l : #I ≤ κ) (t : ¬ SmallSide κ x)
    (k : Pairwise fun i j => Disjoint (p i) (p j)) :
    Realized ((⨆ i, principal (p i)) ⊓ principal xᶜ) := by
  obtain ⟨q,b⟩ := room t l
  have u := h.partial (p := q) (q := fun i => p i ⊓ xᶜ)
    b.2 (fun _ _ n => Disjoint.mono inf_le_left inf_le_left (k n))
    (fun i => (b.1 i).2) (fun _ => inf_le_right) (fun i e => ((b.1 i).1 e).elim)
  rw [iSup_inf_eq]
  simpa only [prime_inf] using u

theorem Crossing.one_side (k : Crossing B) (g : FirstGap B κ) : OneSide B κ := by
  obtain ⟨I,p,t,l,n⟩ := g.disjoint
  intro x
  by_contra! b
  have u := k.pieces t.le b.1 l
  have v := k.pieces t.le b.2 l
  rw [compl_compl] at v
  rw [principal_not] at u
  have w := original_sup v u
  rw [sup_inf_inf_compl] at w
  exact n w

theorem OneSide.crossing (h : OneSide B κ) (m : SmallJoins B κ) : Crossing B := by
  intro I p q x l r
  rcases h x with u|v
  · exact m.indexed (u _ _ l) _
  exact m.indexed (v _ _ r) _

theorem size_test (g : FirstGap B κ) : Helly B ↔ OneSide B κ :=
  ⟨fun h => (crossing.mp h.original).one_side g,
    fun k => (k.crossing g.1).solutions.helly⟩

theorem classification :
    Helly B ↔ CompleteInside (⊤ : B) ∨
      ∃ κ, FirstGap B κ ∧ κ.IsRegular ∧ OneSide B κ := by
  constructor
  · intro h
    by_cases c : CompleteInside (⊤ : B)
    · exact .inl c
    obtain ⟨κ,g⟩ := first_gap.mp c
    exact .inr ⟨κ,g,g.regular,(size_test g).mp h⟩
  rintro (h|⟨κ,g,-,m⟩)
  · exact (show Crossing B from fun _ _ _ _ _ _ => h _ (fun _ _ => le_top)).solutions.helly
  exact (size_test g).mpr m

#print axioms SmallSide.down
#print axioms room
#print axioms Crossing.pieces
#print axioms Crossing.one_side
#print axioms OneSide.crossing
#print axioms size_test
#print axioms classification

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
