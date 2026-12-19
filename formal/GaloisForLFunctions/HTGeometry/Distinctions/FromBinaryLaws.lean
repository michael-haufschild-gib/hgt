import GaloisForLFunctions.HTGeometry.Distinctions.BinaryObstructions
import GaloisForLFunctions.HTGeometry.Distinctions.FourCompositions

/-!
# The combinatorial split is an actual binary operation

The ordered graph test agrees with recursive factorization of
the law. Each binary node gives a quotient onto two labels,
with a unique factorization by natural operations. The actual
four binary laws are the only operations needed at the nodes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

namespace BinaryFactors

variable {I : Type u} {T : Good I} {A B C D E W X Y Z P Q : Set I}
  {i j k l : I} {H G K : Set (Set I)}
variable {e r : Prop} {a b c d : I}

theorem Split.cut (s : Split T P A B e) (h : Block T P) : Cut T P A B := by
  have k (i j x y : I) (a : i ∈ A) (b : j ∈ B) (p : x ∈ A) (q : y ∈ B) :
      view T i j = view T x y :=
    (view_iff _ _ _ _ _ _).mpr ⟨iff_of_true (s.before _ a _ b) (s.before _ p _ q),
      (s.same _ a _ b).trans (Iff.symm (s.same _ p _ q))⟩
  refine ⟨⟨s.left,?_⟩,⟨s.right,?_⟩,s.disjoint,s.union⟩
  · intro i a j b x n
    by_cases m : x ∈ P
    · have r := (s.cover m).resolve_left n
      exact k i x j x a r b r
    exact h _ (s.lt.1.1 a) _ (s.lt.1.1 b) _ m
  intro i a j b x n
  by_cases m : x ∈ P
  · have r := (s.cover m).resolve_right n
    exact view_rev (precedes_ne (s.before _ r _ a)) (precedes_ne (s.before _ r _ b))
      (k x i x j r a r b)
  exact h _ (s.lt.2.1 a) _ (s.lt.2.1 b) _ m

theorem ordered_cut (t : Cut T P A B) {i j} (x : i ∈ A) (y : j ∈ B) (k : precedes T i j) :
    Split T P A B (Edge T i j) :=
  ⟨t.left.1,t.right.1,t.disjoint,t.union,fun _ p _ q =>
    ((view_iff _ _ _ _ _ _).mp (t.left.2.rectangle t.right.2 t.disjoint x y p q)).1.mp k,
    fun _ p _ q => t.edge p q x y⟩

inductive Cascade (T : Good I) : Set I → Prop
  | endpt {A : Set I} : A.Subsingleton → Cascade T A
  | fork {A B P : Set I} : Cut T P A B → Cascade T A → Cascade T B → Cascade T P

theorem Cascade.binary (t : Cascade T A) : BinaryMade T A := by
  induction t with
  | endpt e => exact .atom e
  | fork t _ _ a b =>
    obtain ⟨i,x⟩ := t.left.1
    obtain ⟨j,y⟩ := t.right.1
    have n : i ≠ j := fun k => Set.disjoint_left.mp t.disjoint x (k.symm ▸ y)
    rcases precedes_total ((all_inputs T).2 i) n with k|k
    · exact .join (ordered_cut t x y k) a b
    exact .join (ordered_cut t.swap y x k) b a

theorem BinaryMade.cascade (t : BinaryMade T A) (h : Block T A) : Cascade T A := by
  induction t with
  | atom u => exact .endpt u
  | join t _ _ a b =>
    have c := t.cut h
    exact .fork c (a c.left.2) (b c.right.2)

def divide (P A : Set I) (x : P) : Two.{u} := if x.val ∈ A then L else R

theorem onto_divide (t : Cut T P A B) : Function.Surjective (divide P A) := by
  obtain ⟨a,x⟩ := t.left.1
  obtain ⟨b,y⟩ := t.right.1
  intro i
  rcases two_options i with rfl|rfl
  · exact ⟨⟨a,t.le x⟩,if_pos x⟩
  exact ⟨⟨b,t.swap.le y⟩,if_neg (Set.disjoint_right.mp t.disjoint y)⟩

abbrev inside (T : Good I) (P : Set I) : Good P := induced Subtype.val_injective T

theorem exact_fork (t : Cut T P A B) :
    ∃! z : Good Two.{u} × Local (divide P A), substitute z.1 z.2 = inside T P := by
  apply (factor_iff (onto_divide t)).mp
  have a (x : P) : divide P A x = L ↔ x.val ∈ A := by
    unfold divide
    split <;> simp_all [different.symm]
  have b (x : P) : divide P A x = R ↔ x.val ∈ B := by
    unfold divide
    split
    · next p => exact iff_of_false different (Set.disjoint_left.mp t.disjoint p)
    next p => exact iff_of_true rfl ((t.cover x.property).resolve_left p)
  intro i x u y v z w
  rw [inside,view_induced,view_induced]
  rcases two_options i with rfl|rfl
  · exact t.left.2 _ ((a x).mp u) _ ((a y).mp v) _ (mt (a z).mpr w)
  exact t.right.2 _ ((b x).mp u) _ ((b y).mp v) _ (mt (b z).mpr w)

theorem arity_four (T : Good I) : Cascade T Set.univ ↔
    ∀ A : Set I, A.ncard ≤ 4 → BinaryMade T A := by
  have l : Cascade T Set.univ ↔ BinaryMade T Set.univ :=
    ⟨Cascade.binary,fun m => m.cascade (Block.whole _)⟩
  rw [l,local_test]
  exact ⟨fun k _ => k _ (Set.subset_univ _),fun k _ _ => k _⟩

#print axioms Split.cut
#print axioms ordered_cut
#print axioms Cascade.binary
#print axioms BinaryMade.cascade
#print axioms onto_divide
#print axioms exact_fork
#print axioms arity_four

end BinaryFactors

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
