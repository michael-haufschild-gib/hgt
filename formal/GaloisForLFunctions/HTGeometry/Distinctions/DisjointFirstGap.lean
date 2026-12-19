import GaloisForLFunctions.HTGeometry.Distinctions.RegularityOfTheFirstGap

/-!
# A smallest failure can be taken disjoint

Remove the supremum of earlier terms at each point of
an initial well order. The remainders have exactly the same
upper bounds, including when some remainders vanish.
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

theorem disjointize (k : SmallJoins B #I) (p : I → B) :
    ∃ q : I → B, (Pairwise fun i j => Disjoint (q i) (q j)) ∧
      (∀ i, q i ≤ p i) ∧
      upperBounds (Set.range q) = upperBounds (Set.range p) := by
  obtain ⟨_,_,w⟩ := exists_ord_eq_type_lt I
  have t (i : I) : ∃ s, IsLUB (p '' Set.Iio i) s :=
    k _ ((mk_image_le (f := p) (s := Set.Iio i)).trans_lt (mk_Iio_lt i w))
  choose f g using t
  let q (i : I) := p i ⊓ (f i)ᶜ
  have l (i) : q i ≤ p i := inf_le_left
  have m {i j} (e : i < j) : Disjoint (q i) (q j) :=
    Disjoint.mono ((l i).trans ((g j).1 (Set.mem_image_of_mem p (Set.mem_Iio.mpr e))))
      inf_le_right disjoint_compl_right
  refine ⟨q,fun _ _ n => (lt_or_gt_of_ne n).elim m (fun e => (m e).symm),l,?_⟩
  apply Set.Subset.antisymm
  · intro z b
    rintro _ ⟨i,rfl⟩
    have wf : WellFounded (fun i j : I => i < j) := wellFounded_lt
    refine wf.induction (C := fun i => p i ≤ z) i ?_
    intro j ih
    have e : f j ≤ z := by
      apply (g j).2
      rintro _ ⟨l,y,rfl⟩
      exact ih l (Set.mem_Iio.mp y)
    exact cases_le (inf_le_right.trans e) (b (Set.mem_range_self j))
  intro z b
  rintro _ ⟨i,rfl⟩
  exact (l _).trans (b (Set.mem_range_self _))

theorem FirstGap.disjoint (h : FirstGap B κ) :
    ∃ (I : Type v) (p : I → B), #I = κ ∧ (Pairwise fun i j => Disjoint (p i) (p j)) ∧
      ¬ Realized (⨆ i, principal (p i)) := by
  obtain ⟨I,p,rfl,n⟩ := h.family
  obtain ⟨q,b,_,c⟩ := disjointize h.1 p
  refine ⟨I,q,rfl,b,fun t => n ?_⟩
  rw [join_original] at t ⊢
  unfold IsLUB at t
  rwa [c] at t

#print axioms disjointize
#print axioms FirstGap.disjoint

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
