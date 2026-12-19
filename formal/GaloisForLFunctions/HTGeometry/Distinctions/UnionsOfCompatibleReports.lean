import GaloisForLFunctions.HTGeometry.Distinctions.AllGreatestSolutions
import GaloisForLFunctions.HTGeometry.Distinctions.CoherenceToDisjointness

/-!
# All gains of compatible observations

The new parts of a single answer have disjoint witnesses
on the other side of that answer. Crossing therefore supplies
their joint value, pointwise on every input.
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

theorem Crossing.union_gains (k : Crossing B) (h : S.Pairwise Apart) (x : B) :
    ∃ y, IsLUB (Set.range fun i : S => i.val.may x ⊓ xᶜ) y := by
  have d : Pairwise fun i j : S => Disjoint (i.val.doubt x) (j.val.doubt x) :=
    fun i j n => h i.property j.property (fun b => n (Subtype.ext b)) x x
  apply join_original.mp
  refine k.partial (x := x) (p := fun i : S => x ⊓ i.val.doubt x)
    (fun _ _ n => Disjoint.mono inf_le_right inf_le_right (d n))
    (fun i j n => Disjoint.mono (i.val.gain x) (j.val.gain x) (d n))
    (fun _ => inf_le_left) (fun _ => inf_le_right) ?_
  intro i e
  have v := i.val.inside x
  rw [e,i.val.keeps_bot.eq] at v
  exact bot_unique ((i.val.gain x).trans v.ge)

theorem Crossing.hull (k : Crossing B) (h : S.Pairwise Apart) : ∃ F, Hull S F := by
  choose f p using k.union_gains h
  refine ⟨fun x => x ⊔ f x,fun x y => ?_⟩
  rw [sup_le_iff]
  refine ⟨fun m => ⟨m.1,fun u a => ?_⟩,fun m => ⟨m.1,?_⟩⟩
  · have l : u.may x ⊓ xᶜ ≤ f x := (p x).1
      (Set.mem_range_self (f := fun i : S => i.val.may x ⊓ xᶜ) ⟨u,a⟩)
    exact (with_alternative.mpr l).trans (sup_le m.1 m.2)
  apply (p x).2
  rintro _ ⟨i,rfl⟩
  exact inf_le_left.trans (m.2 _ i.property)

theorem Crossing.binary_joins (k : Crossing B) : Joins B := by
  apply (universal B).mpr
  intro S l v
  exact Readings.Incidence.Unions.exists_iff.mpr ⟨disjoint_coherence l v,k.hull l⟩

#print axioms Crossing.union_gains
#print axioms Crossing.hull
#print axioms Crossing.binary_joins

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
