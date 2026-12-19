import GaloisForLFunctions.HTGeometry.Distinctions.OneCompleteSide
import GaloisForLFunctions.HTGeometry.Distinctions.OmittedCardinals

/-!
# A disjoint packing costs one atom per piece

In an atomic logic the two size tests coincide. The
atoms of a small region can themselves be packed. Each
piece of any packing contains a distinct atom.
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

open Elementary Atoms

variable {D E : Set (Point B)}

theorem atom_packing (x : B) :
    Packing (fun i : points x => i.val.val) x :=
  ⟨fun i => ⟨i.val.property.1,i.property⟩,fun i j n =>
    i.val.property.disjoint_of_ne j.val.property
      (fun e => n (Subtype.ext (Subtype.ext e)))⟩

theorem side_by_atoms [IsAtomic B] : SmallSide κ x ↔ #(points x) < κ := by
  refine ⟨fun h => h _ _ (atom_packing x),fun t I p k => ?_⟩
  choose q a l using fun i => find_atom (k.1 i).1
  let e (i) : points x := ⟨⟨q i,a i⟩,(l i).trans (k.1 i).2⟩
  have b : Function.Injective e := by
    intro i j h
    have m : q i = q j := congrArg (fun z : points x => z.val.val) h
    exact by_contra fun n => (a i).1 (le_bot_iff.mp
      ((le_inf (l i) (m.symm ▸ l j)).trans (k.2 n).eq_bot.le))
  exact (mk_le_of_injective b).trans_lt t

theorem SmallJoins.atoms (k : SmallJoins B κ) (m : #D < κ) : Represented D := by
  obtain ⟨x,a⟩ := k _ ((mk_image_eq (s := D) Subtype.val_injective).trans_lt m)
  refine ⟨x,Set.ext fun i => ⟨?_,fun l => a.1 (Set.mem_image_of_mem _ l)⟩⟩
  intro l
  by_contra n
  have z : x ≤ i.valᶜ := by
    apply a.2
    rintro _ ⟨j,t,rfl⟩
    exact (atom_test j.property i.val).resolve_left fun u =>
      n ((Subtype.ext ((i.property.le_iff_eq j.property.1).mp u) : j = i) ▸ t)
  exact i.property.1 (le_bot_iff.mp
    ((le_inf le_rfl ((Atoms.contains.mp l).trans z)).trans inf_compl_eq_bot.le))

theorem one_side_atoms [IsAtomic B] :
    OneSide B κ ↔ ∀ x : B, Sizes.Allowed κ (points x) := by
  unfold OneSide Sizes.Allowed
  simp only [side_by_atoms,Atoms.neg]

theorem atomic_size_test [IsAtomic B] (k : SmallJoins B κ) :
    OneSide B κ ↔ Threshold B κ := by
  rw [one_side_atoms]
  refine ⟨fun h D => ⟨?_,?_⟩,fun h x => (h _).mp (represented x)⟩
  · rintro ⟨x,rfl⟩
    exact h x
  rintro (t|t)
  · exact k.atoms t
  have a := (k.atoms t).negate
  rwa [compl_compl] at a

#print axioms atom_packing
#print axioms side_by_atoms
#print axioms SmallJoins.atoms
#print axioms one_side_atoms
#print axioms atomic_size_test

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
