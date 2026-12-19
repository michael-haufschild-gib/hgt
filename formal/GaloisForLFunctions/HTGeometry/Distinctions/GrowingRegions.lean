import GaloisForLFunctions.HTGeometry.Distinctions.PrefixConstraints
import Mathlib.Data.Finite.Prod

/-!
# Growing regions in infinite algebras

If the collection of parts of a statement is infinite,
one side of any nontrivial split still has infinitely many
parts. Iteration and complementation yield a strictly
increasing sequence.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Feasible

variable {D E : Set B} {a p q m : B}

namespace Iteration

variable {F : Set B}

theorem finite_join (a : (Set.Iic x).Finite) (b : (Set.Iic y).Finite) :
    (Set.Iic (x ⊔ y)).Finite := by
  letI := a.to_subtype
  letI := b.to_subtype
  let f (z : Set.Iic (x ⊔ y)) : Set.Iic x × Set.Iic y :=
    (⟨z.val ⊓ x,inf_le_right⟩,⟨z.val ⊓ y,inf_le_right⟩)
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  have k (z : Set.Iic (x ⊔ y)) : (f z).1.val ⊔ (f z).2.val = z.val :=
    (inf_sup_left _ _ _).symm.trans (inf_eq_left.mpr z.property)
  exact fun p q h => Subtype.ext (by rw [← k p,h,k])

theorem smaller (g : ¬ (Set.Iic x).Finite) :
    ∃ y, y < x ∧ ¬ (Set.Iic y).Finite := by
  have p : Wide x := by
    refine ⟨fun e => g ((Set.finite_singleton ⊥).subset ?_),fun h =>
      g (((Set.finite_singleton x).insert ⊥).subset ?_)⟩
    · exact fun _ t => bot_unique ((Set.mem_Iic.mp t).trans e.le)
    exact fun _ t => h.le_iff.mp t
  obtain ⟨r,s,a,b,d,e⟩ := Profiles.divisible.mp p
  have i : r < x := lt_of_le_of_ne (le_sup_left.trans e.le)
    (fun k => b (d.symm.eq_bot_of_le (le_sup_right.trans (e.le.trans k.ge))))
  have j : s < x := lt_of_le_of_ne (le_sup_right.trans e.le)
    (fun k => a (d.eq_bot_of_le (le_sup_left.trans (e.le.trans k.ge))))
  by_cases t : (Set.Iic r).Finite
  · exact ⟨s,j,fun l => g (e ▸ finite_join t l)⟩
  exact ⟨r,i,t⟩

theorem increasing (B : Type*) [BooleanAlgebra B] [Infinite B] :
    ∃ f : ℕ → B, StrictMono f := by
  let M := {x : B // ¬ (Set.Iic x).Finite}
  have g : ¬ (Set.Iic (⊤ : B)).Finite := by
    rw [Set.Iic_top,Set.finite_univ_iff]
    exact Infinite.not_finite
  have step (a : M) : ∃ b : M, b.val < a.val := by
    obtain ⟨b,l,t⟩ := smaller a.property
    exact ⟨⟨b,t⟩,l⟩
  let f : ℕ → M := Nat.rec (motive := fun _ => M) ⟨⊤,g⟩
    (fun _ a => Classical.choose (step a))
  exact ⟨fun n => (f n).valᶜ,strictMono_nat_of_lt_succ fun n =>
    compl_lt_compl_iff_lt.mpr (Classical.choose_spec (step (f n)))⟩

#print axioms finite_join
#print axioms smaller
#print axioms increasing

end Iteration

end Feasible

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
