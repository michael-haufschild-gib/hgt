import GaloisForLFunctions.HTGeometry.Distinctions.DistanceByMotion

/-!
# Extending local erasure and local restriction

Passing to completed statements commutes with erasing one
region, restricting a loss, and retaining a new distinction.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

variable {B : Type*} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

theorem lifted_fixed : (lift u).Keeps (principal x) ↔ u.Keeps x := by
  rw [Keeps,restricts u _,principal_inj]
  rfl

theorem lift_forget (r : B) : lift (forget r) = forget (principal r) := by
  symm
  apply restricts_iff.mp
  intro x
  change flatten (principal r) (principal x) = principal (flatten r x)
  rw [flatten,flatten,Profiles.Cuts.disjoint]
  split
  · rfl
  exact (prime_sup _ _).symm

theorem lift_restrict (u : Loss B) (r : B) :
    lift (u.restrict r) = (lift u).restrict (principal r) := by
  symm
  apply restricts_iff.mp
  intro x
  change cut (lift u) (principal r) (principal x) = principal (cut u r x)
  rw [cut,cut,← prime_inf,restricts u _,prime_sup,prime_inf]

theorem lift_combination (h : u.Apart v) :
    lift h.combine = (lifted_agreement.mpr h).combine := by
  symm
  apply restricts_iff.mp
  intro x
  change (lift u).may ((lift v).may _) = principal (u.may (v.may x))
  rw [restricts v _,restricts u _]

theorem lift_retain (u : Loss B) (r : B) :
    lift (u.retain r) = (lift u).retain (principal r) := by
  symm
  apply restricts_iff.mp
  intro x
  change ((lift u).restrict (principal r)).may
    (((lift u).restrict (principal r)ᶜ).may (principal x)) =
    principal ((u.restrict r).may ((u.restrict rᶜ).may x))
  rw [← principal_not,← lift_restrict,← lift_restrict,restricts _ _,restricts _ _]

theorem original_neg (k : Realized Pᶜ) : Realized P := by
  simpa only [compl_compl] using k.neg

theorem original_sup (k : Realized P) (l : Realized Q) : Realized (P ⊔ Q) := by
  obtain ⟨x,rfl⟩ := k
  obtain ⟨y,rfl⟩ := l
  exact ⟨_,(prime_sup x y).symm⟩

theorem original_inf (k : Realized P) (l : Realized Q) : Realized (P ⊓ Q) := by
  obtain ⟨x,rfl⟩ := k
  obtain ⟨y,rfl⟩ := l
  exact ⟨_,(prime_inf x y).symm⟩

#print axioms lifted_fixed
#print axioms lift_forget
#print axioms lift_restrict
#print axioms lift_combination
#print axioms lift_retain
#print axioms original_sup
#print axioms original_inf

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
