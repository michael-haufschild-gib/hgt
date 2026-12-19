import GaloisForLFunctions.HTGeometry.Distinctions.TrueRadius

/-!
# The distance seen on the original algebra

Old questions are dense enough to compute distances between
arbitrary completed losses. For losses on the original algebra
all the directed differences can be computed before completion.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

variable {B : Type*} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

theorem old_inputs :
    excess a b ≤ R ↔ ∀ x : B, a.may (principal x) ≤ b.may (principal x) ⊔ R := by
  refine ⟨fun h x => directed.mp h _,fun k => directed.mpr fun P => ?_⟩
  apply (a.adjoint _ _).mpr
  apply from_below.mpr
  intro x h
  exact (a.adjoint _ _).mp ((k x).trans (sup_le_sup (b.mono h) le_rfl))

theorem old_excess :
    excess (lift u) (lift v) ≤ R ↔
      ∀ x, principal (u.may x) ≤ principal (v.may x) ⊔ R := by
  rw [old_inputs]
  exact forall_congr' fun _ => by rw [restricts u _,restricts v _]

theorem old_agree : distance (lift u) (lift v) ≤ R ↔
    ∀ x, principal (u.may x) ⊓ Rᶜ = principal (v.may x) ⊓ Rᶜ := by
  constructor
  · intro h x
    simpa only [restricts u _,restricts v _] using agree.mp h (principal x)
  intro k
  apply sup_le
  · apply old_excess.mpr
    intro x
    rw [sup_comm,with_alternative,k x]
    exact inf_le_left
  apply old_excess.mpr
  intro x
  rw [sup_comm,with_alternative,← k x]
  exact inf_le_left

theorem old_differences :
    excess (lift u) (lift v) = ⨆ x, principal (extra u v x) := by
  have e (R : DedekindCut B) :
      excess (lift u) (lift v) ≤ R ↔ (⨆ x, principal (extra u v x)) ≤ R := by
    rw [old_excess,iSup_le_iff]
    exact forall_congr' fun x => by rw [with_alternative,extra,prime_inf,principal_not]
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

theorem old_nested : Nested (lift u) (lift v) ↔ Nested u v := by
  rw [one_direction,old_differences,old_differences,iSup_disjoint_iff,nesting]
  exact forall_congr' fun _ => by
    rw [disjoint_iSup_iff]
    exact forall_congr' fun _ => Profiles.Cuts.disjoint

theorem principle :
    distance (lift u) (lift v) ≤ principal r ↔
      ∀ x, u.may x ⊓ rᶜ = v.may x ⊓ rᶜ := by
  rw [old_agree]
  exact forall_congr' fun _ => by
    rw [← principal_not,← prime_inf,← prime_inf,principal_inj]

theorem lift_exact (B : Type*) [BooleanAlgebra B] :
    lift (⊥ : Loss B) = ⊥ :=
  (restricts_iff.mp (show Restricts (⊥ : Loss (DedekindCut B)) ⊥ from fun _ => rfl)).symm

#print axioms old_inputs
#print axioms old_excess
#print axioms old_agree
#print axioms old_differences
#print axioms old_nested
#print axioms principle
#print axioms lift_exact

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
