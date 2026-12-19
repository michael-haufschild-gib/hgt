import GaloisForLFunctions.HTGeometry.Distinctions.DistanceByOriginalReports

/-!
# The uniform distance between reversals

A pair of observations differs on exactly the union of
the differences between their associated reversals. This
formula needs only original statements as probes.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

variable {B : Type*} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

open scoped symmDiff

theorem uncertainty :
    excess (lift u) (lift v) ≤ R ↔
    ∀ x, principal (u.doubt x) ≤ principal (v.doubt x) ⊔ R := by
  rw [old_excess]
  constructor
  · intro h x
    have d := inf_le_inf (h x) (h xᶜ)
    rwa [← sup_inf_right,← prime_inf,← prime_inf] at d
  intro k x
  rw [range,prime_sup,v.range x,prime_sup,sup_assoc]
  exact sup_le_sup le_rfl (k x)

theorem motion :
    distance (lift u) (lift v) ≤ R ↔
    ∀ x, principal (u.turn x ∆ v.turn x) ≤ R := by
  rw [distance,sup_le_iff,uncertainty,uncertainty,← forall_and]
  refine forall_congr' fun x => ?_
  rw [difference_between]
  have e (p q : B) : principal (p ∆ q) = principal p ∆ principal q := by
    rw [symmDiff_eq_sup_sdiff_inf,sdiff_eq,prime_inf,prime_sup,principal_not,
      prime_inf,symmDiff_eq_sup_sdiff_inf,sdiff_eq]
  rw [e,symmDiff_le_iff]

theorem uniform (u v : Loss B) :
    distance (lift u) (lift v) = ⨆ x, principal (u.turn x ∆ v.turn x) :=
  le_antisymm (motion.mpr (fun x => le_iSup (fun z => principal (u.turn z ∆ v.turn z)) x)) (iSup_le (motion.mp le_rfl))

theorem from_origin (u : Loss B) : distance (lift u) ⊥ = extent u := by
  rw [← lift_exact,uniform,extent]
  exact iSup_congr fun x => by
    rw [(stationary.mpr (show (⊥ : Loss B).Keeps x from rfl)),turn_difference]

theorem supported (u : Loss B) : (lift u).support = extent u := by
  rw [← support,from_origin]

theorem lifted_agreement : Apart (lift u) (lift v) ↔ Apart u v := by
  rw [support_disjoint,supported,supported,orthogonal]

#print axioms uncertainty
#print axioms motion
#print axioms uniform
#print axioms from_origin
#print axioms supported
#print axioms lifted_agreement

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
