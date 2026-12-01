import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleTorsionTrace
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceResolutionComparison

/-! Reduction of a torsion Tate trace commutes with the weighted
section sums and hence with their induced maps on cohomology. -/

noncomputable section

open CategoryTheory AlgebraicGeometry CochainComplex GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

variable {Q q : ℕ} [NeZero Q] [NeZero q] (h : q ∣ Q) (i : ℤ)

private def reduceSec (U : Scheme.{0}) : Sec (tw Q i) U →+ Sec (tw q i) U :=
  ((twistReduceSheaf h i).hom.app (Opposite.op U)).hom.toAddMonoidHom

private theorem reduceSec_res {V U : Scheme.{0}} (g : V ⟶ U) (a : Sec (tw Q i) U) :
    Sec.res g (reduceSec h i U a) = reduceSec h i V (Sec.res g a) :=
  (Sec.map_res (twistReduceSheaf h i) g a).symm

private theorem redMap_aug (U : Scheme.{0}) (a : Sec (tw Q i) U) :
    (redMap h i).app U 0 (Sec.map (resι _ (tw Q i)) a) =
      Sec.map (resι _ (tw q i)) (reduceSec h i U a) := by
  apply Sec.eq_of_loc
  apply (twSection_locally_generated i a).imp
  intro V g hg
  rw [(redMap h i).nat g 0, ← Sec.map_res, ← Sec.map_res, reduceSec_res]
  rcases hg with hz | ⟨ζ, c, hz⟩
  · simp only [hz, Sec.map, map_zero]
  · rw [hz]
    have hr : reduceSec h i V (twGen i ζ) = twGen i (ζ.powDivisor h) :=
      twistReduceSheaf_generator h i V ζ
    have e := congrArg (c • ·) ((redMap_generator h i V ζ).trans
      (congrArg (Sec.map (resι _ (tw q i))) hr).symm)
    rw [map_nsmul, hr]
    simpa only [Sec.map, resGen, map_nsmul, hr] using e

variable {Z S : Scheme.{0}} {p : Z ⟶ S} [IsFinite p] {w : Wt Z}

private theorem tateSectionTrace_reduce (hw : IsWt p w) (hQ : IsUnit (Q : Γ(S, ⊤)))
    (hq : IsUnit (q : Γ(S, ⊤))) (A : Sq p) (a : Sec (tw Q i) A.V) :
    reduceSec h i A.U ((tateSectionTrace hw hQ).app A a) =
      (tateSectionTrace hw hq).app A (reduceSec h i A.V a) := by
  letI := A.finite
  apply twSection_ext_geometricPoints i
  intro Ω _ _ y
  rw [reduceSec_res, tateSectionTrace_isSum hw hQ A a Ω y, tateSectionTrace_isSum hw hq A _ Ω y]
  have hfin : (fib A.r y).Finite := GlobalTheory.FinEt.finite_geometric_fibre A.r y
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_zsmul]
  exact congrArg (w Ω (z ≫ A.v) • ·) (reduceSec_res h i z a).symm

theorem tateTrace_reduce (hw : IsWt p w) (hQ : IsUnit (Q : Γ(S, ⊤)))
    (n : ℤ) (x : Ht Q (sch.obj Z) n i) :
    red h (sch.obj S) n i (tateTrace hw hQ n i x) =
      tateTrace hw (isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hQ) n i (red h (sch.obj Z) n i x) := by
  let hq : IsUnit (q : Γ(S, ⊤)) := isUnit_of_dvd_unit (Nat.cast_dvd_cast h) hQ
  let φ := ZMod.castHom h (ZMod q)
  obtain ⟨θ, _, hθbij⟩ := restriction_cohomology_equiv φ (tw q i)
  let τ := tateTraceFamily (i := i) hw hQ
  let υ := tateTraceFamily (i := i) hw hq
  let r := redMap h i
  apply (hθbij (sch.obj S) n).injective
  change θ.op.app (sch.obj S) n (r.op.app (sch.obj S) n (τ.op n x)) =
    θ.op.app (sch.obj S) n (υ.op n (r.op.app (sch.obj Z) n x))
  rw [← Fam.op_post, ← Fam.op_pre, ← Fam.op_post, ← Fam.op_post]
  apply correspondence_maps_cohomology_eq
  intro A a
  change θ.app A.U 0 (r.app A.U 0 ((τ.deg 0).app A (Sec.map (resι _ (tw Q i)) a))) =
    θ.app A.U 0 ((υ.deg 0).app A (r.app A.V 0 (Sec.map (resι _ (tw Q i)) a)))
  apply congrArg (θ.app A.U 0)
  rw [tateTraceFamily_aug, redMap_aug, redMap_aug, tateTraceFamily_aug]
  exact congrArg (Sec.map (resι _ (tw q i))) (tateSectionTrace_reduce h i hw hQ hq A a)

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.tateTrace_reduce
