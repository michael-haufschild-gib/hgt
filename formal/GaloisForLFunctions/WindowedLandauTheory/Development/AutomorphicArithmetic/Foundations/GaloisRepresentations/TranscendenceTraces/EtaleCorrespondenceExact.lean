import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceLift

/-! Sheafification of the finite correspondence functor is exact.
Lift locally to a sum of sections, make its image vanish locally,
then lift each of the finitely many summands. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

variable {R : Type} [CommRing R] {Z S : Scheme.{0}} (p : Z ⟶ S)

private theorem restriction_map_comm {G J : Shv R} (f : G ⟶ J) {V W : Scheme.{0}}
    (k : W ⟶ V) (x : DS p G V) :
    DS.res p J k (DS.map p f V x) = DS.map p f W (DS.res p G k x) :=
  (congrArg (fun a => a.hom x) (((phiPF p R).map f).naturality k.op)).symm

theorem correspondence_map_exact [IsFinite p] (T : ShortComplex (Shv R)) (hT : T.Exact) :
    (T.map (phi p R)).Exact := by
  rw [exact_iff_locally_lifts]
  intro U b hb
  change Sec ((phi p R).obj T.X₂) U at b
  change Sec.map ((phi p R).map T.g) b = 0 at hb
  apply (toSheafify_locally_lifts (phiP p T.X₂) U b).bind
  rintro V g ⟨x₀, hx₀⟩
  have hx : phiSec p T.X₂ V x₀ = Sec.res g b := hx₀
  have hz : phiSec p T.X₃ V (DS.map p T.g V x₀) = 0 := by
    rw [← phiSec_map, hx, Sec.map_res, hb, Sec.res_zero]
  apply (toSheafify_locally_zero (phiP p T.X₃) V (DS.map p T.g V x₀) hz).bind
  intro W k hk
  have hk' : DS.map p T.g W (DS.res p T.X₂ k x₀) = 0 :=
    (restriction_map_comm p T.g k x₀).symm.trans hk
  apply (locally_lifts_directSum T hT W (DS.res p T.X₂ k x₀) hk').imp
  rintro W' k' ⟨a, ha⟩
  refine ⟨phiSec p T.X₁ W' a, ?_⟩
  change Sec.map ((phi p R).map T.f) (phiSec p T.X₁ W' a) = Sec.res (k' ≫ k ≫ g) b
  rw [phiSec_map, ha, ← phiSec_res, ← phiSec_res, hx, ← Sec.res_comp, ← Sec.res_comp, Category.assoc]

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.correspondence_map_exact
