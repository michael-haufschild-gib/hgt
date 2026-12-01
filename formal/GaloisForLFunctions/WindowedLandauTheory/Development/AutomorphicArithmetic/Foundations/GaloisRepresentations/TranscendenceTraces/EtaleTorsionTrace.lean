import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceResolution
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceCohomology
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.AdicEtaleCohomology

/-! A finite weighted correspondence induces a torsion étale trace
by lifting its section map to the chosen Tate resolutions. -/

noncomputable section

open CategoryTheory AlgebraicGeometry CochainComplex GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

variable {Z S : Scheme.{0}} {p : Z ⟶ S} [IsFinite p] {w : Wt Z}
    {q : ℕ} [NeZero q] {i : ℤ}

def tateTraceFamily (hw : IsWt p w) (hq : IsUnit (q : Γ(S, ⊤))) :
    Fam p (res (ZMod q) (tw q i)) (res (ZMod q) (tw q i)) :=
  (exists_resolutionFamily (tateSectionTrace hw hq)).choose

theorem tateTraceFamily_aug (hw : IsWt p w) (hq : IsUnit (q : Γ(S, ⊤)))
    (A : Sq p) (a : Sec (tw q i) A.V) :
    ((tateTraceFamily (i := i) hw hq).deg 0).app A (Sec.map (resι _ (tw q i)) a) =
      Sec.map (resι _ (tw q i)) ((tateSectionTrace hw hq).app A a) :=
  (exists_resolutionFamily (tateSectionTrace hw hq)).choose_spec A a

def tateTrace (hw : IsWt p w) (hq : IsUnit (q : Γ(S, ⊤))) (n i : ℤ) :
    Ht q (sch.obj Z) n i →ₗ[ZMod q] Ht q (sch.obj S) n i where
  toFun := (tateTraceFamily (i := i) hw hq).op n
  map_add' := map_add _
  map_smul' r x := by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective r
    simp only [RingHom.id_apply, Int.cast_smul_eq_zsmul, map_zsmul]

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.tateTrace
