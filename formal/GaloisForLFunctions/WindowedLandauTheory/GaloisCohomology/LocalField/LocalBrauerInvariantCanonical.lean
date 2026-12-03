import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.AbsoluteLocalBrauerInvariant
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.AlgebraicLocalValuation

/-! The absolute Brauer invariant uses the canonical valuation on a separable closure. -/

noncomputable section

namespace GroundTheory.ProfCoh

open GroundTheory.LocalField ValuativeRel

variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]

def brauerInvOfIsSepClosure : galoisBrauerGroup K Ksep →+ QZ :=
  letI := algebraicValuativeRel K Ksep
  letI := algebraicTopology K Ksep
  haveI := algebraicTopology_isValuativeTopology K Ksep
  haveI := algebraicValuativeRel_valuativeExtension K Ksep
  brauerInv K Ksep

theorem brauerInvOfIsSepClosure_bijective :
    Function.Bijective (brauerInvOfIsSepClosure K Ksep) :=
  letI := algebraicValuativeRel K Ksep
  letI := algebraicTopology K Ksep
  haveI := algebraicTopology_isValuativeTopology K Ksep
  haveI := algebraicValuativeRel_valuativeExtension K Ksep
  brauerInv_bijective K Ksep

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerInvOfIsSepClosure_bijective
