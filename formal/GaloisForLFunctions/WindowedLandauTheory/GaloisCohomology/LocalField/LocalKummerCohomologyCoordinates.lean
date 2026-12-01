import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.AbsoluteLocalBrauerInvariant
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.KummerTorsionCohomology
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RationalCircleTorsionCoordinates

/-! Kummer cohomology in degree two has cyclic coordinates obtained by restricting the Brauer invariant to torsion. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GroundTheory.LocalField

variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
  (n : ℕ) [NeZero n]

noncomputable def brauerTorsionInvEquiv :
    galoisBrauerGroupTorsion (K := K) (L := Ω) n ≃+ QZ.torsionAt n where
  toFun x := ⟨brauerInvEquiv K Ω x.1, by
    change n • brauerInvEquiv K Ω x.1 = 0
    rw [← map_nsmul, show n • x.1 = 0 from x.2, map_zero]⟩
  invFun y := ⟨(brauerInvEquiv K Ω).symm y.1, by
    change n • (brauerInvEquiv K Ω).symm y.1 = 0
    rw [← map_nsmul, show n • y.1 = 0 from y.2, map_zero]⟩
  left_inv x := Subtype.ext (AddEquiv.symm_apply_apply (brauerInvEquiv K Ω) x.1)
  right_inv y := Subtype.ext (AddEquiv.apply_symm_apply (brauerInvEquiv K Ω) y.1)
  map_add' x y := Subtype.ext (map_add (brauerInvEquiv K Ω) x.1 y.1)

noncomputable def localKummerH2AddEquiv (hn : (n : K) ≠ 0) :
    cohomology (galRootsOfUnity.{0} K Ω n) 2 ≃+ ZMod n :=
  (kummerH2Equiv hn).trans ((brauerTorsionInvEquiv K Ω n).trans
    (QZ.zmodTorsionEquiv (Nat.pos_of_ne_zero (NeZero.ne n))).symm)

theorem zmodToQZ_localKummerH2AddEquiv (hn : (n : K) ≠ 0)
    (x : cohomology (galRootsOfUnity.{0} K Ω n) 2) :
    QZ.zmodToQZ n (localKummerH2AddEquiv K Ω n hn x) =
      brauerInv K Ω ((cohomologyMap (rootsOfUnityToUnits K Ω n) 2).hom x) := by
  change (((QZ.zmodTorsionEquiv (Nat.pos_of_ne_zero (NeZero.ne n)))
    ((QZ.zmodTorsionEquiv (Nat.pos_of_ne_zero (NeZero.ne n))).symm
      (brauerTorsionInvEquiv K Ω n ((kummerH2Equiv hn) x)))) : QZ) = _
  rw [AddEquiv.apply_symm_apply]
  rfl

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.localKummerH2AddEquiv
