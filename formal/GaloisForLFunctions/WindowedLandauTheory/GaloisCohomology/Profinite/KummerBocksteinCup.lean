import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCupConnecting
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclicCoefficientPairing
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.RestrictedKummerSequence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CyclicRootsCoefficientEquivalence

/-! Cup products interchange the integral Bockstein and Kummer
connecting maps after passage from roots of unity to units. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory MonoidalCategory TensorProduct

attribute [local instance 2000] Rep.hV2

local instance {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (W : Subgroup Gal(Ω/K)) : IsDiscreteRep (Rep.res W.subtype (galUnits.{0} K Ω)) :=
  IsDiscreteRep.res (continuous_subgroup_subtype W) (galUnits.{0} K Ω)

section Pairings

variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}

theorem nsmul_res_galRootsOfUnity_eq_zero (hn : (n : K) ≠ 0) (W : Subgroup Gal(Ksep/K))
    (d : Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n)) : n • d = 0 :=
  nsmul_eq_zero_of_nonempty_addEquiv (nonempty_addEquiv_galRootsOfUnity (Ω := Ksep) hn) d

omit [IsSepClosure K Ksep] in

theorem bockSeq_kummerSequenceRes_compat₁₂ (W : Subgroup Gal(Ksep/K)) :
    ((bockSeq W n).f ⊗ₘ 𝟙 (kummerSequenceRes (K := K) (Ω := Ksep) n W).X₂) ≫
        intMulPairing W (kummerSequenceRes (K := K) (Ω := Ksep) n W).X₂ =
      (𝟙 (bockSeq W n).X₁ ⊗ₘ (kummerSequenceRes (K := K) (Ω := Ksep) n W).g) ≫
        intMulPairing W (kummerSequenceRes (K := K) (Ω := Ksep) n W).X₃ := by
  refine Rep.Hom.ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m a =>
    obtain ⟨m⟩ := m
    show (intMulPairing W (Rep.res W.subtype (galUnits.{0} K Ksep))).hom
        ((n • 𝟙 (intRepTriv W)).hom (ULift.up m) ⊗ₜ[ULift.{0} ℤ] a) =
      (intMulPairing W (Rep.res W.subtype (galUnits.{0} K Ksep))).hom
        (ULift.up m ⊗ₜ[ULift.{0} ℤ] (kummerSequenceRes (K := K) (Ω := Ksep) n W).g.hom a)
    have hnm : (n • 𝟙 (intRepTriv W)).hom (ULift.up m) = (ULift.up ((n : ℤ) * m) : intRepTriv W) := by
      rw [nsmul_id_hom_apply]
      ext
      simp
    have hg : (kummerSequenceRes (K := K) (Ω := Ksep) n W).g.hom a = n • a :=
      nsmul_id_hom_apply (Rep.res W.subtype (galUnits.{0} K Ksep)) n a
    rw [hnm, hg, intMulPairing_tmul, intMulPairing_tmul, mul_zsmul',
      natCast_zsmul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem bockSeq_kummerSequenceRes_compat₂₃ (hn : (n : K) ≠ 0) (W : Subgroup Gal(Ksep/K)) :
    (𝟙 (bockSeq W n).X₂ ⊗ₘ (kummerSequenceRes (K := K) (Ω := Ksep) n W).f) ≫
        intMulPairing W (kummerSequenceRes (K := K) (Ω := Ksep) n W).X₂ =
      ((bockSeq W n).g ⊗ₘ 𝟙 (kummerSequenceRes (K := K) (Ω := Ksep) n W).X₁) ≫
        (zmodMulPairing n (Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n))
          (nsmul_res_galRootsOfUnity_eq_zero hn W) ≫ (kummerSequenceRes (K := K) (Ω := Ksep) n W).f) := by
  refine Rep.Hom.ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m d =>
    obtain ⟨m⟩ := m
    show (intMulPairing W (Rep.res W.subtype (galUnits.{0} K Ksep))).hom
        (ULift.up m ⊗ₜ[ULift.{0} ℤ] (kummerSequenceRes (K := K) (Ω := Ksep) n W).f.hom d) =
      (kummerSequenceRes (K := K) (Ω := Ksep) n W).f.hom
        ((zmodMulPairing n (Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n))
          (nsmul_res_galRootsOfUnity_eq_zero hn W)).hom
          ((zmodReduction W n).hom (ULift.up m) ⊗ₜ[ULift.{0} ℤ] d))
    rw [zmodReduction_hom_apply, zmodMulPairing_tmul, intMulPairing_tmul,
      zsmul_eq_zsmul_of_intCast_eq (nsmul_res_galRootsOfUnity_eq_zero hn W)
        (ZMod.intCast_zmod_cast (m : ZMod n)) d]
    let f := (kummerSequenceRes (K := K) (Ω := Ksep) n W).f.hom.toLinearMap
    exact (map_zsmul f m d).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end Pairings

section Key

variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}

theorem ne_zero_of_natCast_ne_zero' (hn : (n : K) ≠ 0) : n ≠ 0 := by
  rintro rfl
  exact hn Nat.cast_zero

theorem cohomologyMap_cupPairing_zmodMul_δ (hn : (n : K) ≠ 0) (W : Subgroup Gal(Ksep/K))
    (x : cohomology (zmodRep.{0} W n) 1)
    (y : cohomology (Rep.res W.subtype (galUnits.{0} K Ksep)) 0) :
    (cohomologyMap (kummerSequenceRes (K := K) (Ω := Ksep) n W).f 2).hom
        (cupPairing (zmodMulPairing n (Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n))
          (nsmul_res_galRootsOfUnity_eq_zero hn W)) (show 1 + 1 = 2 from rfl) x
          ((δ (kummerSequenceRes_shortExact n W hn) 0 1 rfl).hom y)) =
      cupPairing (intMulPairing W (Rep.res W.subtype (galUnits.{0} K Ksep))) (show 2 + 0 = 2 from rfl)
        ((δ (bockSeq_shortExact W n (ne_zero_of_natCast_ne_zero' hn)) 1 2 rfl).hom x) y := by
  have h := cupPairing_δ_eq (S := bockSeq W n) (T := kummerSequenceRes (K := K) (Ω := Ksep) n W)
    (p := 1) (p' := 2) (q := 0) (q' := 1) (n := 2)
    (intMulPairing W (Rep.res W.subtype (galUnits.{0} K Ksep)))
    (intMulPairing W (Rep.res W.subtype (galUnits.{0} K Ksep)))
    (zmodMulPairing n (Rep.res W.subtype (galRootsOfUnity.{0} K Ksep n))
      (nsmul_res_galRootsOfUnity_eq_zero hn W) ≫ (kummerSequenceRes (K := K) (Ω := Ksep) n W).f)
    (bockSeq_kummerSequenceRes_compat₁₂ W) (bockSeq_kummerSequenceRes_compat₂₃ hn W)
    (bockSeq_shortExact W n (ne_zero_of_natCast_ne_zero' hn)) (kummerSequenceRes_shortExact n W hn)
    rfl rfl rfl rfl x y
  have h1 : ((-1 : ULift.{0} ℤ) ^ (1 + 1)) = 1 := by norm_num
  rw [h1] at h
  exact (cohomologyMap_cupPairing _ _ _ _ _).trans (h.trans (@one_smul _ _ _
    (cohomology (Rep.res W.subtype (galUnits.{0} K Ksep)) 2).isModule.toMulAction _)).symm

end Key

end GroundTheory.ProfCoh
