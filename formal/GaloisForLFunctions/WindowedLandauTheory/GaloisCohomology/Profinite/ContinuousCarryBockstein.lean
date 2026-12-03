import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousBocksteinSequence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCupPairings
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousConnectingCocycle
import GaloisForLFunctions.HTGeometry.ABHN.CyclicGaloisH2CarryCocycle

/-! The cup of a Bockstein with an invariant has the explicit carry cocycle. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory MonoidalCategory GaloisForLFunctions.HTGeometry.ABHN

attribute [local instance 2000] Rep.hV2

universe u

section Zero

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- An invariant is represented by its constant zero-cochain. -/
theorem exists_cocycle_H0Iso_inv {k : Type u} [CommRing k] (A : Rep k G) [IsDiscreteRep A]
    (a : A.ρ.invariants) :
    ∃ z : cocycles A 0, cohomologyπ A 0 z = (H0Iso A).inv.hom a ∧
      cochainOf A (cocycleι A 0 z) = fun _ => (a : A) := by
  refine ⟨(cocyclesIso₀ A).inv.hom a, rfl, ?_⟩
  have hf : (cocyclesIso₀ A).hom ≫ ModuleCat.ofHom (invariantsToCochains₀ A) =
      (cochainsComplex A).iCycles 0 := by
    dsimp only [cocyclesIso₀, Limits.KernelFork.mapIsoOfIsLimit]
    exact (Limits.KernelFork.mapOfIsLimit_ι _ _ _).trans (Category.comp_id _)
  have e := ConcreteCategory.congr_hom hf ((cocyclesIso₀ A).inv a)
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at e
  exact (congrArg (cochainOf A) e).symm

end Zero

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (G) (n : ℕ) in
/-- Lifting residue values to integers represents the Bockstein by the carry. -/
theorem exists_cocycle_cupPairing_δ_bockSeq (hn : n ≠ 0) (A : Rep.{0} (ULift.{0} ℤ) G)
    [IsDiscreteRep A] (z : cocycles (zmodRep.{0} G n) 1) (a : A.ρ.invariants) :
    ∃ w : cocycles A 2, cohomologyπ A 2 w =
        cupPairing (intMulPairing G A) (show 2 + 0 = 2 from rfl)
          ((δ (bockSeq_shortExact G n hn) 1 2 rfl).hom (cohomologyπ _ 1 z)) ((H0Iso A).inv.hom a) ∧
      ∀ g h : G, cochainOf A (cocycleι A 2 w) ![g, h] = (cyclicCarry n (zmodCocycleHom z g) (zmodCocycleHom z h) : ℤ) • (a : A) := by
  have : NeZero n := ⟨hn⟩
  have hS := bockSeq_shortExact G n hn
  have hχ : ∀ g h : G, zmodCocycleHom z (g * h) = zmodCocycleHom z g + zmodCocycleHom z h :=
    zmodCocycleHom_mul z
  have hlc : IsLocallyConstant fun v : Fin 1 → G =>
      (ULift.up ((zmodCocycleHom z (v 0)).val : ℤ) : intRepTriv G) :=
    IsLocallyConstant.comp ((isLocallyConstant_zmodCocycleHom z).comp_continuous (continuous_apply 0))
      (fun c : ZMod n => (ULift.up (c.val : ℤ) : ULift.{0} ℤ))
  let x₂ : (cochainsComplex (bockSeq G n).X₂).X 1 :=
    mkCochain (bockSeq G n).X₂ (fun v : Fin 1 → G =>
      (ULift.up ((zmodCocycleHom z (v 0)).val : ℤ) : intRepTriv G)) hlc
  have hx₂ : (cochainsMap (bockSeq G n).g).f 1 x₂ = cocycleι (bockSeq G n).X₃ 1 z := by
    apply cochainOf_injective
    rw [cochainOf_cochainsMap_f]
    funext v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    change (zmodReduction G n).hom (ULift.up ((zmodCocycleHom z (v 0)).val : ℤ)) =
      cochainOf _ (cocycleι _ 1 z) v
    rw [zmodReduction_hom_apply]
    apply ULift.ext
    change (((zmodCocycleHom z (v 0)).val : ℤ) : ZMod n) = (cochainOf _ (cocycleι _ 1 z) v).down
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    conv_rhs => rw [hv]
    rfl
  obtain ⟨x₁, hx₁⟩ := exists_cocycle_map_f_eq_d hS 2 z x₂ hx₂
  have hδ := δ_cohomologyπ_of_lift hS rfl z x₂ hx₂ x₁ hx₁
  have hx₁v : ∀ g h : G, (cochainOf _ (cocycleι _ 2 x₁) ![g, h]).down =
      (cyclicCarry n (zmodCocycleHom z g) (zmodCocycleHom z h) : ℤ) := by
    intro g h
    have e : cochainOf (bockSeq G n).X₂ ((cochainsMap (bockSeq G n).f).f 2 (cocycleι _ 2 x₁)) ![g, h] =
        cochainOf (bockSeq G n).X₂ (((cochainsComplex (bockSeq G n).X₂).d 1 2).hom x₂) ![g, h] :=
      congrArg (fun c => cochainOf (bockSeq G n).X₂ c ![g, h]) hx₁
    rw [cochainOf_cochainsMap_f, cochainOf_d_one_apply] at e
    have e2 := congrArg ULift.down e
    change n • (cochainOf _ (cocycleι _ 2 x₁) ![g, h]).down =
      ((zmodCocycleHom z h).val : ℤ) - ((zmodCocycleHom z (g * h)).val : ℤ) +
        ((zmodCocycleHom z g).val : ℤ) at e2
    have ec := congrArg (fun m : ℕ => (m : ℤ))
      (zmod_val_add_split (zmodCocycleHom z g) (zmodCocycleHom z h))
    push_cast at ec
    rw [hχ, nsmul_eq_mul] at e2
    apply mul_left_cancel₀ (show (n : ℤ) ≠ 0 by exact_mod_cast hn)
    rw [e2]
    linarith only [ec]
  obtain ⟨z0, hz0, hz0c⟩ := exists_cocycle_H0Iso_inv A a
  refine ⟨HomologicalComplex.cyclesMap (cochainsMap (intMulPairing G A)) 2
    (cupCocycles (show 2 + 0 = 2 from rfl) x₁ z0), ?_, fun g h => ?_⟩
  · rw [← hz0, hδ, cupPairing_cohomologyπ]
  · rw [cochainOf_cocycleι_cyclesMap_cupCocycles, hz0c]
    have e1 : cochainOf _ (cocycleι _ 2 x₁) (fun i : Fin 2 => (![g, h] : Fin 2 → G) ⟨i, by omega⟩) =
        (ULift.up ((cyclicCarry n (zmodCocycleHom z g) (zmodCocycleHom z h) : ℤ)) : intRepTriv G) := by
      rw [← hx₁v]
    have e2 : A.ρ (Fin.partialProd (![g, h] : Fin 2 → G) ⟨2, by omega⟩) (a : A) = a :=
      (Representation.mem_invariants _ _).1 a.2 _
    rw [e1, e2]
    exact intMulPairing_tmul G A _ a

end GroundTheory.ProfCoh
