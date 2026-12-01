import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleReductionAcyclicity
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-! Reduction of the Tate twist augmentation is a quasi-isomorphism.
The terms of its mapping cone are locally divisible by complementary
factors of the coefficient modulus. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex

namespace GlobalTheory.EtC

private theorem locallyDivisible_iso {Q q e : ℕ} {F G : Shv (ZMod Q)}
    (i : F ≅ G) (hF : LocallyDivisible F q e) : LocallyDivisible G q e := by
  intro U x hx
  have h : e • Sec.map i.inv x = 0 := by
    change e • (i.inv.hom.app (op U)).hom x = 0
    rw [← map_nsmul, hx, map_zero]
  refine (hF U (Sec.map i.inv x) h).imp fun V g ⟨y, hy⟩ => ⟨Sec.map i.hom y, ?_⟩
  have h' := congrArg (fun z : Sec F V => Sec.map i.hom z) hy
  rw [← Sec.map_res] at h'
  change Sec.map (i.inv ≫ i.hom) (Sec.res g x) = (i.hom.hom.app (op V)).hom (q • y) at h'
  rw [i.inv_hom_id, map_nsmul] at h'
  exact h'

private theorem locallyDivisible_zero {Q q e : ℕ} {F : Shv (ZMod Q)}
    (hF : IsZero F) : LocallyDivisible F q e := by
  intro U x _
  refine Loc.of_forall fun V g => ⟨0, ?_⟩
  change Sec.map (𝟙 F) (Sec.res g x) = q • (0 : Sec F V)
  rw [hF.eq_of_src (𝟙 F) 0, smul_zero]
  rfl

private theorem locallyDivisible_biprod {Q q e : ℕ} {F G : Shv (ZMod Q)}
    (hF : LocallyDivisible F q e) (hG : LocallyDivisible G q e) :
    LocallyDivisible (F ⊞ G) q e := by
  intro U x hx
  let p : F ⊞ G ⟶ F := biprod.fst
  let p' : F ⊞ G ⟶ G := biprod.snd
  let i : F ⟶ F ⊞ G := biprod.inl
  let i' : G ⟶ F ⊞ G := biprod.inr
  have hp : e • Sec.map p x = 0 := by
    change e • (p.hom.app (op U)).hom x = 0
    rw [← map_nsmul, hx, map_zero]
  have hp' : e • Sec.map p' x = 0 := by
    change e • (p'.hom.app (op U)).hom x = 0
    rw [← map_nsmul, hx, map_zero]
  obtain ⟨S, hS, hf⟩ := hF U (Sec.map p x) hp
  obtain ⟨T, hT, hg⟩ := hG U (Sec.map p' x) hp'
  refine ⟨S ⊓ T, Scheme.etaleTopology.intersection_covering hS hT, fun V g h => ?_⟩
  obtain ⟨y, hy⟩ := hf V g h.1
  obtain ⟨y', hy'⟩ := hg V g h.2
  rw [← Sec.map_res] at hy hy'
  refine ⟨Sec.map i y + Sec.map i' y', ?_⟩
  have ht : 𝟙 (F ⊞ G) = p ≫ i + p' ≫ i' := biprod.total.symm
  calc
    Sec.res g x = Sec.map (𝟙 (F ⊞ G)) (Sec.res g x) := rfl
    _ = Sec.map i (Sec.map p (Sec.res g x)) + Sec.map i' (Sec.map p' (Sec.res g x)) := by
      rw [ht]
      rfl
    _ = q • (Sec.map i y + Sec.map i' y') := by
      rw [hy, hy', smul_add]
      exact congrArg₂ (· + ·) (map_nsmul (i.hom.app (op V)).hom q y)
        (map_nsmul (i'.hom.app (op V)).hom q y')

theorem quasiIso_iff_mappingCone_acyclic {A : Type*} [Category A] [Abelian A]
    {K L : CochainComplex A ℤ} (u : K ⟶ L) : QuasiIso u ↔ (mappingCone u).Acyclic := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic,
    ← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact (HomotopyCategory.subcategoryAcyclic A).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished u)

private theorem locallyDivisible_augmentation_cone {Q q e : ℕ} [NeZero Q] (hqe : q * e = Q)
    (i n : ℤ) : LocallyDivisible ((mappingCone (resAug (tw Q i))).X n) q e := by
  apply locallyDivisible_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod
    (resAug (tw Q i)) n (n + 1) rfl).symm
  apply locallyDivisible_biprod
  · by_cases h : n + 1 = 0
    · exact locallyDivisible_iso
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (tw Q i) (n + 1) h).symm
        (locallyDivisible_tateTwist hqe i)
    · exact locallyDivisible_zero (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)
  · haveI : Injective ((res (ZMod Q) (tw Q i)).X n) :=
      inferInstanceAs (Injective ((injectiveResolution (tw Q i)).cochainComplex.X n))
    exact locallyDivisible_of_injective hqe _

theorem quasiIso_extAug {Q q : ℕ} [NeZero Q] (hq : q ∣ Q) (i : ℤ) :
    QuasiIso (extAug (ZMod.castHom hq (ZMod q)) (tw Q i)) := by
  let φ := ZMod.castHom hq (ZMod q)
  let u := resAug (tw Q i)
  have hq' : QuasiIso u := inferInstanceAs (QuasiIso (injectiveResolution (tw Q i)).ι')
  haveI : (res (ZMod Q) (tw Q i)).IsStrictlyGE 0 :=
    inferInstanceAs ((injectiveResolution (tw Q i)).cochainComplex.IsStrictlyGE 0)
  haveI : (mappingCone u).IsStrictlyGE (-1) := CochainComplex.isStrictlyGE_mappingCone u 0 0 (-1) (by omega) (by omega)
  have hqe : q * (Q / q) = Q := Nat.mul_div_cancel' hq
  have hA := acyclic_extendScalars_zmod hq (mappingCone u) (-1)
    (locallyDivisible_augmentation_cone hqe i) (locallyDivisible_augmentation_cone ((mul_comm _ _).trans hqe) i)
    ((quasiIso_iff_mappingCone_acyclic u).mp hq')
  let C := (extSh φ).mapHomologicalComplex (ComplexShape.up ℤ)
  have hB : (mappingCone (C.map u)).Acyclic := fun n =>
    (hA n).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso u (extSh φ))
  have h₁ := (quasiIso_iff_mappingCone_acyclic (C.map u)).mpr hB
  have h₂ := quasiIso_of_isIso ((HomologicalComplex.singleMapHomologicalComplex (extSh φ)
    (ComplexShape.up ℤ) 0).inv.app (tw Q i))
  exact quasiIso_comp (hφ := h₂) (hφ' := h₁) _ _

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.quasiIso_extAug
