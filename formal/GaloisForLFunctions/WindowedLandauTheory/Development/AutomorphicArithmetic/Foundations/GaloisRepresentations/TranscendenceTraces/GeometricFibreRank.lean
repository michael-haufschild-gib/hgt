import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.GeometricFibreMultiplicity
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.GeometricFibreSections
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.ArtinianFibreLength
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! The sum of the geometric fibre multiplicities equals the rank
of a finite flat morphism, by the Artinian local decomposition. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

private theorem sum_stalk_lengths_eq_finrank {V : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (r : V ⟶ gp Ω) [IsFinite r] :
    (∑ᶠ y : V, (Module.length (V.presheaf.stalk y) (V.presheaf.stalk y)).toNat) =
      r.finrank (pt (𝟙 (gp Ω))) := by
  letI : IsAffine V := isAffine_of_isAffineHom r
  let e := V.isoSpec
  let a := Spec.preimage (e.inv ≫ r)
  have ha : Spec.map a = e.inv ≫ r := Spec.map_preimage _
  letI : IsFinite (Spec.map a) := ha.symm ▸ inferInstanceAs (IsFinite (e.inv ≫ r))
  letI : Algebra Ω Γ(V, ⊤) := a.hom.toAlgebra
  letI : Module.Finite Ω Γ(V, ⊤) := (IsFinite.SpecMap_iff a).mp inferInstance
  letI : Flat (Spec.map a) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hr : r = e.hom ≫ Spec.map a := by rw [ha, Iso.hom_inv_id_assoc]
  letI : Flat r := hr.symm ▸ inferInstanceAs (Flat (e.hom ≫ Spec.map a))
  have hR : r.finrank (pt (𝟙 (gp Ω))) = Module.finrank Ω Γ(V, ⊤) := by
    rw [hr, Scheme.Hom.finrank_comp_left_of_isIso]
    change (Spec.map (CommRingCat.ofHom (algebraMap Ω Γ(V, ⊤)))).finrank _ = _
    rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
    rfl
  rw [hR, GlobalTheory.FinEt.finrank_eq_sum_local_lengths, ← finsum_comp_equiv e.inv.homeomorph.toEquiv]
  refine finsum_congr fun P => ?_
  letI := (IsOpenImmersion.iff_isIso_stalkMap.mp
    (inferInstance : IsOpenImmersion e.inv)).2 P
  let g := (asIso (e.inv.stalkMap P) ≪≫ Spec.stalkIso Γ(V, ⊤) P).commRingCatIsoToRingEquiv
  exact congrArg ENat.toNat (ringLength_equiv g)

private theorem sum_multiplicity_sections {V : Scheme.{0}} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (r : V ⟶ gp Ω) [IsFinite r] :
    (∑ᶠ z ∈ fib r (𝟙 (gp Ω)), geometricFibreMultiplicity r Ω z) =
      (r.finrank (pt (𝟙 (gp Ω))) : ℤ) := by
  have h : Set.BijOn (fun z : gp Ω ⟶ V => pt z) (fib r (𝟙 (gp Ω))) Set.univ :=
    GlobalTheory.FinEt.geometric_sections_bijOn_points r
  haveI : Finite V := Set.finite_univ_iff.mp (by
    rw [← h.image_eq]
    exact (GlobalTheory.FinEt.finite_geometric_fibre r (𝟙 (gp Ω))).image _)
  rw [finsum_mem_eq_of_bijOn (fun z : gp Ω ⟶ V => pt z) h
    (g := fun v : V => ((Module.length (V.presheaf.stalk v) (V.presheaf.stalk v)).toNat : ℤ))
    (fun z hz => geometricFibreMultiplicity_section r z hz), finsum_mem_univ, ← Nat.cast_finsum,
    sum_stalk_lengths_eq_finrank r]

theorem sum_multiplicity_eq_finrank {Z S : Scheme.{0}} (p : Z ⟶ S) [IsFinite p] [Flat p]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : gp Ω ⟶ S) :
    (∑ᶠ z ∈ fib p x, geometricFibreMultiplicity p Ω z) = (p.finrank (pt x) : ℤ) := by
  have h := IsPullback.of_hasPullback p x
  have hR := Scheme.Hom.finrank_of_isPullback _ _ _ _ h (pt (𝟙 (gp Ω)))
  have hb := GlobalTheory.FinEt.fibre_bijOn_of_isPullback h (𝟙 (gp Ω))
  rw [Category.id_comp] at hb
  rw [← show (pullback.snd p x).finrank (pt (𝟙 (gp Ω))) = p.finrank (pt x) from hR,
    ← sum_multiplicity_sections (pullback.snd p x), geometricFibreMultiplicity_baseChange h]
  exact (finsum_mem_eq_of_bijOn _ hb (fun _ _ => rfl)).symm

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.sum_multiplicity_eq_finrank
