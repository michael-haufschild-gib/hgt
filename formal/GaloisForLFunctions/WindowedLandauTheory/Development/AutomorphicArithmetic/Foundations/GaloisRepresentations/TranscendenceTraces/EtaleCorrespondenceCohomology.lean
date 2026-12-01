import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceCochains

/-! The cochain map of a correspondence preserves cocycles and
coboundaries, inducing an additive map on cohomology. -/

noncomputable section

open CategoryTheory AlgebraicGeometry CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

variable {Z S : Scheme.{0}} {p : Z ⟶ S} {R' R : Type} [CommRing R'] [CommRing R]
    {I : Cx R'} {J : Cx R}

def Fam.cochainMap (τ : Fam p I J) (n : ℤ) :
    Cochain ((chains R').obj (sch.obj Z)) I n →+ Cochain ((chains R).obj (sch.obj S)) J n :=
  AddMonoidHom.mk' (fun α => (τ.existsUnique_image α).exists.choose) (fun α β =>
    (τ.existsUnique_image (α + β)).unique (τ.existsUnique_image (α + β)).exists.choose_spec
      (Fam.IsImage.add τ (τ.existsUnique_image α).exists.choose_spec
        (τ.existsUnique_image β).exists.choose_spec))

theorem Fam.cochainMap_image (τ : Fam p I J) {n : ℤ}
    (α : Cochain ((chains R').obj (sch.obj Z)) I n) : τ.IsImage α (τ.cochainMap n α) :=
  (τ.existsUnique_image α).exists.choose_spec

theorem Fam.cochainMap_delta (τ : Fam p I J) {n m : ℤ} (hm : n + 1 = m)
    (α : Cochain ((chains R').obj (sch.obj Z)) I n) :
    τ.cochainMap m (δ n m α) = δ n m (τ.cochainMap n α) :=
  (τ.existsUnique_image (δ n m α)).unique (τ.cochainMap_image _) (Fam.IsImage.delta τ hm (τ.cochainMap_image α))

def Fam.cocycleMap (τ : Fam p I J) (n : ℤ) :
    Cocycle ((chains R').obj (sch.obj Z)) I n →+ Cocycle ((chains R).obj (sch.obj S)) J n :=
  AddMonoidHom.mk' (fun α => Cocycle.mk (τ.cochainMap n α.1) (n + 1) rfl (by
    rw [← τ.cochainMap_delta rfl, Cocycle.δ_eq_zero, map_zero]))
    (fun α β => Cocycle.ext (map_add (τ.cochainMap n) α.1 β.1))

def Fam.op (τ : Fam p I J) (n : ℤ) :
    CohomologyClass ((chains R').obj (sch.obj Z)) I n →+
      CohomologyClass ((chains R).obj (sch.obj S)) J n :=
  CohomologyClass.descAddMonoidHom
    (AddMonoidHom.mk' (fun α => CohomologyClass.mk (τ.cocycleMap n α)) (by
      intro α β
      rw [map_add, CohomologyClass.mk_add]))
    (by
      rintro ⟨a, ha⟩ ⟨n', hn', b, rfl⟩
      change CohomologyClass.mk _ = 0
      rw [CohomologyClass.mk_eq_zero_iff]
      exact ⟨n', hn', τ.cochainMap n' b, (τ.cochainMap_delta hn' b).symm⟩)

theorem Fam.op_mk (τ : Fam p I J) {n : ℤ} (α : Cocycle ((chains R').obj (sch.obj Z)) I n) :
    τ.op n (CohomologyClass.mk α) = CohomologyClass.mk (τ.cocycleMap n α) := rfl

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.Fam.op_mk
