import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleRestrictedCoefficientCohomology

/-! An additive map of étale coefficient resolutions induces a map
determined by its action on the augmented sheaf. Restriction to integer
coefficients lets the usual homotopy uniqueness apply. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open CochainComplex CochainComplex.HomComplex

namespace GlobalTheory.EtC

/-- Maps into a K-injective complex are homotopic if they agree after a quasi-isomorphism. -/
theorem homotopy_of_equal_on_quasiIso {R : Type} [CommRing R] {A I J : Cx R}
    (ε : A ⟶ I) [QuasiIso ε] [J.IsKInjective] (f g : I ⟶ J)
    (h : ε ≫ f = ε ≫ g) : Nonempty (Homotopy f g) := by
  letI := HasDerivedCategory.standard (Shv R)
  let Q := HomotopyCategory.quotient (Shv R) (ComplexShape.up ℤ)
  let L := DerivedCategory.Qh (C := Shv R)
  letI : IsIso (L.map (Q.map ε)) := (DerivedCategory.isIso_Qh_map_iff _).mpr
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff ε).mpr
      ((HomologicalComplex.mem_quasiIso_iff ε).mpr inferInstance))
  refine ⟨HomotopyCategory.homotopyOfEq f g ?_⟩
  apply (IsKInjective.Qh_map_bijective _ J).injective
  apply (cancel_epi (L.map (Q.map ε))).mp
  simpa only [Functor.map_comp] using congrArg (fun a => L.map (Q.map a)) h

/-- Homotopic coefficient maps induce equal maps on cohomology. -/
theorem cpush_eq_of_homotopy {R : Type} [CommRing R] (K : Cx R) {I J : Cx R}
    {f g : I ⟶ J} (H : Homotopy f g) (n : ℤ) (x : CohomologyClass K I n) :
    cpush K f n x = cpush K g n x := by
  obtain ⟨a, rfl⟩ := x.mk_surjective
  rw [cpost_mk, cpost_mk, ← sub_eq_zero, ← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff]
  let b := a.1.comp (Cochain.ofHomotopy H) (show n + -1 = n - 1 by omega)
  refine ⟨n - 1, by omega, b, ?_⟩
  change δ (n - 1) n b = a.1.comp (Cochain.ofHom f) (add_zero n) -
    a.1.comp (Cochain.ofHom g) (add_zero n)
  have hδ := δ_comp a.1 (Cochain.ofHomotopy H) (show n + -1 = n - 1 by omega)
    (n + 1) 0 n (by omega) rfl (by omega)
  simpa only [b, Cocycle.δ_eq_zero, δ_ofHomotopy, Cochain.zero_comp, smul_zero, add_zero,
    Cochain.comp_sub] using hδ

private def integerChainMap {S : Type} [CommRing S] {I : Cx S} {J : Cx ℤ}
    (ρ : SemiMap I J) : (restrCx (Int.castRingHom S)).obj I ⟶ J where
  f s := ⟨{ app := fun U => ConcreteCategory.ofHom (C := ModuleCat.{1} (ULift.{1} ℤ))
              (X := (((restrCx (Int.castRingHom S)).obj I).X s).obj.obj U)
              (Y := (J.X s).obj.obj U)
              { toFun := fun a => ρ.app U.unop s a
                map_add' := fun a b => (ρ.app U.unop s).map_add a b
                map_smul' := fun r a => by
                  have hr : (r.down : ULift.{1} ℤ) = r := by
                    apply ULift.ext
                    simp
                  rw [← hr]
                  simp only [map_intCast, Int.cast_smul_eq_zsmul]
                  exact map_zsmul (ρ.app U.unop s) r.down a }
            naturality := by
              intro U V h
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro a
              exact (ρ.nat h.unop s a).symm }⟩
  comm' s t _ := by
    apply Sheaf.hom_ext
    ext U a
    exact ρ.comm U.unop s t a

private theorem integerChainMap_image {S : Type} [CommRing S] {I : Cx S} {J : Cx ℤ}
    (ρ : SemiMap I J) (E : Spc) (n : ℤ) (x : CohomologyClass ((chains S).obj E) I n) :
    ρ.op.app E n x = cpush ((chains ℤ).obj E) (integerChainMap ρ) n
      ((restrIdentity (Int.castRingHom S) I).op.app E n x) := by
  let ι := restrIdentity (Int.castRingHom S) I
  obtain ⟨a, rfl⟩ := x.mk_surjective
  rw [SemiMap.op_mk, SemiMap.op_mk, cpost_mk]
  congr 1
  apply SemiMap.imgc_eq
  intro p s h U x
  rw [CochainEvaluation.ev_def]
  simp only [zcomp, Cocycle.mk_coe, Cocycle.ofHom_coe, Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  rw [← Category.assoc]
  change ρ.app U s (ev (ι.imgc a).1 p s h U x) = _
  rw [ι.imgc_spec]
  rfl

theorem resolution_maps_cohomology_eq {S R : Type} [CommRing S] [CommRing R]
    {F : Shv S} {G : Shv R} (ρ σ : SemiMap (res S F) (res R G))
    (h : ∀ (U : Scheme.{0}) (a : Sec F U),
      ρ.app U 0 (Sec.map (resι S F) a) = σ.app U 0 (Sec.map (resι S F) a))
    (E : Spc) (n : ℤ) (x : H S E F n) : ρ.op.app E n x = σ.op.app E n x := by
  let G' := (restrSh (Int.castRingHom R)).obj G
  obtain ⟨θ, -, hθ⟩ := restriction_cohomology_equiv (Int.castRingHom R) G
  apply (hθ E n).injective
  rw [← SemiMap.op_comp θ ρ, ← SemiMap.op_comp θ σ,
    integerChainMap_image (θ.comp ρ), integerChainMap_image (θ.comp σ)]
  let f := integerChainMap (θ.comp ρ)
  let g := integerChainMap (θ.comp σ)
  let ε := restrAug (Int.castRingHom S) F
  have he : ε ≫ f = ε ≫ g := by
    apply HomologicalComplex.from_single_hom_ext
    apply Sheaf.hom_ext
    ext U a
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      ((restrSh (Int.castRingHom S)).obj F)
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    change (θ.comp ρ).app U.unop 0 (Sec.map (ε.f 0) a) =
      (θ.comp σ).app U.unop 0 (Sec.map (ε.f 0) a)
    have hε : Sec.map (ε.f 0) a = Sec.map (resι S F) (Sec.map e.hom a) := by
      change Sec.map ((restrAug (Int.castRingHom S) F).f 0) a = _
      rw [restrAug, HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
      rfl
    rw [hε]
    exact congrArg (θ.app U.unop 0) (h U.unop (Sec.map e.hom a))
  letI : (res ℤ G').IsKInjective :=
    inferInstanceAs (injectiveResolution G').cochainComplex.IsKInjective
  obtain ⟨H⟩ := homotopy_of_equal_on_quasiIso ε f g he
  exact cpush_eq_of_homotopy ((chains ℤ).obj E) H n _

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.resolution_maps_cohomology_eq
