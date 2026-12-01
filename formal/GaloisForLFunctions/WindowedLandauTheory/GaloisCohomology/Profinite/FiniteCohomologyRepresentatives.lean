import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FiniteCochainInflation

/-! A compactness argument descends locally constant cocycles to a single finite level. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory Filter Topology groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace OpenNormalSubgroup

omit [IsTopologicalGroup G] in

theorem exists_le_of_finite {ι : Type*} [Finite ι] (V : ι → OpenNormalSubgroup G) :
    ∃ W : OpenNormalSubgroup G, ∀ i, W ≤ V i := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨W, hW⟩ := Finset.exists_le (α := (OpenNormalSubgroup G)ᵒᵈ)
    (Finset.univ.image fun i => OrderDual.toDual (V i))
  exact ⟨OrderDual.ofDual W, fun i => hW _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

end OpenNormalSubgroup

variable (A : Rep.{u} k G) [IsDiscreteRep A]

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsDiscreteRep A] in
private theorem invariants_mono {U V : Subgroup G} (h : U ≤ V) :
    Representation.invariants (A.ρ.comp V.subtype) ≤ Representation.invariants (A.ρ.comp U.subtype) :=
  fun _ hx g => hx ⟨g, h g.2⟩

theorem inflationCochains_f_injective (U : OpenNormalSubgroup G) (n : ℕ) :
    Function.Injective ((inflationCochains A U).f n).hom := by
  intro x y hxy
  apply inhomogeneousCochains.ext
  intro q
  have h : ((x fun i => (((q i).out : G) : G ⧸ (U : Subgroup G))) : A) =
      ((y fun i => (((q i).out : G) : G ⧸ (U : Subgroup G))) : A) :=
    congrArg (fun c => ((cochainsComplexι A).f n).hom c fun i => (q i).out) hxy
  simp only [QuotientGroup.out_eq'] at h
  exact Subtype.ext h

variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_inflationCochains_f_eq (n : ℕ) (x : (cochainsComplex A).X n) :
    ∃ (U : OpenNormalSubgroup G)
      (y : (inhomogeneousCochains (A.quotientToInvariants (U : Subgroup G))).X n),
      ((inflationCochains A U).f n).hom y = x := by
  have hx : IsLocallyConstant (((cochainsComplexι A).f n).hom x : (Fin n → G) → A) :=
    (show locallyConstantCochains A n from x).2
  obtain ⟨U₁, g, hg⟩ := exists_openNormalSubgroup_factor_fin_of_isLocallyConstant hx
  have hV : ∀ p, ∃ V : OpenNormalSubgroup G,
      g p ∈ Representation.invariants (A.ρ.comp (V : Subgroup G).subtype) := fun p =>
    by
      obtain ⟨V, _, hV⟩ := OpenNormalSubgroup.hasBasis_nhds_one.mem_iff.mp
        ((isOpen_stabilizer A (g p)).mem_nhds (one_mem (stabilizer A.ρ (g p))))
      exact ⟨V, fun v => hV v.2⟩
  choose V hV using hV
  obtain ⟨W, hW⟩ := OpenNormalSubgroup.exists_le_of_finite V
  have hU₁ : W ⊓ U₁ ≤ U₁ := inf_le_right
  refine ⟨W ⊓ U₁, fun q => ⟨g fun i => quotientMapOfLE hU₁ (q i),
    invariants_mono A (fun _ hz => (inf_le_left.trans (hW _)) hz) (hV _)⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective ((cochainsComplexι A).f n)).1 inferInstance
  funext h
  rw [inflationCochains_f_hom_apply]
  exact (congrFun hg h).symm

/-- Every class has a representative on one finite quotient with invariant coefficients. -/
theorem exists_inflation_eq (n : ℕ) (x : cohomology A n) :
    ∃ (U : OpenNormalSubgroup G) (y : groupCohomology (A.quotientToInvariants (U : Subgroup G)) n),
      (inflation A U n).hom y = x := by
  obtain ⟨c, rfl⟩ := cohomologyπ_surjective A n x
  obtain ⟨U, y, hy⟩ := exists_inflationCochains_f_eq A n (cocycleι A n c)
  let C := inhomogeneousCochains (A.quotientToInvariants (U : Subgroup G))
  let η := inflationCochains A U
  have hy' : (C.d n (n + 1)).hom y = 0 := by
    apply inflationCochains_f_injective A U (n + 1)
    have hd := congrArg (fun f => f.hom y) (η.comm n (n + 1))
    have hd : (η.f (n + 1)).hom ((C.d n (n + 1)).hom y) =
        ((cochainsComplex A).d n (n + 1)).hom ((η.f n).hom y) := hd.symm
    rw [hd, hy, map_zero]
    exact congrArg (fun f => f.hom c) ((cochainsComplex A).iCycles_d n (n + 1))
  have hn : (ComplexShape.up ℕ).next n = n + 1 := (ComplexShape.up ℕ).next_eq' rfl
  let y' : C.cycles n := C.cyclesMk y (n + 1) hn hy'
  have hc : (HomologicalComplex.cyclesMap η n).hom y' = c := by
    apply cocycleι_injective
    have he := congrArg (fun f => f.hom y') (HomologicalComplex.cyclesMap_i η n)
    change cocycleι A n ((HomologicalComplex.cyclesMap η n).hom y') =
      (η.f n).hom ((C.iCycles n).hom y') at he
    have hiy : (C.iCycles n).hom y' = y := C.i_cyclesMk y (n + 1) hn hy'
    rw [he, hiy]
    exact hy
  refine ⟨U, (C.homologyπ n).hom y', ?_⟩
  have h := congrArg (fun f => f.hom y') (HomologicalComplex.homologyπ_naturality η n)
  change (inflation A U n).hom ((C.homologyπ n).hom y') =
    cohomologyπ A n ((HomologicalComplex.cyclesMap η n).hom y') at h
  rw [hc] at h
  exact h

end GroundTheory.ProfCoh

end

#print axioms GroundTheory.ProfCoh.exists_inflation_eq
