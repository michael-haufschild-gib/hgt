import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicRootDepth
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicPrincipalUnitGenerator

/-! Missing roots at the next level give an automorphism of exact
cyclotomic depth. Its powers generate the full cyclotomic image. -/

noncomputable section

open NumberField ReciprocityTheory.Gal UpperTheory.V.FW UpperTheory.V.Kum UpperTheory.V.PropA
open WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.Tower

theorem exists_cycZ_generator
    (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (hF : HasMuQ l F) :
    ∃ g : G F Ω, (cycZ F Ω l).range = (Subgroup.zpowers (cycZ F Ω l g)).topologicalClosure ∧
      IsLevel l (cycZ F Ω l g : ℤ_[l]) (cZero l F) ∧
      ∃ ζ : F, IsPrimitiveRoot ζ (l ^ cZero l F) := by
  let c := cZero l F
  have hdepth := (hasMuQ_iff_le_cZero l F).mp hF
  change ee l ≤ c at hdepth
  have hc : 1 ≤ c := by
    unfold ee at hdepth
    split_ifs at hdepth <;> omega
  have hc₂ : l = 2 → 2 ≤ c := by
    intro h
    simpa only [ee, h, if_pos] using hdepth
  have hp : l.Prime := Fact.out
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  letI : IsGalois F Ω := inferInstance
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  letI : NeZero (l ^ (c + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ (c + 1))
  have hnot : ξ ∉ Set.range (algebraMap F Ω) := by
    rintro ⟨ζ, rfl⟩
    have hζ := hξ.of_map_of_injective (algebraMap F Ω).injective
    have := (exists_primitiveRoot_iff_le_cZero l F (c + 1)).mp ⟨ζ, hζ⟩
    change c + 1 ≤ c at this
    omega
  have hnotfix : ¬ ∀ g : G F Ω, g ξ = ξ :=
    fun h => hnot ((InfiniteGalois.mem_range_algebraMap_iff_fixed ξ).mpr h)
  push Not at hnotfix
  obtain ⟨g, hg⟩ := hnotfix
  have ht : ∃ ζ : F, IsPrimitiveRoot ζ (l ^ c) :=
    (exists_primitiveRoot_iff_le_cZero l F c).mpr le_rfl
  have hle := cycZ_range_le_ker_redU l F Ω ht
  have hx : cycZ F Ω l g ∉ (redU l (c + 1)).ker := by
    intro h
    apply hg
    have hfix : g ∈ cyclotomicFixingSubgroup F Ω l (c + 1) := by
      rw [cyclotomicFixingSubgroup_eq_ker_cycMod]
      exact h
    have hmem : ξ ∈ Fn F Ω l (c + 1) := by
      apply IntermediateField.subset_adjoin
      rw [Polynomial.mem_rootSet]
      refine ⟨?_, ?_⟩
      · simpa only [Polynomial.C_1] using
          Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_neZero (l ^ (c + 1))) (1 : F)
      · simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, hξ.pow_eq_one, sub_self]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix ξ hmem
  have hlevel : IsLevel l (cycZ F Ω l g : ℤ_[l]) c :=
    ⟨addVal_eq_of_mem_ker_redU (hle ⟨g, rfl⟩) hx, hc, hc₂⟩
  refine ⟨g, le_antisymm (hle.trans ?_) ?_, hlevel, ht⟩
  · exact ker_redU_le_closed_of_exact_depth (Subgroup.isClosed_topologicalClosure _)
      (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) hlevel
  · have hmem : cycZ F Ω l g ∈ (cycZ F Ω l).range := ⟨g, rfl⟩
    apply Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr hmem)
    rw [MonoidHom.coe_range]
    exact (isCompact_range (continuous_cycZ F Ω l)).isClosed

end UpperTheory.V.Tower

#print axioms UpperTheory.V.Tower.exists_cycZ_generator
