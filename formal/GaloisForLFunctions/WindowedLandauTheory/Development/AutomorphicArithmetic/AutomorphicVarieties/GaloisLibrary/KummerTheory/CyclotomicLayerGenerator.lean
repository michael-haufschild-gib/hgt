import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicImageGenerator
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicLayerDegree

/-! At maximal root depth plus m the cyclotomic layer has degree
ℓ^m. The ℓ^m-th power of a generator generates its cyclotomic image. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open UpperTheory.V.Kum UpperTheory.V.FW UpperTheory.V.PropA

namespace UpperTheory.V.Tower

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {l : ℕ} [Fact l.Prime] {c : ℕ} {g : G F Ω}

theorem cycMod_range_of_exact_depth (hF : ∃ ζ : F, IsPrimitiveRoot ζ (l ^ c))
    (hg : IsLevel l (cycZ F Ω l g : ℤ_[l]) c) (m : ℕ) :
    (cycMod (F := F) (Ω := Ω) l (c + m)).range =
      (ZMod.unitsMap (pow_dvd_pow l (Nat.le_add_right c m))).ker := by
  apply le_antisymm
  · rintro _ ⟨σ, rfl⟩
    rw [MonoidHom.mem_ker]
    change ZMod.unitsMap _ (redU l (c + m) (cycZ F Ω l σ)) = 1
    rw [map_redU l (Nat.le_add_right c m)]
    exact cycZ_range_le_ker_redU l F Ω hF ⟨σ, rfl⟩
  · rw [finite_congruence_eq_zpowers hg, Subgroup.zpowers_le]
    exact ⟨g, rfl⟩

theorem cyclotomicLayer_isLayer_at_depth (hF : ∃ ζ : F, IsPrimitiveRoot ζ (l ^ c))
    (hg : IsLevel l (cycZ F Ω l g : ℤ_[l]) c) (m : ℕ) :
    IsLayer l m F (Fn F Ω l (c + m)) := by
  refine ⟨⟨_, (fnCyc F Ω l (c + m)).1⟩, ?_⟩
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, ← cyclotomicFixingSubgroup,
    cyclotomicFixingSubgroup_eq_ker_cycMod, Subgroup.index_ker, cycMod_range_of_exact_depth hF hg]
  exact natCard_unitsMap_primePower_ker l hg.2.1 m

theorem cyclotomicLayer_generated_image (hg : IsLevel l (cycZ F Ω l g : ℤ_[l]) c) (m : ℕ) :
    g ^ l ^ m ∈ cyclotomicFixingSubgroup F Ω l (c + m) ∧
      (cyclotomicFixingSubgroup F Ω l (c + m)).map (cycZ F Ω l) ≤
        (Subgroup.zpowers (cycZ F Ω l (g ^ l ^ m))).topologicalClosure := by
  let u := cycZ F Ω l (g ^ l ^ m)
  have hu : IsLevel l (u : ℤ_[l]) (c + m) := by
    change IsLevel l (cycZ F Ω l (g ^ l ^ m) : ℤ_[l]) (c + m)
    rw [map_pow, Units.val_pow_eq_pow_val]
    exact ⟨addVal_primePower_sub_one hg m, hg.2.1.trans (Nat.le_add_right c m),
      fun hl => (hg.2.2 hl).trans (Nat.le_add_right c m)⟩
  constructor
  · rw [cyclotomicFixingSubgroup_eq_ker_cycMod]
    change u ∈ (redU l (c + m)).ker
    rw [mem_ker_redU_iff, hu.1]
  · refine (show (cyclotomicFixingSubgroup F Ω l (c + m)).map (cycZ F Ω l) ≤
      (redU l (c + m)).ker from ?_).trans ?_
    · rintro _ ⟨σ, hσ, rfl⟩
      rwa [cyclotomicFixingSubgroup_eq_ker_cycMod] at hσ
    · exact ker_redU_le_closed_of_exact_depth (Subgroup.isClosed_topologicalClosure _)
        (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers u)) hu

end UpperTheory.V.Tower

#print axioms UpperTheory.V.Tower.cyclotomicLayer_isLayer_at_depth
#print axioms UpperTheory.V.Tower.cyclotomicLayer_generated_image
