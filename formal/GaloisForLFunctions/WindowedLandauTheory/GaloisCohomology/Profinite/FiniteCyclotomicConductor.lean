import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CyclotomicSplittingLocalDegrees

/-! A finite field contained in a cyclotomic compositum lies in a single
finite conductor stage. Choose a common conductor for a basis of the field. -/

noncomputable section

open IntermediateField

namespace GroundTheory.ProfCoh.CyclotomicLayer

local notation "ℚ̄" => AlgebraicClosure ℚ

theorem rootsOfUnityField_le_of_dvd {m n : ℕ} (h : m ∣ n) :
    rootsOfUnityField m ≤ rootsOfUnityField n := by
  apply IntermediateField.adjoin.mono
  intro x hx
  obtain ⟨k, rfl⟩ := h
  change x ^ (m * k) = 1
  rw [pow_mul, show x ^ m = 1 from hx, one_pow]

theorem exists_le_sup_rootsOfUnityField (F E : IntermediateField ℚ ℚ̄) [FiniteDimensional ℚ E]
    (hE : E ≤ F ⊔ maxCyclotomic) : ∃ n : ℕ+, E ≤ F ⊔ rootsOfUnityField n := by
  let T : ℕ+ → IntermediateField ℚ ℚ̄ := fun n => F ⊔ rootsOfUnityField n
  have hdir : Directed (· ≤ ·) T := fun m n =>
    ⟨m * n, sup_le_sup_left (rootsOfUnityField_le_of_dvd (by simp)) F,
      sup_le_sup_left (rootsOfUnityField_le_of_dvd (by simp)) F⟩
  have hsup : F ⊔ maxCyclotomic = ⨆ n, T n := by
    change F ⊔ (⨆ n : ℕ+, rootsOfUnityField n) = _
    rw [sup_iSup]
  let b := Module.finBasis ℚ E
  have hmem (i) : ∃ n, ((b i : E) : ℚ̄) ∈ T n := by
    have h := hE (b i).2
    rw [hsup, ← SetLike.mem_coe, coe_iSup_of_directed hdir, Set.mem_iUnion] at h
    exact h
  choose n hn using hmem
  obtain ⟨z, hz⟩ := hdir.finset_le (Finset.univ.image n)
  refine ⟨z, fun x hx => ?_⟩
  have hbT : ∀ i, ((b i : E) : ℚ̄) ∈ T z := fun i =>
    hz (n i) (Finset.mem_image_of_mem n (Finset.mem_univ i)) (hn i)
  have hxspan : (⟨x, hx⟩ : E) ∈ Submodule.span ℚ (Set.range b) := b.mem_span _
  have hmap := Submodule.mem_map_of_mem (f := E.val.toLinearMap) hxspan
  rw [Submodule.map_span, ← Set.range_comp] at hmap
  exact (Submodule.span_le (p := (T z).toSubalgebra.toSubmodule)).2
    (by rintro _ ⟨i, rfl⟩; exact hbT i) hmap

end GroundTheory.ProfCoh.CyclotomicLayer

#print axioms GroundTheory.ProfCoh.CyclotomicLayer.exists_le_sup_rootsOfUnityField
