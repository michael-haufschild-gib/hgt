import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.UnramifiedBrauerRepresentatives

/-! The compatible unramified invariants give an isomorphism from absolute second unit cohomology to the rational circle. -/

namespace GroundTheory.ProfCoh

open CategoryTheory _root_.IntermediateField GroundTheory.LocalField ValuativeRel

variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]

private noncomputable def brauerInvFun (x : galoisBrauerGroup F Ω) : QZ :=
  let hex := exists_brauerInflation_unramifiedLevel F Ω x
  unramifiedLevelInv F Ω hex.choose hex.choose_spec.choose

private theorem brauerInvFun_brauerInflation (n : ℕ+)
    (y : groupCohomology (galUnits F (unramifiedLevel F Ω n)) 2) :
    brauerInvFun F Ω ((brauerInflation (unramifiedLevel F Ω n)).hom y) =
      unramifiedLevelInv F Ω n y :=
  unramifiedLevelInv_eq_of_brauerInflation_eq F Ω
    (exists_brauerInflation_unramifiedLevel F Ω
      ((brauerInflation (unramifiedLevel F Ω n)).hom y)).choose_spec.choose_spec

noncomputable def brauerInv : galoisBrauerGroup F Ω →+ QZ where
  toFun := brauerInvFun F Ω
  map_zero' := by
    have h := brauerInvFun_brauerInflation F Ω 1 0
    rwa [map_zero, map_zero] at h
  map_add' x₁ x₂ := by
    obtain ⟨m, y, rfl⟩ := exists_brauerInflation_unramifiedLevel F Ω x₁
    obtain ⟨n, z, rfl⟩ := exists_brauerInflation_unramifiedLevel F Ω x₂
    have hm : (m : ℕ) ∣ ((m * n : ℕ+) : ℕ) := ⟨n, by simp⟩
    have hn : (n : ℕ) ∣ ((m * n : ℕ+) : ℕ) := ⟨m, by simp [mul_comm]⟩
    rw [← brauerInflation_unitsInflationOfLE F Ω (unramifiedLevel_le F Ω hm) y,
      ← brauerInflation_unitsInflationOfLE F Ω (unramifiedLevel_le F Ω hn) z,
      ← LinearMap.map_add]
    simp only [brauerInvFun_brauerInflation]
    exact map_add _ _ _

theorem brauerInv_brauerInflation (n : ℕ+)
    (y : groupCohomology (galUnits F (unramifiedLevel F Ω n)) 2) :
    brauerInv F Ω ((brauerInflation (unramifiedLevel F Ω n)).hom y) = unramifiedLevelInv F Ω n y :=
  brauerInvFun_brauerInflation F Ω n y

theorem unramifiedLevelInv_injective (n : ℕ+) : Function.Injective (unramifiedLevelInv F Ω n) :=
  (unramifiedInv_injective F (unramifiedLevel F Ω n) (unramifiedLevel_ramification F Ω n)).comp (h2GalUnitsAddEquiv F _).injective

theorem brauerInv_injective : Function.Injective (brauerInv F Ω) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, y, rfl⟩ := exists_brauerInflation_unramifiedLevel F Ω x
  rw [brauerInv_brauerInflation] at hx
  have hy : y = 0 := unramifiedLevelInv_injective F Ω n (hx.trans (map_zero _).symm)
  rw [hy, map_zero]

theorem brauerInv_surjective : Function.Surjective (brauerInv F Ω) := by
  intro a
  obtain ⟨n, hna⟩ : ∃ n : ℕ+, (n : ℕ) • a = 0 := by
    obtain ⟨q, rfl⟩ := QZ.mk_surjective a
    refine ⟨⟨q.den, q.den_pos⟩, ?_⟩
    rw [← QZ.mk_nsmul, nsmul_eq_mul, QZ.mk_eq_zero_iff]
    refine ⟨q.num, ?_⟩
    calc
      (q.num : ℚ) = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
        have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
        field_simp
      _ = (q.den : ℚ) * q := by rw [Rat.num_div_den]
  have hmem : a ∈ (unramifiedInv F (unramifiedLevel F Ω n) (unramifiedLevel_ramification F Ω n)).range := by
    rw [mem_range_unramifiedInv_iff, finrank_unramifiedLevel]
    exact hna
  obtain ⟨w, hw⟩ := hmem
  refine ⟨(brauerInflation (unramifiedLevel F Ω n)).hom ((h2GalUnitsAddEquiv F _).symm w), ?_⟩
  rw [brauerInv_brauerInflation, unramifiedLevelInv_apply, AddEquiv.apply_symm_apply, hw]

theorem brauerInv_bijective : Function.Bijective (brauerInv F Ω) :=
  ⟨brauerInv_injective F Ω, brauerInv_surjective F Ω⟩

noncomputable def brauerInvEquiv : galoisBrauerGroup F Ω ≃+ QZ :=
  AddEquiv.ofBijective (brauerInv F Ω) (brauerInv_bijective F Ω)

@[simp]
theorem brauerInvEquiv_apply (x : galoisBrauerGroup F Ω) : brauerInvEquiv F Ω x = brauerInv F Ω x :=
  rfl

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.brauerInvEquiv
