import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.LocalValuationUniqueness

/-! Local algebra maps induce maps on integer rings and residue fields, and automorphisms preserve valuations. -/

noncomputable section

namespace GroundTheory.LocalField

open ValuativeRel Topology Filter

section Galois

variable {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [ValuativeExtension K M]

theorem valuation_map_le_iff (f : L →ₐ[K] M) (x y : L) :
    valuation M (f x) ≤ valuation M (f y) ↔ valuation L x ≤ valuation L y := by
  rw [← (valuation M).vle_iff_le, ← (valuation L).vle_iff_le, vle_map_iff]

theorem valuation_map_lt_iff (f : L →ₐ[K] M) (x y : L) :
    valuation M (f x) < valuation M (f y) ↔ valuation L x < valuation L y := by
  rw [← (valuation M).vlt_iff_lt, ← (valuation L).vlt_iff_lt, vlt_map_iff]

theorem valuation_map_eq_iff (f : L →ₐ[K] M) (x y : L) :
    valuation M (f x) = valuation M (f y) ↔ valuation L x = valuation L y := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_map_le_iff, valuation_map_le_iff]

theorem map_mem_integer_iff (f : L →ₐ[K] M) (x : L) : f x ∈ 𝒪[M] ↔ x ∈ 𝒪[L] := by
  simp only [Valuation.mem_integer_iff]
  rw [← map_one (valuation M), ← map_one f, valuation_map_le_iff, map_one]

def continuousAlgHom (f : L →ₐ[K] M) : L →A[K] M where
  __ := f
  cont := continuous_algHom f

@[simp]
theorem coe_continuousAlgHom (f : L →ₐ[K] M) : ⇑(continuousAlgHom f) = f :=
  rfl

def integerAlgHom (f : L →ₐ[K] M) : 𝒪[L] →ₐ[𝒪[K]] 𝒪[M] where
  toFun x := ⟨f x, (map_mem_integer_iff f x).mpr x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
  commutes' r := by ext; simp

@[simp]
theorem coe_integerAlgHom_apply (f : L →ₐ[K] M) (x : 𝒪[L]) :
    (integerAlgHom f x : M) = f x :=
  rfl

instance isLocalHom_integerAlgHom (f : L →ₐ[K] M) : IsLocalHom (integerAlgHom f) where
  map_nonunit x hx := by
    rw [(Valuation.integer.integers (valuation M)).isUnit_iff_valuation_eq_one] at hx
    rw [(Valuation.integer.integers (valuation L)).isUnit_iff_valuation_eq_one]
    have hx' : valuation M (f x) = valuation M (f 1) := by
      rw [map_one, map_one]
      exact hx
    exact ((valuation_map_eq_iff f x 1).mp hx').trans (map_one _)

def residueAlgHom (f : L →ₐ[K] M) : 𝓀[L] →ₐ[𝓀[K]] 𝓀[M] :=
  IsLocalRing.ResidueField.mapAlgHom' (integerAlgHom f)

@[simp]
theorem residueAlgHom_residue (f : L →ₐ[K] M) (x : 𝒪[L]) :
    residueAlgHom f (IsLocalRing.residue 𝒪[L] x) =
      IsLocalRing.residue 𝒪[M] (integerAlgHom f x) :=
  rfl

variable (K L)

theorem valuation_algEquiv_apply (σ : L ≃ₐ[K] L) (x : L) : valuation L (σ x) = valuation L x := by

  have key : ∀ (τ : L ≃ₐ[K] L) (y : L), ¬ valuation L (τ y) < valuation L y := by
    intro τ y h
    have hpow : ∀ m : ℕ, valuation L ((τ ^ (m + 1)) y) < valuation L y := by
      intro m
      induction m with
      | zero => simpa using h
      | succ m ih =>
        rw [pow_succ', AlgEquiv.mul_apply]
        exact ((valuation_map_lt_iff τ.toAlgHom _ _).mpr ih).trans h
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos τ).ne'
    have := hpow m
    rw [← Nat.succ_eq_add_one, ← hm, pow_orderOf_eq_one, AlgEquiv.one_apply] at this
    exact this.false
  rcases lt_trichotomy (valuation L (σ x)) (valuation L x) with h | h | h
  · exact (key σ x h).elim
  · exact h
  · refine (key σ.symm (σ x) ?_).elim
    simpa using h

theorem vle_algEquiv_iff (σ : L ≃ₐ[K] L) (x y : L) : σ x ≤ᵥ σ y ↔ x ≤ᵥ y :=
  vle_map_iff σ.toAlgHom x y

def continuousAlgEquiv (σ : L ≃ₐ[K] L) : L ≃A[K] L where
  toAlgEquiv := σ
  continuous_toFun := continuous_algHom σ.toAlgHom
  continuous_invFun := continuous_algHom σ.symm.toAlgHom

@[simp]
theorem coe_continuousAlgEquiv (σ : L ≃ₐ[K] L) : ⇑(continuousAlgEquiv K L σ) = σ :=
  rfl

def homeomorph (σ : L ≃ₐ[K] L) : L ≃ₜ L :=
  (continuousAlgEquiv K L σ).toHomeomorph

@[simp]
theorem coe_homeomorph (σ : L ≃ₐ[K] L) : ⇑(homeomorph K L σ) = σ :=
  rfl

def integerAlgEquiv : (L ≃ₐ[K] L) →* (𝒪[L] ≃ₐ[𝒪[K]] 𝒪[L]) where
  toFun σ := AlgEquiv.ofAlgHom (integerAlgHom σ.toAlgHom) (integerAlgHom σ.symm.toAlgHom)
    (by ext; simp) (by ext; simp)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp]
theorem coe_integerAlgEquiv_apply (σ : L ≃ₐ[K] L) (x : 𝒪[L]) :
    (integerAlgEquiv K L σ x : L) = σ x :=
  rfl

def residueAlgEquiv : (L ≃ₐ[K] L) →* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) where
  toFun σ := IsLocalRing.ResidueField.mapAlgEquiv' (integerAlgEquiv K L σ)
  map_one' := by
    ext x
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
    simp
  map_mul' σ τ := by
    ext x
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
    simp

@[simp]
theorem residueAlgEquiv_residue (σ : L ≃ₐ[K] L) (x : 𝒪[L]) :
    residueAlgEquiv K L σ (IsLocalRing.residue 𝒪[L] x) =
      IsLocalRing.residue 𝒪[L] (integerAlgEquiv K L σ x) :=
  rfl

end Galois

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.residueAlgEquiv_residue
