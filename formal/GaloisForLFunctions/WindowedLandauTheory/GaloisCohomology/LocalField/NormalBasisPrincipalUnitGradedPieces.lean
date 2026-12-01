import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompleteNormalBasisPrincipalUnits

/-! The graded principal-unit modules admit explicit norm and augmentation preimages. -/

noncomputable section

namespace GroundTheory.LocalField

open ValuativeRel Finset

section Graded

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [ValuativeExtension K L]
  [FiniteDimensional K L] in
theorem algEquiv_algebraMap_integer (τ : Gal(L/K)) (c : 𝒪[K]) :
    τ (algebraMap 𝒪[K] L c) = algebraMap 𝒪[K] L c := by
  rw [IsScalarTower.algebraMap_apply 𝒪[K] K L, AlgEquiv.commutes]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L] [ValuativeExtension K L]
  [FiniteDimensional K L] in
theorem quotient_mk_sum {N : AddSubgroup L} {ι : Type*} [Fintype ι] (g : ι → L) :
    ∑ i, (g i : L ⧸ N) = ((∑ i, g i : L) : L ⧸ N) :=
  (map_sum (QuotientAddGroup.mk' N) g univ).symm

namespace NormalLatticeData

variable (D : NormalLatticeData K L)

attribute [local instance] action

abbrev Q (j : ℕ) : AddSubgroup L := (D.lat (D.k + j + 1)).toAddSubgroup

def grHom (j : ℕ) : D.filt.F j →* Multiplicative (L ⧸ D.Q j) where
  toFun x := Multiplicative.ofAdd ((D.val x - 1 : L) : L ⧸ D.Q j)
  map_one' := by simp [val_one]
  map_mul' x y := by
    rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
    congr 1
    rw [QuotientAddGroup.eq_iff_sub_mem, Submodule.mem_toAddSubgroup]
    have e : D.val ((x * y : D.filt.F j) : D.units 0) - 1 - ((D.val x - 1) + (D.val y - 1)) =
        (D.val x - 1) * (D.val y - 1) := by
      rw [Subgroup.coe_mul, val_mul]
      ring
    rw [e]
    exact D.mul_mem_lat (Nat.le_add_right _ _) (D.mem_filt.mp x.2) (D.mem_filt.mp y.2)

theorem grHom_toAdd {j : ℕ} (x : D.filt.F j) :
    (D.grHom j x).toAdd = ((D.val x - 1 : L) : L ⧸ D.Q j) := rfl

theorem grHom_eq_one_iff {j : ℕ} (x : D.filt.F j) :
    D.grHom j x = 1 ↔ (x : D.units 0) ∈ D.filt.F (j + 1) := by
  rw [← toAdd_eq_zero, grHom_toAdd, QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup,
    mem_filt]
  rfl

theorem val_coe_smul_F {j : ℕ} (σ : Gal(L/K)) (y : D.filt.F j) :
    D.val ((σ • y : D.filt.F j) : D.units 0) = σ (D.val y) := by
  rw [StableFiltration.coe_smul_F, val_smul]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension K L]
  [FiniteDimensional K L] in

theorem smul_theta_mem (j : ℕ) (c : 𝒪[K]) : c • D.π ^ (D.k + j) • D.θ ∈ D.lat (D.k + j) := by
  have : D.π ^ (D.k + j) • (1 : Gal(L/K)) D.θ ∈ D.lat (D.k + j) := Submodule.subset_span ⟨1, rfl⟩
  simpa using Submodule.smul_mem _ c this

theorem exists_mem_filt (j : ℕ) (c : 𝒪[K]) :
    ∃ y : D.units 0, y ∈ D.filt.F j ∧ D.val y = 1 + c • D.π ^ (D.k + j) • D.θ := by
  obtain ⟨w, hw, -⟩ := D.exists_unit (Nat.le_add_right _ _) (D.smul_theta_mem j c)
  have hw0 : w ∈ D.units 0 := by
    rw [mem_units, hw, add_sub_cancel_left]
    exact D.lat_antitone (Nat.le_add_right _ _) (D.smul_theta_mem j c)
  refine ⟨⟨w, hw0⟩, ?_, hw⟩
  rw [mem_filt]
  show unitVal w - 1 ∈ _
  rw [hw, add_sub_cancel_left]
  exact D.smul_theta_mem j c

theorem subsingleton_tateZero_gr (j : ℕ) : Subsingleton (TateZero Gal(L/K) (D.filt.gr j)) := by
  rw [D.filt.subsingleton_tateZero_gr_iff]
  intro x hx hinv
  obtain ⟨c, hc⟩ := (mem_normalLattice_iff D.π D.θ).mp (D.mem_filt.mp hx)
  have hdiv : ∀ σ : Gal(L/K), D.π ^ 1 ∣ c σ - c 1 := by
    intro σ
    have h1 := D.div_mem_filt_iff.mp (hinv σ)
    rw [← add_assoc] at h1
    have e : D.val (σ • x) - D.val x = D.π ^ (D.k + j) • ∑ τ, (c (σ⁻¹ * τ) - c τ) • τ D.θ := by
      rw [← smul_sum_sub_smul_sum, ← algEquiv_smul_sum, hc, val_smul, map_sub, map_one]
      ring
    rw [e] at h1
    have h2 := (smul_sum_mem_normalLattice_add_iff D.π D.θ D.irreducible.ne_zero
      D.linearIndependent (D.k + j) 1 _).mp h1 σ
    rw [inv_mul_cancel] at h2
    have := dvd_neg.mpr h2
    rwa [neg_sub] at this
  obtain ⟨y, hy, hyv⟩ := D.exists_mem_filt j (c 1)
  refine ⟨y, hy, ?_⟩
  let x' : D.filt.F j := ⟨x, hx⟩
  let y' : D.filt.F j := ⟨y, hy⟩
  have e1 : x / tateNorm Gal(L/K) (D.units 0) y =
      ((x' / tateNorm Gal(L/K) (D.filt.F j) y' : D.filt.F j) : D.units 0) := by
    rw [Subgroup.coe_div, D.filt.coe_tateNorm_F]
  rw [e1, ← grHom_eq_one_iff, map_div, div_eq_one]
  apply Multiplicative.toAdd.injective
  rw [grHom_toAdd, tateNorm_apply, map_prod, toAdd_prod]
  simp_rw [grHom_toAdd, val_coe_smul_F]
  rw [quotient_mk_sum, QuotientAddGroup.eq_iff_sub_mem, Submodule.mem_toAddSubgroup]
  have e2 : D.val x' - 1 - ∑ σ : Gal(L/K), (σ (D.val y') - 1) =
      D.π ^ (D.k + j) • ∑ σ, (c σ - c 1) • σ D.θ := by
    show D.val x - 1 - ∑ σ : Gal(L/K), (σ (D.val y) - 1) = _
    rw [← hc, hyv]
    simp only [Algebra.smul_def, map_add, map_one, map_mul, map_pow, map_sub,
      algEquiv_algebraMap_integer, add_sub_cancel_left, Finset.mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    ring
  rw [e2]
  exact (smul_sum_mem_normalLattice_add_iff D.π D.θ D.irreducible.ne_zero D.linearIndependent
    (D.k + j) 1 _).mpr hdiv

theorem subsingleton_tateNegOne_gr (j : ℕ) : Subsingleton (TateNegOne Gal(L/K) (D.filt.gr j)) := by
  rw [D.filt.subsingleton_tateNegOne_gr_iff]
  intro x hx hN
  obtain ⟨c, hc⟩ := (mem_normalLattice_iff D.π D.θ).mp (D.mem_filt.mp hx)
  let x' : D.filt.F j := ⟨x, hx⟩
  have hN' : ((tateNorm Gal(L/K) (D.filt.F j) x' : D.filt.F j) : D.units 0) ∈ D.filt.F (j + 1) := by
    rwa [D.filt.coe_tateNorm_F]
  rw [← grHom_eq_one_iff, ← toAdd_eq_zero, tateNorm_apply, map_prod, toAdd_prod] at hN'
  simp_rw [grHom_toAdd, val_coe_smul_F] at hN'
  rw [quotient_mk_sum, QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup] at hN'
  have e : ∑ σ : Gal(L/K), (σ (D.val x') - 1) =
      D.π ^ (D.k + j) • ∑ τ, (∑ σ : Gal(L/K), c (σ⁻¹ * τ)) • τ D.θ := by
    have h1 : ∀ σ : Gal(L/K), σ (D.val x') - 1 = σ (D.val x' - 1) := fun σ => by
      rw [map_sub, map_one]
    simp_rw [h1]
    show ∑ σ : Gal(L/K), σ (D.val x - 1) = _
    simp_rw [← hc, algEquiv_smul_sum, ← smul_sum]
    rw [sum_comm]
    simp_rw [sum_smul]
  rw [e] at hN'
  have hdiv := (smul_sum_mem_normalLattice_add_iff D.π D.θ D.irreducible.ne_zero
    D.linearIndependent (D.k + j) 1 _).mp hN' 1
  have hsumc : ∑ σ : Gal(L/K), c (σ⁻¹ * 1) = ∑ σ, c σ := by
    simp_rw [mul_one]
    exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)
  rw [hsumc, pow_one] at hdiv
  obtain ⟨e0, he0⟩ := hdiv
  choose m hm hmv using fun τ => D.exists_mem_filt j (c τ)
  refine ⟨m, hm, ?_⟩
  let m' : Gal(L/K) → D.filt.F j := fun τ => ⟨m τ, hm τ⟩
  have e1 : x / augMap Gal(L/K) (D.units 0) m =
      ((x' / augMap Gal(L/K) (D.filt.F j) m' : D.filt.F j) : D.units 0) := by
    rw [Subgroup.coe_div, D.filt.coe_augMap_F]
  rw [e1, ← grHom_eq_one_iff, map_div, div_eq_one]
  apply Multiplicative.toAdd.injective
  rw [grHom_toAdd, augMap_apply, map_prod, toAdd_prod]
  simp_rw [map_div, toAdd_div, grHom_toAdd, val_coe_smul_F, ← QuotientAddGroup.mk_sub]
  rw [quotient_mk_sum, QuotientAddGroup.eq_iff_sub_mem, Submodule.mem_toAddSubgroup]
  have e2 : D.val x' - 1 - ∑ τ : Gal(L/K), (τ (D.val (m' τ)) - 1 - (D.val (m' τ) - 1)) =
      e0 • D.π ^ (D.k + j + 1) • D.θ := by
    show D.val x - 1 - ∑ τ : Gal(L/K), (τ (D.val (m τ)) - 1 - (D.val (m τ) - 1)) = _
    rw [← hc]
    simp_rw [hmv]
    have he0' : ∑ τ, algebraMap 𝒪[K] L (c τ) = algebraMap 𝒪[K] L D.π * algebraMap 𝒪[K] L e0 := by
      rw [← map_sum, he0, map_mul]
    simp only [Algebra.smul_def, map_add, map_one, map_mul, map_pow,
      algEquiv_algebraMap_integer, add_sub_cancel_left, Finset.mul_sum, sum_sub_distrib]
    have h3 : ∑ τ : Gal(L/K), algebraMap 𝒪[K] L (c τ) * (algebraMap 𝒪[K] L D.π ^ (D.k + j) * D.θ) =
        (∑ τ, algebraMap 𝒪[K] L (c τ)) * (algebraMap 𝒪[K] L D.π ^ (D.k + j) * D.θ) := by
      rw [Finset.sum_mul]
    rw [h3, he0']
    ring_nf
  rw [e2]
  have : D.π ^ (D.k + j + 1) • (1 : Gal(L/K)) D.θ ∈ D.lat (D.k + j + 1) :=
    Submodule.subset_span ⟨1, rfl⟩
  simpa using Submodule.smul_mem _ e0 this

end NormalLatticeData

end Graded

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.NormalLatticeData.subsingleton_tateZero_gr
