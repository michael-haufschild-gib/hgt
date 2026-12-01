import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.NormalBasisPrincipalUnits
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.StableTateFiltration

/-! The filtration of deep normal-basis principal units is complete and separated. -/

noncomputable section

namespace GroundTheory.LocalField

open ValuativeRel Finset

section Units

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]

namespace NormalLatticeData

variable (D : NormalLatticeData K L)

theorem units_zero_stable :
    ∀ σ : Gal(L/K), ∀ u ∈ D.units 0, ∃ w ∈ D.units 0, unitVal w = σ (unitVal u) :=
  fun σ _ hu => D.exists_mem_units_eq 0 σ hu

@[instance_reducible]
def action : MulDistribMulAction Gal(L/K) (D.units 0) :=
  stableUnitsAction (D.units 0) D.units_zero_stable

attribute [local instance] action

abbrev val (x : D.units 0) : L := unitVal (x : 𝒪[L]ˣ)

theorem val_injective : Function.Injective D.val :=
  fun _ _ h => Subtype.ext (unitVal_injective h)

theorem val_one : D.val 1 = 1 := by simp [val, unitVal]

theorem val_mul (x y : D.units 0) : D.val (x * y) = D.val x * D.val y := by
  simp [val, unitVal]

theorem val_mul_val_inv (x : D.units 0) : D.val x * D.val x⁻¹ = 1 := by
  rw [← val_mul, mul_inv_cancel, val_one]

theorem val_smul (σ : Gal(L/K)) (x : D.units 0) : D.val (σ • x) = σ (D.val x) :=
  unitVal_smul (D.units 0) D.units_zero_stable σ x

theorem val_sub_one_mem (x : D.units 0) : D.val x - 1 ∈ D.lat D.k := x.2

theorem val_mul_mem (x : D.units 0) {t : ℕ} {z : L} (hz : z ∈ D.lat t) : D.val x * z ∈ D.lat t := by
  have e : D.val x * z = z + (D.val x - 1) * z := by ring
  rw [e]
  exact add_mem hz (D.lat_antitone (Nat.le_succ t) (D.mul_mem_lat le_rfl (D.val_sub_one_mem x) hz))

def filt : StableFiltration Gal(L/K) (D.units 0) where
  F j := (D.units j).subgroupOf (D.units 0)
  antitone := fun _ _ h _ hx => D.units_antitone h hx
  smul_mem j σ {x} hx := by
    show D.val (σ • x) - 1 ∈ D.lat (D.k + j)
    rw [val_smul, ← map_one σ, ← map_sub]
    exact algEquiv_mem_normalLattice _ _ σ hx

theorem mem_filt {j : ℕ} {x : D.units 0} : x ∈ D.filt.F j ↔ D.val x - 1 ∈ D.lat (D.k + j) :=
  Iff.rfl

theorem filt_zero : D.filt.F 0 = ⊤ := Subgroup.subgroupOf_self _

theorem div_mem_filt_iff {j : ℕ} {x y : D.units 0} :
    x / y ∈ D.filt.F j ↔ D.val x - D.val y ∈ D.lat (D.k + j) := by
  rw [mem_filt]
  have e1 : D.val (x / y) - 1 = D.val y⁻¹ * (D.val x - D.val y) := by
    rw [div_eq_mul_inv, val_mul]
    linear_combination D.val_mul_val_inv y
  have e2 : D.val x - D.val y = D.val y * (D.val (x / y) - 1) := by
    rw [div_eq_mul_inv, val_mul]
    linear_combination (-D.val x) * D.val_mul_val_inv y
  constructor
  · intro h
    rw [e2]
    exact D.val_mul_mem y h
  · intro h
    rw [e1]
    exact D.val_mul_mem y⁻¹ h

theorem filt_complete : FiltrationComplete D.filt.F := by
  intro x hx
  obtain ⟨z, hz, hlim⟩ := exists_limit_normalLattice D.π D.θ D.irreducible D.linearIndependent
    (s := D.k) (fun n => D.val (x n) - 1) (fun n => D.val_sub_one_mem (x n)) (fun N => by
      obtain ⟨M, hM⟩ := hx N
      refine ⟨M, fun m hm n hn => ?_⟩
      have := D.div_mem_filt_iff.mp (hM m hm n hn)
      rwa [sub_sub_sub_cancel_right])
  obtain ⟨w, hw, -⟩ := D.exists_unit le_rfl hz
  have hw0 : w ∈ D.units 0 := by
    rw [mem_units, hw, add_sub_cancel_left]
    exact hz
  refine ⟨⟨w, hw0⟩, fun N => ?_⟩
  obtain ⟨M, hM⟩ := hlim N
  refine ⟨M, fun n hn => D.div_mem_filt_iff.mpr ?_⟩
  have e : D.val (x n) - D.val ⟨w, hw0⟩ = (D.val (x n) - 1) - z := by
    simp only [val, hw]
    ring
  rw [e]
  exact hM n hn

theorem filt_separated : FiltrationSeparated D.filt.F := by
  intro x hx
  have h0 : D.val x - 1 = 0 := eq_zero_of_forall_mem_normalLattice D.π D.θ D.irreducible
    D.linearIndependent (s := D.k) fun N => hx N
  exact D.val_injective (by rw [val_one]; exact sub_eq_zero.mp h0)

end NormalLatticeData

end Units

end GroundTheory.LocalField

#print axioms GroundTheory.LocalField.NormalLatticeData.filt_complete
