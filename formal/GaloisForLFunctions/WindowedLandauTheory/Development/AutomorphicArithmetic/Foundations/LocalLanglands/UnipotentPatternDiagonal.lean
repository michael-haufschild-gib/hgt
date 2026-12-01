import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.UnipotentPatternIntegralBox
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalCartanContraction

/-! Diagonal conjugation preserves a patterned unipotent group and scales
each free entry by the ratio of the two corresponding diagonal entries. -/

noncomputable section

open Matrix ValuativeRel
open scoped ValuativeRel

namespace GlobalTheory.GLp

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ} {b : Fin n → ℕ} {T : Fin n → Fin n → Prop} [DecidableRel T]
    (hT : ∀ i j, T i j → b i < b j)
    {U : Subgroup (GL (Fin n) K)} (hU : IsPatternGroup (F := K) (T := T) U)

include hT in
theorem patCoord_conj_localDiagPow (a : Fin n → ℤ) (u : GL (Fin n) K) (p : PatIdx T) :
    patCoord T (localDiagPow K a * u * (localDiagPow K a)⁻¹) p =
      localUniformizer K ^ (a p.val.1 - a p.val.2) * patCoord T u p := by
  have h := localDiagPow_conj_sub_apply K a u p.val.1 p.val.2
  simpa only [patCoord, Matrix.sub_apply, Matrix.one_apply_ne (ne_of_pat hT p.2), sub_zero] using h

include hU in
theorem conj_localDiagPow_mem_pattern (a : Fin n → ℤ) {u : GL (Fin n) K} (hu : u ∈ U) :
    localDiagPow K a * u * (localDiagPow K a)⁻¹ ∈ U := by
  apply (hU _).2
  intro i j hij
  have h := localDiagPow_conj_sub_apply K a u i j
  simp only [Matrix.sub_apply, (hU u).1 hu i j hij, sub_self, mul_zero] at h
  exact sub_eq_zero.mp h

include hU in
theorem map_conj_localDiagPow_pattern (a : Fin n → ℤ) :
    U.map (MulAut.conj (localDiagPow K a)).toMonoidHom = U := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact conj_localDiagPow_mem_pattern hU a hv
  · intro hu
    let d := localDiagPow K a
    refine ⟨d⁻¹ * u * d, ?_, ?_⟩
    · have hx := conj_localDiagPow_mem_pattern hU (-a) hu
      rw [localDiagPow_neg, inv_inv] at hx
      exact hx
    · change d * (d⁻¹ * u * d) * d⁻¹ = u
      group

include hU in
theorem isClosed_patternGroup : IsClosed (U : Set (GL (Fin n) K)) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : T0Space K := ValuedRing.separated (Γ₀ := ValueGroupWithZero K)
  have he : (U : Set (GL (Fin n) K)) =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : ¬ T i j, {g : GL (Fin n) K | g.val i j = (1 : Matrix _ _ K) i j} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe, hU]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

theorem isOpen_localIntegralGL : IsOpen (localIntegralGL (n := Fin n) K : Set (GL (Fin n) K)) := by
  let J (i j : Fin n) : Set (GL (Fin n) K) := {g | g.val i j ∈ 𝒪[K]}
  have hJ (i j : Fin n) : IsOpen (J i j) :=
    (valuation K).isOpen_valuationSubring.preimage (Units.continuous_val.matrix_elem i j)
  let E := ⋂ i, ⋂ j, J i j
  have hE : IsOpen E := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hJ i)
  have he : (localIntegralGL (n := Fin n) K : Set (GL (Fin n) K)) = E ∩ Inv.inv ⁻¹' E := by
    ext g
    simp only [E, J, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_setOf_eq]
    <;> rfl
  rw [he]
  exact hE.inter (hE.preimage continuous_inv)

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.map_conj_localDiagPow_pattern
