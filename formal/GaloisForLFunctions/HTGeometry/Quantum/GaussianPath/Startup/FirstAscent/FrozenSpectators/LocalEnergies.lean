import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.SpinInterpolation

/-! # The diagonal energy mesh in a fixed spin fibre -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
noncomputable section

/-- Only terms incident to the flipped site can change the diagonal energy. -/
private theorem single_move {n : ℕ} (u : PathShell n) (x y : Fin (n+2)→Bool)
    (i : Fin (n+2)) (hxy : ∀ j, j≠i → x j=y j) :
    |pathDiagEnergy u x-pathDiagEnergy u y|≤42*‖u‖ := by
  classical
  let P (l : PathLabel n) := finitePauliMatrix (pathWord l)
  let a (l : PathLabel n) := (u l:ℂ)*(P l x x-P l y y)
  let L := pathIncidentLabels i
  have hzero (l : PathLabel n) (hl : l∉L) : a l=0 := by
    have ho : ¬pathIncident i l := fun h => hl (mem_filter.mpr ⟨mem_univ _,h⟩)
    have he : P l x x=P l y y := by
      apply prod_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j
        simp only [pathWord_none_of_not_incidentSite i l ho,boolPauliOptionEntry_none,ite_true]
      · rw [hxy j hj]
    simp only [a,he,sub_self,mul_zero]
  have he : ((pathDiagEnergy u x:ℂ)-(pathDiagEnergy u y:ℂ))=∑ l∈L, a l := by
    rw [←pathHamiltonian_diagonal_entry u x,←pathHamiltonian_diagonal_entry u y,pathHamiltonian_eq_sum]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,←sum_sub_distrib,←mul_sub]
    exact (sum_subset (subset_univ L) fun l _ hl => hzero l hl).symm
  have ha (l : PathLabel n) : ‖a l‖≤2*‖u‖ := by
    have hp : ‖P l‖=1 := CStarRing.norm_of_mem_unitary (finitePauliMatrix_mem_unitary _)
    have hb (z : Fin (n+2)→Bool) : ‖P l z z‖≤1 := (norm_entry_le_l2_opNorm (P l) z z).trans_eq hp
    have hdiff : ‖P l x x-P l y y‖≤2 :=
      (norm_sub_le ..).trans ((add_le_add (hb x) (hb y)).trans_eq (by norm_num))
    dsimp only [a]
    rw [norm_mul,Complex.norm_real,mul_comm]
    exact mul_le_mul hdiff (PiLp.norm_apply_le u l) (norm_nonneg _) (by norm_num)
  calc
    _ = ‖((pathDiagEnergy u x:ℂ)-(pathDiagEnergy u y:ℂ))‖ := by
      rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ∑ l∈L, ‖a l‖ := he ▸ norm_sum_le ..
    _ ≤ ∑ _l∈L, 2*‖u‖ := sum_le_sum fun l _ => ha l
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h : (L.card:ℝ)≤21 := by exact_mod_cast pathIncidentLabels_card i
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)

/-- On one fibre the physical diagonal energies sample an entire interval
of length twice the free longitudinal mass, with mesh at most 42‖u‖. -/
theorem fibre_energy_mesh {n : ℕ} (u : PathShell n) (S : Finset (Fin (n+2))) :
    ∃ x : Fin (n+2)→Bool, ∀ r∈Set.Icc 0 (2*∑ i∈Sᶜ, |u (.inl (i,2))|),
      ∃ z : Fin (n+2)→Bool, (∀ i∈S, z i=x i) ∧
        |pathDiagEnergy u z-(pathDiagEnergy u x+r)|≤42*‖u‖ := by
  obtain ⟨x,y,hxy,hwidth⟩ := fibre_energy_width u S
  refine ⟨x,fun r hr => fibre_intermediate _ S hxy (le_add_of_nonneg_right hr.1) ?_
    (by positivity) (single_move u)⟩
  linarith only [hwidth,hr.2]

#print axioms fibre_energy_mesh
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
