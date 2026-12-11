import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.LatticeWindows.SubgroupRanks.HighRank

/-! # A transverse minor with a nonzero integer linear coefficient -/

open Finset Matrix
namespace GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.PhysicalMinors
open KleinbockMargulis SubgroupRanks
noncomputable section

/-- Replace a pivot column by an unused column. The remaining labels
stay distinct and every replacement label is transverse. -/
private theorem replace_pivot {j k : ℕ} (hjk : j≤k) (σ : Fin j→Fin (k+1))
    (hi : Function.Injective σ) {b : Fin j} (hb : σ b=0) :
    ∃ r : Fin j→Fin k, Function.Injective r ∧ Function.update (fun t => (r t).succ) b 0=σ := by
  classical
  obtain ⟨u,hu⟩ : ∃ u : Fin (k+1), u∉univ.image σ := by
    by_contra! h
    have hh : (univ : Finset (Fin (k+1))) ⊆ univ.image σ := fun i _ => h i
    have he := (card_le_card hh).trans card_image_le
    simp only [card_univ,Fintype.card_fin] at he
    omega
  have fresh (t) : u≠σ t := fun h => hu (mem_image.mpr ⟨t,mem_univ _,h.symm⟩)
  let τ := Function.update σ b u
  have ht (t) : τ t≠0 := by
    by_cases he : t=b
    · simpa only [τ,he,Function.update_self,hb] using fresh b
    · rw [show τ t=σ t from Function.update_of_ne he ..]
      exact fun hz => he (hi (hz.trans hb.symm))
  choose r hr using fun t => Fin.exists_succ_eq.mpr (ht t)
  refine ⟨r,?_,?_⟩
  · intro i l he
    have hτ : τ i=τ l := (hr i).symm.trans ((congrArg Fin.succ he).trans (hr l))
    by_cases h₁ : i=b <;> by_cases h₂ : l=b
    · exact h₁.trans h₂.symm
    · simp only [τ,h₁,Function.update_self,Function.update_of_ne h₂] at hτ
      exact (fresh l hτ).elim
    · simp only [τ,h₂,Function.update_self,Function.update_of_ne h₁] at hτ
      exact (fresh i hτ.symm).elim
    · exact hi (by simpa only [τ,Function.update_of_ne h₁,Function.update_of_ne h₂] using hτ)
  · funext i
    by_cases he : i=b
    · simp [he,hb]
    · rw [Function.update_of_ne he,hr]
      exact Function.update_of_ne he ..

/-- Below full rank, a nonzero pivot minor gives a fixed transverse
minor that depends nontrivially on the shear parameters. -/
theorem transverse_minor {k : ℕ} (W : Submodule ℚ (Fin (k+1)→ℚ)) (hjk : latticeRank W≤k)
    (σ : Fin (latticeRank W)→Fin (k+1)) {b : Fin (latticeRank W)} (hb : σ b=0)
    (hn : plucker (latticeBasis W) σ≠0) :
    ∃ r : Fin (latticeRank W)→Fin k, Function.Injective r ∧ ∃ z : ℤ, ∃ w : Fin (latticeRank W)→ℤ,
      w b≠0 ∧ ∀ a s : ℝ, 0≤s → ∀ y : Fin k→ℝ,
        s^(latticeRank W)*|(z:ℝ)+∑ t,(w t:ℝ)*y (r t)|≤
          latticeWedgeNorm (windingLattice a (fun _=>s) y) W := by
  have hi : Function.Injective σ := by
    intro i l he
    by_contra hne
    exact hn (Matrix.det_zero_of_column_eq hne (fun _ => by simp [he]))
  obtain ⟨r,hr,hupdate⟩ := replace_pivot hjk σ hi hb
  let τ := fun t => (r t).succ
  let V := latticeBasis W
  let w := fun t => plucker V (Function.update τ t 0)
  refine ⟨r,hr,plucker V τ,w,by unfold w τ; rw [hupdate]; exact hn,?_⟩
  intro a s hs y
  have hh := le_wedgeNorm (fun i => (windingLattice a (fun _=>s) y).mulVec (intToReal (V i))) τ
  rw [scaled_plucker,shear_plucker] at hh
  simp only [τ,Fin.cons_succ,prod_const,card_univ,Fintype.card_fin,abs_mul,abs_of_nonneg (pow_nonneg hs _)] at hh
  simp_rw [mul_comm (y (r _))] at hh
  exact hh

#print axioms transverse_minor
end
end GaloisForLFunctions.HTGeometry.PrecisionReturns.LatticeWindows.PhysicalMinors
