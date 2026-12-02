import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.ColumnVariance
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.Intertwiner

/-! # Operator leakage out of a fixed exterior spin configuration -/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
noncomputable section
private abbrev Bits (K : ℕ) := Fin K→Bool
variable {n : ℕ}

/-- Coordinates in the sheet have the prescribed values on all frozen sites. -/
def sheet {K : ℕ} (F : Finset (Fin K)) (b : Bits K) : Finset (Bits K) :=
  univ.filter fun x => ∀ i∈F, x i=b i

/-- Even for an arbitrary coherent state of the free register, the
squared outgoing amplitude is at most 21 times the total squared
coefficient norm. Each outgoing row differs at a frozen site, so only
the Pauli terms incident to that site can contribute to that row. -/
theorem sheet_leakage (u : PathShell n) (F : Finset (Fin (n+2))) (b : Bits (n+2))
    (v : EuclideanSpace ℂ (Bits (n+2))) (hv : ∀ x∉sheet F b, v x=0) :
    ∑ y∈(sheet F b)ᶜ, ‖(pathHamiltonian u *ᵥ v.ofLp) y‖^2≤21*‖u‖^2*‖v‖^2 := by
  classical
  let P (l : PathLabel n) := finitePauliMatrix (pathWord l)
  let a (l : PathLabel n) (y : Bits (n+2)) := (u l:ℂ)*(P l *ᵥ v.ofLp) y
  have hsum (y : Bits (n+2)) : (pathHamiltonian u *ᵥ v.ofLp) y=∑ l, a l y := by
    rw [pathHamiltonian_eq_sum,Matrix.sum_mulVec,Finset.sum_apply]
    simp only [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,a,P]
  have hrow (y : Bits (n+2)) (hy : y∈(sheet F b)ᶜ) :
      ‖(pathHamiltonian u *ᵥ v.ofLp) y‖^2≤21*∑ l : PathLabel n, ‖a l y‖^2 := by
    have hf : ¬∀ i∈F, y i=b i := by simpa [sheet] using hy
    push Not at hf
    obtain ⟨i,hi,hneq⟩ := hf
    let L := pathIncidentLabels i
    have hz (l : PathLabel n) (hl : l∉L) : a l y=0 := by
      have hinc : ¬pathIncident i l := fun h => hl (mem_filter.mpr ⟨mem_univ _,h⟩)
      have he : (P l *ᵥ v.ofLp) y=0 := by
        apply sum_eq_zero
        intro x _
        by_cases hx : x∈sheet F b
        · have hxi := (mem_filter.mp hx).2 i hi
          have hzero : P l y x=0 := by
            apply prod_eq_zero (mem_univ i)
            rw [pathWord_none_of_not_incidentSite i l hinc,boolPauliOptionEntry_none,if_neg (hxi ▸ hneq)]
          exact mul_eq_zero_of_left hzero _
        · simp only [show v.ofLp x=0 from hv x hx,mul_zero]
      simp only [a,he,mul_zero]
    rw [hsum,←sum_subset (subset_univ L) (fun l _ hl => hz l hl)]
    calc
      _ ≤ (∑ l∈L, ‖a l y‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2
      _ ≤ (L.card:ℝ)*∑ l∈L, ‖a l y‖^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul (by exact_mod_cast pathIncidentLabels_card i)
        (sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun _ _ _ => sq_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have hcol (l : PathLabel n) : ∑ y∈(sheet F b)ᶜ, ‖a l y‖^2≤(u l)^2*‖v‖^2 := by
    have hnorm := Matrix.l2_opNorm_mulVec (P l) v
    rw [show ‖P l‖=1 from CStarRing.norm_of_mem_unitary (finitePauliMatrix_mem_unitary _),one_mul] at hnorm
    let z : EuclideanSpace ℂ (Bits (n+2)) := WithLp.toLp 2 ((P l) *ᵥ v.ofLp)
    have hlen : ∑ y, ‖(P l *ᵥ v.ofLp) y‖^2≤‖v‖^2 :=
      (EuclideanSpace.norm_sq_eq z).symm.le.trans (pow_le_pow_left₀ (norm_nonneg z) hnorm 2)
    have hb := (sum_le_sum_of_subset_of_nonneg (subset_univ (sheet F b)ᶜ)
      (fun y _ _ => sq_nonneg ‖(P l *ᵥ v.ofLp) y‖)).trans hlen
    simpa only [a,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,←mul_sum] using
      mul_le_mul_of_nonneg_left hb (sq_nonneg (u l))
  calc
    _ ≤ ∑ y∈(sheet F b)ᶜ, 21*∑ l : PathLabel n, ‖a l y‖^2 := sum_le_sum hrow
    _ = 21*∑ l, ∑ y∈(sheet F b)ᶜ, ‖a l y‖^2 := by rw [←mul_sum,sum_comm]
    _ ≤ 21*∑ l, (u l)^2*‖v‖^2 := mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => hcol l) (by norm_num)
    _ = _ := by rw [←sum_mul,EuclideanSpace.real_norm_sq_eq]; ring

#print axioms sheet_leakage
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
