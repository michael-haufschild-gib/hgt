import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.PhaseSubfamily

/-! # Only one independent phase can be lost by analytic retiming on a spectral line -/

open Finset Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases
open AlgebraicCurves
open private dimension_one from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.AlgebraicCurves.GermPhases
noncomputable section

private def charge {k : ℕ} (a : Fin k → MeroGerm) (m : Fin k → ℤ) := ∑ i, m i • a i

private theorem scaled_charge {k : ℕ} (τ : MeroGerm) (a : Fin k → MeroGerm) (m : Fin k → ℤ) :
    charge (fun i => τ*a i) m=τ*charge a m := by
  simp only [charge,mul_sum,zsmul_eq_mul]
  exact sum_congr rfl fun i _ => by ring

/-- For n+1 algebraic energies on a line, suppose no integral energy
sum vanishes and sums with different supports never have constant ratio.
At any nonzero analytic clock, n of the physical exponential phases are
independent even over the algebraic functions of the line parameter. -/
theorem retimed_line_phases {n : ℕ} (hn : 0<n) (a : Fin (n+1) → MeroGerm)
    (ha : ∀ i, a i∈curveField)
    (hnz : ∀ m : Fin (n+1) → ℤ, m≠0 → (∑ i, m i • a i)≠0)
    (hsep : ∀ (m l : Fin (n+1) → ℤ) (j : Fin (n+1)), m j≠0 → l j=0 → l≠0 →
      ∀ c : ℂ, (∑ i, l i • a i)≠algebraMap ℂ MeroGerm c*(∑ i, m i • a i))
    (τ : MeroGerm) (hτ : τ≠0) (f : Fin (n+1) → ℂ → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) 0)
    (hx : ∀ i, ofMero (f i) (hf i).meromorphicAt=τ*a i) :
    ∃ σ : Fin n → Fin (n+1), AlgebraicIndependent curveField
      (fun j => ofMero (fun z => Complex.exp (f (σ j) z)) (hf (σ j)).cexp.meromorphicAt) := by
  classical
  let x (i : Fin (n+1)) := ofMero (f i) (hf i).meromorphicAt
  have hchg (m) : charge x m=τ*charge a m := by
    rw [show x=fun i => τ*a i from funext hx,scaled_charge]
  by_cases hall : ∀ m : Fin (n+1) → ℤ, (∃ c : ℂ, algebraMap ℂ MeroGerm c=charge x m) → m=0
  · let L := IntermediateField.adjoin curveField (range fun _ : Fin 1 => τ)
    let E := L.restrictScalars ℂ
    letI : FaithfulSMul curveField L :=
      (faithfulSMul_iff_algebraMap_injective curveField L).mpr (algebraMap curveField L).injective
    have hL : Algebra.trdeg curveField L≤1 := by
      simpa only [Cardinal.mk_fin,Nat.cast_one] using
        trdeg_intermediateFieldAdjoin_range_le (F:=curveField) (fun _ : Fin 1 => τ)
    have hE : Algebra.trdeg ℂ E≤(2:ℕ) := calc
      _ = Algebra.trdeg ℂ curveField+Algebra.trdeg curveField L := (trdeg_add_eq ℂ curveField (A:=L)).symm
      _ ≤ 1+1 := add_le_add dimension_one.le hL
      _ = _ := by norm_num
    have ht : τ∈L := IntermediateField.subset_adjoin _ _ (mem_range_self (0:Fin 1))
    have he (i) : x i∈E := by
      rw [show x i=τ*a i from hx i]
      exact L.mul_mem ht (L.algebraMap_mem (⟨a i,ha i⟩:curveField))
    obtain ⟨σ,hσ⟩ := independent_phase_subfamily (0:Fin (n+1)) f hf E hE hall he
    change AlgebraicIndependent L _ at hσ
    refine ⟨σ,algebraicIndependent_iff.mpr ?_⟩
    intro p hp
    let φ := algebraMap curveField L
    apply MvPolynomial.map_injective φ φ.injective
    rw [map_zero]
    apply algebraicIndependent_iff.mp hσ
    change MvPolynomial.eval₂ L.subtype _ (p.map φ)=0
    rw [MvPolynomial.eval₂_map]
    exact hp
  · push Not at hall
    obtain ⟨m,⟨c,hc⟩,hm⟩ := hall
    obtain ⟨j,hj⟩ : ∃ j, m j≠0 := by simpa only [Function.ne_iff,Pi.zero_apply] using hm
    have heq := hc.trans (hchg m)
    have hcm : charge a m≠0 := hnz m hm
    have hcn : algebraMap ℂ MeroGerm c≠0 := heq ▸ mul_ne_zero hτ hcm
    have hτF : τ∈curveField := by
      rw [show τ=algebraMap ℂ MeroGerm c/charge a m from (eq_div_iff hcm).mpr heq.symm]
      exact curveField.div_mem (curveField.algebraMap_mem _) (curveField.sum_mem fun i _ => curveField.zsmul_mem (ha i) _)
    let g := fun k => f (j.succAbove k)
    let hg := fun k => hf (j.succAbove k)
    have hind (l : Fin n → ℤ) (hl : ∃ d : ℂ, algebraMap ℂ MeroGerm d=∑ i, l i • x (j.succAbove i)) :
        l=0 := by
      by_contra hne
      obtain ⟨d,hd⟩ := hl
      let b : Fin (n+1) → ℤ := j.insertNth 0 l
      have hb : b≠0 := by
        intro hz
        apply hne
        funext i
        simpa only [b,Fin.insertNth_apply_succAbove,Pi.zero_apply] using congrFun hz (j.succAbove i)
      have hv : charge x b=algebraMap ℂ MeroGerm d := by
        rw [charge,Fin.sum_univ_succAbove _ j]
        simpa only [b,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,zero_smul,zero_add] using hd.symm
      apply hsep m b j hj (Fin.insertNth_apply_same ..) hb (d/c)
      change charge a b=algebraMap ℂ MeroGerm (d/c)*charge a m
      apply mul_left_cancel₀ hτ
      rw [←hchg,hv,map_div₀,mul_left_comm τ,←heq,div_mul_cancel₀ _ hcn]
    obtain ⟨σ,hσ⟩ := independent_phase_subfamily (⟨0,hn⟩:Fin n) g hg curveField
      (b:=1) (by simpa using dimension_one.le) hind (fun i => by
        change ofMero (f (j.succAbove i)) _∈curveField
        rw [hx]
        exact curveField.mul_mem hτF (ha (j.succAbove i)))
    exact ⟨j.succAbove ∘ σ,hσ⟩

#print axioms retimed_line_phases
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases
