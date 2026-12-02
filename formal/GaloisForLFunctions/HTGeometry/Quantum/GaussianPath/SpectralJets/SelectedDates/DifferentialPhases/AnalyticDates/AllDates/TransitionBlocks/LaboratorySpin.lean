import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.AnalyticDates.AllDates.TransitionBlocks.GeneratorWitness

/-! # Transfer between both sectors of every laboratory spin -/

open Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
noncomputable section

/-- A computational configuration with one prescribed spin. -/
def sector {N : ℕ} (v : Fin (N+1)) (b : Bool) (j : Fin (2^N)) : Fin (N+1) → Bool :=
  v.insertNth (α:=fun _ => Bool) b ((qubitConfigFin N).symm j)

private theorem separated {N : ℕ} (v : Fin (N+1)) (b : Bool) (i j : Fin (2^N)) :
    sector v b i ≠ sector v (!b) j := by
  intro h
  have hh := congrFun h v
  cases b <;> simp [sector] at hh

private theorem x_block {N : ℕ} (v : Fin (N+1)) (b : Bool) :
    (finitePauliMatrix (fun w => if w=v then some (0:Fin 3) else none)).submatrix
      (sector v b) (sector v (!b))=1 := by
  ext i j
  change (∏ w, boolPauliOptionEntry _ (sector v b i w,sector v (!b) j w))=_
  by_cases h : i=j
  · subst j
    rw [Matrix.one_apply_eq]
    apply prod_eq_one
    intro w _
    by_cases he : w=v
    · subst w
      cases b <;> simp [sector,Fin.insertNth_apply_same,boolPauliOptionEntry,boolPauliOption,finiteQubitPauli]
    · obtain ⟨q,rfl⟩ := Fin.exists_succAbove_eq he
      rw [if_neg (Fin.succAbove_ne v q)]
      change (1 : Matrix Bool Bool ℂ) (sector v b i (v.succAbove q)) (sector v (!b) i (v.succAbove q))=1
      have hs (d : Bool) : sector v d i (v.succAbove q)=(qubitConfigFin N).symm i q :=
        Fin.insertNth_apply_succAbove (α:=fun _ => Bool) v d ((qubitConfigFin N).symm i) q
      exact (congrArg₂ (fun r s : Bool => (1 : Matrix Bool Bool ℂ) r s) (hs b) (hs (!b))).trans
        (Matrix.one_apply_eq (α:=ℂ) _)
  · rw [Matrix.one_apply_ne h]
    have hn : (qubitConfigFin N).symm i≠(qubitConfigFin N).symm j := (qubitConfigFin N).symm.injective.ne h
    obtain ⟨q,hq⟩ := Function.ne_iff.mp hn
    apply prod_eq_zero (mem_univ (v.succAbove q))
    simp [sector,boolPauliOptionEntry,boolPauliOption,Fin.succAbove_ne,hq]

private theorem onsite_witness (n : ℕ) (v : Fin (n+2)) (b : Bool) :
    ∃ u : PathShell n, ((pathHamiltonian u+Complex.I • 1).submatrix (sector v b) (sector v (!b))).det≠0 := by
  let l : PathLabel n := .inl (v,0)
  let u : PathShell n := WithLp.toLp 2 fun q => if q=l then 1 else 0
  have hp : pathHamiltonian u=finitePauliMatrix (onsiteWord v 0) := by
    rw [pathHamiltonian_eq_sum]
    change (∑ q : PathLabel n, (((if q=l then 1 else 0:ℝ):ℂ) • finitePauliMatrix (pathWord q)))=_
    simp only [apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,ite_smul,one_smul,zero_smul,
      sum_ite_eq',mem_univ,if_true]
    rfl
  have hm : (pathHamiltonian u+Complex.I • 1).submatrix (sector v b) (sector v (!b))=1 := by
    ext i j
    rw [hp,Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne (separated v b i j),smul_zero,add_zero]
    exact congrFun (congrFun (x_block v b) i) j
  exact ⟨u,by rw [hm,Matrix.det_one]; exact one_ne_zero⟩

/-- At every nonzero date, all but at most one independent incoming
direction transfer across each spin cut. This includes the original
crossing and any subsequent nonzero-time scalar recurrence. -/
theorem gaussian_all_date_spin_transfer :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, ∀ t : ℝ, t≠0 →
      ∀ (v : Fin (k+3)) (b : Bool), 2^(k+2) ≤
        ((unitaryEvolution (pathHamiltonian (pathPauliDisorderShell ω (k+1))) t).submatrix
          (sector v b) (sector v (!b))).rank+1 := by
  filter_upwards [gaussian_all_date_generator_blocks] with ω hh k t ht v b
  exact hh k _ _ _ (onsite_witness (k+1) v b) t ht

#print axioms gaussian_all_date_spin_transfer
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.TransitionBlocks
