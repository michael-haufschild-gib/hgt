import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.BondSamples

/-! # Joint small-box misses on an arbitrary set of physical buffers -/

open Set Finset MeasureTheory ProbabilityTheory Real
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
open private candidate_injective from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.BondSamples
noncomputable section
local instance : IsProbabilityMeasure pathPauliDisorderLaw := by unfold pathPauliDisorderLaw; infer_instance

/-- A buffer misses when every candidate bond has a coordinate outside the box. -/
def misses (N b : ℕ) (w : ℝ) : Set PathPauliDisorder :=
  {ω | ∀ j : Fin N, (fun k => ω (candidateIndex (3*N*b) (j,k)))∉weakBond w}

/-- The candidates in r specified buffers cost the full rN-fold miss
probability, regardless of their locations in the prefix. -/
theorem subset_miss_tail {q N : ℕ} (T : Finset (Fin q)) {w : ℝ} (hw : w∈Icc (0:ℝ) 1) :
    pathPauliDisorderLaw.real (⋂ i∈T, misses N i.val w)≤
      exp (-((T.card:ℝ)*N)*(2*gaussianDensityFloor*w)^9) := by
  classical
  let J := T × Fin N
  let e := Fintype.equivFin J
  let f : J→Fin (q*N) := fun p => finProdFinEquiv (p.1.val,p.2)
  have hf : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have hh := finProdFinEquiv.injective h
    exact Prod.ext (Subtype.ext (Prod.mk.inj hh).1) (Prod.mk.inj hh).2
  let g (p : Fin (Fintype.card J)×Fin 9) := candidateIndex 0 (f (e.symm p.1),p.2)
  have hg : Function.Injective g := by
    intro p r h
    have hh := candidate_injective 0 (q*N) h
    exact Prod.ext (e.symm.injective (hf (Prod.mk.inj hh).1)) (Prod.mk.inj hh).2
  have hidx (i : T) (j : Fin N) (k : Fin 9) :
      g (e (i,j),k)=candidateIndex (3*N*i.val.val) (j,k) := by
    simp only [g,e.symm_apply_apply]
    apply Prod.ext
    · change 0+3*(j.val+N*i.val.val)=3*N*i.val.val+3*j.val
      ring
    · rfl
  let E := Set.univ.pi fun _ : Fin (Fintype.card J) => (weakBond w)ᶜ
  let F := fun (ω : PathPauliDisorder) i k => ω (g (i,k))
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun _ => (weakBond_measurable w).compl
  have hsub : (⋂ i∈T, misses N i.val w) ⊆ F ⁻¹' E := by
    intro ω hω
    apply Set.mem_univ_pi.mpr
    intro p
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective p
    change (fun k => ω (g (e (i,j),k)))∉weakBond w
    simp only [hidx]
    exact (Set.mem_iInter.mp (Set.mem_iInter.mp hω i.val) i.property) j
  have hp := SpanningDensity.FixedHorizon.disjoint_window_law (gaussianReal 0 1) g hg
  simp only [Measure.infinitePi_eq_pi] at hp
  have he := hp.measureReal_preimage hE.nullMeasurableSet
  apply (measureReal_mono (μ:=pathPauliDisorderLaw) hsub (measure_ne_top _ _)).trans
  rw [show pathPauliDisorderLaw.real (F ⁻¹' E)=_ from he]
  have h := buffer_miss_bound (Fintype.card J) hw.1 hw.2
  simpa only [J,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.cast_mul] using h

/-- Choosing the radius from the size of the proposed set of misses lets
all subsets share one Gaussian exponent; the union costs at most 2^q. -/
theorem uniform_subset_miss_tail {q N : ℕ} (w : ℕ→ℝ) (B : ℝ)
    (hw : ∀ T : Finset (Fin q), T.Nonempty → w T.card∈Icc (0:ℝ) 1)
    (hB : ∀ T : Finset (Fin q), T.Nonempty → B≤((T.card:ℝ)*N)*(2*gaussianDensityFloor*w T.card)^9) :
    pathPauliDisorderLaw.real (⋃ T : Finset (Fin q), {ω | T.Nonempty ∧ ∀ i∈T, ω∈misses N i.val (w T.card)})
      ≤ (2:ℝ)^q*exp (-B) := by
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _T : Finset (Fin q), exp (-B) := by
      refine Finset.sum_le_sum fun T _ => ?_
      by_cases hn : T.Nonempty
      · have h := subset_miss_tail (N:=N) T (hw T hn)
        have hsub : {ω | T.Nonempty ∧ ∀ i∈T, ω∈misses N i.val (w T.card)} ⊆
            ⋂ i∈T, misses N i.val (w T.card) := fun _ hω =>
          Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr (hω.2 i)
        exact (measureReal_mono (μ:=pathPauliDisorderLaw) hsub (measure_ne_top _ _)).trans
          (h.trans (exp_le_exp.mpr (by linarith only [hB T hn])))
      · simp [hn,(exp_pos (-B)).le]
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

#print axioms uniform_subset_miss_tail
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
