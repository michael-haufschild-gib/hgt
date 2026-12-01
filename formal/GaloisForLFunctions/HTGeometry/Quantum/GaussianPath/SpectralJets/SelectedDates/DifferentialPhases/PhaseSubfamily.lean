import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SelectedDates.DifferentialPhases.ActionRank
import GaloisForLFunctions.HTGeometry.TranscendenceSubfamilyExtraction

/-! # Exponential phases independent of a field containing their actions -/

open Finset Set
namespace GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases
noncomputable section

/-- If n analytic actions are independent modulo constants, adjoining
their exponentials to a field of rank b containing the actions yields
at least n+1-b independent members of the original phase family. -/
theorem independent_phase_subfamily {n b : ℕ} (j : Fin n) (f : Fin n → ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) (E : IntermediateField ℂ MeroGerm)
    (hb : Algebra.trdeg ℂ E≤b) :
    let x := fun i => ofMero (f i) (hf i).meromorphicAt
    let y := fun i => ofMero (fun z => Complex.exp (f i z)) (hf i).cexp.meromorphicAt
    (∀ m : Fin n → ℤ, (∃ c : ℂ, algebraMap ℂ MeroGerm c=∑ i, m i • x i) → m=0) →
    (∀ i, x i∈E) → ∃ σ : Fin (n+1-b) → Fin n, AlgebraicIndependent E (y ∘ σ) := by
  intro x y hind hx
  let L := IntermediateField.adjoin E (range y)
  have hin (z : MeroGerm) (hz : z∈E) : z∈L := L.algebraMap_mem (⟨z,hz⟩:E)
  have h := analytic_action_rank j f hf (L.restrictScalars ℂ) hind (fun i => hin _ (hx i))
    (fun i => IntermediateField.subset_adjoin E (range y) (mem_range_self i))
  letI : FaithfulSMul E L := (faithfulSMul_iff_algebraMap_injective E L).mpr (algebraMap E L).injective
  have hsum := trdeg_add_eq ℂ E (A:=L)
  apply exists_algebraicIndependent_subfamily y
  change ((n+1-b:ℕ):Cardinal)≤Algebra.trdeg E L
  by_contra! hh
  obtain ⟨m,hm⟩ := Cardinal.lt_aleph0.mp (hh.trans Cardinal.natCast_lt_aleph0)
  rw [hm,Nat.cast_lt] at hh
  have hd : ((n+1:ℕ):Cardinal)≤(b:Cardinal)+m := calc
    _ ≤ Algebra.trdeg ℂ L := h
    _ = _ := hsum.symm
    _ ≤ _ := by rw [hm]; exact add_le_add hb le_rfl
  have hd' : n+1≤b+m := by exact_mod_cast hd
  omega

#print axioms independent_phase_subfamily
end
end GaloisForLFunctions.HTGeometry.SpectralJets.SelectedDates.DifferentialPhases
