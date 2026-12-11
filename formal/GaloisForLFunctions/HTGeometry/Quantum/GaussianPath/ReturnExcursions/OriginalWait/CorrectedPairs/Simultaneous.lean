import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.CorrectedPairs.CircuitField

/-! # How many circuit-corrected pair clocks can coincide? -/
open Finset MeasureTheory
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
open SpectralJets.SelectedDates.AlgebraicCurves.SingleHarmonics.CircuitWindings
noncomputable section

/-- The positive pairs with equal readings, counting each unordered pair once. -/
def ties {I : Type*} [Fintype I] (w : I→ℝ) (q : I→ℂ) : Finset (I×I) :=
  univ.filter fun p => w p.2<w p.1 ∧ q p.1=q p.2

private theorem count_ties {I : Type*} [Fintype I] (w : I→ℝ) (q : I→ℂ) {L : ℕ}
    (hl : Fintype.card I ≤ L+(univ.image q).card) :
    2*(ties w q).card≤L*(L+1) := by
  classical
  let S := univ.image q
  let F (v : ℂ) := univ.filter fun i => q i=v
  let d (v : ℂ) := (F v).card-1
  have hF (v) (hv : v∈S) : d v+1=(F v).card := by
    obtain ⟨i,_,hi⟩ := mem_image.mp hv
    have hpos := card_pos.mpr (show (F v).Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    dsimp only [d]; omega
  have hsum : (∑ v∈S, d v)+S.card=Fintype.card I := by
    calc _ = ∑ v∈S, (d v+1) := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
         _ = ∑ v∈S, (F v).card := sum_congr rfl hF
         _ = _ := (card_eq_sum_card_image q univ).symm.trans card_univ
  have hL : ∑ v∈S, d v≤L := by change Fintype.card I≤L+S.card at hl; omega
  let A := ties w q
  let B := A.image Prod.swap
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    rintro p hp hB
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hB
    exact (mem_filter.mp hp).2.1.not_gt (mem_filter.mp hz).2.1
  have sub (p : I×I) (he : q p.1=q p.2) (hne : p.1≠p.2) :
      p∈S.biUnion (fun v => (F v).offDiag) :=
    mem_biUnion.mpr ⟨q p.1,mem_image_of_mem _ (mem_univ _),mem_offDiag.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,he.symm⟩,hne⟩⟩
  have hsub : A∪B ⊆ S.biUnion (fun v => (F v).offDiag) := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · have h := (mem_filter.mp hp).2
      exact sub p h.2 (fun he => h.1.ne' (congrArg w he))
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
      have h := (mem_filter.mp hz).2
      exact sub _ h.2.symm (fun he => h.1.ne (congrArg w he))
  have hcard := (card_le_card hsub).trans card_biUnion_le
  dsimp only [B] at hcard
  rw [card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective] at hcard
  calc
    2*A.card ≤ ∑ v∈S, (F v).offDiag.card := by omega
    _ ≤ ∑ v∈S, d v*(L+1) := by
      apply sum_le_sum
      intro v hv
      have hdv := (single_le_sum (s:=S) (fun x _ => Nat.zero_le (d x)) hv).trans hL
      rw [offDiag_card]
      have hfv := hF v hv
      have heq : (F v).card*(F v).card-(F v).card=d v*(F v).card := by
        rw [show d v=(F v).card-1 from rfl,Nat.sub_mul,Nat.one_mul]
      exact heq.le.trans (Nat.mul_le_mul_left _ (by omega))
    _ ≤ _ := by rw [←sum_mul]; exact Nat.mul_le_mul_right _ hL

/-- For each physical circuit, at every nonzero time, even equal or opposite
corrected phases give at most (16s+1)(16s+2)/2 distinct faster pairs. -/
theorem gaussian_corrected_pair_collisions :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ, let N := k+3
      let H : selfAdjoint (PrecisionReturns.Register N) :=
        ⟨pathHamiltonian (pathPauliDisorderShell ω (k+1)),isSelfAdjoint_pathHamiltonian _⟩
      let E := H.2.isHermitian.eigenvalues
      ∀ t : ℝ, t≠0 → ∀ C : TwoQubitCircuit N,
        let q (i : Fin N→Bool) := anchorPhase E i t/unitPhase (lineValue H C i)
        let L := 16*C.gateCount+1
        2*(ties (fun i => -E i) (fun i => q i^2)).card≤L*(L+1) := by
  filter_upwards [gaussian_corrected_phase_rank] with ω hw k
  intro N H E t ht C q L
  apply count_ties
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using hw k t ht C

#print axioms gaussian_corrected_pair_collisions
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.CorrectedPairs
