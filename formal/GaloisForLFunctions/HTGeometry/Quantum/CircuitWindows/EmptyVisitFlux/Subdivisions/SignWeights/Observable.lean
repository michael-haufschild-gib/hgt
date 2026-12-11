import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.EntrySigns

/-! # Observed spectral signs at half-times of scalar entries -/

open Matrix Filter MeasureTheory Set Topology
open scoped Classical Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
open SharpOccupation
noncomputable section

/-- Membership is tested directly on the half-time unitary. -/
def midpointSignShare {K d : ℕ} (H : selfAdjoint (Register K))
    (e : (Fin K → Bool) ≃ Fin (d+1)) (B : Finset (Fin d → Bool)) (F : Finset ℝ) : ℝ :=
  ((F.filter fun t => ∃ x ∈ B, ∃ z : ℂ, ‖z‖=1 ∧ ‖unitaryEvolution H.val (t/2) -
    z • anchoredSpectralBooleanReflection e H.2.isHermitian.eigenvectorUnitary x‖ ≤ 1/5).card:ℝ)/F.card

/-- For any collection of sign patterns, the fraction observed among all
distinct scalar entries is its uniform fraction of the anchored sign cube. -/
theorem midpoint_sign_share {K d : ℕ} (H : selfAdjoint (Register K))
    (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues)
    (e : (Fin K → Bool) ≃ Fin (d+1)) [Nontrivial (Fin K → Bool)] (B : Finset (Fin d → Bool)) :
    let E := fun l => -H.2.isHermitian.eigenvalues l
    Tendsto (fun T : ℝ => midpointSignShare H e B (entryDates E (physicalArc (1/10)) T))
      atTop (𝓝 ((B.card:ℝ)/(2:ℝ)^d)) := by
  classical
  intro E
  let F := entryDates E (physicalArc (1/10))
  let V := H.2.isHermitian.eigenvectorUnitary
  let C (Y : Finset (Fin d → Bool)) (T : ℝ) := (F T).filter fun t =>
    ∃ x ∈ Y, ∃ z : ℂ, ‖z‖=1 ∧ ‖unitaryEvolution H.val (t/2) -
      z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/5
  choose A ha hs hl using all_entry_sign_family H hi e
  let w (Y : Finset (Fin d → Bool)) (T : ℝ) := ∑ x ∈ Y, ((A x T).card:ℝ)/(F T).card
  have hlim (Y) : Tendsto (w Y) atTop (𝓝 ((Y.card:ℝ)/(2:ℝ)^d)) := by
    simpa only [w,Finset.sum_const,nsmul_eq_mul,mul_one_div] using tendsto_finsetSum Y (fun x _ => hl x)
  have hlow (Y T) : w Y T ≤ midpointSignShare H e Y (F T) := by
    have hsub : Y.biUnion (fun x => A x T) ⊆ C Y T := by
      intro t ht
      obtain ⟨x,hx,ht⟩ := Finset.mem_biUnion.mp ht
      exact Finset.mem_filter.mpr ⟨ha x T ht,x,hx,hs x T t ht⟩
    have hdis : (↑Y : Set (Fin d → Bool)).PairwiseDisjoint (fun x => A x T) := by
      intro x _ y _ hn
      apply Finset.disjoint_left.mpr
      intro t ht hu
      obtain ⟨z,hz,h1⟩ := hs x T t ht
      obtain ⟨v,hv,h2⟩ := hs y T t hu
      exact hn (same_sign_of_common_midpoint e V _ x y z v hz hv h1 h2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdis] at hc
    dsimp only [w]
    rw [←Finset.sum_div,←Nat.cast_sum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)
  have hupper (T) : midpointSignShare H e B (F T) ≤ 1-w Bᶜ T := by
    have hdis : Disjoint (C B T) (C Bᶜ T) := by
      apply Finset.disjoint_left.mpr
      intro t h₁ h₂
      obtain ⟨x,hx,z,hz,h1⟩ := (Finset.mem_filter.mp h₁).2
      obtain ⟨y,hy,v,hv,h2⟩ := (Finset.mem_filter.mp h₂).2
      exact (Finset.mem_compl.mp hy) ((same_sign_of_common_midpoint e V _ x y z v hz hv h1 h2) ▸ hx)
    have hc := Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset _ (F T) : C B T ⊆ F T) (Finset.filter_subset _ (F T) : C Bᶜ T ⊆ F T))
    rw [Finset.card_union_of_disjoint hdis] at hc
    have hsum : midpointSignShare H e B (F T) + midpointSignShare H e Bᶜ (F T) ≤ 1 := by
      unfold midpointSignShare
      rw [←add_div]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)).trans (div_self_le_one _)
    linarith only [hsum,hlow Bᶜ T]
  have hall : Fintype.card (Fin d → Bool)=2^d := by simp
  have hn : B.card ≤ 2^d := by simpa only [Finset.card_univ,hall] using Finset.card_le_univ B
  have hmass : 1-((Bᶜ.card:ℕ):ℝ)/(2:ℝ)^d = (B.card:ℝ)/(2:ℝ)^d := by
    rw [Finset.card_compl,hall,Nat.cast_sub hn,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (hlim Bᶜ)
  rw [hmass] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim B) h
    (Filter.Eventually.of_forall (hlow B)) (Filter.Eventually.of_forall hupper)

#print axioms midpoint_sign_share
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions
