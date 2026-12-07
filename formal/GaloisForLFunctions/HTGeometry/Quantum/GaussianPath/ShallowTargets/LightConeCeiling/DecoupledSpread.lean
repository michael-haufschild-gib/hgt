import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.LightConeCeiling.ChainBound
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.Spread

/-!
# Spread of a decoupled chain

Sort the sites into classes by a function κ, each class of diameter at most
D. If every term of the chain with a nonzero coupling acts within one class,
the evolution has spread D at every time: for Y acting on S, the terms in the
classes meeting S evolve Y, the other terms commute with it.

Also: sums and decompositions of restricted chains.
-/

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets
open NonFolding UntouchedSites Dephasing.GappedSpin.CentralCut
open private restricted_supported from
  GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.GappedSpin.CentralCut.PacketSplit
noncomputable section

private abbrev Reg (N : ℕ) := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

variable {n : ℕ}

theorem HasSpread.mono' {K R R' : ℕ} {V : Reg K} (h : HasSpread R V) (hR : R ≤ R') :
    HasSpread R' V := fun S Y hY => (h S Y hY).mono fun v hv => by
  obtain ⟨s,hs,h1,h2⟩ := mem_thicken.mp hv
  exact mem_thicken.mpr ⟨s,hs,by omega,by omega⟩

theorem restricted_true (v : PathShell n) : restricted (fun _ => True) v=v := by
  ext l
  exact restricted_eq v trivial

/-- **Splitting a restricted chain** along a disjoint cover of its labels. -/
theorem restricted_add (v : PathShell n) {P Q R : PathLabel n → Prop}
    (h : ∀ l, P l ↔ Q l ∨ R l) (hd : ∀ l, Q l → ¬R l) :
    pathHamiltonian (restricted P v)=
      pathHamiltonian (restricted Q v)+pathHamiltonian (restricted R v) := by
  classical
  rw [pathHamiltonian_eq_sum,pathHamiltonian_eq_sum,pathHamiltonian_eq_sum,←sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases hQ : Q l
  · rw [restricted_eq _ ((h l).mpr (Or.inl hQ)),restricted_eq _ hQ,restricted_zero _ (hd l hQ),
      Complex.ofReal_zero,zero_smul,add_zero]
  · by_cases hR : R l
    · rw [restricted_eq _ ((h l).mpr (Or.inr hR)),restricted_zero _ hQ,restricted_eq _ hR,
        Complex.ofReal_zero,zero_smul,zero_add]
    · have hP : ¬P l := fun hp => ((h l).mp hp).elim hQ hR
      rw [restricted_zero _ hP,restricted_zero _ hQ,restricted_zero _ hR,Complex.ofReal_zero,
        zero_smul,add_zero]

/-- **A restricted chain as a sum of pieces** indexed by a finite set, when
each of its labels lies in exactly one piece. -/
theorem restricted_sum {ι : Type*} (T : Finset ι) (v : PathShell n) {P : PathLabel n → Prop}
    {Q : ι → PathLabel n → Prop} (hcov : ∀ l, P l → ∃ i ∈ T, Q i l)
    (huniq : ∀ l, ∀ i ∈ T, ∀ j ∈ T, Q i l → Q j l → i=j) (hsub : ∀ i ∈ T, ∀ l, Q i l → P l) :
    pathHamiltonian (restricted P v)=∑ i ∈ T, pathHamiltonian (restricted (Q i) v) := by
  classical
  simp only [pathHamiltonian_eq_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [←sum_smul]
  congr 1
  by_cases hP : P l
  · obtain ⟨i,hi,hq⟩ := hcov l hP
    rw [restricted_eq _ hP,sum_eq_single_of_mem i hi (fun j hj hji => by
      rw [restricted_zero _ (fun hq' => hji (huniq l j hj i hi hq' hq)),Complex.ofReal_zero]),
      restricted_eq _ hq]
  · rw [restricted_zero _ hP,Complex.ofReal_zero]
    exact (sum_eq_zero fun i hi => by
      rw [restricted_zero _ (fun hq => hP (hsub i hi l hq)),Complex.ofReal_zero]).symm

private theorem label_sites (l : PathLabel n) (i : Fin (n+2)) (h1 : labelLo l ≤ i.val)
    (h2 : i.val ≤ labelHi l) : i.val=labelLo l ∨ i.val=labelHi l := by
  have := labelHi_le l
  omega

/-- **Spread of a decoupled chain.** -/
theorem decoupled_spread (v : PathShell n) (κ : ℕ → ℕ) (D : ℕ)
    (hD : ∀ i j : Fin (n+2), κ i.val=κ j.val → i.val ≤ j.val+D)
    (hv : ∀ l, v l ≠ 0 → κ (labelLo l)=κ (labelHi l)) (t : ℝ) :
    HasSpread D (unitaryEvolution (pathHamiltonian v) t) := by
  classical
  intro S Y hY
  let N : Finset (Fin (n+2)) := univ.filter fun j => ∃ s ∈ S, κ j.val=κ s.val
  let In : PathLabel n → Prop := fun l => ∃ s ∈ S, κ (labelLo l)=κ s.val
  have hmemN (j : Fin (n+2)) : j ∈ N ↔ ∃ s ∈ S, κ j.val=κ s.val := by
    simp only [N,mem_filter,mem_univ,true_and]
  have hSN : S ⊆ N := fun s hs => (hmemN s).mpr ⟨s,hs,rfl⟩
  have hNT : N ⊆ thicken D S := fun j hj => by
    obtain ⟨s,hs,hjs⟩ := (hmemN j).mp hj
    exact mem_thicken.mpr ⟨s,hs,hD j s hjs,hD s j hjs.symm⟩
  have hfull : restricted (fun l => v l ≠ 0) v=v := by
    ext l
    by_cases hl : v l=0
    · rw [restricted_zero _ (not_not.mpr hl),hl]
    · exact restricted_eq _ hl
  have hsplit : pathHamiltonian v=pathHamiltonian (restricted (fun l => In l ∧ v l ≠ 0) v)+
      pathHamiltonian (restricted (fun l => ¬In l ∧ v l ≠ 0) v) := by
    conv_lhs => rw [←hfull]
    exact restricted_add v (fun l => ⟨fun h => (em (In l)).elim (fun hi => Or.inl ⟨hi,h⟩)
      (fun hi => Or.inr ⟨hi,h⟩),fun h => h.elim (·.2) (·.2)⟩) (fun l h1 h2 => h2.1 h1.1)
  have hin : IsSiteSupported N (pathHamiltonian (restricted (fun l => In l ∧ v l ≠ 0) v)) :=
    restricted_supported _ _ v fun l hl i hi => pathWord_none l i (by
      by_contra hc
      push Not at hc
      apply hi
      obtain ⟨s,hs,hls⟩ := hl.1
      rcases label_sites l i hc.1 hc.2 with h | h
      · exact (hmemN i).mpr ⟨s,hs,by rw [h,hls]⟩
      · exact (hmemN i).mpr ⟨s,hs,by rw [h,←hv l hl.2,hls]⟩)
  have hout : IsSiteSupported Nᶜ (pathHamiltonian (restricted (fun l => ¬In l ∧ v l ≠ 0) v)) :=
    restricted_supported _ _ v fun l hl i hi => pathWord_none l i (by
      by_contra hc
      push Not at hc
      have hiN : i ∈ N := by
        by_contra h
        exact hi (mem_compl.mpr h)
      obtain ⟨s,hs,his⟩ := (hmemN i).mp hiN
      apply hl.1
      rcases label_sites l i hc.1 hc.2 with h | h
      · exact ⟨s,hs,by rw [←h,his]⟩
      · exact ⟨s,hs,by rw [hv l hl.2,←h,his]⟩)
  have hdisj : Disjoint N Nᶜ := disjoint_compl_right
  rw [hsplit,unitaryEvolution_add_of_isSiteSupported_disjoint hdisj hin hout]
  set Ui := unitaryEvolution (pathHamiltonian (restricted (fun l => In l ∧ v l ≠ 0) v)) t with hUi
  set Uo := unitaryEvolution (pathHamiltonian (restricted (fun l => ¬In l ∧ v l ≠ 0) v)) t with hUo
  have hUo : Uo ∈ unitary (Reg (n+2)) := unitaryEvolution_mem_unitary (isSelfAdjoint_pathHamiltonian _) t
  have hc : Commute Y Uo :=
    commute_of_isSiteSupported_disjoint hdisj (hY.mono hSN) (isSiteSupported_unitaryEvolution hout t)
  have e : Ui*Uo*Y*star (Ui*Uo)=Ui*Y*star Ui := by
    rw [star_mul,mul_assoc Ui Uo Y,← hc.eq]
    calc Ui*(Y*Uo)*(star Uo*star Ui)=Ui*Y*(Uo*star Uo)*star Ui := by noncomm_ring
      _ = Ui*Y*star Ui := by rw [Unitary.mul_star_self_of_mem hUo,mul_one]
  rw [e]
  have hUi : IsSiteSupported N Ui := isSiteSupported_unitaryEvolution hin t
  have hUi' : IsSiteSupported N (star Ui) := by
    rw [Matrix.star_eq_conjTranspose]
    exact hUi.conjTranspose
  exact ((hUi.matrix_mul (hY.mono hSN)).matrix_mul hUi').mono hNT

#print axioms decoupled_spread
end
end GaloisForLFunctions.HTGeometry.ShallowTargets
