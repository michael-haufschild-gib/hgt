import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.SignMultiplicity
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SpectralApproximation.Multiplicity.RoundedProduct
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.DisconnectedSpectra.Factorization
import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.CircuitCover
import GaloisForLFunctions.HTGeometry.FiniteUnitaryHaarReindex

/-! # Odd branch weight forces a connected circuit at the original half-date -/
open Matrix Finset Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Kronecker
namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait
open EmptyVisitFlux.Subdivisions PrecisionReturns SpectralApproximation.Multiplicity DisconnectedSpectra
open private reflection_algebra midpoint_basis_fit from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.SignMultiplicity
open private phase_unitary from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.SharpOccupation.UnitaryBalls.CircuitCover
open private rephase_norm from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Subdivisions.HardMidpoints
noncomputable section

/-- A fitting circuit whose gate graph misses any nontrivial cut forces
even negative multiplicity, regardless of the number of gates. -/
theorem sign_even_of_unbridged_cut {K d : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin K → Bool) ℂ) (x : Fin d → Bool) (C : TwoQubitCircuit K)
    (S : Finset (Fin K)) (hS : S.Nonempty) (hB : Sᶜ.Nonempty)
    (hcut : ∀ i, (C.architecture.sites i).1∈S ↔ (C.architecture.sites i).2∈S)
    (z : ℂ) (hz : ‖z‖=1) {ε : ℝ} (hε : ε<1/3)
    (he : ‖anchoredSpectralBooleanReflection e V x-z • C.eval.val‖ ≤ ε) :
    Even (negativeSignCount x) := by
  classical
  let R := anchoredSpectralBooleanReflection e V x
  obtain ⟨hR,_,htrace,hRn⟩ := reflection_algebra e V x
  obtain ⟨A,B,hAB⟩ := factor_on_cut C S hcut
  let L := LocalConfiguration (fun _ : Fin K => Bool) S
  let T := OutsideConfiguration (fun _ : Fin K => Bool) S
  let m := Fintype.card L
  let n := Fintype.card T
  let el := Fintype.equivFin L
  let er := Fintype.equivFin T
  let q := (configurationSplitEquiv (fun _ : Fin K => Bool) S).trans (el.prodCongr er)
  let F := Matrix.reindexAlgEquiv ℂ ℂ q
  have hm : m=2^S.card := by simp [m,L]
  have hn : n=2^Sᶜ.card := by simp [n,T,Fintype.card_subtype_compl,Finset.card_compl]
  haveI : NeZero m := ⟨hm ▸ pow_ne_zero _ (by decide)⟩
  haveI : NeZero n := ⟨hn ▸ pow_ne_zero _ (by decide)⟩
  let α := Matrix.reindex el el A
  let β := Matrix.reindex er er B
  have hprod : F C.eval.val=α ⊗ₖ β := by
    change Matrix.reindex (el.prodCongr er) (el.prodCongr er)
      (Matrix.reindex (configurationSplitEquiv (fun _ : Fin K => Bool) S)
        (configurationSplitEquiv (fun _ : Fin K => Bool) S) C.eval.val)=_
    rw [hAB]
    rfl
  let Q := unitaryGroupReindex q ⟨z • C.eval.val,phase_unitary C.eval z hz⟩
  have hQ : Q.val=(z • α) ⊗ₖ β := by
    change F (z • C.eval.val)=_
    rw [map_smul,hprod,Matrix.smul_kronecker]
  have hdim : d+1=m*n := by
    have h := Fintype.card_congr (e.symm.trans q)
    simpa only [Fintype.card_fin,Fintype.card_prod] using h
  have htr : (F R).trace=(m:ℂ)*n-2*(negativeSignCount x:ℂ) := by
    have h : (F R).trace=R.trace := q.symm.sum_comp fun i => R i i
    rw [h,htrace,hdim,Nat.cast_mul]
  have hem : Even m := by rw [hm,even_iff_two_dvd]; exact dvd_pow_self 2 (card_pos.mpr hS).ne'
  have hen : Even n := by rw [hn,even_iff_two_dvd]; exact dvd_pow_self 2 (card_pos.mpr hB).ne'
  apply product_fit_even hem hen (z • α) β (F R)
    (by rw [←map_mul,hR,map_one]) (by simpa only [F,l2_opNorm_reindexAlgEquiv_eq] using hRn) Q hQ hε _ _ htr
  change ‖F R-F (z • C.eval.val)‖ ≤ ε
  rw [←map_sub,l2_opNorm_reindexAlgEquiv_eq]
  exact he

/-- Fewer than K−1 gates leave a nontrivial tensor cut. -/
theorem disconnected_sign_even {K d s : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V : unitaryGroup (Fin K → Bool) ℂ) (x : Fin d → Bool) {ε : ℝ} (hε : ε<1/3) (hs : s+1<K)
    (hfit : HasProjectiveCircuitApproximation K ε s (anchoredSpectralBooleanReflection e V x)) :
    Even (negativeSignCount x) := by
  obtain ⟨z,hz,C,hC,he⟩ := hfit
  obtain ⟨S,hS,hB,hcut⟩ := circuit_cut C (by omega)
  exact sign_even_of_unbridged_cut e V x C S hS hB hcut z hz hε he

/-- A circuit missing any cut can fit a physical midpoint sign shadow
only if the negative multiplicity is even, in every register basis. -/
theorem midpoint_even_of_unbridged_cut {K d : ℕ} (e : (Fin K → Bool) ≃ Fin (d+1))
    (V W : unitaryGroup (Fin K → Bool) ℂ) (x : Fin d → Bool) (U : Register K)
    (C : TwoQubitCircuit K) (S : Finset (Fin K)) (hS : S.Nonempty) (hB : Sᶜ.Nonempty)
    (hcut : ∀ i, (C.architecture.sites i).1∈S ↔ (C.architecture.sites i).2∈S)
    (hx : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/5)
    (c : ℂ) (hc : ‖c‖=1) (hf : ‖W.val*U*star W.val-c • C.eval.val‖ ≤ 1/10) :
    Even (negativeSignCount x) := by
  obtain ⟨z,hz,hshadow⟩ := hx
  let R := anchoredSpectralBooleanReflection e V x
  have hR : anchoredSpectralBooleanReflection e (W*V) x=W.val*R*star W.val := by
    change (W.val*V.val)*diagonal (anchoredBooleanPacket x ∘ e)*star (W.val*V.val)=
      W.val*(V.val*diagonal (anchoredBooleanPacket x ∘ e)*star V.val)*star W.val
    rw [star_mul]
    simp only [mul_assoc]
  have hclose : ‖W.val*U*star W.val-z • anchoredSpectralBooleanReflection e (W*V) x‖ ≤ 1/5 := by
    rw [hR,←Matrix.smul_mul,←Matrix.mul_smul,←Matrix.sub_mul,←Matrix.mul_sub,l2_opNorm_unitary_conj_eq W.property]
    exact hshadow
  apply sign_even_of_unbridged_cut e (W*V) x C S hS hB hcut (z⁻¹*c) (by simp [hz,hc])
    (by norm_num : (1:ℝ)/5+1/10<1/3)
  rw [rephase_norm _ _ z c hz]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (W.val*U*star W.val) _).trans (add_le_add ?_ hf)
  rwa [norm_sub_rev]

/-- An observed sign within one fifth of a unitary is even whenever a
physical-error fit in some basis uses fewer than K−1 gates. -/
theorem even_of_disconnected_midpoint {K d s : ℕ}
    (e : (Fin K → Bool) ≃ Fin (d+1)) (V W : unitaryGroup (Fin K → Bool) ℂ)
    (x : Fin d → Bool) (U : Register K) (hs : s+1<K)
    (hx : ∃ z : ℂ, ‖z‖=1 ∧ ‖U-z • anchoredSpectralBooleanReflection e V x‖ ≤ 1/5)
    (hf : HasProjectiveCircuitApproximation K (1/10) s (W.val*U*star W.val)) :
    Even (negativeSignCount x) := by
  obtain ⟨c,hc,C,hC,hf⟩ := hf
  obtain ⟨S,hS,hB,hcut⟩ := circuit_cut C (by omega)
  exact midpoint_even_of_unbridged_cut e V W x U C S hS hB hcut hx c hc hf

/-- On every sufficiently long prefix the actual first scalar return has
one branch: if its weight is odd, every physical-error circuit for its
absolute half-date needs at least K−1 gates, in every register basis. -/
theorem gaussian_original_odd_branch_connected :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ᶠ k : ℕ in atTop,
      let K := k+3
      let u := pathPauliDisorderShell ω (k+1)
      let H : selfAdjoint (Register K) := ⟨pathHamiltonian u,isSelfAdjoint_pathHamiltonian u⟩
      let P := nearHilbertContinuousCircuitBudget K
      ∃ σ > (0:ℝ), orbitCircuitDistance H P σ=9/80 ∧
        (∀ t ∈ Ico 0 σ, orbitCircuitDistance H P t<9/80) ∧
        ∀ (d : ℕ) (e : (Fin K → Bool) ≃ Fin (d+1)),
          let v := firstVisit H σ 0 (1/10)
          let U := unitaryEvolution H.val (v/2)
          ∃ x : Fin d → Bool,
            (∃ z : ℂ, ‖z‖=1 ∧ ‖U-z • anchoredSpectralBooleanReflection e H.2.isHermitian.eigenvectorUnitary x‖ ≤ 1/19) ∧
            ∀ (W : unitaryGroup (Fin K → Bool) ℂ) (s : ℕ),
              HasProjectiveCircuitApproximation K (1/10) s (W.val*U*star W.val) →
                Even (negativeSignCount x) ∨ K ≤ s+1 := by
  filter_upwards [gaussian_original_scalar_midpoint_sign] with ω h
  filter_upwards [h] with k h
  intro K u H P
  obtain ⟨σ,hσ,hlevel,hpre,hbranch⟩ := h
  refine ⟨σ,hσ,hlevel,hpre,?_⟩
  intro d e v U
  obtain ⟨x,hx,_⟩ := hbranch d e
  refine ⟨x,hx,fun W s hf => or_iff_not_imp_right.mpr fun hs => ?_⟩
  exact disconnected_sign_even e _ x (by norm_num) (lt_of_not_ge hs)
    (midpoint_basis_fit e _ W x U hx hf)

#print axioms sign_even_of_unbridged_cut
#print axioms disconnected_sign_even
#print axioms gaussian_original_odd_branch_connected
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait
