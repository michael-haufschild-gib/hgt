import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.LocalSimulation.RepeatedSteps.Occupation.ObservedPowers
import GaloisForLFunctions.HTGeometry.HaferkampContinuousCircuitImageCompactness
import GaloisForLFunctions.HTGeometry.ConstitutiveSelfDualFactorizationMatrixRay

/-! # Uniform affordable frequencies for powers of bounded-gate simulators -/

open Filter MeasureTheory Matrix Set Topology
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
open ExactContacts.CoarseVisits TwoQubitArchitecture
noncomputable section
private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ

private def nonemptyOptionEquiv (α : Type) : {o : Option α // o ≠ none} ≃ α where
  toFun o := match o with
    | ⟨some a,_⟩ => a
    | ⟨none,h⟩ => (h rfl).elim
  invFun a := ⟨some a,by simp⟩
  left_inv := by rintro ⟨_|a,h⟩; exact (h rfl).elim; rfl
  right_inv _ := rfl

private theorem selected_rows {K n s : ℕ} (H : selfAdjoint (Reg K)) (t : ℝ)
    (C : TwoQubitCircuit K) (hC : C.gateCount ≤ s) (r : Fin K → Bool)
    (g : Fin n → (Fin K → Bool)) (hi : AlgebraicIndependent ℚ (fun j =>
      anchorPhase H.2.isHermitian.eigenvalues (g j) t/anchorPhase H.2.isHermitian.eigenvalues r t)) :
    let d := n-s*16
    ∃ (F : IntermediateField ℚ ℂ) (ρ : Option (Fin d) → (Fin K → Bool)),
      spectrum ℂ C.eval.val ⊆ F ∧ AlgebraicIndependent F (fun i : {i : Option (Fin d) // i ≠ none} =>
        anchorPhase H.2.isHermitian.eigenvalues (ρ i) t/anchorPhase H.2.isHermitian.eigenvalues (ρ none) t) := by
  intro d
  let p (j : Fin n) := anchorPhase H.2.isHermitian.eigenvalues (g j) t/anchorPhase H.2.isHermitian.eigenvalues r t
  obtain ⟨F,hb,hs⟩ := circuit_spectral_field C
  have hcost : (C.gateCount*16 : ℕ) ≤ s*16 := Nat.mul_le_mul_right 16 hC
  have hF : Algebra.trdeg ℚ F ≤ ((s*16:ℕ):Cardinal) := hb.trans (by exact_mod_cast hcost)
  have hcoords := free_coordinates p hi F hF
  rw [Fintype.card_fin] at hcoords
  obtain ⟨f,hf⟩ := hcoords
  let ρ (i : Option (Fin d)) := i.elim r (g ∘ f)
  refine ⟨F,ρ,hs,?_⟩
  have h := hf.comp (nonemptyOptionEquiv (Fin d)) (nonemptyOptionEquiv _).injective
  convert h using 1
  funext i
  rcases i with ⟨_|i,he⟩
  · exact (he rfl).elim
  · rfl

private theorem diagonal_spectrum {J : Type} [Fintype J] [DecidableEq J]
    (Q W : unitary (Matrix J J ℂ)) (y : UnitAddTorus J)
    (hdiag : star Q.val*W.val*Q.val=diagonal fun j => ((y j).toCircle:ℂ)) (j : J) :
    ((y j).toCircle:ℂ) ∈ spectrum ℂ W.val := by
  have heq : W.val.charpoly=(diagonal fun j => ((y j).toCircle:ℂ)).charpoly := by
    rw [←hdiag,Matrix.charpoly_mul_comm (star Q.val*W.val),←mul_assoc,(Unitary.mem_iff.mp Q.2).2,one_mul]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,heq,←Matrix.mem_spectrum_iff_isRoot_charpoly,spectrum_diagonal]
  exact ⟨j,rfl⟩

/-- A compact family of nonzero clocks with n independent physical ratios
admits one record-length threshold for all step circuits and alignments. -/
theorem uniform_power_bound {K n : ℕ} (H : selfAdjoint (Reg K)) (S : Set ℝ) (hS : IsCompact S)
    (hrank : ∀ t ∈ S, ∃ (r : Fin K → Bool) (g : Fin n → (Fin K → Bool)),
      AlgebraicIndependent ℚ (fun j => anchorPhase H.2.isHermitian.eigenvalues (g j) t /
        anchorPhase H.2.isHermitian.eigenvalues r t)) (s : ℕ) {e b : ℝ} (he : e ∈ Ioo (0:ℝ) (Real.sqrt 2))
    (hb : ((n-s*16:ℕ)+1:ℝ)*SharpOccupation.physicalArc e^(n-s*16) < b) :
    ∀ᶠ M in atTop, ∀ t ∈ S, ∀ C : TwoQubitCircuit K, C.gateCount ≤ s →
      ∀ (a : ℝ) (B : unitary (Reg K)), powerFrequency H a t C.eval B e M < b := by
  classical
  let d := n-s*16
  have hc : ContinuousAt (fun u : ℝ => ((d:ℝ)+1)*SharpOccupation.physicalArc u^d) e := by
    unfold SharpOccupation.physicalArc
    fun_prop
  have hright : ∀ᶠ u in 𝓝[>] e, e<u := self_mem_nhdsWithin
  obtain ⟨e',hee,hes,hb'⟩ := (hright.and (((eventually_lt_nhds he.2).and
    (hc.eventually_lt_const hb)).filter_mono nhdsWithin_le_nhds)).exists
  by_contra h
  have hh := not_eventually.mp h
  simp only [not_forall,not_lt] at hh
  obtain ⟨N,hN,hbad⟩ := extraction_of_frequently_atTop hh
  choose t ht C hC a B hfail using hbad
  let Step := ↥(circuitImageAtMost K s)
  let W (k : ℕ) : Step := ⟨(C k).eval,mem_circuitImageAtMost_iff.mpr ⟨C k,hC k,rfl⟩⟩
  choose Q y hy hdiag using fun k : ℕ =>
    SpectralApproximation.DensityWitnesses.Polar.unitary_phase_basis (C k).eval
  let Y (k : ℕ) (i : Fin K → Bool) := circleTurn ⟨y k i,mem_sphere_zero_iff_norm.mpr (hy k i)⟩
  have hY (k i) : ((Y k i).toCircle:ℂ)=y k i := congrArg Subtype.val (circleTurn_spec _)
  letI : CompactSpace Step := isCompact_iff_compactSpace.mp (isCompact_circuitImageAtMost K s)
  letI : CompactSpace (unitary (Reg K)) := isCompact_iff_compactSpace.mp isCompact_matrixUnitaryGroup
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let X := S × Step × unitary (Reg K) × unitary (Reg K) × UnitAddTorus (Fin K → Bool)
  let pack (k : ℕ) : X := (⟨t k,ht k⟩,W k,Q k,B k,Y k)
  obtain ⟨⟨t₀,W₀,Q₀,B₀,Y₀⟩,l,hl,hlim⟩ := CompactSpace.tendsto_subseq pack
  have ht₀ : Tendsto (t ∘ l) atTop (𝓝 t₀.val) := (continuous_subtype_val.tendsto t₀).comp hlim.fst_nhds
  have hW₀ : Tendsto (fun k => ((C (l k)).eval).val) atTop (𝓝 W₀.val.val) :=
    (continuous_subtype_val.tendsto _).comp ((continuous_subtype_val.tendsto W₀).comp hlim.snd_nhds.fst_nhds)
  have hQ₀ : Tendsto (Q ∘ l) atTop (𝓝 Q₀) := hlim.snd_nhds.snd_nhds.fst_nhds
  have hB₀ : Tendsto (B ∘ l) atTop (𝓝 B₀) := hlim.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  have hY₀ : Tendsto (Y ∘ l) atTop (𝓝 Y₀) := hlim.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have hQv := (continuous_subtype_val.tendsto Q₀).comp hQ₀
  have hdy : Continuous (fun v : UnitAddTorus (Fin K → Bool) => diagonal fun i => ((v i).toCircle:ℂ)) :=
    (continuous_pi fun i => continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply i))).matrix_diagonal
  have hD (k) : star (Q (l k)).val*(C (l k)).eval.val*(Q (l k)).val =
      diagonal fun i => ((Y (l k) i).toCircle:ℂ) := by simpa only [hY] using hdiag (l k)
  have hD₀ : star Q₀.val*W₀.val.val*Q₀.val=diagonal fun i => ((Y₀ i).toCircle:ℂ) :=
    tendsto_nhds_unique ((hQv.star.mul hW₀).mul hQv) (((hdy.tendsto _).comp hY₀).congr (fun k => (hD k).symm))
  obtain ⟨C₀,hcheap,hrep⟩ := mem_circuitImageAtMost_iff.mp W₀.property
  obtain ⟨r,g,hi⟩ := hrank t₀ t₀.property
  obtain ⟨F,ρ,hspec,hfree⟩ := selected_rows H t₀ C₀ hcheap r g hi
  have hspec' (i) : ((Y₀ i).toCircle:ℂ) ∈ F := by
    apply hspec
    rw [hrep]
    exact diagonal_spectrum Q₀ W₀.val Y₀ hD₀ i
  have hrec := observed_power_bound H ρ none (N ∘ l) (hN.tendsto_atTop.comp hl.tendsto_atTop)
    (a ∘ l) (t ∘ l) ht₀ (fun k => (C (l k)).eval) (B ∘ l) (Q ∘ l) (Y ∘ l) hD hB₀ hQ₀ hY₀
    F hspec' hfree hee ⟨he.1.trans hee,hes⟩ (by simpa only [Fintype.card_option,Fintype.card_fin,
      Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one] using hb')
  obtain ⟨k,hk⟩ := hrec.exists
  exact (hfail (l k)).not_gt hk

#print axioms uniform_power_bound
end
end GaloisForLFunctions.HTGeometry.LocalPatches.RepeatedSteps.Occupation
