import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Dimers.Readout
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Witness
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Law.Gaussian

/-! # First-order spectral rank from paired spins

Dyadic one-site fields in the new basis give a simple physical
Hamiltonian. The chosen diagonal entries are distinct nonconstant
characters, so the same directions detect any independent real
energy readings after transfer by spectral monodromy. -/
open Finset Matrix
open scoped ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers
noncomputable section
variable {K n : ℕ}
open SpectralJets SpectralJets.IsospectralFrames
open private point point_trace point_product left_point right_point from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Diagonal
open MeasureTheory
variable {D k r : ℕ}


private theorem inner_basis (V : Box D) (hv : V ∈ unitary _) (A B : Box D) :
    V*A*star V*(V*B*star V) = V*(A*B)*star V := by
  rw [mul_assoc (V*A) (star V),←mul_assoc (star V),←mul_assoc (star V),
    (Unitary.mem_iff.mp hv).1,one_mul]
  simp only [mul_assoc]

theorem rotated_response {P : Fin n → Box D} (hP : ∀ a, (P a).IsHermitian)
    (x : Fin n → ℝ) (d : Fin D → ℝ) (hd : Function.Injective d)
    (V : Box D) (hv : V ∈ unitary _)
    (he : spectralEnsembleMatrix P x = V*diagonal (fun j => (d j : ℂ))*star V) :
    x ∈ simpleEnsembleLocus hP ∧ ∃ σ : Equiv.Perm (Fin D), ∀ i a,
      (realMixed [a] (fun y => sortedEnsembleSpectrum hP y (σ i)) x : ℂ) =
        (star V*P a*V) i i := by
  let H := isHermitian_spectralEnsembleMatrix hP x
  let E (i) := V*point i*star V
  have ht (i) : trace (E i)=1 := by
    dsimp only [E]
    rw [trace_mul_comm,←mul_assoc,(Unitary.mem_iff.mp hv).1,one_mul,point_trace]
  have hl (i) : spectralEnsembleMatrix P x * E i = d i • E i := by
    dsimp only [E]
    rw [he,inner_basis _ hv,left_point,mul_smul_comm,smul_mul_assoc]
  have hr (i) : E i * spectralEnsembleMatrix P x = d i • E i := by
    dsimp only [E]
    rw [he,inner_basis _ hv,right_point,mul_smul_comm,smul_mul_assoc]
  have hex (i) : ∃ j, H.eigenvalues j=d i :=
    sector_energy H (show trace (E i) ≠ 0 by rw [ht];exact one_ne_zero) (hl i)
  choose s hs using hex
  have hsi : Function.Injective s := fun i j h => hd (by rw [←hs i,←hs j,h])
  let τ := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hsi)
  have hx : x ∈ simpleEnsembleLocus hP := by
    intro i j
    obtain ⟨i,rfl⟩ := τ.surjective i
    obtain ⟨j,rfl⟩ := τ.surjective j
    change H.eigenvalues (s i)=H.eigenvalues (s j) → _
    rw [hs,hs]
    exact fun h => congrArg τ (hd h)
  let σ := τ.trans (Tuple.sort H.eigenvalues).symm
  have hσ (i) : sortedEnsembleSpectrum hP x (σ i)=d i :=
    (sortedTuple_symm_apply H.eigenvalues (τ i)).trans (hs i)
  refine ⟨hx,σ,fun i a => ?_⟩
  have h := coordinate_slope hP x hx (σ i) a (E i) (by rw [hσ]; exact hl i)
    (by rw [hσ];exact hr i)
  rw [ht,mul_one] at h
  rw [←h]
  dsimp only [E]
  rw [mul_assoc (V*point i),mul_assoc V,trace_mul_comm V,
    mul_assoc (point i),point_product]

private def diagEnergy (K : ℕ) := Majorana.level (dyadic K)

private theorem centered (n : ℕ) :
    diagonal (fun x => (diagEnergy (n+2) x : ℂ)) =
      ∑ i : Node n, dyadic (n+2) i • obs i 2 := by
  ext x y
  by_cases h : x=y
  · subst y
    simp only [diagonal_apply_eq,diagEnergy,Majorana.level,Complex.ofReal_sum,Complex.ofReal_mul,
      Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,obs,onsiteWord_two,
      finitePauliMatrix_pauliZSetLabel,if_true,zSetSign,prod_singleton,spin]
  simp only [diagonal_apply_ne _ h,Matrix.sum_apply,Matrix.smul_apply,obs,onsiteWord_two,
    finitePauliMatrix_pauliZSetLabel,if_neg h,smul_zero,sum_const_zero]

private def renumber (K : ℕ) := Matrix.reindexAlgEquiv ℂ ℂ (qubitConfigFin K)

private theorem adjoint (M : Reg K) : renumber K (star M)=star (renumber K M) := by
  change Matrix.reindex _ _ (star M)=star (Matrix.reindex _ _ M)
  rw [Matrix.star_eq_conjTranspose,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_reindex]

private theorem regular_witness {U : Reg (n+2)} (hu : acts (layer n) U) :
    ∃ x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (n+2)),
    ∃ σ : Equiv.Perm (Fin (2^(n+2))), ∀ i a,
      (realMixed [a] (fun y => levels (n+2) y (σ i)) x:ℂ) =
      (star (renumber (n+2) U)*chainPauliFin (n+2) a*renumber (n+2) U) i i := by
  let A := diagonal (fun x => (diagEnergy (n+2) x:ℂ))
  have hm : U*A*star U ∈ pauliChainSpan (n+2) := by
    rw [show A=_ from centered n,Finset.mul_sum,Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_smul_comm,smul_mul_assoc]
    exact Submodule.smul_mem _ _ (hu.onsite i)
  obtain ⟨x,hx⟩ := mem_range_spectralEnsembleMatrix_of_mem_span
    (reindexFin_mem_span_range_chainPauliFin hm)
  let d := diagEnergy (n+2) ∘ (qubitConfigFin (n+2)).symm
  have hd : Function.Injective d :=
    (dyadic_levels _).comp (qubitConfigFin _).symm.injective
  have he : renumber (n+2) A = diagonal (fun j => (d j:ℂ)) := by
    ext i j
    change (Matrix.reindex _ _ A) i j=_
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,A,d,diagonal_apply,
      (qubitConfigFin (n+2)).symm.injective.eq_iff,Function.comp_apply]
  have hv : renumber (n+2) U ∈ unitary _ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [←adjoint,←map_mul,(Unitary.mem_iff.mp hu.1).1,map_one]
  refine ⟨x,rotated_response (chainPauliFin_isHermitian _) _ _ hd _ hv ?_⟩
  change spectralEnsembleMatrix _ x = renumber (n+2) (U*A*star U) at hx
  rw [hx,map_mul,map_mul,adjoint,he]

def axis (n : ℕ) (a : Sensor n) := (pathCoeffEquiv n).symm (sensor a)

private theorem pauli_eq (a : Sensor n) :
    chainPauliFin (n+2) (axis n a) =
      renumber (n+2) (finitePauliMatrix (pathWord (sensor a))) := by
  have he : ((Fintype.equivFin (ChainLabel (n+2))).symm (axis n a)).val =
      pathWord (sensor a) := by
    simp only [axis,pathCoeffEquiv,Equiv.symm_trans_apply,Equiv.symm_symm,
      Equiv.symm_apply_apply,pathLabelEquiv_val]
  rw [chainPauliFin,he]
  rfl

def words {I : Type} (a : I → Sensor n) (i : I) := [axis n (a i)]

theorem paired_witness {I : Type} [Fintype I] (a : I → Sensor n)
    (ha : Function.Injective a) :
    ∃ x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (n+2)),
      independentModConstants (pathResponse (n+2) x (words a)) := by
  obtain ⟨U,hu⟩ := frame n
  obtain ⟨x,hx,σ,hσ⟩ := regular_witness hu
  refine ⟨x,hx,fun u h => ?_⟩
  let F := pathResponse (n+2) x (words a)
  apply independent a ha u (combine F u (σ 0))
  intro z
  let j := qubitConfigFin (n+2) z
  have hs (i) : (F i (σ j) : ℂ)=gain (a i)*parity (key (a i)) z := by
    refine (hσ j (axis n (a i))).trans ?_
    rw [pauli_eq,←adjoint,←map_mul,←map_mul]
    change (Matrix.reindex (qubitConfigFin (n+2)) (qubitConfigFin (n+2))
      (star U*finitePauliMatrix (pathWord (sensor (a i)))*U)) j j=_
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,j,Equiv.symm_apply_apply]
    exact value hu (a i) z
  have h' : (combine F u (σ j):ℂ)=(combine F u (σ 0):ℂ) :=
    congrArg Complex.ofReal (h (σ j) (σ 0))
  simpa only [combine,Complex.ofReal_sum,Complex.ofReal_mul,hs] using h'

def width (K : ℕ) := 6*K-9-2*(K%2)

theorem room (k : ℕ) : Fintype.card (Sensor (k+1)) = width (k+3) := by
  rw [count,width]
  omega

/-- Simultaneously for all rational arrays and all level orderings. -/
theorem paired_frozen :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k r : ℕ) (a : Fin r → Sensor (k+1)),
      Function.Injective a → ∀ c : Fin r → Fin (2^(k+3)) → ℚ,
      independentModConstants (fun i j => (c i j : ℝ)) →
      ∀ σ : Equiv.Perm (Fin (2^(k+3))),
        (Matrix.of fun i l => ∑ j, realMixed [axis (k+1) (a i)]
          (fun x => levels (k+3) x (σ j)) (sample k ω) * (c l j : ℝ)).det ≠ 0 := by
  filter_upwards [gaussian_all_pairings] with ω hω k r a ha c hc σ
  exact hω k r (words a) c hc (paired_witness a ha) σ

/-- Up to 6K−9 readings, with a loss of two for an odd register. -/
theorem paired_density (hr : r ≤ width (k+3)) {c : Fin r → Fin (2^(k+3)) → ℝ}
    (hc : independentModConstants c) :
    pathPauliDisorderLaw.map (observables k c) ≪ volume := by
  have hcard : Fintype.card (Fin r) ≤ Fintype.card (Sensor (k+1)) := by
    rw [Fintype.card_fin,room]
    exact hr
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨x,hx,hf⟩ := paired_witness a a.injective
  have h := gaussian_pairing k (words a) c hc x hx hf
  refine law_of_submersion (prefix_density k)
    (continuous_readings (chainPauliFin_isHermitian (k+3)) c).measurable
    (directions (axis (k+1) ∘ a)) ?_
  filter_upwards [simple_prefix,h] with ω hs hω
  exact submersion_readings _ (hs k) _ c (hω 1)

#print axioms rotated_response
#print axioms paired_witness
#print axioms paired_frozen
#print axioms paired_density
end
end GaloisForLFunctions.HTGeometry.PathMonodromy.Dimers
