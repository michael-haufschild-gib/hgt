import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Diagonal
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Gaussian
import GaloisForLFunctions.HTGeometry.FiniteQubitPauliBasisLaw

/-! # Every rational charge minor in the longitudinal coordinates -/

open Matrix MeasureTheory
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets SpectralJets.IsospectralFrames
variable {I : Type} [Fintype I] {n : ℕ}

private theorem trace_zero (K : ℕ) (a : Coeff K) : trace (chainPauliFin K a) = 0 := by
  rw [chainPauliFin,trace_reindex_qubitConfigFin]
  exact finitePauliMatrix_trace_eq_zero_of_ne_identity _ ((Fintype.equivFin (ChainLabel K)).symm a).2.2

/-- A scalar combination of distinct physical Pauli generators is zero
coefficient by coefficient, by Hilbert–Schmidt orthogonality. -/
private theorem independent_fields {K : ℕ} (a : I → Coeff K) (ha : Function.Injective a)
    (u : I → ℝ) (z : ℂ) (h : ∑ i, (u i : ℂ) • chainPauliFin K (a i) = z • 1) : u = 0 := by
  classical
  funext i
  have he := congrArg (fun M : Box (2^K) => trace (M * chainPauliFin K (a i))) h
  simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sum,
    trace_smul,trace_chainPauliFin_mul,trace_zero,ha.eq_iff,smul_eq_mul,mul_zero] at he
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
  exact Complex.ofReal_injective ((mul_eq_zero.mp he).resolve_right
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero K two_ne_zero)) |>.trans Complex.ofReal_zero.symm)

def fieldWords (n : ℕ) (a : I → Longitudinal n) (i : I) := [field n (a i)]

theorem field_rank_witness (a : I → Longitudinal n) (ha : Function.Injective a) :
    ∃ x ∈ simpleEnsembleLocus (chainPauliFin_isHermitian (n+2)),
      independentModConstants (pathResponse (n+2) x (fieldWords n a)) := by
  obtain ⟨x,d,hd,he⟩ := diagonal_witness n
  obtain ⟨hx,σ,hσ⟩ := diagonal_response (chainPauliFin_isHermitian (n+2)) x d hd he
  refine ⟨x,hx,fun u hu => ?_⟩
  let b := field n ∘ a
  let F := pathResponse (n+2) x (fieldWords n a)
  let z := combine F u (σ 0)
  have hf (i : I) (j) : (F i (σ j) : ℂ) = chainPauliFin (n+2) (b i) j j := hσ j (b i)
  apply independent_fields b ((field_injective n).comp ha) u z
  ext i j
  by_cases hij : i = j
  · subst j
    have h : (combine F u (σ i) : ℂ) = (z : ℂ) := congrArg Complex.ofReal (hu (σ i) (σ 0))
    simp only [combine,Complex.ofReal_sum,Complex.ofReal_mul,hf] at h
    simpa only [Matrix.sum_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] using h
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.one_apply_ne hij,smul_zero,b,
    Function.comp_apply,field_diagonal _ i j hij,Finset.sum_const_zero]

/-- On one full-measure event, choose any r distinct onsite Z or bond ZZ
coordinates and r rational energy readings independent modulo the trace.
Their r by r Jacobian minor is nonsingular in every labeling. -/
theorem longitudinal_frozen :
    ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ (k r : ℕ) (a : Fin r → Longitudinal (k+1)),
      Function.Injective a → ∀ c : Fin r → Fin (2^(k+3)) → ℚ,
      independentModConstants (fun i j => (c i j : ℝ)) →
      ∀ σ : Equiv.Perm (Fin (2^(k+3))),
        (Matrix.of fun i l => ∑ j, realMixed [field (k+1) (a i)]
          (fun x => levels (k+3) x (σ j)) (sample k ω) * (c l j : ℝ)).det ≠ 0 := by
  filter_upwards [gaussian_all_pairings] with ω hω k r a ha c hc σ
  exact hω k r (fieldWords (k+1) a) c hc (field_rank_witness a ha) σ

#print axioms longitudinal_frozen
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
