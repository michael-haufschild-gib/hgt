import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.UniformDeletions.LabelledMinors
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.UniformDeletions.MaskedRank

/-! # Removing specified energies by a polynomial in the labelled roots -/

open Matrix MvPolynomial
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
open SpectralJets
noncomputable section
variable {I ι : Type*} [Fintype I] [Fintype ι] {D : ℕ}

private theorem coeff_mask_map {R L : Type*} [CommRing R] [CommRing L]
    (φ : R→+*L) (e : Fin D→R) (T : Finset (Fin D)) (k : ℕ) :
    φ ((mask e T).coeff k)=(mask (φ ∘ e) T).coeff k := by
  rw [←Polynomial.coeff_map]
  congr 1
  simp only [mask,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Function.comp_apply]

/-- The erased moment rows are polynomial in the couplings and the labels
of the removed energies. Only these labels need to be eliminated. -/
def labelledRows (M : Matrix (Fin D) (Fin D) (MvPolynomial ι ℂ))
    (A : I→Matrix (Fin D) (Fin D) ℂ) (T : Finset (Fin D)) :=
  let Y (s : Fin D) := MvPolynomial.X (rootVariable (ι:=ι) D s)
  let W (j : I) := (A j).map (MvPolynomial.C : ℂ→+*MvPolynomial (RootVariables ι D) ℂ)
  filterRows (fun k : Fin (T.card+1) => (mask Y T).coeff k.val)
    (momentRows (g:=T.card) (extendPencil M D) W)

theorem eval_labelledRows (M : Matrix (Fin D) (Fin D) (MvPolynomial ι ℂ))
    (A : I→Matrix (Fin D) (Fin D) ℂ) (T : Finset (Fin D))
    (x : ι→ℂ) (E : Fin D→ℂ) :
    (labelledRows M A T).map (eval (assignRoots x D E))=
      filterRows (fun k : Fin (T.card+1) => (mask E T).coeff k.val)
        (momentRows (g:=T.card) ((eval x).mapMatrix M) A) := by
  let φ := eval (assignRoots x D E)
  have he : φ.mapMatrix (extendPencil M D)=(eval x).mapMatrix M := by
    ext i j
    change eval (assignRoots x D E) (rename (baseVariable D) (M i j))=eval x (M i j)
    rw [eval_rename]
    exact congrArg (fun z => eval z (M i j)) (funext (assignRoots_base x D E))
  rw [labelledRows,map_filterRows,map_momentRows,he]
  congr 1
  · funext k
    change φ ((mask _ T).coeff k.val)=_
    rw [coeff_mask_map]
    have hs : (φ ∘ (fun s : Fin D => MvPolynomial.X (rootVariable (ι:=ι) D s)))=E := by
      funext s
      exact (eval_X ..).trans (assignRoots_root x D E s)
    rw [hs]
  · congr 1
    funext i
    ext s t
    exact eval_C

/-- One real Hermitian witness with every labelling independent yields
a single physical polynomial that forces rigidity on every simple
spectrum, at the same deleted indices. -/
theorem erased_rank_certificate (M : Matrix (Fin D) (Fin D) (MvPolynomial ι ℂ))
    (A : I→Matrix (Fin D) (Fin D) ℂ) (T : Finset (Fin D))
    (x₀ : ι→ℂ) (E₀ : Fin D→ℂ) (hi : Function.Injective E₀)
    (ht : ∀ n : ℕ, eval x₀ (M^n).trace=∑ j, E₀ j^n)
    (U₀ : unitaryGroup (Fin D) ℂ) (hd : (eval x₀).mapMatrix M=U₀.val*diagonal E₀*U₀.valᴴ)
    (hw : ∀ σ : Equiv.Perm (Fin D), affineRigidity E₀ (fun s i => (U₀.valᴴ*A i*U₀.val) s s)
      (T.map σ.toEmbedding)) :
    ∃ p : MvPolynomial ι ℂ, eval x₀ p≠0 ∧ ∀ (x : ι→ℂ) (E : Fin D→ℂ), Function.Injective E →
      (∀ n : ℕ, eval x (M^n).trace=∑ j, E j^n) → eval x p≠0 →
      ∀ U : unitaryGroup (Fin D) ℂ, (eval x).mapMatrix M=U.val*diagonal E*U.valᴴ →
        affineRigidity E (fun s i => (U.valᴴ*A i*U.val) s s) T := by
  classical
  have hr (σ : Equiv.Perm (Fin D)) : LinearIndependent ℂ
      ((labelledRows M A T).map (eval (assignRoots x₀ D (E₀ ∘ σ)))) := by
    rw [eval_labelledRows,erased_moments_iff _ A U₀ E₀ hi hd]
    exact hw σ
  obtain ⟨p,h₀,h⟩ := labelled_rank_certificate M _ x₀ E₀ hi ht hr
  refine ⟨p,h₀,fun x E hE htr hp U hU => ?_⟩
  have hh := h x E hE htr hp
  rw [eval_labelledRows] at hh
  have hres := (erased_moments_iff _ A U E hE hU T (Equiv.refl _)).mp hh
  simpa only [Equiv.refl_toEmbedding,Finset.map_refl] using hres

#print axioms erased_rank_certificate
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank.UniformDeletions
