import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Transport.Chart
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Charges.Pairing
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.Slicing.SortedRows

/-! # Labeled polynomial detectors for charge response determinants -/

open Matrix MvPolynomial
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets

variable {n D : ℕ} {P : Fin n → Box D} {I : Type} [Fintype I] [DecidableEq I]

def assigned (j : Fin D) (p : MvPolynomial (Option (Fin n)) ℂ) : Test n D :=
  rename (fun o : Option (Fin n) => o.elim (rootVariable D j) (baseVariable D)) p

def sortedLabels (hP : ∀ i, (P i).IsHermitian) (x : Fin n → ℝ) (j : Fin D) : ℂ :=
  sortedEnsembleSpectrum hP x j

private theorem eval_assigned (hP : ∀ i, (P i).IsHermitian) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin D)) (j : Fin D) (p : MvPolynomial (Option (Fin n)) ℂ) :
    eval (assignRoots (realEmbed x) D (sortedLabels hP x ∘ σ)) (assigned j p) =
      sortedEval hP p x (σ j) := by
  rw [assigned,eval_rename,sortedEval]
  apply congrArg (fun f => eval f p)
  funext o
  cases o <;> simp [sortedLabels]

def response (hP : ∀ i, (P i).IsHermitian) (x : Fin n → ℝ) (w : I → List (Fin n))
    (i : I) (j : Fin D) : ℝ :=
  realMixed (w i) (fun y => sortedEnsembleSpectrum hP y j) x

def charP (P : Fin n → Box D) := map (RingHom.id ℂ) (characteristic P)

def weightFactor (P : Fin n → Box D) (w : List (Fin n)) (j : Fin D) : Test n D :=
  assigned j (pderiv none (charP P)) ^ (2*w.length)

/-- Clearing the denominators in one row uses the same product for all charges. -/
def rowPolynomial (P : Fin n → Box D) (w : List (Fin n)) (c : Fin D → ℝ) : Test n D :=
  ∑ j, C (c j : ℂ) * assigned j (numerator (charP P) w) *
    ∏ k ∈ Finset.univ.erase j, weightFactor P w k

def chargeMinor (P : Fin n → Box D) (w : I → List (Fin n)) (c : I → Fin D → ℝ) :=
  (Matrix.of fun i l => rowPolynomial P (w i) (c l)).det

variable (hP : ∀ i, (P i).IsHermitian) {x : Fin n → ℝ}

private theorem sorted_formula (hx : x ∈ simpleEnsembleLocus hP) (j : Fin D) :
    sortedEval hP (pderiv none (charP P)) x j ≠ 0 ∧ ∀ w,
      (realMixed w (fun y => sortedEnsembleSpectrum hP y j) x : ℂ) =
        sortedEval hP (numerator (charP P) w) x j /
        sortedEval hP (pderiv none (charP P)) x j ^ (2*w.length) := by
  have h := sorted_root_differentials P (RingHom.id ℂ) P rfl hP x hx j
  exact ⟨h.1,fun w => (h.2 w).2⟩

private def denom (x : Fin n → ℝ) (σ : Equiv.Perm (Fin D)) (w : List (Fin n)) (j : Fin D) :=
  sortedEval hP (pderiv none (charP P)) x (σ j) ^ (2*w.length)

private theorem denom_ne (hx : x ∈ simpleEnsembleLocus hP) (σ : Equiv.Perm (Fin D))
    (w : List (Fin n)) (j : Fin D) : denom hP x σ w j ≠ 0 :=
  pow_ne_zero _ (sorted_formula hP hx (σ j)).1

private theorem charge_row_eval (hx : x ∈ simpleEnsembleLocus hP) (σ : Equiv.Perm (Fin D))
    (w : List (Fin n)) (c : Fin D → ℝ) :
    eval (assignRoots (realEmbed x) D (sortedLabels hP x ∘ σ)) (rowPolynomial P w c) =
      (∏ k, denom hP x σ w k) *
      ((∑ j, realMixed w (fun y => sortedEnsembleSpectrum hP y (σ j)) x * c j : ℝ) : ℂ) := by
  simp only [rowPolynomial,map_sum,map_prod,map_mul,eval_C,weightFactor,map_pow,
    eval_assigned,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [(sorted_formula hP hx (σ j)).2 w,←Finset.mul_prod_erase Finset.univ
    (denom hP x σ w) (Finset.mem_univ j)]
  let m := sortedEval hP (numerator (charP P) w) x (σ j)
  change (c j : ℂ) * m * (∏ k ∈ Finset.univ.erase j, denom hP x σ w k) =
    _ * (m / denom hP x σ w j * (c j : ℂ))
  have hz := denom_ne hP hx σ w j
  field_simp [hz]

theorem eval_chargeMinor (hx : x ∈ simpleEnsembleLocus hP) (σ : Equiv.Perm (Fin D))
    (w : I → List (Fin n)) (c : I → Fin D → ℝ) :
    eval (assignRoots (realEmbed x) D (sortedLabels hP x ∘ σ)) (chargeMinor P w c) ≠ 0 ↔
      (pairing (response hP x w) c σ).det ≠ 0 := by
  let δ (i) := ∏ k, denom hP x σ (w i) k
  let B := pairing (response hP x w) c σ
  have hδ : ∏ i, δ i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => denom_ne hP hx σ (w i) j
  let φ := eval (assignRoots (realEmbed x) D (sortedLabels hP x ∘ σ))
  have hh : φ.mapMatrix (Matrix.of fun i l => rowPolynomial P (w i) (c l)) =
      diagonal δ * B.map Complex.ofRealHom := by
    ext i l
    rw [Matrix.diagonal_mul]
    exact charge_row_eval hP hx σ (w i) (c l)
  rw [chargeMinor,RingHom.map_det,hh,Matrix.det_mul,det_diagonal,mul_ne_zero_iff,and_iff_right hδ]
  have he : (B.map Complex.ofRealHom).det = Complex.ofRealHom B.det :=
    (Complex.ofRealHom.map_det B).symm
  rw [he]
  exact Complex.ofReal_ne_zero

#print axioms eval_chargeMinor
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
