import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Majorana.Bonds
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Majorana.Diagonalization
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.SmoothJacobi
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PauliDetector
import GaloisForLFunctions.HTGeometry.ChainPauliFinEscape

/-! # Isospectral paths in the numbered physical coefficient space -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
open Majorana
noncomputable section
variable {K : ℕ}

/-- The physical Pauli term indexed by a diagonal or subdiagonal entry. -/
def location (i j : Fin K) : Coordinates K :=
  Fintype.equivFin (ChainLabel K) (if i = j then wall j else site j 0)

def onsiteZ (i : Fin K) : Coordinates K := Fintype.equivFin (ChainLabel K) (site i 2)

def couplings (A : Square K) (a : Coordinates K) : ℝ :=
  ∑ i, ∑ j, if a = location i j then (if i = j then A i j else -(A i j)) else 0

def physical (d w : Fin K → ℝ) := couplings (jacobi d w)

theorem smooth_physical {d : Fin K → ℝ} (hd : ∀ i, 0 < d i)
    (hi : Function.Injective fun i => d i ^ 2) (T : Finset (Fin K)) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun t => physical d (masses T t)) 0 := by
  apply contDiffAt_pi.mpr
  intro a
  unfold physical couplings
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  have h := smooth_jacobi (n:=n) hd hi T i j
  split_ifs <;> first | exact h | exact h.neg | exact contDiffAt_const

def number (A : SpinOp K) : Op (Fin (2^K)) :=
  reindex (qubitConfigFin K) (qubitConfigFin K) A

theorem generator_onsite (i : Fin K) :
    chainPauliFin K (onsiteZ i) = number (finitePauliMatrix (site i 2).val) := by
  simp only [chainPauliFin,onsiteZ,Equiv.symm_apply_apply,number]

private theorem coordinate_term {d w : Fin K → ℝ} (hd : ∀ i, 0 < d i)
    (hi : Function.Injective fun i => d i ^ 2) (hw : ∀ i, 0 < w i) (i j : Fin K) :
    ((if i=j then jacobi d w i j else -jacobi d w i j : ℝ):ℂ) • chainPauliFin K (location i j) =
      jacobi d w i j • number (left i * right j) := by
  simp only [chainPauliFin,location,Equiv.symm_apply_apply,number]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl,if_pos rfl,same_index]
    ext a b
    exact Complex.real_smul.symm
  rw [if_neg hij,if_neg hij]
  by_cases h : i.val = j.val+1
  · rw [next_index h,Complex.ofReal_neg,neg_smul]
    have hn (A : SpinOp K) : reindex (qubitConfigFin K) (qubitConfigFin K) (-A) =
        -reindex (qubitConfigFin K) (qubitConfigFin K) A := rfl
    rw [hn,smul_neg]
    apply congrArg Neg.neg
    ext a b
    exact Complex.real_smul.symm
  · rw [jacobi_band hd hi hw i j (by omega)]
    simp

/-- Every positive mass vector gives a physical nearest-neighbor chain. -/
theorem physical_matrix {d w : Fin K → ℝ} (hd : ∀ i, 0 < d i)
    (hi : Function.Injective fun i => d i ^ 2) (hw : ∀ i, 0 < w i) :
    spectralEnsembleMatrix (chainPauliFin K) (physical d w) =
      number (quadratic left right (jacobi d w)) := by
  let A := jacobi d w
  let f (i j : Fin K) (a : Coordinates K) :=
    if a = location i j then (if i=j then A i j else -A i j) else 0
  change (∑ a, ((∑ i, ∑ j, f i j a : ℝ):ℂ) • chainPauliFin K a) = _
  simp only [Complex.ofReal_sum,sum_smul]
  rw [sum_comm]
  have ht (i j : Fin K) : ∑ a, (f i j a:ℂ) • chainPauliFin K a =
      A i j • number (left i * right j) := by
    rw [sum_eq_single (location i j)]
    · simp only [f,if_true]
      exact coordinate_term hd hi hw i j
    · intro a _ ha
      simp [f,ha]
    · simp
  have hs (i : Fin K) : (∑ a, ∑ j, (f i j a:ℂ) • chainPauliFin K a) =
      ∑ j, ∑ a, (f i j a:ℂ) • chainPauliFin K a := sum_comm
  simp_rw [hs,ht]
  ext a b
  simp only [quadratic,number,A,reindex_apply,submatrix_apply,Matrix.sum_apply,Matrix.smul_apply]

#print axioms physical_matrix
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
