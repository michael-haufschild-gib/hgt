import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.CircuitTargets.ProductFrames.Triad
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCoordinates
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IntegralSublevel

/-! # The local frame detector on a Gaussian chain

The three columns have degrees one, two and two. One constant choice
of fields and bonds makes the determinant nonzero at every interior
site. Thus a degree-five sublevel estimate is uniform in the site
and the size of the register. -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ProductFrames
noncomputable section
open MeasureTheory MvPolynomial ProbabilityTheory SpectralJets

variable {n : ℕ} {R : Type} [CommRing R]

abbrev Node (n : ℕ) := Fin (n+2)
abbrev Edge (n : ℕ) := Fin (n+1)

def field (u : PathLabel n → R) (s : Node n) (a : Fin 3) := u (.inl (s,a))

def bond (u : PathLabel n → R) (e : Edge n) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun a b => u (.inr (e,(a,b)))

def device (u : PathLabel n → R) (i : Fin n) :=
  triad (field u i.succ.castSucc) (bond u i.succ) (field u i.succ.succ)
    (bond u i.castSucc)ᵀ (field u i.castSucc.castSucc)

theorem device_map {S : Type} [CommRing S] (φ : R →+* S) (u : PathLabel n → R) (i : Fin n) :
    φ.mapMatrix (device u i) = device (φ ∘ u) i := by
  ext a b
  fin_cases b <;> simp [device,triad,columns,field,bond,Matrix.mulVec,dotProduct]

abbrev Numbered (n : ℕ) := Fin (Fintype.card (ChainLabel (n+2)))

def devicePoly (i : Fin n) : MvPolynomial (Numbered n) GaussianInt :=
  (device (fun l => X ((pathCoeffEquiv n).symm l)) i).det

private theorem degree_bound (i : Fin n) : (devicePoly i).totalDegree ≤ 5 := by
  let u := fun l => (X ((pathCoeffEquiv n).symm l) : MvPolynomial (Numbered n) GaussianInt)
  let A := device u i
  let q (j : Fin 3) : ℕ := if j=0 then 1 else 2
  have h (a b : Fin 3) : (A a b).totalDegree ≤ q b := by
    fin_cases b
    · exact (totalDegree_X _).le
    · change (∑ j, u (.inr (i.succ,(a,j))) * u (.inl (i.succ.succ,j))).totalDegree ≤ 2
      apply totalDegree_finsetSum_le
      intro j _
      apply (totalDegree_mul ..).trans
      exact Nat.add_le_add (totalDegree_X _).le (totalDegree_X _).le
    · change (∑ j, u (.inr (i.castSucc,(j,a))) * u (.inl (i.castSucc.castSucc,j))).totalDegree ≤ 2
      apply totalDegree_finsetSum_le
      intro j _
      apply (totalDegree_mul ..).trans
      exact Nat.add_le_add (totalDegree_X _).le (totalDegree_X _).le
  change A.det.totalDegree ≤ _
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro e _
  rw [←map_intCast (C : GaussianInt →+* MvPolynomial (Numbered n) GaussianInt)]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  have hq : ∑ j, q j = 5 := by simp [q,Fin.sum_univ_three]
  exact (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum fun j _ => h (e j) j).trans_eq hq)

theorem device_eval (u : PathLabel n → ℝ) (i : Fin n) :
    eval₂Hom GaussianInt.toComplex (fun j => (u (pathCoeffEquiv n j):ℂ)) (devicePoly i) =
      ((device u i).det:ℂ) := by
  change _ = Complex.ofRealHom (device u i).det
  rw [devicePoly,RingHom.map_det,device_map,RingHom.map_det,device_map]
  congr 2
  funext l
  simp

private def trial (n : ℕ) : PathLabel n → ℝ
  | .inl (_,a) => if a=0 then 1 else 0
  | .inr (_,(a,b)) => if (a=1 ∧ b=0) ∨ (a=0 ∧ b=2) then 1 else 0

private theorem nonzero (i : Fin n) : MvPolynomial.map GaussianInt.toComplex (devicePoly i) ≠ 0 := by
  intro he
  have h := congrArg (eval (fun j => (trial n (pathCoeffEquiv n j):ℂ))) he
  rw [eval_map,map_zero] at h
  have heval := (device_eval (trial n) i).symm.trans h
  have ht : device (trial n) i=1 := by
    have h₀ : (0:Fin 3) ≠ 2 := by omega
    have h₁ : (1:Fin 3) ≠ 2 := by omega
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [device,triad,columns,field,bond,trial,mulVec,dotProduct,h₀,h₁,h₀.symm,h₁.symm]
  simp [ht] at heval

theorem device_small (i : Fin n) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    pathPauliDisorderLaw {ω | |(device (pathPauliDisorderShell ω n) i).det| < r^5} ≤
      ENNReal.ofReal (10*r) := by
  let F (ω : PathPauliDisorder) (j : Numbered n) := pathPauliDisorderShell ω n (pathCoeffEquiv n j)
  let A := {x : Numbered n → ℝ |
    ‖eval₂Hom GaussianInt.toComplex (fun j => (x j:ℂ)) (devicePoly i)‖ < r^5}
  have hp := gaussian_pauli_prefix_coordinates_law n
  apply le_trans _ ((Measure.le_map_apply (μ:=pathPauliDisorderLaw) hp.measurable.aemeasurable A).trans ?_)
  · apply measure_mono
    intro ω hω
    change ‖eval₂Hom GaussianInt.toComplex (fun j => (F ω j:ℂ)) (devicePoly i)‖ < r^5
    unfold F
    rw [device_eval,Complex.norm_real,Real.norm_eq_abs]
    exact hω
  · rw [hp.map_eq]
    exact (gaussianInt_sublevel_of_degree_le _ 5 (degree_bound i) (nonzero i) hr hr').trans_eq
      (by norm_num)

#print axioms device_small

end
end GaloisForLFunctions.HTGeometry.ProductFrames
