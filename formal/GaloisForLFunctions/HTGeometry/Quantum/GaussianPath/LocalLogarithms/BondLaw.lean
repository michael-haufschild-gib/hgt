import GaloisForLFunctions.HTGeometry.FieldRigidGeneric
import GaloisForLFunctions.HTGeometry.ChainShellCentralizer
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.PrefixCoordinates
import GaloisForLFunctions.HTGeometry.RealPolynomialZeroMeasure
import GaloisForLFunctions.HTGeometry.PiMeasureAbsoluteContinuity

/-! # The local centralizer on one frozen Gaussian chain -/
open Matrix MeasureTheory MvPolynomial
namespace GaloisForLFunctions.HTGeometry.LocalLogarithms
noncomputable section

def bond {n : ℕ} (u : PathShell n) (e : Fin (n+1)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => u (.inr (e,(i,j)))

/-- The determinant and the Gram determinant for the field commutator
are nonzero at a common diagonal coupling. Consequently both tests
succeed on every bond of almost every Gaussian prefix. -/
theorem gaussian_bonds : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ n : ℕ, ∀ e : Fin (n+1),
    let J := bond (pathPauliDisorderShell ω n) e
    IsUnit J.det ∧ FieldRigid J := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro e
  let m := Fintype.card (ChainLabel (n+2))
  let f := pathCoeffEquiv n
  let idx (i j : Fin 3) : Fin m := f.symm (.inr (e,(i,j)))
  let J : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin m) ℝ) := fun i j => X (idx i j)
  let C (x : Fin m→ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => x (idx i j)
  let P := J.det*fieldGramDet J
  have ev (x : Fin m→ℝ) : eval x P=(C x).det*fieldGramDet (C x) := by
    have hx : J.map (eval x)=C x := by
      ext i j
      simp only [J,C,Matrix.map_apply,MvPolynomial.eval_X]
    rw [show eval x P=eval x J.det*eval x (fieldGramDet J) from map_mul ..,
      RingHom.map_det,fieldGramDet_map]
    change (J.map (eval x)).det*fieldGramDet (J.map (eval x))=_
    rw [hx]
  let x₀ (i : Fin m) : ℝ := match f i with
    | .inl _ => 0
    | .inr (_,a,b) => fieldRigidWitness a b
  have hw : C x₀=fieldRigidWitness := by
    ext i j
    simp only [C,x₀,idx,Equiv.apply_symm_apply]
  have hd : fieldRigidWitness.det≠0 := by
    rw [fieldRigidWitness,Matrix.det_diagonal]
    norm_num [Fin.prod_univ_three]
    change (4:ℝ)≠0
    norm_num
  have hp : P≠0 := by
    intro hz
    have hh := ev x₀
    rw [hz,map_zero,hw] at hh
    exact (mul_ne_zero hd ((fieldRigid_iff_gramDet_ne_zero _).mp fieldRigid_witness)) hh.symm
  have hnull := realMvPolynomial_zero_set_volume_fin m P hp
  have ha : ∀ᵐ x ∂centredProductGaussian (Fin m) 1, eval x P≠0 := ae_iff.mpr (by
    simpa only [centredProductGaussian,not_not] using
      (productGaussian_absolutelyContinuous m (v:=1) one_ne_zero (fun _ => 0)) hnull)
  filter_upwards [(gaussian_pauli_prefix_coordinates_law n).quasiMeasurePreserving.ae ha] with ω hω
  let u := pathPauliDisorderShell ω n
  let x (i : Fin m) := u (f i)
  change eval x P≠0 at hω
  have he : C x=bond u e := by ext i j; simp only [C,x,idx,Equiv.apply_symm_apply,bond]
  rw [ev,he] at hω
  exact ⟨isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hω),
    (fieldRigid_iff_gramDet_ne_zero _).mpr (right_ne_zero_of_mul hω)⟩

private def param {n : ℕ} (u : PathShell n) : ShellParam (n+1) :=
  (0,(fun i a => u (.inl (i,a))),bond u)

private theorem param_matrix {n : ℕ} (u : PathShell n) : shellMap (n+1) (param u)=pathHamiltonian u := by
  rw [shellMap_apply]
  change (0:ℝ) • (1 : ShellMat (n+1)) + onsitePart u + chainEdgeOp (bond u)=_
  rw [zero_smul,zero_add,pathHamiltonian,chainEdgeOp,Fintype.sum_prod_type]
  rfl

/-- The only path-local conserved generators of the frozen chain are
the original generator and scalar shifts. -/
theorem gaussian_local_centralizer : ∀ᵐ ω ∂pathPauliDisorderLaw, ∀ k : ℕ,
    let u := pathPauliDisorderShell ω (k+1)
    ∀ v : PathShell (k+1), pathHamiltonian u*pathHamiltonian v=pathHamiltonian v*pathHamiltonian u →
      ∃ a b : ℝ, pathHamiltonian v=a • pathHamiltonian u+b • (1 : ShellMat (k+2)) := by
  filter_upwards [gaussian_bonds] with ω hω k
  intro u v h
  let p := param u
  have hm : pathHamiltonian v∈chainShell (k+2) := (mem_chainShell _).mpr ⟨param v,param_matrix v⟩
  have hc := (commute_shellMap_iff (by omega : 2 ≤ k+2) p (fun e => (hω (k+1) e).1) 0
    (hω (k+1) 0).2 hm).mp
  rw [show shellMap (k+2) p=pathHamiltonian u from param_matrix u] at hc
  exact hc h

#print axioms gaussian_bonds
#print axioms gaussian_local_centralizer
end
end GaloisForLFunctions.HTGeometry.LocalLogarithms
