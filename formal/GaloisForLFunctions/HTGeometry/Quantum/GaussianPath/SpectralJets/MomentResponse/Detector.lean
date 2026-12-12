import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.LinearPencil

/-! # A determinant of degree at most K² without spectral denominators -/

open Matrix MvPolynomial Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
noncomputable section
variable {K D : ℕ} {R S ι : Type*} [CommRing R] [CommRing S]

/-- Odd power traces with one marked generator. -/
def block (H : Matrix (Fin D) (Fin D) R)
    (A : Fin K → Matrix (Fin D) (Fin D) R) : Matrix (Fin K) (Fin K) R :=
  Matrix.of fun i j => (H^(2*i.val+1) * A j).trace

theorem map_block (φ : R →+* S) (H : Matrix (Fin D) (Fin D) R)
    (A : Fin K → Matrix (Fin D) (Fin D) R) :
    φ.mapMatrix (block H A) = block (φ.mapMatrix H) (fun j => φ.mapMatrix (A j)) := by
  ext i j
  change φ (trace (H^(2*i.val+1) * A j)) =
    trace ((φ.mapMatrix H)^(2*i.val+1) * φ.mapMatrix (A j))
  rw [←map_pow,←map_mul]
  simp only [trace,map_sum,diag_apply,RingHom.mapMatrix_apply,Matrix.map_apply]

variable [Fintype ι] (P : ι → Matrix (Fin D) (Fin D) R) (a : Fin K → ι)

def detector : MvPolynomial ι R :=
  (block (pencil P) (fun j => (C : R →+* MvPolynomial ι R).mapMatrix (P (a j)))).det

theorem detector_eval (φ : R →+* S) (x : ι → S) :
    eval₂Hom φ x (detector P a) =
      (block (∑ i, x i • (P i).map φ) (fun j => (P (a j)).map φ)).det := by
  rw [detector,RingHom.map_det,map_block,eval_pencil]
  congr 2
  funext j
  ext i l
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,eval₂Hom_C]

private theorem power_bound [Nontrivial R] (m : ℕ) (i j : Fin D) :
    ((pencil P ^ m) i j).totalDegree ≤ m := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ m ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact totalDegree_finsetSum_le fun b _ =>
      (totalDegree_mul ..).trans (Nat.add_le_add (ih b) (pencil_degree P b j))

theorem odd_degree (K : ℕ) : (∑ i : Fin K, (2*i.val+1)) = K^2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2*i+1)]
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    ring

theorem detector_degree [Nontrivial R] : (detector P a).totalDegree ≤ K^2 := by
  let A := block (pencil P) (fun j => (C : R →+* MvPolynomial ι R).mapMatrix (P (a j)))
  have h (i j : Fin K) : (A i j).totalDegree ≤ 2*i.val+1 := by
    simp only [A,block,Matrix.of_apply,trace,diag_apply]
    apply totalDegree_finsetSum_le
    intro l _
    change (((pencil P)^(2*i.val+1) *
      (C : R →+* MvPolynomial ι R).mapMatrix (P (a j))) l l).totalDegree ≤ _
    rw [Matrix.mul_apply]
    apply totalDegree_finsetSum_le
    intro b _
    apply (totalDegree_mul ..).trans
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,totalDegree_C,add_zero]
    exact power_bound P _ l b
  change A.det.totalDegree ≤ _
  rw [←Matrix.det_transpose,Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro e _
  rw [←map_intCast (C : R →+* MvPolynomial ι R)]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add,←odd_degree K]
  exact (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ => h i (e i))

#print axioms detector_degree
#print axioms detector_eval
end
end GaloisForLFunctions.HTGeometry.SpectralJets.MomentResponse
