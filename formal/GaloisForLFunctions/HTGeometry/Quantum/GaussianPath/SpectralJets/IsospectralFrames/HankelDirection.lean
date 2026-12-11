import GaloisForLFunctions.HTGeometry.ColumnDegreeDeterminant
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.WalshMoments
import Mathlib.LinearAlgebra.Vandermonde

/-! # Directional determinants of signed moment matrices -/

open Finset Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
noncomputable section

variable {K : ℕ}

/-- The two real signs of a mode. -/
def spin (x : Fin K → Bool) (k : Fin K) : ℝ := if x k then -1 else 1

/-- The compression before orthogonalizing the even and odd monomials. -/
def moments (r : ℕ) (d w : Fin K → ℝ) (x : Fin K → Bool) :
    Matrix (Fin r) (Fin r) ℝ :=
  .of fun i j => ∑ k, (d k ^ 2)^i.val * (d k ^ 2)^j.val * d k * spin x k * w k

def mask (S : Finset (Fin K)) (k : Fin K) : ℝ := if k ∈ S then 1 else 0

def nodes (d : Fin K → ℝ) (S : Finset (Fin K)) (i : Fin S.card) : ℝ :=
  d (S.equivFin.symm i).val ^ 2

/-- Restricting the masses to exactly as many sites as moments makes
the rectangular factorization square. -/
theorem moments_mask (d : Fin K → ℝ) (S : Finset (Fin K)) (x : Fin K → Bool) :
    moments S.card d (mask S) x =
      (vandermonde (nodes d S))ᵀ *
        diagonal (fun i => d (S.equivFin.symm i).val * spin x (S.equivFin.symm i).val) *
        vandermonde (nodes d S) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [moments,of_apply,mask,mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter,
    mul_diagonal,transpose_apply,vandermonde_apply,nodes]
  let f (k : Fin K) := (d k ^ 2)^i.val * (d k * spin x k) * (d k ^ 2)^j.val
  have h := Equiv.sum_comp S.equivFin.symm (fun k : S => f k.val)
  refine Eq.trans ?_ (h.trans (S.sum_attach f)).symm
  exact sum_congr rfl fun k _ => by unfold f; ring

/-- Squared Vandermonde and positive mass factors, independent of the signs. -/
def weight (d : Fin K → ℝ) (S : Finset (Fin K)) : ℝ :=
  (vandermonde (nodes d S)).det ^ 2 * ∏ k ∈ S, d k

theorem det_moments_mask (d : Fin K → ℝ) (S : Finset (Fin K)) (x : Fin K → Bool) :
    (moments S.card d (mask S) x).det = weight d S * zSetSign S x := by
  rw [moments_mask,det_mul,det_mul,det_transpose,det_diagonal]
  have h := Equiv.prod_comp S.equivFin.symm (fun k : S => d k.val * spin x k.val)
  rw [h.trans (S.prod_attach (fun k => d k * spin x k)),prod_mul_distrib,weight]
  change _ = _ * ∏ k ∈ S, spin x k
  ring

theorem weight_pos {d : Fin K → ℝ} (hd : ∀ i, 0 < d i)
    (hi : Function.Injective fun i => d i ^ 2) (S : Finset (Fin K)) :
    0 < weight d S := by
  have h : Function.Injective (nodes d S) :=
    hi.comp (Subtype.val_injective.comp S.equivFin.symm.injective)
  exact mul_pos (sq_pos_of_ne_zero (det_vandermonde_ne_zero_iff.mpr h))
    (prod_pos fun i _ => hd i)

#print axioms det_moments_mask
#print axioms weight_pos
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
