import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Dephasing.PairedFields.SpectralEdge.IndependentFields.LongitudinalRank.Interpolation
import GaloisForLFunctions.HTGeometry.HankelApolarity

/-! # Energy-weighted rows of the longitudinal response -/

open Polynomial Matrix Finset
namespace GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank
noncomputable section
variable {F I S B : Type*} [Field F] [Fintype I] [Fintype B]

abbrev Row (I : Type*) (g : ℕ) := Fin (g+2) ⊕ I × Fin (g+1)

/-- Powers of the energy, followed by powers weighted by each local reading. -/
def responseRows (g : ℕ) (E : S→F) (Q : S→I→F) : Matrix (Row I g) S F
  | .inl k, s => E s^k.val
  | .inr (j,k), s => Q s j * E s^k.val

private theorem sum_response (g : ℕ) (E : S→F) (Q : S→I→F) (v : Row I g→F) (s : S) :
    (∑ i, v i • responseRows g E Q i) s =
      (vecPoly (fun k => v (.inl k))).eval (E s)+
      ∑ j, Q s j * (vecPoly (fun k => v (.inr (j,k)))).eval (E s) := by
  classical
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_sum_type,Fintype.sum_prod_type,
    responseRows,vecPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- The diagonal onsite witness has independent rows through degree g
whenever each active configuration has more than g+1 spectator energies. -/
theorem binary_response_independent (g : ℕ) (hg : g+1<Fintype.card B)
    (E : (I→Bool)×B→F) (hE : ∀ z, Function.Injective (fun b => E (z,b))) :
    LinearIndependent F (responseRows g E (fun s j => if s.1 j then 1 else 0)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro v hv
  let a := vecPoly (fun k => v (.inl k))
  let p (j : I) := vecPoly (fun k => v (.inr (j,k)))
  have ha : a.natDegree<Fintype.card B := (natDegree_vecPoly_le _).trans_lt (by omega)
  have hp (j : I) : (p j).natDegree<Fintype.card B := (natDegree_vecPoly_le _).trans_lt (by omega)
  have he (z : I→Bool) (b : B) :
      a.eval (E (z,b))+(∑ j, if z j then (p j).eval (E (z,b)) else 0)=0 := by
    have h := congrFun hv (z,b)
    rw [sum_response] at h
    simpa only [ite_mul,one_mul,zero_mul,Pi.zero_apply,a,p] using h
  obtain ⟨h₁,h₂⟩ := spectator_columns (fun z b => E (z,b)) hE a p ha hp he
  rintro (k|⟨j,k⟩)
  · simpa only [a,coeff_vecPoly,coeff_zero] using congrArg (fun P : F[X] => P.coeff k) h₁
  · simpa only [p,coeff_vecPoly,coeff_zero] using congrArg (fun P : F[X] => P.coeff k) (h₂ j)

private theorem polynomial_row_kernel (g : ℕ) (E : S→F) (Q : S→I→F)
    (hind : LinearIndependent F (responseRows g E Q)) (a : F[X]) (p : I→F[X])
    (ha : a.natDegree≤g+1) (hp : ∀ j, (p j).natDegree≤g)
    (he : ∀ i, a.eval (E i)+(∑ j, Q i j*(p j).eval (E i))=0) : ∀ j, p j=0 := by
  let v : Row I g→F := Sum.elim (fun k => a.coeff k.val) (fun jk => (p jk.1).coeff jk.2.val)
  have hre : vecPoly (fun k => v (.inl k))=a :=
    vecPoly_coeff (r:=g+2) (h:=a) (Nat.lt_succ_of_le ha)
  have hrp (j : I) : vecPoly (fun k => v (.inr (j,k)))=p j :=
    vecPoly_coeff (r:=g+1) (h:=p j) (Nat.lt_succ_of_le (hp j))
  have hz : ∑ i, v i • responseRows g E Q i=0 := by
    funext i
    rw [sum_response,hre]
    calc
      _ = a.eval (E i)+∑ j, Q i j*(p j).eval (E i) := by
        apply congrArg (a.eval (E i)+·)
        exact sum_congr rfl fun j _ => congrArg (fun q : F[X] => Q i j*q.eval (E i)) (hrp j)
      _ = 0 := he i
  have hv : ∀ r, v r=0 := Fintype.linearIndependent_iff.mp hind v hz
  intro j
  have hvec : (fun k : Fin (g+1) => v (.inr (j,k)))=fun _ => 0 := funext fun k => hv (.inr (j,k))
  exact ((hrp j).symm.trans (congrArg vecPoly hvec)).trans (by simp only [vecPoly,C_0,zero_mul,sum_const_zero])

/-- A full maximal minor of the weighted rows rules out a longitudinal
phase response supported on g energy levels, even after retiming. -/
theorem no_sparse_response [Fintype S] (g : ℕ) (E : S→F) (Q : S→I→F)
    (hind : LinearIndependent F (responseRows g E Q)) (T : Finset S) (hT : T.card≤g)
    (b d : F) (u : I→F) (h : ∀ i∉T, b+d*E i+(∑ j, Q i j*u j)=0) :
    ∀ j, u j=0 :=
  forbid_sparse_affine_response E Q g (polynomial_row_kernel g E Q hind) T hT b d u h

#print axioms binary_response_independent
#print axioms no_sparse_response
end
end GaloisForLFunctions.HTGeometry.Dephasing.PairedFields.LongitudinalRank
