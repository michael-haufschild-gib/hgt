import GaloisForLFunctions.HTGeometry.Quantum.DisjointSiteCircuitApproximation

/-! # A Hermitian exchange observable with maximal contrast at a half turn -/
open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.Startup.ObservableSupport
noncomputable section

/-- Interchanging the two lines of an antipodal phase pair gives a
Hermitian observable whose conjugate equals its negative. -/
theorem half_gap_exchange {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ}
    (h : H.IsHermitian) (i j : I) (hg : h.eigenvalues i≠h.eigenvalues j) :
    let t := Real.pi/(h.eigenvalues i-h.eigenvalues j)
    let U := unitaryEvolution H t
    ∃ A : Matrix I I ℂ, A.IsHermitian ∧ A≠0 ∧ ‖U*A-A*U‖=2*‖A‖ := by
  intro t U
  let p (l : I) := anchorPhase h.eigenvalues l t
  have hp : p i= -p j := by
    have ht : t*(h.eigenvalues i-h.eigenvalues j)=Real.pi := div_mul_cancel₀ _ (sub_ne_zero.mpr hg)
    have hphase : -(Complex.I*((t:ℂ)*h.eigenvalues i))=
        -(Complex.I*((t:ℂ)*h.eigenvalues j))+(-(Real.pi:ℂ)*Complex.I) := by
      have hh := congrArg Complex.ofReal ht
      push_cast at hh
      rw [←hh]; ring
    change Complex.exp _= -Complex.exp _
    have hpi : Complex.exp (-(Real.pi:ℂ)*Complex.I)= -1 := by
      rw [neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]; norm_num
    rw [hphase,Complex.exp_add,hpi,mul_neg_one]
  let X : Matrix I I ℂ := fun k l => if k=i ∧ l=j ∨ k=j ∧ l=i then 1 else 0
  have hX : X.IsHermitian := by
    ext a b
    change star (X b a)=X a b
    by_cases haz : a=i ∧ b=j ∨ a=j ∧ b=i
    · have hbz : b=i ∧ a=j ∨ b=j ∧ a=i := by tauto
      simp only [X,if_pos haz,if_pos hbz,star_one]
    · have hbz : ¬(b=i ∧ a=j ∨ b=j ∧ a=i) := by tauto
      simp only [X,if_neg haz,if_neg hbz,star_zero]
  have hne : X≠0 := by
    intro hh
    exact (one_ne_zero : (1:ℂ)≠0) (by simpa [X] using congrFun (congrFun hh i) j)
  let D := diagonal p
  have hd : D*X= -(X*D) := by
    ext a b
    change (diagonal p*X) a b= -((X*diagonal p) a b)
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hh : a=i ∧ b=j ∨ a=j ∧ b=i
    · rw [show X a b=1 from if_pos hh,mul_one,one_mul]
      rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hp
      · rw [hp,neg_neg]
    · rw [show X a b=0 from if_neg hh,mul_zero,zero_mul,neg_zero]
  let g := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) h.eigenvectorUnitary
  have hU : g D=U := (unitaryEvolution_spectral h t).symm
  have hA : (g X).IsHermitian := (map_star g X).symm.trans (congrArg g hX)
  refine ⟨g X,hA,fun hz => hne (g.injective (hz.trans (map_zero g).symm)),?_⟩
  have ha : U*g X= -(g X*U) := by simpa only [map_mul,map_neg,hU] using congrArg g hd
  rw [ha,show -(g X*U)-g X*U= -((2:ℝ) • (g X*U)) by rw [two_smul]; abel,
    norm_neg,norm_smul,
    CStarRing.norm_mul_mem_unitary _ (unitaryEvolution_mem_unitary h.isSelfAdjoint t)]
  norm_num

#print axioms half_gap_exchange
end
end GaloisForLFunctions.HTGeometry.Startup.ObservableSupport
