import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.ActiveLines
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ObservableTransport.PhaseRatios

/-! # The commutator rank bounds the exact cost of transporting an observable -/
open Matrix Finset
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.ObservableTransport
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ

private theorem rank_of_rows (X : Mat) (S : Finset I) (h : ∀ i∉S, ∀ j, X i j=0) :
    X.rank ≤ S.card := by
  let w : I→ℂ := fun i => if i∈S then 1 else 0
  have he : diagonal w*X=X := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hs : i∈S
    · simp only [w,if_pos hs,one_mul]
    · rw [show w i=0 from if_neg hs,zero_mul,h i hs j]
  have hr : (diagonal w).rank=S.card := by
    rw [Matrix.rank_diagonal]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by simp [w]))).trans (Fintype.card_coe S)
  exact ((congrArg Matrix.rank he).symm.le.trans (Matrix.rank_mul_le_left _ _)).trans hr.le

/-- Only rows belonging to nonsingleton field-ratio classes can occur
in the energy commutator. The field covers both the initial and the
transported observable, regardless of how they were selected. -/
theorem transport_rank {K : Type} [Field K] [Algebra K ℂ] {M : Mat} (h : M.IsHermitian)
    (F : IntermediateField K ℂ) (hm : EntriesIn F M) (he : ∀ i, (h.eigenvalues i:ℂ)∈F)
    (hinj : Function.Injective h.eigenvalues) (A B : Mat) (hA : EntriesIn F A) (hB : EntriesIn F B)
    (t : ℝ) (hAB : unitaryEvolution M t*A=B*unitaryEvolution M t)
    {k m L : ℕ} (hF : Algebra.trdeg K F≤(m:Cardinal)) (b : I) (σ : Fin k→I)
    (hi : AlgebraicIndependent K (fun j => anchorPhase h.eigenvalues (σ j) t/anchorPhase h.eigenvalues b t))
    (hL : Fintype.card I+m≤k+1+L) :
    (M*A-A*M).rank ≤ 2*L := by
  let p := fun i => anchorPhase h.eigenvalues i t
  obtain ⟨S,hS,hcover⟩ := active_line_count F hF p (fun _ => Complex.exp_ne_zero _) b σ hi hL
  let g := Unitary.conjStarAlgAut ℂ Mat h.eigenvectorUnitary
  let X := g.symm A
  let D := diagonal (fun i => (h.eigenvalues i:ℂ))
  let J (i : I) : Mat := diagonal (fun j => if i=j then 1 else 0)
  have hX : g X=A := g.apply_symm_apply A
  have hD : g D=M := (isHermitian_eq_conj_diagonal h).symm
  have hJ (i) : g (J i)=lineProj h i := rfl
  have hrow (i : I) (hs : i∉S) (j : I) (hij : i≠j) : X i j=0 := by
    have hh : lineProj h i*A*lineProj h j=0 := by
      by_contra hn
      exact hs (hcover i j hij (active_phase_ratio h F hm he hinj A B hA hB t hAB i j hn))
    have zero : J i*X*J j=0 := by
      apply g.injective
      change g (J i*X*J j)=g (0:Mat)
      rw [map_zero,map_mul,map_mul,hJ,hX,hJ,hh]
    have hz := congrFun (congrFun zero i) j
    simpa only [J,Matrix.mul_diagonal,Matrix.diagonal_mul,eq_self,if_true,mul_one,one_mul,Matrix.zero_apply] using hz
  have hr := rank_of_rows (D*X-X*D) S (by
    intro i hs j
    change (D*X) i j-(X*D) i j=0
    dsimp only [D]
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hij : i=j
    · subst j; rw [mul_comm]; simp
    · rw [hrow i hs j hij,mul_zero,zero_mul,sub_zero])
  have hl : g (D*X-X*D)=M*A-A*M := by rw [map_sub,map_mul,map_mul,hD,hX]
  rw [←hl]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans (hr.trans hS)

#print axioms transport_rank
end
end GaloisForLFunctions.HTGeometry.ObservableTransport
