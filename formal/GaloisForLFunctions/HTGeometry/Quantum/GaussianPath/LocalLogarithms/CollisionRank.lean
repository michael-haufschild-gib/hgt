import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.Collisions.UniquePair
import GaloisForLFunctions.HTGeometry.LocalLogarithmRigidity
import GaloisForLFunctions.HTGeometry.ProjectiveOperatorNormReturnTarget
import GaloisForLFunctions.HTGeometry.SpectralObservedOrbitDimension

/-! # Energy commutators supported on one colliding spectral pair -/
open Matrix Finset Real
namespace GaloisForLFunctions.HTGeometry.LocalLogarithms
open EmptyVisitFlux
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem turn_of_equal_phase (E : I→ℝ) {t : ℝ} {i j : I}
    (h : anchorPhase E i t=anchorPhase E j t) :
    flow (fun u => E u/(2*π)) |t| i=flow (fun u => E u/(2*π)) |t| j := by
  have hh : Complex.exp (-((t*E i:ℝ):ℂ)*Complex.I)=Complex.exp (-((t*E j:ℝ):ℂ)*Complex.I) := by
    simpa only [anchorPhase,Complex.ofReal_mul,neg_mul,mul_comm Complex.I] using h
  obtain ⟨m,hm⟩ := exists_int_of_expI_eq hh
  apply sub_eq_zero.mp
  change (((|t| *(E i/(2*π)):ℝ):UnitAddCircle))-((|t| *(E j/(2*π)):ℝ):UnitAddCircle)=0
  rw [←AddCircle.coe_sub]
  apply (AddCircle.coe_eq_zero_iff 1).mpr
  rcases le_total 0 t with ht|ht
  · refine ⟨-m,?_⟩
    rw [abs_of_nonneg ht,zsmul_eq_mul,mul_one,Int.cast_neg,←mul_div_assoc,←mul_div_assoc,←sub_div]
    exact ((div_eq_iff two_pi_pos.ne').mpr (by linarith only [hm])).symm
  · refine ⟨m,?_⟩
    rw [abs_of_nonpos ht,zsmul_eq_mul,mul_one,←mul_div_assoc,←mul_div_assoc,←sub_div]
    exact ((div_eq_iff two_pi_pos.ne').mpr (by linarith only [hm])).symm

/-- At a nonzero time the collection of all nontrivial phase ties
involves at most two energy lines. -/
private theorem collision_support (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) {t : ℝ} (ht : t≠0) :
    ∃ S : Finset I, S.card ≤ 2 ∧ ∀ i j, i≠j → anchorPhase E i t=anchorPhase E j t → i∈S := by
  by_cases h : ∃ i j, E j < E i ∧ anchorPhase E i t=anchorPhase E j t
  · obtain ⟨a,b,hab,hp⟩ := h
    refine ⟨{a,b},Finset.card_insert_le .. |>.trans (by simp),?_⟩
    intro i j hij hz
    have uni (x y : I) (hxy : E y < E x) (he : anchorPhase E x t=anchorPhase E y t) : (x,y)=(a,b) :=
      Collisions.unique_positive_collision E hi |t| (abs_pos.mpr ht) x y a b hxy hab
        (turn_of_equal_phase E he) (turn_of_equal_phase E hp)
    rcases lt_or_gt_of_ne (hi.injective.ne hij) with hlt|hgt
    · have he := congrArg Prod.snd (uni j i hlt hz.symm)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he))
    · have he := congrArg Prod.fst (uni i j hgt hz)
      exact Finset.mem_insert.mpr (Or.inl he)
  · refine ⟨∅,by simp,?_⟩
    intro i j hij hz
    rcases lt_or_gt_of_ne (hi.injective.ne hij) with hlt|hgt
    · exact (h ⟨j,i,hlt,hz.symm⟩).elim
    · exact (h ⟨i,j,hgt,hz⟩).elim

private theorem diagonal_bracket_rank (E : I→ℝ) (hi : MaximallyProjectiveEnergy E) {t : ℝ} (ht : t≠0)
    (A : Matrix I I ℂ) (hc : diagonal (fun i => anchorPhase E i t)*A=A*diagonal (fun i => anchorPhase E i t)) :
    (diagonal (fun i => (E i:ℂ))*A-A*diagonal (fun i => (E i:ℂ))).rank ≤ 2 := by
  classical
  obtain ⟨S,hS,hcover⟩ := collision_support E hi ht
  let L := diagonal (fun i => (E i:ℂ))*A-A*diagonal (fun i => (E i:ℂ))
  let w (i : I) : ℂ := if i∈S then 1 else 0
  have hm : diagonal w*L=L := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hs : i∈S
    · simp only [w,if_pos hs,one_mul]
    rw [show w i=0 from if_neg hs,zero_mul]
    change 0=((diagonal (fun i => (E i:ℂ))*A) i j)-((A*diagonal (fun i => (E i:ℂ))) i j)
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hij : i=j
    · subst j; rw [mul_comm]; simp
    have he : anchorPhase E i t≠anchorPhase E j t := fun h => hs (hcover i j hij h)
    have hh := congrFun (congrFun hc i) j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (A i j)] at hh
    have hz : A i j=0 := by
      by_contra hn
      exact he (mul_right_cancel₀ hn hh)
    rw [hz,mul_zero,zero_mul,sub_zero]
  have hr : (diagonal w).rank=S.card := by
    rw [Matrix.rank_diagonal]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by simp [w]))).trans (Fintype.card_coe S)
  exact ((congrArg Matrix.rank hm).symm.le.trans (Matrix.rank_mul_le_left _ _)).trans (hr.le.trans hS)

/-- Even at a collision, a conserved observable of a single nonzero
evolution can mix at most two distinct energy lines. -/
theorem evolution_commutator_rank (H : selfAdjoint (Matrix I I ℂ)) (hi : MaximallyProjectiveEnergy H.2.isHermitian.eigenvalues)
    {t : ℝ} (ht : t≠0) (A : Matrix I I ℂ) (hA : unitaryEvolution H.val t*A=A*unitaryEvolution H.val t) :
    (H.val*A-A*H.val).rank ≤ 2 := by
  let E := H.2.isHermitian.eigenvalues
  let g := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) H.2.isHermitian.eigenvectorUnitary
  let X := g.symm A
  have hX : g X=A := g.apply_symm_apply A
  have hu : g (diagonal (fun i => anchorPhase E i t))=unitaryEvolution H.val t :=
    (unitaryEvolution_spectral H.2.isHermitian t).symm
  have hE : g (diagonal (fun i => (E i:ℂ)))=H.val := (isHermitian_eq_conj_diagonal H.2.isHermitian).symm
  let P := diagonal (fun i => anchorPhase E i t)
  have hP : g P=unitaryEvolution H.val t := hu
  have hcomm : P*X=X*P := by
    apply g.injective
    rw [map_mul,map_mul]
    change g P*g X=g X*g P
    rwa [hP,hX]
  have hc := diagonal_bracket_rank E hi ht X hcomm
  let L := diagonal (fun i => (E i:ℂ))*X-X*diagonal (fun i => (E i:ℂ))
  have hl : g L=H.val*A-A*H.val := by
    rw [show L=diagonal (fun i => (E i:ℂ))*X-X*diagonal (fun i => (E i:ℂ)) from rfl,map_sub,map_mul,map_mul]
    change g (diagonal (fun i => (E i:ℂ)))*g X-g X*g (diagonal (fun i => (E i:ℂ)))=_
    rw [hE,hX]
  rw [←hl]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hc

#print axioms evolution_commutator_rank
end
end GaloisForLFunctions.HTGeometry.LocalLogarithms
