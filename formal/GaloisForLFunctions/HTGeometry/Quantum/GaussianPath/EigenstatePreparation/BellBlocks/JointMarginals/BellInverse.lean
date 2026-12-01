import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.EigenstatePreparation.BellBlocks.Stationarity

/-! # Local commutator inverses for the two Bell stabilizers -/

open Matrix
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev Mat (I : Type*) := Matrix I I ℂ

/-- For each nonidentity Pauli on the first spin, its commutator inverse
has norm at most one half. The inverse commutes with spectator dynamics. -/
theorem bell_inverse (R X Z C : Mat I) (hxz : Commute X Z)
    (hrx : Commute R X) (hrz : Commute R Z) (hrc : Commute R C)
    (hX : X*X=1) (hZ : Z*Z=1) (nx : ‖X‖≤1) (nz : ‖Z‖≤1) (nc : ‖C‖≤1)
    (hs : (Commute C X ∧ C*Z=-(Z*C)) ∨ (C*X=-(X*C) ∧ Commute C Z) ∨
          (C*X=-(X*C) ∧ C*Z=-(Z*C))) :
    let J := X+(Z+Z)
    ∃ (L : Mat I) (q : ℕ), 0<q ∧ 2*‖L‖≤q ∧ Commute R L ∧ J*L-L*J=q • C := by
  intro J
  have hjx : Commute J X := (Commute.refl X).add_left (hxz.symm.add_left hxz.symm)
  have hjz : Commute J Z := hxz.add_left ((Commute.refl Z).add_left (Commute.refl Z))
  have norm_prod (T : Mat I) {b : ℝ} (hT : ‖T‖≤b) : ‖T*C‖≤b :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) nc).trans hT)
  have corr (T : Mat I) (h : Commute J T) : J*(T*C)-(T*C)*J=T*(J*C-C*J) := by
    rw [←mul_assoc,h.eq,mul_assoc,mul_assoc,mul_sub]
  rcases hs with ⟨hcx,hcz⟩ | ⟨hcx,hcz⟩ | ⟨hcx,hcz⟩
  · refine ⟨Z*C,4,by decide,by have := norm_prod Z nz; norm_num; linarith only [this],hrz.mul_right hrc,?_⟩
    rw [corr Z hjz]
    have hc : J*C-C*J=Z*C+Z*C+(Z*C+Z*C) := by
      simp only [J,add_mul,mul_add,hcx.eq,hcz]
      abel
    rw [hc,mul_add,mul_add,←mul_assoc Z Z C,hZ,one_mul]
    abel
  · refine ⟨X*C,2,by decide,by have := norm_prod X nx; norm_num; linarith only [this],hrx.mul_right hrc,?_⟩
    rw [corr X hjx]
    have hc : J*C-C*J=X*C+X*C := by
      simp only [J,add_mul,mul_add,hcx,hcz.eq]
      abel
    rw [hc,mul_add,←mul_assoc X X C,hX,one_mul,two_nsmul]
  · let T := (Z+Z)-X
    have hT : ‖T‖≤3 := (norm_sub_le _ _).trans (by linarith only [norm_add_le Z Z,nx,nz])
    refine ⟨T*C,6,by decide,by have := norm_prod T hT; norm_num; linarith only [this],
      ((hrz.add_right hrz).sub_right hrx).mul_right hrc,?_⟩
    have hTJ : T*J=(1:Mat I)+1+1 := by
      simp only [T,J,sub_mul,add_mul,mul_add,hxz.eq,hX,hZ]
      abel
    have hc : C*J= -(J*C) := by simp only [J,mul_add,add_mul,hcx,hcz,neg_add_rev]; abel
    rw [corr T ((hjz.add_right hjz).sub_right hjx),hc,sub_neg_eq_add,mul_add,←mul_assoc,hTJ,add_mul,add_mul,one_mul]
    abel

#print axioms bell_inverse
end
end GaloisForLFunctions.HTGeometry.EigenstatePreparation.BellBlocks.JointMarginals
