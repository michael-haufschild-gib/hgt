import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Detour.Exchange
import GaloisForLFunctions.HTGeometry.ExtensionStepQuadraticOrbit

/-! # Coupled doublets in the split spectrum of a terminal spin -/

open Matrix
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {J : Type} {D : ℕ}

def distinctGaps (E : J → ℝ) : Prop :=
  ∀ a b i j : J, a ≠ b → i ≠ j → E b-E a = E j-E i → (a,b)=(i,j)

def splitLevel (E : J → ℝ) (z : ℝ) (x : J × Bool) :=
  E x.1 + if x.2 then -(z/2) else z/2

def splitAxis (E : J → ℝ) (q : J × Bool ≃ Fin D) (z : ℝ) :=
  splitLevel E z ∘ q.symm

def labels (E : J → ℝ) (q : J × Bool ≃ Fin D) (z : ℂ) :=
  layerSplitEnergy (fun i => (E i : ℂ)) z ∘ q.symm

theorem continuous_splitAxis (E : J → ℝ) (q : J × Bool ≃ Fin D) :
    Continuous (splitAxis E q) := by
  apply continuous_pi
  intro l
  simp only [splitAxis,Function.comp_apply,splitLevel]
  split_ifs <;> fun_prop

theorem labels_real (E : J → ℝ) (q : J × Bool ≃ Fin D) (z : ℝ) (l : Fin D) :
    labels E q z l = (splitAxis E q z l : ℂ) := by
  simp only [labels,layerSplitEnergy,splitAxis,splitLevel,Function.comp_apply]
  split_ifs <;> push_cast <;> rfl

variable {E : J → ℝ} {a b : J}

theorem split_sub (E : J → ℝ) (q : J × Bool ≃ Fin D) (a b : J) (z : ℝ) :
    splitAxis E q z (q (a,false)) - splitAxis E q z (q (b,true)) = z-(E b-E a) := by
  simp [splitAxis,splitLevel]
  ring

private theorem only_pair (he : Function.Injective E) (hg : distinctGaps E)
    (hab : a ≠ b) (i j : J)
    (h : E i + (E b-E a)/2 = E j + -((E b-E a)/2)) : i=a ∧ j=b := by
  have h' : E j-E i = E b-E a := by linarith only [h]
  have hij : i ≠ j := by
    rintro rfl
    exact hab (he (by linarith only [h']))
  exact Prod.mk.inj (hg i j a b hij hab h')

/-- Every nonzero oriented gap yields exactly one pair of colliding labels. -/
theorem split_crossing (he : Function.Injective E) (hg : distinctGaps E)
    (hab : a ≠ b) (q : J × Bool ≃ Fin D) :
    crossing (splitAxis E q (E b-E a)) (q (a,false)) (q (b,true)) := by
  refine ⟨sub_eq_zero.mp ((split_sub E q a b _).trans (sub_self _)),?_⟩
  intro u v
  obtain ⟨⟨i,s⟩,rfl⟩ := q.surjective u
  obtain ⟨⟨j,t⟩,rfl⟩ := q.surjective v
  intro h
  cases s <;> cases t <;>
    simp only [splitAxis,Function.comp_apply,Equiv.symm_apply_apply,splitLevel,
      Bool.false_eq_true,if_false,if_true] at h
  · rw [he (add_right_cancel h)]
    exact .inl rfl
  · obtain ⟨rfl,rfl⟩ := only_pair he hg hab i j h
    exact .inr (.inl ⟨rfl,rfl⟩)
  · obtain ⟨rfl,rfl⟩ := only_pair he hg hab j i h.symm
    exact .inr (.inr ⟨rfl,rfl⟩)
  · rw [he (add_right_cancel h)]
    exact .inl rfl

def exchangeBond (M : Matrix J J ℂ) (q : J × Bool ≃ Fin D) :=
  reindex q q (layerCrossPerturbation M)

theorem exchangeBond_hermitian {M : Matrix J J ℂ} (hM : M.IsHermitian)
    (q : J × Bool ≃ Fin D) : (exchangeBond M q).IsHermitian := by
  have h : (layerCrossPerturbation M).IsHermitian := by
    ext x y
    by_cases he : x.2 = y.2
    · simp [layerCrossPerturbation,he]
    · rw [conjTranspose_apply,layerCrossPerturbation_apply_cross (Ne.symm he),
        layerCrossPerturbation_apply_cross he]
      exact hM.apply _ _
  exact h.reindex q

theorem exchangeBond_apply (M : Matrix J J ℂ) (q : J × Bool ≃ Fin D) (a b : J) :
    exchangeBond M q (q (a,false)) (q (b,true)) = M a b := by
  simp [exchangeBond,layerCrossPerturbation]

variable [Fintype J] [DecidableEq J]

def splitMatrix (E : J → ℝ) (M : Matrix J J ℂ) (z g : ℂ) :=
  diagonal (layerSplitEnergy (fun i => (E i : ℂ)) z) + g • layerCrossPerturbation M

theorem plane_charpoly (E : J → ℝ) (M : Matrix J J ℂ) (q : J × Bool ≃ Fin D)
    (x : ℝ × ℝ) :
    (plane (splitAxis E q) (exchangeBond M q) x).charpoly =
      (splitMatrix E M x.1 x.2).charpoly := by
  have h : plane (splitAxis E q) (exchangeBond M q) x = reindex q q (splitMatrix E M x.1 x.2) := by
    ext i j
    simp only [plane,exchangeBond,splitMatrix,reindex_apply,submatrix_apply,Matrix.add_apply,
      Matrix.smul_apply,diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp only [if_true]
      exact congrArg (· + _) (labels_real E q x.1 i).symm
    · simp only [hij,q.symm.injective.ne hij,if_false]
  rw [h,Matrix.charpoly_reindex]

#print axioms split_crossing
#print axioms plane_charpoly
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
