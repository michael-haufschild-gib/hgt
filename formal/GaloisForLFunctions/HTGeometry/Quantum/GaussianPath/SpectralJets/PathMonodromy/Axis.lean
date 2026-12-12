import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Split
import GaloisForLFunctions.HTGeometry.LabeledPolynomialMatrixPath

/-! # Affine label transport between any two regular field strengths -/

open Matrix unitInterval
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {θ J : Type} {D : ℕ}

abbrev Pencil (θ : Type) (D : ℕ) := Matrix (Fin D) (Fin D) (MvPolynomial θ ℂ)

def atPoint (A : Pencil θ D) (x : θ → ℂ) : Box D :=
  A.map (MvPolynomial.eval₂Hom (RingHom.id ℂ) x)

/-- The axis is complexified only to avoid real oriented gaps.
The affine labels have no branching anywhere on this line. -/
def bridge (z w : ℝ) (s : I) : ℂ :=
  (((1-(s:ℝ))*z+(s:ℝ)*w : ℝ) : ℂ) + Complex.I * ((arc 0 1 s).2 : ℂ)

theorem continuous_bridge (z w : ℝ) : Continuous (bridge z w) := by
  have h := (continuous_arc 0 1).snd
  have hf : Continuous fun s : I => (1-(s:ℝ))*z+(s:ℝ)*w := by fun_prop
  exact (Complex.continuous_ofReal.comp hf).add
    (continuous_const.mul (Complex.continuous_ofReal.comp h))

@[simp] theorem bridge_source (z w : ℝ) : bridge z w 0 = z := by simp [bridge]
@[simp] theorem bridge_target (z w : ℝ) : bridge z w 1 = w := by simp [bridge]

theorem continuous_labels (E : J → ℝ) (q : J × Bool ≃ Fin D) (l : Fin D) :
    Continuous fun z => labels E q z l := by
  simp only [labels,layerSplitEnergy,Function.comp_apply]
  split_ifs <;> fun_prop

variable {E : J → ℝ} {q : J × Bool ≃ Fin D} {z w : ℝ}

theorem simple_labels (hz : Function.Injective (splitAxis E q z)) :
    Function.Injective (labels E q z) := by
  intro i j h
  rw [labels_real,labels_real] at h
  exact hz (Complex.ofReal_injective h)

theorem simple_bridge (he : Function.Injective E)
    (hz : Function.Injective (splitAxis E q z)) (hw : Function.Injective (splitAxis E q w))
    (s : I) : Function.Injective (labels E q (bridge z w s)) := by
  by_cases h0 : s = 0
  · rw [h0,bridge_source]
    exact simple_labels hz
  by_cases h1 : s = 1
  · rw [h1,bridge_target]
    exact simple_labels hw
  have ha (a b : J) : bridge z w s ≠ (E b : ℂ) - (E a : ℂ) := by
    intro h
    have hi := congrArg Complex.im h
    apply arc_mixing (c := 0) (t := 1) one_pos s h0 h1
    simpa [bridge] using hi
  exact (injective_layerSplitEnergy (Complex.ofReal_injective.comp he) ha).comp q.symm.injective

variable [Fintype J] [DecidableEq J]
  {M : Matrix J J ℂ} {A : Pencil θ D} {P : ℂ × ℂ → θ → ℂ}

def realizes (A : Pencil θ D) (P : ℂ × ℂ → θ → ℂ) (E : J → ℝ) (M : Matrix J J ℂ) :=
  ∀ z g, (atPoint A (P (z,g))).charpoly = (splitMatrix E M z g).charpoly

theorem axis_root (h : realizes A P E M) (q : J × Bool ≃ Fin D) (z : ℂ) (l : Fin D) :
    (atPoint A (P (z,0))).charpoly.eval (labels E q z l) = 0 := by
  rw [h z 0,splitMatrix,zero_smul,add_zero,Matrix.charpoly_diagonal,Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (q.symm l))
  simp [labels]

theorem axis_transport (hp : Continuous P) (h : realizes A P E M) (he : Function.Injective E)
    (hz : Function.Injective (splitAxis E q z)) (hw : Function.Injective (splitAxis E q w)) :
    Nonempty (LabeledPolynomialMatrixPath A (P (z,0)) (P (w,0)) (labels E q z) (labels E q w)) := by
  refine ⟨⟨⟨⟨fun s => P (bridge z w s,0),hp.comp
    ((continuous_bridge z w).prodMk continuous_const)⟩,?_,?_⟩,
    fun l => ⟨⟨fun s => labels E q (bridge z w s) l,
      (continuous_labels E q l).comp (continuous_bridge z w)⟩,?_,?_⟩,
    fun l s => axis_root h q (bridge z w s) l,simple_bridge he hz hw⟩⟩ <;> simp

#print axioms axis_transport
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
