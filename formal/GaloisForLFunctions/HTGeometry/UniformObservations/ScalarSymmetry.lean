import GaloisForLFunctions.HTGeometry.UniformObservations.IntrinsicMetric

/-!
# All linear changes preserving the scalar

A complex linear bijection preserving the scalar preserves the entire
polarized form and its pure locus. For real returns it is automatically
an isometry for the recovered inner product and conjugates the vector
echo. No action on the original alternatives is assumed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic

open Reality

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def Preserves (R : V → ℂ) (S : W → ℂ) (e : V ≃ₗ[ℂ] W) : Prop := ∀ z, S (e z) = R z

namespace Preserves

section Vector

variable {R : V → ℂ} {S : W → ℂ} {e : V ≃ₗ[ℂ] W} (f : Preserves R S e)
include f

theorem inverse : Preserves S R e.symm := fun w =>
  (f (e.symm w)).symm.trans (congrArg S (e.apply_symm_apply _))

theorem differences (z w : V) : difference S (e z) (e w) = difference R z w := by
  simp only [difference,← e.map_smul,← e.map_add,← map_sub e,f _]

theorem quadratic_map (z w : V) : quadratic S (e z) (e w) = quadratic R z w := by
  simp only [quadratic,← e.map_smul,f.differences]

theorem form_map (z a b : V) : form S (e z) (e a) (e b) = form R z a b := by
  simp only [form,← e.map_add,f.quadratic_map]

theorem pure_map (z : V) : Pure S (e z) ↔ Pure R z := by
  constructor
  · intro p a b c d
    simpa only [f.form_map] using p (e a) (e b) (e c) (e d)
  · intro p a b c d
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    obtain ⟨c,rfl⟩ := e.surjective c
    obtain ⟨d,rfl⟩ := e.surjective d
    simp only [f.form_map,p a b c d]

theorem metric_pull {H : W → W → ℂ} (g : FitsMetric S H) :
    FitsMetric R (fun z w => H (e z) (e w)) := by
  refine ⟨fun x y w => ?_,fun z p w => ?_⟩
  · simp only [e.map_add,g.1]
  · rw [← f z,g.2 _ ((f.pure_map _).mpr p),f.form_map]

end Vector

variable {E F : Type*} [Fintype E] [Fintype F] {N : Set (Set E)} {M : Set (Set F)}
  {e : (E → ℂ) ≃ₗ[ℂ] (F → ℂ)} (f : Preserves (returned N) (returned M) e)

include f

theorem real (h : RealReturn N) : RealReturn M := by
  intro w
  obtain ⟨z,rfl⟩ := e.surjective w
  rw [f z,h z]

theorem isometry (h : RealReturn N) (z w : E → ℂ) :
    overlap (e z) (e w) = overlap z w := by
  have a := (metric_iff h).mp (f.metric_pull (overlap_fits (f.real h)))
  exact congrFun (congrFun a z) w

theorem mass_map (h : RealReturn N) (z : E → ℂ) : mass (e z) = mass z := by
  have a := f.isometry h z z
  rwa [overlap_self,overlap_self,Complex.ofReal_inj] at a

theorem echo_map (h : RealReturn N) (z : E → ℂ) : echo M (e z) = e (echo N z) := by
  have pair (w : F → ℂ) : overlap (echo M (e z)) w = overlap (e (echo N z)) w := by
    obtain ⟨u,rfl⟩ := e.surjective w
    rw [f.isometry h,echo_form (f.real h).tests.pairs _ _,echo_form h.tests.pairs _ _,f.form_map]
  funext x
  simpa only [overlap_probe] using pair (indicator {x})

#print axioms form_map
#print axioms pure_map
#print axioms isometry
#print axioms mass_map
#print axioms echo_map

end Preserves

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Intrinsic
