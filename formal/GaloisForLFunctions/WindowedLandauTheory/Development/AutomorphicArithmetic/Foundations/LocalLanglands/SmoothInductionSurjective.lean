import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SmoothInductionAdjunction

/-! Smooth induction after restriction along a surjective homomorphism
recovers the original representation by evaluation at the identity. -/

noncomputable section

namespace Representation

variable {G H V : Type*} [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V]

def smoothInductionEquiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : H →* G) {ρ : Representation ℂ H V} {τ : Representation ℂ H W}
    (e : ρ.Equiv τ) : (smoothInduction f ρ).Equiv (smoothInduction f τ) := by
  let T := smoothInductionMap f e.toIntertwiningMap
  refine IntertwiningMap.ofBijective T
    ⟨smoothInductionMap_injective f e.toIntertwiningMap (EquivLike.injective e), ?_⟩
  intro u
  refine ⟨smoothInductionMap f e.symm.toIntertwiningMap u, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change e (e.symm (u.val.val x)) = u.val.val x
  exact e.apply_symm_apply _

def smoothInductionCompEquivOfSurjective (f : H →* G) (hf : Function.Surjective f)
    (π : Representation ℂ G V) (hπ : ∀ v : V, IsOpen {g : G | π g v = v}) :
    π.Equiv (smoothInduction f (π.comp f)) := by
  let e := smoothInductionHomEquiv f π (π.comp f) hπ
  let j := e.symm (IntertwiningMap.id (π.comp f))
  have he (v : V) : (j v).val.val 1 = v := by
    have h := e.apply_symm_apply (IntertwiningMap.id (π.comp f))
    exact congrArg (fun T : IntertwiningMap (π.comp f) (π.comp f) => T v) h
  refine IntertwiningMap.ofBijective j ⟨?_, ?_⟩
  · intro v w hvw
    simpa only [he] using
      congrArg (fun u : (coind f (π.comp f)).smoothVectors => u.val.val 1) hvw
  · intro u
    refine ⟨u.val.val 1, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext x
    obtain ⟨a, rfl⟩ := hf x
    have h₁ := smoothInduction_equivariance f (π.comp f) (j (u.val.val 1)) a 1
    have h₂ := smoothInduction_equivariance f (π.comp f) u a 1
    rw [mul_one] at h₁ h₂
    change (j (u.val.val 1)).val.val (f a) = u.val.val (f a)
    rw [h₁, h₂, he]

end Representation

#print axioms Representation.smoothInductionCompEquivOfSurjective
#print axioms Representation.smoothInductionEquiv
