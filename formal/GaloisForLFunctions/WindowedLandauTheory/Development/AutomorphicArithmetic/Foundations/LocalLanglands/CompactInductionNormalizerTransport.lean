import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactFixedProjectionTransport
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.InductionSupportRepresentations

/-! A normalizing automorphism transports inducing functions and
their smoothness. The transport applies the coefficient intertwiner
after pulling back by the inverse automorphism. -/

noncomputable section

namespace Representation

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (P : Subgroup G) (ρ : Representation ℂ P V)
    (a : G ≃ₜ* G) (hP : P.map a.toMonoidHom = P) (A : V →ₗ[ℂ] V)

include hP in
private theorem mapsTo_subgroup : Set.MapsTo a P P := by
  intro p hp
  rw [← hP]
  exact ⟨p, hp, rfl⟩

include hP in
private theorem mapsTo_subgroup_symm : Set.MapsTo a.symm P P := by
  intro p hp
  rw [← hP] at hp
  obtain ⟨q, hq, heq⟩ := hp
  have he : a q = p := heq
  rwa [← he, a.symm_apply_apply]

def normalizerAutomorphismOnSubgroup : P ≃* P where
  toFun p := ⟨a p.val, mapsTo_subgroup P a hP p.2⟩
  invFun p := ⟨a.symm p.val, mapsTo_subgroup_symm P a hP p.2⟩
  left_inv p := Subtype.ext (a.symm_apply_apply p.val)
  right_inv p := Subtype.ext (a.apply_symm_apply p.val)
  map_mul' p q := Subtype.ext (map_mul a p.val q.val)

private abbrev normalizerInductionSpace := (coind P.subtype ρ).smoothVectors

variable (hA : ∀ p : P, ∀ v, A (ρ p v) = ρ (normalizerAutomorphismOnSubgroup P a hP p) (A v))

private def normalizerTransformValue (u : normalizerInductionSpace P ρ) : coindV P.subtype ρ :=
  ⟨fun g => A (u.val.val (a.symm g)), fun p g => by
    change A (u.val.val (a.symm (p.val * g))) = ρ p (A (u.val.val (a.symm g)))
    let q := (normalizerAutomorphismOnSubgroup P a hP).symm p
    have hq : q.val = a.symm p.val := rfl
    rw [map_mul, ← hq]
    have he := smoothInduction_equivariance P.subtype ρ u q (a.symm g)
    change u.val.val (q.val * a.symm g) = ρ q (u.val.val (a.symm g)) at he
    rw [he, hA, MulEquiv.apply_symm_apply]⟩

def smoothInductionNormalizerTransform : normalizerInductionSpace P ρ →ₗ[ℂ] normalizerInductionSpace P ρ where
  toFun u := by
    let τ : Representation ℂ G (coindV P.subtype ρ) := coind P.subtype ρ
    let v := normalizerTransformValue P ρ a hP A hA u
    let H := (τ.vectorStabilizer u.val).comap a.symm.toMonoidHom
    refine ⟨v, (τ.mem_smoothVectors v).mpr
      (τ.isOpen_vectorStabilizer_of_open_subgroup (H := H)
        (((τ.mem_smoothVectors u.val).mp u.2).preimage a.symm.continuous) ?_)⟩
    intro k hk
    apply Subtype.ext
    funext g
    have he := congrArg Subtype.val
      (show τ (a.symm k) u.val = u.val from hk)
    change A (u.val.val (a.symm (g * k))) = A (u.val.val (a.symm g))
    rw [map_mul]
    exact congrArg A (congrFun he (a.symm g))
  map_add' _ _ := by apply Subtype.ext; apply Subtype.ext; funext g; exact map_add A _ _
  map_smul' _ _ := by apply Subtype.ext; apply Subtype.ext; funext g; exact map_smul A _ _

theorem smoothInductionNormalizerTransform_apply (u : normalizerInductionSpace P ρ) (g : G) :
    (smoothInductionNormalizerTransform P ρ a hP A hA u).val.val g = A (u.val.val (a.symm g)) :=
  rfl

theorem smoothInductionNormalizerTransform_act (x : G) (u : normalizerInductionSpace P ρ) :
    smoothInductionNormalizerTransform P ρ a hP A hA (smoothInduction P.subtype ρ x u) =
      smoothInduction P.subtype ρ (a x) (smoothInductionNormalizerTransform P ρ a hP A hA u) := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change A (u.val.val (a.symm g * x)) = A (u.val.val (a.symm (g * a x)))
  rw [map_mul, a.symm_apply_apply]

theorem smoothInductionNormalizerTransform_mem_compact (u : normalizerInductionSpace P ρ) (hu : u ∈ compactInductionSupport P ρ) :
    smoothInductionNormalizerTransform P ρ a hP A hA u ∈ compactInductionSupport P ρ := by
  obtain ⟨C, hC, hsup⟩ := hu
  refine ⟨a '' C, hC.image a.continuous, fun g hg => ?_⟩
  have he : u.val.val (a.symm g) ≠ 0 := fun hz => hg (by
    rw [smoothInductionNormalizerTransform_apply, hz, map_zero])
  obtain ⟨p, c, hc, hc'⟩ := hsup _ he
  have hg' := congrArg a hc'
  rw [a.apply_symm_apply, map_mul] at hg'
  exact ⟨normalizerAutomorphismOnSubgroup P a hP p, a c, ⟨c, hc, rfl⟩, hg'⟩

end Representation

#print axioms Representation.smoothInductionNormalizerTransform_act
#print axioms Representation.smoothInductionNormalizerTransform_mem_compact
