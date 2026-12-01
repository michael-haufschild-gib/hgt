import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactInductionIntegral
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactInductionNormalizerTransport
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CellVolumeTransport

/-! Transport of the unipotent quotient integral multiplies by the
relative volume of the transported reference subgroup. -/

noncomputable section

namespace Representation

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (P : Subgroup G) (ρ : Representation ℂ P V)
    (a : G ≃ₜ* G) (hP : P.map a.toMonoidHom = P) (A : V →ₗ[ℂ] V)
    (hA : ∀ p : P, ∀ v, A (ρ p v) = ρ (normalizerAutomorphismOnSubgroup P a hP p) (A v))

private abbrev normalizerInductionAction := smoothInduction P.subtype ρ
private abbrev normalizerCompactInductionSpace := (compactInductionSubrepresentation P ρ).toSubmodule

def compactInductionNormalizerTransform : normalizerCompactInductionSpace P ρ →ₗ[ℂ] normalizerCompactInductionSpace P ρ :=
  ((smoothInductionNormalizerTransform P ρ a hP A hA).domRestrict _).codRestrict _
    (fun u => smoothInductionNormalizerTransform_mem_compact P ρ a hP A hA u.val u.2)

def coinvariantsNormalizerTransform : Coinvariants ρ →ₗ[ℂ] Coinvariants ρ :=
  Coinvariants.lift ρ ((Coinvariants.mk ρ).comp A) (fun p => LinearMap.ext (fun v => by
    change Coinvariants.mk ρ (A (ρ p v)) = Coinvariants.mk ρ (A v)
    rw [hA, Coinvariants.mk_self_apply]))

@[simp]
theorem coinvariantsNormalizerTransform_mk (v : V) :
    coinvariantsNormalizerTransform P ρ a hP A hA (Coinvariants.mk ρ v) =
      Coinvariants.mk ρ (A v) :=
  rfl

private def mapCompactOpen (K : CompactOpenSubgroup G) : CompactOpenSubgroup G :=
  ⟨⟨K.val.toSubgroup.map a.toMonoidHom, a.toHomeomorph.isOpenMap _ K.val.isOpen'⟩,
    K.2.image a.continuous⟩

private def mapToMappedSubgroup (K : Subgroup G) : K →* K.map a.toMonoidHom :=
  (a.toMonoidHom.comp K.subtype).codRestrict _ fun k => ⟨k.val, k.2, rfl⟩

private theorem mapToMappedSubgroup_surjective (K : Subgroup G) :
    Function.Surjective (mapToMappedSubgroup a K) := by
  rintro ⟨y, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem compactInductionIntegral_transport (K₀ : CompactOpenSubgroup G)
    (cofinal : ∀ C : Set G, IsCompact C → ∃ K : CompactOpenSubgroup G, C ⊆ K.val)
    (u : normalizerCompactInductionSpace P ρ) :
    compactInductionIntegral P ρ K₀ cofinal (compactInductionNormalizerTransform P ρ a hP A hA u) =
      (quotientRelativeVolume P K₀.val.toSubgroup (K₀.val.toSubgroup.map a.toMonoidHom) : ℂ) •
        coinvariantsNormalizerTransform P ρ a hP A hA (compactInductionIntegral P ρ K₀ cofinal u) := by
  obtain ⟨C, hC, hU⟩ := (show u.val ∈ compactInductionSupport P ρ from u.2)
  obtain ⟨K, hK⟩ := cofinal C hC
  let L := mapCompactOpen a K
  let F := smoothInductionNormalizerTransform P ρ a hP A hA
  let v := compactInductionNormalizerTransform P ρ a hP A hA u
  let Q := coinvariantsNormalizerTransform P ρ a hP A hA
  have hv : v.val = F u.val := rfl
  have hu (g : G) (hg : u.val.val.val g ≠ 0) : ∃ p : P, ∃ k ∈ K.val, g = p.val * k := by
    obtain ⟨p, c, hc, he⟩ := hU g hg
    exact ⟨p, c, hK hc, he⟩
  have hval (g : G) : (F u.val).val.val g = A (u.val.val.val (a.symm g)) :=
    smoothInductionNormalizerTransform_apply P ρ a hP A hA u.val g
  have hV (g : G) (hg : v.val.val.val g ≠ 0) : ∃ p : P, ∃ k ∈ L.val, g = p.val * k := by
    rw [hv, hval] at hg
    obtain ⟨p, k, hk, e⟩ := hu (a.symm g) (fun hz => hg (by rw [hz, map_zero]))
    have he := congrArg a e
    rw [a.apply_symm_apply, map_mul] at he
    exact ⟨normalizerAutomorphismOnSubgroup P a hP p, a k, ⟨k, hk, rfl⟩, he⟩
  change compactInductionIntegral P ρ K₀ cofinal v =
    (quotientRelativeVolume P K₀.val.toSubgroup (K₀.val.toSubgroup.map a.toMonoidHom) : ℂ) •
      Q (compactInductionIntegral P ρ K₀ cofinal u)
  rw [compactInductionIntegral_eq_projectedAverage P ρ K₀ cofinal u K hu,
    compactInductionIntegral_eq_projectedAverage P ρ K₀ cofinal v L hV, map_smul, smul_smul]
  have hvol := quotientRelativeVolume_map_scale a hP K₀.2 K₀.val.isOpen' K.val.isOpen'
  change quotientRelativeVolume P K₀.val.toSubgroup L.val.toSubgroup = _ at hvol
  rw [hvol, Complex.ofReal_mul]
  congr 1
  let S := (coind P.subtype ρ).smoothVectors
  let σ : Representation ℂ G S := smoothInduction P.subtype ρ
  let hσ : ∀ w : S, IsOpen {g : G | σ g w = w} := smooth_smoothInduction P.subtype ρ
  let j : K.val.toSubgroup →* L.val.toSubgroup := mapToMappedSubgroup a K.val.toSubgroup
  have hj : Function.Surjective j := mapToMappedSubgroup_surjective a K.val.toSubgroup
  have hF (k : K.val.toSubgroup) (w : (coind P.subtype ρ).smoothVectors) :
      F (σ k.val w) = σ (j k).val (F w) := by
    change F (σ k.val w) = σ (a k.val) (F w)
    exact smoothInductionNormalizerTransform_act P ρ a hP A hA k.val w
  have hproj : F (compactFixedProjection σ hσ K.val.toSubgroup K.2 u.val) =
      compactFixedProjection σ hσ L.val.toSubgroup L.2 (F u.val) :=
    compactFixedProjection_transport (G := G) (H := G) (V := S) (W := S)
      σ σ hσ hσ K.val.toSubgroup L.val.toSubgroup K.2 L.2 j hj F hF u.val
  unfold projectedCompactAverage
  change Coinvariants.mk ρ ((compactFixedProjection (normalizerInductionAction P ρ) hσ L.val.toSubgroup L.2 v.val).val.val 1) =
    Q (Coinvariants.mk ρ ((compactFixedProjection (normalizerInductionAction P ρ) hσ K.val.toSubgroup K.2 u.val).val.val 1))
  rw [hv, ← hproj, smoothInductionNormalizerTransform_apply, map_one]
  rfl

end Representation

#print axioms Representation.compactInductionIntegral_transport
