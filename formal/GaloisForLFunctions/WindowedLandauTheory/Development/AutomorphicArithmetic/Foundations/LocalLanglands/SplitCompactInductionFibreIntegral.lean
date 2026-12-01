import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactInductionKernelRestriction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactInductionIntegral

/-! Over a split quotient, integrate each translated restriction to
the kernel. The resulting function has compact support modulo the
projected inducing subgroup and factors through kernel coinvariants. -/

noncomputable section

namespace Representation

variable {G M V : Type*} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (P : Subgroup G) (ρ : Representation ℂ P V)
    (f : G →* M) (s : M →* G) (hs : Function.LeftInverse f s)
    (hP : IsClosed (P : Set G)) (hf : Continuous f) (hsec : Continuous s)
    (hPsec : ∀ p : P, s (f p.val) ∈ P)

private abbrev fibreSubgroup := cellIntersection P f.ker 1
private abbrev fibreCoefficients := ρ.comp (cellIntersectionToLeft P f.ker 1)

def compactInductionRestrictKernel :
    (compactInductionSubrepresentation P ρ).toSubmodule →ₗ[ℂ]
      (compactInductionSubrepresentation (fibreSubgroup P f) (fibreCoefficients P ρ f)).toSubmodule :=
  ((smoothInductionCellRestriction P f.ker 1 ρ).domRestrict _).codRestrict _
    (fun u => smoothInductionCellRestriction_mem_compact_of_split P ρ f s hs hP hf hsec hPsec u.val u.2)

@[simp]
theorem compactInductionRestrictKernel_apply (u : (compactInductionSubrepresentation P ρ).toSubmodule)
    (n : f.ker) :
    (compactInductionRestrictKernel P ρ f s hs hP hf hsec hPsec u).val.val.val n = u.val.val.val n.val := by
  change u.val.val.val (1 * n.val) = u.val.val.val n.val
  rw [one_mul]

theorem compactInductionRestrictKernel_act (u : (compactInductionSubrepresentation P ρ).toSubmodule)
    (n : f.ker) :
    compactInductionRestrictKernel P ρ f s hs hP hf hsec hPsec (compactInduction P ρ n.val u) =
      compactInduction (fibreSubgroup P f) (fibreCoefficients P ρ f) n
        (compactInductionRestrictKernel P ρ f s hs hP hf hsec hPsec u) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change u.val.val.val (1 * x.val * n.val) = u.val.val.val (1 * (x * n).val)
  rw [mul_assoc]
  rfl

variable (K₀ : CompactOpenSubgroup f.ker)
    (cofinal : ∀ C : Set f.ker, IsCompact C → ∃ K : CompactOpenSubgroup f.ker, C ⊆ K.val)

def compactInductionFibreIntegral :
    (compactInductionSubrepresentation P ρ).toSubmodule →ₗ[ℂ] (M → Coinvariants (fibreCoefficients P ρ f)) :=
  LinearMap.pi fun m =>
    (compactInductionIntegral (fibreSubgroup P f) (fibreCoefficients P ρ f) K₀ cofinal).comp
      ((compactInductionRestrictKernel P ρ f s hs hP hf hsec hPsec).comp (compactInduction P ρ (s m)))

theorem compactInductionFibreIntegral_act (n : f.ker)
    (u : (compactInductionSubrepresentation P ρ).toSubmodule) :
    compactInductionFibreIntegral P ρ f s hs hP hf hsec hPsec K₀ cofinal (compactInduction P ρ n.val u) =
      compactInductionFibreIntegral P ρ f s hs hP hf hsec hPsec K₀ cofinal u := by
  funext m
  let g := s m
  let n' : f.ker := ⟨g * n.val * g⁻¹, by
    change f (g * n.val * g⁻¹) = 1
    rw [map_mul, map_mul, map_inv, show f n.val = 1 from n.2, mul_one, mul_inv_cancel]⟩
  have he : g * n.val = n'.val * g := by
    change g * n.val = g * n.val * g⁻¹ * g
    rw [inv_mul_cancel_right]
  change compactInductionIntegral _ _ K₀ cofinal
      (compactInductionRestrictKernel P ρ f s hs hP hf hsec hPsec
        (compactInduction P ρ g (compactInduction P ρ n.val u))) = _
  rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply,
    compactInductionRestrictKernel_act, compactInductionIntegral_act]
  rfl

theorem exists_nonzero_of_compactInductionFibreIntegral_ne_zero
    (u : (compactInductionSubrepresentation P ρ).toSubmodule) (m : M)
    (hm : compactInductionFibreIntegral P ρ f s hs hP hf hsec hPsec K₀ cofinal u m ≠ 0) :
    ∃ n : f.ker, u.val.val.val (n.val * s m) ≠ 0 := by
  by_contra! h
  apply hm
  let v := compactInductionRestrictKernel P ρ f s hs hP hf hsec hPsec (compactInduction P ρ (s m) u)
  have hv : v = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext n
    change u.val.val.val ((1 * n.val) * s m) = 0
    rw [one_mul]
    exact h n
  change compactInductionIntegral _ _ K₀ cofinal v = 0
  rw [hv, map_zero]

theorem compactInductionFibreIntegral_support
    (u : (compactInductionSubrepresentation P ρ).toSubmodule) :
    ∃ D : Set M, IsCompact D ∧
      ∀ m, compactInductionFibreIntegral P ρ f s hs hP hf hsec hPsec K₀ cofinal u m ≠ 0 →
        ∃ p : P, ∃ d ∈ D, m = f p.val * d := by
  have hu : u.val ∈ compactInductionSupport P ρ := u.2
  obtain ⟨D, hD, hDsup⟩ := hu
  refine ⟨f '' D, hD.image hf, fun m hm => ?_⟩
  have hn := exists_nonzero_of_compactInductionFibreIntegral_ne_zero
    P ρ f s hs hP hf hsec hPsec K₀ cofinal u m hm
  obtain ⟨n, hn⟩ := hn
  obtain ⟨p, d, hd, he⟩ := hDsup _ hn
  refine ⟨p, f d, ⟨d, hd, rfl⟩, ?_⟩
  have eq := congrArg f he
  rwa [map_mul, map_mul, show f n.val = 1 from n.2, hs, one_mul] at eq

end Representation

#print axioms Representation.compactInductionFibreIntegral_act
#print axioms Representation.compactInductionFibreIntegral_support
