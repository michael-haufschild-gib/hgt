import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.KernelConjugation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitCompactInductionFibreIntegral
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompactInductionIntegralTransport
import Mathlib.Tactic.Group

/-! A Levi element acts on each kernel fibre by conjugation. The
fibre integral transforms by the quotient volume scale and by the
inducing coefficient action on kernel coinvariants. -/

noncomputable section

namespace Representation

variable {G M V : Type*} [Group G] [Group M] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (P : Subgroup G) (ρ : Representation ℂ P V) (f : G →* M)

private abbrev kernelFibreGroup := cellIntersection P f.ker 1
private abbrev kernelFibreRep := ρ.comp (cellIntersectionToLeft P f.ker 1)

private theorem mem_kernelFibreGroup (n : f.ker) :
    n ∈ kernelFibreGroup P f ↔ n.val ∈ P := by
  change (1 * n.val * 1⁻¹ ∈ P) ↔ _
  simp only [one_mul, inv_one, mul_one]

theorem map_kernelFibreGroup_conjugation (g : P) :
    (kernelFibreGroup P f).map (kernelConjugation f g.val).toMonoidHom = kernelFibreGroup P f := by
  ext n
  change (∃ x ∈ kernelFibreGroup P f, kernelConjugation f g.val x = n) ↔ n ∈ kernelFibreGroup P f
  constructor
  · rintro ⟨x, hx, rfl⟩
    apply (mem_kernelFibreGroup P f _).mpr
    exact P.mul_mem (P.mul_mem g.2 ((mem_kernelFibreGroup P f _).mp hx)) (P.inv_mem g.2)
  · intro hn
    refine ⟨(kernelConjugation f g.val).symm n, (mem_kernelFibreGroup P f _).mpr ?_,
      (kernelConjugation f g.val).apply_symm_apply n⟩
    exact P.mul_mem (P.mul_mem (P.inv_mem g.2) ((mem_kernelFibreGroup P f _).mp hn)) g.2

theorem kernelFibreRep_coefficients_conjugation (g : P) (x : kernelFibreGroup P f) (v : V) :
    ρ g (kernelFibreRep P ρ f x v) = kernelFibreRep P ρ f
      (normalizerAutomorphismOnSubgroup (kernelFibreGroup P f) (kernelConjugation f g.val)
        (map_kernelFibreGroup_conjugation P f g) x) (ρ g v) := by
  let j := cellIntersectionToLeft P f.ker 1
  let a := normalizerAutomorphismOnSubgroup (kernelFibreGroup P f) (kernelConjugation f g.val)
    (map_kernelFibreGroup_conjugation P f g)
  have he : g * j x = j (a x) * g := by
    apply Subtype.ext
    change g.val * (1 * x.val.val * 1⁻¹) =
      (1 * (g.val * x.val.val * g.val⁻¹) * 1⁻¹) * g.val
    group
  change ρ g (ρ (j x) v) = ρ (j (a x)) (ρ g v)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, he]

variable [TopologicalSpace M] (s : M →* G) (hs : Function.LeftInverse f s)
    (hP : IsClosed (P : Set G)) (hf : Continuous f) (hsec : Continuous s)
    (hPsec : ∀ p : P, s (f p.val) ∈ P)
    (K₀ : CompactOpenSubgroup f.ker)
    (cofinal : ∀ C : Set f.ker, IsCompact C → ∃ K : CompactOpenSubgroup f.ker, C ⊆ K.val)

theorem compactInductionFibreIntegral_right (m q : M)
    (u : (compactInductionSubrepresentation P ρ).toSubmodule) :
    compactInductionFibreIntegral P ρ f s hs hP hf hsec hPsec K₀ cofinal
        (compactInduction P ρ (s q) u) m =
      compactInductionFibreIntegral P ρ f s hs hP hf hsec hPsec K₀ cofinal u (m * q) := by
  change compactInductionIntegral _ _ K₀ cofinal
    (compactInductionRestrictKernel P ρ f s hs hP hf hsec hPsec
      (compactInduction P ρ (s m) (compactInduction P ρ (s q) u))) =
    compactInductionIntegral _ _ K₀ cofinal
      (compactInductionRestrictKernel P ρ f s hs hP hf hsec hPsec (compactInduction P ρ (s (m * q)) u))
  rw [map_mul s, map_mul (compactInduction P ρ), Module.End.mul_apply]

theorem compactInductionFibreIntegral_left (m q : M) (hq : s q ∈ P)
    (u : (compactInductionSubrepresentation P ρ).toSubmodule) :
    let g : P := ⟨s q, hq⟩
    let a := kernelConjugation f g.val
    let Q := coinvariantsNormalizerTransform (kernelFibreGroup P f) (kernelFibreRep P ρ f)
      a (map_kernelFibreGroup_conjugation P f g) (ρ g) (kernelFibreRep_coefficients_conjugation P ρ f g)
    compactInductionFibreIntegral P ρ f s hs hP hf hsec hPsec K₀ cofinal u (q * m) =
      (quotientRelativeVolume (kernelFibreGroup P f) K₀.val.toSubgroup
        (K₀.val.toSubgroup.map a.toMonoidHom) : ℂ) •
      Q (compactInductionFibreIntegral P ρ f s hs hP hf hsec hPsec K₀ cofinal u m) := by
  intro g a Q
  let I := compactInductionIntegral (kernelFibreGroup P f) (kernelFibreRep P ρ f) K₀ cofinal
  let R := compactInductionRestrictKernel P ρ f s hs hP hf hsec hPsec
  let F := compactInductionNormalizerTransform (kernelFibreGroup P f) (kernelFibreRep P ρ f)
    a (map_kernelFibreGroup_conjugation P f g) (ρ g) (kernelFibreRep_coefficients_conjugation P ρ f g)
  have he : R (compactInduction P ρ (s (q * m)) u) = F (R (compactInduction P ρ (s m) u)) := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext n
    change u.val.val.val (1 * n.val * s (q * m)) =
      ρ g (u.val.val.val (1 * (a.symm n).val * s m))
    rw [one_mul, one_mul, map_mul s]
    have e : n.val * (s q * s m) = g.val * ((a.symm n).val * s m) := by
      change n.val * (g.val * s m) = g.val * ((g.val⁻¹ * n.val * g.val) * s m)
      group
    rw [e]
    exact smoothInduction_equivariance P.subtype ρ u.val g _
  change I (R (compactInduction P ρ (s (q * m)) u)) = _ • Q (I (R (compactInduction P ρ (s m) u)))
  rw [he]
  exact compactInductionIntegral_transport _ _ _ _ _ _ K₀ cofinal _

end Representation

#print axioms Representation.compactInductionFibreIntegral_left
