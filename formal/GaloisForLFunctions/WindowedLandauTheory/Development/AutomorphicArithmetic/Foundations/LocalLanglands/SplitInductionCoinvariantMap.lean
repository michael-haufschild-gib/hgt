import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.SplitInductionFibreCoefficientAction
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.KernelCompactAveraging

/-! The split fibre integral descends to the kernel coinvariants and
intertwines the quotient action with compact induction. -/

noncomputable section

namespace Representation

variable {G M V : Type*} [Group G] [Group M] [TopologicalSpace G] [TopologicalSpace M]
    [IsTopologicalGroup G] [IsTopologicalGroup M] [AddCommGroup V] [Module ℂ V]
    (P : Subgroup G) (ρ : Representation ℂ P V)
    (f : G →* M) (s : M →* G) (hs : Function.LeftInverse f s)
    (hP : IsClosed (P : Set G)) (hf : Continuous f) (hsec : Continuous s)
    (hPsec : ∀ p : P, s (f p.val) ∈ P)
    (K : CompactOpenSubgroup f.ker)
    (cofinal : ∀ C : Set f.ker, IsCompact C → ∃ L : CompactOpenSubgroup f.ker, C ⊆ L.val)

private abbrev fibreMapSmoothSpace := (coind P.subtype ρ).smoothVectors
private abbrev fibreMapSupport := (compactInductionSubrepresentation P ρ).toSubmodule

local instance : AddCommGroup ↥(fibreMapSmoothSpace P ρ) :=
  Submodule.addCommGroup (fibreMapSmoothSpace P ρ)

local instance : AddCommGroup ↥(fibreMapSupport P ρ) :=
  Submodule.addCommGroup (fibreMapSupport P ρ)


local notation "I" => compactInductionFibreIntegral P ρ f s hs hP hf hsec hPsec K cofinal
local notation "β" => splitInductionFibreCoefficients P ρ f s K

private def splitInductionFibreCoinduced (u : fibreMapSupport P ρ) :
    coindV (P.comap s).subtype β :=
  ⟨I u, fun m q => compactInductionFibreIntegral_left P ρ f s hs hP hf hsec hPsec K cofinal q m.val m.2 u⟩

private theorem splitInductionFibreCoinduced_smooth (u : fibreMapSupport P ρ) :
    splitInductionFibreCoinduced P ρ f s hs hP hf hsec hPsec K cofinal u ∈
      (coind (P.comap s).subtype β).smoothVectors := by
  let σ : Representation ℂ G (fibreMapSupport P ρ) := compactInduction P ρ
  let U : Representation ℂ M (fibreMapSupport P ρ) := σ.comp s
  have hσ := smooth_subrepresentation (V := fibreMapSmoothSpace P ρ) (smoothInduction P.subtype ρ)
    (compactInductionSubrepresentation P ρ) (smooth_smoothInduction P.subtype ρ)
  apply ((coind (P.comap s).subtype β).mem_smoothVectors _).mpr
  apply (coind (P.comap s).subtype β).isOpen_vectorStabilizer_of_open_subgroup
    (H := U.vectorStabilizer u) ((hσ u).preimage hsec)
  intro m hm
  apply Subtype.ext
  funext q
  change I u (q * m) = I u q
  rw [← compactInductionFibreIntegral_right, show σ (s m) u = u from hm]

private def splitInductionFibreSmooth (u : fibreMapSupport P ρ) :
    (coind (P.comap s).subtype β).smoothVectors :=
  ⟨splitInductionFibreCoinduced P ρ f s hs hP hf hsec hPsec K cofinal u,
    splitInductionFibreCoinduced_smooth P ρ f s hs hP hf hsec hPsec K cofinal u⟩

def splitInductionFibreMap : fibreMapSupport P ρ →ₗ[ℂ] fibreMapSupport (P.comap s) β where
  toFun u := by
    refine ⟨splitInductionFibreSmooth P ρ f s hs hP hf hsec hPsec K cofinal u, ?_⟩
    obtain ⟨D, hD, hsup⟩ := compactInductionFibreIntegral_support P ρ f s hs hP hf hsec hPsec K cofinal u
    refine ⟨D, hD, fun m hm => ?_⟩
    obtain ⟨p, d, hd, e⟩ := hsup m hm
    exact ⟨⟨f p.val, hPsec p⟩, d, hd, e⟩
  map_add' u v := Subtype.ext (Subtype.ext (Subtype.ext (map_add I u v)))
  map_smul' c u := Subtype.ext (Subtype.ext (Subtype.ext (map_smul I c u)))

local notation "F" => splitInductionFibreMap P ρ f s hs hP hf hsec hPsec K cofinal
@[simp]
theorem splitInductionFibreMap_apply (u : fibreMapSupport P ρ) (m : M) :
    (F u).val.val.val m = I u m :=
  rfl

theorem splitInductionFibreMap_act (q : M) (u : fibreMapSupport P ρ) :
    F (compactInduction P ρ (s q) u) = compactInduction (P.comap s) β q (F u) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext m
  exact compactInductionFibreIntegral_right P ρ f s hs hP hf hsec hPsec K cofinal m q u

local notation "τ" => kernelRestrictionRepresentation (V := fibreMapSupport P ρ) f (compactInduction P ρ)

def splitInductionCoinvariantMap :
    Coinvariants τ →ₗ[ℂ] fibreMapSupport (P.comap s) β :=
  Coinvariants.lift τ F (fun n => LinearMap.ext fun u =>
    Subtype.ext (Subtype.ext (Subtype.ext
      (compactInductionFibreIntegral_act P ρ f s hs hP hf hsec hPsec K cofinal n u))))


@[simp]
theorem splitInductionCoinvariantMap_mk (u : fibreMapSupport P ρ) :
    splitInductionCoinvariantMap P ρ f s hs hP hf hsec hPsec K cofinal (Coinvariants.mk τ u) = F u :=
  rfl

end Representation

#print axioms Representation.splitInductionCoinvariantMap
