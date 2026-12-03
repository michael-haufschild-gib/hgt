import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCohomologyGroupEquivalence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.OpenNormal

/-! Inflation through a discrete quotient factors through the quotient
representation on invariant coefficients. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

variable {k Q P : Type u} [CommRing k] [Group Q] [Group P]
  [TopologicalSpace Q] [TopologicalSpace P] [IsTopologicalGroup Q]
  [IsTopologicalGroup P] [DiscreteTopology P]
  {A : Rep.{u} k Q} {B : Rep.{u} k P} [IsDiscreteRep A] [IsDiscreteRep B]

theorem exists_continuousCohomologyIso_comp_inflation
    (f : Q →* P) (hf : Continuous f) (hs : Function.Surjective f)
    (i : Rep.res f B ⟶ A) (hi : Function.Injective i.hom)
    (hrange : ∀ a : A, (∀ g ∈ f.ker, A.ρ g a = a) → ∃ b : B, i.hom b = a)
    (n : ℕ) :
    ∃ e : cohomology B n ≅ cohomology (A.quotientToInvariants f.ker) n,
      cohomologyMapAlong f hf i n = e.hom ≫ cohomologyInfl A f.ker n := by
  have hopen : IsOpen (f.ker : Set Q) := hf.isOpen_preimage ({1} : Set P) (isOpen_discrete _)
  letI : DiscreteTopology (Q ⧸ f.ker) := QuotientGroup.discreteTopology hopen
  let e := QuotientGroup.quotientKerEquivOfSurjective f hs
  have hmem (b : B) : i.hom b ∈ Representation.invariants (A.ρ.comp f.ker.subtype) := by
    intro g
    have h := Rep.hom_comm_apply i (g : Q) b
    change i.hom (B.ρ (f (g : Q)) b) = A.ρ (g : Q) (i.hom b) at h
    rw [show f (g : Q) = 1 from g.2, map_one, Module.End.one_apply] at h
    exact h.symm
  let j : Rep.res e.toMonoidHom B ⟶ A.quotientToInvariants f.ker :=
    Rep.ofHom ⟨LinearMap.codRestrict _ i.hom.toLinearMap hmem, fun g => by
      induction g using QuotientGroup.induction_on with
      | _ g =>
        exact LinearMap.ext fun b => Subtype.ext (Rep.hom_comm_apply i g b)⟩
  have hj : Function.Bijective j.hom := by
    refine ⟨fun a b h => hi (congrArg Subtype.val h), fun a => ?_⟩
    obtain ⟨b, hb⟩ := hrange a.1 (fun g hg => a.2 ⟨g, hg⟩)
    exact ⟨b, Subtype.ext hb⟩
  let g := cohomologyMapAlong e.toMonoidHom continuous_of_discreteTopology j n
  haveI : IsIso g :=
    isIso_cohomologyMapAlong_of_mulEquiv e continuous_of_discreteTopology
      continuous_of_discreteTopology j hj n
  refine ⟨asIso g, ?_⟩
  change _ = g ≫ cohomologyInfl A f.ker n
  dsimp only [g]
  rw [cohomologyInfl_eq, ← cohomologyMapAlong_comp]
  exact cohomologyMapAlong_congr _ _ _ _ (MonoidHom.ext fun _ => rfl) (fun _ => rfl) n

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.exists_continuousCohomologyIso_comp_inflation
