import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.ContinuousRepresentationEvaluation
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerFixingSubgroup
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicTwistedCharacters
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.ProcyclicQuotientInvariants

/-! Fixing a single cyclotomic generator is equivalent to invariance
under the whole subgroup. The stabilizer is closed because character
values vary continuously under conjugation. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology UpperTheory.V.Tower UpperTheory.V.LDataCardLeFinrank

namespace UpperTheory.V.Kum

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (N : ℕ) (e : ℤ)

private theorem continuous_cyclotomicCharacterTwist_eval
    (χ : cyclotomicCharacterModule (F := F) (Ω := Ω) l N) (u : (cycZ F Ω l).ker) :
    Continuous (fun g : G F Ω => (cyclotomicCharacterTwist l N e g χ).val u) := by
  let H := (cycZ F Ω l).ker
  let f (g : G F Ω) : QZ l := χ.val (characterConjugation H g u)
  have hconj : Continuous (fun g : G F Ω => characterConjugation H g u) := by
    apply Continuous.subtype_mk
    change Continuous (fun g : G F Ω => g⁻¹ * u.val * g)
    exact (continuous_inv.mul continuous_const).mul continuous_id
  have hf : Continuous f := χ.property.1.continuous.comp hconj
  have hρ := contAction_absoluteQzTwist F Ω l e
  have heval := hρ.continuous_eval (f := id) (g := f) continuous_id hf
  refine heval.congr fun g => ?_
  exact (cyclotomicCharacterTwist_eval l N e g χ u).symm

theorem cyclotomicCharacterTwist_closed_stabilizer
    (χ : cyclotomicCharacterModule (F := F) (Ω := Ω) l N) :
    IsClosed {g : G F Ω | cyclotomicCharacterTwist l N e g χ = χ} := by
  let H := (cycZ F Ω l).ker
  let S (u : H) : Set (G F Ω) := {g | (cyclotomicCharacterTwist l N e g χ).val u = χ.val u}
  have hs : IsClosed (⋂ u, S u) := isClosed_iInter fun u =>
    isClosed_eq (continuous_cyclotomicCharacterTwist_eval l N e χ u) continuous_const
  have heq : {g : G F Ω | cyclotomicCharacterTwist l N e g χ = χ} = ⋂ u, S u := by
    apply Set.ext
    intro g
    rw [Set.mem_iInter]
    exact ⟨fun hg u => congrArg (fun x : cyclotomicCharacterModule l N => x.val u) hg,
      fun h => Subtype.ext (funext h)⟩
  exact heq.symm ▸ hs

theorem cyclotomicCharacterTwist_fixed_of_mem_kernel
    (χ : cyclotomicCharacterModule (F := F) (Ω := Ω) l N) (g : G F Ω)
    (hg : g ∈ (cycZ F Ω l).ker) : cyclotomicCharacterTwist l N e g χ = χ := by
  apply Subtype.ext
  funext u
  rw [cyclotomicCharacterTwist_eval]
  rw [MonoidHom.mem_ker.mp hg, one_zpow, Units.val_one, one_smul]
  exact characterConjugation_inner _ N ⟨g, hg⟩ χ u

theorem cyclotomicCharacter_invariants_eq_ker
    (C : Subgroup (G F Ω)) (hC : IsClosed (C : Set (G F Ω))) (g : C)
    (hg : ((cycZ F Ω l).comp C.subtype).range ≤
      (Subgroup.zpowers (cycZ F Ω l g.val)).topologicalClosure) :
    Representation.invariants ((cyclotomicCharacterTwist l N e).comp C.subtype) =
      LinearMap.ker (cyclotomicCharacterTwist l N e g.val - 1) := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  ext χ
  have hc : IsClosed {h : C | ((cyclotomicCharacterTwist l N e).comp C.subtype) h χ = χ} :=
    (cyclotomicCharacterTwist_closed_stabilizer l N e χ).preimage continuous_subtype_val
  have hf := Representation.invariant_of_procyclic_quotient
    ((cyclotomicCharacterTwist l N e).comp C.subtype) ((cycZ F Ω l).comp C.subtype)
    ((continuous_cycZ F Ω l).comp continuous_subtype_val) g hg χ hc
    (fun a ha => cyclotomicCharacterTwist_fixed_of_mem_kernel l N e χ a.val ha)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  exact hf

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.cyclotomicCharacter_invariants_eq_ker
