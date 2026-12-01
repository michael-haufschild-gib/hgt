import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerCharacterEquiv
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicSelmerLengthInvariant
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicCharacterLayerTransport
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicTwistedCharacterInvariants
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.CyclotomicLayerUniqueness
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.AdditiveValuationNorms.PadicDualCokernelLength

/-! At a cyclotomic layer, the Selmer length is the length of the
cokernel of a single twisted action on the base dual. -/

noncomputable section

open NumberField ReciprocityTheory.Gal WindowedLandauTheory.ConjugateSelfDual
open WindowedLandauTheory.GaloisCohomology
open UpperTheory.V.Two UpperTheory.V.Kum UpperTheory.V.PropA UpperTheory.V.LDataCardLeFinrank

namespace UpperTheory.V.Tower

private theorem galOf_intermediateField
    {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (E : IntermediateField F Ω) :
    galOf F E Ω = E.fixingSubgroup := by
  ext g
  change (∀ x : E, g x.val = x.val) ↔ g ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.val x.property⟩

private theorem invariant_kernel_inv {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M]
    [Module R M] (ρ : Representation R G M) (g : G) :
    LinearMap.ker (ρ g⁻¹ - 1) = LinearMap.ker (ρ g - 1) := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  constructor
  · intro h
    have h' := congrArg (ρ g) h
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h'
    exact h'.symm
  · intro h
    have h' := congrArg (ρ g⁻¹) h
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h'
    exact h'.symm

theorem shaInv_cyclotomicLayer_eq_cokLen
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [Fact l.Prime] (hF : HasMuQ l F) {g : G F Ω}
    (hg : IsLevel l (cycZ F Ω l g : ℤ_[l]) (cZero l F)) {e : ℤ} (he : e ≠ 0) (m : ℕ) :
    shaInv (Fn F Ω l (cZero l F + m)) l e =
      cokLen (cyclotomicDualTwist l l e g ^ l ^ m - 1) := by
  let E := Fn F Ω l (cZero l F + m)
  letI : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) E⟩
  have hE : HasMuQ l E := by
    obtain ⟨ζ, hζ⟩ := hF
    exact ⟨_, hζ.map_of_injective (algebraMap F E).injective⟩

  have hP : galOf F E Ω = cyclotomicFixingSubgroup F Ω l (cZero l F + m) :=
    galOf_intermediateField E
  have hH : (cycZ F Ω l).ker ≤ galOf F E Ω := by
    rw [hP, ← infiniteCyclotomicFixingSubgroup_eq_ker_cycZ, infiniteCyclotomicFixingSubgroup]
    exact iInf_le _ _
  have hC : IsClosed (galOf F E Ω : Set (G F Ω)) := by
    rw [hP]
    exact isClosed_cyclotomicFixingSubgroup F Ω l _
  obtain ⟨hgmem, hgen⟩ := cyclotomicLayer_generated_image hg m
  rw [← hP] at hgmem hgen
  let γ : galOf F E Ω := ⟨g ^ l ^ m, hgmem⟩
  have hgen' : ((cycZ F Ω l).comp (galOf F E Ω).subtype).range ≤
      (Subgroup.zpowers (cycZ F Ω l γ.val)).topologicalClosure := by
    rwa [MonoidHom.range_comp, Subgroup.range_subtype]
  let T := cyclotomicCharacterTwist (F := F) (Ω := Ω) l l e
  let T' := cyclotomicCharacterTwist (F := E) (Ω := Ω) l l e
  let X := cyclotomicDualTwist (F := F) (Ω := Ω) l l e
  have hinv := cyclotomicCharacter_invariants_eq_ker l l e (galOf F E Ω) hC γ hgen'
  have hLen :
      Module.length ℤ_[l] (LinearMap.ker (T γ.val - 1)) =
        cokLen (X γ.val - 1) := by
    rw [← invariant_kernel_inv T γ.val]
    symm
    refine cokerDual l _ _ _ (fun x χ => ?_)
    rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.sub_apply,
      LinearMap.sub_apply, Module.End.one_apply, map_sub]
    exact congrArg (fun y : QZ l => y - x χ) (cyclotomicDualTwist_apply_apply l l e γ.val x χ)
  calc
    _ = Module.length ℤ_[l] (valuationSelmer E Ω l e) :=
      length_valuationSelmer_eq (RingEquiv.refl E) e
    _ = Module.length ℤ_[l] (absoluteSelmer (absoluteQzTwist E Ω l e) (Above E l)) := by
      rw [absoluteSelmer_eq_valuationSelmer l]
    _ = Module.length ℤ_[l] T'.invariants := (cyclotomicSelmerCharacterEquiv l e hE he).length_eq
    _ = Module.length ℤ_[l] (Representation.invariants (T.comp (galOf F E Ω).subtype)) :=
      (cyclotomicCharacterInvariantsFieldEquiv F E Ω l hH l e).symm.length_eq
    _ = Module.length ℤ_[l] (LinearMap.ker (T γ.val - 1)) := by rw [hinv]
    _ = _ := by
      rw [hLen]
      change cokLen (X (g ^ l ^ m) - 1) = _
      rw [map_pow]

end UpperTheory.V.Tower

#print axioms UpperTheory.V.Tower.shaInv_cyclotomicLayer_eq_cokLen
