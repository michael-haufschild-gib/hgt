import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.KummerTheory.UnramifiedAdditiveCharacters
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.ClassFieldExistence.AbsoluteWeilBaseChange
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbelianCyclotomicAbsoluteSubgroup

/-! Restriction of scalars identifies the cyclotomic kernel over an
intermediate field with its intersection inside the ambient
absolute Galois group. This identification preserves both inertia
and decomposition conditions on additive characters. -/

noncomputable section

open NumberField IntermediateField WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal

namespace UpperTheory.V.Kum

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (K : Type) [Field K] [NumberField K] [Algebra F K] [Algebra K Ω]
    [IsScalarTower F K Ω] [IsAlgClosure K Ω]
    (l : ℕ) [Fact l.Prime]

abbrev cyclotomicKernelOver := Two.galOf F K Ω ⊓ (cycZ F Ω l).ker

private def cyclotomicKernel_equivOver :
    (cycZ K Ω l).ker ≃* cyclotomicKernelOver (F := F) (Ω := Ω) K l where
  toFun s := ⟨s.val.restrictScalars F, s.val.commutes, s.2⟩
  invFun s := ⟨AlgEquiv.ofRingEquiv (f := s.val.toRingEquiv) s.2.1, s.2.2⟩
  left_inv s := Subtype.ext (AlgEquiv.ext fun _ => rfl)
  right_inv s := Subtype.ext (AlgEquiv.ext fun _ => rfl)
  map_mul' s t := Subtype.ext (AlgEquiv.ext fun _ => rfl)

def cyclotomicKernel_continuousEquivOver :
    (cycZ K Ω l).ker ≃ₜ* cyclotomicKernelOver (F := F) (Ω := Ω) K l := by
  let e := cyclotomicKernel_equivOver (F := F) (Ω := Ω) K l
  have he : Continuous e :=
    ((GlobalTheory.Reciprocity.continuous_absolute_restrictScalars (K := F) (L := K)
      (Ω := Ω)).comp continuous_subtype_val).subtype_mk _
  have hcl : IsClosed ((cycZ K Ω l).ker : Set (G K Ω)) :=
    isClosed_singleton.preimage (continuous_cycZ K Ω l)
  letI : CompactSpace (cycZ K Ω l).ker := isCompact_iff_compactSpace.mp hcl.isCompact
  exact
    { toMulEquiv := e
      continuous_toFun := he
      continuous_invFun := (he.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }

private theorem cyclotomicKernel_equivOver_mem_inertia (A : ValuationSubring Ω)
    (s : (cycZ K Ω l).ker) :
    (cyclotomicKernel_continuousEquivOver (F := F) (Ω := Ω) K l s).val ∈ Ine (F := F) A ↔
      s.val ∈ Ine (F := K) A :=
  Iff.rfl

private theorem cyclotomicKernel_equivOver_mem_decomposition (A : ValuationSubring Ω)
    (s : (cycZ K Ω l).ker) :
    (cyclotomicKernel_continuousEquivOver (F := F) (Ω := Ω) K l s).val ∈ Dec (F := F) A ↔
      s.val ∈ Dec (F := K) A :=
  Iff.rfl

def cyclotomicKernel_xDualEquivOver (N : ℕ) (R W : Type)
    [CommRing R] [AddCommGroup W] [Module R W] :
    XDual N (cyclotomicKernelOver (F := F) (Ω := Ω) K l) R W ≃ₗ[R] XDual N (cycZ K Ω l).ker R W := by
  let e := cyclotomicKernel_continuousEquivOver (F := F) (Ω := Ω) K l
  refine
    { toFun := fun φ => ⟨φ.val ∘ e, φ.2.1.comp_continuous e.continuous, ?_, ?_, ?_⟩
      invFun := fun φ => ⟨φ.val ∘ e.symm, φ.2.1.comp_continuous e.symm.continuous, ?_, ?_, ?_⟩
      left_inv := fun φ => Subtype.ext (funext fun x => congrArg φ.val (e.apply_symm_apply x))
      right_inv := fun φ => Subtype.ext (funext fun x => congrArg φ.val (e.symm_apply_apply x))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · intro x y
    change φ.val (e (x * y)) = _
    rw [map_mul e]
    exact φ.2.2.1 _ _
  · intro A x hx
    exact φ.2.2.2.1 A (e x) ((cyclotomicKernel_equivOver_mem_inertia (F := F) (Ω := Ω) K l A x).mpr hx)
  · intro A hA x hx
    exact φ.2.2.2.2 A hA (e x) ((cyclotomicKernel_equivOver_mem_decomposition (F := F) (Ω := Ω) K l A x).mpr hx)
  · intro x y
    change φ.val (e.symm (x * y)) = _
    rw [map_mul e.symm]
    exact φ.2.2.1 _ _
  · intro A x hx
    refine φ.2.2.2.1 A (e.symm x) ((cyclotomicKernel_equivOver_mem_inertia (F := F) (Ω := Ω) K l A (e.symm x)).mp ?_)
    change (e (e.symm x)).val ∈ _
    rwa [e.apply_symm_apply]
  · intro A hA x hx
    refine φ.2.2.2.2 A hA (e.symm x) ((cyclotomicKernel_equivOver_mem_decomposition (F := F) (Ω := Ω) K l A (e.symm x)).mp ?_)
    change (e (e.symm x)).val ∈ _
    rwa [e.apply_symm_apply]

end UpperTheory.V.Kum

#print axioms UpperTheory.V.Kum.cyclotomicKernel_xDualEquivOver
