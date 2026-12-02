import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.RestrictedIdeleClassSequence
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.IdeleGroups.IdelesFromLocalUnits

/-! For a finite set of places, restricted ideles are a product of
infinite units, full local units at the chosen finite places, and
integral local units at all other places. -/

namespace GlobalTheory.Reciprocity.IdeleGroup

open NumberField IsDedekindDomain Filter

noncomputable section

variable {K : Type} [Field K] [NumberField K]

abbrev integralLocalUnits (v : HeightOneSpectrum (𝓞 K)) : Subgroup (v.adicCompletion K)ˣ :=
  (Submonoid.ofClass (v.adicCompletionIntegers K)).units

theorem ord_eq_zero_iff_finiteProj_mem_integralLocalUnits
    (v : HeightOneSpectrum (𝓞 K)) (x : IdeleGroup K) :
    ord v x = 0 ↔ finiteProj v x ∈ integralLocalUnits v := by
  rw [integralLocalUnits, Submonoid.mem_units_iff, ← map_inv, coe_finiteProj, coe_finiteProj]
  exact ord_eq_zero_iff v x

variable (S : Set (HeightOneSpectrum (𝓞 K)))

abbrev sIdelesLocalProduct :=
  ((v : InfinitePlace K) → (v.Completion)ˣ) ×
  ((v : S) → (v.val.adicCompletion K)ˣ) ×
  ((v : ↥Sᶜ) → integralLocalUnits v.val)

def sIdelesToLocalProduct : sIdeles S →* sIdelesLocalProduct S where
  toFun x :=
    ⟨fun v => infiniteProj v x.val, fun v => finiteProj v.val x.val,
      fun v => ⟨finiteProj v.val x.val,
        (ord_eq_zero_iff_finiteProj_mem_integralLocalUnits v.val x.val).1 (x.2 v.val v.2)⟩⟩
  map_one' := Prod.ext (funext fun v => map_one (infiniteProj v))
    (Prod.ext (funext fun v => map_one (finiteProj v.val))
      (funext fun v => Subtype.ext (map_one (finiteProj v.val))))
  map_mul' x y := Prod.ext (funext fun v => map_mul (infiniteProj v) x.val y.val)
    (Prod.ext (funext fun v => map_mul (finiteProj v.val) x.val y.val)
      (funext fun v => Subtype.ext (map_mul (finiteProj v.val) x.val y.val)))

theorem sIdelesToLocalProduct_injective : Function.Injective (sIdelesToLocalProduct S) := by
  intro x y h
  apply Subtype.ext (ext_of_localUnits ?_ ?_)
  · intro v
    by_cases hv : v ∈ S
    · exact congrFun (congrArg (fun p : sIdelesLocalProduct S => p.2.1) h) ⟨v, hv⟩
    · exact congrArg Subtype.val
        (congrFun (congrArg (fun p : sIdelesLocalProduct S => p.2.2) h) ⟨v, hv⟩)
  · intro v
    exact congrFun (congrArg (fun p : sIdelesLocalProduct S => p.1) h) v

theorem sIdelesToLocalProduct_surjective (hS : S.Finite) :
    Function.Surjective (sIdelesToLocalProduct S) := by
  classical
  intro p
  let f (v : HeightOneSpectrum (𝓞 K)) : (v.adicCompletion K)ˣ :=
    if hv : v ∈ S then p.2.1 ⟨v, hv⟩ else (p.2.2 ⟨v, hv⟩).val
  have hf (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) : f v ∈ integralLocalUnits v := by
    rw [show f v = (p.2.2 ⟨v, hv⟩).val by simp only [f, dif_neg hv]]
    exact (p.2.2 ⟨v, hv⟩).2
  have hout : ∀ᶠ v in cofinite, v ∉ S :=
    Filter.eventually_cofinite.2 (hS.subset fun _ hv => not_not.mp hv)
  let x := ofLocalUnits ⟨f, hout.mono hf⟩ p.1
  have hfin (v : HeightOneSpectrum (𝓞 K)) : finiteProj v x = f v :=
    finiteProj_ofLocalUnits _ _ v
  have hx : x ∈ sIdeles S := by
    intro v hv
    apply (ord_eq_zero_iff_finiteProj_mem_integralLocalUnits v x).2
    rw [hfin]
    exact hf v hv
  refine ⟨⟨x, hx⟩, Prod.ext (funext fun v => infiniteProj_ofLocalUnits _ _ v) (Prod.ext ?_ ?_)⟩
  · funext v
    change finiteProj v.val x = p.2.1 v
    rw [hfin]
    simp only [f, dif_pos v.2]
  · funext v
    apply Subtype.ext
    change finiteProj v.val x = (p.2.2 v).val
    rw [hfin]
    simp only [f, dif_neg v.2]

def sIdelesLocalProductEquiv (hS : S.Finite) : sIdeles S ≃* sIdelesLocalProduct S :=
  MulEquiv.ofBijective (sIdelesToLocalProduct S)
    ⟨sIdelesToLocalProduct_injective S, sIdelesToLocalProduct_surjective S hS⟩

end

end GlobalTheory.Reciprocity.IdeleGroup

#print axioms GlobalTheory.Reciprocity.IdeleGroup.sIdelesLocalProductEquiv
