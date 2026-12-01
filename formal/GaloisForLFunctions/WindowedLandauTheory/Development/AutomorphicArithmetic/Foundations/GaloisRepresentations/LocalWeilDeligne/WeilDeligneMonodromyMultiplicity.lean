import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneMonodromyLayers
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilDeligneSums
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.IntertwiningMultiplicity

/-! Intersection of the monodromy kernel with a power image
commutes with direct sums. The dimension of the space of
intertwiners into this layer is therefore additive. -/

noncomputable section

open NumberField IsDedekindDomain Module Representation
open WindowedLandauTheory.ConjugateSelfDual

namespace GlobalTheory.WeilDeligne

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}
  {U V W : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem WDRep.monodromyLayer_sum_equiv (a : WDRep h V) (b : WDRep h W) (k : ℕ) :
    Nonempty (((a.sum b).monodromyLayer k).toRepresentation.Equiv
      ((a.monodromyLayer k).toRepresentation.prod (b.monodromyLayer k).toRepresentation)) := by
  have hp : (a.sum b).N ^ k = (a.N ^ k).prodMap (b.N ^ k) :=
    (map_pow (LinearMap.prodMapRingHom ℂ V W) (a.N, b.N) k).symm
  have hm (z : V × W) : z ∈ ((a.sum b).monodromyLayer k).toSubmodule ↔
      z.1 ∈ (a.monodromyLayer k).toSubmodule ∧ z.2 ∈ (b.monodromyLayer k).toSubmodule := by
    change (a.N.prodMap b.N z = 0 ∧ ∃ w, ((a.sum b).N ^ k) w = z) ↔
      (a.N z.1 = 0 ∧ ∃ x, (a.N ^ k) x = z.1) ∧ (b.N z.2 = 0 ∧ ∃ y, (b.N ^ k) y = z.2)
    rw [hp]
    constructor
    · rintro ⟨hz, ⟨w, hw⟩⟩
      exact ⟨⟨congrArg Prod.fst hz, w.1, congrArg Prod.fst hw⟩,
        ⟨congrArg Prod.snd hz, w.2, congrArg Prod.snd hw⟩⟩
    · rintro ⟨⟨hx, x, hx'⟩, hy, y, hy'⟩
      exact ⟨Prod.ext hx hy, (x, y), Prod.ext hx' hy'⟩
  let e : ((a.sum b).monodromyLayer k).toSubmodule ≃ₗ[ℂ]
      ((a.monodromyLayer k).toSubmodule × (b.monodromyLayer k).toSubmodule) :=
    { toFun := fun z => (⟨z.val.1, ((hm _).mp z.prop).1⟩, ⟨z.val.2, ((hm _).mp z.prop).2⟩)
      invFun := fun z => ⟨(z.1.val, z.2.val), (hm _).mpr ⟨z.1.prop, z.2.prop⟩⟩
      left_inv := fun z => Subtype.ext rfl
      right_inv := fun z => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_add' := fun x y => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun c x => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  exact ⟨Representation.Equiv.mk e fun σ => LinearMap.ext fun x => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩

variable (τ : Representation ℂ (Weil h) U) (k : ℕ)

def WD.monodromyMultiplicity : WD h → ℕ :=
  Quotient.lift (s := isoSetoid h)
    (fun a => finrank ℂ (τ.IntertwiningMap (a.2.monodromyLayer k).toRepresentation))
    (fun _ _ e => (e.monodromyLayer_equiv k).elim (finrank_intertwiningMap_equiv_target τ))

@[simp] theorem WD.monodromyMultiplicity_mk (a : WDRep h V) :
    (WD.mk a).monodromyMultiplicity τ k =
      finrank ℂ (τ.IntertwiningMap (a.monodromyLayer k).toRepresentation) := by
  exact ((WD.iso_std a).monodromyLayer_equiv k).elim
    (fun e => finrank_intertwiningMap_equiv_target τ e.symm)

@[simp] theorem WD.monodromyMultiplicity_sum (x y : WD h) :
    (x.lpSum y).monodromyMultiplicity τ k = x.monodromyMultiplicity τ k + y.monodromyMultiplicity τ k := by
  refine WD.ind (fun n a => ?_) x
  refine WD.ind (fun m b => ?_) y
  rw [WD.lpSum_mk, WD.monodromyMultiplicity_mk, WD.monodromyMultiplicity_mk, WD.monodromyMultiplicity_mk]
  obtain ⟨e⟩ := a.monodromyLayer_sum_equiv b k
  exact (finrank_intertwiningMap_equiv_target τ e).trans (finrank_intertwiningMap_prod τ _ _)

@[simp] theorem WD.monodromyMultiplicity_zero :
    (WD.lpZero (h := h)).monodromyMultiplicity τ k = 0 := by
  rw [WD.lpZero, lpUnr, WD.monodromyMultiplicity_mk]
  exact finrank_intertwiningMap_of_subsingleton τ

theorem WD.monodromyMultiplicity_sumList (l : List (WD h)) :
    (WD.sumList l).monodromyMultiplicity τ k = (l.map fun y => y.monodromyMultiplicity τ k).sum := by
  induction l with
  | nil => exact WD.monodromyMultiplicity_zero τ k
  | cons x l ih =>
    change (x.lpSum (WD.sumList l)).monodromyMultiplicity τ k = _
    simp [ih]

end GlobalTheory.WeilDeligne

#print axioms GlobalTheory.WeilDeligne.WD.monodromyMultiplicity_sumList
