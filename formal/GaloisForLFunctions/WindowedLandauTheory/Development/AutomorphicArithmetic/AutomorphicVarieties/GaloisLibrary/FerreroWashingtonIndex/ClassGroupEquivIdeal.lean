import Mathlib.RingTheory.ClassGroup.Basic

/-! The class-group isomorphism induced by a ring isomorphism
sends the class of an integral ideal to the class of its image. -/

noncomputable section

open scoped nonZeroDivisors

namespace ClassGroup

variable {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]

/-- Mapping along an isomorphism preserves nonzero integral ideals. -/
def mapNonzeroIdeal (f : R ≃+* S) : (Ideal R)⁰ →* (Ideal S)⁰ where
  toFun I := ⟨I.val.map f, mem_nonZeroDivisors_of_ne_zero fun h =>
    nonZeroDivisors.ne_zero I.2 ((Ideal.map_eq_bot_iff_of_injective f.injective).mp h)⟩
  map_one' := by
    apply Subtype.ext
    change Ideal.map f.toRingHom (1 : Ideal R) = (1 : Ideal S)
    rw [Ideal.one_eq_top, Ideal.one_eq_top, Ideal.map_top]
  map_mul' I J := Subtype.ext (Ideal.map_mul f I.val J.val)

private theorem fractionalIdeal_map_coeIdeal (f : R ≃+* S) (I : Ideal R) :
    FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing S) f
      (I : FractionalIdeal R⁰ (FractionRing R)) =
    (I.map f : FractionalIdeal S⁰ (FractionRing S)) := by
  let K := FractionRing R
  let L := FractionRing S
  letI : RingHomInvPair (f : R →+* S) f.symm := RingHomInvPair.of_ringEquiv f
  letI : RingHomInvPair (f.symm : S →+* R) f := RingHomInvPair.of_ringEquiv f.symm
  let E := IsFractionRing.semilinearEquivOfRingEquiv K L f
  have hE (x : R) : E (algebraMap R K x) = algebraMap S L (f x) := by
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap f x
  ext z
  change z ∈ Submodule.map E.toLinearMap ((I : FractionalIdeal R⁰ K) : Submodule R K) ↔
    z ∈ (I.map f : FractionalIdeal S⁰ L)
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp h
    obtain ⟨x, hx, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hu
    exact (FractionalIdeal.mem_coeIdeal S⁰).mpr ⟨f x, Ideal.mem_map_of_mem _ hx, (hE x).symm⟩
  · intro h
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal S⁰).mp h
    obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective f.toRingHom f.surjective).mp ha
    exact Submodule.mem_map.mpr ⟨algebraMap R K x, FractionalIdeal.mem_coeIdeal_of_mem R⁰ hx, hE x⟩

theorem mulEquiv_mk0 (f : R ≃+* S) (I : (Ideal R)⁰) :
    ClassGroup.mulEquiv f (ClassGroup.mk0 I) = ClassGroup.mk0 (mapNonzeroIdeal f I) := by
  have he : Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing S) f).toMulEquiv
      (FractionalIdeal.mk0 (FractionRing R) I) = FractionalIdeal.mk0 (FractionRing S) (mapNonzeroIdeal f I) :=
    Units.ext (fractionalIdeal_map_coeIdeal f I.val)
  apply (ClassGroup.equiv (R := S) (FractionRing S)).injective
  simp only [ClassGroup.mulEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    ClassGroup.equiv_mk0, QuotientGroup.congr_mk']
  exact congrArg (QuotientGroup.mk' (toPrincipalIdeal S (FractionRing S)).range) he

end ClassGroup

#print axioms ClassGroup.mulEquiv_mk0
