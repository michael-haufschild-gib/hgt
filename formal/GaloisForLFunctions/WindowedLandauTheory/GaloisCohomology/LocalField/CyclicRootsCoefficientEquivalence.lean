import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.PrimitiveRootCoefficientEquivalence

/-! A primitive root supplies additive coordinates on the roots-of-unity representation. -/

namespace GroundTheory.ProfCoh

open CategoryTheory GlobalTheory.CompanionTheory.KummerCup

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] {n : ℕ}

theorem nonempty_addEquiv_galRootsOfUnity (hn : (n : K) ≠ 0) :
    Nonempty (galRootsOfUnity.{0} K Ω n ≃+ ZMod n) := by
  letI : NeZero n := ⟨fun h => hn (by simp only [h, Nat.cast_zero])⟩
  letI : NeZero (n : Ω) := ⟨by
    rw [← map_natCast (algebraMap K Ω)]
    exact (map_ne_zero_iff _ (algebraMap K Ω).injective).2 hn⟩
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω n
  let u := Units.mk0 ζ (hζ.ne_zero (NeZero.ne n))
  have hu : IsPrimitiveRoot u n := IsPrimitiveRoot.coe_units_iff.1 hζ
  exact ⟨(muEquiv u hu).symm⟩

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.nonempty_addEquiv_galRootsOfUnity
