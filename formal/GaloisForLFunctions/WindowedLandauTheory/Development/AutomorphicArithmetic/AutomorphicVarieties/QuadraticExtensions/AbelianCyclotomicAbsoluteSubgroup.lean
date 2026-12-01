import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbsoluteFieldFixingSubgroup
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.QuadraticExtensions.AbelianCyclotomicComposita
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The quotient condition on a cyclotomic root characterizes the
absolute subgroup fixing the abelian field, independently of the
chosen embedding in the algebraic closure. -/

noncomputable section

open NumberField WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.Two

/-- An exponent criterion for a field inside a cyclotomic extension
also describes its fixing subgroup in any algebraic closure. -/
theorem mem_galOf_iff_cyclotomicExponent
    (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    (E : Type) [Field E] [NumberField E] [Algebra E Ω] (N : ℕ) [NeZero N]
    (j : E →ₐ[ℚ] CyclotomicField N ℚ) (ζ : CyclotomicField N ℚ) (hζ : IsPrimitiveRoot ζ N)
    (P : ℕ → Prop)
    (hP : ∀ (τ : Gal(CyclotomicField N ℚ/ℚ)) (a : ℕ), τ ζ = ζ ^ a →
      ((∀ x, τ (j x) = j x) ↔ P a)) (σ : G ℚ Ω) :
    σ ∈ galOf ℚ E Ω ↔ P (galChar Ω N σ : ZMod N).val := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  letI : Normal ℚ Ω := IsAlgClosure.normal ℚ Ω
  letI : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic
  letI : NeZero ((N : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  letI : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  letI : IsGalois ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)
  let k : CyclotomicField N ℚ →ₐ[ℚ] Ω := IsAlgClosed.lift
  letI : Algebra (CyclotomicField N ℚ) Ω := k.toRingHom.toAlgebra
  letI : IsScalarTower ℚ (CyclotomicField N ℚ) Ω :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : IsScalarTower ℚ E Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let σ₀ : Ω →ₐ[ℚ] Ω := j.liftNormal Ω
  let e : Ω ≃ₐ[ℚ] Ω := AlgEquiv.ofBijective σ₀ (Algebra.IsAlgebraic.algHom_bijective σ₀)
  have he (x : E) : e (algebraMap E Ω x) = k (j x) := j.liftNormal_commutes Ω x
  let g : G ℚ Ω := e * σ * e⁻¹
  have hg : galChar Ω N g = galChar Ω N σ := by
    change galChar Ω N (e * σ * e⁻¹) = _
    rw [map_mul, map_mul, map_inv, mul_comm (galChar Ω N e), mul_assoc, mul_inv_cancel, mul_one]
  let τ := g.restrictNormal (CyclotomicField N ℚ)
  have hτ (x : CyclotomicField N ℚ) : k (τ x) = g (k x) :=
    g.restrictNormal_commutes (CyclotomicField N ℚ) x
  have hτζ : τ ζ = ζ ^ (galChar Ω N σ : ZMod N).val := by
    apply k.injective
    change k (τ ζ) = k (ζ ^ (galChar Ω N σ : ZMod N).val)
    rw [hτ, map_pow, galChar_spec N g (k ζ) (hζ.map_of_injective k.injective).pow_eq_one, hg]
  rw [← hP τ _ hτζ, mem_galOf]
  refine forall_congr' fun x => ?_
  rw [← k.injective.eq_iff]
  change _ ↔ k (τ (j x)) = k (j x)
  rw [hτ, ← he]
  change _ ↔ (e * σ * e⁻¹) (e (algebraMap E Ω x)) = e (algebraMap E Ω x)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply,
    e.injective.eq_iff]

theorem abField :
    ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : AbF) (L : Type)
      [Field L] [NumberField L] [Algebra L Ω], IsAbField A L → galOf ℚ L Ω = abU Ω A := by
  intro Ω _ _ _ A L _ _ _ hL
  obtain ⟨N, hN, j, ζ, hm, hζ, hj⟩ := hL
  letI : NeZero N := hN
  ext σ
  change σ ∈ galOf ℚ L Ω ↔ galChar Ω A.m σ ∈ A.H
  rw [mem_galOf_iff_cyclotomicExponent Ω L N j ζ hζ A.ker hj]
  have hcast : (((galChar Ω N σ : ZMod N).val : ℕ) : ZMod A.m) = (galChar Ω A.m σ : ZMod A.m) := by
    rw [← ZMod.cast_eq_val, ← unitsMap_galChar_of_dvd Ω A.m N hm σ]
    rfl
  constructor
  · rintro ⟨u, hu, hua⟩
    exact (Units.ext (hua.trans hcast) : u = galChar Ω A.m σ) ▸ hu
  · intro h
    exact ⟨_, h, hcast.symm⟩

end UpperTheory.V.Two

#print axioms UpperTheory.V.Two.mem_galOf_iff_cyclotomicExponent
#print axioms UpperTheory.V.Two.abField
