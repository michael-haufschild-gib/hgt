import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.TwistedDualCoefficientComparison
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCohomologyComparison
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCarryBockstein
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.DegreeOneCupSkewSymmetry

/-! Comparison of the continuous twisted cups with the categorical
evaluation cups in complementary degrees. -/

namespace GroundTheory.ProfCoh

open CategoryTheory MonoidalCategory ReciprocityTheory.Gal
open CompanionTheory.LocalTateOrthogonality.Gcoh
open WindowedLandauTheory.ConjugateSelfDual GroundTheory.GroupCoh

attribute [local instance 2000] Rep.hV2

variable {n : ℕ} {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [Module (ZMod n) M] [TopologicalSpace M] [DiscreteTopology M]
  {A D : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep A] [IsDiscreteRep D] [Finite A]

private theorem exists_cocycle_of_invariant
    {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] [TopologicalSpace N]
    [DiscreteTopology N]
    (ρ : Representation R G N) (B : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep B]
    (e : N ≃+ B) (he : ∀ g m, e (ρ g m) = B.ρ g (e m)) (m : H0 ρ) :
    ∃ z : cocycles B 0, ∀ s, cochainOf B (cocycleι B 0 z) s = e m.1 := by
  have hm := (mem_riemannRochSpace_iff_regularAt_everywhere ρ m.1).1 m.2
  let a : B.ρ.invariants := ⟨e m.1, fun g => (he g m.1).symm.trans (congrArg e (hm g))⟩
  obtain ⟨z, _, hz⟩ := exists_cocycle_H0Iso_inv B a
  exact ⟨z, fun s => congrFun hz s⟩

theorem exists_twistedCupComparisons (χ : G →* (ZMod n)ˣ) (ρ : Representation (ZMod n) G M)
    (hρ : ContAction (ρ.comp (MonoidHom.id G))) (e : M ≃+ A) (d : ZMod n ≃+ D)
    (he : ∀ g m, e (ρ g m) = A.ρ g (e m))
    (hd : ∀ g a, d (charRep χ g a) = D.ρ g (d a)) :
    ∃ (τ : H2 (charRep χ) ≃+ cohomology D 2)
      (e₀ : H0 ρ ≃+ cohomology A 0) (e₁ : H1 ρ ≃+ cohomology A 1)
      (e₂ : H2 ρ ≃+ cohomology A 2)
      (f₀ : H0 (twDual χ ρ) ≃+ cohomology (dualRep D A) 0)
      (f₁ : H1 (twDual χ ρ) ≃+ cohomology (dualRep D A) 1)
      (f₂ : H2 (twDual χ ρ) ≃+ cohomology (dualRep D A) 2),
      (∀ x y, τ (cupH0H2TwistedDual χ ρ (MonoidHom.id G) x y) =
        cupPairing (evalPairing D A) (rfl : 0 + 2 = 2) (e₀ x) (f₂ y)) ∧
      (∀ x y, τ (cupH1H1TwistedDual χ ρ (MonoidHom.id G) hρ y x) =
        -cupPairing (evalPairing D A) (rfl : 1 + 1 = 2) (e₁ x) (f₁ y)) ∧
      (∀ x y, τ (cup20 χ ρ (MonoidHom.id G) x y) =
        cupPairing (evalPairing D A) (rfl : 2 + 0 = 2) (e₂ x) (f₀ y)) := by
  let B := dualRep D A
  let f := twistedDualCoefficientEquiv e d
  have hf := twistedDualCoefficientEquiv_equivariant e d χ ρ he hd
  obtain ⟨τ, _, hτ⟩ := gc2 G (ZMod n) (ZMod n) (charRep χ) D d hd
  obtain ⟨e₀, he₀⟩ := gc0 G (ZMod n) M ρ A e he
  obtain ⟨e₁, hex₁, he₁⟩ := gc1 G (ZMod n) M ρ A e he
  obtain ⟨e₂, hex₂, he₂⟩ := gc2 G (ZMod n) M ρ A e he
  obtain ⟨f₀, hf₀⟩ := gc0 G (ZMod n) (TDual (ZMod n) M) (twDual χ ρ) B f hf
  obtain ⟨f₁, hfx₁, hf₁⟩ := gc1 G (ZMod n) (TDual (ZMod n) M) (twDual χ ρ) B f hf
  obtain ⟨f₂, hfx₂, hf₂⟩ := gc2 G (ZMod n) (TDual (ZMod n) M) (twDual χ ρ) B f hf
  refine ⟨τ, e₀, e₁, e₂, f₀, f₁, f₂, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨v, hv⟩ := exists_cocycle_of_invariant ρ A e he x
    obtain ⟨w, hw⟩ := hfx₂ z
    rw [he₀ x v hv, hf₂ z w hw, cupPairing_cohomologyπ]
    change τ (Submodule.Quotient.mk (cupCocycleH0Z2 ρ (twDual χ ρ) (charRep χ) evalPair
      continuous_of_discreteTopology (evalPair_equiv χ ρ) x z)) = _
    apply hτ
    intro s
    have hOne (b : B) : B.ρ (1 : G) b = b := by
      rw [map_one] <;> rfl
    rw [cochainOf_cocycleι_cyclesMap_cupCocycles, hv, partialProd_mk_zero, hOne,
      hw, evalPairing_tmul]
    change (f (z.val (s 0, s 1)) : A →ₗ[ULift.{0} ℤ] D) (e x.val) = _
    exact twistedDualCoefficientEquiv_apply e d _ _
  · intro x y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨u, hu⟩ := hex₁ z
    obtain ⟨v, hv⟩ := hfx₁ w
    have hβ (g : G) (m : A) (b : B) :
        dualEvalBilin D A (A.ρ g m) (B.ρ g b) = D.ρ g (dualEvalBilin D A m b) := by
      change D.ρ g (b (A.ρ g⁻¹ (A.ρ g m))) = D.ρ g (b m)
      rw [Representation.inv_self_apply]
    have hswap := congrArg Neg.neg
      (cupPairing_one_swap (A := A) (B := B) (C := D) (dualEvalBilin D A) hβ
        (cohomologyπ A 1 u) (cohomologyπ B 1 v))
    rw [neg_neg] at hswap
    change -cupPairing (evalPairing D A) (rfl : 1 + 1 = 2) (cohomologyπ A 1 u)
      (cohomologyπ B 1 v) = _ at hswap
    rw [he₁ z u hu, hf₁ w v hv, hswap, cupPairing_cohomologyπ]
    change τ (Submodule.Quotient.mk (cupCocycleZ1Z1 (twDual χ ρ) ρ (charRep χ) evalPair.flip
      continuous_of_discreteTopology (fun g y x => evalPair_equiv χ ρ g x y) hρ w z)) = _
    apply hτ
    intro s
    rw [cochainOf_cocycleι_cyclesMap_pairingHom, hv, hu]
    have hs := Fin.partialProd_succ s (0 : Fin 2)
    rw [show (0 : Fin 2).castSucc = 0 from rfl, Fin.partialProd_zero, one_mul] at hs
    change (f (w.val (s 0)) : A →ₗ[ULift.{0} ℤ] D)
      (A.ρ (Fin.partialProd s (0 : Fin 2).succ) (e (z.val (s 1)))) = _
    rw [hs, ← he, twistedDualCoefficientEquiv_apply]
    rfl
  · intro x y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, hv⟩ := hex₂ z
    obtain ⟨w, hw⟩ := exists_cocycle_of_invariant (twDual χ ρ) B f hf y
    rw [he₂ z v hv, hf₀ y w hw, cupPairing_cohomologyπ]
    change τ (Submodule.Quotient.mk (cupCocycleZ2H0 ρ (twDual χ ρ) (charRep χ) evalPair
      continuous_of_discreteTopology (evalPair_equiv χ ρ) z y)) = _
    apply hτ
    intro s
    rw [cochainOf_cocycleι_cyclesMap_cupCocycles, hv, hw]
    have hy := (mem_riemannRochSpace_iff_regularAt_everywhere (twDual χ ρ) y.1).1 y.2
    rw [← hf, hy, evalPairing_tmul]
    change (f y.val : A →ₗ[ULift.{0} ℤ] D) (e (z.val (s 0, s 1))) = _
    exact twistedDualCoefficientEquiv_apply e d _ _

end GroundTheory.ProfCoh

