import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicModulePowerFiltration
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicCocycleLifting
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicSecondCohomologySeparation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicSecondCocycleDivisibility
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.ThirdCohomologyCoboundary
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.SeparatedPadicModuleFinite

/-! Second cohomology reduces surjectively to finite levels when the third cohomology modulo the prime vanishes. -/

noncomputable section

open ReciprocityTheory.Gal WindowedLandauTheory.GaloisCohomology

namespace GlobalTheory.TateLimit

variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]

def reduceTwoCocyclesModPrimePow (ρ : Representation ℤ_[l] Γ ℤ_[l]) (r : ℕ)
    (ρr : Representation (ZMod (l ^ r)) Γ (ZMod (l ^ r)))
    (h : ∀ g x, PadicInt.toZModPow r (ρ g x) = ρr g (PadicInt.toZModPow r x)) :
    Z2 ρ →ₛₗ[(PadicInt.toZModPow r : ℤ_[l] →+* ZMod (l ^ r))] Z2 ρr where
  toFun z := ⟨fun p => PadicInt.toZModPow r (z.1 p),
    (GlobalTheory.PadicCocycleLift.continuous_toZModPow r).comp z.2.1, fun g h' k => by
      simp only [← h, ← map_sub, ← map_add, z.2.2 g h' k, map_zero]⟩
  map_add' z z' := Subtype.ext (funext fun p => map_add _ _ _)
  map_smul' c z := Subtype.ext (funext fun p => map_mul _ _ _)

def reduceH2ModPrimePow (ρ : Representation ℤ_[l] Γ ℤ_[l]) (r : ℕ)
    (ρr : Representation (ZMod (l ^ r)) Γ (ZMod (l ^ r)))
    (h : ∀ g x, PadicInt.toZModPow r (ρ g x) = ρr g (PadicInt.toZModPow r x)) :
    H2 ρ →+ H2 ρr :=
  (Submodule.mapQ _ _ (reduceTwoCocyclesModPrimePow ρ r ρr h) fun z hz => by
    obtain ⟨c, hc, hcf⟩ := (separated_dvr_second_cohomology_mem ρ _).1 hz
    refine (separated_dvr_second_cohomology_mem _ _).2 ⟨fun g => PadicInt.toZModPow r (c g),
      (GlobalTheory.PadicCocycleLift.continuous_toZModPow r).comp hc, ?_⟩
    funext p
    have e := congrFun hcf p
    simp only [Submodule.coe_subtype] at e
    change _ = PadicInt.toZModPow r (z.1 p)
    rw [← e]
    simp [d1, h]).toAddMonoidHom

theorem reduction_h2_eq_zero_iff [ContinuousMul Γ] (ρ : Representation ℤ_[l] Γ ℤ_[l]) (hρ : ContAction ρ)
    (r : ℕ) (ρr : Representation (ZMod (l ^ r)) Γ (ZMod (l ^ r)))
    (h : ∀ g x, PadicInt.toZModPow r (ρ g x) = ρr g (PadicInt.toZModPow r x)) (x : H2 ρ) :
    reduceH2ModPrimePow ρ r ρr h x = 0 ↔ ∃ y, (l : ℤ_[l]) ^ r • y = x := by
  constructor
  · induction x using Submodule.Quotient.induction_on with
    | H z =>
      intro hz
      change (Submodule.Quotient.mk (reduceTwoCocyclesModPrimePow ρ r ρr h z) : H2 ρr) = 0 at hz
      have hz' := (Submodule.Quotient.mk_eq_zero _).mp hz
      change (fun p => PadicInt.toZModPow r (z.val p)) ∈ B2 ρr at hz'
      obtain ⟨w, hw, hb⟩ := GlobalTheory.padicInt_two_cocycle_eq_pow_smul_of_reduction_coboundary l Γ ρ hρ r ρr h z.1 z.2 hz'
      refine ⟨Submodule.Quotient.mk ⟨w, hw⟩, ?_⟩
      rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq]
      exact hb
  · rintro ⟨y, rfl⟩
    induction y using Submodule.Quotient.induction_on with
    | H z =>
      have : reduceTwoCocyclesModPrimePow ρ r ρr h ((l : ℤ_[l]) ^ r • z) = 0 := by
        rw [LinearMap.map_smulₛₗ, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_smul]
      change Submodule.Quotient.mk (reduceTwoCocyclesModPrimePow ρ r ρr h ((l : ℤ_[l]) ^ r • z)) = 0
      rw [this, Submodule.Quotient.mk_zero]

theorem reduction_h2_surjective [ContinuousMul Γ] (ρ : Representation ℤ_[l] Γ ℤ_[l]) (hρ : ContAction ρ)
    (ρr : ∀ r, Representation (ZMod (l ^ r)) Γ (ZMod (l ^ r)))
    (h : ∀ r g x, PadicInt.toZModPow r (ρ g x) = ρr r g (PadicInt.toZModPow r x))
    (h3 : Subsingleton (Hn (ρr 1) 3)) (r : ℕ) : Function.Surjective (reduceH2ModPrimePow ρ r (ρr r) (h r)) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H y =>
    obtain ⟨z, hz, e⟩ := GlobalTheory.PadicCocycleLift.twoCocycle_lift l Γ ρ hρ (ρr 1) (h 1)
      (GlobalTheory.exists_coboundary_of_subsingleton_Hn_three _ Γ _ (ρr 1) h3) r (ρr r) (h r) y.1 y.2
    exact ⟨Submodule.Quotient.mk ⟨z, hz⟩,
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p => e p))⟩

theorem card_quot_lpow {X : Type} [AddCommGroup X] [Module ℤ_[l] X] {Y : Type} [AddCommGroup Y]
    (r : ℕ) (π : X →+ Y) (hs : Function.Surjective π)
    (hk : ∀ x, π x = 0 ↔ ∃ y, (l : ℤ_[l]) ^ r • y = x) :
    Nat.card (X ⧸ lpow l X r) = Nat.card Y := by
  have : (lpow l X r).toAddSubgroup = π.ker := by
    ext x; exact (hk x).symm
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hs).toEquiv, ← this]
  rfl

theorem finite_h2_padic_representation [ContinuousMul Γ] (ρ : Representation ℤ_[l] Γ ℤ_[l]) (hρ : ContAction ρ)
    (ρr : ∀ r, Representation (ZMod (l ^ r)) Γ (ZMod (l ^ r)))
    (h : ∀ r g x, PadicInt.toZModPow r (ρ g x) = ρr r g (PadicInt.toZModPow r x))
    (h1 : ∀ r, 0 < r → Finite (H1 (ρr r))) (h2 : Finite (H2 (ρr 1)))
    (h3 : Subsingleton (Hn (ρr 1) 3)) : Module.Finite ℤ_[l] (H2 ρ) := by
  refine GlobalTheory.padicInt_module_finite_of_separated_of_finite_quotient l _ ?_ fun x hx => ?_
  · refine Nat.finite_of_card_ne_zero ?_
    rw [card_quot_lpow 1 _ (reduction_h2_surjective ρ hρ ρr h h3 1) (reduction_h2_eq_zero_iff ρ hρ 1 _ (h 1))]
    exact Nat.card_pos.ne'
  · induction x using Submodule.Quotient.induction_on with
    | H z =>
      rw [Submodule.Quotient.mk_eq_zero]
      refine GlobalTheory.PadicH2Separated.mem_coboundaries_of_forall_pow l Γ ρ ρr h h1 z.1 z.2 fun r => ?_
      obtain ⟨y, hy⟩ := hx r
      induction y using Submodule.Quotient.induction_on with
      | H w =>
        rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hy
        exact ⟨w.1, w.2, hy⟩

end GlobalTheory.TateLimit

#print axioms GlobalTheory.TateLimit.reduction_h2_surjective
#print axioms GlobalTheory.TateLimit.finite_h2_padic_representation
