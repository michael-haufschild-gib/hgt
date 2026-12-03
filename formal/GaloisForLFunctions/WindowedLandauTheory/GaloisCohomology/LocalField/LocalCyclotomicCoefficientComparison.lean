import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.PrimitiveRootCoefficientEquivalence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCohomologyComparison
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCohomologyGroupEquivalence
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.CohomologyCocycleRepresentatives
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! On an open subgroup of index prime to p, constant characteristic-p
coefficients identify equivariantly with the p-th roots of unity. -/

noncomputable section

namespace GroundTheory.ProfCoh

open CategoryTheory Limits MonoidalCategory Representation ReciprocityTheory.Gal
open GlobalTheory.CompanionTheory.KummerCup
open WindowedLandauTheory.ConjugateSelfDual

variable (K Ω : Type) [Field K] [CharZero K] [Field Ω]
  [Algebra K Ω] [IsSepClosure K Ω]

local instance : Algebra.IsIntegral K Ω := by
  letI : Algebra.IsAlgebraic K Ω := IsSepClosure.separable.isAlgebraic
  exact Algebra.IsAlgebraic.isIntegral

local instance (V : Subgroup Gal(Ω/K)) (p : ℕ) :
    IsDiscreteRep (Rep.res V.subtype (galRootsOfUnity.{0} K Ω p)) := by
  letI : IsDiscreteRep (galRootsOfUnity.{0} K Ω p) := isDiscreteRep_galRootsOfUnity p
  exact isDiscreteRep_res_subtype _ V

theorem exists_cyclotomic_cohomology_comparison (p : ℕ) [Fact p.Prime]
    (U : OpenSubgroup Gal(Ω/K)) :
    ∃ (V : OpenSubgroup Gal(Ω/K)) (W : OpenSubgroup (U : Subgroup Gal(Ω/K))),
      ¬ p ∣ (W : Subgroup (U : Subgroup Gal(Ω/K))).index ∧
      ∀ n : ℕ, Nonempty
        (cohomology (Rep.res (W : Subgroup (U : Subgroup Gal(Ω/K))).subtype
          (𝟙_ (Rep.{0} (ZMod p) (U : Subgroup Gal(Ω/K))))) n ≃+
          cohomology (Rep.res (V : Subgroup Gal(Ω/K)).subtype (galRootsOfUnity.{0} K Ω p)) n) := by
  classical
  let G := Gal(Ω/K)
  let U₀ : Subgroup G := U
  let A := 𝟙_ (Rep.{0} (ZMod p) U₀)
  have hp : p.Prime := Fact.out
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K
  letI : IsAlgClosed Ω := inferInstance
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω p
  let ζ := hz.toRootsOfUnity.val
  have hζ : IsPrimitiveRoot ζ p := IsPrimitiveRoot.coe_units_iff.mp hz
  let c : G →* (ZMod p)ˣ := hz.autToPow K
  have hc (g : G) : g (ζ : Ω) = (ζ : Ω) ^ (c g : ZMod p).val :=
    (hz.autToPow_spec K g).symm
  let M : Rep.{0} (ULift.{0} ℤ) G := galRootsOfUnity.{0} K Ω p
  letI : IsDiscreteRep M := isDiscreteRep_galRootsOfUnity p
  let a : M := Additive.ofMul hz.toRootsOfUnity
  have hopen : IsOpen (c.ker : Set G) := by
    convert isOpen_stabilizer M a using 1
    ext g
    change c g = 1 ↔ g ∈ stabilizer M.ρ a
    rw [mem_stabilizer]
    constructor
    · intro h
      apply Additive.toMul.injective
      apply Subtype.ext
      apply Units.ext
      change g (ζ : Ω) = (ζ : Ω)
      calc
        g (ζ : Ω) = (ζ : Ω) ^ (c g : ZMod p).val := hc g
        _ = (1 : G) (ζ : Ω) := by rw [h, ← map_one c, ← hc]
        _ = (ζ : Ω) := rfl
    · intro h
      apply Units.ext
      apply ZMod.val_injective
      have hfix : g (ζ : Ω) = (ζ : Ω) :=
        congrArg (fun b : M => ((b.toMul.val : Ωˣ) : Ω)) h
      rw [← map_one c]
      exact hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
        ((hc g).symm.trans (hfix.trans (hc 1)))
  let V : OpenSubgroup G := U ⊓ ⟨c.ker, hopen⟩
  have hVU : (V : Subgroup G) ≤ U₀ := inf_le_left
  let W : OpenSubgroup U₀ :=
    ⟨(V : Subgroup G).subgroupOf U₀, V.isOpen.preimage continuous_subtype_val⟩
  let W₀ : Subgroup U₀ := W
  let d := c.comp U₀.subtype
  have hW : W₀ = d.ker := by
    ext g
    change (g.val ∈ U₀ ∧ c g.val = 1) ↔ c g.val = 1
    exact and_iff_right g.prop
  have hidx : ¬ p ∣ W₀.index := by
    rw [hW, Subgroup.index_ker]
    have hdvd := Subgroup.card_subgroup_dvd_card d.range
    rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units] at hdvd
    have hlt : p - 1 < p := Nat.sub_lt hp.pos Nat.zero_lt_one
    exact fun h => (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) hlt) (h.trans hdvd)
  let e := Subgroup.subgroupOfEquivOfLe hVU
  have he : Continuous e.toMonoidHom := by
    change Continuous (fun g : W₀ => (⟨g.val.val, g.prop⟩ : (V : Subgroup G)))
    exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have he' : Continuous e.symm.toMonoidHom := by
    change Continuous (fun g : (V : Subgroup G) => (⟨⟨g.val, hVU g.prop⟩, g.prop⟩ : W₀))
    exact (continuous_subtype_val.subtype_mk _).subtype_mk _
  let M₁ := Rep.res (V : Subgroup G).subtype M
  letI : IsDiscreteRep M₁ := isDiscreteRep_res_subtype M (V : Subgroup G)
  let M₀ := Rep.res U₀.subtype M
  letI : IsDiscreteRep M₀ := isDiscreteRep_res_subtype M U₀
  let M₂ := Rep.res W₀.subtype M₀
  letI : IsDiscreteRep M₂ := isDiscreteRep_res_subtype M₀ W₀
  let f : Rep.res e.toMonoidHom M₁ ⟶ M₂ := 𝟙 _
  refine ⟨V, W, hidx, fun n => ?_⟩
  letI : IsDiscreteRep A := isDiscreteRep_tensorUnit
  let A₂ := Rep.res W₀.subtype A
  letI : IsDiscreteRep A₂ := isDiscreteRep_res_subtype A W₀
  letI := isIso_cohomologyMapAlong_of_mulEquiv e he he' f Function.bijective_id n
  obtain ⟨u⟩ := CompanionTheory.LocalTateOrthogonality.Gcoh.cohomology_addEquiv_of_equivariant
    A₂ M₂ (muEquiv ζ hζ) (fun g x => by
      have hg : c g.val.val = 1 :=
        (show g.val.val ∈ U₀ ∧ c g.val.val = 1 from g.prop).2
      have h := mu_equivariant K Ω p c ζ hζ hc g.val.val x
      rw [charRep_apply, hg, Units.val_one, one_mul] at h
      exact h) n
  exact ⟨u.trans (asIso (cohomologyMapAlong e.toMonoidHom he f n)).toLinearEquiv.symm.toAddEquiv⟩

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.exists_cyclotomic_cohomology_comparison
