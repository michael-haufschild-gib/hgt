import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Statement
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! The additive p-adic quotient is discrete because the valuation
ring is open. Continuous scalar characters therefore act continuously
on the quotient, including the cyclotomic twists. -/

open NumberField IsDedekindDomain ReciprocityTheory.Gal WindowedLandauTheory.GaloisCohomology
open WindowedLandauTheory.ConjugateSelfDual

namespace UpperTheory.V.LDataCardLeFinrank

theorem continuous_padicQuotient_scalar_action :
    ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] (ψ : Γ →* ℤ_[l]ˣ), (Continuous fun g => ((ψ g : ℤ_[l]ˣ) : ℤ_[l])) → ContAction (scalRep (QZ l) ψ) := by
  intro l _ Γ _ _ ψ hψ
  unfold ReciprocityTheory.Gal.ContAction
  apply continuous_prod_of_discrete_right.mpr
  intro a
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (ZlSub l) a
  let q : ℚ_[l] → QZ l := fun z => Submodule.Quotient.mk z
  have hmk : Continuous q := by
    refine (continuous_discrete_rng (β := QZ l)).mpr ?_
    intro b
    obtain ⟨y, rfl⟩ : ∃ y, q y = b := Submodule.Quotient.mk_surjective (ZlSub l) b
    have e : q ⁻¹' {q y} = Metric.closedBall y 1 := by
      ext z
      have h1 : q z = q y ↔ z - y ∈ ZlSub l := Submodule.Quotient.eq (ZlSub l)
      rw [Set.mem_preimage, Set.mem_singleton_iff, h1, LinearMap.mem_range,
        Metric.mem_closedBall, dist_eq_norm]
      constructor
      · rintro ⟨w, hw⟩
        rw [← hw]
        exact w.norm_le_one
      · intro h
        exact ⟨⟨z - y, h⟩, rfl⟩
    rw [e]
    exact IsUltrametricDist.isOpen_closedBall y one_ne_zero
  have hc : Continuous fun g : Γ => ((ψ g : ℤ_[l]) : ℚ_[l]) * x :=
    (continuous_subtype_val.comp hψ).mul continuous_const
  refine (hmk.comp hc).congr ?_
  intro g
  rfl


theorem continuous_ldata_cyclotomic_character
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {l : ℕ} [Fact l.Prime] (D : LData F Ω l) : Continuous D.chi := by
  let S : Set (HeightOneSpectrum (𝓞 F)) := D.S
  have hq : Topology.IsQuotientMap (toGS Ω S) := QuotientGroup.isQuotientMap_mk _
  apply hq.continuous_iff.mpr
  change Continuous (D.chi.comp (toGS Ω S))
  rw [D.hchi]
  exact continuous_cycZ F Ω l

theorem contAction_qzTw
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {l : ℕ} [Fact l.Prime] (D : LData F Ω l) (e : ℤ) : ContAction (qzTw D e) :=
  continuous_padicQuotient_scalar_action l _ _ <|
    Units.continuous_val.comp ((continuous_ldata_cyclotomic_character D).zpow (-e))

end UpperTheory.V.LDataCardLeFinrank

#print axioms UpperTheory.V.LDataCardLeFinrank.contAction_qzTw
