import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.FiniteResidueFrobenius
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.GlobalB
import GaloisForLFunctions.WindowedLandauTheory.ReciprocityTheory.GaloisValuations.GlobalA
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WeilGroupAtFinitePlace

/-! Arithmetic Frobenius generates the quotient of a decomposition group by inertia. -/

open NumberField IsDedekindDomain WindowedLandauTheory.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne

namespace GlobalTheory.TameQuot

theorem mem_Ine_of_integral {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {A : ValuationSubring Ω} {τ : G F Ω} (hτ : τ ∈ Dec (F := F) A)
    (h : ∀ b : IntCl F Ω, A.valuation (τ b - b) < 1) : τ ∈ Ine (F := F) A := by
  refine ⟨hτ, fun x hx => ?_⟩
  obtain ⟨s, t, hs, ht, hs1, e⟩ := exists_den F A hx
  have h1 : A.valuation (τ s - s) < 1 := h ⟨s, hs.tower_top⟩
  have h2 : A.valuation (τ t - t) < 1 := h ⟨t, ht.tower_top⟩
  have h3 : A.valuation (τ s) = 1 := by
    rw [← hs1]; exact Valuation.map_eq_of_sub_lt _ (by rwa [hs1])
  have e1 : τ s * (τ x - x) = (τ t - t) - (τ s - s) * x := by rw [← e, map_mul]; ring
  have h4 : A.valuation (τ s * (τ x - x)) < 1 := by
    rw [e1]
    refine Valuation.map_sub_lt _ h2 ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hx) h1
  rwa [map_mul, h3, one_mul] at h4

open scoped Pointwise in
theorem exists_pow_cong {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)} (hA : IsPlaceOver A v)
    {g : G F Ω} (hg : g ∈ Dec (F := F) A) (X : Finset (IntCl F Ω)) :
    ∃ i : ℕ, ∀ b ∈ X, A.valuation (g b - (b : Ω) ^ normV v ^ i) < 1 := by
  classical
  set Q := primeBelow (F := F) A with hQ
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : Q.LiesOver v.asIdeal := ⟨(under_primeBelow hA).symm⟩
  have : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 F) Q
    (by rw [show Ideal.comap (algebraMap (𝓞 F) (IntCl F Ω)) Q = v.asIdeal from
      under_primeBelow hA]; exact v.isMaximal)
  let : Field (IntCl F Ω ⧸ Q) := Ideal.Quotient.field Q
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  have : Algebra.IsIntegral (𝓞 F ⧸ v.asIdeal) (IntCl F Ω ⧸ Q) :=
    Ideal.Quotient.algebra_isIntegral_of_liesOver Q v.asIdeal
  have : Algebra.IsAlgebraic (𝓞 F ⧸ v.asIdeal) (IntCl F Ω ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have hgQ : g ∈ MulAction.stabilizer (G F Ω) Q := by
    show g • Q = Q
    rw [hQ, ← primeBelow_smul, mem_Dec.1 hg]
  obtain ⟨i, hi⟩ := GlobalTheory.CardinalPower.exists_pow_card_eq
    (Ideal.Quotient.stabilizerHom Q v.asIdeal (G F Ω) ⟨g, hgQ⟩) (X.image (Ideal.Quotient.mk Q))
  refine ⟨i, fun b hb => ?_⟩
  have h1 : Ideal.Quotient.mk Q (g • b) = _ := hi _ (Finset.mem_image_of_mem _ hb)
  have h2 : g • b - b ^ normV v ^ i ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, h1, Fintype.card_eq_nat_card]
    exact sub_self _
  exact h2

theorem frob_pow_cong {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {A : ValuationSubring Ω} {q : ℕ} {φ : G F Ω} (hφ : IsFrob A q φ) (i : ℕ) :
    ActsAs A q (φ ^ i) i 0 := by
  induction i with
  | zero => simpa using actsAs_zero_iff.2 (Ine (F := F) A).one_mem
  | succ i ih => rw [pow_succ]; exact ih.mul (actsAs_one_iff.2 hφ)

theorem closure_frob_sup_Ine : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F)), IsPlaceOver A v → ∀ φ : Dec (F := F) A, IsFrob A (normV v) (φ : G F Ω) → (Subgroup.zpowers φ ⊔ (Ine (F := F) A).subgroupOf (Dec (F := F) A)).topologicalClosure = ⊤ := by
  intro F Ω _ _ _ _ _ A v hA φ hφ
  have : IsGalois F Ω := IsAlgClosure.isGalois F Ω
  have : CompactSpace (Dec (F := F) A) := isCompact_iff_compactSpace.1 (isClosed_Dec A).isCompact
  rw [eq_top_iff]
  rintro g -
  set S := (Subgroup.zpowers φ ⊔ (Ine (F := F) A).subgroupOf (Dec (F := F) A)).topologicalClosure
    with hS
  have hS' : IsClosed (S : Set (Dec (F := F) A)) := Subgroup.isClosed_topologicalClosure _
  obtain ⟨s, hs, hs'⟩ := hS'.isCompact.inter_iInter_nonempty
    (fun b : IntCl F Ω => {s : Dec (F := F) A | A.valuation (g.1 b - s.1 b) < 1})
    (fun b => (isClosed_setOf_apply (F := F) (b : Ω)
      (fun t => A.valuation (g.1 b - t) < 1)).preimage continuous_subtype_val)
    (fun X => by
      obtain ⟨i, hi⟩ := exists_pow_cong hA g.2 X
      refine ⟨φ ^ i, Subgroup.le_topologicalClosure _
        (Subgroup.mem_sup_left (pow_mem (Subgroup.mem_zpowers _) i)), ?_⟩
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      intro b hb
      have h1 := (frob_pow_cong hφ i).2 b (valuation_le_one_intCl A b)
      rw [pow_zero, pow_one] at h1
      exact cong_trans (hi b hb) (cong_symm h1))
  have h2 : (s⁻¹ * g).1 ∈ Ine (F := F) A := mem_Ine_of_integral (s⁻¹ * g).2 fun b => by
    rw [← valuation_apply_lt_one_iff s.2, map_sub, Subgroup.coe_mul, Subgroup.coe_inv,
      AlgEquiv.mul_apply, mul_inv_apply]
    exact Set.mem_iInter.1 hs' b
  have h3 := S.mul_mem hs (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right
    (Subgroup.mem_subgroupOf.2 h2)))
  rwa [mul_inv_cancel_left] at h3

end GlobalTheory.TameQuot

#print axioms GlobalTheory.TameQuot.closure_frob_sup_Ine
