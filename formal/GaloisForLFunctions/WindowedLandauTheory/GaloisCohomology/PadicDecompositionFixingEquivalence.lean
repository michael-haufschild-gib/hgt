import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.PadicAlgebraicEmbeddingExtension
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.CountablePadicSubfields
import Mathlib.FieldTheory.KrullTopology

/-! The decomposition group is isomorphic to the group of p-adic automorphisms fixing the embedded completion. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual

namespace GlobalTheory.PlaceBridge

variable {l : ℕ} [Fact l.Prime]

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {j : Ω →+* PadicAlgCl l}

omit [NumberField E] [IsAlgClosure E Ω] in
theorem mem_GK_iff (K : IntermediateField ℚ_[l] (PadicAlgCl l))
    (hK : K = IntermediateField.adjoin ℚ_[l] (Set.range fun x : E => j (algebraMap E Ω x)))
    (τ : Gal(PadicAlgCl l/ℚ_[l])) : τ ∈ K.fixingSubgroup ↔ ∀ x : E, τ (j (algebraMap E Ω x)) = j (algebraMap E Ω x) := by
  rw [IntermediateField.mem_fixingSubgroup_iff, hK]
  constructor
  · intro h x
    exact h _ (IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩)
  · intro h y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy => obtain ⟨x, rfl⟩ := hy; exact h x
    | algebraMap y => exact τ.commutes y
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | inv a _ ha => rw [map_inv₀, ha]
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]

theorem exists_restrict (hA : ∀ x, x ∈ A ↔ ‖j x‖ ≤ 1) (τ : Gal(PadicAlgCl l/ℚ_[l]))
    (h : ∀ x : E, τ (j (algebraMap E Ω x)) = j (algebraMap E Ω x)) :
    ∃ g ∈ Dec (F := E) A, ∀ x, τ (j x) = j (g x) := by
  let : Algebra Ω (PadicAlgCl l) := j.toAlgebra
  let : Algebra E (PadicAlgCl l) := (j.comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω (PadicAlgCl l) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ta : PadicAlgCl l →ₐ[E] PadicAlgCl l := ⟨τ.toRingEquiv.toRingHom, h⟩
  let g : Ω ≃ₐ[E] Ω := ta.restrictNormal' Ω
  have hg : ∀ x, τ (j x) = j (g x) := fun x => (ta.restrictNormal_commutes Ω x).symm
  refine ⟨g, ?_, hg⟩
  rw [mem_Dec]
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hA, hA, ← norm_algEquiv τ, hg]
  simp

theorem exists_mulEquiv (hA : ∀ x, x ∈ A ↔ ‖j x‖ ≤ 1) (K : IntermediateField ℚ_[l] (PadicAlgCl l))
    [FiniteDimensional ℚ_[l] K]
    (hK : K = IntermediateField.adjoin ℚ_[l] (Set.range fun x : E => j (algebraMap E Ω x))) :
    ∃ e : ↥(Dec (F := E) A) ≃* ↥(K.fixingSubgroup), Continuous e ∧ Continuous e.symm ∧
      ∀ (g : ↥(Dec (F := E) A)) (x : Ω),
        (e g).val (j x) = j ((g : Ω ≃ₐ[E] Ω) x) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have hd : DenseRange j := GlobalTheory.CompactRepField.denseRange_of_isAlgClosed_padicAlgCl l Ω j
  choose r hr hr' using fun τ : ↥(K.fixingSubgroup) => exists_restrict hA τ.1 ((mem_GK_iff K hK τ.1).1 τ.2)
  let ρ : ↥(K.fixingSubgroup) →* ↥(Dec (F := E) A) := MonoidHom.mk' (fun τ => ⟨r τ, hr τ⟩) fun σ τ => by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply j.injective
    change j (r (σ * τ) x) = j (r σ (r τ x))
    rw [← hr', ← hr', ← hr']
    rfl
  have hρ : ∀ (τ : ↥(K.fixingSubgroup)) (x : Ω), (τ : Gal(PadicAlgCl l/ℚ_[l])) (j x) = j ((ρ τ : Ω ≃ₐ[E] Ω) x) := hr'
  have hinj : Function.Injective ρ := fun σ τ h =>
    Subtype.ext (algEquiv_ext hd fun x => by rw [hρ, hρ, h])
  have hsurj : Function.Surjective ρ := fun g => by
    obtain ⟨τ, hτ⟩ := exists_algEquiv j (j.comp (g : Ω ≃ₐ[E] Ω).toRingEquiv.toRingHom) hd
      (norm_eq_of_le_one_iff _ _ fun x => by
        rw [← hA]
        exact ((hA _).symm.trans (apply_mem_iff_of_mem_Dec g.2 x)).symm)
    have hτ' : ∀ x, τ (j x) = j ((g : Ω ≃ₐ[E] Ω) x) := hτ
    refine ⟨⟨τ, (mem_GK_iff K hK τ).2 fun x => by rw [hτ', AlgEquiv.commutes]⟩, ?_⟩
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply j.injective
    rw [← hρ, hτ']
  have hc : Continuous ρ := by
    refine continuous_induced_rng.2 ?_
    refine continuous_of_continuousAt_one ((Dec (F := E) A).subtype.comp ρ) ?_
    intro s hs
    rw [map_one, krullTopology_mem_nhds_one_iff] at hs
    obtain ⟨L, hL, hsub⟩ := hs
    let b := Module.finBasis E L
    have hi : ∀ i, ∀ᶠ τ : ↥(K.fixingSubgroup) in nhds 1, (τ : Gal(PadicAlgCl l/ℚ_[l])) (j (b i)) = j (b i) := fun i =>
      ((stabilizer_isOpen_of_isIntegral (K := ℚ_[l]) (j (b i))).preimage
        continuous_subtype_val).mem_nhds (show ((1 : ↥(K.fixingSubgroup)) : Gal(PadicAlgCl l/ℚ_[l])) • j (b i) = j (b i) from rfl)
    rw [Filter.mem_map]
    filter_upwards [Filter.eventually_all.2 hi] with τ hτ
    apply hsub
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have : ((ρ τ : Ω ≃ₐ[E] Ω).toLinearMap.comp L.val.toLinearMap) = L.val.toLinearMap :=
      b.ext fun i => j.injective ((hρ τ _).symm.trans (hτ i))
    exact LinearMap.congr_fun this ⟨x, hx⟩
  have : CompactSpace ↥(K.fixingSubgroup) :=
    isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed K).isCompact
  let e := MulEquiv.ofBijective ρ ⟨hinj, hsurj⟩
  refine ⟨e.symm, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) hc, hc,
    fun g x => ?_⟩
  rw [hρ]
  exact congrArg (fun g : ↥(Dec (F := E) A) => j ((g : Ω ≃ₐ[E] Ω) x)) (e.apply_symm_apply g)

end GlobalTheory.PlaceBridge

#print axioms GlobalTheory.PlaceBridge.exists_mulEquiv
