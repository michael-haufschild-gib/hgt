import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.CompletionAlgebraicEmbedding
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.LocalField.AlgebraicClosureIsometricExtension

/-! The decomposition group is the absolute Galois group of the completion, compatibly with the embedding of the global algebraic closure. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual

namespace GlobalTheory.LocDec

private abbrev Kbar {E : Type} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) := AlgebraicClosure (w.adicCompletion E)

private abbrev GalLoc {E : Type} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) := Gal(Kbar w / w.adicCompletion E)

private theorem norm_eq_of_le_one_iff {Ω L : Type} [Field Ω] [NormedField L] (j j' : Ω →+* L)
    (h : ∀ x, ‖j x‖ ≤ 1 ↔ ‖j' x‖ ≤ 1) (x₀ : Ω) (h₀ : ‖j' x₀‖ = ‖j x₀‖) (h₁ : 0 < ‖j x₀‖)
    (h₂ : ‖j x₀‖ < 1) (x : Ω) : ‖j' x‖ = ‖j x‖ := by
  let v : AbsoluteValue Ω ℝ := (NormedField.toAbsoluteValue L).comp j.injective
  let v' : AbsoluteValue Ω ℝ := (NormedField.toAbsoluteValue L).comp j'.injective
  have hv : ∀ y, v y = ‖j y‖ := fun _ => rfl
  have hv' : ∀ y, v' y = ‖j' y‖ := fun _ => rfl
  have he : v.IsEquiv v' := by
    intro a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · have := h (a / b)
      rw [map_div₀, map_div₀, norm_div, norm_div, div_le_one (by simpa using hb),
        div_le_one (by simpa using hb)] at this
      exact this
  obtain ⟨c, hc, hcv⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 he
  have e₁ := congrFun hcv x₀
  simp only [hv, hv'] at e₁
  have hc1 : c = 1 := (Real.rpow_right_inj h₁ h₂.ne).1 ((e₁.trans h₀).trans (Real.rpow_one _).symm)
  have e₂ := congrFun hcv x
  simp only [hv, hv', hc1, Real.rpow_one] at e₂
  exact e₂.symm

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]

/-- The decomposition group acts on the completed algebraic closure by extending its action on the dense image. -/
theorem exists_completion_galois_equiv (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) :
    ∃ (ι : Ω →ₐ[E] Kbar w) (θ : Dec (F := E) A ≃* GalLoc w), Continuous θ ∧ Continuous θ.symm ∧
      ∀ (σ : Dec (F := E) A) (x : Ω), θ σ (ι x) = ι ((σ : G E Ω) x) := by
  letI : NontriviallyNormedField (w.adicCompletion E) := completionNormedField w
  letI : NormedField (Kbar w) := spectralNorm.normedField (w.adicCompletion E) (Kbar w)
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have : CharZero (w.adicCompletion E) :=
    charZero_of_injective_algebraMap (algebraMap E (w.adicCompletion E)).injective
  have hdE : DenseRange (algebraMap E (w.adicCompletion E)) := HeightOneSpectrum.denseRange_algebraMap E w
  obtain ⟨ι, hA⟩ := exists_completion_embedding w A h
  have hd : DenseRange ι := denseRange_of_isAlgClosed (w.adicCompletion E) E Ω hdE ι
  have hnorm : ∀ (g : GalLoc w) (y : Kbar w), ‖g y‖ = ‖y‖ := fun g y =>
    (spectralNorm_eq_of_equiv g y).symm
  have hcont : ∀ g : GalLoc w, Continuous g := fun g =>
    (AddMonoidHomClass.isometry_of_norm g (hnorm g)).continuous

  have hres : ∀ g : GalLoc w, ∃ σ ∈ Dec (F := E) A, ∀ x : Ω, g (ι x) = ι (σ x) := by
    intro g
    letI : Algebra Ω (Kbar w) := ι.toRingHom.toAlgebra
    have : IsScalarTower E Ω (Kbar w) := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
    let ta : Kbar w →ₐ[E] Kbar w := g.toAlgHom.restrictScalars E
    let σ : Ω ≃ₐ[E] Ω := ta.restrictNormal' Ω
    have hσ : ∀ x, g (ι x) = ι (σ x) := fun x => (ta.restrictNormal_commutes Ω x).symm
    refine ⟨σ, ?_, hσ⟩
    rw [mem_Dec]
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hA, hA, ← hnorm g, hσ]
    simp
  choose r hr hr' using hres
  let ρ : GalLoc w →* Dec (F := E) A := MonoidHom.mk' (fun g => ⟨r g, hr g⟩) fun g g' => by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply ι.toRingHom.injective
    change ι (r (g * g') x) = ι (r g (r g' x))
    rw [← hr', ← hr', ← hr']
    rfl
  have hρ : ∀ (g : GalLoc w) (x : Ω), g (ι x) = ι ((ρ g : Ω ≃ₐ[E] Ω) x) := hr'
  have hinj : Function.Injective ρ := fun g g' hgg => by
    have := hd.equalizer (hcont g) (hcont g') (funext fun x => by simp only [Function.comp_apply]; rw [hρ, hρ, hgg])
    exact AlgEquiv.ext (congrFun this)

  obtain ⟨x₀, hx₀, hx₀'⟩ : ∃ x₀ : E, 0 < ‖ι (algebraMap E Ω x₀)‖ ∧ ‖ι (algebraMap E Ω x₀)‖ < 1 := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    have hn : ∀ y : E, ‖ι (algebraMap E Ω y)‖ = ‖algebraMap E (w.adicCompletion E) y‖ := fun y => by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply E (w.adicCompletion E) (Kbar w)]
      exact spectralNorm_extends _
    have hv : ∀ y : E, Valued.v (algebraMap E (w.adicCompletion E) y) = w.valuation E y := fun y => by
      exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w y
    refine ⟨(a : E), ?_, ?_⟩
    · rw [hn, norm_pos_iff, map_ne_zero]
      exact_mod_cast ha0
    · rw [hn, Valued.toNormedField.norm_lt_one_iff, hv]
      exact (HeightOneSpectrum.valuation_lt_one_iff_mem w a).2 ha
  have hsurj : Function.Surjective ρ := fun σ => by
    let j' : Ω →ₐ[E] Kbar w := ι.comp (σ : Ω ≃ₐ[E] Ω).toAlgHom
    have hj' : ∀ x, ‖j' x‖ = ‖ι x‖ := norm_eq_of_le_one_iff ι.toRingHom j'.toRingHom
      (fun x => by
        change ‖ι x‖ ≤ 1 ↔ ‖ι ((σ : Ω ≃ₐ[E] Ω) x)‖ ≤ 1
        rw [← hA, ← hA, apply_mem_iff_of_mem_Dec σ.2])
      (algebraMap E Ω x₀) (by
        change ‖ι ((σ : Ω ≃ₐ[E] Ω) (algebraMap E Ω x₀))‖ = _
        rw [AlgEquiv.commutes]; rfl) hx₀ hx₀'
    obtain ⟨τ, hτ⟩ := exists_algEquiv_of_norm_eq (w.adicCompletion E) E Ω hdE ι j' hd hj'
    refine ⟨τ, Subtype.ext (AlgEquiv.ext fun x => ι.toRingHom.injective ?_)⟩
    change ι ((ρ τ : Ω ≃ₐ[E] Ω) x) = ι ((σ : Ω ≃ₐ[E] Ω) x)
    rw [← hρ, hτ]
    rfl
  have hc : Continuous ρ := by
    refine continuous_induced_rng.2 ?_
    refine continuous_of_continuousAt_one ((Dec (F := E) A).subtype.comp ρ) ?_
    intro s hs
    rw [map_one, krullTopology_mem_nhds_one_iff] at hs
    obtain ⟨L, hL, hsub⟩ := hs
    let b := Module.finBasis E L
    have hi : ∀ i, ∀ᶠ g : GalLoc w in nhds 1, g (ι (b i)) = ι (b i) := fun i =>
      (stabilizer_isOpen_of_isIntegral (K := w.adicCompletion E) (ι (b i))).mem_nhds
        (show (1 : GalLoc w) • ι (b i) = ι (b i) from rfl)
    rw [Filter.mem_map]
    filter_upwards [Filter.eventually_all.2 hi] with g hg
    apply hsub
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have : ((ρ g : Ω ≃ₐ[E] Ω).toLinearMap.comp L.val.toLinearMap) = L.val.toLinearMap :=
      b.ext fun i => ι.toRingHom.injective ((hρ g _).symm.trans (hg i))
    exact LinearMap.congr_fun this ⟨x, hx⟩
  let e := MulEquiv.ofBijective ρ ⟨hinj, hsurj⟩
  refine ⟨ι, e.symm, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) hc, hc,
    fun σ x => ?_⟩
  rw [hρ]
  exact congrArg (fun σ : Dec (F := E) A => ι ((σ : Ω ≃ₐ[E] Ω) x)) (e.apply_symm_apply σ)

end GlobalTheory.LocDec

end

#print axioms GlobalTheory.LocDec.exists_completion_galois_equiv
