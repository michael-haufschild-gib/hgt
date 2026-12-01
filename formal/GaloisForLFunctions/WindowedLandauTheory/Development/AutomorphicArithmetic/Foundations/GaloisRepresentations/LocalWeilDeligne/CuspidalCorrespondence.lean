import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.GoodCuspidalParameterMap
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.TwistedTameParameterInjective
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.TwistedTameParameterDual
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.WildParameterNorm
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompletionUnramifiedTwist

/-! Cuspidal parameters with compatibility laws for multisegment extension.
The good cuspidal parameters come from their tame types. On the
other classes, the determinant norm fixes the real unramified twist
of a nonscalar wild class of the correct rank. -/

noncomputable section

open NumberField IsDedekindDomain Matrix Representation
open WindowedLandauTheory.ConjugateSelfDual
open GlobalTheory.Reciprocity GlobalTheory.GLp GlobalTheory.PRep

namespace GlobalTheory.WeilDeligne

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}

local notation "Fv" => HeightOneSpectrum.adicCompletion E v

variable {α : Weil h →* (v.adicCompletion E)ˣ} (hα : IsLocalArtin E Ω α)

structure IsCuspidalCorrespondence (r : IrrGL Fv → WD h) : Prop where
  irreducible : ∀ x, x.IsCusp → (r x).Irreducible
  rank : ∀ x, x.IsCusp → (r x).lpDim = x.1
  one : ∀ χ hχ, r (IrrGL.ofCharacter v χ hχ) = WD.lpOfChar (χ.comp α) (IsLocalArtin.smooth E Ω hα hχ)
  unramified : ∀ x, x.IsCusp → ∀ s, r (x.unramifiedTwist v s) = (r x).lpTw s
  norm_det : ∀ x, x.IsCusp → ∀ σ, ‖((r x).detChar σ : ℂ)‖ = ‖(x.centralCharacter v (α σ) : ℂ)‖
  twist : ∀ x, x.IsCusp → x.GoodCusp v → ∀ χ hχ,
    r (x.detTwist χ hχ) = (r x).lpTwist (χ.comp α) (IsLocalArtin.smooth E Ω hα hχ)
  det : ∀ x, x.IsCusp → x.GoodCusp v → (r x).detChar = (x.centralCharacter v).comp α
  dual : ∀ n (π π' : IrrRep (GL (Fin n) Fv)),
    IrrGL.IsCusp (⟨n, π.cl⟩ : IrrGL Fv) → IrrGL.IsCusp (⟨n, π'.cl⟩ : IrrGL Fv) →
    IrrGL.GoodCusp v (⟨n, π.cl⟩ : IrrGL Fv) → Nonempty (π'.ρ.Equiv π.ρ.smoothDual) →
    r ⟨n, π'.cl⟩ = (r ⟨n, π.cl⟩).lpDual
  injective : ∀ x y, x.IsCusp → y.IsCusp → y.GoodCusp v → r x = r y → x = y
  depth : ∀ x, x.IsCusp → x.GoodCusp v → x.DepthZero v → (r x).Tame
  type : ∀ x, x.IsCusp → (r x).HasInflatedTypes x

private theorem rank_one_parameter_congr {ξ η : Weil h →* ℂˣ} (hξ : IsSmooth ξ) (hη : IsSmooth η)
    (he : ξ = η) : WD.lpOfChar ξ hξ = WD.lpOfChar η hη := by
  subst η
  rfl

private theorem rank_one_parameter_dual (ξ : Weil h →* ℂˣ) (hξ : IsSmooth ξ) (hi : IsSmooth ξ⁻¹) :
    (WD.lpOfChar ξ hξ).lpDual = WD.lpOfChar ξ⁻¹ hi := by
  have hirr := (WD.irreducible_lpOfChar ξ hξ).dual
  have hd : (WD.lpOfChar ξ hξ).lpDual.lpDim = 1 := by simp
  apply (WD.eq_lpOfChar_of_lpDim_eq_one _ hirr hd).trans
  apply rank_one_parameter_congr
  apply MonoidHom.ext
  intro g
  rw [WD.detChar_dual, WD.detChar_lpOfChar, MonoidHom.inv_apply]

theorem exists_cuspidal_correspondence :
    ∃ r : IrrGL Fv → WD h, IsCuspidalCorrespondence hα r := by
  classical
  obtain ⟨r₀, hOne, hTwist, hDepth, hGood⟩ := exists_good_cuspidal_parameter_map hα
  let J (n : ℕ) : WD h :=
    if hn : 2 ≤ n then (exists_wild_parameter_class h n hn).choose
    else WD.lpUnr (h := h) (fun _ : Fin 0 => 1)
  have hJ (n : ℕ) (hn : 2 ≤ n) :
      (J n).Irreducible ∧ (J n).lpDim = n ∧ (∀ g, ‖((J n).detChar g : ℂ)‖ = 1) ∧
        ∀ y χ hχ, WD.Tame y → J n ≠ y.lpTwist χ hχ := by
    simp only [J, dif_pos hn]
    exact (exists_wild_parameter_class h n hn).choose_spec
  let r (x : IrrGL Fv) : WD h :=
    if x.GoodCusp v then r₀ x else (J x.1).lpTw (IrrGL.centralNormExponent α x)
  have hg (x : IrrGL Fv) (hx : x.GoodCusp v) : r x = r₀ x := if_pos hx
  have hb (x : IrrGL Fv) (hx : ¬x.GoodCusp v) :
      r x = (J x.1).lpTw (IrrGL.centralNormExponent α x) := if_neg hx
  have htwo (x : IrrGL Fv) (hc : x.IsCusp) (hx : ¬x.GoodCusp v) : 2 ≤ x.1 := by
    have h1 : x.1 ≠ 1 := fun h1 => hx (Or.inl h1)
    have hp := hc.1
    omega
  have hOne' (x : IrrGL Fv) (h1 : x.1 = 1) :
      r x = WD.lpOfChar ((x.centralCharacter v).comp α) (IsLocalArtin.smooth E Ω hα (x.isOpen_ker_centralCharacter v)) := by
    rw [hg x (Or.inl h1)]
    obtain ⟨χ, hχ, rfl⟩ := IrrGL.exists_ofCharacter_of_rank_one v x h1
    rw [hOne]
    exact rank_one_parameter_congr _ _ (congrArg (fun ψ : Fvˣ →* ℂˣ => ψ.comp α)
      (IrrGL.centralCharacter_ofCharacter v χ hχ).symm)
  have hBasic (x : IrrGL Fv) (hc : x.IsCusp) (hx : x.GoodCusp v) :
      (r x).Irreducible ∧ (r x).lpDim = x.1 ∧ (r x).detChar = (x.centralCharacter v).comp α := by
    by_cases h1 : x.1 = 1
    · rw [hOne' x h1, h1]
      exact ⟨WD.irreducible_lpOfChar _ _, WD.lpDim_lpOfChar _ _, WD.detChar_lpOfChar _ _⟩
    · rw [hg x hx]
      exact (hGood x hc hx h1).irreducible_rank_det hα
  have hIR (x : IrrGL Fv) (hc : x.IsCusp) : (r x).Irreducible ∧ (r x).lpDim = x.1 := by
    by_cases hx : x.GoodCusp v
    · exact ⟨(hBasic x hc hx).1, (hBasic x hc hx).2.1⟩
    · rw [hb x hx]
      have hj := hJ _ (htwo x hc hx)
      exact ⟨hj.1.twist _ _, (WD.lpDim_twist _ _ _).trans hj.2.1⟩
  refine ⟨r, ⟨fun x hx => (hIR x hx).1, fun x hx => (hIR x hx).2, ?_, ?_, ?_, ?_,
    fun x hc hx => (hBasic x hc hx).2.2, ?_, ?_, ?_, ?_⟩⟩
  · intro χ hχ
    rw [hg _ (Or.inl rfl)]
    exact hOne χ hχ
  · intro x hc s
    let χ := completionAbsPow v s
    let hχ := isOpen_ker_completionAbsPow v s
    have ht : (x.unramifiedTwist v s).GoodCusp v ↔ x.GoodCusp v :=
      IrrGL.goodCusp_detTwist_iff v x χ hχ
    by_cases hx : x.GoodCusp v
    · rw [hg (x.unramifiedTwist v s) (ht.mpr hx), hg x hx, IrrGL.unramifiedTwist, hTwist x hc hx]
      exact WD.lpTwist_congr _ (completionAbsPow_comp_inverseArtin hα s) _ _
    · rw [hb (x.unramifiedTwist v s) (fun hs => hx (ht.mp hs)), hb x hx, IrrGL.rank_unramifiedTwist,
        IrrGL.centralNormExponent_unramifiedTwist hα x hc.1 s, WD.lpTw_add]
  · intro x hc σ
    by_cases hx : x.GoodCusp v
    · rw [(hBasic x hc hx).2.2]
      rfl
    · rw [hb _ hx]
      have hj := hJ _ (htwo x hc hx)
      have he := WD.det_norm_lpTw (hj.2.1.symm ▸ hc.1) hj.2.2.1
        ((x.centralCharacter v).comp α) (IsLocalArtin.smooth E Ω hα (x.isOpen_ker_centralCharacter v)) σ
      simpa only [hj.2.1, IrrGL.centralNormExponent, MonoidHom.comp_apply] using he
  · intro x hc hx χ hχ
    rw [hg _ (hx.detTwist v χ hχ), hg _ hx]
    exact hTwist x hc hx χ hχ
  · intro n π π' hc hc' hx ⟨e⟩
    let x : IrrGL Fv := ⟨n, π.cl⟩
    let y : IrrGL Fv := ⟨n, π'.cl⟩
    by_cases h1 : n = 1
    · have hχ := x.isOpen_ker_centralCharacter v
      have hi : IsSmooth (((x.centralCharacter v).comp α)⁻¹) :=
        IsLocalArtin.smooth E Ω hα (isOpen_ker_inv _ hχ)
      rw [hOne' x h1, hOne' y h1, rank_one_parameter_dual _ _ hi]
      exact rank_one_parameter_congr _ _ (congrArg (fun χ : Fvˣ →* ℂˣ => χ.comp α)
        (IrrGL.centralCharacter_smoothDual v π π' e))
    · obtain ⟨⟨p, hp, i, hi⟩, -⟩ := hx.resolve_left h1
      letI : Fact p.Prime := hp
      have hy := (hGood x hc hx h1).smoothDual hα i hi π π' e hc'
      obtain ⟨u, b, χ, hχ, hu, hd, hP, he, hparam⟩ := hy
      have hg' : y.GoodCusp v := Or.inr ⟨⟨p, hp, i, hi⟩, u, χ, hχ, hd, he⟩
      rw [hg _ hx, hg _ hg']
      exact twisted_tame_cuspidal_parameter_unique hα i hi (hGood y hc' hg' h1)
        ⟨u, b, χ, hχ, hu, hd, hP, he, hparam⟩
  · intro x y hc hc' hy he
    have hr : x.1 = y.1 := (hIR x hc).2.symm.trans ((congrArg WD.lpDim he).trans (hIR y hc').2)
    by_cases h1 : y.1 = 1
    · have hx1 : x.1 = 1 := hr.trans h1
      have hh := congrArg WD.detChar he
      rw [(hBasic x hc (Or.inl hx1)).2.2, (hBasic y hc' hy).2.2] at hh
      apply IrrGL.eq_of_rankOne_centralCharacter_eq v hx1 h1
      apply MonoidHom.ext
      intro z
      obtain ⟨σ, rfl⟩ := hα.surj z
      exact DFunLike.congr_fun hh σ
    · obtain ⟨⟨p, hp, i, hi⟩, -⟩ := hy.resolve_left h1
      letI : Fact p.Prime := hp
      have hTy := hGood y hc' hy h1
      rw [hg y hy] at he
      by_cases hx : x.GoodCusp v
      · rw [hg x hx] at he
        exact eq_of_common_twisted_tame_cuspidal_parameter hα i hi
          (he ▸ hGood x hc hx (fun hx1 => h1 (hr.symm.trans hx1))) hTy
      · obtain ⟨u, b, χ, hχ, hu, hd, hP, he', hp'⟩ := hTy
        rw [hb x hx, hp'] at he
        exact (WD.not_twist_tame_lpTw (hJ _ (htwo x hc hx)).2.2.2 _ _ _ _ hP.tame he).elim
  · intro x hc hx hd
    by_cases h1 : x.1 = 1
    · obtain ⟨χ, hχ, rfl⟩ := IrrGL.exists_ofCharacter_of_rank_one v x h1
      rw [hg _ (Or.inl rfl), hOne]
      exact (WD.tame_lpOfArtinChar_iff hα χ hχ).mpr ((IrrGL.depthZero_ofCharacter_iff v χ hχ).mp hd)
    · obtain ⟨⟨p, hp, i, hi⟩, -⟩ := hx.resolve_left h1
      letI : Fact p.Prime := hp
      rw [hg _ hx]
      exact (hDepth p i hi x hc hd).tame
  · intro x hc p _ i hi D s hs τ hτ θ hθ hName π hπ ht
    have hcl : (⟨x.1, π.cl⟩ : IrrGL Fv) = x :=
      (congrArg (Sigma.mk x.1) hπ).trans (by cases x; rfl)
    have hd := hcl ▸ depthZero_of_inflated_type v i hi π τ ht
    have hχ : IsOpen ((1 : Fvˣ →* ℂˣ).ker : Set Fvˣ) := by simp
    have hx : x.GoodCusp v :=
      Or.inr ⟨⟨p, inferInstance, i, hi⟩, x, 1, hχ, hd, (IrrGL.detTwist_one x hχ).symm⟩
    rw [hg x hx]
    exact (hDepth p i hi x hc hd).types p i hi D s hs τ hτ θ hθ hName π hπ ht

end GlobalTheory.WeilDeligne

#print axioms GlobalTheory.WeilDeligne.exists_cuspidal_correspondence
