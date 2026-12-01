import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.LocalWeilDeligne.TwistedTameParameterTypeLaw
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.CompletionRankOneClass

/-! Rank-one characters and twists of depth-zero cuspidals
give a determinant-twist compatible correspondence on the
good cuspidal classes. -/

noncomputable section

open NumberField IsDedekindDomain Representation
open WindowedLandauTheory.ConjugateSelfDual
open GlobalTheory.Reciprocity GlobalTheory.GLp GlobalTheory.PRep

namespace GlobalTheory.WeilDeligne

variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A v}

local notation "Fv" => HeightOneSpectrum.adicCompletion E v

variable {α : Weil h →* (v.adicCompletion E)ˣ} (hα : IsLocalArtin E Ω α)

private theorem lpOfChar_comp_twist (χ ψ : Fvˣ →* ℂˣ)
    (hχ : IsOpen (χ.ker : Set Fvˣ)) (hψ : IsOpen (ψ.ker : Set Fvˣ)) :
    (WD.lpOfChar (χ.comp α) (IsLocalArtin.smooth E Ω hα hχ)).lpTwist (ψ.comp α) (IsLocalArtin.smooth E Ω hα hψ) =
      WD.lpOfChar ((χ * ψ).comp α) (IsLocalArtin.smooth E Ω hα (isOpen_ker_mul _ _ hχ hψ)) := by
  rw [WD.lpOfChar, WD.lpTwist_mk, WD.lpOfChar]
  apply WD.sound
  refine ⟨LinearEquiv.refl ℂ _, ?_, fun _ => rfl⟩
  intro s w
  funext j
  change (ψ (α s) : ℂ) * (WDRep.ofChar (χ.comp α) (IsLocalArtin.smooth E Ω hα hχ)).ρ s w j =
    (WDRep.ofChar ((χ * ψ).comp α) (IsLocalArtin.smooth E Ω hα (isOpen_ker_mul _ _ hχ hψ))).ρ s w j
  simp only [WDRep.ofChar_ρ_apply, MonoidHom.comp_apply, MonoidHom.mul_apply, Units.val_mul]
  rw [← mul_assoc, mul_comm (ψ (α s) : ℂ)]

/-- The good correspondence respects characters, determinant twisting and tame types. -/
theorem exists_good_cuspidal_parameter_map :
    ∃ r : IrrGL Fv → WD h,
      (∀ (χ : Fvˣ →* ℂˣ) (hχ : IsOpen (χ.ker : Set Fvˣ)),
        r (IrrGL.ofCharacter v χ hχ) = WD.lpOfChar (χ.comp α) (IsLocalArtin.smooth E Ω hα hχ)) ∧
      (∀ x, x.IsCusp → x.GoodCusp v → ∀ (χ : Fvˣ →* ℂˣ) (hχ : IsOpen (χ.ker : Set Fvˣ)),
        r (x.detTwist χ hχ) = (r x).lpTwist (χ.comp α) (IsLocalArtin.smooth E Ω hα hχ)) ∧
      (∀ (p : ℕ) [Fact p.Prime] (i : ℚ_[p] ≃+* Fv), Continuous i →
        ∀ x, x.IsCusp → x.DepthZero v → IsTameCuspidalParameter α x (r x)) ∧
      (∀ x, x.IsCusp → x.GoodCusp v → x.1 ≠ 1 → IsTwistedTameCuspidalParameter hα x (r x)) := by
  classical
  let r (x : IrrGL Fv) : WD h :=
    if h1 : x.1 = 1 then WD.lpOfChar ((x.centralCharacter v).comp α) (IsLocalArtin.smooth E Ω hα (x.isOpen_ker_centralCharacter v))
    else if hg : x.IsCusp ∧ x.GoodCusp v then
      (exists_twisted_tame_cuspidal_parameter hα hg.1 hg.2 h1).choose
    else WD.lpUnr (h := h) (fun _ : Fin 0 => 1)
  have hOne (χ : Fvˣ →* ℂˣ) (hχ : IsOpen (χ.ker : Set Fvˣ)) :
      r (IrrGL.ofCharacter v χ hχ) = WD.lpOfChar (χ.comp α) (IsLocalArtin.smooth E Ω hα hχ) := by
    have h1 : (IrrGL.ofCharacter v χ hχ).1 = 1 := rfl
    simp only [r, dif_pos h1]
    have he := IrrGL.centralCharacter_ofCharacter v χ hχ
    have hcongr (θ θ' : Fvˣ →* ℂˣ) (hθ : IsOpen (θ.ker : Set Fvˣ))
        (hθ' : IsOpen (θ'.ker : Set Fvˣ)) (e : θ = θ') :
        WD.lpOfChar (θ.comp α) (IsLocalArtin.smooth E Ω hα hθ) = WD.lpOfChar (θ'.comp α) (IsLocalArtin.smooth E Ω hα hθ') := by
      subst θ'
      rfl
    exact hcongr _ _ (IrrGL.isOpen_ker_centralCharacter v (IrrGL.ofCharacter v χ hχ)) hχ he
  have hTwisted (x : IrrGL Fv) (hx : x.IsCusp) (hg : x.GoodCusp v) (hn : x.1 ≠ 1) :
      IsTwistedTameCuspidalParameter hα x (r x) := by
    have h : x.IsCusp ∧ x.GoodCusp v := ⟨hx, hg⟩
    simp only [r, dif_neg hn, dif_pos h]
    exact (exists_twisted_tame_cuspidal_parameter hα hx hg hn).choose_spec
  refine ⟨r, hOne, ?_, ?_, hTwisted⟩
  · intro x hx hg χ hχ
    by_cases h1 : x.1 = 1
    · obtain ⟨ψ, hψ, rfl⟩ := IrrGL.exists_ofCharacter_of_rank_one v x h1
      rw [IrrGL.ofCharacter_detTwist v, hOne, hOne]
      exact (lpOfChar_comp_twist hα ψ χ hψ hχ).symm
    · obtain ⟨⟨p, hp, i, hi⟩, -⟩ := hg.resolve_left h1
      letI : Fact p.Prime := hp
      exact twisted_tame_cuspidal_parameter_unique hα i hi
        (hTwisted _ (hx.detTwist χ hχ) (hg.detTwist v χ hχ) h1)
        ((hTwisted x hx hg h1).detTwist hα χ hχ)
  · intro p _ i hi x hx hdx
    obtain ⟨a, ha⟩ := exists_tame_cuspidal_parameter i hi hα x hx hdx
    by_cases hn : x.1 = 1
    · have he := a.eq_lpOfChar_of_lpDim_eq_one ha.irreducible (ha.rank.trans hn)
      simp only [r, dif_pos hn]
      have hcongr (χ ψ : Weil h →* ℂˣ) (hχ : IsSmooth χ) (hψ : IsSmooth ψ) (e : χ = ψ) :
          WD.lpOfChar χ hχ = WD.lpOfChar ψ hψ := by
        subst ψ
        rfl
      have hs := IsLocalArtin.smooth E Ω hα (x.isOpen_ker_centralCharacter v)
      have eq := he.trans (hcongr _ _ a.smooth_detChar hs ha.determinant)
      exact eq ▸ ha
    · have hs : IsOpen ((1 : Fvˣ →* ℂˣ).ker : Set Fvˣ) := by simp
      have hg : x.GoodCusp v :=
        Or.inr ⟨⟨p, inferInstance, i, hi⟩, x, 1, hs, hdx, (IrrGL.detTwist_one x hs).symm⟩
      have eq := twisted_tame_cuspidal_parameter_unique hα i hi (ha.twistedTame hα hx hdx)
        (hTwisted x hx hg hn)
      exact eq ▸ ha

end GlobalTheory.WeilDeligne

#print axioms GlobalTheory.WeilDeligne.exists_good_cuspidal_parameter_map
