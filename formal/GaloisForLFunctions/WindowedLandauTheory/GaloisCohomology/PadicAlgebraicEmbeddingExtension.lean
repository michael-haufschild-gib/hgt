import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.AbsoluteValuationPadicEmbedding
import Mathlib.Topology.Algebra.UniformRing

/-! Two embeddings inducing the same valuation are related by a p-adic algebraic automorphism. -/

noncomputable section

open NumberField IsDedekindDomain ReciprocityTheory.Gal
open WindowedLandauTheory.ConjugateSelfDual

namespace GlobalTheory.PlaceBridge

variable {l : ℕ} [Fact l.Prime]

theorem norm_eq_of_le_one_iff {Ω : Type} [Field Ω] (j j' : Ω →+* PadicAlgCl l)
    (h : ∀ x, ‖j x‖ ≤ 1 ↔ ‖j' x‖ ≤ 1) (x : Ω) : ‖j' x‖ = ‖j x‖ := by
  let v : AbsoluteValue Ω ℝ := (NormedField.toAbsoluteValue (PadicAlgCl l)).comp j.injective
  let v' : AbsoluteValue Ω ℝ := (NormedField.toAbsoluteValue (PadicAlgCl l)).comp j'.injective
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
  have h0 : 0 < ‖(l : PadicAlgCl l)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have h1 := congrFun hcv (l : Ω)
  simp only [hv, hv', map_natCast] at h1
  have hc1 : c = 1 := by
    have := (Real.rpow_right_inj h0 norm_l_lt_one.ne).1 (h1.trans (Real.rpow_one _).symm)
    exact this
  have h2 := congrFun hcv x
  simp only [hv, hv', hc1, Real.rpow_one] at h2
  exact h2.symm

theorem exists_algEquiv {Ω : Type} [Field Ω] (j j' : Ω →+* PadicAlgCl l) (hd : DenseRange j)
    (h : ∀ x, ‖j' x‖ = ‖j x‖) :
    ∃ τ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l, ∀ x, τ (j x) = j' x := by
  have : CharZero Ω := (RingHom.charZero_iff j.injective).2 inferInstance
  let : NormedField Ω := NormedField.induced Ω (PadicAlgCl l) j j.injective
  have hj : Isometry j := AddMonoidHomClass.isometry_of_norm j fun _ => rfl
  let f : Ω →+* ℂ_[l] := (algebraMap (PadicAlgCl l) ℂ_[l]).comp j'
  have hf : Isometry f := AddMonoidHomClass.isometry_of_norm f fun x => by
    change ‖((j' x : PadicAlgCl l) : ℂ_[l])‖ = ‖j x‖
    rw [PadicComplex.norm_extends, h]
  let t : PadicAlgCl l →+* ℂ_[l] :=
    IsDenseInducing.extendRingHom hj.isUniformInducing hd hf.uniformContinuous
  have ht : ∀ x, t (j x) = f x := fun x =>
    uniformly_extend_of_ind hj.isUniformInducing hd hf.uniformContinuous x
  have htc : Continuous t :=
    (uniformContinuous_uniformly_extend hj.isUniformInducing hd hf.uniformContinuous).continuous
  have hq : ∀ x : ℚ_[l], t (algebraMap ℚ_[l] (PadicAlgCl l) x) = algebraMap ℚ_[l] ℂ_[l] x := by
    have := (Padic.denseRange_ratCast l).equalizer
      (htc.comp (continuous_algebraMap ℚ_[l] (PadicAlgCl l))) (continuous_algebraMap ℚ_[l] ℂ_[l])
      (by funext q; simp)
    exact congrFun this
  let ta : PadicAlgCl l →ₐ[ℚ_[l]] ℂ_[l] := ⟨t, hq⟩
  refine ⟨ta.restrictNormal' (PadicAlgCl l), fun x => ?_⟩
  apply (algebraMap (PadicAlgCl l) ℂ_[l]).injective
  exact (ta.restrictNormal_commutes (PadicAlgCl l) (j x)).trans (ht x)

theorem norm_algEquiv (τ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) (x : PadicAlgCl l) : ‖τ x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv τ x).symm

theorem algEquiv_ext {Ω : Type} [Field Ω] {j : Ω →+* PadicAlgCl l} (hd : DenseRange j)
    {τ τ' : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l} (h : ∀ x, τ (j x) = τ' (j x)) : τ = τ' := by
  have hc : ∀ σ : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l, Continuous σ := fun σ =>
    (AddMonoidHomClass.isometry_of_norm σ (norm_algEquiv σ)).continuous
  exact AlgEquiv.ext (congrFun (hd.equalizer (hc τ) (hc τ') (funext h)))

end GlobalTheory.PlaceBridge

#print axioms GlobalTheory.PlaceBridge.exists_algEquiv
