import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.Topology.LocallyConstant.Basic

/-! Hilbert 90 for the locally constant cochains of a possibly infinite Galois extension. -/

noncomputable section

open IntermediateField InfiniteGalois Filter groupCohomology
open scoped Topology

namespace GroundTheory.ProfCoh

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- A locally constant multiplicative cocycle descends to a finite Galois layer,
where the finite form of Hilbert 90 supplies a coboundary. -/
theorem isMulCoboundary_of_locallyConstant {c : Gal(Ω/K) → Ωˣ}
    (hc : IsLocallyConstant c) (h : IsMulCocycle₁ c) : IsMulCoboundary₁ c := by
  have h1 : c 1 = 1 := map_one_of_isMulCocycle₁ h
  have ho : {g | c g = 1} ∈ 𝓝 (1 : Gal(Ω/K)) := by
    change ∀ᶠ g in 𝓝 (1 : Gal(Ω/K)), c g = 1
    simpa only [h1] using (IsLocallyConstant.iff_eventually_eq _).1 hc 1
  obtain ⟨L, hL⟩ := (krullTopology_mem_nhds_one_iff_of_isGalois _).mp ho
  let E := L.toIntermediateField
  let R := AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) E
  have hR : Function.Surjective R := AlgEquiv.restrictNormalHom_surjective Ω
  have hr (g : Gal(Ω/K)) (hg : R g = 1) : c g = 1 := by
    apply hL
    change g ∈ E.fixingSubgroup
    rw [← E.restrictNormalHom_ker]
    exact hg
  have hfact (g g' : Gal(Ω/K)) (he : R g = R g') : c g = c g' := by
    have hg : R (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
    have eq := h g (g⁻¹ * g')
    rwa [mul_inv_cancel_left, hr _ hg, smul_one, one_mul, eq_comm] at eq
  have hmem (g : Gal(Ω/K)) : (c g : Ω) ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
    intro δ hδ
    have hRδ : R δ = 1 := by
      rw [← E.restrictNormalHom_ker] at hδ
      exact hδ
    have he := h δ g
    rw [hr δ hRδ, mul_one] at he
    have hδg : c (δ * g) = c g := hfact _ _ (by rw [map_mul, hRδ, one_mul])
    rw [hδg] at he
    exact congrArg Units.val he.symm
  obtain ⟨s, hs⟩ := hR.hasRightInverse
  let d : Gal(E/K) → Eˣ := fun g =>
    Units.mk0 ⟨(c (s g) : Ω), hmem (s g)⟩
      (fun he => (c (s g)).ne_zero (congrArg Subtype.val he))
  let J : Eˣ →* Ωˣ := Units.map E.val.toMonoidHom
  have hd (g : Gal(Ω/K)) : J (d (R g)) = c g := by
    apply Units.ext
    change (c (s (R g)) : Ω) = (c g : Ω)
    exact congrArg Units.val (hfact _ _ (hs (R g)))
  have hact (g : Gal(Ω/K)) (b : Eˣ) : J ((R g) • b) = g • J b :=
    Units.ext (AlgEquiv.restrictNormalHom_apply E g (b : E))
  have hdc : IsMulCocycle₁ d := by
    intro a b
    obtain ⟨g, rfl⟩ := hR a
    obtain ⟨g', rfl⟩ := hR b
    apply Units.map_injective E.val.injective
    change J (d (R g * R g')) = J ((R g) • d (R g') * d (R g))
    rw [← map_mul R, hd, map_mul, hact, hd, hd, h]
  obtain ⟨b, hb⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units d hdc
  refine ⟨J b, fun g => ?_⟩
  rw [← hact, ← map_div, hb, hd]

end GroundTheory.ProfCoh

end

#print axioms GroundTheory.ProfCoh.isMulCoboundary_of_locallyConstant
