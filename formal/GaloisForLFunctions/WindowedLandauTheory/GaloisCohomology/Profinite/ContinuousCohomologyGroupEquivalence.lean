import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousGroupCohomologyMaps

/-! A bicontinuous group equivalence and a compatible coefficient equivalence induce cohomology isomorphisms. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]

section Congr

variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]

theorem cochainsMapAlong_congr {φ ψ : H →* G} (hφ : Continuous φ) (hψ : Continuous ψ)
    (f : Rep.res φ A ⟶ B) (g : Rep.res ψ A ⟶ B) (h : φ = ψ) (hfg : ∀ a : A, f.hom a = g.hom a) :
    cochainsMapAlong φ hφ f = cochainsMapAlong ψ hψ g := by
  subst h
  have : f = g := by
    ext a
    exact hfg a
  subst this
  rfl

theorem cohomologyMapAlong_congr {φ ψ : H →* G} (hφ : Continuous φ) (hψ : Continuous ψ)
    (f : Rep.res φ A ⟶ B) (g : Rep.res ψ A ⟶ B) (h : φ = ψ) (hfg : ∀ a : A, f.hom a = g.hom a)
    (n : ℕ) : cohomologyMapAlong φ hφ f n = cohomologyMapAlong ψ hψ g n := by
  rw [cohomologyMapAlong, cohomologyMapAlong, cochainsMapAlong_congr hφ hψ f g h hfg]

omit [IsTopologicalGroup H] in

theorem cohomologyMapAlong_eq_id {φ : G →* G} (hφ : Continuous φ) (f : Rep.res φ A ⟶ A)
    (h : φ = MonoidHom.id G) (hf : ∀ a : A, f.hom a = a) (n : ℕ) :
    cohomologyMapAlong φ hφ f n = 𝟙 _ := by
  subst h
  have : f = 𝟙 A := by
    ext a
    exact hf a
  subst this
  exact cohomologyMapAlong_id n

end Congr

section Iso

variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]

noncomputable def resInvHom (e : H ≃* G) (f : Rep.res e.toMonoidHom A ⟶ B)
    (hf : Function.Bijective f.hom) : Rep.res e.symm.toMonoidHom B ⟶ A :=
  Rep.ofHom
    { toLinearMap := (LinearEquiv.ofBijective f.hom.toLinearMap hf).symm.toLinearMap
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro b
        set L := LinearEquiv.ofBijective f.hom.toLinearMap hf
        apply L.injective
        have h2 : f.hom (A.ρ (e (e.symm g)) (L.symm b)) = B.ρ (e.symm g) (f.hom (L.symm b)) :=
          LinearMap.congr_fun (f.hom.isIntertwining' (e.symm g)) (L.symm b)
        rw [MulEquiv.apply_symm_apply] at h2
        have h3 : f.hom (L.symm b) = b := L.apply_symm_apply b
        rw [h3] at h2
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply]
        exact h2.symm }

omit [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [IsDiscreteRep A] [IsDiscreteRep B] in
theorem resInvHom_hom_apply (e : H ≃* G) (f : Rep.res e.toMonoidHom A ⟶ B)
    (hf : Function.Bijective f.hom) (b : B) :
    f.hom ((resInvHom e f hf).hom b) = b :=
  (LinearEquiv.ofBijective f.hom.toLinearMap hf).apply_symm_apply b

omit [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [IsDiscreteRep A] [IsDiscreteRep B] in
theorem resInvHom_hom_apply' (e : H ≃* G) (f : Rep.res e.toMonoidHom A ⟶ B)
    (hf : Function.Bijective f.hom) (a : A) :
    (resInvHom e f hf).hom (f.hom a) = a :=
  (LinearEquiv.ofBijective f.hom.toLinearMap hf).symm_apply_apply a

theorem isIso_cohomologyMapAlong_of_mulEquiv (e : H ≃* G) (he : Continuous e.toMonoidHom)
    (he' : Continuous e.symm.toMonoidHom) (f : Rep.res e.toMonoidHom A ⟶ B) (hf : Function.Bijective f.hom)
    (n : ℕ) : IsIso (cohomologyMapAlong e.toMonoidHom he f n) := by
  refine ⟨cohomologyMapAlong e.symm.toMonoidHom he' (resInvHom e f hf) n, ?_, ?_⟩
  · rw [← cohomologyMapAlong_comp]
    exact cohomologyMapAlong_eq_id _ _ (by ext; simp) (fun a => resInvHom_hom_apply' e f hf a) n
  · rw [← cohomologyMapAlong_comp]
    exact cohomologyMapAlong_eq_id _ _ (by ext; simp) (fun b => resInvHom_hom_apply e f hf b) n

end Iso

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.isIso_cohomologyMapAlong_of_mulEquiv
