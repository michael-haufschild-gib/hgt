import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousConnectingRestrictionInflation
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.DiscreteCoinductionAcyclicity
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.FilteredHomology
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.ContinuousCochainElements

/-! Inner conjugation acts trivially on continuous cohomology.
The result follows from invariant vectors in degree zero and coinduced dimension shifting. -/

namespace GroundTheory.ProfCoh

open CategoryTheory

universe u

variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

def innerConjHom (g : Γ) : Γ →* Γ where
  toFun γ := g⁻¹ * γ * g
  map_one' := by group
  map_mul' a b := by group

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
@[simp]
theorem innerConjHom_apply (g γ : Γ) : innerConjHom g γ = g⁻¹ * γ * g :=
  rfl

theorem continuous_innerConjHom (g : Γ) : Continuous (innerConjHom g) :=
  (continuous_const.mul continuous_id).mul continuous_const

noncomputable def innerConjMor (A : Rep.{u} k Γ) (g : Γ) : Rep.res (innerConjHom g) A ⟶ A :=
  Rep.ofHom ⟨A.ρ g, fun γ => by
    ext a
    simp only [LinearMap.comp_apply, MonoidHom.coe_comp, Function.comp_apply,
      innerConjHom_apply]
    change A.ρ g (A.ρ (g⁻¹ * γ * g) a) = A.ρ γ (A.ρ g a)
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group⟩

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
@[simp]
theorem innerConjMor_hom_apply (A : Rep.{u} k Γ) (g : Γ) (a : A) :
    (innerConjMor A g).hom a = A.ρ g a :=
  rfl

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in

@[reassoc]
theorem innerConjMor_naturality {A B : Rep.{u} k Γ} (f : A ⟶ B) (g : Γ) :
    (Rep.resFunctor (innerConjHom g)).map f ≫ innerConjMor B g = innerConjMor A g ≫ f := by
  ext a
  exact (Rep.hom_comm_apply f g a).symm

noncomputable def cohomologyInnerConj (A : Rep.{u} k Γ) [IsDiscreteRep A] (n : ℕ) (g : Γ) :
    cohomology A n ⟶ cohomology A n :=
  cohomologyMapAlong (innerConjHom g) (continuous_innerConjHom g) (innerConjMor A g) n

noncomputable def innerConjShortComplexMor (S : ShortComplex (Rep.{u} k Γ)) (g : Γ) :
    S.map (Rep.resFunctor (innerConjHom g)) ⟶ S where
  τ₁ := innerConjMor S.X₁ g
  τ₂ := innerConjMor S.X₂ g
  τ₃ := innerConjMor S.X₃ g
  comm₁₂ := (innerConjMor_naturality S.f g).symm
  comm₂₃ := (innerConjMor_naturality S.g g).symm

@[reassoc]
theorem δ_comp_cohomologyInnerConj {S : ShortComplex (Rep.{u} k Γ)} [IsDiscreteRep S.X₁]
    [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃] (hS : S.ShortExact) (i j : ℕ) (hij : i + 1 = j)
    (g : Γ) :
    δ hS i j hij ≫ cohomologyInnerConj S.X₁ j g = cohomologyInnerConj S.X₃ i g ≫ δ hS i j hij :=
  δ_comp_cohomologyMapAlong (innerConjHom g) (continuous_innerConjHom g)
    (innerConjShortComplexMor S g) hS hS i j hij

variable (A : Rep.{u} k Γ) [IsDiscreteRep A] in
theorem cochainsComplex_d_zero_apply (a : locallyConstantCochains A 0) (g : Fin 1 → Γ) :
    (((cochainsComplex A).d 0 1).hom a).1 g =
      A.ρ (g 0) (a.1 Fin.elim0) - a.1 Fin.elim0 := by
  rw [cochainsComplex_d_zero_one]
  change (inhomogeneousCochains.d A 0).hom a.1 g = _
  rw [inhomogeneousCochains.d_hom_apply]
  rw [Fin.sum_univ_one, Subsingleton.elim (fun i : Fin 0 => g i.succ) Fin.elim0,
    Subsingleton.elim (Fin.contractNth 0 (fun x1 x2 => x1 * x2) g) Fin.elim0]
  simp [sub_eq_add_neg]

theorem cohomologyInnerConj_zero (A : Rep.{u} k Γ) [IsDiscreteRep A] (g : Γ) :
    cohomologyInnerConj A 0 g = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective A 0 x
  change (cohomologyInnerConj A 0 g).hom ((cohomologyπ A 0).hom z) = (cohomologyπ A 0).hom z
  rw [cohomologyInnerConj, cohomologyπ_cohomologyMapAlong_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective ((cochainsComplex A).iCycles 0)).1 inferInstance
  rw [iCycles_cyclesMap_apply]
  set c := ((cochainsComplex A).iCycles 0).hom z
  have hd : ((cochainsComplex A).d 0 1).hom c = 0 := iCycles_d_apply _ 0 1 z
  have hfix : A.ρ g (c.1 Fin.elim0) = c.1 Fin.elim0 := by
    have h1 := congrArg (fun c' : locallyConstantCochains A 1 => c'.1 fun _ => g) hd
    have h2 := cochainsComplex_d_zero_apply A c (fun _ => g)
    have h3 := h2.symm.trans h1
    exact sub_eq_zero.1 h3
  apply Subtype.ext
  funext x
  change A.ρ g (c.1 (⇑(innerConjHom g) ∘ x)) = c.1 x
  rw [Subsingleton.elim (⇑(innerConjHom g) ∘ x) Fin.elim0, Subsingleton.elim x Fin.elim0, hfix]

variable [CompactSpace Γ]

theorem cohomologyInnerConj_eq_id (n : ℕ) :
    ∀ (A : Rep.{u} k Γ) [IsDiscreteRep A] (g : Γ), cohomologyInnerConj A n g = 𝟙 _ := by
  induction n with
  | zero => intro A _ g; exact cohomologyInnerConj_zero A g
  | succ n ih =>
    intro A _ g
    have h := δ_comp_cohomologyInnerConj (coindShortComplex_shortExact A) n (n + 1) rfl g
    have h3 : cohomologyInnerConj (coindShortComplex A).X₃ n g = 𝟙 _ := ih _ g
    rw [h3, Category.id_comp] at h
    let hS := coindShortComplex_shortExact A
    have hzero := isZero_cohomology_discreteCoind k Γ A n
    letI : Epi (δ hS n (n + 1) rfl) :=
      (cohomology_exact₁ hS n (n + 1) rfl).epi_f (hzero.eq_of_tgt _ _)
    exact (cancel_epi (δ hS n (n + 1) rfl)).1 (h.trans (Category.comp_id _).symm)

theorem cohomologyInnerConj_apply (A : Rep.{u} k Γ) [IsDiscreteRep A] (n : ℕ) (g : Γ)
    (x : cohomology A n) : (cohomologyInnerConj A n g).hom x = x := by
  rw [cohomologyInnerConj_eq_id]
  rfl

end GroundTheory.ProfCoh

#print axioms GroundTheory.ProfCoh.cohomologyInnerConj_eq_id
