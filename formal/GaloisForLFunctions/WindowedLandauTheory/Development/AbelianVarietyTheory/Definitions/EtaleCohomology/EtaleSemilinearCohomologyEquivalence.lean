import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleCohomologyChangeOfCoefficients

/-! An isomorphism on the additive groups of sections induces an isomorphism
on cohomology, even when the two complexes use different scalar rings. -/

noncomputable section

open CategoryTheory AlgebraicGeometry CochainComplex.HomComplex

namespace GlobalTheory.EtC.SemiMap

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {I : Cx R} {J : Cx S} {K : Cx T}

def id (I : Cx R) : SemiMap I I where
  app _ _ := AddMonoidHom.id _
  nat _ _ _ := rfl
  comm _ _ _ _ := rfl

def comp (σ : SemiMap J K) (ρ : SemiMap I J) : SemiMap I K where
  app U s := (σ.app U s).comp (ρ.app U s)
  nat g s a := by
    change Sec.res g (σ.app _ s (ρ.app _ s a)) = σ.app _ s (ρ.app _ s (Sec.res g a))
    rw [σ.nat, ρ.nat]
  comm U s t a := by
    change Sec.map (K.d s t) (σ.app U s (ρ.app U s a)) =
      σ.app U t (ρ.app U t (Sec.map (I.d s t) a))
    rw [σ.comm, ρ.comm]

theorem op_id (E : Spc) (n : ℤ) (x : CohomologyClass ((chains R).obj E) I n) :
    (id I).op.app E n x = x := by
  obtain ⟨a, rfl⟩ := x.mk_surjective
  rw [op_mk, imgc_eq (id I) a a]
  intro _ _ _ _ _
  rfl

theorem op_comp (σ : SemiMap J K) (ρ : SemiMap I J) (E : Spc) (n : ℤ)
    (x : CohomologyClass ((chains R).obj E) I n) :
    (σ.comp ρ).op.app E n x = σ.op.app E n (ρ.op.app E n x) := by
  obtain ⟨a, rfl⟩ := x.mk_surjective
  rw [op_mk, op_mk, op_mk, imgc_eq (σ.comp ρ) a (σ.imgc (ρ.imgc a))]
  intro p s h U x
  rw [σ.imgc_spec _ p s h U x, ρ.imgc_spec _ p s h U x]
  rfl

private theorem ext_app {ρ σ : SemiMap I J} (h : ρ.app = σ.app) : ρ = σ := by
  cases ρ
  cases σ
  cases h
  rfl

theorem op_bijective_of_app_bijective (ρ : SemiMap I J)
    (hρ : ∀ U s, Function.Bijective (ρ.app U s)) (E : Spc) (n : ℤ) :
    Function.Bijective (ρ.op.app E n) := by
  let e (U : Scheme.{0}) (s : ℤ) := AddEquiv.ofBijective (ρ.app U s) (hρ U s)
  let σ : SemiMap J I :=
    { app := fun U s => (e U s).symm.toAddMonoidHom
      nat := fun g s a => by
        apply (e _ s).injective
        change ρ.app _ s (Sec.res g ((e _ s).symm a)) =
          (e _ s) ((e _ s).symm (Sec.res g a))
        rw [← ρ.nat, show ρ.app _ s ((e _ s).symm a) = a from (e _ s).apply_symm_apply a,
          AddEquiv.apply_symm_apply]
      comm := fun U s t a => by
        apply (e U t).injective
        change ρ.app U t (Sec.map (I.d s t) ((e U s).symm a)) =
          (e U t) ((e U t).symm (Sec.map (J.d s t) a))
        rw [← ρ.comm, show ρ.app U s ((e U s).symm a) = a from (e U s).apply_symm_apply a,
          AddEquiv.apply_symm_apply] }
  have h₁ : σ.comp ρ = id I := by
    apply ext_app
    funext U s
    exact AddMonoidHom.ext fun a => (e U s).symm_apply_apply a
  have h₂ : ρ.comp σ = id J := by
    apply ext_app
    funext U s
    exact AddMonoidHom.ext fun a => (e U s).apply_symm_apply a
  have hleft : Function.LeftInverse (σ.op.app E n) (ρ.op.app E n) :=
    fun x => by rw [← op_comp, h₁, op_id]
  have hright : Function.RightInverse (σ.op.app E n) (ρ.op.app E n) :=
    fun x => by rw [← op_comp, h₂, op_id]
  exact ⟨hleft.injective, hright.surjective⟩

end GlobalTheory.EtC.SemiMap

#print axioms GlobalTheory.EtC.SemiMap.op_bijective_of_app_bijective
