import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorExchange

/-!
# When two smallest detectors have the same operators

Forget the labels, parameter and readout. Compare only the algebra
of operators on states, up to a common change of basis. For detectors
of full minimum dimension this is equivalent to isomorphism of
the abstract laws. The conjugacy for a given isomorphism is obtained
by transporting the scalar records contravariantly.
-/

namespace HTGeometry.ConstraintRelativity.Detector
open Module RelativeDuality Continuation
noncomputable section
variable {k R S M P : Type*} [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
  [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P]
variable {τ : R →ₐ[k] End k M} {σ : S →ₐ[k] End k P} {z : Dual k M} {w : Dual k P}

def Conjugate (τ : R →ₐ[k] End k M) (σ : S →ₐ[k] End k P) : Prop :=
  ∃ e : M ≃ₗ[k] P, τ.range.map (LinearEquiv.conjAlgEquiv k e).toAlgHom = σ.range

theorem Conjugate.iso (h : Conjugate τ σ)
    (hi : Function.Injective τ) (hj : Function.Injective σ) :
    Nonempty (R ≃ₐ[k] S) := by
  obtain ⟨e,he⟩ := h
  exact ⟨(((AlgEquiv.ofInjective τ hi).trans
    ((LinearEquiv.conjAlgEquiv k e).subalgebraMap τ.range)).trans
      (Subalgebra.equivOfEq _ _ he)).trans (AlgEquiv.ofInjective σ hj).symm⟩

theorem intertwines (φ : R ≃ₐ[k] S) (e : M ≃ₗ[k] P)
    (h : ∀ a u, e (τ a u) = σ (φ a) (e u)) : Conjugate τ σ := by
  have he (a : R) : (LinearEquiv.conjAlgEquiv k e).toAlgHom (τ a) = σ (φ a) := by
    ext y
    change (LinearEquiv.conjAlgEquiv k e (τ a)) y = _
    rw [LinearEquiv.conjAlgEquiv_apply,LinearMap.comp_apply,LinearMap.comp_apply]
    exact (h a (e.symm y)).trans (congrArg (σ (φ a)) (e.apply_symm_apply y))
  refine ⟨e,?_⟩
  ext L
  rw [Subalgebra.mem_map,AlgHom.mem_range]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨φ a,(he a).symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨_,⟨φ.symm b,rfl⟩,(he (φ.symm b)).trans (congrArg σ (φ.apply_symm_apply b))⟩

variable [FiniteDimensional k R] [FiniteDimensional k S]
  [FiniteDimensional k M] [FiniteDimensional k P]

def dual_record (hi : Function.Injective (record τ z)) (hm : finrank k M = finrank k R) :
    M ≃ₗ[k] Dual k R :=
  LinearEquiv.ofBijective _ ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hm.trans (Subspace.dual_finrank_eq (K := k) (V := R)).symm)).mp hi⟩

theorem operator_class (hi : Function.Injective (record τ z))
    (hj : Function.Injective (record σ w)) (hm : finrank k M = finrank k R)
    (hn : finrank k P = finrank k S) :
    Conjugate τ σ ↔ Nonempty (R ≃ₐ[k] S) := by
  refine ⟨fun h => h.iso (faithful hi hm.symm) (faithful hj hn.symm),?_⟩
  rintro ⟨φ⟩
  let e := (dual_record hi hm).trans
    (φ.symm.toLinearEquiv.dualMap.trans (dual_record hj hn).symm)
  have row (a : M) (b : S) : record σ w (e a) b = record τ z a (φ.symm b) := by
    change dual_record hj hn (e a) b = _
    unfold e
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply,LinearEquiv.dualMap_apply]
    rfl
  apply intertwines φ e
  intro a x
  apply hj
  ext b
  rw [row,translate,translate,row,map_mul φ.symm,AlgEquiv.symm_apply_apply]

variable {B C : Type*} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    {A : Subalgebra k B} {L : Subalgebra k C} [FiniteDimensional k A] [FiniteDimensional k L]
    {ρ : A →ₐ[k] End k M} {π : L →ₐ[k] End k P}
    {q : B →ₗ[k] M} {r : C →ₗ[k] P} {δ : B} {γ : C}

theorem detector_class (ha : FullCost A δ) (hl : FullCost L γ)
    (hq : Detects ρ q δ) (hr : Detects π r γ)
    (hm : finrank k M = finrank k A) (hn : finrank k P = finrank k L) :
    Conjugate ρ π ↔ Nonempty (A ≃ₐ[k] L) := by
  obtain ⟨z,hz⟩ := output hq
  obtain ⟨w,hw⟩ := output hr
  exact operator_class (separates hq hz ha hm.le) (separates hr hw hl hn.le) hm hn

/-- The operator data agree on some minimum quotients of full cost.
The represented algebras need not have the same ambient space. -/
def Same (A : Subalgebra k B) (δ : B) (L : Subalgebra k C) (γ : C) : Prop :=
  ∃ (I : Submodule k B) (J : Submodule k C) (ρ : A →ₐ[k] End k (B ⧸ I))
    (π : L →ₐ[k] End k (C ⧸ J)),
    FiniteDimensional k (B ⧸ I) ∧ FiniteDimensional k (C ⧸ J) ∧
    finrank k (B ⧸ I) = finrank k A ∧ finrank k (C ⧸ J) = finrank k L ∧
    Detects ρ I.mkQ δ ∧ Detects π J.mkQ γ ∧ Conjugate ρ π

theorem same_iff (ha : FullCost A δ) (hl : FullCost L γ) :
    Same A δ L γ ↔ Nonempty (A ≃ₐ[k] L) := by
  constructor
  · rintro ⟨I,J,ρ,π,hi,hj,hm,hn,hq,hr,he⟩
    exact (detector_class ha hl hq hr hm hn).mp he
  · intro he
    obtain ⟨I,ρ,_,hi,hm,hq,_⟩ := exists_minimum ha
    obtain ⟨J,π,_,hj,hn,hr,_⟩ := exists_minimum hl
    exact ⟨I,J,ρ,π,hi,hj,hm,hn,hq,hr,(detector_class ha hl hq hr hm hn).mpr he⟩

end
end HTGeometry.ConstraintRelativity.Detector
