import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.FieldTheory.SeparableClosure

/-! Standard étale presentations lift maps into a henselian local ring.
A separably closed residue field gives a section at each point
over the closed point. -/

noncomputable section

open IsLocalRing Polynomial

namespace GlobalTheory.EtC

theorem isUnit_of_isUnit_mk_of_le_jacobson {S : Type*} [CommRing S] {J : Ideal S}
    (hJ : J ≤ (⊥ : Ideal S).jacobson) {x : S} (hx : IsUnit (Ideal.Quotient.mk J x)) : IsUnit x :=
  have := isLocalHom_of_le_jacobson_bot J hJ
  IsUnit.of_map (Ideal.Quotient.mk J) x hx

theorem exists_algHom_lift_of_etale_of_isLocalRing {R A S : Type*} [CommRing R] [CommRing A]
    [CommRing S] [Algebra R A] [Algebra R S] [Algebra.Etale R A] [IsLocalRing S] (J : Ideal S)
    [HenselianRing S J] (φ : A →ₐ[R] S ⧸ J) :
    ∃ ψ : A →ₐ[R] S, ∀ a, Ideal.Quotient.mk J (ψ a) = φ a := by
  have hJ : J ≤ (⊥ : Ideal S).jacobson := HenselianRing.jac
  have hJtop : J ≠ ⊤ := by
    rintro rfl
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hJ
    exact (maximalIdeal.isMaximal S).ne_top (top_le_iff.1 hJ)
  have : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJtop
  have : IsLocalRing (S ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  let Q : Ideal A := (maximalIdeal (S ⧸ J)).comap φ
  obtain ⟨f, hfQ, ⟨⟨P⟩⟩⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  have hf : IsUnit (φ f) := by
    simpa [Q] using hfQ
  let φ' : Localization.Away f →ₐ[R] S ⧸ J := IsLocalization.Away.liftAlgHom f hf
  have hφ' : ∀ a, φ' (algebraMap _ _ a) = φ a := fun a ↦ by simp [φ']
  obtain ⟨x₀, hx₀⟩ := Ideal.Quotient.mk_surjective (φ' P.x)
  have hm : P.HasMap (Ideal.Quotient.mkₐ R J x₀) := by
    have := P.hasMap.map φ'
    rwa [← hx₀] at this
  obtain ⟨x, hx, hxx⟩ := HenselianRing.is_henselian (I := J) (P.f.map (algebraMap R S))
    (P.monic_f.map _) x₀ (by
      rw [eval_map_algebraMap, ← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R,
        ← aeval_algHom_apply]
      exact hm.1) (by
      rw [derivative_map, eval_map_algebraMap, ← Ideal.Quotient.mkₐ_eq_mk R,
        ← aeval_algHom_apply]
      exact hm.isUnit_derivative_f)
  have hxx' : Ideal.Quotient.mkₐ R J x = Ideal.Quotient.mkₐ R J x₀ := Ideal.Quotient.eq.2 hxx
  have hmx : P.HasMap x := by
    refine ⟨by simpa [eval_map_algebraMap] using hx.eq_zero, ?_⟩
    apply isUnit_of_isUnit_mk_of_le_jacobson hJ
    rw [← Ideal.Quotient.mkₐ_eq_mk R, ← aeval_algHom_apply, hxx']
    exact hm.2
  let ψ' : Localization.Away f →ₐ[R] S := (P.lift x hmx).comp P.equivRing.toAlgHom
  have hψ' : (Ideal.Quotient.mkₐ R J).comp ψ' = φ' := by
    apply P.hom_ext
    change Ideal.Quotient.mkₐ R J (P.lift x hmx (P.equivRing P.x)) = _
    rw [StandardEtalePresentation.equivRing_x, StandardEtalePair.lift_X, hxx']
    exact hx₀
  refine ⟨ψ'.comp (IsScalarTower.toAlgHom R A _), fun a ↦ ?_⟩
  rw [← hφ', ← hψ']
  rfl

theorem sections_of_henselian_sepClosed {R : Type} [CommRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
    (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime]
    (hq : q.comap (algebraMap R A) = maximalIdeal R) :
    ∃ s : A →ₐ[R] R, (maximalIdeal R).comap s.toRingHom = q := by
  let S := Localization.AtPrime q
  haveI : IsLocalHom (algebraMap R S) := ⟨fun r hr => by
    rw [IsScalarTower.algebraMap_apply R A S, IsLocalization.AtPrime.isUnit_to_map_iff S q] at hr
    exact (notMem_maximalIdeal).mp fun h => hr (by
      have : r ∈ q.comap (algebraMap R A) := hq ▸ h
      exact this)⟩
  haveI : Algebra.FormallyUnramified R S := Algebra.FormallyUnramified.comp R A S
  haveI : Algebra.EssFiniteType R S := Algebra.EssFiniteType.comp R A S
  have hsurj := IsSepClosed.algebraMap_surjective (ResidueField R) (ResidueField S)
  let e : ResidueField R ≃ₐ[ResidueField R] ResidueField S :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) ⟨fun a b h => (algebraMap (ResidueField R) (ResidueField S)).injective h, hsurj⟩
  let φ : A →ₐ[R] ResidueField R := ((e.symm.restrictScalars R).toAlgHom).comp
    ((IsScalarTower.toAlgHom R S (ResidueField S)).comp (IsScalarTower.toAlgHom R A S))
  obtain ⟨s, hs⟩ := exists_algHom_lift_of_etale_of_isLocalRing (maximalIdeal R) φ
  refine ⟨s, ?_⟩
  ext x
  have hx : residue R (s x) = φ x := hs x
  rw [Ideal.mem_comap, ← residue_eq_zero_iff]
  change residue R (s x) = 0 ↔ x ∈ q
  rw [hx]
  simp only [φ, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
    IsScalarTower.coe_toAlgHom', ResidueField.algebraMap_eq]
  change e.symm (residue S (algebraMap A S x)) = 0 ↔ x ∈ q
  rw [map_eq_zero_iff _ e.symm.injective, residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff S q]

end GlobalTheory.EtC

#print axioms GlobalTheory.EtC.sections_of_henselian_sepClosed
