import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.PointedEtaleHenselian
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Localization.FractionRing

/-! At a prime, the pointed étale colimit has separably closed
residue field. Fractions specialize after inverting denominators,
and separable algebraic elements specialize at simple-root stages. -/

noncomputable section

open CategoryTheory Limits Polynomial

namespace GlobalTheory.EtC.PointedEtaleAlgebra

attribute [local instance] IsFiltered.isConnected

variable {A : Type} [CommRing A] (p : Ideal A) [p.IsPrime]

private abbrev K := FractionRing (A ⧸ p)
private abbrev k := SeparableClosure (K p)

private def quotientToFraction : A →+* K p :=
  (algebraMap (A ⧸ p) (K p)).comp (Ideal.Quotient.mk p)

private def basePoint : A →+* k p :=
  (algebraMap (K p) (k p)).comp (quotientToFraction p)

local instance baseAlgebra : Algebra A (k p) := (basePoint p).toAlgebra

private theorem fraction_mem_specialize_range (x : K p) :
    algebraMap (K p) (k p) x ∈ Set.range (specialize A (k p)) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A ⧸ p) x
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
  let O := Colim A (k p)
  let ρ := specialize A (k p)
  have hρ (a : A) : ρ (algebraMap A O a) =
      algebraMap (K p) (k p) (algebraMap (A ⧸ p) (K p) (Ideal.Quotient.mk p a)) :=
    ρ.commutes a
  have hn : ρ (algebraMap A O b₀) ≠ 0 := by
    rw [hρ]
    apply (map_ne_zero (algebraMap (K p) (k p))).2
    exact (map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ p) (K p))).not.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  obtain ⟨u, hu⟩ := isUnit_of_specialize_ne_zero (algebraMap A O b₀) hn
  refine ⟨algebraMap A O a₀ * (↑u⁻¹ : O), ?_⟩
  change ρ _ = _
  rw [map_mul, hρ, map_div₀, div_eq_mul_inv]
  congr 1
  have hU := congrArg ρ hu
  change (Units.map ρ.toRingHom.toMonoidHom u : k p) = ρ (algebraMap A O b₀) at hU
  rw [← hρ, ← hU]
  exact Units.val_inv_eq_inv_val (Units.map ρ.toRingHom.toMonoidHom u)

private theorem specialize_surjective : Function.Surjective (specialize A (k p)) := by
  intro b
  let f := minpoly (K p) b
  let φ := algebraMap (K p) (k p)
  let ρ := specialize A (k p)
  have hF : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral b)
  have hR : f.eval₂ φ b = 0 := minpoly.aeval (K p) b
  have hd : f.derivative.eval₂ φ b ≠ 0 :=
    (Algebra.IsSeparable.isSeparable (K p) b).eval₂_derivative_ne_zero φ hR
  have hc (n : ℕ) : (f.map φ).coeff n ∈ Set.range ρ.toRingHom := by
    rw [coeff_map]
    exact fraction_mem_specialize_range p (f.coeff n)
  obtain ⟨g, hg, _, hgm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f.map φ)).mpr hc) (hF.map φ)
  have hh : g.eval₂ ρ.toRingHom b = 0 := by
    rw [← Polynomial.eval_map, hg, Polynomial.eval_map]
    exact hR
  have hj : g.derivative.eval₂ ρ.toRingHom b ≠ 0 := by
    rw [← Polynomial.eval_map, ← derivative_map, hg, derivative_map, Polynomial.eval_map]
    exact hd
  obtain ⟨a, _, ha⟩ := exists_simple_root g hgm b hh hj
  exact ⟨a, ha⟩

theorem exists_strictHenselEtaleDiagramAtPrime :
    ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J)
      (D : J ⥤ Under (CommRingCat.of A)) (c : Cocone D),
      Nonempty (IsColimit c) ∧ (∀ j, (D.obj j).hom.hom.Etale) ∧
      ∃ _ : HenselianLocalRing c.pt.right, IsSepClosed (IsLocalRing.ResidueField c.pt.right) ∧
        (IsLocalRing.maximalIdeal c.pt.right).comap c.pt.hom.hom = p := by
  let Ω := k p
  let O := Colim A Ω
  let D := diagram A Ω
  let c := colimit.cocone D
  let ρ := specialize A Ω
  refine ⟨PointedEtaleAlgebra A Ω, inferInstance, inferInstance, D, c,
    ⟨colimit.isColimit D⟩, ?_, inferInstanceAs (HenselianLocalRing O), ?_, ?_⟩
  · intro j
    exact RingHom.etale_algebraMap.mpr j.etale
  · change IsSepClosed (IsLocalRing.ResidueField O)
    let e : IsLocalRing.ResidueField O ≃+* Ω :=
      (Ideal.quotEquivOfEq (maximalIdeal_colim (A := A) (k := Ω))).trans
        (RingHom.quotientKerEquivOfSurjective (specialize_surjective p))
    refine ⟨fun f hf => ?_⟩
    have hs := (IsSepClosed.splits_codomain (f := e.toRingHom) f hf).map e.symm.toRingHom
    simpa [Polynomial.map_map] using hs
  · change (IsLocalRing.maximalIdeal O).comap (algebraMap A O) = p
    ext a
    rw [maximalIdeal_colim, Ideal.mem_comap, RingHom.mem_ker]
    change ρ (algebraMap A O a) = 0 ↔ a ∈ p
    rw [ρ.commutes]
    change algebraMap (K p) Ω (algebraMap (A ⧸ p) (K p) (Ideal.Quotient.mk p a)) = 0 ↔ a ∈ p
    rw [map_eq_zero_iff _ (algebraMap (K p) Ω).injective,
      map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ p) (K p)),
      Ideal.Quotient.eq_zero_iff_mem]

end GlobalTheory.EtC.PointedEtaleAlgebra

#print axioms GlobalTheory.EtC.PointedEtaleAlgebra.exists_strictHenselEtaleDiagramAtPrime
