import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtalePrimitiveRootPowers
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleLocallyAffineCover
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Primitive roots become powers of each other on an open cover.
Adjoining a cyclotomic root over an affine scheme is étale and surjective
when the order of the root is invertible. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial

namespace GlobalTheory.EtC.PrimLoc

private theorem appTop_comp {V W U : Scheme.{0}} (g : V ⟶ U) (k : W ⟶ V) (a : Γ(U, ⊤)) :
    (k ≫ g).appTop.hom a = k.appTop.hom (g.appTop.hom a) := by
  rw [Scheme.Hom.comp_appTop]; rfl

private theorem isUnit_prod' {R : Type*} [CommRing R] (S : Finset ℕ) (f : ℕ → R) (h : ∀ a ∈ S, IsUnit (f a)) :
    IsUnit (∏ a ∈ S, f a) := by
  exact IsUnit.prod_iff.mpr h

private theorem loc_of_prod_eq_zero {U : Scheme.{0}} (y : Γ(U, ⊤)) (z : ℕ → Γ(U, ⊤)) (S : Finset ℕ)
    (hprod : ∏ a ∈ S, (y - z a) = 0) (hu : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsUnit (z a - z b)) :
    Loc U fun _ g => ∃ a ∈ S, g.appTop.hom y = g.appTop.hom (z a) := by
  classical
  rw [loc_iff_etale_affine_points U _ (by
    rintro V W g k ⟨a, ha, h⟩
    exact ⟨a, ha, by rw [appTop_comp, appTop_comp, h]⟩)]
  intro x
  let γ := (U.presheaf.germ ⊤ x trivial).hom
  have hex : ∃ a ∈ S, ¬ IsUnit (γ (y - z a)) := by
    by_contra hc
    push_neg at hc
    have h1 : IsUnit (γ (∏ a ∈ S, (y - z a))) := by
      rw [map_prod]; exact isUnit_prod' S _ hc
    rw [hprod, map_zero] at h1
    exact not_isUnit_zero h1
  obtain ⟨a0, ha0, hna⟩ := hex
  set s := ∏ b ∈ S.erase a0, (y - z b) with hs
  have hsu : IsUnit (γ s) := by
    rw [hs, map_prod]
    apply isUnit_prod'
    intro b hb
    obtain ⟨hba, hbS⟩ := Finset.mem_erase.1 hb
    by_contra hnb
    have hun : IsUnit (γ (z a0 - z b)) := (hu a0 ha0 b hbS (Ne.symm hba)).map γ
    have e : γ (z a0 - z b) = γ (y - z b) + -(γ (y - z a0)) := by
      rw [← map_neg, ← map_add]; congr 1; ring
    rw [e] at hun
    exact (IsLocalRing.nonunits_add ((mem_nonunits_iff).2 hnb)
      ((mem_nonunits_iff).2 (fun h => hna (by simpa using h.neg)))) hun
  have hxs : x ∈ U.basicOpen s := (Scheme.mem_basicOpen_top U s x).2 hsu
  let W := U.basicOpen s
  let xW : W.toScheme := ⟨x, hxs⟩
  obtain ⟨w, hw⟩ := W.toScheme.affineCover.covers xW
  refine ⟨_, W.toScheme.affineCover.f (W.toScheme.affineCover.idx xW) ≫ W.ι, inferInstance, inferInstance, ⟨w, ?_⟩, a0, ha0, ?_⟩
  · simp [hw, xW]
  · set k := W.toScheme.affineCover.f (W.toScheme.affineCover.idx xW)
    have hsW : IsUnit (W.ι.appTop.hom s) := by
      rw [Scheme.Opens.ι_appTop]
      have h0 : IsUnit ((U.presheaf.map (homOfLE (U.basicOpen_le s)).op).hom s) := U.toRingedSpace.isUnit_res_basicOpen s
      have hle : W.ι ''ᵁ ⊤ ≤ W := by
        rintro _ ⟨y, -, rfl⟩
        exact y.2
      have e : (homOfLE le_top : W.ι ''ᵁ ⊤ ⟶ ⊤) = homOfLE hle ≫ homOfLE (U.basicOpen_le s) := Subsingleton.elim _ _
      rw [e, op_comp, Functor.map_comp]
      exact h0.map (U.presheaf.map (homOfLE hle).op).hom
    have hk : IsUnit ((k ≫ W.ι).appTop.hom s) := by
      rw [appTop_comp]; exact hsW.map _
    have hm : (y - z a0) * s = 0 := by rw [hs, Finset.mul_prod_erase S (fun b => y - z b) ha0, hprod]
    have h2 := congrArg (k ≫ W.ι).appTop.hom hm
    rw [map_mul, map_zero, hk.mul_left_eq_zero, map_sub, sub_eq_zero] at h2
    exact h2

private theorem specMap_algebraMap_comp_apply_primeSpectrum {U : Scheme.{0}} {A : CommRingCat.{0}} {B : Type} [CommRing B] [Algebra A B] (f : Spec A ⟶ U)
    (z : PrimeSpectrum B) :
    (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f) z = f (PrimeSpectrum.comap (algebraMap A B) z) := rfl

private theorem loc_of_alg {U : Scheme.{0}} (P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop)
    (hP : ∀ (V W : Scheme.{0}) (g : V ⟶ U) (k : W ⟶ V), P V g → P W (k ≫ g))
    (h : ∀ (A : CommRingCat.{0}) (f : Spec A ⟶ U), Nontrivial A → ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B),
      Algebra.Etale A B ∧ Function.Surjective (PrimeSpectrum.comap (algebraMap A B)) ∧
      P (Spec (CommRingCat.of B)) (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f)) : Loc U P := by
  rw [loc_iff_etale_affine_points U P hP]
  intro x
  obtain ⟨y, hy⟩ := U.affineOpenCover.covers x
  have hA : Nontrivial (U.affineOpenCover.X (U.affineOpenCover.idx x)) :=
    nontrivial_of_ne 0 1 (fun h => y.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ y.asIdeal.zero_mem)))
  obtain ⟨B, _, _, hE, hS, hPB⟩ := h _ (U.affineOpenCover.f (U.affineOpenCover.idx x)) hA
  obtain ⟨z, hz⟩ := hS y
  haveI : Etale (Spec.map (CommRingCat.ofHom (algebraMap (U.affineOpenCover.X (U.affineOpenCover.idx x)) B))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr hE)
  refine ⟨_, _, inferInstance, inferInstance, ⟨z, ?_⟩, hPB⟩
  rw [specMap_algebraMap_comp_apply_primeSpectrum, hz, hy]

private theorem adjoinRoot_surj {A : Type} [CommRing A] [Nontrivial A] (f : A[X]) (hf : f.Monic) (hd : f.natDegree ≠ 0) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap A (AdjoinRoot f))) := by
  haveI : Module.Free A (AdjoinRoot f) := Module.Free.of_basis (AdjoinRoot.powerBasis' hf).basis
  haveI : Nontrivial (AdjoinRoot f) := Ideal.Quotient.nontrivial_iff.mpr (by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro h
    exact hd (by rw [hf.isUnit_iff.1 h, natDegree_one]))
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat

private theorem etale_of_unit {A : Type} [CommRing A] (f : A[X]) (hm : f.Monic) (h : IsUnit (AdjoinRoot.mk f (derivative f))) :
    Algebra.Etale A (AdjoinRoot f) := by
  let P : StandardEtalePair A := ⟨f, hm, derivative f, 1, 0, 1, by simp⟩
  exact .of_equiv (P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit _ (Localization.Away (AdjoinRoot.mk f (derivative f))) _
      h).symm.restrictScalars A))

theorem cyclotomicExtension_etale {A : Type} [CommRing A] (q : ℕ) [NeZero q] (hq : IsUnit (q : A)) :
    Algebra.Etale A (AdjoinRoot (cyclotomic q A)) := by
  apply etale_of_unit _ (cyclotomic.monic q A)
  obtain ⟨G, hG⟩ := cyclotomic.dvd_X_pow_sub_one q A
  have hx : AdjoinRoot.root (cyclotomic q A) ^ q = 1 := by
    have := congrArg (AdjoinRoot.mk (cyclotomic q A)) hG
    rw [map_mul, AdjoinRoot.mk_self, zero_mul, map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at this
    exact this
  have hd := congrArg (fun p => AdjoinRoot.mk (cyclotomic q A) (derivative p)) hG
  simp only [derivative_mul, derivative_sub, derivative_X_pow, derivative_one, sub_zero, map_add, map_mul,
    AdjoinRoot.mk_self, zero_mul, add_zero] at hd
  have hu : IsUnit (AdjoinRoot.mk (cyclotomic q A) (C (q : A)) * AdjoinRoot.mk (cyclotomic q A) (X ^ (q - 1))) := by
    rw [map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    refine (hq.map _).mul (IsUnit.pow _ ?_)
    exact (isUnit_pow_iff (NeZero.ne q)).1 (hx ▸ isUnit_one)
  rw [hd] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem aeval_cyclotomic {A : Type*} [CommRing A] (n : ℕ) (x : A) :
    aeval x (cyclotomic n ℤ) = eval x (cyclotomic n A) := by
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]

def cyclotomicExtension_root {A : Type} [CommRing A] (q : ℕ) (hq : IsUnit (q : A)) : Prim q (AdjoinRoot (cyclotomic q A)) :=
  ⟨AdjoinRoot.root _, by simpa using hq.map (algebraMap A (AdjoinRoot (cyclotomic q A))), by
    rw [aeval_cyclotomic, ← map_cyclotomic q (AdjoinRoot.of (cyclotomic q A)), Polynomial.eval_map]
    exact AdjoinRoot.eval₂_root _⟩


private theorem pow_sub_pow_isUnit {q : ℕ} [NeZero q] {A : Type} [CommRing A]
    (z : Prim q A) {a b : ℕ} (ha : a < q) (hb : b < q) (hab : a ≠ b) :
    IsUnit (z.val ^ a - z.val ^ b) := by
  apply Ideal.span_singleton_eq_top.mp
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  letI := hM
  let f := Ideal.Quotient.mk M
  let ζ := z.map f
  letI : NeZero (q : A ⧸ M) := ⟨ζ.property.1.ne_zero⟩
  have hζ : IsPrimitiveRoot ζ.val q := Polynomial.isRoot_cyclotomic_iff.mp (by
    have hx := ζ.property.2
    rwa [aeval_cyclotomic] at hx)
  have hz : f (z.val ^ a - z.val ^ b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_singleton _)))
  rw [map_sub, map_pow, map_pow, sub_eq_zero] at hz
  exact hab (hζ.pow_inj ha hb hz)

theorem locally_pow {q : ℕ} [NeZero q] {U : Scheme.{0}}
    (ζ ξ : Prim q Γ(U, ⊤)) :
    Loc U fun _ g => ∃ a : (ZMod q)ˣ, g.appTop.hom ξ.val = g.appTop.hom ζ.val ^ (a : ZMod q).val := by
  let S := (Finset.range q).filter (fun a => Nat.Coprime a q)
  have hprod : ∏ a ∈ S, (ξ.val - ζ.val ^ a) = 0 := by
    have h := congrArg (eval ξ.val) ζ.cyclotomic_eq_prod_powers
    simpa only [eval_prod, eval_sub, eval_X, eval_C, ← aeval_cyclotomic, ξ.property.2] using h
  refine (loc_of_prod_eq_zero ξ.val (fun a => ζ.val ^ a) S hprod ?_).imp ?_
  · intro a ha b hb hab
    exact pow_sub_pow_isUnit ζ
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hab
  · rintro V g ⟨a, ha, h⟩
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
    refine ⟨ZMod.unitOfCoprime a hc, ?_⟩
    rw [h, map_pow, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]

theorem locally_exists_primitive {q : ℕ} [NeZero q] {U : Scheme.{0}} (hq : IsUnit (q : Γ(U, ⊤))) :
    Loc U fun V _ => Nonempty (Prim q Γ(V, ⊤)) := by
  refine loc_of_alg (fun V _ => Nonempty (Prim q Γ(V, ⊤)))
    (fun V W g k ⟨ζ⟩ => ⟨ζ.map k.appTop.hom⟩) ?_
  intro A f hA
  letI := hA
  have hqA : IsUnit (q : A) := by
    simpa using hq.map (f.appTop ≫ (Scheme.ΓSpecIso A).hom).hom
  refine ⟨AdjoinRoot (cyclotomic q A), inferInstance, inferInstance,
    cyclotomicExtension_etale q hqA, adjoinRoot_surj _ (cyclotomic.monic q A) ?_,
    ⟨(cyclotomicExtension_root q hqA).map (Scheme.ΓSpecIso _).inv.hom⟩⟩
  rw [natDegree_cyclotomic]
  exact (Nat.totient_pos.mpr (NeZero.pos q)).ne'

end GlobalTheory.EtC.PrimLoc

#print axioms GlobalTheory.EtC.PrimLoc.locally_pow
#print axioms GlobalTheory.EtC.PrimLoc.locally_exists_primitive
