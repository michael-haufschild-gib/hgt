import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.FiniteEtaleGaloisClosure

/-! Trace commutes with pullback for a finite étale morphism of
constant degree. A Galois splitting of the pullback compares the two sums. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace UpperTheory.Gal.G3

theorem Splits.of_cartesian {X Y X' Y' W : Scheme.{0}} {s : Y ⟶ X} [Etale s]
    {s' : Y' ⟶ X'} {v : Y' ⟶ Y} {g : X' ⟶ X} (hpb : IsPullback v s' s g)
    {c : W ⟶ X'} {J : Type} {σ : J → (W ⟶ Y')} (h : Splits s' c σ) :
    Splits s (c ≫ g) (fun j => σ j ≫ v) := by
  have hs (j : J) : (σ j ≫ v) ≫ s = c ≫ g := by
    rw [Category.assoc, hpb.w, ← Category.assoc, h.choose j]
  refine splits_of_geometricPoints _ _ _ hs ?_
  intro Ω _ _ x y hy
  have hy' : y ≫ s = (x ≫ c) ≫ g := by simpa only [Category.assoc] using hy.symm
  let z := hpb.lift y (x ≫ c) hy'
  have hz : z ≫ s' = x ≫ c := hpb.lift_snd _ _ _
  obtain ⟨j, hj, hj'⟩ := existsUnique_of_splits h Ω x z hz
  refine ⟨j, ?_, fun i hi => hj' i ?_⟩
  · have he := congrArg (· ≫ v) hj
    rw [Category.assoc, hpb.lift_fst] at he
    exact he
  · apply hpb.hom_ext
    · rw [Category.assoc, hpb.lift_fst]; exact hi
    · rw [Category.assoc, h.choose i, hz]

theorem Th.trace_pullback {B : Scheme.{0}} {R : Type} [Field R]
    (T : Th B R) (hT : T.Good) {X Y X' Y' : Scheme.{0}}
    {p : X ⟶ B} {q : Y ⟶ B} {p' : X' ⟶ B} {q' : Y' ⟶ B}
    {s : Y ⟶ X} [IsFinite s] [Etale s] {s' : Y' ⟶ X'} {v : Y' ⟶ Y} {g : X' ⟶ X}
    (hpb : IsPullback v s' s g) (hv : v ≫ q = q') (hg : g ≫ p = p') (hs' : s' ≫ p' = q')
    (d : ℕ) (hd : ∀ x, s.finrank x = d)
    {tr : T.H q →ₗ[R] T.H p} {tr' : T.H q' →ₗ[R] T.H p'}
    (htr : T.IsTr p q s tr) (htr' : T.IsTr p' q' s' tr') (x : T.H q) :
    T.pull g hg (tr x) = tr' (T.pull v hv x) := by
  letI : IsFinite s' := MorphismProperty.of_isPullback (P := @IsFinite) hpb inferInstance
  letI : Etale s' := MorphismProperty.of_isPullback (P := @Etale) hpb inferInstance
  have hd' (z : X') : s'.finrank z = d :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb z).trans (hd _)
  obtain ⟨W, c, G, hG, hGf, a, J, hJ, σ, hgal, hspl⟩ :=
    galSplit_of_constant_finrank s' d hd'
  letI := hG
  letI := hGf
  letI := hJ
  have hσ' (j : J) : σ j ≫ q' = c ≫ p' := by rw [← hs', ← Category.assoc, hspl.choose j]
  have hσv (j : J) : (σ j ≫ v) ≫ q = c ≫ p' := by rw [Category.assoc, hv, hσ' j]
  have hcg : (c ≫ g) ≫ p = c ≫ p' := by rw [Category.assoc, hg]
  have hspl' := Splits.of_cartesian hpb hspl
  apply hT.inj p' (c ≫ p') c rfl G a hgal
  rw [← T.pull_comp c g rfl hg hcg,
    htr W (c ≫ p') (c ≫ g) hcg J (fun j => σ j ≫ v) hσv hspl' x,
    htr' W (c ≫ p') c rfl J σ hσ' hspl]
  exact Finset.sum_congr rfl fun j _ => T.pull_comp (σ j) v (hσ' j) hv (hσv j) x

end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.Th.trace_pullback
