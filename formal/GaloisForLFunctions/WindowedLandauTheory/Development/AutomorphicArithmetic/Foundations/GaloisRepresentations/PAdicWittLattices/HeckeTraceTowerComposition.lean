import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.FiniteEtaleCommonSplitting

/-! Pullback through a finite étale step multiplies the trace
from the composite cover by the degree of that step. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace UpperTheory.Gal.G3

theorem Splits.comp {X P Y W : Scheme.{0}} {κ : Y ⟶ P} {s : P ⟶ X}
    [Etale κ] [Etale s] {c : W ⟶ X} {I J : Type} {τ : I → (W ⟶ P)}
    {σ : I → J → (W ⟶ Y)} (hτ : Splits s c τ) (hσ : ∀ i, Splits κ (τ i) (σ i)) :
    Splits (κ ≫ s) c (fun k : I × J => σ k.1 k.2) := by
  refine splits_of_geometricPoints (κ ≫ s) c _
    (fun k => by rw [← Category.assoc, (hσ k.1).choose k.2, hτ.choose k.1]) ?_
  intro Ω _ _ x y hy
  obtain ⟨i, hi, hiu⟩ := existsUnique_of_splits hτ Ω x (y ≫ κ)
    (by simpa only [Category.assoc] using hy.symm)
  obtain ⟨j, hj, hju⟩ := existsUnique_of_splits (hσ i) Ω x y hi.symm
  refine ⟨(i, j), hj, ?_⟩
  rintro ⟨i', j'⟩ he
  change x ≫ σ i' j' = y at he
  obtain rfl : i' = i := hiu i' (by
    change x ≫ τ i' = y ≫ κ
    rw [← (hσ i').choose j', ← Category.assoc, he])
  obtain rfl : j' = j := hju j' he
  rfl

theorem Th.trace_pullback_mul_degree {B : Scheme.{0}} {R : Type} [Field R]
    (T : Th B R) (hT : T.Good) {X P Y : Scheme.{0}} {p : X ⟶ B} {q : P ⟶ B}
    {r : Y ⟶ B} {κ : Y ⟶ P} {s : P ⟶ X} [IsFinite s] [Etale s] [IsFinite κ] [Etale κ]
    (hκ : κ ≫ q = r) (hs : s ≫ p = q) (d m : ℕ)
    (hd : ∀ t, s.finrank t = d) (hm : ∀ t, κ.finrank t = m)
    {tr : T.H q →ₗ[R] T.H p} {tr' : T.H r →ₗ[R] T.H p}
    (htr : T.IsTr p q s tr) (htr' : T.IsTr p r (κ ≫ s) tr') (x : T.H q) :
    tr' (T.pull κ hκ x) = (m : R) • tr x := by
  obtain ⟨W₁, c₁, G, hG, hGf, a, τ, hgal, hτ⟩ := galSplit_indexed_of_constant_finrank s d hd
  letI : Group G := hG
  letI : Finite G := hGf
  letI : IsFinite c₁ := hgal.1
  letI : Etale c₁ := hgal.2.1
  let P' (i : Fin d) := pullback κ (τ i)
  let t (i : Fin d) : P' i ⟶ W₁ := pullback.snd κ (τ i)
  have ht (i : Fin d) (z : W₁) : (t i).finrank z = m :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ (IsPullback.of_hasPullback κ (τ i)) z).trans (hm _)
  obtain ⟨W₂, c₂, e, hcf, hce, hpos, hdeg, hρ⟩ :=
    exists_commonEtaleSplitting d P' t (fun _ => m)
      (fun i => inferInstanceAs (IsFinite (pullback.snd κ (τ i))))
      (fun i => inferInstanceAs (Etale (pullback.snd κ (τ i)))) ht
  letI : IsFinite c₂ := hcf
  letI : Etale c₂ := hce
  choose ρ hρ using hρ
  let σ (i : Fin d) (j : Fin m) : W₂ ⟶ Y := ρ i j ≫ pullback.fst κ (τ i)
  have hσ (i : Fin d) : Splits κ (c₂ ≫ τ i) (σ i) :=
    (hρ i).of_cartesian (IsPullback.of_hasPullback κ (τ i))
  have key (i : Fin d) (j : Fin m) : σ i j ≫ κ = c₂ ≫ τ i := (hσ i).choose j
  have hτ' := hτ.refineCover c₂
  have hcomp := hτ'.comp hσ
  have hτq (i : Fin d) : (c₂ ≫ τ i) ≫ q = (c₂ ≫ c₁) ≫ p := by
    rw [← hs, ← Category.assoc (c₂ ≫ τ i) s p, Category.assoc c₂ (τ i) s, hτ.choose i]
  have hσr (k : Fin d × Fin m) : σ k.1 k.2 ≫ r = (c₂ ≫ c₁) ≫ p := by
    rw [← hκ, ← Category.assoc, key, hτq]
  have hc (z : X) : (c₂ ≫ c₁).finrank z = Nat.card G * e :=
    (finrank_comp_of_constant_first hdeg z).trans (congrArg (· * e) (hgal.finrank_eq z))
  apply T.pull_injective_of_constant_finrank hT (c₂ ≫ c₁) rfl _ (Nat.mul_pos Nat.card_pos hpos) hc
  rw [htr' W₂ _ (c₂ ≫ c₁) rfl (Fin d × Fin m) (fun k => σ k.1 k.2) hσr hcomp,
    map_smul, htr W₂ _ (c₂ ≫ c₁) rfl (Fin d) (fun i => c₂ ≫ τ i) hτq hτ',
    Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (j : Fin m) : T.pull (σ i j) (hσr (i,j)) (T.pull κ hκ x) =
      T.pull (c₂ ≫ τ i) (hτq i) x := by
    have hsκ : (σ i j ≫ κ) ≫ q = (c₂ ≫ c₁) ≫ p := by
      rw [Category.assoc, hκ]
      exact hσr (i, j)
    rw [← T.pull_comp (σ i j) κ (hσr (i, j)) hκ hsκ,
      T.pull_congr hsκ (hτq i) (key i j)]
  rw [Finset.sum_congr rfl (fun j _ => he j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul R m _).symm

end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.Th.trace_pullback_mul_degree
