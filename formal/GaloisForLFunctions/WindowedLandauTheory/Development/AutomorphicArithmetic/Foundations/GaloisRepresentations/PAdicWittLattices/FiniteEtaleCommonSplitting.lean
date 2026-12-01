import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeTracePullback
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeTransitionDegree

/-! A finite family of constant-degree finite étale morphisms splits
over a single finite étale refinement of positive degree. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace UpperTheory.Gal.G3

theorem Splits.refineCover {X Y W V : Scheme.{0}} {s : Y ⟶ X} [Etale s] {c : W ⟶ X}
    {J : Type} {σ : J → (W ⟶ Y)} (h : Splits s c σ) (e : V ⟶ W) :
    Splits s (e ≫ c) (fun j => e ≫ σ j) := by
  refine splits_of_geometricPoints s _ _ (fun j => by rw [Category.assoc, h.choose j]) ?_
  intro Ω _ _ x y hy
  simpa only [Category.assoc] using
    existsUnique_of_splits h Ω (x ≫ e) y (by simpa only [Category.assoc] using hy.symm)

theorem exists_commonEtaleSplitting {X : Scheme.{0}} (n : ℕ) (Y : Fin n → Scheme.{0})
    (s : ∀ i, Y i ⟶ X) (d : Fin n → ℕ)
    (hf : ∀ i, IsFinite (s i)) (he : ∀ i, Etale (s i)) (hd : ∀ i x, (s i).finrank x = d i) :
    ∃ (W : Scheme.{0}) (c : W ⟶ X) (e : ℕ), IsFinite c ∧ Etale c ∧ 0 < e ∧
      (∀ x, c.finrank x = e) ∧ ∀ i, ∃ σ : Fin (d i) → (W ⟶ Y i), Splits (s i) c σ := by
  induction n with
  | zero =>
    refine ⟨X, 𝟙 X, 1, inferInstance, inferInstance, one_pos, fun x => ?_, fun i => i.elim0⟩
    exact congrFun (Scheme.Hom.finrank_eq_one_of_isIso (𝟙 X)) x
  | succ n ih =>
    obtain ⟨W, c, e, hcf, hce, hpos, hc, hsplit⟩ :=
      ih (fun i => Y i.castSucc) (fun i => s i.castSucc) (fun i => d i.castSucc)
        (fun i => hf i.castSucc) (fun i => he i.castSucc) (fun i => hd i.castSucc)
    let j := Fin.last n
    let u := pullback.snd (s j) c
    haveI : IsFinite c := hcf
    haveI : Etale c := hce
    haveI : IsFinite (s j) := hf j
    haveI : Etale (s j) := he j
    haveI : IsFinite u := by dsimp [u]; infer_instance
    haveI : Etale u := by dsimp [u]; infer_instance
    have hu (x : W) : u.finrank x = d j :=
      (Scheme.Hom.finrank_of_isPullback _ _ _ _ (IsPullback.of_hasPullback (s j) c) x).trans (hd j _)
    obtain ⟨V, b, G, hG, hGf, a, σ, hgal, hσ⟩ := galSplit_indexed_of_constant_finrank u (d j) hu
    letI : Group G := hG
    letI : Finite G := hGf
    letI : IsFinite b := hgal.1
    letI : Etale b := hgal.2.1
    refine ⟨V, b ≫ c, e * Nat.card G, inferInstance, inferInstance,
      Nat.mul_pos hpos Nat.card_pos, fun x => (finrank_comp_of_constant_first hgal.finrank_eq x).trans
        (congrArg (· * Nat.card G) (hc x)), ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_)
    · exact ⟨fun k => σ k ≫ pullback.fst (s j) c, hσ.of_cartesian (IsPullback.of_hasPullback (s j) c)⟩
    · letI : Etale (s i.castSucc) := he i.castSucc
      obtain ⟨τ, hτ⟩ := hsplit i
      exact ⟨fun k => b ≫ τ k, hτ.refineCover b⟩

theorem Th.pull_congr {B : Scheme.{0}} {R : Type} [Field R] (T : Th B R)
    {Z W : Scheme.{0}} {p : Z ⟶ B} {q : W ⟶ B} {u v : W ⟶ Z}
    (hu : u ≫ p = q) (hv : v ≫ p = q) (h : u = v) : T.pull u hu = T.pull v hv := by
  subst v
  rfl

theorem Th.pull_injective_of_constant_finrank {B : Scheme.{0}} {R : Type} [Field R]
    (T : Th B R) (hT : T.Good) {Z W : Scheme.{0}} {p : Z ⟶ B}
    {r : W ⟶ B} (c : W ⟶ Z) [IsFinite c] [Etale c] (hc : c ≫ p = r)
    (d : ℕ) (hpos : 0 < d) (hd : ∀ z, c.finrank z = d) : Function.Injective (T.pull c hc) := by
  obtain ⟨V, b, G, hG, hGf, a, σ, hgal, hσ⟩ := galSplit_indexed_of_constant_finrank c d hd
  letI : Group G := hG
  letI : Finite G := hGf
  let i : Fin d := ⟨0, hpos⟩
  have hi : σ i ≫ r = b ≫ p := by rw [← hc, ← Category.assoc, hσ.choose i]
  have hcomp : (σ i ≫ c) ≫ p = b ≫ p := by rw [hσ.choose i]
  intro x y hxy
  apply hT.inj p (b ≫ p) b rfl G a hgal
  have he := congrArg (T.pull (σ i) hi) hxy
  rw [← T.pull_comp (σ i) c hi hc hcomp x, ← T.pull_comp (σ i) c hi hc hcomp y,
    T.pull_congr hcomp rfl (hσ.choose i)] at he
  exact he

end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.exists_commonEtaleSplitting
#print axioms UpperTheory.Gal.G3.Th.pull_injective_of_constant_finrank
