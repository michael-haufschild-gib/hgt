import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeHodgeTrace

/-! Over a Galois splitting of a finite étale correspondence, the operator
is uniquely determined by its sum over the sections. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace UpperTheory.Gal.G3

def GalSplit {Z Y : Scheme.{0}} (s : Y ⟶ Z) : Prop :=
  ∃ (W : Scheme.{0}) (c : W ⟶ Z) (G : Type) (_ : Group G) (_ : Finite G)
    (a : G → (W ⟶ W)) (J : Type) (_ : Fintype J) (σ : J → (W ⟶ Y)),
    IsGalois c G a ∧ Splits s c σ

namespace Th

variable {B : Scheme.{0}} {R : Type} [Field R] (T : Th B R)

def IsOp {Z Y Z' : Scheme.{0}} (p : Z ⟶ B) (p' : Z' ⟶ B) (s : Y ⟶ Z)
    (t : Y ⟶ Z') (A : T.H p' →ₗ[R] T.H p) : Prop :=
  ∃ (W : Scheme.{0}) (c : W ⟶ Z) (G : Type) (_ : Group G) (_ : Finite G)
    (a : G → (W ⟶ W)) (J : Type) (_ : Fintype J) (σ : J → (W ⟶ Y))
    (h : ∀ j, (σ j ≫ t) ≫ p' = c ≫ p),
    IsGalois c G a ∧ Splits s c σ ∧
      ∀ x, T.pull c rfl (A x) = ∑ j, T.pull (σ j ≫ t) (h j) x

def IsOpIdx {Z Y Z' : Scheme.{0}} (p : Z ⟶ B) (p' : Z' ⟶ B) (s : Y ⟶ Z)
    (t : Y ⟶ Z') (n : ℕ) (A : T.H p' →ₗ[R] T.H p) : Prop :=
  T.IsOp p p' s t ((n : R) • A)

theorem trace_comp_pull_split {Z Y Z' W : Scheme.{0}}
    {p : Z ⟶ B} {q : Y ⟶ B} {p' : Z' ⟶ B} {r : W ⟶ B}
    {s : Y ⟶ Z} {t : Y ⟶ Z'} {c : W ⟶ Z} {J : Type} [Fintype J] {σ : J → (W ⟶ Y)}
    {tr : T.H q →ₗ[R] T.H p} (htr : T.IsTr p q s tr)
    (ht : t ≫ p' = q) (hc : c ≫ p = r) (hσ : ∀ j, (σ j ≫ t) ≫ p' = r)
    (hspl : Splits s c σ) (x : T.H p') :
    T.pull c hc ((tr ∘ₗ T.pull t ht) x) = ∑ j, T.pull (σ j ≫ t) (hσ j) x := by
  have hq : ∀ j, σ j ≫ q = r := fun j => by rw [← ht, ← Category.assoc]; exact hσ j
  rw [LinearMap.comp_apply, htr W r c hc J σ hq hspl]
  exact Finset.sum_congr rfl fun j _ => (T.pull_comp (σ j) t (hq j) ht (hσ j) x).symm

theorem isOp_eq_trace_comp {Z Y Z' : Scheme.{0}}
    {p : Z ⟶ B} {q : Y ⟶ B} {p' : Z' ⟶ B} {s : Y ⟶ Z} {t : Y ⟶ Z'}
    {tr : T.H q →ₗ[R] T.H p} (hT : T.Good) (ht : t ≫ p' = q)
    (htr : T.IsTr p q s tr) {A : T.H p' →ₗ[R] T.H p} (hA : T.IsOp p p' s t A) :
    A = tr ∘ₗ T.pull t ht := by
  obtain ⟨W, c, G, hG, hGf, a, J, hJ, σ, hσ, hgal, hspl, hA⟩ := hA
  letI := hG
  letI := hGf
  letI := hJ
  apply LinearMap.ext
  intro x
  apply hT.inj p (c ≫ p) c rfl G a hgal
  exact (hA x).trans (T.trace_comp_pull_split htr ht rfl hσ hspl x).symm

theorem isOp_trace_comp {Z Y Z' : Scheme.{0}}
    {p : Z ⟶ B} {q : Y ⟶ B} {p' : Z' ⟶ B} {s : Y ⟶ Z} {t : Y ⟶ Z'}
    {tr : T.H q →ₗ[R] T.H p} (hs : s ≫ p = q) (ht : t ≫ p' = q)
    (htr : T.IsTr p q s tr) (hgs : GalSplit s) :
    T.IsOp p p' s t (tr ∘ₗ T.pull t ht) := by
  obtain ⟨W, c, G, hG, hGf, a, J, hJ, σ, hgal, hspl⟩ := hgs
  letI := hG
  letI := hGf
  letI := hJ
  have hσ : ∀ j, (σ j ≫ t) ≫ p' = c ≫ p := by
    intro j
    rw [Category.assoc, ht, ← hs, ← Category.assoc, hspl.choose j]
  exact ⟨W, c, G, hG, hGf, a, J, hJ, σ, hσ, hgal, hspl,
    T.trace_comp_pull_split htr ht rfl hσ hspl⟩

theorem existsUnique_isOp {Z Y Z' : Scheme.{0}} {p : Z ⟶ B} {p' : Z' ⟶ B}
    {s : Y ⟶ Z} [IsFinite s] [Etale s] {t : Y ⟶ Z'} (hT : T.Good)
    (ht : t ≫ p' = s ≫ p) (hgs : GalSplit s) : ∃! A, T.IsOp p p' s t A := by
  obtain ⟨tr, htr⟩ := hT.tr p (s ≫ p) s rfl
  exact ⟨_, T.isOp_trace_comp rfl ht htr hgs, fun _ h => T.isOp_eq_trace_comp hT ht htr h⟩

end Th
end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.Th.existsUnique_isOp
