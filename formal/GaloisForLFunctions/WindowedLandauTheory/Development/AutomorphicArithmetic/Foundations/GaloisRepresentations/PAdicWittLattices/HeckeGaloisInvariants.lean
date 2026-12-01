import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.PAdicWittLattices.HeckeHodgeTrace

/-! In characteristic zero, normalized trace descends exactly the
cohomology classes fixed by the deck group. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace UpperTheory.Gal.G3

universe u

theorem Th.exists_pull_eq_iff_invariant {B : Scheme.{0}} {R : Type} [Field R] [CharZero R]
    (T : Th.{u} B R) (hT : T.Good) {Z W : Scheme.{0}} {p : Z ⟶ B} {r : W ⟶ B}
    {c : W ⟶ Z} (hc : c ≫ p = r) {G : Type} [Group G] [Finite G]
    {a : G → (W ⟶ W)} (hgal : IsGalois c G a) (ha : ∀ g, a g ≫ r = r) (y : T.H r) :
    (∃ x, T.pull c hc x = y) ↔ ∀ g, T.pull (a g) (ha g) y = y := by
  have hs := hgal.2.2.2.2.2
  constructor
  · rintro ⟨x, rfl⟩ g
    have he := hs.choose g
    have hcomp : (a g ≫ c) ≫ p = r := (congrArg (· ≫ p) he).trans hc
    have hcongr :
        T.pull (a g ≫ c) hcomp x = T.pull c hc x := by
      generalize a g ≫ c = f at he hcomp ⊢
      subst f
      rfl
    exact (T.pull_comp (a g) c (ha g) hc hcomp x).symm.trans hcongr
  · intro hy
    letI : IsFinite c := hgal.1
    letI : Etale c := hgal.2.1
    letI := Fintype.ofFinite G
    obtain ⟨tr, htr⟩ := hT.tr p r c hc
    have hsum : ∑ g, T.pull (a g) (ha g) y = (Fintype.card G : R) • y := by
      rw [Finset.sum_congr rfl fun g _ => hy g, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul R]
    refine ⟨(Fintype.card G : R)⁻¹ • tr y, ?_⟩
    rw [map_smul, htr W r c hc G a ha hs y, hsum, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

end UpperTheory.Gal.G3

#print axioms UpperTheory.Gal.G3.Th.exists_pull_eq_iff_invariant
