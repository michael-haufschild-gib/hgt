import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleWeightedSectionDescent

/-! Finite weighted correspondences induce additive, base-change
compatible trace maps on torsion Tate sections. -/

noncomputable section

open CategoryTheory AlgebraicGeometry GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

structure Fam0 {Z S : Scheme.{0}} (p : Z ⟶ S) {R' R : Type} [CommRing R'] [CommRing R]
    (F : Shv R') (G : Shv R) where
  app : ∀ A : Sq p, Sec F A.V →+ Sec G A.U
  nat : ∀ {A B : Sq p} (t : A.To B) (a : Sec F B.V),
    Sec.res t.g (app B a) = app A (Sec.res t.k a)

variable {Z S : Scheme.{0}} {p : Z ⟶ S} [IsFinite p] {w : Wt Z}
  {q : ℕ} [NeZero q] {i : ℤ}

private theorem exists_tateSectionTrace (hw : IsWt p w) (hq : IsUnit (q : Γ(S, ⊤))) :
    ∃ t : Fam0 p (tw q i) (tw q i), ∀ A a, IsSum w A a (t.app A a) := by
  choose f hf using fun (A : Sq p) (a : Sec (tw q i) A.V) => exists_isSum_tw hw hq A a
  refine ⟨⟨fun A => { toFun := f A, map_zero' := ?_, map_add' := fun a a' => ?_ }, ?_⟩, hf⟩
  · refine (hf A 0).tw_unique fun Ω _ _ x => ?_
    simp
  · refine (hf A (a + a')).tw_unique fun Ω _ _ x => ?_
    letI : IsFinite A.r := A.finite
    have hfin : (fib A.r x).Finite := GlobalTheory.FinEt.finite_geometric_fibre A.r x
    rw [Sec.res_add, hf A a Ω x, hf A a' Ω x, ← finsum_mem_add_distrib hfin]
    apply finsum_mem_congr rfl
    intro z _
    rw [Sec.res_add, smul_add]
  · intro A B t a
    exact ((hf B a).res t).tw_unique (hf A _)

def tateSectionTrace (hw : IsWt p w) (hq : IsUnit (q : Γ(S, ⊤))) :
    Fam0 p (tw q i) (tw q i) :=
  (exists_tateSectionTrace hw hq).choose

theorem tateSectionTrace_isSum (hw : IsWt p w) (hq : IsUnit (q : Γ(S, ⊤))) (A : Sq p)
    (a : Sec (tw q i) A.V) : IsSum w A a ((tateSectionTrace hw hq).app A a) :=
  (exists_tateSectionTrace hw hq).choose_spec A a

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.tateSectionTrace_isSum
