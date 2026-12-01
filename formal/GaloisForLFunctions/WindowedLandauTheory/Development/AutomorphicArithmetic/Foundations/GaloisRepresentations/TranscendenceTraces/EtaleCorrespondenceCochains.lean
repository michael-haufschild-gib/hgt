import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceFunctor
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleCochainEvaluation

/-! A natural family on sections of complexes acts on cochains by
pulling each simplex through the correspondence square. -/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

open GlobalTheory.EtC.CochainEvaluation

structure Fam {Z S : Scheme.{0}} (p : Z ⟶ S) {R' R : Type} [CommRing R'] [CommRing R]
    (I : Cx R') (J : Cx R) where
  deg : ∀ s : ℤ, Fam0 p (I.X s) (J.X s)
  comm : ∀ (A : Sq p) (s t : ℤ) (a : Sec (I.X s) A.V),
    Sec.map (J.d s t) ((deg s).app A a) = (deg t).app A (Sec.map (I.d s t) a)

variable {Z S : Scheme.{0}} {p : Z ⟶ S} {R' R : Type} [CommRing R'] [CommRing R]
    {I : Cx R'} {J : Cx R}

def Fam.IsImage (τ : Fam p I J) {n : ℤ}
    (α : Cochain ((chains R').obj (sch.obj Z)) I n)
    (β : Cochain ((chains R).obj (sch.obj S)) J n) : Prop :=
  ∀ (k : ℕ) (s : ℤ) (h : -(k : ℤ) + n = s) (A : Sq p),
    ev β k s h A.U A.u = (τ.deg s).app A (ev α k s h A.V A.v)

private def canonicalSquare (A : Sq p) : A.To (Sq.of p A.u) :=
  ⟨𝟙 _, pullback.lift A.v A.r A.pb.w, Category.id_comp _, pullback.lift_fst _ _ _,
    (pullback.lift_snd _ _ _).trans (Category.comp_id _).symm⟩

private def restrictCanonical {V U : Scheme.{0}} (g : V ⟶ U) (u : U ⟶ S) :
    (Sq.of p (g ≫ u)).To (Sq.of p u) :=
  ⟨g, pbm p g u _ rfl, rfl, pbm_fst .., pbm_snd ..⟩

theorem Fam.existsUnique_image (τ : Fam p I J) {n : ℤ}
    (α : Cochain ((chains R').obj (sch.obj Z)) I n) :
    ∃! β : Cochain ((chains R).obj (sch.obj S)) J n, τ.IsImage α β := by
  let a (k : ℕ) (s : ℤ) (h : -(k : ℤ) + n = s) (U : Scheme.{0}) (u : U ⟶ S) :=
    (τ.deg s).app (Sq.of p u) (ev α k s h (pullback p u) (pullback.fst p u))
  have ha (k : ℕ) (s : ℤ) (h : -(k : ℤ) + n = s) (V U : Scheme.{0}) (g : V ⟶ U) (u : U ⟶ S) :
      Sec.res g (a k s h U u) = a k s h V (g ≫ u) := by
    have hnat := (τ.deg s).nat (restrictCanonical (p := p) g u)
      (ev α k s h (pullback p u) (pullback.fst p u))
    have hev : Sec.res (pbm p g u _ rfl) (ev α k s h (pullback p u) (pullback.fst p u)) =
        ev α k s h (pullback p (g ≫ u)) (pullback.fst p (g ≫ u)) :=
      (ev_res α k s h (pbm p g u _ rfl) (pullback.fst p u)).trans
        (congrArg (ev α k s h _ ) (pbm_fst p g u _ rfl))
    exact hnat.trans (congrArg _ hev)
  obtain ⟨β, hβ⟩ := ev_exists (R := R) (E := sch.obj S) (I := J) a ha
  have hIm : τ.IsImage α β := by
    intro k s h A
    have hnat := (τ.deg s).nat (canonicalSquare A) (ev α k s h (pullback p A.u) (pullback.fst p A.u))
    change Sec.res (𝟙 A.U) (a k s h A.U A.u) =
      (τ.deg s).app A (Sec.res (canonicalSquare A).k (ev α k s h (pullback p A.u) (pullback.fst p A.u))) at hnat
    rw [Sec.res_id, ev_res] at hnat
    have hcmp : (canonicalSquare A).k ≫ pullback.fst p A.u = A.v := pullback.lift_fst _ _ _
    exact (hβ k s h A.U A.u).trans
      (hnat.trans (congrArg (fun z => (τ.deg s).app A (ev α k s h A.V z)) hcmp))
  refine ⟨β, hIm, fun β' h' => ev_ext β' β (fun k s h U u => ?_)⟩
  exact (h' k s h (Sq.of p u)).trans (hIm k s h (Sq.of p u)).symm

theorem Fam.IsImage.zero (τ : Fam p I J) (n : ℤ) :
    τ.IsImage (0 : Cochain ((chains R').obj (sch.obj Z)) I n)
      (0 : Cochain ((chains R).obj (sch.obj S)) J n) := by
  intro k s h A
  rw [ev_zero, ev_zero, map_zero]

theorem Fam.IsImage.add (τ : Fam p I J) {n : ℤ}
    {a a' : Cochain ((chains R').obj (sch.obj Z)) I n}
    {b b' : Cochain ((chains R).obj (sch.obj S)) J n}
    (h : τ.IsImage a b) (h' : τ.IsImage a' b') : τ.IsImage (a + a') (b + b') := by
  intro k s hs A
  rw [ev_add, ev_add, map_add, h k s hs A, h' k s hs A]

theorem Fam.IsImage.delta (τ : Fam p I J) {n m : ℤ} (hm : n + 1 = m)
    {α : Cochain ((chains R').obj (sch.obj Z)) I n}
    {β : Cochain ((chains R).obj (sch.obj S)) J n} (hαβ : τ.IsImage α β) :
    τ.IsImage (δ n m α) (δ n m β) := by
  intro k s h A
  cases k with
  | zero =>
    rw [ev_δ_zero hm β A.U n s (by simp) h A.u,
      ev_δ_zero hm α A.V n s (by simp) h A.v, hαβ 0 n (by simp) A]
    exact τ.comm A n s _
  | succ q =>
    let t := -((q + 1 : ℕ) : ℤ) + n
    rw [ev_δ_succ hm β A.U q t s rfl h A.u,
      ev_δ_succ hm α A.V q t s rfl h A.v, map_add]
    congr 1
    · rw [hαβ (q + 1) t rfl A]
      exact τ.comm A t s _
    · rw [Units.smul_def, Units.smul_def, map_zsmul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul]
      exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (hαβ q s (by omega) A)

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.Fam.IsImage.delta
