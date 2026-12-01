import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TranscendenceTraces.EtaleCorrespondenceCohomology
import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.EtaleCohomology.EtaleCohomologyChangeOfCoefficients

/-! Maps of coefficient complexes act before and after a
correspondence. Their actions on cohomology commute with composition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry CochainComplex CochainComplex.HomComplex
open GlobalTheory.EtC

namespace UpperTheory.Gal.TranscendenceTraces

variable {Z S : Scheme.{0}} {p : Z ⟶ S}
    {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    {I : Cx R₁} {J : Cx R₂} {K : Cx R₃}

def Fam.post (τ : Fam p I J) (ρ : SemiMap J K) : Fam p I K where
  deg s :=
    ⟨fun A => (ρ.app A.U s).comp ((τ.deg s).app A), fun {A B} t a => by
      change Sec.res t.g (ρ.app B.U s ((τ.deg s).app B a)) =
        ρ.app A.U s ((τ.deg s).app A (Sec.res t.k a))
      rw [ρ.nat t.g s, (τ.deg s).nat t a]⟩
  comm A s t a := by
    change Sec.map (K.d s t) (ρ.app A.U s ((τ.deg s).app A a)) =
      ρ.app A.U t ((τ.deg t).app A (Sec.map (I.d s t) a))
    rw [ρ.comm A.U s t, τ.comm A s t a]

def Fam.pre (τ : Fam p J K) (ρ : SemiMap I J) : Fam p I K where
  deg s :=
    ⟨fun A => ((τ.deg s).app A).comp (ρ.app A.V s), fun {A B} t a => by
      change Sec.res t.g ((τ.deg s).app B (ρ.app B.V s a)) =
        (τ.deg s).app A (ρ.app A.V s (Sec.res t.k a))
      rw [(τ.deg s).nat t, ρ.nat t.k s]⟩
  comm A s t a := by
    change Sec.map (K.d s t) ((τ.deg s).app A (ρ.app A.V s a)) =
      (τ.deg t).app A (ρ.app A.V t (Sec.map (I.d s t) a))
    rw [τ.comm A s t, ρ.comm A.V s t a]

theorem Fam.cocycleMap_unique (τ : Fam p I J) {n : ℤ}
    (a : Cocycle ((chains R₁).obj (sch.obj Z)) I n)
    (b : Cocycle ((chains R₂).obj (sch.obj S)) J n) (h : τ.IsImage a.1 b.1) :
    τ.cocycleMap n a = b :=
  Cocycle.ext ((τ.existsUnique_image a.1).unique (τ.cochainMap_image a.1) h)

theorem Fam.op_post (τ : Fam p I J) (ρ : SemiMap J K) (n : ℤ)
    (a : CohomologyClass ((chains R₁).obj (sch.obj Z)) I n) :
    (τ.post ρ).op n a = ρ.op.app (sch.obj S) n (τ.op n a) := by
  obtain ⟨a, rfl⟩ := a.mk_surjective
  rw [Fam.op_mk, Fam.op_mk, SemiMap.op_mk]
  congr 1
  apply Fam.cocycleMap_unique
  intro k s hs A
  change ev (ρ.imgc (τ.cocycleMap n a)).1 k s hs A.U A.u =
    ρ.app A.U s ((τ.deg s).app A (ev a.1 k s hs A.V A.v))
  rw [ρ.imgc_spec (τ.cocycleMap n a) k s hs A.U A.u]
  exact congrArg (ρ.app A.U s) (τ.cochainMap_image a.1 k s hs A)

theorem Fam.op_pre (τ : Fam p J K) (ρ : SemiMap I J) (n : ℤ)
    (a : CohomologyClass ((chains R₁).obj (sch.obj Z)) I n) :
    (τ.pre ρ).op n a = τ.op n (ρ.op.app (sch.obj Z) n a) := by
  obtain ⟨a, rfl⟩ := a.mk_surjective
  rw [Fam.op_mk, SemiMap.op_mk, Fam.op_mk]
  congr 1
  apply Fam.cocycleMap_unique
  intro k s hs A
  change ev (τ.cochainMap n (ρ.imgc a).1) k s hs A.U A.u =
    (τ.deg s).app A (ρ.app A.V s (ev a.1 k s hs A.V A.v))
  rw [τ.cochainMap_image (ρ.imgc a).1 k s hs A, ρ.imgc_spec a k s hs A.V A.v]

end UpperTheory.Gal.TranscendenceTraces

#print axioms UpperTheory.Gal.TranscendenceTraces.Fam.op_post
#print axioms UpperTheory.Gal.TranscendenceTraces.Fam.op_pre
