import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.BarReductionSemiring
import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.GroupBarChainLaws
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.GroupTheory.Torsion

/-! Integral general linear homology carries stabilization and diagonal replication operators. -/

noncomputable section

open CategoryTheory NumberField NumberField.InfinitePlace

namespace UpperTheory.V.KL

abbrev grpH (G : Type) [Group G] (n : ℕ) : ModuleCat.{0} ℤ := groupHomology (Rep.trivial ℤ G ℤ) n

def trivHom {G H : Type} [Group G] [Group H] (f : G →* H) :
    Rep.trivial ℤ G ℤ ⟶ Rep.res f (Rep.trivial ℤ H ℤ) := 𝟙 (Rep.trivial ℤ G ℤ)

def grpHMap {G H : Type} [Group G] [Group H] (f : G →* H) (n : ℕ) : grpH G n ⟶ grpH H n :=
  groupHomology.map f (trivHom f) n

end UpperTheory.V.KL

namespace UpperTheory.V.K

abbrev HGL (L : Type) [Field L] [NumberField L] (N m : ℕ) : Type :=
  groupHomology (Rep.trivial ℤ (GL (Fin N) (𝓞 L)) ℤ) m

abbrev torsHGL (L : Type) [Field L] [NumberField L] (N m : ℕ) : AddSubgroup (HGL L N m) :=
  AddCommGroup.torsion (HGL L N m)

end UpperTheory.V.K

namespace UpperTheory.V.ZK

open UpperTheory.V.KL

def lev (l n : ℕ) : ℕ → ℕ
  | 0 => n
  | t + 1 => l * lev l n t

def zSeq (R : Type) [CommRing R] {l : ℕ} (hl : 0 < l) {n m : ℕ} (x : grpH (GL (Fin n) R) m) :
    ∀ t : ℕ, grpH (GL (Fin (lev l n t)) R) m
  | 0 => x
  | t + 1 => (grpHMap (psi R l (lev l n t)) m).hom (zSeq R hl x t) -
      l ^ (t + 2) • (grpHMap (stab R (lev l n t) (l * lev l n t) (Nat.le_mul_of_pos_left _ hl)) m).hom (zSeq R hl x t)

def tc (L : Type) [Field L] [NumberField L] (N m : ℕ) : ℕ := Nat.card (K.torsHGL L N m)

def SUpper : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], IsTotallyComplex L → ∀ k : ℕ, Even k → k + 1 < nrComplexPlaces L →
    ∀ (l ν : ℕ) [Fact l.Prime] (B : Type) [AddCommGroup B] [Module (ZMod (l ^ ν)) B]
      (Φ : ∀ n : ℕ, Ch (ZMod (l ^ ν)) (GL (Fin n) (𝓞 L)) (k + 1) →ₗ[ZMod (l ^ ν)] B), IsPrimFam Φ →
      ∀ S : Finset B, (∀ s ∈ S, ∃ n y, Cyc y ∧ s = l ^ k • Φ n y) →
        S.card ≤ (l ^ ν) ^ nrComplexPlaces L * tc L (2 * (k + 1) + 4) (k + 1) * tc L (2 * (k + 1) + 4) k

def BOdd : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], IsTotallyComplex L → ∀ k : ℕ, Even k → k + 1 < nrComplexPlaces L →
    ∀ (l : ℕ) (hl : 0 < l) (n : ℕ), 2 * (k + 1) + 4 ≤ n →
      Module.rank ℤ (Submodule.span ℤ (Set.range fun x : grpH (GL (Fin n) (𝓞 L)) (k + 1) => zSeq (𝓞 L) hl x k)) ≤
        nrComplexPlaces L

def SUpperOf : Prop := SChain → BOdd → SUpper

end UpperTheory.V.ZK

#print axioms UpperTheory.V.ZK.zSeq
