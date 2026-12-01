import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClassCounting.GroupBarChains
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! Additive functionals on chains are invariant under linear equivalence and split over direct sums. -/

noncomputable section

namespace UpperTheory.V.ZK

variable {k : Type} [Field k]

def scal (V : Type) [AddCommGroup V] [Module k V] : kˣ →* (V ≃ₗ[k] V) := DistribMulAction.toModuleAut k V

def cj {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (φ : V ≃ₗ[k] W) :
    (V ≃ₗ[k] V) →* (W ≃ₗ[k] W) where
  toFun g := (φ.symm.trans g).trans φ
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

def sumRep {G V W : Type} [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : G →* (V ≃ₗ[k] V)) (σ : G →* (W ≃ₗ[k] W)) : G →* ((V × W) ≃ₗ[k] (V × W)) where
  toFun g := (ρ g).prodCongr (σ g)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp

abbrev Fam (k : Type) [Field k] (A : Type) [CommRing A] (m : ℕ) : Type 1 :=
  ∀ (V : Type) [AddCommGroup V] [Module k V] [Finite V], Ch A (V ≃ₗ[k] V) m →ₗ[A] A

structure IsAdd {A : Type} [CommRing A] {m : ℕ} (θ : Fam k A (m + 1)) : Prop where
  bdry : ∀ (V : Type) [AddCommGroup V] [Module k V] [Finite V] (z : Ch A (V ≃ₗ[k] V) (m + 1)), Bd z → θ V z = 0
  iso : ∀ (V W : Type) [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup W] [Module k W] [Finite W]
    (φ : V ≃ₗ[k] W) (z : Ch A (V ≃ₗ[k] V) (m + 1)), Cyc z → θ W (cm A (cj φ) (m + 1) z) = θ V z
  add : ∀ (G V W : Type) [Group G] [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup W] [Module k W] [Finite W]
    (ρ : G →* (V ≃ₗ[k] V)) (σ : G →* (W ≃ₗ[k] W)) (z : Ch A G (m + 1)), Cyc z →
      θ (V × W) (cm A (sumRep ρ σ) (m + 1) z) = θ V (cm A ρ (m + 1) z) + θ W (cm A σ (m + 1) z)

def STrans : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (A : Type) [CommRing A], ((Nat.card k : A) = 1) → ∀ (m : ℕ)
    (t : Ch A kˣ (m + 1) →ₗ[A] A), (∀ z, Bd z → t z = 0) →
      ∃ θ : Fam k A (m + 1), IsAdd θ ∧ ∀ z : Ch A kˣ (m + 1), Cyc z → θ k (cm A (scal k) (m + 1) z) = t z

end UpperTheory.V.ZK

end
