import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.Divisors.HermitianTraceGroup
import Mathlib.FieldTheory.Minpoly.Field

/-! Regular rational pairs for the adelic unitary similitude group, with positive-line marks at archimedean places. -/

noncomputable section

open Matrix NumberField GlobalTheory.LKTrip
open scoped TensorProduct Classical

namespace GlobalTheory.LKMid

variable {p : ℕ} [Fact p.Prime]

def sh (G : HTGroup p) (x : G.C) : G.C := (G.star x).unop

def inC (G : HTGroup p) (R : Type) [CommRing R] [Algebra ℚ R] : G.C →+* R ⊗[ℚ] G.C :=
  ((Algebra.TensorProduct.includeRight : G.C →ₐ[ℚ] R ⊗[ℚ] G.C) : G.C →+* R ⊗[ℚ] G.C)

def Triv (G : HTGroup p) (R : Type) [CommRing R] [Algebra ℚ R] (β : G.C) (x : (R ⊗[ℚ] G.C)ˣ) (t : Rˣ) : Prop :=
  (x : R ⊗[ℚ] G.C) * inC G R β * (starT G.star R x).unop = algebraMap R (R ⊗[ℚ] G.C) t

structure Pair (G : HTGroup p) where

  β : G.Cˣ

  γ : G.Cˣ

  c : ℚˣ
  sym : sh G β = β
  sim : (γ : G.C) * β * sh G γ = algebraMap ℚ G.C c * β
  reg : (minpoly G.F (γ : G.C)).natDegree = G.n ∧ (minpoly G.F (γ : G.C)).Separable
  trivAf : ∃ (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ), Triv G (AfP p) β x t
  trivR : ∃ z : (ℝ ⊗[ℚ] G.C)ˣ, Triv G ℝ β z 1

namespace Pair

variable {G : HTGroup p}

def pol (P : Pair G) : Polynomial G.F := minpoly G.F (P.γ : G.C)

def Rel (P Q : Pair G) : Prop :=
  ∃ (y : G.Cˣ) (s : ℚ), 0 < s ∧ (Q.β : G.C) = algebraMap ℚ G.C s * (y * P.β * sh G y) ∧ Q.γ = y * P.γ * y⁻¹

def Mark (P : Pair G) (μ : ℂ) : Prop :=
  ∃ v : InfinitePlace G.F, sigPosH (G.gram_herm v) = 1 ∧ ∃ x : Fin G.n → ℂ,
    G.psi v P.γ *ᵥ x = μ • x ∧ 0 < (star x ⬝ᵥ ((G.gram v * G.psi v ((P.β⁻¹ : G.Cˣ) : G.C)) *ᵥ x)).re

end Pair

def Cls (G : HTGroup p) : Type := Quot (Pair.Rel (G := G))

def IsSel (G : HTGroup p) (sel : Polynomial G.F → ℂ) : Prop :=
  ∀ v : InfinitePlace G.F, sigPosH (G.gram_herm v) = 1 → ∀ P : Polynomial G.F, P.Monic → P.natDegree = G.n →
    P.eval₂ v.embedding (sel P) = 0

def IsSimple (G : HTGroup p) : Prop := (∀ x : G.C, x ≠ 0 → IsUnit x) ∧ G.a = 1

end GlobalTheory.LKMid

#print axioms GlobalTheory.LKMid.Pair.Mark
#print axioms GlobalTheory.LKMid.Pair.Rel
