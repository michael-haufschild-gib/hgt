import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.Divisors.RegularUnitaryPairCongruence

/-! Definite unitary pairs carry a positive form at the marked
archimedean places and a negative form elsewhere. -/

noncomputable section

open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid
open scoped TensorProduct Classical

namespace GlobalTheory.LKDef

variable {p : ℕ} [Fact p.Prime]

structure DPair (G : HTGroup p) where

  β : G.Cˣ

  γ : G.Cˣ

  c : ℚˣ
  sym : sh G β = β
  sim : (γ : G.C) * β * sh G γ = algebraMap ℚ G.C c * β
  reg : (minpoly G.F (γ : G.C)).natDegree = G.n ∧ (minpoly G.F (γ : G.C)).Separable
  trivAf : ∃ (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ), Triv G (AfP p) β x t

  posR : ∀ v : InfinitePlace G.F, ∀ x : Fin G.n → ℂ, x ≠ 0 →
    (sigPosH (G.gram_herm v) = 1 → 0 < (star x ⬝ᵥ ((G.gram v * G.psi v ((β⁻¹ : G.Cˣ) : G.C)) *ᵥ x)).re) ∧
    (sigPosH (G.gram_herm v) ≠ 1 → (star x ⬝ᵥ ((G.gram v * G.psi v ((β⁻¹ : G.Cˣ) : G.C)) *ᵥ x)).re < 0)

namespace DPair

variable {G : HTGroup p}

def pol (P : DPair G) : Polynomial G.F := minpoly G.F (P.γ : G.C)

def Rel (P Q : DPair G) : Prop :=
  ∃ (y : G.Cˣ) (s : ℚ), 0 < s ∧ (Q.β : G.C) = algebraMap ℚ G.C s * (y * P.β * sh G y) ∧ Q.γ = y * P.γ * y⁻¹

theorem rel_equivalence (G : HTGroup p) : Equivalence (DPair.Rel (G := G)) :=
  ⟨fun P => (pairCongruent_equivalence G).refl (P.β, P.γ),
    fun {P Q} h => (pairCongruent_equivalence G).symm (x := (P.β, P.γ)) (y := (Q.β, Q.γ)) h,
    fun {P Q S} h h' =>
      (pairCongruent_equivalence G).trans (x := (P.β, P.γ)) (y := (Q.β, Q.γ)) (z := (S.β, S.γ)) h h'⟩

theorem pol_eq_of_rel {P Q : DPair G} (h : P.Rel Q) : Q.pol = P.pol :=
  pairCongruent_minpoly (a := (P.β, P.γ)) (b := (Q.β, Q.γ)) h

theorem mk_eq_iff (P Q : DPair G) : Quot.mk (DPair.Rel (G := G)) P = Quot.mk _ Q ↔ P.Rel Q :=
  ⟨fun h => (rel_equivalence G).eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩

theorem rel_out (P : DPair G) : P.Rel (Quot.out (Quot.mk (DPair.Rel (G := G)) P)) :=
  (mk_eq_iff P _).mp (Quot.out_eq _).symm

end DPair

def DCls (G : HTGroup p) : Type := Quot (DPair.Rel (G := G))

end GlobalTheory.LKDef

#print axioms GlobalTheory.LKDef.DPair.pol_eq_of_rel
#print axioms GlobalTheory.LKDef.DPair.rel_out
