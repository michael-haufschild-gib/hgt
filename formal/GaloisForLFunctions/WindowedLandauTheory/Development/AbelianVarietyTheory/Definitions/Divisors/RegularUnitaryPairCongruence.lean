import GaloisForLFunctions.WindowedLandauTheory.Development.AbelianVarietyTheory.Definitions.Divisors.RegularUnitaryPairs

/-! Positive similitude transport is an equivalence relation on
polarizations and regular elements. Inner conjugation preserves
the minimal polynomial. -/

noncomputable section

open GlobalTheory.LKTrip

namespace GlobalTheory.LKMid

variable {p : ℕ} [Fact p.Prime]

def pairCongruent (G : HTGroup p) (a b : G.Cˣ × G.Cˣ) : Prop :=
  ∃ (y : G.Cˣ) (s : ℚ), 0 < s ∧
    (b.1 : G.C) = algebraMap ℚ G.C s * (y * a.1 * sh G y) ∧ b.2 = y * a.2 * y⁻¹

private theorem sh_mul (G : HTGroup p) (a b : G.C) : sh G (a * b) = sh G b * sh G a := by
  simp only [sh, map_mul, MulOpposite.unop_mul]

private theorem sh_mul_sh_inv (G : HTGroup p) (y : G.Cˣ) :
    sh G y * sh G ((y⁻¹ : G.Cˣ) : G.C) = 1 := by
  rw [← sh_mul, Units.inv_mul]
  simp [sh]

theorem pairCongruent_equivalence (G : HTGroup p) : Equivalence (pairCongruent G) := by
  refine ⟨fun a => ?_, fun {a b} h => ?_, fun {a b z} h h' => ?_⟩
  · exact ⟨1, 1, one_pos, by simp [sh], by simp⟩
  · obtain ⟨y, s, hs, hβ, hγ⟩ := h
    refine ⟨y⁻¹, s⁻¹, inv_pos.mpr hs, ?_, ?_⟩
    · rw [hβ]
      simp only [← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, smul_smul,
        inv_mul_cancel₀ hs.ne', one_smul]
      simp only [mul_assoc, Units.inv_mul_cancel_left, sh_mul_sh_inv, mul_one]
      rw [mul_inv_cancel₀ hs.ne', one_smul]
    · rw [hγ]
      group
  · obtain ⟨y, s, hs, hβ, hγ⟩ := h
    obtain ⟨y', s', hs', hβ', hγ'⟩ := h'
    refine ⟨y' * y, s' * s, mul_pos hs' hs, ?_, ?_⟩
    · rw [hβ', hβ, Units.val_mul, sh_mul]
      simp only [← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      rw [mul_comm s s']
    · rw [hγ', hγ]
      group

def Pair.innerAlgEquiv (R : Type) {A : Type} [CommRing R] [Ring A] [Algebra R A]
    (u : Aˣ) : A ≃ₐ[R] A where
  toFun x := (u : A) * x * ((u⁻¹ : Aˣ) : A)
  invFun x := ((u⁻¹ : Aˣ) : A) * x * (u : A)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

theorem pairCongruent_minpoly {G : HTGroup p} {a b : G.Cˣ × G.Cˣ}
    (h : pairCongruent G a b) : minpoly G.F (b.2 : G.C) = minpoly G.F (a.2 : G.C) := by
  obtain ⟨y, s, hs, hβ, hγ⟩ := h
  rw [hγ, Units.val_mul, Units.val_mul]
  exact minpoly.algEquiv_eq (Pair.innerAlgEquiv G.F y) (a.2 : G.C)

namespace Pair

theorem rel_equivalence (G : HTGroup p) : Equivalence (Pair.Rel (G := G)) :=
  ⟨fun P => (pairCongruent_equivalence G).refl (P.β, P.γ),
    fun {P Q} h => (pairCongruent_equivalence G).symm (x := (P.β, P.γ)) (y := (Q.β, Q.γ)) h,
    fun {P Q S} h h' =>
      (pairCongruent_equivalence G).trans (x := (P.β, P.γ)) (y := (Q.β, Q.γ)) (z := (S.β, S.γ)) h h'⟩

theorem pol_eq_of_rel {G : HTGroup p} {P Q : Pair G} (h : P.Rel Q) : Q.pol = P.pol :=
  pairCongruent_minpoly (a := (P.β, P.γ)) (b := (Q.β, Q.γ)) h

theorem mk_eq_iff {G : HTGroup p} (P Q : Pair G) :
    Quot.mk (Pair.Rel (G := G)) P = Quot.mk _ Q ↔ P.Rel Q :=
  ⟨fun h => (rel_equivalence G).eqvGen_iff.mp (Quot.eqvGen_exact h), Quot.sound⟩

end Pair
end GlobalTheory.LKMid

#print axioms GlobalTheory.LKMid.Pair.mk_eq_iff
#print axioms GlobalTheory.LKMid.Pair.pol_eq_of_rel
