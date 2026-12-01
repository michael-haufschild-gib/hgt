import GaloisForLFunctions.WindowedLandauTheory.Development.AutomorphicArithmetic.Foundations.LocalLanglands.LocalIntegralMatrices
import Mathlib.Algebra.Group.Pi.Units

/-! A uniformizer gives diagonal coordinates for the Cartan decomposition
over any nonarchimedean local field. A single power clears the denominators
of a finite family of entries. -/

noncomputable section

open Matrix ValuativeRel WithZero
open WindowedLandauTheory.UG WindowedLandauTheory.UG.P
open scoped ValuativeRel WithZero

namespace GlobalTheory.GLp

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private abbrev intValue := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K

def localUniformizer : K :=
  (valuation_surjective ((intValue K).symm (exp (-1 : ℤ)))).choose

theorem intValue_localUniformizer : intValue K (valuation K (localUniformizer K)) = exp (-1 : ℤ) := by
  rw [show valuation K (localUniformizer K) = (intValue K).symm (exp (-1 : ℤ)) from
    (valuation_surjective ((intValue K).symm (exp (-1 : ℤ)))).choose_spec, OrderMonoidIso.apply_symm_apply]

theorem localUniformizer_ne_zero : localUniformizer K ≠ 0 := by
  intro h
  have hz := intValue_localUniformizer K
  rw [h, map_zero, map_zero] at hz
  exact (WithZero.exp_ne_zero hz.symm).elim

theorem val_localUniformizer_lt_one : valuation K (localUniformizer K) < 1 := by
  apply (intValue K).strictMono.lt_iff_lt.mp
  rw [intValue_localUniformizer, map_one, ← exp_zero, exp_lt_exp]
  exact neg_lt_zero.mpr Int.one_pos

theorem val_eq_localUniformizer_zpow {x : K} (hx : x ≠ 0) :
    ∃ a : ℤ, valuation K x = valuation K (localUniformizer K) ^ a := by
  let e := intValue K
  let b := log (e (valuation K x))
  have hne : e (valuation K x) ≠ 0 := by
    intro h
    exact hx ((valuation K).zero_iff.mp (e.injective (h.trans (map_zero e).symm)))
  refine ⟨-b, e.injective ?_⟩
  rw [map_zpow₀]
  change e (valuation K x) = (e (valuation K (localUniformizer K))) ^ (-b)
  rw [intValue_localUniformizer, ← WithZero.exp_zsmul]
  have hz : (-b) • (-1 : ℤ) = b := by simp
  rw [hz]
  exact (exp_log hne).symm

theorem exists_uniformizer_pow_mul_integral {ι : Type*} [Fintype ι] (x : ι → K) :
    ∃ t : ℕ, ∀ i, (localUniformizer K ^ t * x i) ∈ 𝒪[K] := by
  classical
  have he (i : ι) : ∃ a : ℤ, x i = 0 ∨ valuation K (x i) = valuation K (localUniformizer K) ^ a := by
    rcases eq_or_ne (x i) 0 with h | h
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨a, ha⟩ := val_eq_localUniformizer_zpow K h
      exact ⟨a, Or.inr ha⟩
  choose a ha using he
  let t := Finset.univ.sup fun i => (-a i).toNat
  refine ⟨t, fun i => ?_⟩
  change valuation K (localUniformizer K ^ t * x i) ≤ 1
  rcases ha i with h | h
  · rw [h, mul_zero, map_zero]; exact zero_le'
  have hle : (-a i).toNat ≤ t := Finset.le_sup (f := fun j => (-a j).toNat) (Finset.mem_univ i)
  have hδ : valuation K (localUniformizer K) ≠ 0 := (valuation K).ne_zero_iff.mpr (localUniformizer_ne_zero K)
  rw [map_mul, map_pow, h, ← zpow_natCast, ← zpow_add₀ hδ]
  lift ((t : ℤ) + a i) to ℕ using (by omega) with m hm
  rw [zpow_natCast]
  exact pow_le_one' (val_localUniformizer_lt_one K).le _

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Diagonal matrix with the specified integral exponents of the uniformizer. -/
def localDiagPow (a : n → ℤ) : GL n K :=
  Units.map (Matrix.diagonalRingHom n K).toMonoidHom
    ((MulEquiv.piUnits (M := fun _ : n => K)).symm
      (fun i => Units.mk0 (localUniformizer K) (localUniformizer_ne_zero K) ^ a i))

theorem localDiagPow_val (a : n → ℤ) :
    (localDiagPow K a).val = Matrix.diagonal (fun i => localUniformizer K ^ a i) := by
  apply congrArg Matrix.diagonal
  funext i
  exact Units.val_zpow_eq_zpow_val _ _

theorem localDiagPow_add (a b : n → ℤ) :
    localDiagPow K (a + b) = localDiagPow K a * localDiagPow K b := by
  apply Units.ext
  rw [Units.val_mul, localDiagPow_val, localDiagPow_val, localDiagPow_val, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  exact zpow_add₀ (localUniformizer_ne_zero K) _ _

theorem localDiagPow_neg (a : n → ℤ) : localDiagPow K (-a) = (localDiagPow K a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← localDiagPow_add, neg_add_cancel]
  apply Units.ext
  rw [localDiagPow_val, Units.val_one]
  simp

theorem exists_localCartan {m : ℕ} (g : GL (Fin m) K) :
    ∃ a : Fin m → ℤ, Antitone a ∧
      ∃ k₁ ∈ localIntegralGL K, ∃ k₂ ∈ localIntegralGL K, g = k₁ * localDiagPow K a * k₂ := by
  let O := (valuation K).integer
  obtain ⟨t, ht⟩ := exists_uniformizer_pow_mul_integral K (fun ij : Fin m × Fin m => g.val ij.1 ij.2)
  let z : O := ⟨localUniformizer K ^ t, by
    change valuation K (localUniformizer K ^ t) ≤ 1
    rw [map_pow]
    exact pow_le_one' (val_localUniformizer_lt_one K).le t⟩
  have hz : z ≠ 0 := fun h =>
    pow_ne_zero _ (localUniformizer_ne_zero K) (congrArg Subtype.val h)
  have hMat : (z : K) • g.val ∈ (O.subtype.mapMatrix (m := Fin m)).range :=
    ⟨fun i j => ⟨_, ht (i, j)⟩, Matrix.ext fun _ _ => rfl⟩
  haveI : IsPrincipalIdealRing O := inferInstanceAs (IsPrincipalIdealRing 𝒪[K])
  obtain ⟨a, ha, k₁, hk₁, k₂, hk₂, he⟩ := cartan_decomp_gen O (valuation K)
    (fun _ => Iff.rfl) (localUniformizer K) (localUniformizer_ne_zero K)
    (fun _ => val_eq_localUniformizer_zpow K) g z hz hMat
  rw [localIntegralGL_eq_range]
  exact ⟨a, ha, k₁, hk₁, k₂, hk₂, Units.ext (by
    rw [Units.val_mul, Units.val_mul, localDiagPow_val]; exact he)⟩

end GlobalTheory.GLp

#print axioms GlobalTheory.GLp.exists_localCartan
