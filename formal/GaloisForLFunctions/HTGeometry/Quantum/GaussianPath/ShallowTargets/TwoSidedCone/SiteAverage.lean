import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.UntouchedSites.ErrorLaw.SizeCertificate
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ShallowTargets.BallisticWindows.MajoranaChain
import GaloisForLFunctions.HTGeometry.SiteSupportedEvolutionFactorization
import GaloisForLFunctions.HTGeometry.NearestNeighborPathSpectrumRealRelationEscape

/-!
# The site average and the part of an operator acting at one site

For a site v of a register of qubits put D_a X = (X + σ^a_v X σ^a_v)/2 and
τ_v = D_0 ∘ D_2, the average of X over the Pauli matrices of v (half the
partial trace over v, tensored with the identity). Its complement
Δ_v = 1 - τ_v is the part of X acting at v.

* τ_v is contractive and fixes the operators commuting with the Pauli matrices
  of v; hence ‖Δ_v X‖ ≤ 2‖X‖, and Δ_v X = 0 when X acts off v.
* Δ_v (W σ^b_v) = W σ^b_v when W commutes with the Pauli matrices of v.
* τ_v X commutes with the Pauli matrices of v. An operator commuting with the
  Pauli matrices of every site outside T acts on T (its Pauli expansion has no
  word leaving T), so τ_v removes v from the support of X.

Consequently, if X and Y commute and act on sets meeting only at v, their
active parts commute: [Δ_v X, Δ_v Y] = 0.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
open UntouchedSites
noncomputable section

private abbrev Reg (K : ℕ) := Matrix (Fin K → Bool) (Fin K → Bool) ℂ
local instance (K : ℕ) : CStarAlgebra (Reg K) where
variable {K : ℕ}

section Support

/-- A Pauli matrix of the site w acts on {w}. -/
theorem spin_supported (w : Fin K) (a : Fin 3) : IsSiteSupported {w} (spin w a) :=
  finitePauliMatrix_isSiteSupported_of_eq_none _ _ fun u hu => by
    have hne : u ≠ w := by simpa using hu
    simp [siteLabel, hne]

theorem norm_spin (v : Fin K) (a : Fin 3) : ‖spin v a‖ = 1 := norm_finitePauliMatrix _

/-- An operator acting on S commutes with the Pauli matrices of the sites off S. -/
theorem commute_spin_of_not_mem {S : Finset (Fin K)} {X : Reg K} (hX : IsSiteSupported S X)
    {w : Fin K} (hw : w ∉ S) (a : Fin 3) : Commute X (spin w a) :=
  commute_of_isSiteSupported_disjoint (Finset.disjoint_singleton_right.mpr hw) hX
    (spin_supported w a)

private theorem supported_smul {S : Finset (Fin K)} {X : Reg K} (c : ℂ)
    (hX : IsSiteSupported S X) : IsSiteSupported S (c • X) :=
  ⟨fun x y hxy => by rw [Matrix.smul_apply, hX.1 x y hxy, smul_zero],
    fun x y x' y' h₁ h₂ h₃ h₄ => by
      rw [Matrix.smul_apply, Matrix.smul_apply, hX.2 x y x' y' h₁ h₂ h₃ h₄]⟩

/-- **Commutant of the single-site Pauli matrices.** An operator commuting with
the Pauli matrices of every site outside T acts on T: its Pauli coefficients
vanish on the words with a letter outside T. -/
theorem isSiteSupported_of_commute {T : Finset (Fin K)} {X : Reg K}
    (h : ∀ w, w ∉ T → ∀ a, Commute X (spin w a)) : IsSiteSupported T X := by
  classical
  rw [← sum_pauliCoeff_smul X]
  refine Finset.sum_induction _ (IsSiteSupported T) (fun _ _ h₁ h₂ => h₁.add h₂)
    (IsSiteSupported.zero T) fun W _ => ?_
  by_cases hW : ∀ w, w ∉ T → W w = none
  · exact supported_smul _ (finitePauliMatrix_isSiteSupported_of_eq_none T W hW)
  · push Not at hW
    obtain ⟨w, hwT, hWw⟩ := hW
    rw [ErrorLaw.pauliCoeff_eq_zero_of_commute (h w hwT) hWw, zero_smul]
    exact IsSiteSupported.zero T

end Support

section Average

/-- Half the sum of X and its conjugate by σ^a_v. -/
def siteDephase (v : Fin K) (a : Fin 3) : Reg K →ₗ[ℂ] Reg K where
  toFun X := (1/2:ℂ) • (X + spin v a * X * spin v a)
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c X := by
    rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm]

/-- The average of X over the Pauli matrices of the site v. -/
def siteAverage (v : Fin K) : Reg K →ₗ[ℂ] Reg K := (siteDephase v 0).comp (siteDephase v 2)

/-- The part of X acting at the site v. -/
def siteActive (v : Fin K) : Reg K →ₗ[ℂ] Reg K := LinearMap.id - siteAverage v

theorem siteDephase_apply (v : Fin K) (a : Fin 3) (X : Reg K) :
    siteDephase v a X = (1/2:ℂ) • (X + spin v a * X * spin v a) := rfl

theorem siteAverage_apply (v : Fin K) (X : Reg K) :
    siteAverage v X = siteDephase v 0 (siteDephase v 2 X) := rfl

theorem siteActive_apply (v : Fin K) (X : Reg K) : siteActive v X = X - siteAverage v X := rfl

theorem siteDephase_of_commute {v : Fin K} {a : Fin 3} {X : Reg K} (h : Commute X (spin v a)) :
    siteDephase v a X = X := by
  rw [siteDephase_apply, ← h.eq, mul_assoc, spin_sq, mul_one, ← two_smul ℂ X, smul_smul]
  norm_num

theorem siteDephase_mul_left {v : Fin K} {a : Fin 3} {W : Reg K} (h : Commute W (spin v a))
    (Y : Reg K) : siteDephase v a (W * Y) = W * siteDephase v a Y := by
  have e : spin v a * (W * Y) * spin v a = W * (spin v a * Y * spin v a) := by
    rw [← mul_assoc (spin v a) W Y, ← h.eq]
    simp only [mul_assoc]
  rw [siteDephase_apply, siteDephase_apply, e, ← Matrix.mul_add, Matrix.mul_smul]

/-- A different Pauli matrix of the site is averaged out. -/
theorem siteDephase_spin_of_ne (v : Fin K) {a b : Fin 3} (hab : a ≠ b) :
    siteDephase v a (spin v b) = 0 := by
  rw [siteDephase_apply, spin_anti v hab, neg_mul, mul_assoc, spin_sq, mul_one, add_neg_cancel,
    smul_zero]

theorem siteAverage_spin (v : Fin K) (b : Fin 3) : siteAverage v (spin v b) = 0 := by
  rw [siteAverage_apply]
  by_cases hb : b = 2
  · subst hb
    rw [siteDephase_of_commute (Commute.refl _), siteDephase_spin_of_ne v (by decide)]
  · rw [siteDephase_spin_of_ne v (Ne.symm hb), map_zero]

theorem siteAverage_of_commute {v : Fin K} {X : Reg K} (h0 : Commute X (spin v 0))
    (h2 : Commute X (spin v 2)) : siteAverage v X = X := by
  rw [siteAverage_apply, siteDephase_of_commute h2, siteDephase_of_commute h0]

theorem siteActive_of_commute {v : Fin K} {X : Reg K} (h0 : Commute X (spin v 0))
    (h2 : Commute X (spin v 2)) : siteActive v X = 0 := by
  rw [siteActive_apply, siteAverage_of_commute h0 h2, sub_self]

/-- An operator acting off v has no active part at v. -/
theorem siteActive_of_supported {S : Finset (Fin K)} {X : Reg K} (hX : IsSiteSupported S X)
    {v : Fin K} (hv : v ∉ S) : siteActive v X = 0 :=
  siteActive_of_commute (commute_spin_of_not_mem hX hv 0) (commute_spin_of_not_mem hX hv 2)

/-- **The active part of a frontier word.** If W commutes with the Pauli
matrices of v, then W σ^b_v is entirely active at v. -/
theorem siteActive_mul_spin {v : Fin K} {W : Reg K} (h0 : Commute W (spin v 0))
    (h2 : Commute W (spin v 2)) (b : Fin 3) : siteActive v (W * spin v b) = W * spin v b := by
  rw [siteActive_apply, siteAverage_apply, siteDephase_mul_left h2, siteDephase_mul_left h0,
    ← siteAverage_apply, siteAverage_spin, mul_zero, sub_zero]

theorem norm_siteDephase_le (v : Fin K) (a : Fin 3) (X : Reg K) :
    ‖siteDephase v a X‖ ≤ ‖X‖ := by
  rw [siteDephase_apply, norm_smul]
  have h1 : ‖spin v a * X * spin v a‖ ≤ ‖X‖ := by
    have h := (norm_mul_le (spin v a * X) (spin v a)).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    rwa [norm_spin, one_mul, mul_one] at h
  have h2 := norm_add_le X (spin v a * X * spin v a)
  have h3 : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  rw [h3]
  linarith only [h1, h2]

theorem norm_siteAverage_le (v : Fin K) (X : Reg K) : ‖siteAverage v X‖ ≤ ‖X‖ :=
  (norm_siteDephase_le v 0 _).trans (norm_siteDephase_le v 2 X)

theorem norm_siteActive_le (v : Fin K) (X : Reg K) : ‖siteActive v X‖ ≤ 2*‖X‖ := by
  rw [siteActive_apply]
  have h := norm_sub_le X (siteAverage v X)
  linarith only [h, norm_siteAverage_le v X]

end Average

section Commutant

theorem commute_siteDephase_self (v : Fin K) (a : Fin 3) (X : Reg K) :
    Commute (siteDephase v a X) (spin v a) := by
  rw [siteDephase_apply]
  refine Commute.smul_left ?_ _
  have hs := spin_sq v a
  show (X + spin v a * X * spin v a) * spin v a = spin v a * (X + spin v a * X * spin v a)
  calc (X + spin v a * X * spin v a) * spin v a
      = X * spin v a + spin v a * X * (spin v a * spin v a) := by noncomm_ring
    _ = spin v a * X + (spin v a * spin v a) * X * spin v a := by
      rw [hs, mul_one, one_mul, add_comm]
    _ = spin v a * (X + spin v a * X * spin v a) := by noncomm_ring

/-- Conjugation by σ^a preserves commuting with σ^b, b ≠ a: two anticommutations
cancel. -/
theorem commute_siteDephase_of_anti {v : Fin K} {a b : Fin 3} (hab : a ≠ b) {Y : Reg K}
    (h : Commute Y (spin v b)) : Commute (siteDephase v a Y) (spin v b) := by
  rw [siteDephase_apply]
  refine Commute.smul_left (h.add_left ?_) _
  show spin v a * Y * spin v a * spin v b = spin v b * (spin v a * Y * spin v a)
  calc spin v a * Y * spin v a * spin v b = spin v a * Y * (spin v a * spin v b) := by
        rw [mul_assoc]
    _ = -(spin v a * (Y * spin v b) * spin v a) := by
        rw [spin_anti v hab]
        noncomm_ring
    _ = -(spin v a * spin v b * Y * spin v a) := by
        rw [h.eq]
        noncomm_ring
    _ = spin v b * (spin v a * Y * spin v a) := by
        rw [spin_anti v hab]
        noncomm_ring

theorem commute_siteDephase_of_commute {v : Fin K} {a : Fin 3} {Y Q : Reg K}
    (hY : Commute Y Q) (hs : Commute (spin v a) Q) : Commute (siteDephase v a Y) Q := by
  rw [siteDephase_apply]
  exact Commute.smul_left (hY.add_left ((hs.mul_left hY).mul_left hs)) _

/-- The site average commutes with the Pauli matrices of its site. -/
theorem commute_siteAverage_spin (v : Fin K) (X : Reg K) (b : Fin 3) :
    Commute (siteAverage v X) (spin v b) := by
  have h0 : Commute (siteAverage v X) (spin v 0) := commute_siteDephase_self v 0 _
  have h2 : Commute (siteAverage v X) (spin v 2) :=
    commute_siteDephase_of_anti (by decide) (commute_siteDephase_self v 2 X)
  have e1 : (2:Fin 3)+1 = 0 := by decide
  have e2 : (2:Fin 3)+2 = 1 := by decide
  have h1 := commute_third (v := v) 2 h2 (by rw [e1]; exact h0)
  rw [e2] at h1
  fin_cases b
  · exact h0
  · exact h1
  · exact h2

theorem commute_siteAverage_of_ne {v w : Fin K} (hw : w ≠ v) {X : Reg K} {a : Fin 3}
    (h : Commute X (spin w a)) : Commute (siteAverage v X) (spin w a) :=
  commute_siteDephase_of_commute (commute_siteDephase_of_commute h (spin_comm (Ne.symm hw) 2 a))
    (spin_comm (Ne.symm hw) 0 a)

/-- **The site average removes its site from the support.** -/
theorem isSiteSupported_siteAverage {S : Finset (Fin K)} {X : Reg K} (hX : IsSiteSupported S X)
    (v : Fin K) : IsSiteSupported (S.erase v) (siteAverage v X) :=
  isSiteSupported_of_commute fun w hw a => by
    by_cases hwv : w = v
    · subst hwv
      exact commute_siteAverage_spin w X a
    · exact commute_siteAverage_of_ne hwv
        (commute_spin_of_not_mem hX (fun hS => hw (Finset.mem_erase.mpr ⟨hwv, hS⟩)) a)

/-- **Active parts at a common site commute.** If X and Y commute and act on
sets meeting only at v, then [Δ_v X, Δ_v Y] = 0. -/
theorem commute_siteActive {S T : Finset (Fin K)} {X Y : Reg K} (hX : IsSiteSupported S X)
    (hY : IsSiteSupported T Y) {v : Fin K} (hST : ∀ w ∈ S, w ∈ T → w = v)
    (hXY : Commute X Y) : Commute (siteActive v X) (siteActive v Y) := by
  have d1 : Disjoint S (T.erase v) := Finset.disjoint_left.mpr fun w hS hT =>
    (Finset.mem_erase.mp hT).1 (hST w hS (Finset.mem_erase.mp hT).2)
  have d2 : Disjoint (S.erase v) T := Finset.disjoint_left.mpr fun w hS hT =>
    (Finset.mem_erase.mp hS).1 (hST w (Finset.mem_erase.mp hS).2 hT)
  have d3 : Disjoint (S.erase v) (T.erase v) := Finset.disjoint_left.mpr fun w hS hT =>
    (Finset.mem_erase.mp hS).1 (hST w (Finset.mem_erase.mp hS).2 (Finset.mem_erase.mp hT).2)
  have hX' := isSiteSupported_siteAverage hX v
  have hY' := isSiteSupported_siteAverage hY v
  rw [siteActive_apply, siteActive_apply]
  exact (hXY.sub_right (commute_of_isSiteSupported_disjoint d1 hX hY')).sub_left
    ((commute_of_isSiteSupported_disjoint d2 hX' hY).sub_right
      (commute_of_isSiteSupported_disjoint d3 hX' hY'))

end Commutant

#print axioms isSiteSupported_of_commute
#print axioms commute_siteActive
#print axioms siteActive_mul_spin
end
end GaloisForLFunctions.HTGeometry.ShallowTargets.TwoSidedCone
