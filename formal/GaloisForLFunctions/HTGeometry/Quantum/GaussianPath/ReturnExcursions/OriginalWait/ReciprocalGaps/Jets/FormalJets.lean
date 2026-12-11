import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.LinearPencil

/-! # Formal differential numerators for reciprocal gaps of two simple roots -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open MvPolynomial
open scoped Classical
variable {I R : Type*} [DecidableEq I] [CommRing R]
abbrev PairPoly (I R : Type*) [CommRing R] := MvPolynomial (Option (Option I)) R

/-- The inner distinguished variable is the fixed anchor, the outer variable its partner. -/
def anchor (p : MvPolynomial (Option I) R) : PairPoly I R := rename some p
def partner (p : MvPolynomial (Option I) R) : PairPoly I R := rename (Option.map some) p
def gap : PairPoly I R := X (some none)-X none

/-- Common Jacobian of the independent equations for the two roots. -/
def jac (p : MvPolynomial (Option I) R) : PairPoly I R :=
  anchor (pderiv none p)*partner (pderiv none p)

def divisor (p : MvPolynomial (Option I) R) := gap*jac p

/-- Multiplication by both root partials clears implicit differentiation along the family. -/
def tangent (p : MvPolynomial (Option I) R) (i : I) (F : PairPoly I R) :=
  jac p*pderiv (some (some i)) F-
    anchor (pderiv (some i) p)*partner (pderiv none p)*pderiv (some none) F-
    partner (pderiv (some i) p)*anchor (pderiv none p)*pderiv none F

/-- At simple distinct roots the denominator for order h is the divisor to power 1+2h. -/
def jet (p : MvPolynomial (Option I) R) : List I → PairPoly I R
  | [] => jac p
  | i::w => gap*(tangent p i (jet p w)*divisor p-
      (1+2*w.length:ℕ) • (jet p w*tangent p i (divisor p)))

/-- Rows vanish on the anchor column and have the same nonzero clearing factor on each partner. -/
def padded (p : MvPolynomial (Option I) R) (K : ℕ) (w : List I) :=
  gap*jet p w*(divisor p)^(2*(K-w.length))

/-- One step of the reciprocal-jet quotient rule, valid at each simple pair. -/
theorem clear_step (g d b u m v : ℂ) (e : ℕ) (hg : g≠0) (hd : d≠0)
    (hm : m=g*d) :
    g*(u*m-(e:ℂ)*b*v)/m^(e+2) =
      ((u/d)*m^e-b*((e:ℂ)*m^(e-1)*(v/d)))/(m^e)^2 := by
  subst m
  cases e with
  | zero => simp; field_simp [hg,hd]
  | succ e =>
    simp only [Nat.succ_sub_one,Nat.cast_succ]
    field_simp [hg,hd]
    ring

#print axioms clear_step
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open SpectralJets MvPolynomial
variable {I R : Type*} [DecidableEq I] [CommRing R] [Nontrivial R]

omit [DecidableEq I] in
private theorem gap_degree : (gap : PairPoly I R).totalDegree ≤ 1 := by
  simpa only [gap,totalDegree_X,sup_idem] using totalDegree_sub (X (some none) : PairPoly I R) (X none)

omit [DecidableEq I] [Nontrivial R] in
private theorem root_partials (p : MvPolynomial (Option I) R) (i : Option I) :
    (anchor (pderiv i p)).totalDegree ≤ p.totalDegree ∧ (partner (pderiv i p)).totalDegree ≤ p.totalDegree :=
  ⟨(totalDegree_rename_le _ _).trans (totalDegree_partial_le _ _),
    (totalDegree_rename_le _ _).trans (totalDegree_partial_le _ _)⟩

omit [DecidableEq I] [Nontrivial R] in
private theorem jac_degree (p : MvPolynomial (Option I) R) : (jac p).totalDegree ≤ 2*p.totalDegree := by
  have h := root_partials p none
  exact (totalDegree_mul _ _).trans (by omega)

private theorem divisor_degree (p : MvPolynomial (Option I) R) : (divisor p).totalDegree ≤ 1+2*p.totalDegree :=
  (totalDegree_mul _ _).trans (Nat.add_le_add gap_degree (jac_degree p))

theorem tangent_degree (p : MvPolynomial (Option I) R) (i : I) (F : PairPoly I R) :
    (Jets.tangent p i F).totalDegree ≤ 2*p.totalDegree+F.totalDegree := by
  have h₀ := root_partials p none
  have hᵢ := root_partials p (some i)
  apply (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · apply (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (Nat.add_le_add (jac_degree p) (totalDegree_partial_le _ _))
    · have h := totalDegree_mul (anchor (pderiv (some i) p)) (partner (pderiv none p))
      have h' := totalDegree_partial_le (some none) F
      exact (totalDegree_mul _ _).trans (by omega)
  · have h := totalDegree_mul (partner (pderiv (some i) p)) (anchor (pderiv none p))
    have h' := totalDegree_partial_le none F
    exact (totalDegree_mul _ _).trans (by omega)

/-- Two implicit branches cost at most 4 deg(p)+2 per coordinate derivative. -/
theorem jet_degree (p : MvPolynomial (Option I) R) (w : List I) :
    (jet p w).totalDegree ≤ 2*p.totalDegree+w.length*(4*p.totalDegree+2) := by
  induction w with
  | nil => simpa only [jet,List.length_nil,Nat.zero_mul,Nat.add_zero] using jac_degree p
  | cons i w ih =>
    have h₁ := tangent_degree p i (jet p w)
    have h₂ := divisor_degree p
    have h₃ := tangent_degree p i (divisor p)
    have h₄ := totalDegree_mul (Jets.tangent p i (jet p w)) (divisor p)
    have h₅ := totalDegree_mul (jet p w) (Jets.tangent p i (divisor p))
    have h₆ := totalDegree_smul_le (1+2*w.length) (jet p w*Jets.tangent p i (divisor p))
    let V := Jets.tangent p i (jet p w)*divisor p-(1+2*w.length) • (jet p w*Jets.tangent p i (divisor p))
    have hV := totalDegree_sub (Jets.tangent p i (jet p w)*divisor p)
      ((1+2*w.length) • (jet p w*Jets.tangent p i (divisor p)))
    have hgap := gap_degree (I:=I) (R:=R)
    change (gap*V).totalDegree ≤ _
    apply (totalDegree_mul _ _).trans
    dsimp only [V]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem padded_degree (p : MvPolynomial (Option I) R) {K : ℕ} (w : List I) (hw : w.length ≤ K) :
    (padded p K w).totalDegree ≤ 1+2*p.totalDegree+K*(4*p.totalDegree+2) := by
  have h₁ := (totalDegree_mul (gap : PairPoly I R) (jet p w)).trans (Nat.add_le_add gap_degree (jet_degree p w))
  have h₂ := (totalDegree_pow (divisor p) (2*(K-w.length))).trans
    (Nat.mul_le_mul_left _ (divisor_degree p))
  apply (totalDegree_mul _ _).trans ((Nat.add_le_add h₁ h₂).trans ?_)
  have hid : 2*(K-w.length)*(1+2*p.totalDegree)=(K-w.length)*(4*p.totalDegree+2) := by ring
  rw [hid]
  have hs := congrArg (fun z : ℕ => z*(4*p.totalDegree+2)) (show w.length+(K-w.length)=K by omega)
  rw [Nat.add_mul] at hs
  omega

#print axioms padded_degree
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open MvPolynomial
variable {I R S : Type*} [DecidableEq I] [CommRing R] [CommRing S]

omit [DecidableEq I] in
private theorem map_gap (φ : R→+*S) : map φ (gap : PairPoly I R)=gap := by
  simp only [gap,map_sub,map_X]

omit [DecidableEq I] in
private theorem map_jac (φ : R→+*S) (p : MvPolynomial (Option I) R) :
    map φ (jac p)=jac (map φ p) := by
  simp only [jac,anchor,partner,map_mul,map_rename,pderiv_map]

private theorem map_divisor (φ : R→+*S) (p : MvPolynomial (Option I) R) :
    map φ (divisor p)=divisor (map φ p) := by simp only [divisor,map_mul,map_gap,map_jac]

private theorem map_tangent (φ : R→+*S) (p : MvPolynomial (Option I) R) (i : I) (F : PairPoly I R) :
    map φ (Jets.tangent p i F)=Jets.tangent (map φ p) i (map φ F) := by
  simp only [Jets.tangent,anchor,partner,map_mul,map_sub,map_jac,map_rename,pderiv_map]

/-- The integral numerator can be evaluated after extending the coefficient ring. -/
theorem jet_map (φ : R→+*S) (p : MvPolynomial (Option I) R) (w : List I) :
    map φ (jet p w)=jet (map φ p) w := by
  induction w with
  | nil => exact map_jac φ p
  | cons i w ih =>
    simp only [jet,map_mul,map_sub,map_nsmul,map_gap,map_tangent,map_divisor,ih]

theorem padded_map (φ : R→+*S) (p : MvPolynomial (Option I) R) (K : ℕ) (w : List I) :
    map φ (padded p K w)=padded (map φ p) K w := by
  simp only [padded,map_mul,map_pow,map_gap,map_divisor,jet_map]

#print axioms padded_map
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
