import GaloisForLFunctions.HTGeometry.UniformObservations.PeakIncidence

/-!
# The two factors of the projective maximum

In a coherent system the nonzero maximizing rays are in bijection
with pairs of rays on the two quotient sets. Sharing a factor is a
test of incidence on the original maximum locus. In particular,
testing one sum of representatives suffices to recognize a whole
line. The chosen representatives do not affect the answer.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Projective

open GaloisForLFunctions.HTGeometry

variable {E : Type*} {N : Set (Set E)} {m : E → E → E}
variable (h : Binary.Responds N m)

theorem matrix_smul (a : ℂ) (z : E → ℂ) : h.matrix (a • z) = a • h.matrix z := rfl

theorem matrix_add (z w : E → ℂ) : h.matrix (z + w) = h.matrix z + h.matrix w := rfl

variable [Fintype E]

/-- A choice of vectors, used only to construct the two canonical rays. -/
def factors (p : Point N) :
    {v : (h.roles.L → ℂ) × (h.roles.R → ℂ) //
      v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ h.matrix p.val.rep = criticalHorizonSegreTensor v.1 v.2} :=
  Classical.choice (by
    obtain ⟨a,b,u,v,g,_⟩ := h.peak_lines p.val.rep_nonzero (maximal p)
    exact ⟨⟨(a,b),u,v,g⟩⟩)

def labels (p : Point N) : Ray h.roles.L × Ray h.roles.R :=
  (Projectivization.mk ℂ _ (factors h p).property.1,
    Projectivization.mk ℂ _ (factors h p).property.2.1)

theorem labels_eq (p : Point N) {a : h.roles.L → ℂ} {b : h.roles.R → ℂ}
    (na : a ≠ 0) (nb : b ≠ 0) {c : ℂ}
    (e : h.matrix p.val.rep = c • criticalHorizonSegreTensor a b) :
    labels h p = (Projectivization.mk ℂ a na,Projectivization.mk ℂ b nb) := by
  have f := (factors h p).property
  have k := same_factors f.1 f.2.1 na nb (f.2.2.symm.trans e)
  exact Prod.ext k.1 k.2

theorem labels_injective : Function.Injective (labels h) := by
  intro p q e
  obtain ⟨l,r⟩ := Prod.mk.inj e
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp l
  obtain ⟨b,hb⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp r
  apply Subtype.ext
  change p.val = q.val
  have eq : (a*b) • q.val.rep = p.val.rep := by
    apply h.matrix_injective
    rw [matrix_smul,(factors h p).property.2.2,(factors h q).property.2.2,← ha,← hb,
      criticalHorizonSegreTensor_smul_left,criticalHorizonSegreTensor_smul_right,mul_smul]
  exact p.val.mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' ℂ _ _
    p.val.rep_nonzero q.val.rep_nonzero).mpr ⟨a*b,eq⟩).trans q.val.mk_rep)

theorem labels_onto : Function.Surjective (labels h) := by
  rintro ⟨a,b⟩
  obtain ⟨z,g⟩ := h.matrix_onto (criticalHorizonSegreTensor a.rep b.rep)
  have nz : z ≠ 0 := by
    intro f
    rw [f,h.matrix_zero] at g
    exact ((criticalHorizonSegreTensor_eq_zero_iff _ _).mp g.symm).elim
      a.rep_nonzero b.rep_nonzero
  have peak (r : ℂ) : Peak N (r • z) := by
    apply (h.peak_iff _).mpr
    exact ⟨r • a.rep,b.rep,by rw [matrix_smul,g,criticalHorizonSegreTensor_smul_left]⟩
  obtain ⟨r,u⟩ := rep_scale nz
  refine ⟨point nz peak,?_⟩
  have eq : h.matrix (point nz peak).val.rep = r • criticalHorizonSegreTensor a.rep b.rep := by
    change h.matrix (Projectivization.mk ℂ z nz).rep = _
    rw [← u,matrix_smul,g]
  rw [labels_eq h _ a.rep_nonzero b.rep_nonzero eq,a.mk_rep,b.mk_rep]

def chart : Point N ≃ Ray h.roles.L × Ray h.roles.R :=
  Equiv.ofBijective (labels h) ⟨labels_injective h,labels_onto h⟩

include h in
theorem sum_test (p q : Point N) :
    Touch (family N) p q ↔ Peak N (p.val.rep + q.val.rep) := by
  rw [touches,joins]
  constructor
  · intro g
    simpa only [one_smul] using g 1 1
  · intro g a b
    have u := (factors h p).property
    have v := (factors h q).property
    rw [h.peak_iff,matrix_add,u.2.2,v.2.2] at g
    rw [h.peak_iff,matrix_add,matrix_smul,matrix_smul,u.2.2,v.2.2]
    exact (line_iff u.1 u.2.1 v.1 v.2.1).mp g a b

/-- The incidence relation recovers equality of one unnamed factor. -/
theorem touch_chart (p q : Point N) : Touch (family N) p q ↔
    (chart h p).1 = (chart h q).1 ∨ (chart h p).2 = (chart h q).2 := by
  have u := (factors h p).property
  have v := (factors h q).property
  constructor
  · rw [sum_test h,h.peak_iff,matrix_add,u.2.2,v.2.2]
    exact factor_agreement u.1 u.2.1 v.1 v.2.1
  · intro t
    rw [touches]
    intro a b
    rw [h.peak_iff,matrix_add,matrix_smul,matrix_smul,u.2.2,v.2.2]
    exact combination u.1 u.2.1 v.1 v.2.1 t a b

#print axioms labels_eq
#print axioms labels_injective
#print axioms labels_onto
#print axioms sum_test
#print axioms touch_chart

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Projective
