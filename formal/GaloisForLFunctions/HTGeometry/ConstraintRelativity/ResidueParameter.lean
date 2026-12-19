import GaloisForLFunctions.HTGeometry.ConstraintRelativity.LargestOrder
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The parameter space over a residue field

If the first contact is maximal and the annihilator of the second
contact lies in it, the fibre is indexed by scalars q with 1 + cq ≠ 0
in the residue field. Zero indexes the largest law. The sole potential
omitted value records the failure of the outer projection.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

abbrev residue (a : R) := R ⧸ Ideal.span {a}
abbrev reduce (a : R) := Ideal.Quotient.mk (Ideal.span {a})

def Index (a c : R) := {q : residue a // 1 + reduce a c * q ≠ 0}

/-- The annihilator condition includes the domain case with nonzero contact. -/
def Separated (a c : R) := ∀ v, a*c*v = 0 → v ∈ Ideal.span {a}

theorem separated_domain [IsDomain R] (e : a*c ≠ 0) : Separated a c := by
  intro v hv
  rw [(mul_eq_zero.mp hv).resolve_left e]
  exact Submodule.zero_mem _

variable (ha : (Ideal.span {a}).IsMaximal) (hc : Separated a c)

include ha hc in
theorem valid_index (q : Index a c) (hq : q.val ≠ 0) :
    Valid a c (Ideal.span {a}) (Quotient.out q.val) := by
  letI := ha
  letI := Ideal.Quotient.field (Ideal.span {a})
  refine ⟨Ideal.subset_span (Set.mem_singleton _),hc,unit_iff.mpr ?_,unit_iff.mpr ?_⟩
  · rw [Ideal.Quotient.mk_out]
    exact IsUnit.mk0 _ hq
  rw [map_add,map_mul,map_one,Ideal.Quotient.mk_out]
  exact IsUnit.mk0 _ q.property

open scoped Classical in
def indexedLaw (q : Index a c) : Subalgebra R (Fin 3 → R) :=
  if h : q.val = 0 then law (valid_top a c 0) else law (valid_index ha hc q h)

theorem indexed_pairs (q : Index a c) : Pairs a c (indexedLaw ha hc q) := by
  unfold indexedLaw
  split <;> exact law_pairs _

theorem indexed_triple (q : Index a c) (x u v : R) :
    triple a c x u v ∈ indexedLaw ha hc q ↔
      q.val = 0 ∨ reduce a v = q.val * reduce a u := by
  unfold indexedLaw
  split
  · rename_i h
    rw [law_triple]
    exact ⟨fun _ => .inl h,fun _ => by trivial⟩
  · rename_i h
    rw [law_triple,or_iff_right h,← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,
      Ideal.Quotient.mk_out,sub_eq_zero]

theorem indexed_injective : Function.Injective (indexedLaw ha hc) := by
  intro q t he
  have h (v : R) : (q.val = 0 ∨ reduce a v = q.val) ↔
      (t.val = 0 ∨ reduce a v = t.val) := by
    have hp := indexed_triple ha hc q 0 1 v
    rw [he,indexed_triple, map_one,mul_one,mul_one] at hp
    exact hp.symm
  have hz : q.val = 0 ↔ t.val = 0 := by
    simpa only [map_zero, or_self,eq_comm (a := (0 : residue a))] using h 0
  apply Subtype.ext
  by_cases hq : q.val = 0
  · exact hq.trans (hz.mp hq).symm
  have hh := h (Quotient.out q.val)
  have e : reduce a (Quotient.out q.val) = q.val := Ideal.Quotient.mk_out _
  exact e.symm.trans ((hh.mp (.inr e)).resolve_left (mt hz.mpr hq))

end
end HTGeometry.ConstraintRelativity.ThreeBranches
