import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DifferenceRecovery

/-!
# All joint algebras with these pair images

The ideal and one invertible residue determine the algebra. Inclusion
is ideal containment together with agreement of the residues after
reduction. These tests work also over a base with zero divisors.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

theorem recovered (h : Pairs a c A) (e : triple a c 0 1 r ∈ A) :
    A = law (h.valid e) := by
  ext z
  rw [law_mem]
  constructor
  · intro hz
    obtain ⟨u,v,he⟩ := h.form hz
    exact ⟨_,_,_,he,(congruence e _ _ _).mp (by rw [← he];exact hz)⟩
  rintro ⟨x,u,v,rfl,hv⟩
  exact (congruence e _ _ _).mpr hv

theorem classification : Pairs a c A ↔ ∃ I r, ∃ h : Valid a c I r, A = law h := by
  refine ⟨fun p => ?_,fun ⟨_,_,h,e⟩ => e.symm ▸ law_pairs h⟩
  obtain ⟨r,hr⟩ := p.slope
  exact ⟨_,_,p.valid hr,recovered p hr⟩

theorem corrections_law (h : Valid a c I r) : corrections a c (law h) = I := by
  ext v
  rw [correction,spike_eq,law_triple h,mul_zero,sub_zero]


theorem law_le (h : Valid a c I r) (k : Valid a c J s) :
    law h ≤ law k ↔ I ≤ J ∧ r-s ∈ J := by
  constructor
  · intro he
    constructor
    · rw [← corrections_law h,← corrections_law k]
      exact fun v hv => he (show spike a c v ∈ law h from hv)
    have hr : triple a c 0 1 r ∈ law h :=
      (law_triple h _ _ _).mpr (by rw [mul_one,sub_self];exact I.zero_mem)
    simpa only [mul_one] using (law_triple k _ _ _).mp (he hr)
  · rintro ⟨hi,hr⟩ z ⟨x,u,v,rfl,hv⟩
    apply (law_triple k _ _ _).mpr
    rw [show v-s*u = (v-r*u)+(r-s)*u by ring]
    exact J.add_mem (hi hv) (J.mul_mem_right _ hr)

theorem law_eq (h : Valid a c I r) (k : Valid a c J s) :
    law h = law k ↔ I = J ∧ r-s ∈ J := by
  constructor
  · intro he
    exact ⟨by rw [← corrections_law h,← corrections_law k,he], ((law_le h k).mp he.le).2⟩
  rintro ⟨rfl,hr⟩
  exact le_antisymm ((law_le h k).mpr ⟨le_rfl,hr⟩)
    ((law_le k h).mpr ⟨le_rfl,by rw [← neg_sub];exact I.neg_mem hr⟩)

theorem valid_top (a c r : R) : Valid a c ⊤ r :=
  ⟨by trivial,fun _ _ => by trivial,⟨0,by trivial⟩,⟨0,by trivial⟩⟩

theorem largest (h : Pairs a c A) :
    A = law (valid_top a c 0) ↔ spike a c 1 ∈ A := by
  obtain ⟨I,r,hr,rfl⟩ := classification.mp h
  rw [law_eq,← correction,corrections_law,Ideal.eq_top_iff_one]
  exact ⟨And.left,fun e => ⟨e,by trivial⟩⟩
end
end HTGeometry.ConstraintRelativity.ThreeBranches
