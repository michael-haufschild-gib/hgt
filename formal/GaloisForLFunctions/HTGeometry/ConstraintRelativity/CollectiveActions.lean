import GaloisForLFunctions.HTGeometry.ConstraintRelativity.FilteredRealization

/-!
# Simultaneous polynomial actions

For a nilpotent operator and its invariant subspaces, allow different
polynomials at different sites. Tuples that fit a single operator form
a subalgebra of a product of truncated polynomial rings. It contains
the common shift and the split algebra of all the pure levels.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

namespace Filtration
open Configuration Configuration.Diagram
variable {F : ℕ → Submodule k (ι → k)} {a : ι → k}
  {M : Type*} [AddCommGroup M] [Module k M] {P : ι → Submodule k M} {T : End k M}

/-- Read all coefficients together in an endomorphism. -/
def act (T : End k M) (b : Jet k N) : End k M :=
  ∑ j ∈ Finset.range N, row k N j b • T^j

theorem act_apply (T : End k M) (b : Jet k N) (v : M) :
    act T b v = ∑ j ∈ Finset.range N, row k N j b • (T^j) v := by
  simp only [act,LinearMap.sum_apply,LinearMap.smul_apply]

theorem acts_iff {L : End k M} {b : Sites k ι N} :
    Prescribes T P b L ↔ ∀ i, ∀ v ∈ P i, L v = act T (b i) v := by
  simp only [Prescribes,act_apply]

theorem acts_inside (h : Invariant T P) (b : Jet k N) (i : ι) {v : M} (hv : v ∈ P i) :
    act T b v ∈ P i := by
  rw [act_apply]
  apply (P i).sum_mem
  exact fun j _ => (P i).smul_mem _ (h.pow j i v hv)

theorem chain_top (T : End k M) (v : M) (N : ℕ) :
    chain T v N (row k (N+1) N) = v := by
  change ∑ j ∈ Finset.range (N+1), row k (N+1) N (mon _ (N-j) (1 : k)) • (T^j) v = v
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)),Nat.sub_zero,
    row_mon k (by omega),if_pos rfl,one_smul,pow_zero,End.one_apply]
  intro j hj' hj
  rw [Finset.mem_range] at hj'
  rw [row_mon k (by omega),if_neg (by omega),zero_smul]

theorem act_chain (ht : T^(N+1) = 0) (b : Jet k (N+1)) (v : M)
    (f : Dual k (Jet k (N+1))) :
    act T b (chain T v N f) = chain T v N (times b f) := by
  have h : Shifts (fun _ : Unit => chain T v N) T :=
    fun _ g => chain_shift v ht g
  rw [act_apply]
  exact (polynomial h () b f).symm

theorem at_top (ht : T^(N+1) = 0) (b : Jet k (N+1)) (v : M) :
    act T b v = chain T v N (times b (row k (N+1) N)) := by
  rw [← act_chain ht,chain_top]

theorem act_mul (ht : T^(N+1) = 0) (b c : Jet k (N+1)) (v : M) :
    act T (b*c) v = act T b (act T c v) := by
  rw [at_top ht,at_top ht c,act_chain ht]
  congr 1
  ext y
  rw [times_apply,times_apply,times_apply,mul_comm b c,mul_assoc]

theorem act_shift (ht : T^(N+1) = 0) (v : M) :
    act T (truncatedRoot k (N+1)) v = T v := by
  rw [at_top ht,← chain_shift v ht,chain_top]

theorem act_mono (ht : T^(N+1) = 0) (v : M) (j : ℕ) (c : k) :
    act T (mon (N+1) j c) v = c • (T^j) v := by
  have h : Shifts (fun _ : Unit => chain T v N) T :=
    fun _ g => chain_shift v ht g
  have he := monomial h () j c (row k (N+1) N)
  change chain T v N _ = c • (T^j) (chain T v N _) at he
  rw [chain_top] at he
  exact (at_top ht _ _).trans he

def collective (hi : Invariant T P) (ht : T^(N+1) = 0) :
    Subalgebra k (Sites k ι (N+1)) where
  carrier := {b | ∃ L, Prescribes T P b L}
  zero_mem' := by
    refine ⟨0,fun i v _ => ?_⟩
    rw [Pi.zero_apply,LinearMap.zero_apply]
    exact (Finset.sum_eq_zero fun _ _ => by rw [map_zero,zero_smul]).symm
  one_mem' := by
    refine ⟨1,acts_iff.mpr fun i v _ => ?_⟩
    rw [Pi.one_apply,at_top ht,times_one,chain_top,End.one_apply]
  algebraMap_mem' := by
    intro c
    refine ⟨c • (1 : End k M),acts_iff.mpr fun i v _ => ?_⟩
    have he : algebraMap k (Sites k ι (N+1)) c i = mon (N+1) 0 c := by
      change algebraMap k (Jet k (N+1)) c = _
      rw [Algebra.algebraMap_eq_smul_one,← mon_unit,← mon_smul,smul_eq_mul,mul_one]
    rw [he,act_mono ht,pow_zero,LinearMap.smul_apply]
  add_mem' := by
    rintro a b ⟨L,hL⟩ ⟨G,hG⟩
    refine ⟨L+G,fun i v hv => ?_⟩
    rw [LinearMap.add_apply,hL _ _ hv,hG _ _ hv,Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_add,add_smul]
  mul_mem' := by
    rintro a b ⟨L,hL⟩ ⟨G,hG⟩
    refine ⟨L*G,acts_iff.mpr fun i v hv => ?_⟩
    rw [End.mul_apply,acts_iff.mp hG _ _ hv,acts_iff.mp hL _ _ (acts_inside hi _ _ hv),
      Pi.mul_apply,act_mul ht]

theorem diagonal (hi : Invariant T P) (ht : T^(N+1) = 0) :
    (fun _ : ι => truncatedRoot k (N+1)) ∈ collective hi ht :=
  ⟨T,acts_iff.mpr fun _ v _ => (act_shift ht v).symm⟩

theorem pure (hi : Invariant T P) (ht : T^(N+1) = 0) (j : ℕ) (a : ι → k) :
    mono (N+1) j a ∈ collective hi ht ↔ a ∈ level T P j := by
  change (∃ L, Prescribes T P _ L) ↔ _
  simp only [acts_iff,mono,act_mono ht]
  rfl

theorem split_le (hi : Invariant T P) (ht : T^(N+1) = 0) :
    splitLaw (necessary hi ht) ≤ collective hi ht :=
  fun _ hb => prescription (necessary hi ht) (fun _ => le_rfl) hb

variable {A : Subalgebra k (Sites k ι (N+1))} {x : A}

/-- Restricting the sites of the standard configuration projects
the full law, even if some sites occur several times. -/
theorem restrict_iff [Fintype ι] (hx : x.val = fun _ => truncatedRoot k (N+1))
    {κ : Type*} (p : κ → ι) (b : Sites k κ (N+1)) :
    (∃ L, Prescribes (dualShift x) (spaces A ∘ p) b L) ↔
      ∃ c : A, ∀ i, c.val (p i) = b i := by
  haveI : FiniteDimensional k (Jet k (N+1)) := finite_jet k _
  have ht := at_site hx
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨transpose L 1,fun i => ?_⟩
    apply dual_ext (k := k)
    intro f
    change basic A (p i) f (transpose L 1) = _
    rw [transpose_eval,hL i _ (show basic A (p i) f ∈ spaces A (p i) from ⟨f,rfl⟩),
      ← polynomial ht (p i)]
    change f (b i * 1) = f (b i)
    rw [mul_one]
  · rintro ⟨c,hc⟩
    refine ⟨dualShift c,?_⟩
    rintro i _ ⟨f,rfl⟩
    change times c (basic A (p i) f) = _
    rw [basic,times_view]
    change basic A (p i) (times (c.val (p i)) f) = _
    rw [hc,polynomial ht]
    rfl

theorem dual_recovers [Fintype ι] (hx : x.val = fun _ => truncatedRoot k (N+1)) :
    collective (invariant hx) (nilpotent hx) = A := by
  ext b
  rw [show b ∈ collective (invariant hx) (nilpotent hx) ↔
    (∃ L, Prescribes (dualShift x) (spaces A ∘ id) b L) from Iff.rfl,restrict_iff hx]
  exact ⟨fun ⟨c,hc⟩ => (show c.val = b from funext hc) ▸ c.property,
    fun hb => ⟨⟨b,hb⟩,fun _ => rfl⟩⟩

end Filtration

end
end HTGeometry.ConstraintRelativity.Detector.Jets
