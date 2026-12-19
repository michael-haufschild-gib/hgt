import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ReadingDimension

/-!
# Overlap with a family of sites

The overlap of one site with the span of a group of others is dual
to the quotient by a conditional ideal. Multiplication of conditional
ideals maps into the ideal for the union. This supplies a necessary
geometric inequality for a joint law, including laws with nonsplit
coefficient conditions.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Configuration
open Module RelativeDuality Continuation
noncomputable section
variable {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]
  {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)]
  {A L H : Subalgebra k B} {π : (i : ι) → B →ₐ[k] D i}

namespace Diagram

variable {A : Subalgebra k (Data D)} {S U : Finset ι} {i : ι}

/-- Linear questions available from the sites in S. -/
def block (A : Subalgebra k (Data D)) (S : Finset ι) :=
  ⨆ j : S, site (coordinates k D) A j.val

def overlap (A : Subalgebra k (Data D)) (i : ι) (S : Finset ι) :=
  site (coordinates k D) A i ⊓ block A S

theorem in_block {f : Dual k A} :
    f ∈ block A S ↔ ∀ a : A, (∀ j ∈ S, a.val j = 0) → f a = 0 := by
  have he : block A S =
      (⨅ j : S, LinearMap.ker (localMap (coordinates k D) A j.val)).dualAnnihilator := by
    rw [Subspace.dualAnnihilator_iInf_eq,block]
    exact congrArg iSup (funext fun j => LinearMap.range_dualMap_eq_dualAnnihilator_ker _)
  rw [he,Submodule.mem_dualAnnihilator]
  constructor
  · intro h a ha
    exact h a ((Submodule.mem_iInf _).mpr fun j => ha j.val j.property)
  · intro h a ha
    exact h a fun j hj => (Submodule.mem_iInf _).mp ha ⟨j,hj⟩

theorem overlap_eq (A : Subalgebra k (Data D)) (i : ι) (S : Finset ι) :
    overlap A i S = (changes A.toSubmodule S i).dualAnnihilator.map
      (view (coordinates k D) A i) := by
  have he : (changes A.toSubmodule S i).dualAnnihilator =
      (block A S).comap (view (coordinates k D) A i) := by
    ext f
    rw [Submodule.mem_dualAnnihilator,Submodule.mem_comap,in_block]
    constructor
    · intro h a ha
      exact h _ (change_iff.mpr ⟨a.val,a.property,ha,rfl⟩)
    · intro h x hx
      obtain ⟨a,ha,hz,rfl⟩ := change_iff.mp hx
      exact h ⟨a,ha⟩ hz
  rw [he,Submodule.map_comap_eq]
  rfl

theorem rank_identity [∀ i, FiniteDimensional k (D i)] (h : Full (coordinates k D) A)
    (i : ι) (S : Finset ι) :
    finrank k (changes A.toSubmodule S i) + finrank k (overlap A i S) = finrank k (D i) := by
  rw [overlap_eq,← (Submodule.equivMapOfInjective _ (view_injective h i) _).finrank_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

theorem change_mul [DecidableEq ι] {a b : D i}
    (ha : a ∈ changes A.toSubmodule S i) (hb : b ∈ changes A.toSubmodule U i) :
    a*b ∈ changes A.toSubmodule (S ∪ U) i := by
  obtain ⟨x,hx,hs,rfl⟩ := change_iff.mp ha
  obtain ⟨y,hy,hu,rfl⟩ := change_iff.mp hb
  refine change_iff.mpr ⟨x*y,A.mul_mem hx hy,?_,rfl⟩
  intro j hj
  rw [Pi.mul_apply]
  rcases Finset.mem_union.mp hj with hj|hj
  · rw [hs j hj,zero_mul]
  · rw [hu j hj,mul_zero]

def conditional (h : Full (coordinates k D) A) (i : ι) (S : Finset ι) : Ideal (D i) where
  carrier := changes A.toSubmodule S i
  zero_mem' := (changes _ _ _).zero_mem
  add_mem' := (changes _ _ _).add_mem
  smul_mem' := by
    intro c b hb
    obtain ⟨a,ha⟩ := h i c
    obtain ⟨x,hx,hz,rfl⟩ := change_iff.mp hb
    refine change_iff.mpr ⟨a.val*x,A.mul_mem a.property hx,?_,?_⟩
    · intro j hj
      rw [Pi.mul_apply,hz j hj,mul_zero]
    · change a.val i * x i = c * x i
      exact congrArg (· * x i) ha

theorem antitone (h : Full (coordinates k D) A) (i : ι) {S U : Finset ι} (hl : S ⊆ U) :
    conditional h i U ≤ conditional h i S := by
  intro b hb
  obtain ⟨x,hx,hz,rfl⟩ := change_iff.mp hb
  exact change_iff.mpr ⟨x,hx,fun _ hj => hz _ (hl hj),rfl⟩

theorem union [DecidableEq ι] (h : Full (coordinates k D) A)
    (i : ι) (S U : Finset ι) :
    conditional h i S * conditional h i U ≤ conditional h i (S ∪ U) :=
  Ideal.mul_le.mpr fun _ ha _ hb => change_mul ha hb

variable [∀ i, FiniteDimensional k (D i)]

/-- Multiplication by a generator of the first ideal maps the
second into the joint ideal and loses at most the first codimension. -/
theorem subadditive [DecidableEq ι] (h : Full (coordinates k D) A)
    (i : ι) [IsPrincipalIdealRing (D i)] (S U : Finset ι) :
    finrank k (overlap A i (S ∪ U)) ≤ finrank k (overlap A i S) + finrank k (overlap A i U) := by
  obtain ⟨x,hx⟩ := IsPrincipalIdealRing.principal (conditional h i S)
  have he (y : D i) : y ∈ changes A.toSubmodule S i ↔ x ∣ y := by
    change y ∈ conditional h i S ↔ _
    rw [hx,Ideal.submodule_span_eq,Ideal.mem_span_singleton]
  let f := LinearMap.mul k (D i) x
  let V := changes A.toSubmodule U i
  let g := f.comp V.subtype
  have hf : LinearMap.range f = changes A.toSubmodule S i := by
    ext y
    rw [he]
    exact ⟨fun ⟨z,hz⟩ => ⟨z,hz.symm⟩,fun ⟨z,hz⟩ => ⟨z,hz.symm⟩⟩
  have hg : LinearMap.range g ≤ changes A.toSubmodule (S ∪ U) i := by
    rintro _ ⟨y,rfl⟩
    exact change_mul ((he x).mpr (dvd_refl _)) y.property
  have hk : (LinearMap.ker g).map V.subtype ≤ LinearMap.ker f := by
    rintro _ ⟨y,hy,rfl⟩
    exact hy
  have hle := Submodule.finrank_mono hk
  rw [← (Submodule.equivMapOfInjective _ V.subtype_injective _).finrank_eq] at hle
  have hg' := Submodule.finrank_mono hg
  have hff := f.finrank_range_add_finrank_ker
  rw [hf] at hff
  have hgg := g.finrank_range_add_finrank_ker
  change _ + _ = finrank k (changes A.toSubmodule U i) at hgg
  have hs := rank_identity h i S
  have hu := rank_identity h i U
  have hsu := rank_identity h i (S ∪ U)
  omega

omit [∀ i, FiniteDimensional k (D i)] in
theorem no_fixed (h : Full (coordinates k D) A) (i : ι) :
    changes A.toSubmodule ∅ i = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro y
  obtain ⟨a,ha⟩ := h i y
  exact change_iff.mpr ⟨a.val,a.property,fun _ hj => (Finset.notMem_empty _ hj).elim,ha⟩

theorem overlap_mono (h : Full (coordinates k D) A) (i : ι) {S U : Finset ι} (hl : S ⊆ U) :
    finrank k (overlap A i S) ≤ finrank k (overlap A i U) := by
  have hd := Submodule.finrank_mono (show changes A.toSubmodule U i ≤ changes A.toSubmodule S i
    from antitone h i hl)
  have hs := rank_identity h i S
  have hu := rank_identity h i U
  omega

theorem pair_bounds (h : Full (coordinates k D) A)
    (i : ι) [IsPrincipalIdealRing (D i)] (S : Finset ι) :
    (∀ j ∈ S, finrank k (overlap A i {j}) ≤ finrank k (overlap A i S)) ∧
      finrank k (overlap A i S) ≤ ∑ j ∈ S, finrank k (overlap A i {j}) := by
  classical
  refine ⟨fun _ hj => overlap_mono h i (Finset.singleton_subset_iff.mpr hj),?_⟩
  induction S using Finset.induction_on with
  | empty =>
    have he := rank_identity h i ∅
    rw [no_fixed h,finrank_top] at he
    rw [Finset.sum_empty]
    omega
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj,← Finset.singleton_union]
    exact (subadditive h i {j} S).trans (Nat.add_le_add_left ih _)

end Diagram

end
end HTGeometry.ConstraintRelativity.Detector.Configuration
