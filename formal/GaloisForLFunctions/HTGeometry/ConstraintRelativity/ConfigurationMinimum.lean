import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ReadingDimension

/-!
# The smallest space in which local actions coexist

Suppose each site keeps its entire dual and the local actions of
every a in A can be performed simultaneously. The dimension of the
common space is at least dim A. At equality the family of local
questions is the standard family in A* up to a change of basis and
multiplication at each site by a unit. Extra compatible actions are
then impossible. No consistency between the operators implementing
different elements of A is assumed.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Configuration
open Module RelativeDuality Continuation
noncomputable section
variable {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]
  {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)]
  {A L H : Subalgebra k B} {π : (i : ι) → B →ₐ[k] D i}

namespace Diagram

variable {M : Type*} [AddCommGroup M] [Module k M] [∀ i, FiniteDimensional k (D i)]
    {r : (i : ι) → Dual k (D i) →ₗ[k] M} {A : Subalgebra k (Data D)}

def Implements (r : (i : ι) → Dual k (D i) →ₗ[k] M) (A : Subalgebra k (Data D)) :=
  ∀ b ∈ A, ∃ T, Fits r b T

theorem onto_iff : Onto (readings r) ↔ ∀ i, Function.Injective (r i) := by
  constructor
  · intro h i
    apply LinearMap.dualMap_surjective_iff.mp
    intro f
    obtain ⟨x,rfl⟩ := (evalEquiv k (D i)).surjective f
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := h i x
    exact ⟨z,by ext u;exact (local_pair z i u).symm.trans (congrArg u hz)⟩
  · intro h i x
    obtain ⟨z,hz⟩ := LinearMap.dualMap_surjective_of_injective (h i) (evalEquiv k _ x)
    exact ⟨_,⟨z,rfl⟩,dual_ext (k := k) fun u =>
      (local_pair z i u).trans (LinearMap.congr_fun hz u)⟩

theorem Implements.le (ha : Implements r A) : A ≤ controls r := by
  intro b hb
  obtain ⟨T,hT⟩ := ha b hb
  rintro _ ⟨z,rfl⟩
  exact ⟨_,(fits_iff _ _).mp hT z⟩

omit [∀ i, FiniteDimensional k (D i)] in
theorem standard_implements (A : Subalgebra k (Data D)) :
    Implements (view (coordinates k D) A) A := by
  intro a ha
  refine ⟨(LinearMap.mul k A ⟨a,ha⟩).dualMap,fun i f => ?_⟩
  exact times_view ⟨a,ha⟩ i f

/-- A change of readout by a local unit. -/
def scaledView (A : Subalgebra k (Data D)) (u : Data D) (i : ι) :
    Dual k (D i) →ₗ[k] Dual k A :=
  (view (coordinates k D) A i).comp (LinearMap.mul k (D i) (u i)).dualMap

variable [Fintype ι]

theorem scaled_observe (u : Data D) (a : A) :
    observe (scaledView A u) (evalEquiv k A a) = a.val * u := by
  funext i
  apply dual_ext (k := k)
  intro f
  rw [local_pair]
  change f (u i * a.val i) = f (a.val i * u i)
  rw [mul_comm]

theorem scaled_total {u : Data D} (hu : ∀ i, IsUnit (u i)) (A : Subalgebra k (Data D)) :
    Function.Injective (observe (scaledView A u)) := by
  intro z w
  obtain ⟨a,rfl⟩ := (evalEquiv k A).surjective z
  obtain ⟨b,rfl⟩ := (evalEquiv k A).surjective w
  rw [scaled_observe,scaled_observe]
  exact fun h => congrArg (evalEquiv k A)
    (Subtype.ext (funext fun i => (hu i).mul_left_inj.mp (congrFun h i)))

theorem scaled_readings {u : Data D} (hu : Scaled A (readings r) u) :
    readings r = readings (scaledView A u) := by
  ext w
  rw [hu.2]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,scaled_observe u (⟨a,ha⟩ : A)⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨a,rfl⟩ := (evalEquiv k A).surjective z
    exact ⟨a.val,a.property,(scaled_observe _ a).symm⟩

variable [FiniteDimensional k M]

omit [Fintype ι] in
theorem reading_bound (r : (i : ι) → Dual k (D i) →ₗ[k] M) :
    finrank k (readings r) ≤ finrank k M :=
  (observe r).finrank_range_le.trans_eq Subspace.dual_finrank_eq

theorem minimum (ha : Implements r A) (hr : ∀ i, Function.Injective (r i)) :
    finrank k A ≤ finrank k M :=
  (dimension ha.le (onto_iff.mpr hr)).trans (reading_bound r)

theorem minimum_total (ha : Implements r A) (hr : ∀ i, Function.Injective (r i))
    (hm : finrank k M ≤ finrank k A) : Function.Injective (observe r) := by
  have h := dimension ha.le (onto_iff.mpr hr)
  rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  have he := (observe r).finrank_range_add_finrank_ker
  rw [Subspace.dual_finrank_eq] at he
  change finrank k A ≤ finrank k (LinearMap.range (observe r)) at h
  omega

theorem all_controls (ha : Implements r A) (hr : ∀ i, Function.Injective (r i))
    (hm : finrank k M ≤ finrank k A) : controls r = A := by
  obtain ⟨_,hu⟩ := (rigid ha.le (onto_iff.mpr hr)).mp ((reading_bound r).trans hm)
  exact hu.stabilizes

theorem minimum_model (ha : Implements r A) (hr : ∀ i, Function.Injective (r i)) :
    finrank k M = finrank k A ↔
    ∃ (u : Data D) (_hu : ∀ i, IsUnit (u i)) (F : M ≃ₗ[k] Dual k A),
      Sends r (scaledView A u) F.toLinearMap := by
  constructor
  · intro hm
    obtain ⟨u,hu⟩ := (rigid ha.le (onto_iff.mpr hr)).mp ((reading_bound r).trans hm.le)
    refine ⟨u,hu.1,?_⟩
    exact (isomorphism_iff (minimum_total ha hr hm.le) (scaled_total hu.1 A)).mp
      (scaled_readings hu)
  · rintro ⟨_,_,F,_⟩
    exact F.finrank_eq.trans Subspace.dual_finrank_eq

theorem membership (ha : Implements r A) (hr : ∀ i, Function.Injective (r i))
    (hm : finrank k M ≤ finrank k A) (b : Data D) :
    b ∈ A ↔ ∃! T, Fits r b T := by
  have he := realizable (minimum_total ha hr hm) b
  rwa [all_controls ha hr hm] at he

omit [∀ i, FiniteDimensional k (D i)] [Fintype ι] in
theorem attained (h : Full (coordinates k D) A) :
    (∀ i, Function.Injective (view (coordinates k D) A i)) ∧
    Implements (view (coordinates k D) A) A ∧
    finrank k (Dual k A) = finrank k A :=
  ⟨view_injective h,standard_implements A,Subspace.dual_finrank_eq⟩

omit [Fintype ι] [FiniteDimensional k M] in
/-- After identifying a minimum family with the dual, all implementing
operators become the transposes of the ordinary multiplications. -/
theorem intertwines (ht : Function.Injective (observe r))
    {u : Data D} {F : M ≃ₗ[k] Dual k A} (hf : Sends r (scaledView A u) F.toLinearMap)
    {b : A} {T : End k M} (hT : Fits r b.val T) (v : M) :
    F (T v) = times b (F v) := by
  let S := (LinearMap.mul k A b).dualMap
  have he : F.toLinearMap.comp T = S.comp F.toLinearMap := by
    apply unique (s := fun i => S.comp (scaledView A u i)) ht _ _
    · intro i f
      rw [LinearMap.comp_apply,hT,hf,LinearMap.comp_apply]
      ext a
      change f (b.val i * (u i * a.val i)) = f (u i * (b.val i * a.val i))
      rw [mul_left_comm]
    · intro i f
      rw [LinearMap.comp_apply,hf,LinearMap.comp_apply]
  exact LinearMap.congr_fun he v

end Diagram

end
end HTGeometry.ConstraintRelativity.Detector.Configuration
