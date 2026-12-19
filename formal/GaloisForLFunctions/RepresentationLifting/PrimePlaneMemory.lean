import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorExtension
import GaloisForLFunctions.WindowedLandauTheory.GaloisCohomology.Profinite.PGroupFixedVector
import GaloisForLFunctions.RepresentationLifting.PrimePlaneLocalSplitting

/-!
# Exact dimensions for retaining the embedded copy in the prime-plane extension

A detector is a quotient carrying the prescribed group operations and
injective on the distinguished submodule. On each cyclic subgroup the
self-extension splits, so retaining the embedded copy costs its dimension
2p. On the full plane the only possible detector kernel is zero. The cost
is 4p. Indeed every nonzero submodule contains a fixed vector and all fixed
vectors lie in the distinguished copy.
-/

open Module
open HTGeometry.ConstraintRelativity.Continuation
namespace GaloisForLFunctions.RepresentationLifting
noncomputable section

namespace Detector

variable {k V X ι : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup X] [Module k X]

/-- The quotient retains every input in the specified copy simultaneously. -/
def preserves (T : ι → End k V) (f : X →ₗ[k] V) (n : ℕ) : Prop :=
  ∃ N : Submodule k V, Stable T N ∧ Function.Injective (N.mkQ.comp f) ∧
    FiniteDimensional k (V ⧸ N) ∧ finrank k (V ⧸ N) ≤ n

theorem bound {T : ι → End k V} {f : X →ₗ[k] V} {n : ℕ} (h : preserves T f n) :
    finrank k X ≤ n := by
  obtain ⟨_,_,he,hf,hn⟩ := h
  exact (LinearMap.finrank_le_finrank_of_injective he).trans hn

/-- A left inverse with stable kernel gives a detector of the promised size. -/
theorem retraction [FiniteDimensional k X] {T : ι → End k V}
    {f : X →ₗ[k] V} {r : V →ₗ[k] X} (hr : Stable T (LinearMap.ker r))
    (he : ∀ x, r (f x) = x) {n : ℕ} (hn : finrank k X ≤ n) : preserves T f n := by
  have hs : Function.Surjective r := fun x => ⟨f x,he x⟩
  let e := r.quotKerEquivOfSurjective hs
  refine ⟨_,hr,?_,Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    e.finrank_eq.le.trans hn⟩
  intro x y h
  have eq : r (f x - f y) = 0 :=
    LinearMap.mem_ker.mp ((Submodule.Quotient.eq (LinearMap.ker r)).mp h)
  rwa [map_sub,he,he,sub_eq_zero] at eq

theorem identity [FiniteDimensional k V] (T : ι → End k V)
    {f : X →ₗ[k] V} (hf : Function.Injective f)
    {n : ℕ} (hn : finrank k V ≤ n) : preserves T f n := by
  refine ⟨⊥,?_,?_,inferInstance,?_⟩
  · intro i v hv
    rw [show v = 0 from hv,map_zero]
    exact Submodule.zero_mem _
  · intro x y h
    exact hf (sub_eq_zero.mp ((Submodule.Quotient.eq (⊥ : Submodule k V)).mp h))
  · exact (LinearMap.finrank_le_finrank_of_surjective (Submodule.mkQ_surjective _)).trans hn

variable {p : ℕ} [Fact p.Prime] {G W Z : Type*} [Group G]
  [AddCommGroup W] [Module (ZMod p) W] [FiniteDimensional (ZMod p) W]
  [AddCommGroup Z] [Module (ZMod p) Z]

/-- A stable subspace disjoint from all fixed vectors must vanish. -/
theorem trivial_kernel (ρ : Representation (ZMod p) G W) (hg : IsPGroup p G)
    {N : Submodule (ZMod p) W} (hs : Stable ρ N)
    (h : ∀ w ∈ N, w ∈ ρ.invariants → w = 0) : N = ⊥ := by
  by_contra hn
  haveI : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hn
  haveI : Finite N := Module.finite_of_finite (ZMod p)
  let σ : Representation (ZMod p) G N :=
    { toFun g := (ρ g).restrict (hs g)
      map_one' := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change ρ 1 v.val = v.val
        rw [map_one]; rfl
      map_mul' a b := by
        apply LinearMap.ext
        intro v
        apply Subtype.ext
        change ρ (a*b) v.val = ρ a (ρ b v.val)
        rw [map_mul]; rfl }
  obtain ⟨v,hv,hf⟩ := Representation.exists_ne_zero_mem_invariants_of_isPGroup σ hg
  exact hv (Subtype.ext (h v.val v.property ((ρ.mem_invariants v.val).mpr
    (fun g => congrArg Subtype.val ((σ.mem_invariants v).mp hf g)))))

/-- If the embedded copy contains all fixed vectors, every detector faithful
on the copy has to retain the entire ambient module. -/
theorem essential (ρ : Representation (ZMod p) G W) (hg : IsPGroup p G)
    (f : Z →ₗ[ZMod p] W) (hf : Function.Injective f)
    (hinv : ρ.invariants ≤ LinearMap.range f) (n : ℕ) :
    preserves ρ f n ↔ finrank (ZMod p) W ≤ n := by
  refine ⟨?_,identity ρ hf⟩
  rintro ⟨N,hs,he,_,hn⟩
  have eq : N = ⊥ := by
    apply trivial_kernel ρ hg hs
    intro w hw hw'
    obtain ⟨z,rfl⟩ := hinv hw'
    have hz : z = 0 := by
      apply he
      rw [map_zero,LinearMap.comp_apply,Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero N).mpr hw
    rw [hz,map_zero]
  have hzero := Submodule.finrank_eq_zero.mpr eq
  have hi := N.finrank_quotient_add_finrank
  rw [hzero,add_zero] at hi
  exact hi.ge.trans hn

variable (p : ℕ) [Fact p.Prime]

abbrev Cyc := Multiplicative (ZMod p)
abbrev Plane := Cyc p × Cyc p
abbrev inside := cyclicExtensionInclusion (ZMod p) (Cyc p)
abbrev action := cyclicExtensionRepresentation (ZMod p) (Cyc p)

theorem plane_pgroup : IsPGroup p (Plane p) := by
  apply IsPGroup.of_card (n := 2)
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card,sq]

theorem fixed_differential (v : CyclicDetector (ZMod p) (Cyc p))
    (h : ∀ g, cyclicRegularPairRepresentation (ZMod p) (Cyc p) g v = v) :
    cyclicDifferential (ZMod p) (Cyc p) v = 0 := by
  let R := Rep.leftRegular (ZMod p) (Cyc p)
  have hf (g : Cyc p) : R.ρ g v.1 = v.1 := congrArg Prod.fst (h g)
  have hs (g : Cyc p) : R.ρ g v.2 = v.2 := congrArg Prod.snd (h g)
  apply Prod.ext
  · change R.ρ.norm v.2 = 0
    rw [Representation.norm,LinearMap.sum_apply]
    simp only [hs,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul (ZMod p),
      primePlane_groupOrder_zero,zero_smul]
  · change R.ρ (cyclicRegularGenerator (Cyc p)) v.1 - v.1 = 0
    rw [hf,sub_self]

/-- The unipotent direction forces the first component to vanish. The
regular direction puts the second component in the kernel of d. -/
theorem fixed_in_copy : (action p).invariants ≤ LinearMap.range (inside p) := by
  rw [inside,(cyclicExtension_exact _ _).2.1]
  intro v hv
  have hh := ((action p).mem_invariants v).mp hv
  have hz : v.1 = 0 := by
    have he := hh (1,Multiplicative.ofAdd (1 : ZMod p))
    rw [action,cyclicExtensionRepresentation_unipotent,one_smul] at he
    exact add_left_cancel ((congrArg Prod.snd he).trans (add_zero _).symm)
  have he (g : Cyc p) : cyclicRegularPairRepresentation (ZMod p) (Cyc p) g v.2 = v.2 := by
    have h := congrArg Prod.snd (hh (g, Multiplicative.ofAdd (0 : ZMod p)))
    change cyclicRegularPairRepresentation (ZMod p) (Cyc p) g (v.2 + (0 : ZMod p) • v.1) =
      v.2 at h
    rwa [zero_smul,add_zero] at h
  change v.1 + cyclicDifferential (ZMod p) (Cyc p) v.2 = 0
  rw [hz,zero_add,fixed_differential p v.2 he]

/-- Joint observations force the full 4p-dimensional extension. -/
theorem joint (n : ℕ) : preserves (action p) (inside p) n ↔ 4*p ≤ n := by
  rw [essential (action p) (plane_pgroup p) (inside p) (cyclicExtension_exact _ _).1
    (fixed_in_copy p)]
  rw [show finrank (ZMod p) (CyclicExtensionSpace (ZMod p) (Cyc p)) = 4*p from
    primePlaneSelfExtension_finrank p]

/-- On every cyclic subgroup the minimum is exactly the dimension of
the promised input. -/
theorem cyclic (hp : p ≠ 2) (H : Subgroup (Plane p)) [IsCyclic H] (n : ℕ) :
    preserves ((action p) ∘ H.subtype) (inside p) n ↔ 2*p ≤ n := by
  have e : finrank (ZMod p) (CyclicDetector (ZMod p) (Cyc p)) = 2*p := by
    rw [cyclicDetector_finrank,Fintype.card_multiplicative,ZMod.card]
  rw [← e]
  refine ⟨bound,fun hn => ?_⟩
  obtain ⟨r,hr⟩ := primePlaneSelfExtension_cyclic_splits p hp H
  let L : CyclicExtensionSpace (ZMod p) (Cyc p) →ₗ[ZMod p] CyclicDetector (ZMod p) (Cyc p) :=
    r.hom.toLinearMap
  have hx : ∀ x, L (inside p x) = x :=
    LinearMap.congr_fun (congrArg (fun m => m.hom.toLinearMap) hr)
  apply retraction _ hx hn
  intro g v hv
  have he := Rep.hom_comm_apply r g v
  change L (action p (H.subtype g) v) =
    cyclicProductRepresentation (ZMod p) (Cyc p) (H.subtype g) (L v) at he
  rw [show L v = 0 from hv,map_zero] at he
  exact he


abbrev restricted := cyclicProductRepresentation (ZMod p) (Cyc p)
abbrev Projection := CyclicExtensionSpace (ZMod p) (Cyc p) →ₗ[ZMod p] CyclicDetector (ZMod p) (Cyc p)

/-- A single step for every group element. -/
def defects (r : Projection p) :=
  LinearMap.pi fun g : Plane p => r.comp (action p g) - (restricted p g).comp r

/-- For every linear retraction, the failures of equivariance separate
all cosets of the embedded copy. -/
theorem defect_kernel (r : Projection p) (he : ∀ x, r (inside p x) = x) :
    LinearMap.ker (defects p r) = LinearMap.range (inside p) := by
  have hc : Compatible (action p) (inside p) (restricted p) LinearMap.id := by
    intro g x
    exact ⟨restricted p g x,(Rep.hom_comm_apply (cyclicSelfExtensionInclusion _ _) g x).symm,rfl⟩
  have ha : ∀ P, Stable (action p) P → (∀ x, inside p x ∈ P → inside p x = 0) → P = ⊥ := by
    intro P hs h
    apply trivial_kernel (action p) (plane_pgroup p) hs
    intro x hx hf
    obtain ⟨y,rfl⟩ := fixed_in_copy p hf
    exact h y hx
  rw [← errors_essential hc Function.surjective_id Function.injective_id (r := r) he ha]
  have H (v) : v ∈ LinearMap.ker (defects p r) ↔
      ∀ g, r (action p g v) = restricted p g (r v) := by
    rw [LinearMap.mem_ker]
    exact ⟨fun h g => sub_eq_zero.mp (congrFun h g),fun h => funext fun g => sub_eq_zero.mpr (h g)⟩
  have hs : Stable (action p) (LinearMap.ker (defects p r)) := by
    intro g v hv
    rw [H] at hv ⊢
    intro j
    rw [hv g,← End.mul_apply,← End.mul_apply,← map_mul,← map_mul,hv]
  apply le_antisymm ((errors_maximal hs).mpr (fun i v hv => (H v).mp hv i))
  intro v hv
  apply (H v).mpr
  exact fun g => sub_eq_zero.mp (congrFun (congrFun (LinearMap.mem_ker.mp hv) []) g)

/-- Every linear retraction has the same total rank of commutation errors. -/
theorem defect_rank (r : Projection p) (he : ∀ x, r (inside p x) = x) :
    finrank (ZMod p) (LinearMap.range (defects p r)) = 2*p := by
  obtain ⟨_,hg,hs⟩ := cyclicExtension_exact (ZMod p) (Cyc p)
  rw [← (defects p r).quotKerEquivRange.finrank_eq, defect_kernel p r he,inside,hg,
    (LinearMap.quotKerEquivOfSurjective _ hs).finrank_eq,cyclicDetector_finrank,
    Fintype.card_multiplicative,ZMod.card]
end Detector
end
end GaloisForLFunctions.RepresentationLifting
