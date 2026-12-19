import GaloisForLFunctions.HTGeometry.ConstraintRelativity.StateProfile
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.SingleOperation
import Mathlib.RingTheory.AdjoinRoot

/-!
# Simultaneous precision for one operation

For one operator T the budget of a common experiment on each invariant
input space Cᵢ can be specified by a monic polynomial pᵢ of the prescribed
maximum degree. With a local parameter the test is canonical. It is enough
to exclude b from A + ∑ T^nᵢ Cᵢ. This also covers any nilpotent T.
-/

namespace HTGeometry.ConstraintRelativity.Profile
open Module Continuation RelativeDuality Polynomial
noncomputable section

variable {k V σ : Type*} [Field k] [AddCommGroup V] [Module k V]
  {T : End k V} {A : Submodule k V} {C : σ → Submodule k V} {b : V} {n : σ → ℕ}

private def reduction (p : k[X]) : k[X] →ₗ[k] AdjoinRoot p :=
  (Ideal.Quotient.mkₐ k (Ideal.span {p})).toLinearMap

private theorem reduction_zero {p q : k[X]} :
    q ∈ LinearMap.ker (reduction p) ↔ p ∣ q :=
  (LinearMap.mem_ker.trans AdjoinRoot.mk_eq_zero)

private theorem reduction_cost {p : k[X]} (hp : p.Monic) (m : ℕ) :
    Small (LinearMap.ker (reduction p)) m ↔ p.natDegree ≤ m := by
  let e := (reduction p).quotKerEquivOfSurjective AdjoinRoot.mk_surjective
  let B := AdjoinRoot.powerBasis' hp
  haveI := B.finite
  unfold Small
  rw [e.finrank_eq,B.finrank,AdjoinRoot.powerBasis'_dim]
  exact and_iff_right (Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective)

private theorem generator {I : Submodule k k[X]} {m : ℕ}
    (hr : RightIdeal I) (hs : Small I m) :
    ∃ p : k[X], p.Monic ∧ p.natDegree ≤ m ∧ I = LinearMap.ker (reduction p) := by
  classical
  let J : Ideal k[X] :=
    { carrier := I
      add_mem' := I.add_mem
      zero_mem' := I.zero_mem
      smul_mem' := fun a x hx => by
        change a*x ∈ I
        rw [mul_comm]
        exact hr x hx a }
  obtain ⟨p,hp⟩ := IsPrincipalIdealRing.principal J
  have h (x : k[X]) : x ∈ I ↔ p ∣ x := by
    change x ∈ J ↔ _
    rw [hp,Ideal.submodule_span_eq,Ideal.mem_span_singleton]
  have hn : p ≠ 0 := by
    intro hz
    have hi : Function.Injective I.mkQ := fun x y e => sub_eq_zero.mp
      (zero_dvd_iff.mp (hz ▸ (h _).mp ((Submodule.Quotient.eq I).mp e)))
    haveI := hs.1
    exact Polynomial.not_finite (R := k) (Module.Finite.of_injective I.mkQ hi)
  have he : I = LinearMap.ker (reduction (normalize p)) := by
    ext x
    rw [h,reduction_zero,normalize_dvd_iff]
  have hm := monic_normalize hn
  refine ⟨_,hm,(reduction_cost hm m).mp ?_,he⟩
  rwa [← he]

theorem stable_polynomial {D : Submodule k V} :
    Stable (single T) D ↔ Stable (aeval T : k[X] →ₐ[k] End k V) D := by
  constructor
  · intro h p x hx
    induction p using Polynomial.induction_on' with
    | add p q ih jh => rw [map_add,LinearMap.add_apply]; exact D.add_mem ih jh
    | monomial m a =>
      rw [aeval_monomial,End.mul_apply,algebraMap_end_apply]
      exact D.smul_mem a (pow_mem h m hx)
  · intro h _ x hx
    simpa only [single,aeval_X] using h X x hx

private theorem products_reduction {D : Submodule k V}
    (hc : Stable (single T) D) (p : k[X]) :
    products (aeval T) (LinearMap.ker (reduction p)) D = D.map (aeval T p) := by
  apply le_antisymm
  · rw [products_le]
    intro a ha x hx
    obtain ⟨q,rfl⟩ := reduction_zero.mp ha
    rw [map_mul,End.mul_apply]
    exact Submodule.mem_map_of_mem (stable_polynomial.mp hc q x hx)
  · rintro _ ⟨x,hx,rfl⟩
    exact (products_le (aeval T)).mp (le_refl _) p (reduction_zero.mpr dvd_rfl) x hx

/-- Every profile is tested by simultaneous polynomial reduction. -/
theorem polynomials (ha : Stable (single T) A) (hc : ∀ i, Stable (single T) (C i)) :
    feasible (single T) A C b n ↔ ∃ p : σ → k[X],
      (∀ i, (p i).Monic ∧ (p i).natDegree ≤ n i) ∧
      b ∉ A ⊔ ⨆ i, (C i).map (aeval T (p i)) := by
  have eq : feasible (single T) A C b n ↔
      feasible (aeval T : k[X] →ₐ[k] End k V) A C b n := by
    unfold feasible
    simp_rw [stable_polynomial]
  rw [eq, ideals _ (stable_polynomial.mp ha) (fun i => stable_polynomial.mp (hc i))]
  constructor
  · rintro ⟨I,hi,he⟩
    choose p hp hd ep using fun i => generator (hi i).1 (hi i).2
    refine ⟨p,fun i => ⟨hp i,hd i⟩,?_⟩
    have e (i) : products (aeval T) (I i) (C i) = (C i).map (aeval T (p i)) := by
      rw [ep,products_reduction (hc i)]
    simpa only [e] using he
  · rintro ⟨p,hp,he⟩
    refine ⟨fun i => LinearMap.ker (reduction (p i)),fun i =>
      ⟨?_,(reduction_cost (hp i).1 _).mpr (hp i).2⟩,?_⟩
    · intro x hx y
      exact reduction_zero.mpr (dvd_mul_of_dvd_left (reduction_zero.mp hx) y)
    · have e (i) := products_reduction (hc i) (p i)
      simpa only [e] using he

/-- Locality is needed only on the individual promises modulo A. -/
theorem powers (ha : Stable (single T) A) (hc : ∀ i, Stable (single T) (C i))
    (hl : ∀ i, LocalAtZero (T.restrict (hc i ())) (A.submoduleOf (C i))) :
    feasible (single T) A C b n ↔ b ∉ A ⊔ ⨆ i, (C i).map (T ^ n i) := by
  constructor
  · rintro ⟨P,he,hs,hb,hm⟩
    suffices h : A ⊔ ⨆ i, (C i).map (T ^ n i) ≤ P from fun hv => hb (h hv)
    refine sup_le he (iSup_le fun i => ?_)
    rintro _ ⟨x,hx,rfl⟩
    by_contra hn
    let U := T.restrict (hc i ())
    let y : C i := ⟨x,hx⟩
    have ne : (U ^ n i) y ∉ P.submoduleOf (C i) := by
      unfold U
      rw [End.pow_restrict]
      exact hn
    have hd : retains (single U) (A.submoduleOf (C i)) ((U ^ n i) y) (n i) :=
      ⟨P.submoduleOf (C i),fun _ h => he h,fun _ _ h => hs () _ h,ne,hm i⟩
    have st : Stable (single U) (A.submoduleOf (C i)) := fun _ _ h => ha () _ h
    exact (single_iff_power U _ st (hl i) _ _).mp hd
      (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))
  · intro h
    apply (polynomials ha hc).mpr
    refine ⟨fun i => X ^ n i,fun i => ⟨monic_X_pow _,(natDegree_X_pow _).le⟩,?_⟩
    simpa only [map_pow,aeval_X] using h

/-- A nilpotent operator is a local parameter on every invariant space. -/
theorem nilpotent_local {D : Submodule k V} (hc : Stable (single T) D) (A : Submodule k V)
    (ht : IsNilpotent T) : LocalAtZero (T.restrict (hc ())) (A.submoduleOf D) := by
  intro p hp x
  obtain ⟨m,hm⟩ := ht
  have hg : IsCoprime (X : k[X]) p :=
    irreducible_X.coprime_iff_not_dvd.mpr (by rwa [X_dvd_iff,coeff_zero_eq_eval_zero])
  obtain ⟨a,b,he⟩ := hg.pow_left (m := m)
  let U := T.restrict (hc ())
  have hn : U ^ m = 0 := by
    unfold U
    rw [End.pow_restrict]
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change (T ^ m) _ = 0
    rw [hm]
    rfl
  have eq := congrArg (aeval U) he
  rw [map_add,mul_comm b p,map_mul,map_pow,aeval_X,hn,mul_zero,zero_add,map_mul,map_one] at eq
  refine ⟨aeval U b x,?_⟩
  change x - (aeval U p) ((aeval U b) x) ∈ _
  rw [← End.mul_apply,eq,End.one_apply,sub_self]
  exact Submodule.zero_mem _

theorem nilpotent (ht : IsNilpotent T) (ha : Stable (single T) A)
    (hc : ∀ i, Stable (single T) (C i)) :
    feasible (single T) A C b n ↔ b ∉ A ⊔ ⨆ i, (C i).map (T ^ n i) :=
  powers ha hc fun i => nilpotent_local (hc i) A ht

end
end HTGeometry.ConstraintRelativity.Profile
