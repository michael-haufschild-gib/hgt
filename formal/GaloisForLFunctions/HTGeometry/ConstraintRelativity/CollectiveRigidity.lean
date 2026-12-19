import GaloisForLFunctions.HTGeometry.ConstraintRelativity.CollectiveActions

/-!
# Rigidity of the complete algebra of joint actions

The dimension between the pure levels and the observed state space
has two contributions. One counts actions which need more than a
single order, the other measures the excess dimension of the
configuration for its full algebra. At zero excess the representation
by the dual is forced, including each marked subspace.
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

variable {A : Subalgebra k (Sites k ι (N+1))} {x : A}
  {r : ι → Dual k (Jet k (N+1)) →ₗ[k] M}

attribute [local instance] finiteScalarJet

def Allows (T : End k M) (P : ι → Submodule k M) (A : Subalgebra k (Sites k ι (N+1))) :=
  ∀ b : A, ∃ L, Prescribes T P b.val L

theorem Allows.implements (h : Allows T P A) (hp : ∀ i f, r i f ∈ P i) (hs : Shifts r T) :
    Implements (D := Branch k (N+1)) r A := by
  intro b hb
  obtain ⟨L,hL⟩ := h ⟨b,hb⟩
  exact ⟨L,hL.fits hp hs⟩

theorem named_sites (h : Allows T P A) (hp : ∀ i f, r i f ∈ P i) (hs : Shifts r T)
    (hz : Function.Injective (observe (D := Branch k (N+1)) r))
    {u : Sites k ι (N+1)} {E : M ≃ₗ[k] Dual k A} (hu : ∀ i, IsUnit (u i))
    (he : Sends r (scaledView (D := Branch k (N+1)) A u) E.toLinearMap)
    (i : ι) (v : M) : v ∈ P i ↔ E v ∈ spaces A i := by
  constructor
  · intro hv
    change E v ∈ LinearMap.range (localMap (evaluations k ι (N+1)) A i).dualMap
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro b hb
    have hb' : b.val i = 0 := hb
    obtain ⟨L,hL⟩ := h b
    have heq := Diagram.intertwines hz he (b := b) (hL.fits hp hs) v
    have h0 : L v = 0 := by
      rw [hL i _ hv]
      exact Finset.sum_eq_zero fun j _ => by rw [hb',map_zero,zero_smul]
    have hx := LinearMap.congr_fun heq 1
    rw [times_apply,mul_one,h0,map_zero,LinearMap.zero_apply] at hx
    exact hx.symm
  · rintro ⟨f,hf⟩
    obtain ⟨c,hc⟩ := hu i
    let g := times (↑c⁻¹) f
    have hg : E (r i g) = E v := by
      rw [← hf,show E (r i g) = _ from he i g]
      change basic A i (times (u i) g) = _
      congr 1
      ext y
      unfold g
      rw [times_apply,times_apply,← mul_assoc,← hc,Units.inv_mul,one_mul]
    exact E.injective hg ▸ hp i g

variable [Fintype ι] [FiniteDimensional k M]

theorem general_minimum (h : Allows T P A) (hi : Invariant T P)
    (ht : T^(N+1) = 0) (hl : Long T P N) : finrank k A ≤ finrank k M := by
  obtain ⟨r,hr,hp,hs⟩ := chains hi ht hl
  exact Diagram.minimum (h.implements hp hs) hr

theorem rigidity (h : Allows T P A) (hx : x.val = fun _ => truncatedRoot k (N+1))
    (hi : Invariant T P) (ht : T^(N+1) = 0) (hl : Long T P N) :
    finrank k M = finrank k A ↔
    ∃ E : M ≃ₗ[k] Dual k A, Identifies E T P (dualShift x) (spaces A) := by
  constructor
  · intro hm
    obtain ⟨r,hr,hp,hs⟩ := chains hi ht hl
    have ha := h.implements hp hs
    have hz := minimum_total ha hr hm.le
    obtain ⟨u,hu,E,he⟩ := (minimum_model ha hr).mp hm
    have ht' : Fits (D := Branch k (N+1)) r x.val T := hx.symm ▸ hs
    exact ⟨E,Diagram.intertwines hz he (b := x) ht',named_sites h hp hs hz hu he⟩
  · rintro ⟨E,_⟩
    exact E.finrank_eq.trans Subspace.dual_finrank_eq

theorem collective_bound (hi : Invariant T P) (ht : T^(N+1) = 0) (hl : Long T P N) :
    finrank k (collective hi ht) ≤ finrank k M :=
  general_minimum (fun b => b.property) hi ht hl

omit [FiniteDimensional k M] in
theorem pure_bound (hi : Invariant T P) (ht : T^(N+1) = 0) :
    ∑ j ∈ Finset.range (N+1), finrank k (level T P j) ≤ finrank k (collective hi ht) := by
  rw [← dimension (necessary hi ht)]
  exact Submodule.finrank_mono (show (splitLaw (necessary hi ht)).toSubmodule ≤
    (collective hi ht).toSubmodule from split_le hi ht)

omit [FiniteDimensional k M] in
theorem no_mixing (hi : Invariant T P) (ht : T^(N+1) = 0) :
    finrank k (collective hi ht) = ∑ j ∈ Finset.range (N+1), finrank k (level T P j) ↔
      collective hi ht = splitLaw (necessary hi ht) := by
  rw [← dimension (necessary hi ht)]
  constructor
  · intro h
    have he := Submodule.eq_of_le_of_finrank_le (show (splitLaw (necessary hi ht)).toSubmodule ≤
      (collective hi ht).toSubmodule from split_le hi ht) h.le
    ext b
    exact (SetLike.ext_iff.mp he b).symm
  · intro h
    exact congrArg (fun A : Subalgebra k (Sites k ι (N+1)) => finrank k A) h

end Filtration

end
end HTGeometry.ConstraintRelativity.Detector.Jets
