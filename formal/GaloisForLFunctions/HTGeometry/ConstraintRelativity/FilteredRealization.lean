import GaloisForLFunctions.HTGeometry.ConstraintRelativity.FiltrationActions

/-!
# Which filtered algebras can one observe?

Every increasing unital multiplicative filtration of functions which
is full from N on occurs as the levels of subspaces invariant under
one operator T with Tᴺ = 0. If every site has a chain of length N,
the smallest ambient dimension is the sum of the dimensions below N.
The configuration at equality is the dual of the split algebra.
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

/-- A simultaneous polynomial prescription with the actual
coefficients at each site. -/
def Prescribes (T : End k M) (P : ι → Submodule k M)
    (b : Sites k ι N) (L : End k M) : Prop :=
  ∀ i, ∀ u ∈ P i, L u = ∑ j ∈ Finset.range N, row k N j (b i) • (T^j) u

theorem prescription {b : Sites k ι N} (h : Valid N F) (hf : ∀ i, F i ≤ level T P i)
    (hb : b ∈ splitLaw h) : ∃ L, Prescribes T P b L := by
  have hl (j : ℕ) : ∃ L : End k M, ∀ i, ∀ u ∈ P i,
      L u = row k N j (b i) • (T^j) u := by
    by_cases hj : j < N
    · exact hf j (hb _ hj)
    · have hc : coeff j b ∈ F j := by
        rw [h.2.2.2 j (by omega)];exact Submodule.mem_top
      exact hf j hc
  choose L hL using hl
  refine ⟨∑ j ∈ Finset.range N, L j,?_⟩
  intro i u hu
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hL j i u hu

variable {r : ι → Dual k (Jet k N) →ₗ[k] M}

theorem Prescribes.fits {b : Sites k ι N} {L : End k M} (h : Prescribes T P b L)
    (hr : ∀ i f, r i f ∈ P i) (ht : Shifts r T) :
    Fits (D := Branch k N) r b L :=
  fun i f => (h i _ (hr i f)).trans (polynomial ht i _ f).symm

theorem implements (h : Valid N F) (hf : ∀ i, F i ≤ level T P i)
    (hr : ∀ i f, r i f ∈ P i) (ht : Shifts r T) :
    Implements (D := Branch k N) r (splitLaw h) := by
  intro b hb
  obtain ⟨L,hL⟩ := prescription h hf hb
  exact ⟨L,hL.fits hr ht⟩

variable [Fintype ι]

/-- The construction attaining the sum of the dimensions. -/
theorem realization (h : Valid (N+1) F) :
    let A := splitLaw h
    let S := dualShift (control h)
    Invariant S (spaces A) ∧ S^(N+1) = 0 ∧ Long S (spaces A) N ∧
    level S (spaces A) = F ∧
    finrank k (Dual k A) = ∑ j ∈ Finset.range (N+1), finrank k (F j) :=
  ⟨invariant (x := control h) rfl,nilpotent (x := control h) rfl,
    long (x := control h) rfl (full h),recovers h,Subspace.dual_finrank_eq.trans (dimension h)⟩

variable [FiniteDimensional k M]

/-- It suffices to request that the given filtration be contained
in the one observed. -/
theorem lower (h : Valid (N+1) F) (hf : ∀ i, F i ≤ level T P i)
    (hi : Invariant T P) (ht : T^(N+1) = 0) (hl : Long T P N) :
    ∑ j ∈ Finset.range (N+1), finrank k (F j) ≤ finrank k M := by
  haveI : FiniteDimensional k (Jet k (N+1)) := finite_jet k _
  obtain ⟨r,hr,hp,hs⟩ := chains hi ht hl
  rw [← dimension h]
  exact Diagram.minimum (implements h hf hp hs) hr

theorem size_bound (hi : Invariant T P) (ht : T^(N+1) = 0) (hl : Long T P N) :
    ∑ j ∈ Finset.range (N+1), finrank k (level T P j) ≤ finrank k M :=
  lower (necessary hi ht) (fun _ => le_rfl) hi ht hl

local instance finiteScalarJet (k : Type*) [Field k] (N : ℕ) : FiniteDimensional k (Jet k N) :=
  finite_jet k N

omit [FiniteDimensional k M] [Fintype ι] in
/-- In a minimum realization there are no extra local states outside
the chains. Every local question must annihilate the kernel of
restriction to that site. -/
theorem space_le (h : Valid N F) (hf : ∀ i, F i ≤ level T P i)
    (hr : ∀ i f, r i f ∈ P i) (hs : Shifts r T)
    (hz : Function.Injective (observe (D := Branch k N) r))
    {u : Sites k ι N} {E : M ≃ₗ[k] Dual k (splitLaw h)}
    (he : Sends r (scaledView (D := Branch k N) (splitLaw h) u) E.toLinearMap)
    (i : ι) (v : M) (hv : v ∈ P i) : E v ∈ spaces (splitLaw h) i := by
  change E v ∈ LinearMap.range (localMap (evaluations k ι N) (splitLaw h) i).dualMap
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
  intro b hb
  have hb' : b.val i = 0 := hb
  obtain ⟨L,hL⟩ := prescription h hf b.property
  have heq := Diagram.intertwines hz he (b := b) (hL.fits hr hs) v
  have h0 : L v = 0 := by
    rw [hL i _ hv]
    exact Finset.sum_eq_zero fun j _ => by rw [hb',map_zero,zero_smul]
  have hx := LinearMap.congr_fun heq 1
  rw [times_apply,mul_one,h0,map_zero,LinearMap.zero_apply] at hx
  exact hx.symm

omit [FiniteDimensional k M] [Fintype ι] in
theorem le_space (h : Valid N F) (hr : ∀ i f, r i f ∈ P i)
    {u : Sites k ι N} (hu : ∀ i, IsUnit (u i)) {E : M ≃ₗ[k] Dual k (splitLaw h)}
    (he : Sends r (scaledView (D := Branch k N) (splitLaw h) u) E.toLinearMap)
    (i : ι) (v : M) (hv : E v ∈ spaces (splitLaw h) i) : v ∈ P i := by
  obtain ⟨f,hf⟩ := hv
  obtain ⟨c,hc⟩ := hu i
  let g := times (↑c⁻¹) f
  have hg : E (r i g) = E v := by
    rw [← hf,show E (r i g) = _ from he i g]
    change basic (splitLaw h) i (times (u i) g) = _
    congr 1
    ext y
    unfold g
    rw [times_apply,times_apply,← mul_assoc,← hc,Units.inv_mul,one_mul]
  exact E.injective hg ▸ hr i g

/-- All minimum configurations are isomorphic, with the operator
and each site subspace retained. -/
theorem unique_minimum (h : Valid (N+1) F) (hf : ∀ i, F i ≤ level T P i)
    (hi : Invariant T P) (ht : T^(N+1) = 0) (hl : Long T P N)
    (hm : finrank k M ≤ ∑ j ∈ Finset.range (N+1), finrank k (F j)) :
    ∃ E : M ≃ₗ[k] Dual k (splitLaw h),
       Identifies E T P (dualShift (control h)) (spaces (splitLaw h)) := by
  obtain ⟨r,hr,hp,hs⟩ := chains hi ht hl
  rw [← dimension h] at hm
  have ha := implements h hf hp hs
  have hz := minimum_total ha hr hm
  obtain ⟨u,hu,E,he⟩ := (minimum_model ha hr).mp (le_antisymm hm (Diagram.minimum ha hr))
  exact ⟨E,Diagram.intertwines hz he (b := control h) hs,fun i v =>
    ⟨space_le h hf hp hs hz he i v,le_space h hp hu he i v⟩⟩

end Filtration

end
end HTGeometry.ConstraintRelativity.Detector.Jets
