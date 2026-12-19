import GaloisForLFunctions.HTGeometry.ConstraintRelativity.FilteredSiteAlgebra

/-!
# A full chain of local questions

A vector surviving N-1 applications of an operator with Tᴺ = 0 generates
a copy of the dual of k[t]/tᴺ. The local shift acts by precomposition
with multiplication by t. This supplies an injection without choosing
a basis of the entire state space.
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

theorem chain_independence {v : M} (he : (T^(N+1)) v = 0) (hv : (T^N) v ≠ 0)
    {c : ℕ → k} (hc : (∑ j ∈ Finset.range (N+1), c j • (T^j) v) = 0) :
    ∀ j ≤ N, c j = 0 := by
  induction N generalizing v c with
  | zero =>
    intro j hj
    have hi : j = 0 := by omega
    rw [hi]
    rw [Finset.sum_range_one] at hc
    exact (smul_eq_zero.mp hc).resolve_right hv
  | succ n ih =>
    have h : (∑ j ∈ Finset.range (n+1),
        c (j+1) • (T^j) (T v)) + c 0 • v = 0 := by
      rw [Finset.sum_range_succ'] at hc
      simpa only [pow_succ T,pow_zero,End.mul_apply,End.one_apply] using hc
    have he' : (T^(n+1)) (T v) = 0 := by rw [← End.mul_apply,← pow_succ,he]
    have hb := congrArg (T^(n+1)) h
    rw [map_add,map_sum,map_smul,map_zero,Finset.sum_eq_zero,zero_add] at hb
    · have hz : c 0 = 0 := (smul_eq_zero.mp hb).resolve_right hv
      rw [hz,zero_smul,add_zero] at h
      have ht : (T^n) (T v) ≠ 0 := by rw [← End.mul_apply,← pow_succ];exact hv
      rintro (_|j) hj
      · exact hz
      · exact ih he' ht (c := fun j => c (j+1)) h j (by omega)
    · intro j _
      rw [map_smul,← End.mul_apply,← pow_add,Nat.add_comm (n+1) j,pow_add,End.mul_apply,
        he',map_zero,smul_zero]

def chain (T : End k M) (v : M) (N : ℕ) : Dual k (Jet k (N+1)) →ₗ[k] M where
  toFun f := ∑ j ∈ Finset.range (N+1), f (mon (N+1) (N-j) 1) • (T^j) v
  map_add' f g := by simp only [LinearMap.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [LinearMap.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem chain_injective {v : M} (he : T^(N+1) = 0) (hv : (T^N) v ≠ 0) :
    Function.Injective (chain T v N) := by
  rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
  intro f hf
  have hc := chain_independence (v := v) (T := T) (N := N) (by rw [he];rfl) hv
    (c := fun j => f (mon (N+1) (N-j) 1)) (LinearMap.mem_ker.mp hf)
  ext a
  rw [LinearMap.zero_apply]
  conv_lhs => rw [← decompose k a,map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hit := hc (N-j) (by omega)
  rw [Finset.mem_range] at hj
  rw [show N-(N-j) = j by omega] at hit
  have hs (c : k) : mon (N+1) j c = c • mon (N+1) j (1 : k) := by
    rw [← mon_smul,smul_eq_mul,mul_one]
  rw [hs,map_smul,hit,smul_zero]

theorem chain_shift (v : M) (he : T^(N+1) = 0) (f : Dual k (Jet k (N+1))) :
    T (chain T v N f) = chain T v N (times (truncatedRoot k (N+1)) f) := by
  let z := truncatedRoot k (N+1)
  change T (∑ j ∈ Finset.range (N+1), f (mon (N+1) (N-j) 1) • (T^j) v) =
    ∑ j ∈ Finset.range (N+1), times z f (mon (N+1) (N-j) 1) • (T^j) v
  rw [map_sum,Finset.sum_range_succ,Finset.sum_range_succ' (fun j =>
    times z f (mon (N+1) (N-j) 1) • (T^j) v),map_smul,← End.mul_apply,← pow_succ',
    he,LinearMap.zero_apply,smul_zero,add_zero,times_apply,Nat.sub_zero]
  unfold z
  rw [shift_mon,mon_last le_rfl,map_zero,zero_smul,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [map_smul,times_apply,shift_mon,show N-(j+1)+1 = N-j by omega,
    pow_succ' T j,End.mul_apply]

def Long (T : End k M) (P : ι → Submodule k M) (N : ℕ) :=
  ∀ i, ∃ u ∈ P i, (T^N) u ≠ 0

theorem chains (h : Invariant T P) (he : T^(N+1) = 0) (hl : Long T P N) :
    ∃ r : ι → Dual k (Jet k (N+1)) →ₗ[k] M,
      (∀ i, Function.Injective (r i)) ∧ (∀ i f, r i f ∈ P i) ∧
        Fits (D := Branch k (N+1)) r (fun _ => truncatedRoot k (N+1)) T := by
  choose v hv hv' using hl
  refine ⟨fun i => chain T (v i) N,fun i => chain_injective he (hv' i),?_,
    fun i f => chain_shift (v i) he f⟩
  intro i f
  change (∑ j ∈ Finset.range (N+1), f (mon (N+1) (N-j) 1) • (T^j) (v i)) ∈ P i
  apply (P i).sum_mem
  exact fun j _ => (P i).smul_mem _ (h.pow j i _ (hv i))

end Filtration

end
end HTGeometry.ConstraintRelativity.Detector.Jets
