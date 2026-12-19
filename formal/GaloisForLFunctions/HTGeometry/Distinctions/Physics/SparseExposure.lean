import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ModelMembership

/-!
# Exposure without closure under subfaces

Fix a missing face s. Take the smallest nonempty subset of s not
covered by any supplied face lying inside s. If its size is r, then the
first possible response to adding s lies between r and 2^(r−1) copies.
Only the old faces contained in s can affect the exact answer.
-/

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset

variable {V : Type*} [DecidableEq V] {K L : Finset (Finset V)}
  {s u : Finset V} {m : ℕ}

/-- No supplied face lies in the closed interval from u to s. -/
def Uncovered (K : Finset (Finset V)) (s u : Finset V) :=
  u.Nonempty ∧ u ⊆ s ∧ ∀ t ∈ K, t ⊆ s → ¬ u ⊆ t

variable [Fintype V]

/-- Projection to the proposed face removes all outside constraints. -/
theorem Exposes.restrict (e : Exposes K m s)
    (h : ∀ t ∈ L, t ⊆ s → t ∈ K) : Exposes L m s := by
  obtain ⟨z,r,a,n⟩ := e
  refine ⟨send (fun x => x ∩ s) z, send_realizes _ r, ?_, ?_⟩
  · intro t ht
    rw [projected_tally]
    split
    next b => exact a t (h t ht b)
    rfl
  rwa [projected_tally,if_pos (Subset.refl _)]

theorem exposure_local (h : ∀ t ⊆ s, t ∈ K ↔ t ∈ L) :
    Exposes K m s ↔ Exposes L m s :=
  ⟨fun e => e.restrict fun t a b => (h t b).mpr a,
    fun e => e.restrict fun t a b => (h t b).mp a⟩

private theorem positive_exposure (e : Exposes K m s) :
    ∃ z, SpectralCharacterReplicaRealizes m z ∧ Silent K z ∧ 0 < tally id z s := by
  obtain ⟨z,r,a,n⟩ := e
  by_cases p : 0 < tally id z s
  · exact ⟨z,r,a,p⟩
  have neg (t : Finset V) : tally id (-z) t = -tally id z t := by
    unfold tally
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    by_cases b : t ⊆ x <;> simp [b]
  refine ⟨-z,?_,fun t h => by rw [neg,a t h,neg_zero],by rw [neg]; omega⟩
  obtain ⟨p,q,hp,hq,k⟩ := r
  refine ⟨q,p,hq,hp,fun x => ?_⟩
  rw [Pi.neg_apply,k,neg_sub]

/-- Choose a missing reading from each negative row failing s. On
every intermediate face containing all chosen readings the extra rows
have nonnegative weight. -/
theorem uncovered_of_exposes (e : Exposes K m s) :
    ∃ u, Uncovered K s u ∧ u.card ≤ m := by
  obtain ⟨z,r,a,pos⟩ := positive_exposure e
  have bal := spectralCharacterBalanced_of_replicaRealizes r
  let N := univ.filter fun x => z x < 0 ∧ ¬ s ⊆ x
  have bound : N.card ≤ spectralCharacterPositiveMass z := by
    rw [spectralCharacterPositiveMass, sum_toNat_eq_sum_neg_toNat_of_spectralCharacterBalanced bal]
    unfold N
    rw [card_filter]
    apply sum_le_sum
    intro x _
    split_ifs <;> omega
  have pick (x : N) : ∃ i ∈ s, i ∉ x.val :=
    not_subset.mp (mem_filter.mp x.property).2.2
  choose f within misses using pick
  let u := N.attach.image f
  have sub : u ⊆ s := image_subset_iff.mpr fun x _ => within x
  have forced (t : Finset V) (lo : u ⊆ t) (hi : t ⊆ s) : 0 < tally id z t := by
    apply pos.trans_le
    apply sum_le_sum
    intro x _
    simp only [id_eq]
    by_cases full : s ⊆ x
    · rw [if_pos full, if_pos (hi.trans full)]
    rw [if_neg full]
    by_cases b : t ⊆ x
    · rw [if_pos b]
      apply le_of_not_gt
      intro neg
      let y : N := ⟨x,mem_filter.mpr ⟨mem_univ x,neg,full⟩⟩
      exact misses y (b (lo (mem_image.mpr ⟨y,mem_attach _ _,rfl⟩)))
    rw [if_neg b]
  refine ⟨u,⟨nonempty_iff_ne_empty.mpr ?_,sub,?_⟩,?_⟩
  · intro empty
    have p := forced ∅ (by rw [empty]) (empty_subset _)
    rw [tally_empty, show ∑ x, z x = 0 from bal] at p
    exact lt_irrefl _ p
  · intro t ht hi lo
    exact (forced t lo hi).ne' (a t ht)
  have v : u.card ≤ N.attach.card := card_image_le
  rw [card_attach] at v
  exact v.trans (bound.trans (spectralCharacterPositiveMass_le_of_replicaRealizes r))

/-- A cube with the remaining positions held at yes detects precisely
the interval of faces from u to s. -/
theorem Uncovered.exposes (h : Uncovered K s u) (m : ℕ)
    (enough : 2 ^ (u.card - 1) ≤ m) : Exposes K m s := by
  refine ⟨translated u (s \ u),translated_realizes ⟨h.1,enough⟩ _,?_,?_⟩
  · intro t ht
    rw [translated_tally]
    apply if_neg
    intro e
    have small : t ⊆ s := by
      intro i a
      by_cases p : i ∈ s \ u
      · exact (mem_sdiff.mp p).1
      have k : i ∈ t \ (s \ u) := mem_sdiff.mpr ⟨a,p⟩
      exact h.2.1 (e ▸ k)
    exact h.2.2 t ht small (e ▸ (Finset.sdiff_subset : t \ (s \ u) ⊆ t))
  rw [translated_tally,Finset.sdiff_sdiff_eq_self h.2.1,if_pos rfl]
  exact pow_ne_zero _ (by norm_num)

#print axioms exposure_local
#print axioms uncovered_of_exposes
#print axioms Uncovered.exposes

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
