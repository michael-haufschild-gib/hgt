import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.OrderOne
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.ScalarDecision
import GaloisForLFunctions.HTGeometry.Distinctions.Physics.SinglePreparation

/-!
# A dichotomy for scalar decision

If the entire scalar hierarchy decides membership of arbitrary binary
energies in a monomial family, then a single first moment suffices.
The deciding preparation can be chosen simultaneously for every family.
-/

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics

open Finset Scalar

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem transfer_observable (E : X → ℝ) (x y : X) :
    observable E (transfer x y) = E x - E y := by
  change finiteTorusCharacterDetuning _ E = _
  simp [finiteTorusCharacterDetuning,transfer,sub_mul,sum_sub_distrib,ite_mul]

/-- Every pair coincidence is detected by the first moment polynomial. -/
theorem first_partition [Nonempty X] {E F : X → ℝ} (h : ∀ w, Preparation w → SameLimit E F w 1)
    (x y : X) (e : E x = E y) : F x = F y := by
  have p := populations_iff.mp h
  have a : observable E (transfer x y) = 0 := by rw [transfer_observable,e,sub_self]
  have d := pair_test p x y a
  rwa [transfer_observable,sub_eq_zero] at d

variable {V : Type*} [DecidableEq V] {K : Finset (Finset V)}

/-- All interactions present on a row have a single largest member
when the family contains constants and is closed under union. -/
private theorem largest_present (h : ∅ ∈ K) (closed : unions K ⊆ K) (s : Finset V) :
    ∃ t ∈ K, t ⊆ s ∧ ∀ u ∈ K, u ⊆ s → u ⊆ t := by
  let A := K.filter fun u => u ⊆ s
  have a : ∅ ∈ A := mem_filter.mpr ⟨h,empty_subset _⟩
  obtain ⟨t,b,large⟩ := exists_max_image A card ⟨∅,a⟩
  obtain ⟨old,sub⟩ := mem_filter.mp b
  refine ⟨t,old,sub,fun u e f => ?_⟩
  have k : t ∪ u ∈ A := mem_filter.mpr
    ⟨closed (mem_unions.mpr ⟨t,old,u,e,rfl⟩),union_subset sub f⟩
  have p := eq_of_subset_of_card_le subset_union_left (large _ k)
  exact p.symm ▸ (subset_union_right : u ⊆ t ∪ u)

variable [Fintype V] {E F : Finset V → ℝ}

/-- A union-closed monomial model contains exactly the functions
constant on rows with matching patterns of present interactions. -/
theorem fits_pattern (h : ∅ ∈ K) (closed : unions K ⊆ K) (E : Finset V → ℝ) :
    Fits K E ↔ ∀ x y, (∀ t ∈ K, t ⊆ x ↔ t ⊆ y) → E x = E y := by
  constructor
  · rintro ⟨c,rfl⟩ x y e
    apply sum_congr rfl
    intro t a
    simp only [e t a]
  intro pattern
  have full : Fits univ E := (fits_iff _ _).mpr fun s n => (n (mem_univ s)).elim
  obtain ⟨c,rfl⟩ := full
  have absent (s : Finset V) : s ∉ K → c s = 0 := by
    refine Finset.strongInductionOn s (p := fun u => u ∉ K → c u = 0) ?_
    intro u ih n
    obtain ⟨t,a,b,all⟩ := largest_present h closed u
    have notSub : ¬u ⊆ t := fun l => n ((Subset.antisymm b l) ▸ a)
    have eq := pattern u t (fun v old => ⟨all v old,fun sub => sub.trans b⟩)
    have rest : (∑ v ∈ univ.erase u, if v ⊆ u then c v else 0) =
        ∑ v ∈ univ.erase u, if v ⊆ t then c v else 0 := by
      apply sum_congr rfl
      intro v d
      by_cases m : v ⊆ u
      · rw [if_pos m]
        by_cases k : v ∈ K
        · rw [if_pos (all v k m)]
        have e := ih v ⟨m,fun p => (mem_erase.mp d).1 (Subset.antisymm m p)⟩ k
        rw [e,ite_self]
      rw [if_neg m,if_neg (fun r => m (r.trans b))]
    unfold energy at eq
    rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),
      if_pos (Subset.refl _),if_neg notSub,eq] at rest
    exact sub_right_inj.mp rest
  apply (fits_iff _ _).mpr
  intro s n
  rw [contrast_detuning,if_pos (mem_univ _),absent s n,mul_zero]

theorem first_order_suffices (h : ScalarDecides K)
    (eq : ∀ w, Preparation w → SameLimit E F w 1) (e : Fits K E) : Fits K F := by
  obtain ⟨a,b⟩ := (scalar_decision _).mp h
  exact (fits_pattern a b F).mpr fun x y p =>
    first_partition eq x y ((fits_pattern a b E).mp e x y p)

/-- One state with rational weights works simultaneously for all
monomial families that are decidable by the full scalar hierarchy. -/
theorem scalar_dichotomy (V : Type*) [DecidableEq V] [Fintype V] :
    ∃ w : Finset V → ℕ, (∀ i, 0 < w i) ∧ Preparation (normalize (fun i => (w i : ℝ))) ∧
      ∀ K : Finset (Finset V), ScalarDecides K ↔
        ∀ E F, SameLimit E F (normalize (fun i => (w i : ℝ))) 1 → (Fits K E ↔ Fits K F) := by
  obtain ⟨w,h,p,s⟩ := integer_ratios (Finset V) 1
  refine ⟨w,h,p,fun K => ⟨?_,?_⟩⟩
  · intro d E F e
    have a := (s 1 le_rfl E F).mp e
    exact ⟨first_order_suffices d a,first_order_suffices d
      (fun v b => (same_limit_iff v).mpr ((same_limit_iff v).mp (a v b)).symm)⟩
  intro d E F e
  exact d E F (e 1 _ p)

#print axioms first_partition
#print axioms fits_pattern
#print axioms first_order_suffices
#print axioms scalar_dichotomy

end GaloisForLFunctions.HTGeometry.Distinctions.Physics
