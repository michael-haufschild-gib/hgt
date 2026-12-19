import GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Consensus

/-!
# Every finite simplicial complex occurs as a nerve of maximal agreement faces

At fixed probability marginals, binary observers can impose arbitrary finite
intersection constraints. One source point must send its entire mass to a
target accepted by every selected observer. A second point fills all remaining
demands. Consequently there is no uniform bound on minimal failure size.
-/

open scoped Classical NNReal
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Consensus.Nerves

open _root_.HTGeometry Finset

universe w

variable {Y : Type*} {I : Type w}

/-- Two additional points supply the mass. -/
abbrev State (Y : Type*) := Option (Option Y)

def observer (s : Set Y) : State Y → Bool
  | none => true
  | some none => false
  | some (some y) => if y ∈ s then true else false

def region (s : Set Y) := {x | observer s x = true}

theorem accepted (s : Set Y) (y : Y) : some (some y) ∈ region s ↔ y ∈ s := by
  simp [region, observer]

section Model

variable [Fintype Y]

def unitMass (Y : Type*) [Fintype Y] : ℝ≥0 := ((Fintype.card Y : ℝ≥0) + 1)⁻¹

theorem unit_pos (Y : Type*) [Fintype Y] : 0 < unitMass Y :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos zero_le zero_lt_one)

def supply (Y : Type*) [Fintype Y] : State Y → ℝ≥0
  | none => unitMass Y
  | some none => Fintype.card Y * unitMass Y
  | some (some _) => 0

def demand (Y : Type*) [Fintype Y] : State Y → ℝ≥0
  | none => 0
  | some _ => unitMass Y

private theorem total (Y : Type*) [Fintype Y] :
    unitMass Y + Fintype.card Y * unitMass Y = 1 := by
  calc
    _ = ((Fintype.card Y : ℝ≥0) + 1) * unitMass Y := by rw [add_mul, one_mul, add_comm]
    _ = 1 := mul_inv_cancel₀ (ne_of_gt (add_pos_of_nonneg_of_pos zero_le zero_lt_one))

theorem probabilities (Y : Type*) [Fintype Y] :
    nnProfileMass (supply Y) = 1 ∧ nnProfileMass (demand Y) = 1 := by
  constructor
  · simp [nnProfileMass, supply, Fintype.sum_option, total]
  simp only [nnProfileMass, Fintype.sum_option, demand, sum_const, card_univ, nsmul_eq_mul,
    zero_add]
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, total]

/-- Give the first source one target. The second source meets all other demands. -/
def flow (j : Y) : State Y → State Y → ℝ≥0
  | none, some (some y) => if y = j then unitMass Y else 0
  | some none, some none => unitMass Y
  | some none, some (some y) => if y = j then 0 else unitMass Y
  | _, _ => 0

private theorem remainder (j : Y) :
    unitMass Y + ∑ y, (if y = j then 0 else unitMass Y) = Fintype.card Y * unitMass Y := by
  calc
    _ = (∑ y, if y = j then unitMass Y else 0) +
        ∑ y, (if y = j then 0 else unitMass Y) := by rw [Fintype.sum_ite_eq']
    _ = ∑ _ : Y, unitMass Y := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      by_cases e : y = j <;> simp [e]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

def plan (j : Y) : FiniteNNCoupling (supply Y) (demand Y) where
  plan := flow j
  row := by
    rintro (_ | _ | x)
    · simp [Fintype.sum_option, flow, supply]
    · simpa only [Fintype.sum_option, flow, supply, zero_add] using remainder j
    simp [flow, supply]
  col := by
    rintro (_ | _ | y)
    · simp [flow, demand]
    · simp [Fintype.sum_option, flow, demand]
    by_cases e : y = j <;> simp [Fintype.sum_option, flow, demand, e]

private theorem closed_plan {s : Set Y} {j : Y} (h : j ∈ s) : Closed (plan j) (region s) := by
  rintro (_ | _ | x) hx z hz
  · rcases z with _ | _ | y
    · rfl
    · rfl
    by_cases e : y = j
    · subst y
      exact (hz ((accepted _ _).mpr h)).elim
    exact if_neg e
  · simp [region, observer] at hx
  rcases z with _ | _ | y <;> rfl

private theorem supply_le {s : Set Y} (hs : s.Nonempty) :
    part (region s) (supply Y) ≤ part (region s) (demand Y) := by
  obtain ⟨y, k⟩ := hs
  have src : part (region s) (supply Y) = unitMass Y := by
    simp [part, Fintype.sum_option, supply, region, observer]
  rw [src]
  have m := (accepted s y).mpr k
  exact (show unitMass Y ≤ (if some (some y) ∈ region s then demand Y (some (some y)) else 0)
    by rw [if_pos m]; exact le_rfl).trans
      (single_le_sum (f := fun z => if z ∈ region s then demand Y z else 0)
        (fun _ _ => zero_le) (mem_univ _))

private theorem observer_iff {s : Set Y} (hs : s.Nonempty)
    (γ : FiniteNNCoupling (supply Y) (demand Y)) :
    nnCouplingAgreementMass γ.plan (observer s) = nnObserverCapacity (supply Y) (demand Y)
      (observer s) ↔ Closed γ (region s) := by
  rw [maximal]
  constructor
  · intro h
    exact (outgoing γ _).2.mp ((h true).trans (min_eq_left (supply_le hs)))
  intro h k
  have f : Full γ (region s) := (full_iff _ _).mpr (Or.inl h)
  cases k
  · have e : {z | observer s z = false} = (region s)ᶜ := Set.ext fun _ => Bool.eq_false_iff
    rw [e]
    exact (full_compl _ _).mpr f
  exact f

/-- The joint optimum exists exactly when the allowed target sets intersect. -/
theorem intersection [Nonempty Y] (D : I → Set Y) (h : ∀ i, (D i).Nonempty) :
    Simultaneous (fun i => observer (D i)) (supply Y) (demand Y) ↔ ∃ y, ∀ i, y ∈ D i := by
  constructor
  · rintro ⟨γ, opt⟩
    by_cases e : Nonempty I
    · obtain ⟨i⟩ := e
      have all (k : I) := (observer_iff (h k) γ).mp (opt k)
      have z : γ.plan none none = 0 :=
        (sum_eq_zero_iff_of_nonneg fun _ _ => zero_le).mp (γ.col none) none (mem_univ _)
      have w : γ.plan none (some none) = 0 :=
        all i none rfl _ (by simp [region, observer])
      have hit : ∃ y, γ.plan none (some (some y)) ≠ 0 := by
        by_contra k
        have vanish (y : Y) : γ.plan none (some (some y)) = 0 :=
          not_not.mp fun n => k ⟨y, n⟩
        have r := γ.row none
        rw [Fintype.sum_option, Fintype.sum_option, z, w, sum_eq_zero (fun y _ => vanish y),
          zero_add, zero_add] at r
        exact (ne_of_gt (unit_pos Y)) r.symm
      obtain ⟨y, m⟩ := hit
      refine ⟨y, fun k => (accepted _ _).mp ?_⟩
      by_contra n
      exact m (all k none rfl _ n)
    exact ⟨Classical.choice inferInstance, fun i => (e ⟨i⟩).elim⟩
  rintro ⟨j, m⟩
  exact ⟨plan j, fun i => (observer_iff (h i) _).mpr (closed_plan (m i))⟩

end Model

/-- A family of feasible subcollections of binary observers, for fixed probabilities. -/
def Realizable (C : Set (Set I)) : Prop :=
  ∃ (X : Type w) (_ : Fintype X) (u v : X → ℝ≥0) (F : I → X → Bool),
    nnProfileMass u = 1 ∧ nnProfileMass v = 1 ∧
    ∀ J : Set I, J ∈ C ↔ Simultaneous (fun j : J => F j.val) u v

/-- On a finite index set the only constraints are downward closure, the empty face
and all one-point faces. -/
theorem realizable_iff [Fintype I] (C : Set (Set I)) :
    Realizable C ↔ ∅ ∈ C ∧ (∀ i, {i} ∈ C) ∧
      ∀ s ∈ C, ∀ t ⊆ s, t ∈ C := by
  constructor
  · rintro ⟨X, f, u, v, F, hu, hv, k⟩
    have m := hu.trans hv.symm
    refine ⟨(k _).mpr ?_, fun i => (k _).mpr ?_, ?_⟩
    · exact ⟨nnObserverMaximalCoupling u v (fun _ => false) m,
        fun i => (Set.notMem_empty _ i.property).elim⟩
    · refine ⟨nnObserverMaximalCoupling u v (F i) m, ?_⟩
      rintro ⟨j, h⟩
      obtain rfl := Set.mem_singleton_iff.mp h
      exact nnObserverMaximalCoupling_agreement _ _ _ m
    intro s hs t h
    obtain ⟨γ, e⟩ := (k s).mp hs
    exact (k t).mpr ⟨γ, fun j => e ⟨j.val, h j.property⟩⟩
  rintro ⟨empty, single, down⟩
  letI : Nonempty C := ⟨⟨∅, empty⟩⟩
  let D (i : I) : Set C := {s | i ∈ s.val}
  have live (i : I) : (D i).Nonempty := ⟨⟨{i}, single i⟩, Set.mem_singleton _⟩
  refine ⟨State C, inferInstance, supply C, demand C, fun i => observer (D i),
    (probabilities C).1, (probabilities C).2, fun J => ?_⟩
  rw [intersection (fun j : J => D j.val) (fun j => live j.val)]
  exact ⟨fun h => ⟨⟨J, h⟩, fun i => i.property⟩,
    fun ⟨s, hs⟩ => down s.val s.property J fun i hi => hs ⟨i, hi⟩⟩

/-- The full family can be the only failure, for every size at least two. -/
theorem arbitrary_arity (I : Type w) [Fintype I] [Nontrivial I] :
    Realizable {J : Set I | J ≠ Set.univ} := by
  rw [realizable_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro e
    obtain ⟨x, _, _⟩ := Nontrivial.exists_pair_ne (α := I)
    exact Set.notMem_empty x (e.symm ▸ Set.mem_univ x)
  · intro i e
    obtain ⟨x, hx⟩ := exists_ne i
    exact hx (Set.mem_singleton_iff.mp (e.symm ▸ Set.mem_univ x))
  intro s hs t h e
  exact hs (Set.eq_univ_of_forall fun x => h (e.symm ▸ Set.mem_univ x))

#print axioms intersection
#print axioms realizable_iff
#print axioms arbitrary_arity

end GaloisForLFunctions.HTGeometry.Distinctions.Reconstruction.Consensus.Nerves
