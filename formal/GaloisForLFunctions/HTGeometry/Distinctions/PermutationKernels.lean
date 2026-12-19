import GaloisForLFunctions.HTGeometry.Distinctions.ShortestHistories

/-!
# What relabelling permits on a population orbit

The four joint answer counts are determined by one distance.
Equality of these counts produces a single relabelling of both
states. Consequently every invariant two-state kernel is radial.
All such kernels commute under matrix multiplication.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Motion

open Finset

variable {X R : Type*} [DecidableEq X] {k : ℕ}

def relabel (k : ℕ) (e : Equiv.Perm X) : Equiv.Perm (State X k) where
  toFun s := ⟨_,(card_map e.symm.toEmbedding).trans s.property⟩
  invFun s := ⟨_,(card_map e.toEmbedding).trans s.property⟩
  left_inv s := by
    apply Subtype.ext
    ext x
    simp only [mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
  right_inv s := by
    apply Subtype.ext
    ext x
    simp only [mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]

theorem relabel_gap (e : Equiv.Perm X) (s t : State X k) :
    gap (relabel k e s) (relabel k e t) = gap s t := by
  change ((s.val.map e.symm.toEmbedding) \ (t.val.map e.symm.toEmbedding)).card = _
  rw [← map_sdiff,card_map]; rfl

def jointAnswer (s t : State X k) (x : X) : Bool × Bool :=
  (decide (x ∈ s.val),decide (x ∈ t.val))

def Invariant (M : Matrix (State X k) (State X k) R) :=
  ∀ (e : Equiv.Perm X) s t, M (relabel k e s) (relabel k e t) = M s t

def Radial (M : Matrix (State X k) (State X k) R) :=
  ∀ ⦃s t u v⦄, gap s t = gap u v → M s t = M u v

theorem Radial.invariant {M : Matrix (State X k) (State X k) R} (h : Radial M) :
    Invariant M := fun e s t => h (relabel_gap e s t)

theorem Radial.symm {M : Matrix (State X k) (State X k) R} (h : Radial M) (s t) :
    M s t = M t s := h (gap_comm _ _)

theorem radial_shell [Zero R] [One R] (i : ℕ) : Radial (shell X k R i) := by
  intro s t u v h
  rw [shell_at,shell_at,h]

variable [Fintype X] {s t u v : State X k}

theorem cell_size (s t : State X k) (a b : Bool) :
    Fintype.card (Fibre (jointAnswer s t) (a,b)) =
      if a then (if b then k - gap s t else gap s t)
      else (if b then gap s t else Fintype.card X - (k + gap s t)) := by
  unfold Fibre
  rw [Fintype.card_subtype]
  cases a <;> cases b
  · change _ = Fintype.card X - (k + gap s t)
    rw [← union_card,← card_compl]
    apply congrArg Finset.card
    ext x
    simp only [mem_filter,mem_univ,true_and,jointAnswer,Prod.mk.injEq,
      decide_eq_false_iff_not,mem_compl,mem_union,not_or]
  · change _ = gap s t
    rw [gap_comm]
    apply congrArg Finset.card
    ext x
    simp only [mem_filter,mem_univ,true_and,jointAnswer,Prod.mk.injEq,
      decide_eq_false_iff_not,decide_eq_true_eq,mem_sdiff,and_comm]
  · change _ = gap s t
    apply congrArg Finset.card
    ext x
    simp only [mem_filter,mem_univ,true_and,jointAnswer,Prod.mk.injEq,
      decide_eq_false_iff_not,decide_eq_true_eq,mem_sdiff]
  change _ = k - gap s t
  have e : k - gap s t = (s.val ∩ t.val).card := by have := gap_add s t; omega
  rw [e]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,mem_univ,true_and,jointAnswer,Prod.mk.injEq,
    decide_eq_true_eq,mem_inter]

theorem orbit : gap s t = gap u v ↔
    ∃ e : Equiv.Perm X, relabel k e s = u ∧ relabel k e t = v := by
  constructor
  · intro h
    have r : EqualMass (jointAnswer u v) (jointAnswer s t) := by
      rintro ⟨a,b⟩
      exact ⟨Fintype.equivOfCardEq (by rw [cell_size,cell_size,h])⟩
    obtain ⟨e,w⟩ := equalMass_iff.mp r
    have j (x : X) : (x ∈ u.val ↔ e x ∈ s.val) ∧ (x ∈ v.val ↔ e x ∈ t.val) := by
      have m := congrFun w x
      simp only [Function.comp_apply,jointAnswer,Prod.mk.injEq] at m
      exact ⟨by simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp m.1,
        by simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp m.2⟩
    refine ⟨e,Subtype.ext ?_,Subtype.ext ?_⟩
    · ext x
      change x ∈ s.val.map e.symm.toEmbedding ↔ _
      rw [mem_map_equiv]; exact (j x).1.symm
    ext x
    change x ∈ t.val.map e.symm.toEmbedding ↔ _
    rw [mem_map_equiv]; exact (j x).2.symm
  rintro ⟨e,rfl,rfl⟩
  exact (relabel_gap e s t).symm

theorem invariant_iff {M : Matrix (State X k) (State X k) R} :
    Invariant M ↔ Radial M := by
  refine ⟨fun m s t u v h => ?_,Radial.invariant⟩
  obtain ⟨e,rfl,rfl⟩ := orbit.mp h
  exact (m e s t).symm

theorem Radial.mul [Semiring R] {M N : Matrix (State X k) (State X k) R}
    (m : Radial M) (n : Radial N) : Radial (M * N) := by
  apply invariant_iff.mp
  intro e s t
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (relabel k e)
    (fun z => M (relabel k e s) z * N z (relabel k e t))]
  apply sum_congr rfl
  intro z _
  rw [m.invariant,n.invariant]

theorem Radial.comm [CommSemiring R] {M N : Matrix (State X k) (State X k) R}
    (m : Radial M) (n : Radial N) : M * N = N * M := by
  apply Matrix.ext
  intro s t
  rw [(m.mul n).symm s t,Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro z _
  rw [m.symm t z,n.symm z s,mul_comm]

theorem Radial.pow [Semiring R] {M : Matrix (State X k) (State X k) R}
    (m : Radial M) (i : ℕ) : Radial (M ^ i) := by
  induction i with
  | zero => rw [pow_zero,← shell_zero]; exact radial_shell _
  | succ i ih => rw [pow_succ]; exact ih.mul m

theorem realized (s : State X k) {i : ℕ} (a : i ≤ k) (b : i ≤ Fintype.card X - k) :
    ∃ t, gap s t = i := by
  have p := Nat.mul_pos (Nat.choose_pos a) (Nat.choose_pos b)
  rw [← sphere_size s i,Fintype.card_pos_iff] at p
  obtain ⟨t,h⟩ := p
  exact ⟨t,h⟩

#print axioms cell_size
#print axioms orbit
#print axioms invariant_iff
#print axioms Radial.mul
#print axioms Radial.comm
#print axioms Radial.pow
#print axioms realized

end Motion

end GaloisForLFunctions.HTGeometry.Distinctions
