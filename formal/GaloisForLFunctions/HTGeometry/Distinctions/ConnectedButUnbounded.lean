import GaloisForLFunctions.HTGeometry.Distinctions.TwoReadings

/-!
# Connected answers can still allow a change of reading

Read a natural number or its successor. Every two answers
are connected, and every finite sample gives bounded
answers. An unbounded sample can switch readings while
leaving all those experiments unchanged.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Samples

open Statements.Tests Statements.Tests.Collections

variable {X Y Z I J W : Type*} {x y : X} {a b c d : Z}
  {i j : I} {F : I → X → Z} {f g : X → Z}

variable {A B : Sample X Z} {U V : Set Z} {S : Set X}
  {T : Sample X Z → Set Z} {L : Set (Sample X Z) → Set (Sample X Z)}


def stepPair := duo (id : ℕ → ℕ) Nat.succ

theorem reaches_from_zero (n : ℕ) : n ∈ ball id Nat.succ n {0} := by
  induction n with
  | zero => exact rfl
  | succ n ih => exact ⟨n,ih,.inr (.inl ⟨n,rfl,rfl⟩)⟩

theorem all_connected (a b : ℕ) : b ∈ ball id Nat.succ (a+b) {a} := by
  rw [ball_add]
  exact ball_mono _ _ b (Set.singleton_subset_iff.mpr
    (ball_reverse (reaches_from_zero a))) (reaches_from_zero b)

theorem cannot_exceed {n z : ℕ} (p : z ∈ ball id Nat.succ n {0}) : z ≤ n := by
  induction n generalizing z with
  | zero => exact (show z = 0 from p).le
  | succ n ih =>
    obtain ⟨x,t,k⟩ := p
    have l := ih t
    rcases k with rfl|⟨a,rfl,rfl⟩|⟨a,rfl,rfl⟩
    · exact Nat.le_trans l (Nat.le_succ _)
    · exact Nat.succ_le_succ l
    change a.succ ≤ n at l
    change a ≤ n+1
    omega

theorem unbounded : ¬Bounded id Nat.succ := by
  rintro ⟨n,h⟩
  exact (Nat.lt_irrefl _) (cannot_exceed (h 0 n.succ))

theorem connected_not_rigid : ¬Rigid stepPair := fun h =>
  (two_rigid.mp h).elim (fun e => (by decide : (0 : ℕ) ≠ 1) (congrFun e 0)) unbounded

def limited (U : Set ℕ) := ∃ n, ∀ z ∈ U, z ≤ n

theorem common_limited : Common id Nat.succ limited := by
  intro A
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n+1,?_⟩
    rintro _ ⟨x,t,rfl⟩
    have k := h (label id x) ⟨_,t,rfl⟩
    cases x with
    | inl a => exact Nat.succ_le_succ k
    | inr a => exact Nat.le_trans k (Nat.le_succ _)
  rintro ⟨n,h⟩
  refine ⟨n,?_⟩
  rintro _ ⟨x,t,rfl⟩
  have k := h (label Nat.succ x) ⟨_,t,rfl⟩
  cases x with
  | inl a => exact Nat.le_trans (Nat.le_succ a) k
  | inr a => exact k

def switching := select id Nat.succ limited

theorem switching_available : Available stepPair switching := common_limited.dual

theorem bounded_sample {A : Sample ℕ ℕ} (p : limited (report id A)) :
    switching A = report id A := if_pos p

theorem changes_at_infinity :
    switching (sample Set.univ ∅) ≠ report id (sample Set.univ ∅) := by
  have m : report (id : ℕ → ℕ) (sample Set.univ ∅) = Set.univ := by
    rw [at_sample,Set.image_id,Set.union_empty]
  have l : ¬limited (Set.univ : Set ℕ) := by
    rintro ⟨n,t⟩
    exact (Nat.lt_irrefl _) (t (n+1) (Set.mem_univ _))
  rw [switching,select,m,if_neg l,at_sample,Set.union_empty]
  intro e
  obtain ⟨n,_,p⟩ := (show 0 ∈ Nat.succ '' Set.univ by rw [e]; exact Set.mem_univ _)
  exact Nat.succ_ne_zero n p

#print axioms reaches_from_zero
#print axioms all_connected
#print axioms cannot_exceed
#print axioms unbounded
#print axioms connected_not_rigid
#print axioms common_limited
#print axioms switching_available
#print axioms bounded_sample
#print axioms changes_at_infinity

end Samples

end GaloisForLFunctions.HTGeometry.Distinctions
