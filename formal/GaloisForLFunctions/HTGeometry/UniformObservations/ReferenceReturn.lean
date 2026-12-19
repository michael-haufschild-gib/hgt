import GaloisForLFunctions.HTGeometry.UniformObservations.ReferenceEvolution

/-!
# One or two effective phases at the reference

To test an exact return on the full vector space, test one changed
coordinate on each nontrivial side. A square imposes a common velocity.
A side of size one imposes no test on its own invisible velocity.
-/

open Complex
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion

open Mixture Intrinsic

variable {E : Type*} {N : Set (Set E)} {m : E → E → E} (h : Binary.Responds N m)

def Repeats (U : Path E) : Prop := ∃ t : ℝ, 0 < t ∧ ∀ z, U t z = z

def ForcesReturn (B : Set (E → ℂ)) (p : E → ℂ) : Prop :=
  ∀ U, Evolves B p U → Repeats U

theorem single_period (a : ℝ) : ∃ t : ℝ, 0 < t ∧ oscillation t a = 1 := by
  have p : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  rcases lt_trichotomy a 0 with n|rfl|u
  · refine ⟨-(2 * Real.pi / a),neg_pos.mpr (div_neg_of_pos_of_neg p n),?_⟩
    rw [oscillation,neg_mul,div_mul_cancel₀ _ n.ne,ofReal_neg,ofReal_mul,
      ofReal_ofNat,neg_mul,Complex.exp_neg,exp_two_pi_mul_I,inv_one]
  · exact ⟨1,one_pos,zero_phase _⟩
  exact ⟨2 * Real.pi / a,div_pos p u,by
    rw [oscillation,div_mul_cancel₀ _ u.ne',ofReal_mul,ofReal_ofNat,exp_two_pi_mul_I]⟩

theorem change_iff {I : Type*} [Fintype I] {p : E → I} (g : Function.Surjective p) (o : E) :
    (∃ x, p x ≠ p o) ↔ Fintype.card I ≠ 1 := by
  change _ ↔ ¬ Fintype.card I = 1
  rw [Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨x,n⟩ ⟨y,u⟩
    exact n ((u _).trans (u _).symm)
  intro n
  by_contra e
  push Not at e
  apply n
  refine ⟨p o,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := g y
  exact e x

theorem pivot_returns (o : E) (a b : ℂ) : (∀ z, pivot h o a b z = z) ↔
    ((∃ x, h.roles.row x ≠ h.roles.row o) → a = 1) ∧
    ((∃ y, h.roles.col y ≠ h.roles.col o) → b = 1) := by
  constructor
  · intro f
    have u (i : E) : weightsAt h o a b i = 1 := by
      have g := congrFun (f (point i)) i
      rwa [pivot_at,point_self,mul_one] at g
    constructor
    · rintro ⟨x,d⟩
      exact (on_row_change h a b d).symm.trans (u _)
    rintro ⟨y,d⟩
    exact (on_col_change h a b d).symm.trans (u _)
  rintro ⟨l,r⟩ z
  funext x
  have u : liftPhase (h.roles.row o) a (h.roles.row x) = 1 := by
    rw [liftPhase]
    split
    · rfl
    · next n => exact l ⟨x,n⟩
  have v : liftPhase (h.roles.col o) b (h.roles.col x) = 1 := by
    rw [liftPhase]
    split
    · rfl
    · next n => exact r ⟨x,n⟩
  rw [pivot_at,weightsAt,u,v,one_mul,one_mul]

variable [Fintype E]

theorem return_iff (o : E) (a b t : ℝ) :
    (∀ z, rotation h o a b t z = z) ↔
      (Fintype.card h.roles.L ≠ 1 → oscillation t a = 1) ∧
      (Fintype.card h.roles.R ≠ 1 → oscillation t b = 1) := by
  rw [rotation,pivot_returns,change_iff h.roles.row_onto,change_iff h.roles.col_onto]

theorem repeats_equal (o : E) (a : ℝ) : Repeats (rotation h o a a) := by
  obtain ⟨t,p,r⟩ := single_period a
  exact ⟨t,p,(return_iff h _ _ _ _).mpr ⟨fun _ => r,fun _ => r⟩⟩

theorem one_rate (o : E) (k : Fintype.card h.roles.L = 1 ∨ Fintype.card h.roles.R = 1 ∨
    Fintype.card h.roles.L = Fintype.card h.roles.R) :
    ForcesReturn (accepted (returned N)) (point o) := by
  intro U g
  obtain ⟨a,b,eq,rfl⟩ := (evolves_iff h o U).mp g
  rcases k with l|r|d
  · obtain ⟨t,p,u⟩ := single_period b
    exact ⟨t,p,(return_iff h _ _ _ _).mpr ⟨fun i => (i l).elim,fun _ => u⟩⟩
  · obtain ⟨t,p,u⟩ := single_period a
    exact ⟨t,p,(return_iff h _ _ _ _).mpr ⟨fun _ => u,fun i => (i r).elim⟩⟩
  rw [eq d]
  exact repeats_equal _ _ _

omit [Fintype E] in
theorem energy_change (o : E) (a b c d : ℝ) (x : E) :
    dist (energy h o a b x) (energy h o c d x) ≤ dist a c + dist b d := by
  rw [energy,energy]
  by_cases l : h.roles.row x = h.roles.row o
  · rw [if_pos l,if_pos l,zero_add,zero_add]
    by_cases r : h.roles.col x = h.roles.col o
    · rw [if_pos r,if_pos r,dist_self]
      exact add_nonneg dist_nonneg dist_nonneg
    rw [if_neg r,if_neg r]
    exact le_add_of_nonneg_left dist_nonneg
  rw [if_neg l,if_neg l]
  by_cases r : h.roles.col x = h.roles.col o
  · rw [if_pos r,if_pos r,add_zero,add_zero]
    exact le_add_of_nonneg_right dist_nonneg
  rw [if_neg r,if_neg r]
  exact dist_add_add_le _ _ _ _

#print axioms single_period
#print axioms pivot_returns
#print axioms return_iff
#print axioms repeats_equal
#print axioms one_rate
#print axioms energy_change

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion
