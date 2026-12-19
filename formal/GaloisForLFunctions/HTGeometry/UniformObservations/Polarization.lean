import GaloisForLFunctions.HTGeometry.UniformObservations.Cubic

/-!
# Symmetric product from three-site returns

An unknown ordered rule is complex linear on the two outer arguments
and conjugate linear on the middle one. Testing only the diagonal on
sums at three sites, with coefficients 0, 1 and i, determines its entire
symmetric part. Sites may repeat. No law of reassociation is needed.
-/

open Matrix Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order

universe u

abbrev Space (X Y : Type u) := Matrix X Y ℂ
abbrev Law (X Y : Type u) := Space X Y → Space X Y → Space X Y → Space X Y

variable {X Y : Type u} {T U : Law X Y}

def site (a : X × Y) : Space X Y := atom a.1 a.2

theorem site_ne (a : X × Y) : site a ≠ 0 := atom_ne _ _

structure Superposes (T : Law X Y) : Prop where
  addL : ∀ A B C D, T (A+B) C D = T A C D + T B C D
  addM : ∀ A B C D, T A (B+C) D = T A B D + T A C D
  addR : ∀ A B C D, T A B (C+D) = T A B C + T A B D
  scaleL : ∀ (z : ℂ) A B C, T (z • A) B C = z • T A B C
  scaleM : ∀ (z : ℂ) A B C, T A (z • B) C = conj z • T A B C
  scaleR : ∀ (z : ℂ) A B C, T A B (z • C) = z • T A B C

def rev (T : Law X Y) : Law X Y := fun A B C => T C B A
def sym (T : Law X Y) : Law X Y := fun A B C => T A B C + T C B A
def response (T : Law X Y) (A : Space X Y) := T A A A

theorem Superposes.reversed (h : Superposes T) : Superposes (rev T) :=
  ⟨fun A B C D => h.addR D C A B, fun A B C D => h.addM D B C A,
    fun A B C D => h.addL C D B A, fun z A B C => h.scaleR z C B A,
    fun z A B C => h.scaleM z C B A, fun z A B C => h.scaleL z C B A⟩

theorem Superposes.symmetrized (h : Superposes T) : Superposes (sym T) := by
  constructor
  · intro A B C D
    simp only [Order.sym, h.addL, h.addR]
    abel
  · intro A B C D
    simp only [Order.sym, h.addM]
    abel
  · intro A B C D
    simp only [Order.sym, h.addL, h.addR]
    abel
  · intro z A B C
    rw [Order.sym, Order.sym, h.scaleL, h.scaleR, smul_add]
  · intro z A B C
    rw [Order.sym, Order.sym, h.scaleM, h.scaleM, smul_add]
  · intro z A B C
    rw [Order.sym, Order.sym, h.scaleR, h.scaleL, smul_add]

theorem Superposes.zeroL (h : Superposes T) (A B : Space X Y) : T 0 A B = 0 := by
  simpa only [zero_smul] using h.scaleL 0 A A B

theorem Superposes.zeroM (h : Superposes T) (A B : Space X Y) : T A 0 B = 0 := by
  simpa only [zero_smul, map_zero] using h.scaleM 0 A A B

theorem Superposes.zeroR (h : Superposes T) (A B : Space X Y) : T A B 0 = 0 := by
  simpa only [zero_smul] using h.scaleR 0 A B B

/-- The third finite difference at zero. -/
def mixed (T : Law X Y) (A B C : Space X Y) :=
  response T (A+B+C) - response T (A+B) - response T (A+C) - response T (B+C) +
    response T A + response T B + response T C

theorem Superposes.expand (h : Superposes T) (A B C : Space X Y) :
    mixed T A B C = sym T A B C + sym T B A C + sym T A C B := by
  simp only [mixed, response, h.addL, h.addM, h.addR, Order.sym]
  abel

theorem Superposes.polarize (h : Superposes T) (A B C : Space X Y) :
    mixed T A B C + I • mixed T A (I • B) C = (2 : ℂ) • sym T A B C := by
  rw [h.expand, h.expand, h.symmetrized.scaleM, h.symmetrized.scaleL,
    h.symmetrized.scaleR, conj_I]
  simp only [smul_add, neg_smul, smul_neg, smul_smul, I_mul_I, one_smul, two_smul]
  abel

variable [Fintype X] [Fintype Y]

theorem standard : Superposes (triple (X := X) (Y := Y)) := by
  refine ⟨triple_add_left, triple_add_mid, triple_add_right, ?_, ?_, ?_⟩
  · intro z A B C
    rw [triple, triple, Matrix.smul_mul, Matrix.smul_mul]
  · intro z A B C
    rw [triple, triple, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Complex.star_def]
  · intro z A B C
    rw [triple, triple, Matrix.mul_smul]

theorem extend {P : Space X Y → Prop}
    (a : ∀ x, P (site x)) (add : ∀ A B, P A → P B → P (A+B))
    (scale : ∀ (z : ℂ) A, P A → P (z • A)) (zero : P 0) (M : Space X Y) : P M := by
  let V : Submodule ℂ (Space X Y) :=
    { carrier := {A | P A}
      zero_mem' := zero
      add_mem' := fun {A B} => add A B
      smul_mem' := scale }
  exact Submodule.eq_top_iff'.mp (full_of_atoms V fun i j => a (i,j)) M

theorem Superposes.ext (h : Superposes T) (g : Superposes U)
    (agree : ∀ a b c, T (site a) (site b) (site c) = U (site a) (site b) (site c)) :
    T = U := by
  funext A B C
  refine extend (P := fun A => T A B C = U A B C) ?_
    (fun M N e f => by rw [h.addL, g.addL, e, f])
    (fun z M e => by rw [h.scaleL, g.scaleL, e]) (by rw [h.zeroL, g.zeroL]) A
  intro a
  refine extend (P := fun B => T (site a) B C = U (site a) B C) ?_
    (fun M N e f => by rw [h.addM, g.addM, e, f])
    (fun z M e => by rw [h.scaleM, g.scaleM, e]) ?_ B
  · intro b
    exact extend (P := fun C => T (site a) (site b) C = U (site a) (site b) C)
      (agree a b) (fun M N e f => by rw [h.addR, g.addR, e, f])
      (fun z M e => by rw [h.scaleR, g.scaleR, e]) (by rw [h.zeroR, g.zeroR]) C
  · rw [h.zeroM, g.zeroM]

/-- Only an on/off choice and a single quarter turn are needed. -/
def Phase (z : ℂ) : Prop := z = 0 ∨ z = 1 ∨ z = I

def Samples (T : Law X Y) : Prop :=
  ∀ (a b c : X × Y) (x y z : ℂ), Phase x → Phase y → Phase z →
    let M := x • site a + y • site b + z • site c
    response T M = cube M

theorem Samples.diff (p : Samples T) (a b c : X × Y) (z : ℂ) (hz : Phase z) :
    mixed T (site a) (z • site b) (site c) =
      mixed triple (site a) (z • site b) (site c) := by
  have e : Phase 1 := .inr (.inl rfl)
  have o : Phase 0 := .inl rfl
  have h := p a b c
  have abc := h 1 z 1 e hz e
  have ab := h 1 z 0 e hz o
  have ac := h 1 0 1 e o e
  have bc := h 0 z 1 o hz e
  have ha := h 1 0 0 e o o
  have hb := h 0 z 0 o hz o
  have hc := h 0 0 1 o o e
  simp only [one_smul, zero_smul, add_zero, zero_add] at abc ab ac bc ha hb hc
  rw [mixed, mixed, abc, ab, ac, bc, ha, hb, hc]
  rfl

theorem Samples.symmetric_part (p : Samples T) (h : Superposes T) :
    sym T = sym triple := by
  apply h.symmetrized.ext standard.symmetrized
  intro a b c
  have real := p.diff a b c 1 (.inr (.inl rfl))
  rw [one_smul] at real
  have imag := p.diff a b c I (.inr (.inr rfl))
  apply smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← h.polarize, ← standard.polarize, real, imag]

theorem Samples.all (p : Samples T) (h : Superposes T) (A : Space X Y) : T A A A = cube A := by
  have e := congrFun (congrFun (congrFun (p.symmetric_part h) A) A) A
  apply smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)
  simpa only [two_smul, sym, cube] using e

#print axioms Superposes.polarize
#print axioms Samples.symmetric_part
#print axioms Samples.all

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order
