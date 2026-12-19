import GaloisForLFunctions.HTGeometry.Distinctions.OrderOfInvisibility
import Mathlib.Data.ZMod.Basic

/-!
# Parity tests cost one observation after reduction modulo two

Take finite symmetric differences of individual answer
classes and the constant test. In characteristic two
restricting a distribution by any such test is a sum
of restrictions to individual answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws Observations

namespace Gap

variable {I X R : Type*} {F : I → Setoid X} {x y o : X} {i j : I}
  {A B : Set I} {C U V P Q : Set X} {d : ℕ}


def SeparateOn (F : I → Setoid X) (C : Set X) :=
  ∀ x ∈ C, ∀ y ∈ C, (∀ i, F i x y) → x = y

theorem SeparateOn.subset (h : SeparateOn F U) (u : V ⊆ U) : SeparateOn F V :=
  fun x a y b => h x (u a) y (u b)

inductive Query (F : I → Setoid X) : Set X → Prop
  | full : Query F Set.univ
  | atom (i : I) (x : X) : Query F {y | F i x y}
  | xor {P Q : Set X} : Query F P → Query F Q → Query F (toggle P Q)

theorem Query.complement (h : Query F P) : Query F Pᶜ := by
  have e : toggle Set.univ P = Pᶜ := by
    ext x
    rw [mem_toggle,Set.mem_compl_iff]
    simp only [Set.mem_univ,true_iff]
  rw [← e]
  exact Query.full.xor h

theorem Query.cap (m : x ∈ P) (k : x ∈ Q) : x ∉ toggle P Q :=
  fun n => n (iff_of_true m k)

theorem Query.ne (m : x ∉ P) (k : x ∈ Q) : x ∈ toggle P Q :=
  fun t => m (t.mpr k)

variable [Fintype X]

omit [Fintype X] in
theorem mask_support {R : Type*} [Zero R] (w : X → R) (P : Set X) :
    occupied (mask w P) = occupied w ∩ P := by
  ext x
  by_cases m : x ∈ P <;> simp [occupied,mask,m]

theorem Quiet.separated_size [AddCommGroup R] {w : X → R} (h : Quiet F w d)
    (u : SeparateOn F (occupied w)) (p : (occupied w).Nonempty) :
    2 ^ d ≤ (occupied w).ncard := by
  obtain ⟨x,a⟩ := p
  exact h.size (B := Set.univ) (detects_one
    (fun y b l => u x a y b fun i => l i (Set.mem_univ _)) a)

variable {r : X → ZMod 2}

omit [Fintype X] in
theorem mask_xor (r : X → ZMod 2) (P Q : Set X) :
    mask r (toggle P Q) = mask r P + mask r Q := by
  funext x
  by_cases m : x ∈ P <;> by_cases n : x ∈ Q <;>
    simp [mask,mem_toggle,m,n,CharTwo.add_self_eq_zero]

theorem Quiet.query (h : Quiet F r (d+1)) (t : Query F P) : Quiet F (mask r P) d := by
  induction t with
  | full =>
    rw [show mask r Set.univ = r from funext fun x => if_pos (Set.mem_univ x)]
    exact h.less
  | atom i x =>
    apply h.slice i
    intro y z p
    exact ⟨fun l => (F i).trans l (p i rfl),
      fun l => (F i).trans l ((F i).symm (p i rfl))⟩
  | xor _ _ a b => rw [mask_xor]; exact a.sum b

def Wide (F : I → Setoid X) (C : Set X) (m : ℕ) :=
  ∀ P, Query F P → (C ∩ P).Nonempty → m ≤ (C ∩ P).ncard

theorem Quiet.wide (h : Quiet F r (d+1)) (u : SeparateOn F (occupied r)) :
    Wide F (occupied r) (2 ^ d) := by
  intro P t p
  rw [← mask_support] at p ⊢
  exact (h.query t).separated_size (u.subset (by rw [mask_support]; exact Set.inter_subset_left)) p


#print axioms SeparateOn.subset
#print axioms Query.complement
#print axioms mask_support
#print axioms Quiet.separated_size
#print axioms mask_xor
#print axioms Quiet.query
#print axioms Quiet.wide

end Gap

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
