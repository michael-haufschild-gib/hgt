import GaloisForLFunctions.HTGeometry.Distinctions.SmallStatementOrders

/-!
# The exact ambiguity of the four-element square

Either atom may be sent to either target atom. The two
isomorphisms exhaust the possibilities and induce exactly
the same map on the order of languages.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements

open Loss

variable {B : Type*} [BooleanAlgebra B] {x y z b c d r s : B} {u v w : Loss B}

variable {C : Type*} [BooleanAlgebra C]

namespace Square

variable {p : B} {q : C} {e f : B ≃o C}

theorem diff (a : IsAtom p) : pᶜ ≠ p := by
  intro t
  have n : p ⊓ pᶜ = ⊥ := inf_compl_eq_bot
  rw [t,inf_idem] at n
  exact a.1 n

def send (p : B) (q : C) (x : B) :=
  if x = ⊥ then ⊥ else if x = ⊤ then ⊤ else if x = p then q else qᶜ

theorem at_zero (p : B) (q : C) : send p q ⊥ = ⊥ := if_pos rfl

theorem at_top (s : Square B) (p : B) (q : C) : send p q ⊤ = ⊤ := by
  rw [send,if_neg s.2.1,if_pos rfl]

theorem at_first (a : IsAtom p) (b : IsAtom pᶜ) (q : C) : send p q p = q := by
  rw [send,if_neg a.1,if_neg (mt compl_eq_bot.mpr b.1),if_pos rfl]

theorem at_second (a : IsAtom p) (b : IsAtom pᶜ) (q : C) : send p q pᶜ = qᶜ := by
  rw [send,if_neg b.1,if_neg (mt compl_eq_top.mp a.1),if_neg (diff a)]

theorem mono (s : Square B) (p : B) (q : C) : Monotone (send p q) := by
  intro x y l
  by_cases m : x = ⊥
  · rw [m,at_zero]; exact bot_le
  by_cases n : y = ⊤
  · rw [n,at_top s]; exact le_top
  have a := s.atom (fun e => m (le_bot_iff.mp (l.trans e.le))) n
  rw [(a.le_iff_eq m).mp l]

theorem back (s : Square B) (t : Square C) (a : IsAtom p) (b : IsAtom pᶜ)
    (c : IsAtom q) (d : IsAtom qᶜ) : Function.LeftInverse (send q p) (send p q) := by
  intro x
  rcases four a b x with rfl|rfl|h|rfl
  · rw [at_zero,at_zero]
  · rw [at_first a b,at_first c d]
  · rw [h,at_second a b,at_second c d]
  rw [at_top s,at_top t]

def align (s : Square B) (t : Square C) (a : IsAtom p) (b : IsAtom pᶜ)
    (c : IsAtom q) (d : IsAtom qᶜ) : B ≃o C :=
  let e : B ≃ C := ⟨_,_,s.back t a b c d,t.back s c d a b⟩
  e.toOrderIso (s.mono p q) (t.mono q p)

theorem agree (a : IsAtom p) (b : IsAtom pᶜ) (h : e p = f p) : e = f := by
  apply OrderIso.ext
  funext x
  rcases four a b x with rfl|rfl|t|rfl
  · rw [e.map_bot,f.map_bot]
  · exact h
  · rw [t,map_not,map_not,h]
  rw [e.map_top,f.map_top]

theorem two_maps (s : Square B) (t : Square C) :
    ∃ e f : B ≃o C, e ≠ f ∧ ∀ g : B ≃o C, g = e ∨ g = f := by
  obtain ⟨p,a,b⟩ := s.corners
  obtain ⟨q,c,d⟩ := t.corners
  have m : IsAtom qᶜᶜ := by rw [compl_compl]; exact c
  let e := s.align t a b c d
  let f := s.align t a b d m
  have l : e p = q := at_first a b q
  have r : f p = qᶜ := at_first a b qᶜ
  refine ⟨e,f,fun k => diff c (r.symm.trans (by rw [← k,l])),fun g => ?_⟩
  have v := (g.isAtom_iff p).mpr a
  rcases four c d (g p) with k|k|k|k
  · exact (v.1 k).elim
  · exact .inl (agree a b (k.trans l.symm))
  · exact .inr (agree a b (k.trans r.symm))
  exact (t.2.2 (k ▸ v)).elim

theorem unique_order (s : Square B) (i j : Loss B ≃o Loss C) : i = j := by
  apply OrderIso.ext
  funext u
  rcases small_loss s.1 u with rfl|rfl
  · rw [i.map_bot,j.map_bot]
  rw [map_top_forget,map_top_forget]

end Square

#print axioms Square.align
#print axioms Square.two_maps
#print axioms Square.unique_order

end Statements

end GaloisForLFunctions.HTGeometry.Distinctions
