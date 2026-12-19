import GaloisForLFunctions.HTGeometry.Distinctions.ReassemblingReports

/-!
# Local expressibility suffices under crossing

An observation cannot report anything in a retained
region disjoint from its input. Thus each nonzero gain has
a witness on the input side of the same region.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Statements.Geometry

open Loss Answers Answers.Simultaneous DedekindCut Profiles.Cuts

universe v

variable {B : Type v} [BooleanAlgebra B] {u v w : Loss B} {x y r s : B}
  {P Q R : DedekindCut B} {a b c : Loss (DedekindCut B)}

variable {I : Type v} {p q : I → B} {d : B} {U V : Set B}

theorem gained (h : Local a) (k : Crossing B) (x : B) :
    Realized (a.may (principal x) ⊓ (principal x)ᶜ) := by
  obtain ⟨U,t,d,e⟩ := h.cover
  apply k.reassemble d e inf_le_right
  · intro i
    rw [inf_right_comm]
    exact original_inf ((t i.val i.property).2.2 x) (Realized.neg ⟨x,rfl⟩)
  intro i y
  have b := (t i.val i.property).2.1
  rw [inf_right_comm,← b.restrict,← prime_inf,y,prime_zero,a.keeps_bot.eq,bot_inf_eq]

theorem local_returns (h : Local a) (k : Crossing B) : Returns a := by
  intro x
  have e := sup_inf_inf_compl (x := a.may (principal x)) (y := principal x)
  rw [inf_eq_right.mpr (a.above _)] at e
  rw [← e]
  exact original_sup ⟨x,rfl⟩ (gained h k x)

theorem local_part (b : a.Keeps R) (n : R ≠ ⊥)
    (e : ∀ y : B, principal y ≤ R → Realized (a.may (principal y))) :
    ∃ d, LocalPart a d ∧ principal d ≤ R := by
  obtain ⟨x,t,m⟩ := contains n
  obtain ⟨d,l⟩ := e x m
  have u := b.le.mpr m
  rw [l] at u
  have r : a.Keeps (principal d) := l ▸ a.keeps_may (principal x)
  refine ⟨d,⟨?_,r,fun y => ?_⟩,u⟩
  · intro z
    have v := a.above (principal x)
    rw [l,z,prime_zero] at v
    exact t (Profiles.Cuts.zero_iff.mp (bot_unique v))
  rw [← r.restrict,← prime_inf]
  exact e _ ((principal_le_principal.mpr inf_le_right).trans u)

theorem local_iff (k : Crossing B) : Local a ↔ Returns a :=
  ⟨fun h => local_returns h k,fun h _ b n => local_part b n fun _ _ => h _⟩

#print axioms gained
#print axioms local_returns
#print axioms local_part
#print axioms local_iff

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
