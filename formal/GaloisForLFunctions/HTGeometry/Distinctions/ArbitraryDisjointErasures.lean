import GaloisForLFunctions.HTGeometry.Distinctions.PrescribingRegions

/-!
# Erasing arbitrarily many disjoint regions

Retain exactly the statements that take each prescribed
region whole or leave it untouched. The residual region
is controlled by all expressible statements disjoint from
the prescriptions.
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

def Respects (p : I → B) (x : B) :=
  ∀ i, p i ≤ x ∨ p i ≤ xᶜ

def Erasures (B : Type v) [BooleanAlgebra B] :=
  ∀ (I : Type v) (p : I → B), (Pairwise fun i j => Disjoint (p i) (p j)) →
    ∃ u : Loss B, ∀ x, u.Keeps x ↔ Respects p x

theorem kept_on (k : On (forget r) u r) (h : u.Keeps x) : r ≤ x ∨ r ≤ xᶜ := by
  by_cases t : Disjoint x r
  · exact .inr t.le_compl_left
  have e := k x
  change flatten r x ⊓ r = _ at e
  rw [flatten,if_neg t,h.eq,inf_eq_right.mpr le_sup_right] at e
  exact .inl (e.le.trans inf_le_left)

theorem disjoint_keeps (h : ∀ i, On (forget (p i)) u (p i))
    (k : ∀ r, (∀ i, Disjoint r (p i)) → On ⊥ u r)
    (x : B) : u.Keeps x ↔ Respects p x := by
  refine ⟨fun e i => kept_on (h i) e,fun t => fixed.mpr (without.mpr ?_)⟩
  have d (i) : Disjoint (u.may x ⊓ xᶜ) (p i) := by
    have r : (forget (p i)).Keeps x := forget_keeps.mpr (t i)
    rw [disjoint_iff,inf_right_comm,← h i x,r.eq,inf_right_comm,inf_compl_eq_bot,bot_inf_eq]
  have e := k _ d x
  rw [exact_may,inf_eq_right.mpr inf_le_left] at e
  exact bot_unique ((le_inf (e.ge.trans inf_le_left) inf_le_right).trans inf_compl_eq_bot.le)

theorem PrincipalHelly.erasures (h : PrincipalHelly B) : Erasures B := by
  intro I p k
  let J := {r : B // ∀ i, Disjoint r (p i)}
  let f : I ⊕ J → Loss B := Sum.elim (fun i => forget (p i)) (fun _ => ⊥)
  let g : I ⊕ J → B := Sum.elim p Subtype.val
  have m (i) : (f i).Keeps (g i) := by
    rcases i with i|r
    · exact forget_keeps.mpr (.inl le_rfl)
    exact rfl
  have t (i j) : f i = f j ∨ Disjoint (g i) (g j) := by
    rcases i with i|r <;> rcases j with j|s
    · rcases eq_or_ne i j with rfl|n
      · exact .inl rfl
      exact .inr (k n)
    · exact .inr (s.property i).symm
    · exact .inr (r.property j)
    exact .inl rfl
  obtain ⟨u,l⟩ := h.patch f g m t
  exact ⟨u,disjoint_keeps (fun i => l (.inl i)) (fun r e => l (.inr ⟨r,e⟩))⟩

#print axioms kept_on
#print axioms disjoint_keeps
#print axioms PrincipalHelly.erasures

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
