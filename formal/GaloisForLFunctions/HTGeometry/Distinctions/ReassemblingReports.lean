import GaloisForLFunctions.HTGeometry.Distinctions.LocalParts

/-!
# Assembling the new part of an answer

First omit the empty targets. Each remaining piece must
have a nonempty source in its own region. The crossing
condition then makes the entire new part expressible.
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

theorem Crossing.partial (h : Crossing B) (u : Pairwise fun i j => Disjoint (p i) (p j))
    (v : Pairwise fun i j => Disjoint (q i) (q j))
    (k : ∀ i, p i ≤ x) (m : ∀ i, q i ≤ xᶜ) (t : ∀ i, p i = ⊥ → q i = ⊥) :
    Realized (⨆ i, principal (q i)) := by
  let J := {i : I // q i ≠ ⊥}
  have b : Packing (fun i : J => p i.val) x :=
    ⟨fun i => ⟨fun e => i.property (t _ e),k _⟩,
      fun _ _ n => u (fun e => n (Subtype.ext e))⟩
  have c : Packing (fun i : J => q i.val) xᶜ :=
    ⟨fun i => ⟨i.property,m _⟩,fun _ _ n => v (fun e => n (Subtype.ext e))⟩
  have e : (⨆ i, principal (q i)) = ⨆ i : J, principal (q i.val) := by
    refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun i => le_iSup (fun j => principal (q j)) i.val)
    by_cases d : q i = ⊥
    · rw [d,prime_zero]; exact bot_le
    exact le_iSup (fun j : J => principal (q j.val)) ⟨i,d⟩
  rw [e]
  exact h.join b c

theorem Crossing.reassemble (h : Crossing B) (l : U.Pairwise Disjoint)
    (e : (⨆ i : U, principal i.val) = ⊤)
    (k : P ≤ (principal x)ᶜ) (m : ∀ i : U, Realized (P ⊓ principal i.val))
    (n : ∀ i : U, x ⊓ i.val = ⊥ → P ⊓ principal i.val = ⊥) : Realized P := by
  unfold Realized at m
  choose q g using m
  have y : P = ⨆ i : U, principal (q i) := by
    calc
      P = P ⊓ (⨆ i : U, principal i.val) := by rw [e,inf_top_eq]
      _ = _ := by rw [inf_iSup_eq]; exact congrArg iSup (funext g)
  have b (i : U) : q i ≤ i.val :=
    principal_le_principal.mp ((g i).ge.trans inf_le_right)
  have c : Pairwise fun i j : U => Disjoint i.val j.val :=
    fun _ _ v => l (Subtype.property _) (Subtype.property _) (fun w => v (Subtype.ext w))
  rw [y]
  refine h.partial (p := fun i : U => x ⊓ i.val)
    (fun _ _ t => Disjoint.mono inf_le_right inf_le_right (c t))
    (fun _ _ t => Disjoint.mono (b _) (b _) (c t))
    (fun _ => inf_le_left) (fun i => ?_) (fun i v => ?_)
  · rw [← principal_le_principal,principal_not,← g i]
    exact inf_le_left.trans k
  exact Profiles.Cuts.zero_iff.mp ((g i).symm.trans (n i v))

#print axioms Crossing.partial
#print axioms Crossing.reassemble

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
