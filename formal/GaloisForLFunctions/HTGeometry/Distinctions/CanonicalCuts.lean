import GaloisForLFunctions.HTGeometry.Distinctions.SmallPartsCover
import Mathlib.Order.BooleanSubalgebra

/-!
# The algebra of cuts with a small side

The completion and the threshold give a canonical model.
Its inclusion is determined by principal cuts. Conversely
the small side of a model statement stays small when viewed
in the subalgebra.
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

variable {J : Type*} {f : J → Loss B} {g : J → DedekindCut B}

open Readings.Incidence.Unions

open Cardinal

variable {κ μ : Cardinal.{v}}

variable {C : Type v} [CompleteBooleanAlgebra C] {t : ℵ₀ ≤ κ}

theorem Admitted.neg (h : Admitted κ x) : Admitted κ xᶜ := by
  rw [Admitted,compl_compl]
  exact Or.symm h

theorem Admitted.join (h : Admitted κ x) (k : Admitted κ y) (m : ℵ₀ ≤ κ) :
    Admitted κ (x ⊔ y) := by
  rcases h with a|a
  · rcases k with b|b
    · exact .inl (a.add b m)
    exact .inr (b.down (compl_le_compl le_sup_right))
  exact .inr (a.down (compl_le_compl le_sup_left))

def cuts (B : Type v) [BooleanAlgebra B] (t : ℵ₀ ≤ κ) : BooleanSubalgebra B where
  carrier := {x | Admitted κ x}
  supClosed' := fun _ h _ k => Admitted.join h k t
  infClosed' := by
    intro x h y k
    have m := ((Admitted.neg h).join (Admitted.neg k) t).neg
    rwa [← compl_inf,compl_compl] at m
  compl_mem' := fun h => Admitted.neg h
  bot_mem' := .inl (small_bottom t)

theorem SmallSide.restrict {x : cuts B t} (k : SmallSide κ x.val) :
    SmallSide κ x := by
  intro J p h
  refine k J (fun i => (p i).val) ⟨fun i => ⟨fun e => (h.1 i).1 (Subtype.ext e),(h.1 i).2⟩,?_⟩
  intro i j m
  rw [disjoint_iff]
  exact congrArg Subtype.val (h.2 m).eq_bot

theorem one_side_cuts (B : Type v) [BooleanAlgebra B] (t : ℵ₀ ≤ κ) :
    OneSide (cuts B t) κ := by
  intro x
  rcases (show Admitted κ x.val from x.property) with h|h
  · exact .inl (SmallSide.restrict h)
  exact .inr (SmallSide.restrict (x := xᶜ) h)

def realization (k : Helly B) (m : FirstGap B κ) :
    B ≃o cuts (DedekindCut B) m.infinite where
  toEquiv := Equiv.ofBijective
    (fun x => ⟨principal x,((realized_by_size m).mp k _).mp ⟨x,rfl⟩⟩)
    (by
      constructor
      · exact fun _ _ e => principal_equal.mp (congrArg Subtype.val e)
      intro P
      obtain ⟨x,t⟩ := ((realized_by_size m).mp k P.val).mpr P.property
      exact ⟨x,Subtype.ext t.symm⟩)
  map_rel_iff' := principal_le_principal

theorem original_map (k : Helly B) (m : FirstGap B κ)
    (e : B ≃o cuts (DedekindCut B) m.infinite)
    (h : ∀ x, (e x).val = principal x) : e = realization k m := by
  ext : 1
  funext x
  apply Subtype.ext
  exact h x

#print axioms Admitted.neg
#print axioms Admitted.join
#print axioms cuts
#print axioms SmallSide.restrict
#print axioms one_side_cuts
#print axioms realization
#print axioms original_map

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
