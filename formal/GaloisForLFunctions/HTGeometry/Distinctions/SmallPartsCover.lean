import GaloisForLFunctions.HTGeometry.Distinctions.TheSmallIdeal

/-!
# Finding enough small pieces

The genuinely small original regions are order dense. A
disjoint family of them can be chosen to cover the entire
completion, including any atomless part.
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

theorem OneSide.inside (h : OneSide B κ) (m : ℵ₀ ≤ κ) (n : x ≠ ⊥) :
    ∃ y, y ≠ ⊥ ∧ y ≤ x ∧ SmallSide κ y := by
  by_contra t
  have l : IsAtom x := by
    refine ⟨n,fun y b => ?_⟩
    rcases h y with u|v
    · exact by_contra fun k => t ⟨_,k,b.le,u⟩
    have r : x ⊓ yᶜ = ⊥ := by_contra fun k => t ⟨_,k,inf_le_left,v.down inf_le_right⟩
    exact (b.not_ge (without.mpr r)).elim
  exact t ⟨x,n,le_rfl,small_atom m l⟩

theorem OneSide.dense (h : OneSide B κ) (m : ℵ₀ ≤ κ) (n : P ≠ ⊥) :
    ∃ x, x ≠ ⊥ ∧ principal x ≤ P ∧ SmallSide κ x := by
  obtain ⟨x,u,l⟩ := contains n
  obtain ⟨y,b,c,d⟩ := h.inside m u
  exact ⟨_,b,(principal_le_principal.mpr c).trans l,d⟩

theorem OneSide.partition (h : OneSide B κ) (m : ℵ₀ ≤ κ) :
    ∃ U : Set B, Packing (fun i : U => principal i.val) ⊤ ∧
      (∀ i : U, SmallSide κ (principal i.val)) ∧ (⨆ i : U, principal i.val) = ⊤ := by
  let T := {x : B | SmallSide κ x ∧ x ≠ ⊥}
  have l (Q : DedekindCut B) (_ : Q ≤ ⊤) (n : Q ≠ ⊥) : ∃ x ∈ T, principal x ≤ Q := by
    obtain ⟨x,b,c,k⟩ := h.dense m n
    exact ⟨x,⟨k,b⟩,c⟩
  obtain ⟨U,t,q,v⟩ := packing_cover (U := T) (fun _ k => ⟨le_top,k.2⟩) l
  exact ⟨U,q,fun i => principal_size.mpr (t i.property).1,v⟩

#print axioms OneSide.inside
#print axioms OneSide.dense
#print axioms OneSide.partition

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
