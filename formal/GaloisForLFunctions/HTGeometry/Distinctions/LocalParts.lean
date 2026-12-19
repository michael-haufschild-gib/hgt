import GaloisForLFunctions.HTGeometry.Distinctions.CrossingACut
import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Order.Zorn

/-!
# Locally expressible observations

A region is usable when it is retained, is originally
expressible and all reports restricted there are expressible.
A maximal disjoint collection covers the completion.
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

def LocalPart (a : Loss (DedekindCut B)) (x : B) :=
  x ≠ ⊥ ∧ a.Keeps (principal x) ∧ ∀ y : B, Realized (a.may (principal y) ⊓ principal x)

def Local (a : Loss (DedekindCut B)) :=
  ∀ P, a.Keeps P → P ≠ ⊥ → ∃ x, LocalPart a x ∧ principal x ≤ P

theorem maximal_packing (U : Set B) :
    ∃ V ⊆ U, V.Pairwise Disjoint ∧
      ∀ x ∈ U, (∀ y ∈ V, Disjoint x y) → x = ⊥ := by
  let S := {V : Set B | V ⊆ U ∧ V.Pairwise Disjoint}
  have k : ∃ V, Maximal (fun V => V ∈ S) V := by
    apply zorn_subset
    intro c l h
    refine ⟨⋃₀ c,⟨?_,(Set.pairwise_sUnion h.directedOn).mpr (fun t m => (l m).2)⟩,
      fun _ m => Set.subset_sUnion_of_mem m⟩
    rintro _ ⟨t,b,e⟩
    exact (l b).1 e
  obtain ⟨V,h⟩ := k
  refine ⟨V,h.1.1,h.1.2,fun x m l => ?_⟩
  have e : insert x V ∈ S := by
    refine ⟨?_,h.1.2.insert fun y t _ => ⟨l y t,(l y t).symm⟩⟩
    rintro _ (rfl|b)
    · exact m
    exact h.1.1 b
  exact disjoint_self.mp (l _ (h.le_of_ge e (Set.subset_insert _ _) (Set.mem_insert _ _)))

theorem Local.cover (t : Local a) :
    ∃ U : Set B, (∀ x ∈ U, LocalPart a x) ∧ U.Pairwise Disjoint ∧
      (⨆ i : U, principal i.val) = ⊤ := by
  obtain ⟨U,h,l,m⟩ := maximal_packing {x | LocalPart a x}
  refine ⟨U,fun _ b => h b,l,?_⟩
  let P := ⨆ i : U, principal i.val
  have k : a.Keeps P := keeps_sup fun (i : U) => (h i.property).2.1
  have y : Pᶜ = ⊥ := by
    by_contra n
    obtain ⟨x,b,u⟩ := t _ k.neg n
    apply b.1 (m _ b ?_)
    intro z r
    have e : principal z ≤ P := le_iSup (fun j : U => principal j.val) ⟨z,r⟩
    exact old_disjoint.mp (Disjoint.mono u e disjoint_compl_left)
  change P = ⊤
  rw [← compl_compl P,y,compl_bot]

#print axioms maximal_packing
#print axioms Local.cover

end Statements.Geometry

end GaloisForLFunctions.HTGeometry.Distinctions
