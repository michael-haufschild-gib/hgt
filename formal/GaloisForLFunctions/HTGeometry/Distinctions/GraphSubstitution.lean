import GaloisForLFunctions.HTGeometry.Distinctions.SubstituteLaws

/-!
# Substitution is ordered graph substitution

Inside a fibre the two-input experiments read its own law.
Across two distinct fibres they read the outer law. Thus
precedence expands each index into an interval, and an edge
expands into all cross edges.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I X Y : Type u} {F : I → X → X} {G : I → Y → Y}
  {f g : X → X} {q : X → Y} {x : X} {v w : List I} {i j : I}
variable {P : Scope I} {T : Rule P}

variable {J K : Type u} {π : J → I} {H : J → X → X} {D : J → Y → Y}

variable {a b : J}

def onTwo (T : Good I) (F : I → Two.{u} → Two.{u}) := T.val _ F (two_visible _)

theorem outside (f : Two.{u} → Two.{u}) {k : I} (a : k ≠ i) (b : k ≠ j) :
    pairInput i j f k = id := by rw [pairInput,reset,if_neg b,solo,if_neg a]

theorem pair_inner (f : Two.{u} → Two.{u}) (a b : fibre π i) :
    restrictTo π (pairInput a.val b.val f) i = pairInput a b f := by
  funext k
  have aa : k.val = a.val ↔ k = a := ⟨Subtype.ext,fun t => congrArg Subtype.val t⟩
  have bb : k.val = b.val ↔ k = b := ⟨Subtype.ext,fun t => congrArg Subtype.val t⟩
  by_cases h : k = b
  · subst k; simp [restrictTo,pairInput,reset]
  by_cases g : k = a
  · subst k; simp [restrictTo,pairInput,reset,solo,bb,h]
  exact (outside f (mt aa.mp g) (mt bb.mp h)).trans (outside f g h).symm

theorem within_response (T : Good I) (U : Local π) (a b : fibre π i) (f : Two.{u} → Two.{u}) :
    response (substitute T U) a.val b.val f = response (U i) a b f := by
  let H := pairInput a.val b.val f
  have r : ∀ j, π j ≠ i → H j = id :=
    fun j n => outside f (fun e => n ((congrArg π e).trans a.property))
      (fun e => n ((congrArg π e).trans b.property))
  exact congrFun ((one_group T U (two_visible H) i r).trans
    (congrArg (onTwo (U i)) (pair_inner f a b))) R

theorem pair_outer (U : Local π) (d : π a ≠ π b) (f : Two.{u} → Two.{u}) :
    results U (two_visible (pairInput a b f)) = pairInput (π a) (π b) f := by
  let s := two_visible (pairInput a b f)
  funext k
  by_cases x : k = π a
  · subst k
    have u : ∀ j, π j = π a → j ≠ a → pairInput a b f j = id :=
      fun j e n => outside f n (fun l => d (e.symm.trans (congrArg π l)))
    rw [one_active U s _ u]
    have n : a ≠ b := fun e => d (congrArg π e)
    simp only [pairInput,reset,solo,if_neg n,if_neg d]
  by_cases y : k = π b
  · subst k
    have u : ∀ j, π j = π b → j ≠ b → pairInput a b f j = id :=
      fun j e n => outside f (fun l => d ((congrArg π l).symm.trans e)) n
    rw [one_active U s _ u]
    simp only [pairInput,reset,if_true]
  rw [outside f x y]
  exact result_idle U s k fun j e => outside f
    (fun l => x (e.symm.trans (congrArg π l))) (fun l => y (e.symm.trans (congrArg π l)))

theorem across_response (T : Good I) (U : Local π) (d : π a ≠ π b) (f : Two.{u} → Two.{u}) :
    response (substitute T U) a b f = response T (π a) (π b) f :=
  congrFun (congrArg (onTwo T) (pair_outer U d f)) R

theorem within (T : Good I) (U : Local π) (a b : fibre π i) :
    (precedes (substitute T U) a.val b.val ↔ precedes (U i) a b) ∧
    (joins (graph (substitute T U)) a.val b.val ↔ joins (graph (U i)) a b) := by
  rw [priority_probe,priority_probe,edge_probe,edge_probe,within_response,within_response,
    within_response]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem across (T : Good I) (U : Local π) (d : π a ≠ π b) :
    (precedes (substitute T U) a b ↔ precedes T (π a) (π b)) ∧
    (joins (graph (substitute T U)) a b ↔ joins (graph T) (π a) (π b)) := by
  rw [priority_probe,priority_probe,edge_probe,edge_probe,across_response T U d,
    across_response T U d,across_response T U d.symm]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms pair_inner
#print axioms within_response
#print axioms pair_outer
#print axioms across_response
#print axioms within
#print axioms across

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
