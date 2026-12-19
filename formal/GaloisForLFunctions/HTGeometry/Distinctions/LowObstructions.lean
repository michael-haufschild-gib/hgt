import GaloisForLFunctions.HTGeometry.Distinctions.SurjectiveChanges
import GaloisForLFunctions.HTGeometry.Distinctions.SingleChange

/-!
# The unary and binary failures

An onto change observable by itself must be the identity or
a fixed-point-free involution. Two individually observable onto
changes fail together exactly when they fail to commute or agree
at some state without agreeing everywhere.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

theorem one_onto (p : Function.Surjective (F i)) :
    Observable F {i} ↔
      (∀ x, F i (F i x) = x) ∧ (∀ x, F i x = x → F i = id) := by
  constructor
  · intro h
    have t : F i ∈ units F {i} := onto_unit (basic rfl) p
    exact ⟨h.unit_square t,fun _ => h.free t⟩
  rintro ⟨a,b⟩
  rw [one_change]
  by_cases t : ∃ x, F i x = x
  · obtain ⟨x,k⟩ := t
    left; rw [b x k]; exact fun _ => rfl
  exact Or.inr ⟨fun x => a (F i x),fun x k => t ⟨_,k⟩⟩

theorem pair_onto (r : Surjections F {i,j}) (e : Observable F {i}) (u : Observable F {j}) :
    Observable F {i,j} ↔ (∀ x, F i (F j x) = F j (F i x)) ∧
      ∀ x, F i x = F j x → F i = F j := by
  have a : i ∈ ({i,j} : Set I) := Or.inl rfl
  have b : j ∈ ({i,j} : Set I) := Or.inr rfl
  have p := (one_onto (r _ a)).mp e
  have q := (one_onto (r _ b)).mp u
  constructor
  · intro o
    have l := onto_unit (basic a) (r _ a)
    have m := onto_unit (basic b) (r _ b)
    refine ⟨o.unit_commute l m,fun x k => ?_⟩
    have t := o.free (comp_units l m) (x := x) (by rw [Function.comp_apply,← k,p.1])
    exact funext fun y => (congrArg (F i) (q.1 y)).symm.trans (congrFun t (F j y))
  rintro ⟨c,v⟩
  have g : CommutingInvolutions F {i,j} := by
    constructor
    · rintro _ (rfl|rfl)
      · exact p.1
      exact q.1
    intro k h l t y
    have caseset (k : I) (m : k ∈ ({i,j} : Set I)) : k = i ∨ k = j := m
    rcases caseset k h with p'|p' <;> rcases caseset l t with q'|q' <;>
      rw [p',q'] <;> first | exact c y | exact (c y).symm
  by_contra n
  obtain ⟨D,d,x,y,t,w⟩ := (obstruction_iff g).mp n
  have m : ({i,j} : Set I) ⊆ D := by
    have k : ¬ Observable F D :=
      (obstruction_iff (g.down d.2)).mpr ⟨_,whole d.1,x,y,t,w⟩
    exact Set.pair_subset_iff.mpr
      ⟨by_contra fun l => k (u.down fun _ s => (d.2 s).resolve_left
        (fun z => l ((show _ = i from z) ▸ s))),
       by_contra fun l => k (e.down fun _ s => (d.2 s).resolve_right
        (fun z => l ((show _ = j from z) ▸ s)))⟩
  by_cases h : i = j
  · exact w (congrFun ((e.down (show D ⊆ {i} by simpa [h] using d.2)).no_partial
      (g.down d.2).onto D (whole d.1) x t) y)
  have eq : D = toggle {i} {j} := (Set.Subset.antisymm d.2 m).trans (Maps.singleton_sum h).symm
  have z : move F D = F i ∘ F j := by
    rw [eq,g.combine (part_one a) (part_one b),move_one,move_one]
  rw [z,Function.comp_apply] at t w
  have f := v x ((congrArg (F i) t).symm.trans (p.1 _))
  rw [f,q.1] at w
  exact w rfl

#print axioms one_onto
#print axioms pair_onto

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
