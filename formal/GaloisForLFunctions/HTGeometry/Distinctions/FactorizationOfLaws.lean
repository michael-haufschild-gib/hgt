import GaloisForLFunctions.HTGeometry.Distinctions.ViewsOfLaws

/-!
# All decompositions into groups of inputs

An input group can be collapsed precisely when it is an interval
of priority and every external label interacts with all or none
of the group. For any prescribed partition the outer and inner
operations then exist uniquely. Picking representatives is only
a construction of the unique answer.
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
variable {A B C : Set I} {a b c : J} {T₁ T₂ : Good I}
variable {V : Good J} {T₀ : Good I} {k l : I}

def Block (T : Good I) (A : Set I) :=
  ∀ i ∈ A, ∀ j ∈ A, ∀ k ∉ A, view T i k = view T j k

def Groups (V : Good J) (π : J → I) := ∀ i, Block V {a | π a = i}

theorem Block.other (h : Block T₀ A) (u : i ∈ A) (v : j ∈ A) (n : k ∉ A) :
    view T₀ k i = view T₀ k j :=
  view_rev (fun e => n (e ▸ u)) (fun e => n (e ▸ v)) (h _ u _ v _ n)

theorem Groups.constant (h : Groups V π) {a' b' : J} (n : π a ≠ π b)
    (l : π a' = π a) (r : π b' = π b) : view V a b = view V a' b' := by
  have k : π a' ≠ π b := fun e => n (l.symm.trans e)
  exact (h _ _ rfl _ l _ (Ne.symm n)).trans ((h _).other rfl r k)

theorem substituted (T : Good I) (U : Local π) : Groups (substitute T U) π := by
  intro i a x b y c n
  change π a = i at x
  change π b = i at y
  change π c ≠ i at n
  rw [view_across T U (fun e => n (e.symm.trans x)),
      view_across T U (fun e => n (e.symm.trans y)),x,y]

def pieces (V : Good J) (π : J → I) : Local π :=
  fun _ => induced Subtype.val_injective V

def rep (s : Function.Surjective π) (i : I) := (s i).choose

theorem rep_spec (s : Function.Surjective π) (i : I) : π (rep s i) = i := (s i).choose_spec

theorem rep_inj (s : Function.Surjective π) : Function.Injective (rep s) :=
  fun _ _ e => (rep_spec s _).symm.trans ((congrArg π e).trans (rep_spec s _))

def outer (s : Function.Surjective π) (V : Good J) := induced (rep_inj s) V

theorem factor (s : Function.Surjective π) (v : Groups V π) :
    substitute (outer s V) (pieces V π) = V := by
  apply by_view
  intro a b _
  by_cases e : π a = π b
  · exact (view_within (outer s V) (pieces V π) (sectionAt π a) ⟨b,e.symm⟩).trans
      (view_induced Subtype.val_injective V _ _)
  exact (view_across (outer s V) (pieces V π) e).trans
    ((view_induced _ V _ _).trans (v.constant e (rep_spec _ _) (rep_spec _ _)).symm)

theorem recover_outer (s : Function.Surjective π) (T : Good I) (U : Local π) :
    outer s (substitute T U) = T := by
  apply by_view
  intro i j n
  have u : π (rep s i) ≠ π (rep s j) := by rwa [rep_spec s i,rep_spec s j]
  rw [outer,view_induced,view_across T U u,rep_spec s i,rep_spec s j]

theorem recover_pieces (T : Good I) (U : Local π) : pieces (substitute T U) π = U := by
  funext i
  exact by_view fun a b _ =>
    (view_induced Subtype.val_injective _ a b).trans (view_within T U a b)

theorem factor_iff (s : Function.Surjective π) :
    Groups V π ↔ ∃! z : Good I × Local π, substitute z.1 z.2 = V := by
  constructor
  · intro t
    refine ⟨(outer s V,pieces V π),factor s t,?_⟩
    rintro ⟨T,U⟩ k
    change substitute T U = V at k
    rw [← k]
    exact Prod.ext (recover_outer s T U).symm (recover_pieces T U).symm
  rintro ⟨⟨T,U⟩,rfl,_⟩
  exact substituted T U

#print axioms Groups.constant
#print axioms substituted
#print axioms factor
#print axioms recover_outer
#print axioms recover_pieces
#print axioms factor_iff

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
