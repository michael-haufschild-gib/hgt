import GaloisForLFunctions.HTGeometry.Distinctions.CompositionOnArbitraryPopulations

/-!
# The unrestricted positive result

Exhaustion of the states is enough to force the entire mixed record, even if invisible replacements fail to commute with infinite unions. Finitely many states suffice to force exhaustion by cardinal minimality.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {N : Set (Set Y)} {a b : X → Y} {I J : Type*} {i j l : I} {r : Y → Set X}
  {g : Complete M} {d : Complete N} {e f : Equiv.Perm (Closed M)}
  {u v : X → Set X}

variable {K L : Set (Set (I × X))} {E D : I → Equiv.Perm (Closed M)}
  {z : Set (I × X) → Closed M}

variable {B C D' : Set (Set (Bool × X))}

variable {A' : Set (Set (Bool × X))}

variable {N₃ : Triple X}
  {U₃ V₃ : Set (Option Bool × X)} {W : Set (Bool × X)}

def JoinsTwo (M : Set (Set X)) (B C : Set (Set (Bool × X))) (N : Triple X) :=
  Exhaustive M N ∧ pair N (some false) none = B ∧ pair N none (some true) = C

def Economical (M : Set (Set X)) (B C : Set (Set (Bool × X))) (N : Triple X) :=
  LeastRank M N ∧ pair N (some false) none = B ∧ pair N none (some true) = C

def Outside (M : Set (Set X)) (B C D : Set (Set (Bool × X))) :=
  ∃ N, Economical M B C N ∧ pair N (some false) (some true) = D

theorem JoinsTwo.faces (h : JoinsTwo M B C N₃) : Exhaustive M B ∧ Exhaustive M C := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact ⟨t.restrict _,t.restrict _⟩

theorem JoinsTwo.fixed (a : JoinsTwo M B C N₃)
    (t : Translate B true false F) (w : Translate C false true G) : N₃ = glue M F G := by
  have h := t.promote_left a.1 a.2.1
  have l := w.promote a.1 a.2.2
  have bit (S T U : Set X) : three S T U ∈ N₃ ↔ three S T U ∈ glue M F G := by
    change three S T U ∈ N₃ ↔ merged F G (three S T U) ∈ M
    rw [merge_formula,← a.1.1 none,Set.image_union,Set.image_union]
    exact (same_mark (combine (combine (h S) rfl) (l U))).symm
  exact Set.ext fun Z => by rw [← covered_three Z,bit]

/-- A formulation with no cardinal or completeness restrictions. -/
theorem absolute_extension (M : Set (Set X)) (B C : Set (Set (Bool × X))) :
    Exhaustive M B ∧ Exhaustive M C ↔ ∃! N, JoinsTwo M B C N := by
  constructor
  · rintro ⟨h,l⟩
    obtain ⟨F,t⟩ := choose_translate h true false
    obtain ⟨G,w⟩ := choose_translate l false true
    exact ⟨_,⟨all_three h t l w,glued_faces h t l w⟩,fun _ p => p.fixed t w⟩
  rintro ⟨_,p,_⟩
  exact p.faces

theorem economical_iff (m : Few M) : Economical M B C N₃ ↔ JoinsTwo M B C N₃ := by
  rw [Economical,least_few m none]
  rfl

theorem finite_rank_extension (m : Few M) :
    LeastRank M B ∧ LeastRank M C ↔ ∃! N, Economical M B C N := by
  rw [least_few m false,least_few m false,absolute_extension]
  exact congrArg (fun P : Triple X → Prop => ExistsUnique P)
    (funext fun _ => propext (economical_iff m).symm) |>.to_iff

theorem Economical.faces (h : Economical M B C N₃) :
    LeastRank M B ∧ LeastRank M C := by
  have r (i j : Option Bool) : LeastRank M (pair N₃ i j) := by
    have a := restricts N₃ (chooseCopy i j)
    obtain ⟨f,l⟩ := a.embeds
    obtain ⟨u,b⟩ := h.1.embeds none
    refine ⟨restrict_joint h.1.1 _,fun L w => ?_⟩
    obtain ⟨k,t⟩ := (w false).embeds
    exact ⟨_,t.comp (b.comp l)⟩
  rw [← h.2.1,← h.2.2]
  exact ⟨r _ _,r _ _⟩

theorem Outside.least (p : Outside M B C D') :
    LeastRank M B ∧ LeastRank M C ∧ LeastRank M D' := by
  obtain ⟨N,h,rfl⟩ := p
  refine ⟨h.faces.1,h.faces.2,restrict_joint h.1.1 _,fun L w => ?_⟩
  obtain ⟨f,l⟩ := (restricts N (chooseCopy (some false) (some true))).embeds
  obtain ⟨u,b⟩ := h.1.embeds none
  obtain ⟨k,t⟩ := (w false).embeds
  exact ⟨_,t.comp (b.comp l)⟩

theorem unique_outside (m : Few M) :
    LeastRank M B ∧ LeastRank M C ↔ ∃! D, Outside M B C D := by
  constructor
  · intro b
    obtain ⟨N,p,u⟩ := (finite_rank_extension m).mp b
    refine ⟨_,⟨N,p,rfl⟩,?_⟩
    rintro _ ⟨W,t,rfl⟩
    rw [u _ t]
  rintro ⟨_,t,_⟩
  exact ⟨t.least.1,t.least.2.1⟩

#print axioms JoinsTwo.faces
#print axioms JoinsTwo.fixed
#print axioms absolute_extension
#print axioms economical_iff
#print axioms finite_rank_extension
#print axioms Economical.faces
#print axioms Outside.least
#print axioms unique_outside

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
