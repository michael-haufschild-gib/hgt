import GaloisForLFunctions.HTGeometry.Distinctions.SurjectiveChanges

/-!
# Realizing a collection of stabilizers

Choose one linear space of finite displacements for each orbit.
Translate its cosets by the elementary displacements. All such
families can occur, with exactly the prescribed stabilizers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

variable {X I : Type*} {F : I → X → X} {A B D E : Set I} {i j : I}
  {f g : X → X} {P Q : Set X} {x y z : X}

variable {J : Type*} {K L : Set (Set I)} {W : J → Set (Set I)} {u : J}

def coset (K : Set (Set I)) (D : Set I) := {E | toggle D E ∈ K}

theorem coset_zero (K : Set (Set I)) : coset K ∅ = K :=
  Set.ext fun E => by simp only [coset,Set.mem_setOf_eq,zero_toggle]

theorem coset_add (K : Set (Set I)) (D E : Set I) :
    coset (coset K D) E = coset K (toggle D E) :=
  Set.ext fun _ => by simp only [coset,Set.mem_setOf_eq,toggle_assoc]

theorem coset_eq (l : Linear K) : coset K D = coset K E ↔ toggle D E ∈ K := by
  constructor
  · intro h
    exact h.ge (show E ∈ coset K E from by
      change toggle E E ∈ K; rw [toggle_same]; exact l.1)
  intro m
  have e : coset K (toggle D E) = K := Set.ext fun T => l.shift m T
  have q := congrArg (fun L => coset L E) e
  rwa [coset_add,return_diff] at q

def Bundle (A : Set I) (W : J → Set (Set I)) :=
  {p : J × Set (Set I) | ∃ D ∈ parts A, p.2 = coset (W p.1) D}

def atPart (W : J → Set (Set I)) (u : J) (d : D ∈ parts A) : Bundle A W :=
  ⟨(u,coset (W u) D),D,d,rfl⟩

def shift (d : D ∈ parts A) (p : Bundle A W) : Bundle A W :=
  ⟨(p.val.1,coset p.val.2 D),by
    obtain ⟨E,e,h⟩ := p.property
    exact ⟨_,(parts_linear _).2 e d,by dsimp only; rw [h,coset_add]⟩⟩

theorem shifted_part (W : J → Set (Set I)) (u : J) (d : D ∈ parts A) (e : E ∈ parts A) :
    shift d (atPart W u e) = atPart W u ((parts_linear A).2 e d) :=
  Subtype.ext (Prod.ext rfl (coset_add _ _ _))

theorem shift_empty (p : Bundle A W) : shift (parts_linear A).1 p = p :=
  Subtype.ext (Prod.ext rfl (coset_zero _))

theorem shift_add (d : D ∈ parts A) (e : E ∈ parts A) (p : Bundle A W) :
    shift d (shift e p) = shift ((parts_linear A).2 e d) p :=
  Subtype.ext (Prod.ext rfl (coset_add _ _ _))

theorem shift_eq (d : D ∈ parts A) (e : D = E) (t : E ∈ parts A) (p : Bundle A W) :
    shift d p = shift t p := by subst E; rfl

def switches (A : Set I) (W : J → Set (Set I)) (i : I) (p : Bundle A W) :=
  if a : i ∈ A then shift (part_one a) p else p

theorem switches_regular (A : Set I) (W : J → Set (Set I)) :
    CommutingInvolutions (switches A W) A := by
  constructor
  · intro i a p
    simp only [switches,dif_pos a]
    exact (shift_add _ _ _).trans ((shift_eq _ (toggle_same _) _ _).trans (shift_empty _))
  intro i a j b p
  simp only [switches,dif_pos a,dif_pos b]
  exact (shift_add _ _ _).trans ((shift_eq _ (toggle_commute _ _) _ _).trans
    (shift_add _ _ _).symm)

theorem switches_move (d : D ∈ parts A) (p : Bundle A W) :
    move (switches A W) D p = shift d p := by
  suffices aux : ∀ B (b : B ∈ parts A) (f : Bundle A W → Bundle A W),
      Listing (switches A W) B f → f p = shift b p from
    aux _ d _ (listed _ d.1)
  intro B b f q
  induction q with
  | nil => exact (shift_empty _).symm
  | @add i E f n t ih =>
    have a := b.2 (Set.mem_insert _ _)
    have e : E ∈ parts A := ⟨t.finite,(Set.subset_insert _ _).trans b.2⟩
    rw [Function.comp_apply,switches,dif_pos a,ih e,shift_add]
    exact shift_eq _ ((toggle_commute _ _).trans (insert_toggle n).symm) _ _

theorem shift_fixed (d : D ∈ parts A) (p : Bundle A W) (l : Linear (W p.val.1)) :
    shift d p = p ↔ D ∈ W p.val.1 := by
  obtain ⟨E,_,t⟩ := p.property
  have m : shift d p = p ↔ coset p.val.2 D = p.val.2 :=
    ⟨fun e => congrArg (fun q => q.val.2) e,fun e => Subtype.ext (Prod.ext rfl e)⟩
  rw [m,t,coset_add,coset_eq l,toggle_commute (toggle E D),toggle_twice]

theorem switches_stabilizer (p : Bundle A W) (l : Linear (W p.val.1))
    (u : W p.val.1 ⊆ parts A) :
    stabilizer (switches A W) A p = W p.val.1 := by
  ext D
  constructor
  · intro t
    exact (shift_fixed t.1 p l).mp ((switches_move t.1 p).symm.trans t.2)
  intro t
  exact ⟨u t,(switches_move (u t) p).trans ((shift_fixed _ _ l).mpr t)⟩

#print axioms coset_eq
#print axioms shift_add
#print axioms switches_regular
#print axioms switches_move
#print axioms shift_fixed
#print axioms switches_stabilizer

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
