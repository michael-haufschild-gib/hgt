import GaloisForLFunctions.HTGeometry.UniformObservations.Neighbourhoods
import GaloisForLFunctions.HTGeometry.UniformObservations.Wedge

/-!
# The minimum is already forced by two tests on common blockers

For each compatible pair, require that its common blockers be mutually
compatible and never a singleton. The ambient system need not admit
any decomposition into roles. In an extension of a wedge, the new
blockers must distinguish every pair of noncentral alternatives from
opposite sides. At the minimum each such pair has exactly one new
blocker and these exhaust the complement.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion

open LocalTests

universe u v

/-- Only excluded pairs, injections and two tests on common neighbours
enter the comparison of sizes. No directions or trial tables occur. -/
def possibleSizes {E : Type u} (N : Set (Set E)) : Set ℕ :=
  {n | ∃ (F : Type u) (_ : Fintype F) (M : Set (Set F)) (f : E → F),
    Fintype.card F = n ∧ Faithful N M f ∧ NoDiamond M ∧ Squares M}

theorem undo_subset {E : Type u} (N : Set (Set E)) :
    sizesAllowingUndo N ⊆ possibleSizes N := by
  rintro _ ⟨F,fin,M,f,T,h,g,p,r⟩
  exact ⟨F,fin,M,f,h,g,p.roles.noDiamond,(fills_iff_squares _).mp (p.complete r).2⟩

namespace Cross

variable {a b : ℕ} {F : Type v} {M : Set (Set F)} {f : Points a b → F}

def centre : Points a b := .inl none
def west (i : Fin a) : Points a b := .inl (some i)
def east (j : Fin b) : Points a b := .inr j

theorem touch_wedge (x y : Points a b) : Touch (wedge a b) x y ↔ excluded x y := by
  rw [wedge_eq,(presents a b).touch]
  cases x <;> cases y <;>
    simp only [excluded,row,col,Sum.elim_inl,Sum.elim_inr,id_eq,or_true,true_or,
      reduceCtorEq,or_false,eq_comm]

theorem central (x : Points a b) : Touch (wedge a b) centre x := by
  rw [touch_wedge]
  cases x with
  | inl => trivial
  | inr => rfl

theorem opposite (i : Fin a) (j : Fin b) : ¬ Touch (wedge a b) (west i) (east j) := by
  rw [touch_wedge]
  change ¬ (some i = none)
  intro h
  cases h

/-- A common blocker different from the shared point. -/
def New (M : Set (Set F)) (f : Points a b → F) (i : Fin a) (j : Fin b) (z : F) : Prop :=
  z ≠ f centre ∧ Touch M (f (west i)) z ∧ Touch M z (f (east j))

variable (h : Faithful (wedge a b) M f)

include h

theorem exists_new (sq : Squares M) (i : Fin a) (j : Fin b) : ∃ z, New M f i j z :=
  sq _ _ _ ((h.2 _ _).mp (central (west i)).flip) ((h.2 _ _).mp (central (east j)))
    (mt (h.2 _ _).mpr (opposite i j))

variable {i k : Fin a} {j l : Fin b} {z : F}

theorem new_avoids (d : NoDiamond M) (p : New M f i j z) : ¬ Touch M z (f centre) :=
  fun t => p.1 (d (mt (h.2 _ _).mpr (opposite i j)) p.2.1 p.2.2
    ((h.2 _ _).mp (central _).flip) ((h.2 _ _).mp (central _)) t)

theorem new_outside (d : NoDiamond M) (p : New M f i j z) (x : Points a b) :
    z ≠ f x := by
  rintro rfl
  exact new_avoids h d p ((h.2 _ _).mp (central _).flip)

/-- Each added point determines the two alternatives that forced it. -/
theorem new_determines (d : NoDiamond M) (p : New M f i j z) (q : New M f k l z) :
    i = k ∧ j = l := by
  have n := new_avoids h d p
  have w : Touch (wedge a b) (west i) (west k) := (touch_wedge _ _).mpr True.intro
  have e : Touch (wedge a b) (east j) (east l) := (touch_wedge _ _).mpr True.intro
  have u := d n p.2.1.flip ((h.2 _ _).mp (central _).flip)
    q.2.1.flip ((h.2 _ _).mp (central _).flip) ((h.2 _ _).mp w)
  have v := d n p.2.2 ((h.2 _ _).mp (central _).flip)
    q.2.2 ((h.2 _ _).mp (central _).flip) ((h.2 _ _).mp e)
  exact ⟨Option.some.inj (Sum.inl.inj (h.1 u)),Sum.inr.inj (h.1 v)⟩

/-- Any selection of new blockers gives an injection on the disjoint
union of original observations and demands. -/
theorem inject (d : NoDiamond M) (g : Fin a × Fin b → F)
    (p : ∀ t, New M f t.1 t.2 (g t)) : Function.Injective (Sum.elim f g) := by
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (h.1 e)
  · exact (new_outside h d (p y) x e.symm).elim
  · exact (new_outside h d (p x) y e).elim
  · change g x = g y at e
    have q := new_determines h d (p x) (e.symm ▸ p y : New M f y.1 y.2 (g x))
    exact congrArg Sum.inr (Prod.ext q.1 q.2)

omit h in
theorem demand_count (a b : ℕ) :
    Fintype.card (Points a b ⊕ (Fin a × Fin b)) = (a+1)*(b+1) := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.mul_add,Nat.add_mul,one_mul,mul_one]
  have aux := raw_size a b
  omega

variable [Fintype F]

theorem local_bound (d : NoDiamond M) (sq : Squares M) :
    (a+1)*(b+1) ≤ Fintype.card F := by
  choose g p using fun t : Fin a × Fin b => exists_new h sq t.1 t.2
  rw [← demand_count]
  exact Fintype.card_le_of_injective _ (inject h d g p)

/-- At equality no spare alternative is available. The added alternatives
are in canonical bijection with the demands, even without the claw test. -/
theorem equality (d : NoDiamond M) (sq : Squares M) (size : Fintype.card F = (a+1)*(b+1)) :
    (∀ i j, ∃! z, New M f i j z) ∧
    ∀ z, z ∉ Set.range f ↔ ∃ i j, New M f i j z := by
  choose g p using fun t : Fin a × Fin b => exists_new h sq t.1 t.2
  have onto := ((Fintype.bijective_iff_injective_and_card (Sum.elim f g)).mpr
    ⟨inject h d g p,(demand_count a b).trans size.symm⟩).2
  have reach (z : F) (n : z ∉ Set.range f) : ∃ t, g t = z := by
    obtain ⟨x,rfl⟩ := onto z
    cases x with
    | inl x => exact (n ⟨x,rfl⟩).elim
    | inr t => exact ⟨t,rfl⟩
  constructor
  · intro i j
    refine ⟨_,p (i,j),?_⟩
    intro z u
    obtain ⟨t,rfl⟩ := reach z (fun ⟨x,e⟩ => new_outside h d u x e.symm)
    have eq := new_determines h d (p t) u
    exact congrArg g (Prod.ext eq.1 eq.2)
  · intro z
    constructor
    · intro n
      obtain ⟨t,rfl⟩ := reach z n
      exact ⟨_,_,p t⟩
    · rintro ⟨i,j,u⟩ ⟨x,e⟩
      exact new_outside h d u x e.symm

omit h in
theorem minimum (a b : ℕ) : IsLeast (possibleSizes (wedge a b)) ((a+1)*(b+1)) := by
  refine ⟨undo_subset _ (wedge_minimum a b).1,?_⟩
  rintro n ⟨F,fin,M,f,rfl,g,d,sq⟩
  exact local_bound g d sq

end Cross

/-- Size composition can be read without any operational tests. -/
theorem minimum_eq (a b : ℕ+) :
    IsLeast (possibleSizes (Cross.wedge (a.val-1) (b.val-1))) (joinSize a b).val := by
  rw [joinSize_eq,PNat.mul_coe]
  have h := Cross.minimum (a.val-1) (b.val-1)
  rwa [Nat.sub_add_cancel a.pos,Nat.sub_add_cancel b.pos] at h

#print axioms Cross.new_determines
#print axioms Cross.local_bound
#print axioms Cross.equality
#print axioms Cross.minimum
#print axioms minimum_eq

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion
