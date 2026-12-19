import GaloisForLFunctions.HTGeometry.Distinctions.CompletedArraysAndEmptySystems

/-!
# Unbounded obstructions already with two items

A path of identical copies cannot close up with an exchange. Deleting any population allows the exchange to be realized. Every size of obstruction therefore occurs for the same bit on two items.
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

/-- Actual nonidentity symmetry on the smallest useful population. -/
theorem moving_bit :
    ∃ e : Equiv.Perm (Closed (full Bool)), Symmetry (full Bool) e ∧ e ≠ Equiv.refl _ := by
  let p : Bool → Bool := fun x => !x
  have b : Incomplete.Keeps (full Bool) p := by
    intro S
    change p '' S = Set.univ ↔ S = Set.univ
    have inv (x : Bool) : p (p x) = x := by cases x <;> rfl
    constructor
    · intro m
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨y,u,h⟩ := m.ge (Set.mem_univ (p x))
      have r : y = x := (inv y).symm.trans ((congrArg _ h).trans (inv x))
      exact r ▸ u
    rintro rfl
    exact Set.eq_univ_of_forall fun x => ⟨p x,Set.mem_univ _,inv x⟩
  obtain ⟨e,⟨s,t⟩,_⟩ := (order_finite full_complete (finite_profiles _)).mp (ordinary.mpr b)
  refine ⟨e,s,fun h => ?_⟩
  rw [h] at t
  have r : hull (full Bool) (p '' {true}) = hull (full Bool) {true} :=
    congrArg Subtype.val (t {true})
  rw [full_hull,full_hull,Set.image_singleton] at r
  have l : false = true := Set.singleton_injective r
  cases l

def last (n : ℕ) : Fin (n+2) := ⟨n+1,by omega⟩

/-- Consecutive copies are to be identical, while a prescribed record
connects the two endpoints. Only constraints on the selected labels count. -/
def Polygon (M : Set (Set X)) (n : ℕ) (B : Set (Set (Bool × X)))
    (S : Set (Fin (n+2))) (K : Set (Set (Fin (n+2) × X))) :=
  Minimum M K ∧
    (∀ i ∈ S, ∀ j ∈ S, i.val + 1 = j.val → pair K i j = eraseIndex M) ∧
    (0 ∈ S → last n ∈ S → pair K 0 (last n) = B)

theorem polygon_only [Finite X] (n : ℕ) {K : Set (Set (Fin (n+2) × X))}
    (q : Polygon M n B Set.univ K) : B = eraseIndex M := by
  obtain ⟨h,t,s⟩ := q
  have w (m : ℕ) (l : m < n+2) : pair K 0 ⟨m,l⟩ = eraseIndex M := by
    induction m with
    | zero => exact h.diagonal _
    | succ m ih =>
      let i : Fin (n+2) := ⟨m,by omega⟩
      let j : Fin (n+2) := ⟨m+1,l⟩
      have p := h.chain 0 i j
      rw [t i (Set.mem_univ _) j (Set.mem_univ _) rfl] at p
      exact ((neutral_right _ _ _).mp p).2.trans (ih i.isLt)
  exact (s (Set.mem_univ _) (Set.mem_univ _)).symm.trans (w (n+1) (last n).isLt)

theorem polygon_missing [Finite X] (n : ℕ) (h : Minimum M B)
    (S : Set (Fin (n+2))) (p : S ≠ Set.univ) : ∃ K, Polygon M n B S K := by
  obtain ⟨e,⟨t,rfl⟩,_⟩ := (two_finite _ _).mp h
  obtain ⟨k,a⟩ : ∃ k, k ∉ S := by
    by_contra w
    exact p (Set.eq_univ_of_forall fun x => Classical.byContradiction fun l => w ⟨x,l⟩)
  let E : Fin (n+2) → Equiv.Perm (Closed M) :=
    fun i => if k.val < i.val then e else Equiv.refl _
  have r : Family M E := by
    intro i
    unfold E
    split
    · exact t
    exact identity_symmetry _
  let g := finite_complete M
  refine ⟨_,(r.exhaustive g).minimum 0,?_,?_⟩
  · intro i b j c l
    have d : i.val ≠ k.val := fun z => a (Fin.ext z ▸ b)
    have same : E j = E i := by
      have u : k.val < j.val ↔ k.val < i.val := by omega
      simp only [E,u]
    rw [r.two,same,← link_id g]
    exact congrArg _ (Equiv.ext fun _ => (E i).symm_apply_apply _)
  intro _ v
  have l : k.val ≠ n+1 := fun u => a ((show last n = k from (Fin.ext (show k.val = (last n).val from u)).symm) ▸ v)
  have x : E (last n) = e := if_pos (show k.val < n+1 by omega)
  have y : E 0 = Equiv.refl _ := if_neg (Nat.not_lt_zero _)
  rw [r.two,x,y]
  rfl

/-- Even on two items, no bounded number of populations detects all
obstructions with missing comparisons. -/
theorem unbounded_obstruction (n : ℕ) :
    ∃ B, Minimum (full Bool) B ∧
      (¬ ∃ K, Polygon (full Bool) n B Set.univ K) ∧
      ∀ S, S ≠ Set.univ → ∃ K, Polygon (full Bool) n B S K := by
  obtain ⟨e,t,b⟩ := moving_bit
  have r := link_minimum full_complete t
  refine ⟨_,r,?_,polygon_missing _ r⟩
  rintro ⟨K,h⟩
  exact b (link_unique t (identity_symmetry _) ((polygon_only _ h).trans (link_id _).symm))

#print axioms moving_bit
#print axioms polygon_only
#print axioms polygon_missing
#print axioms unbounded_obstruction

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
