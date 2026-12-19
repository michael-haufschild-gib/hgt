import GaloisForLFunctions.HTGeometry.Distinctions.Families.GraphColumns

/-!
# A failed insertion records a unique witness

When v alone forces u on a legal row, deleting both leaves a legal
row into which v cannot be reinserted. Given any edge fitting on the
initial row and containing v, its missing entries recover u.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

section Totals

variable {X Y : Type*} [Finite X] [Finite Y]

theorem sumOn_congr (A : Set X) {f g : X → ℕ} (h : ∀ x ∈ A, f x = g x) :
    sumOn A f = sumOn A g :=
  Finset.sum_congr rfl (fun x p => h x ((Set.Finite.mem_toFinset _).mp p))

theorem sumOn_filter (A : Set X) (p : X → Prop) (f : X → ℕ) :
    sumOn A (fun x => if p x then f x else 0) = sumOn {x ∈ A | p x} f := by
  unfold sumOn
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (Finset.ext fun _ => by simp only [Finset.mem_filter,
    Set.Finite.mem_toFinset,Set.mem_setOf]) (fun _ _ => rfl)

theorem sumOn_change (A : Set X) (B : Set Y) (f : X → Y → ℕ) :
    sumOn A (fun x => sumOn B (f x)) = sumOn B (fun y => sumOn A (fun x => f x y)) :=
  Finset.sum_comm

theorem sumOn_pairs (A : Set X) (f : X → Set Y) :
    sumOn A (fun x => (f x).ncard) = {p : X × Y | p.1 ∈ A ∧ p.2 ∈ f p.1}.ncard := by
  let P := {p : X × Y | p.1 ∈ A ∧ p.2 ∈ f p.1}
  have l (x) (h : x ∈ A) : (f x).ncard = {p ∈ P | x = p.1}.ncard := by
    refine Set.ncard_congr (fun y _ => (x,y)) (fun y v => ⟨⟨h,v⟩,rfl⟩)
      (fun _ _ _ _ e => congrArg Prod.snd e) ?_
    rintro ⟨z,y⟩ ⟨⟨_,v⟩,e⟩
    change x = z at e
    subst z
    exact ⟨y,v,rfl⟩
  have r (p) (t : p ∈ P) : {x ∈ A | x = p.1}.ncard = 1 :=
    Set.ncard_eq_one.mpr ⟨p.1,Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨t.1,rfl⟩,fun _ v => v.2⟩⟩
  change _ = P.ncard
  rw [sumOn_congr _ l,sumOn_swap A P (fun x p => x = p.1),
    sumOn_congr _ r,sumOn_const,Nat.mul_one]

end Totals

namespace Deletion

variable {I J : Type*} {D : Set (Set I)} {E : J → Set I} {x : J}
    {T : Set I} {u v : I}

def holes (D : Set (Set I)) (v : I) := {T ∈ negative D v | insert v T ∉ D}

def targets (D : Set (Set I)) (T : Set I) (v : I) := {u ∈ T | Needs D T v u}

def singles (D : Set (Set I)) (T : Set I) (v : I) :=
  {u ∈ T | Needs D T v u ∧ ∀ w ∈ T, Needs D T w u → w = v}

def units (D : Set (Set I)) (T : Set I) (v : I) :=
  (targets D T v).ncard + (singles D T v).ncard

def remove (v u : I) (T : Set I) := (T \ {u}) \ {v}

theorem after_remove (p : v ∈ T) (a : u ∈ T) (h : v ≠ u) :
    insert v (remove v u T) = T \ {u} ∧ insert u (insert v (remove v u T)) = T := by
  have b : insert v (remove v u T) = T \ {u} := by
    rw [remove,Set.insert_sdiff_singleton,Set.insert_eq_of_mem (show v ∈ T \ {u} from ⟨p,h⟩)]
  exact ⟨b,by rw [b,Set.insert_sdiff_singleton,Set.insert_eq_of_mem a]⟩

/-- Every remaining vertex can be covered without u. That cover
necessarily avoids v as well, because v needs u. -/
theorem remove_hole (p : v ∈ T) (a : u ∈ singles (generated E) T v) :
    remove v u T ∈ holes (generated E) v := by
  refine ⟨⟨?_,fun w => w.2 rfl⟩,?_⟩
  · intro i t
    by_contra n
    apply t.2
    apply a.2.2 i t.1.1
    refine ⟨t.1.2,fun R r l s => ?_⟩
    by_contra f
    have b : v ∉ R := fun q => f (a.2.1.2 _ r l q)
    obtain ⟨y,m,g⟩ := r i s
    exact n ⟨y,m,fun z w => ⟨⟨l (g w),fun h => f ((show z = u from h) ▸ g w)⟩,
      fun h => b ((show z = v from h) ▸ g w)⟩⟩
  rw [(after_remove p a.1 a.2.1.1).1]
  exact ((locked_iff a.1).mpr ⟨v,p,a.2.1⟩).2

/-- On fitting rows the difference between a fixed incident edge
and the reduced row consists of v and its unique target. -/
theorem recover_target (p : v ∈ E x) (t : E x ⊆ T)
    (a : u ∈ singles (generated E) T v) :
    (E x \ remove v u T) \ {v} = {u} := by
  have b := a.2.1.2 _ (generator E x) t p
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨⟨b,fun w => w.1.2 rfl⟩,a.2.1.1.symm⟩,?_⟩
  exact fun _ h => by_contra fun q => h.1.2 ⟨⟨t h.1.1,q⟩,h.2⟩

variable [Finite I]

theorem hole_count (p : v ∈ E x) :
    let D := generated E
    sumOn (containing D (E x)) (fun T => (singles D T v).ncard) ≤ (holes D v).ncard := by
  dsimp only
  rw [sumOn_pairs]
  refine Set.ncard_le_ncard_of_injOn (fun t => remove v t.2 t.1)
    (fun _ t => remove_hole (t.1.2 p) t.2) ?_
  rintro ⟨R,a⟩ t ⟨S,b⟩ s e
  have c := recover_target p t.1.2 t.2
  have d := recover_target p s.1.2 s.2
  change remove v a R = remove v b S at e
  change (E x \ remove v a R) \ {v} = {a} at c
  change (E x \ remove v b S) \ {v} = {b} at d
  rw [e,d] at c
  have j : b = a := (Set.ext_iff.mp c b).mp rfl
  subst b
  have g : R = S := (after_remove (t.1.2 p) t.2.1 t.2.2.1.1).2.symm.trans
    ((congrArg (fun W => insert a (insert v W)) e).trans
      (after_remove (s.1.2 p) s.2.1 s.2.2.1.1).2)
  rw [g]

/-- The signed frequency imbalance counts failed deletions minus
failed insertions. -/
theorem hole_balance (D : Set (Set I)) (v : I) :
    2 * frequency D v + (holes D v).ncard = D.ncard + (blockedRows D v).ncard := by
  have l : blockedRows D v ⊆ affirmative D v := fun _ t => ⟨t.1,t.2.1⟩
  have h : holes D v ⊆ negative D v := fun _ t => t.1
  have e : (affirmative D v \ blockedRows D v).ncard =
      (negative D v \ holes D v).ncard := by
    refine Set.ncard_congr (fun T _ => T \ {v}) ?_ ?_ ?_
    · intro T t
      have b : T \ {v} ∈ D := by_contra fun n => t.2 ⟨t.1.1,t.1.2,n⟩
      exact ⟨⟨b,fun p => p.2 rfl⟩,fun w => w.2 (by
        rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem t.1.2]
        exact t.1.1)⟩
    · intro S T s t q
      have b := congrArg (fun W => insert v W) q
      change insert v (S \ {v}) = insert v (T \ {v}) at b
      rwa [Set.insert_sdiff_singleton,Set.insert_sdiff_singleton,
        Set.insert_eq_of_mem s.1.2,Set.insert_eq_of_mem t.1.2] at b
    intro S s
    have f : insert v S ∈ D := by_contra fun n => s.2 ⟨s.1,n⟩
    have b : insert v S \ {v} = S := Set.ext fun i =>
      ⟨fun p => p.1.resolve_left p.2,fun p => ⟨Or.inr p,fun e => s.1.2 ((show i = v from e) ▸ p)⟩⟩
    exact ⟨insert v S,⟨⟨f,Set.mem_insert _ _⟩,fun n => n.2.2 (b.symm ▸ s.1.1)⟩,b⟩
  have a := Set.ncard_sdiff_add_ncard_of_subset l
  change _ + _ = frequency D v at a
  have b := Set.ncard_sdiff_add_ncard_of_subset h
  have g := frequency_add_negative D v
  omega

#print axioms after_remove
#print axioms remove_hole
#print axioms recover_target
#print axioms hole_count
#print axioms hole_balance

end Deletion

#print axioms sumOn_congr
#print axioms sumOn_filter
#print axioms sumOn_change
#print axioms sumOn_pairs

end GaloisForLFunctions.HTGeometry.Distinctions.Families
