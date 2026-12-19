import GaloisForLFunctions.HTGeometry.Distinctions.SimultaneousResets

/-!
# Why fewer than four states never obstruct simultaneous selection

With at most three states the common refinement of two
incomparable observations is equality. Adding the identity
reset thus makes every collection closed under refinement.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

variable {X : Type*} {H : Set (Setoid X)} {K L J : Setoid X} {f g : X → X} {x y z : X}

variable {S U V : Set (Setoid X)} {F : Setoid X → X → X}

theorem splits_bot (H : Set (Setoid X)) : Splits H ⊥ := by
  have e : Setoid.ker (id : X → X) = ⊥ := Setoid.ext fun _ _ => Iff.rfl
  exact ⟨id,⟨fun _ _ _ _ h => h,fun f _ x y h =>
    congrArg f (show x = y from h),fun _ => rfl⟩,e⟩

theorem no_four [Finite X] (c : Nat.card X ≤ 3) (p : x ≠ y) (q : x ≠ z) (r : y ≠ z)
    (v : X) : v = x ∨ v = y ∨ v = z := by
  by_contra n
  have u : v ∉ ({x,y,z} : Set X) := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using n
  have t : x ∉ ({y,z} : Set X) := by simp [p,q]
  have h := Set.ncard_le_ncard (Set.subset_univ ({v,x,y,z} : Set X))
  rw [Set.ncard_insert_of_notMem u,Set.ncard_insert_of_notMem t,Set.ncard_pair r,
    Set.ncard_univ] at h
  exact absurd (h.trans c) (by decide)

theorem small_order [Finite X] (c : Nat.card X ≤ 3) (p : x ≠ y)
    (a : K x y) (b : L x y) : K ≤ L ∨ L ≤ K := by
  by_cases k : ∀ v, K x v
  · exact Or.inr (Setoid.le_def.mpr fun {u v} _ => K.trans (K.symm (k u)) (k v))
  obtain ⟨z,s⟩ := not_forall.mp k
  have l := no_four (z := z) c p (fun h => s (by rw [← h])) (fun h => s (by rw [← h]; exact a))
  have t (v) (h : K x v) : L x v := by
    rcases l v with rfl|rfl|rfl
    · exact L.refl _
    · exact b
    exact (s h).elim
  have u (v) (h : ¬K x v) : v = z :=
    (l v).resolve_left (fun g => h (by rw [g])) |>.resolve_left (fun g => h (by rw [g]; exact a))
  left
  apply Setoid.le_def.mpr
  intro i j h
  by_cases m : K x i
  · exact L.trans (L.symm (t _ m)) (t _ (K.trans m h))
  rw [u _ m,u j (fun w => m (K.trans w (K.symm h)))]

theorem small_refines [Finite X] (c : Nat.card X ≤ 3) (S : Set (Setoid X)) :
    Refines (insert ⊥ S) := by
  intro K k L l
  by_cases a : K ≤ L
  · rw [inf_eq_left.mpr a]; exact k
  by_cases b : L ≤ K
  · rw [inf_eq_right.mpr b]; exact l
  have h : K ⊓ L = ⊥ := le_antisymm (Setoid.le_def.mpr fun {x y} t =>
    show x = y from by_contra fun n => b ((small_order c n t.1 t.2).resolve_left a)) bot_le
  rw [h]; exact Set.mem_insert _ _

theorem small_choices [Finite X] (c : Nat.card X ≤ 3) (s : S.Finite)
    (p : ∀ K ∈ S, Splits H K) : ∃ F, Family H S F := by
  have t : ∀ K ∈ insert (⊥ : Setoid X) S, Splits H K := by
    rintro K (rfl|k)
    · exact splits_bot H
    exact p _ k
  obtain ⟨F,h⟩ := (simultaneous (s.insert _) (small_refines c S)).mpr t
  exact ⟨F,fun _ k => h.1 _ (.inr k),fun _ k _ l => h.2 _ (.inr k) _ (.inr l)⟩

#print axioms splits_bot
#print axioms no_four
#print axioms small_order
#print axioms small_refines
#print axioms small_choices

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
