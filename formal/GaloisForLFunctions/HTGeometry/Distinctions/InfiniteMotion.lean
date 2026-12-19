import GaloisForLFunctions.HTGeometry.Distinctions.FiniteCancellation

/-!
# When exterior motion changes the answer

Moving one point out of an infinite class and shifting an infinite
sequence in the complement can be invisible outside the chosen rays.
Two infinite classes permit a change at one point. One infinite
coinfinite class already obstructs exact localization of records.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

variable {X Y : Type*} {f : X → Y} {c d : Y}

private def advance : ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | .inl 0 => .inr 0
  | .inl (n+1) => .inl n
  | .inr n => .inr (n+1)

private def retreat : ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | .inr 0 => .inl 0
  | .inr (n+1) => .inr n
  | .inl n => .inl (n+1)

private def step : Equiv.Perm (ℕ ⊕ ℕ) where
  toFun := advance
  invFun := retreat
  left_inv := by rintro (_|_) <;> rename_i n <;> cases n <;> rfl
  right_inv := by rintro (_|_) <;> rename_i n <;> cases n <;> rfl

/-- A bilateral shift between disjoint rays, the identity off their union. -/
theorem along_rays (u v : ℕ ↪ X) (d : ∀ n m, u n ≠ v m) :
    ∃ e : Equiv.Perm X, e (u 0) = v 0 ∧ (∀ n, e (u (n+1)) = u n) ∧
      (∀ n, e (v n) = v (n+1)) ∧ ∀ x, (∀ n, x ≠ u n) → (∀ n, x ≠ v n) → e x = x := by
  let k : ℕ ⊕ ℕ → X := Sum.elim u v
  have i : Function.Injective k := by
    rintro (a|a) (b|b) r
    · exact congrArg Sum.inl (u.injective r)
    · exact (d a b r).elim
    · exact (d b a r.symm).elim
    exact congrArg Sum.inr (v.injective r)
  let p := Equiv.ofInjective k i
  let e := step.extendDomain p
  have on (x) : e (k x) = k (step x) := Equiv.Perm.extendDomain_apply_image step p x
  refine ⟨e,on (.inl 0),fun n => on (.inl (n+1)),fun n => on (.inr n),?_⟩
  intro x a b
  apply Equiv.Perm.extendDomain_apply_not_subtype
  rintro ⟨n,rfl⟩
  rcases n with m|m
  · exact a m rfl
  exact b m rfl

private def ray {P : X → Prop} [Infinite (Subtype P)] : ℕ ↪ X where
  toFun n := (Infinite.natEmbedding (Subtype P) n).val
  inj' _ _ h := (Infinite.natEmbedding (Subtype P)).injective (Subtype.ext h)

private theorem ray_mem {P : X → Prop} [Infinite (Subtype P)] (n) : P (ray (P := P) n) :=
  (Infinite.natEmbedding (Subtype P) n).property

theorem one_discrepancy (n : c ≠ d) (i : Infinite (Fibre f c)) (j : Infinite (Fibre f d)) :
    ∃ g, EqualMass g f ∧ ∃ x, f x = c ∧ g x = d ∧ changed f g = {x} := by
  let u := ray (P := fun x => f x = c)
  let v := ray (P := fun x => f x = d)
  have a (k) : f (u k) = c := ray_mem (P := fun x => f x = c) k
  have b (k) : f (v k) = d := ray_mem (P := fun x => f x = d) k
  obtain ⟨e,t,r,s,w⟩ := along_rays u v
    (fun k l h => n ((a k).symm.trans ((congrArg f h).trans (b l))))
  have y : f (e (u 0)) = d := (congrArg f t).trans (b 0)
  refine ⟨f ∘ e,equalMass_iff.mpr ⟨e,rfl⟩,u 0,a 0,y,?_⟩
  ext x
  change f (e x) ≠ f x ↔ x = u 0
  refine ⟨fun p => ?_,by rintro rfl; rw [a,y]; exact n.symm⟩
  by_cases k : ∃ l, x = u l
  · obtain ⟨l,rfl⟩ := k
    cases l with
    | zero => rfl
    | succ m => exact (p (by rw [r,a,a])).elim
  by_cases m : ∃ l, x = v l
  · obtain ⟨l,rfl⟩ := m
    exact (p (by rw [s,b,b])).elim
  exact (p (congrArg f (w x (not_exists.mp k) (not_exists.mp m)))).elim

/-- In an exact local realization every lost occurrence must be
replaced by an occurrence at a different changed position. -/
theorem Local.replacement {g : X → Y} (h : Local f g) {x : X} (p : x ∈ changed f g) :
    ∃ y ∈ changed f g, g y = f x := by
  obtain ⟨e⟩ := local_iff.mp h (f x)
  let a : Fibre (onSet f (changed f g)) (f x) := ⟨⟨x,p⟩,rfl⟩
  exact ⟨(e.symm a).val.val,(e.symm a).val.property,(e.symm a).property⟩

theorem escape (c : Y) (i : Infinite (Fibre f c)) (j : Infinite (Other f c)) :
    ∃ g, EqualMass g f ∧ ¬ Local f g := by
  let u := ray (P := fun x => f x = c)
  let v := ray (P := fun x => f x ≠ c)
  have a (k) : f (u k) = c := ray_mem (P := fun x => f x = c) k
  have b (k) : f (v k) ≠ c := ray_mem (P := fun x => f x ≠ c) k
  obtain ⟨e,t,r,s,w⟩ := along_rays u v
    (fun k l h => b l ((congrArg f h.symm).trans (a k)))
  refine ⟨f ∘ e,equalMass_iff.mpr ⟨e,rfl⟩,fun h => ?_⟩
  have p : u 0 ∈ changed f (f ∘ e) := by
    change f (e (u 0)) ≠ f (u 0)
    rw [t,a]
    exact b 0
  obtain ⟨x,q,z⟩ := h.replacement p
  have k : f (e x) = c := z.trans (a 0)
  have out : f x ≠ c := fun t => q (k.trans t.symm)
  have l (n) : x ≠ u n := fun h => out ((congrArg f h).trans (a n))
  have m (n) : x ≠ v n := by
    intro bnd
    rw [bnd,s] at k
    exact b _ k
  exact out ((congrArg f (w x l m).symm).trans k)

/-- Exact support localization allows one infinite class. -/
theorem all_supports :
    (∀ g, EqualMass g f → Possible f (changed f g)) ↔
      ∀ c d, Infinite (Fibre f c) → Infinite (Fibre f d) → c = d := by
  constructor
  · intro r c d i j
    by_contra n
    obtain ⟨g,t,x,_,_,e⟩ := one_discrepancy n i j
    have h := r g t
    rw [e] at h
    obtain ⟨y,p,k⟩ := h.crossing (x := x) rfl
    exact k (congrArg f (Set.mem_singleton_iff.mp p).symm)
  intro u g h
  by_cases p : ∀ y, Finite (Fibre f y)
  · exact (h.local_of_finite p).possible
  obtain ⟨y,k⟩ := not_forall.mp p
  exact h.possible_of_except y fun z n => not_infinite_iff_finite.mp
    fun t => n (u z y t (not_finite_iff_infinite.mp k))

/-- Exact record localization is strictly stronger at infinite resolution. -/
theorem all_records :
    (∀ g, EqualMass g f → Local f g) ↔
      ∀ c, Finite (Fibre f c) ∨ Finite (Other f c) := by
  constructor
  · intro r c
    by_cases k : Finite (Fibre f c)
    · exact .inl k
    right
    apply not_infinite_iff_finite.mp
    intro j
    obtain ⟨g,h,u⟩ := escape c (not_finite_iff_infinite.mp k) j
    exact u (r g h)
  intro u g h
  by_cases k : ∀ y, Finite (Fibre f y)
  · exact h.local_of_finite k
  obtain ⟨y,j⟩ := not_forall.mp k
  exact h.local_cofinite y ((u y).resolve_left j)

#print axioms along_rays
#print axioms one_discrepancy
#print axioms Local.replacement
#print axioms escape
#print axioms all_supports
#print axioms all_records

end GaloisForLFunctions.HTGeometry.Distinctions
