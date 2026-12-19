import GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar.OneOrderSupport

/-!
# The shortest relation on three labels

With distinct energies at two anchors the space of balanced relations
on three labels is a line. A shortest nonzero vector on that line
minimizes all absolute coordinates at once. A single moment order
can thus recover the relation by padding at two different locations.
-/

open scoped Classical

noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar

open Finset

variable {X : Type*} [Fintype X] {E F : X → ℝ} {x a b : X} {z w : X → ℤ} {m : ℕ}

/-- Nonzero resonances within m copies on these three named labels. -/
def OnThree (E : X → ℝ) (m : ℕ) (x a b : X) (z : X → ℤ) : Prop :=
  Accept (levels E) z ∧ z ≠ 0 ∧ variation z ≤ 2*m ∧
    ∀ i, i ≠ x → i ≠ a → i ≠ b → z i = 0

theorem sum_three {R : Type*} [AddCommMonoid R] (xa : x ≠ a) (xb : x ≠ b)
    (ab : a ≠ b) (f : X → R) (s : ∀ i, i ≠ x → i ≠ a → i ≠ b → f i = 0) :
    (∑ i, f i) = f x + (f a + f b) := by
  have h (i : X) (_ : i ∈ univ) (k : i ∉ ({x,a,b} : Finset X)) : f i = 0 := by
    simp only [mem_insert,mem_singleton,not_or] at k
    exact s _ k.1 k.2.1 k.2.2
  rw [← sum_subset (subset_univ _) h,sum_insert (by simp [xa,xb]),sum_pair ab]

theorem OnThree.equations (t : OnThree E m x a b z) (xa : x ≠ a) (xb : x ≠ b) (ab : a ≠ b) :
    z x + (z a + z b) = 0 ∧
      (z x : ℝ)*(E x - E a) + (z b : ℝ)*(E b - E a) = 0 := by
  have h := t.1.1
  have l := t.1.2
  rw [sum_three xa xb ab z t.2.2.2] at h
  rw [level_sum,sum_three xa xb ab _ (fun i u v r => by rw [t.2.2.2 i u v r]; simp)] at l
  have c : (z x : ℝ) + (z a + (z b : ℝ)) = 0 := by exact_mod_cast h
  refine ⟨h,?_⟩
  linear_combination l - E a * c

theorem OnThree.nonzero (t : OnThree E m x a b z) (xa : x ≠ a) (xb : x ≠ b)
    (d : E a ≠ E b) : z x ≠ 0 := by
  obtain ⟨c,e⟩ := t.equations xa xb (ne_of_apply_ne _ d)
  intro h
  rw [h,Int.cast_zero,zero_mul,zero_add] at e
  have g := Int.cast_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr d.symm))
  apply t.2.1
  funext i
  rw [Pi.zero_apply]
  by_cases u : i = x
  · rwa [u]
  by_cases v : i = a
  · rw [v]; omega
  by_cases r : i = b
  · rwa [r]
  exact t.2.2.2 _ u v r

private theorem cross (s : OnThree E m x a b z) (t : OnThree E m x a b w)
    (xa : x ≠ a) (xb : x ≠ b) (d : E a ≠ E b) (i : X) :
    z i * w x = w i * z x := by
  obtain ⟨u,e⟩ := s.equations xa xb (ne_of_apply_ne _ d)
  obtain ⟨v,f⟩ := t.equations xa xb (ne_of_apply_ne _ d)
  have p : z b * w x = w b * z x := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul,Int.cast_mul]
    apply mul_right_cancel₀ (sub_ne_zero.mpr d.symm)
    linear_combination (w x : ℝ) * e - (z x : ℝ) * f
  by_cases j : i = x
  · rw [j,mul_comm]
  by_cases k : i = a
  · rw [k]
    linear_combination w x * u - z x * v - p
  by_cases l : i = b
  · rwa [l]
  rw [s.2.2.2 _ j k l,t.2.2.2 _ j k l,zero_mul,zero_mul]

/-- Minimizing the x-coordinate minimizes all absolute counts. -/
theorem shortest (t : OnThree E m x a b z) (xa : x ≠ a) (xb : x ≠ b)
    (d : E a ≠ E b) :
    ∃ w, OnThree E m x a b w ∧ ∀ v, OnThree E m x a b v →
      ∀ i, (w i).natAbs ≤ (v i).natAbs := by
  have h : ∃ k, ∃ w, OnThree E m x a b w ∧ (w x).natAbs = k := ⟨_,z,t,rfl⟩
  obtain ⟨w,s,e⟩ := Nat.find_spec h
  refine ⟨w,s,fun v r i => ?_⟩
  have l : (w x).natAbs ≤ (v x).natAbs := e.trans_le (Nat.find_min' h ⟨v,r,rfl⟩)
  have c := congrArg Int.natAbs (cross s r xa xb d i)
  rw [Int.natAbs_mul,Int.natAbs_mul] at c
  exact Nat.le_of_mul_le_mul_right (c.trans_le (Nat.mul_le_mul_left _ l))
    (Int.natAbs_pos.mpr (r.nonzero xa xb d))

variable [DecidableEq X]

private theorem pad_a (e : polynomial (levels E) m = polynomial (levels F) m)
    (t : OnThree E m x a b z) (j : X) (memb : j = x ∨ j = a) :
    ∃ v, OnThree F m x a b v ∧ ∀ i, i ≠ j → (v i).natAbs ≤ (z i).natAbs := by
  obtain ⟨v,g,n,r,k⟩ := padded e t.1 t.2.1 t.2.2.1 j
  refine ⟨v,⟨g,n,r,fun i u l q => ?_⟩,k⟩
  have ne : i ≠ j := fun p => memb.elim (fun b => u (p.trans b)) (fun b => l (p.trans b))
  have s := k i ne
  rw [t.2.2.2 i u l q] at s
  omega

/-- The two polynomials have a common shortest relation. -/
theorem shared_shortest (e : polynomial (levels E) m = polynomial (levels F) m)
    (p : 0 < m) (t : OnThree E m x a b z) (xa : x ≠ a) (xb : x ≠ b) (d : E a ≠ E b) :
    ∃ v, OnThree E m x a b v ∧ OnThree F m x a b v := by
  have g : F a ≠ F b := fun h => d (pairs_at e.symm p _ _ h)
  obtain ⟨u,r,s⟩ := shortest t xa xb d
  obtain ⟨y,v,k⟩ := pad_a e r a (.inr rfl)
  obtain ⟨w,h,l⟩ := shortest v xa xb g
  have bound (i) : (w i).natAbs ≤ (u i).natAbs := by
    by_cases q : i = a
    · obtain ⟨o,c,b⟩ := pad_a e r x (.inl rfl)
      exact (l o c i).trans (b i (fun h => xa (h.symm.trans q)))
    exact (l y v i).trans (k i q)
  have eq (i) : (u i).natAbs = (w i).natAbs := by
    apply le_antisymm _ (bound i)
    by_cases q : i = a
    · obtain ⟨o,c,b⟩ := pad_a e.symm h x (.inl rfl)
      exact (s o c i).trans (b i (fun h => xa (h.symm.trans q)))
    obtain ⟨o,c,b⟩ := pad_a e.symm h a (.inr rfl)
    exact (s o c i).trans (b i q)
  have ab := ne_of_apply_ne _ d
  have R := (r.equations xa xb ab).1
  have H := (h.equations xa xb ab).1
  have choice : (u x = w x ∧ u a = w a ∧ u b = w b) ∨
      (u x = -w x ∧ u a = -w a ∧ u b = -w b) := by
    have x' := Int.natAbs_eq_natAbs_iff.mp (eq x)
    have a' := Int.natAbs_eq_natAbs_iff.mp (eq a)
    have b' := Int.natAbs_eq_natAbs_iff.mp (eq b)
    omega
  refine ⟨u,r,⟨r.1.1,?_⟩,r.2⟩
  have f := (h.equations xa xb ab).2
  have bal : (u x : ℝ) + (u a + (u b : ℝ)) = 0 := by exact_mod_cast R
  rw [level_sum,sum_three xa xb ab _ (fun i j k l => by rw [r.2.2.2 i j k l]; simp)]
  rcases choice with ⟨t₁,_,t₂⟩|⟨t₁,_,t₂⟩
  · rw [← t₁,← t₂] at f
    linear_combination f + F a * bal
  rw [show w x = -u x by omega,show w b = -u b by omega,Int.cast_neg,Int.cast_neg] at f
  linear_combination -f + F a * bal

/-- A single measured degree fixes the ratio of any three levels
admitting a nonzero relation at that height. -/
theorem triple_ratio (e : polynomial (levels E) m = polynomial (levels F) m)
    (p : 0 < m) (t : OnThree E m x a b z) (xa : x ≠ a) (xb : x ≠ b) (d : E a ≠ E b) :
    (E x - E a)*(F b - F a) = (F x - F a)*(E b - E a) := by
  obtain ⟨w,s,r⟩ := shared_shortest e p t xa xb d
  have h := (s.equations xa xb (ne_of_apply_ne _ d)).2
  have l := (r.equations xa xb (ne_of_apply_ne _ d)).2
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr (s.nonzero xa xb d) : (w x:ℝ) ≠ 0)
  linear_combination (F b-F a) * h - (E b-E a) * l

#print axioms shortest
#print axioms shared_shortest
#print axioms triple_ratio

end GaloisForLFunctions.HTGeometry.Distinctions.Physics.Scalar
