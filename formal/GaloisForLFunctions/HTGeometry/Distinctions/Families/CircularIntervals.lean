import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Set.Card

/-!
# Moving a mark through a binary circular word

A marked no is paired with the first subsequent yes. Change precisely
the positions strictly between them to yes. The inverse changes yes to
no and traverses the opposite order. A constant word changes to its
opposite and keeps its mark. All positions outside the circle stay fixed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} {K S T U : Set I} {σ : Equiv.Perm I} {x y z : I}
  {C : Set (Set I)}

/-- The successor sends the open arc with its left endpoint
onto the same arc with its right endpoint. -/
structure Arc (K : Set I) (σ : Equiv.Perm I) (x : I) (S : Set I) (y : I) (T : Set I) : Prop where
  start : x ∈ K
  stop : y ∈ K
  blank : x ∉ T
  marked : y ∈ S
  grows : S ⊆ T
  inside : T \ S ⊆ K
  step : ∀ i, σ i ∈ insert y (T \ S) ↔ i ∈ insert x (T \ S)

/-- Reverse a nonconstant passage by complementing every answer. -/
theorem Arc.reverse (a : Arc K σ x S y T) : Arc K σ⁻¹ y Tᶜ x Sᶜ := by
  have d : Sᶜ \ Tᶜ = T \ S := by
    ext i
    simp only [Set.mem_sdiff,Set.mem_compl_iff,not_not,and_comm]
  refine ⟨a.stop,a.start,fun n => n a.marked,a.blank,Set.compl_subset_compl.mpr a.grows,
    by rw [d]; exact a.inside,fun i => ?_⟩
  rw [d,Equiv.Perm.inv_def,← a.step,σ.apply_symm_apply]

theorem Arc.next (a : Arc K σ x S y T) : σ x ∈ T := by
  rcases (a.step x).mpr (Or.inl rfl) with h|h
  · exact (show σ x = y from h).symm ▸ a.grows a.marked
  exact h.1

/-- A passage includes both the open arc and the exceptional constant case. -/
def Passage (K : Set I) (σ : Equiv.Perm I) (x : I) (S : Set I) (y : I) (T : Set I) :=
  Arc K σ x S y T ∨ (x ∈ K ∧ x = y ∧ S ⊆ T ∧ T \ S = K)

theorem Passage.reverse (a : Passage K σ x S y T) : Passage K σ⁻¹ y Tᶜ x Sᶜ := by
  rcases a with a|⟨p,rfl,l,e⟩
  · exact Or.inl a.reverse
  refine Or.inr ⟨p,rfl,Set.compl_subset_compl.mpr l,?_⟩
  rw [← e]
  ext i
  simp only [Set.mem_sdiff,Set.mem_compl_iff,not_not,and_comm]

theorem Passage.ends (a : Passage K σ x S y T) : x ∈ K ∧ x ∉ S ∧ y ∈ K ∧ y ∈ T := by
  rcases a with a|⟨p,rfl,_,e⟩
  · exact ⟨a.start,fun m => a.blank (a.grows m),a.stop,a.grows a.marked⟩
  have q : x ∈ T \ S := e.symm ▸ p
  exact ⟨p,q.2,p,q.1⟩

theorem Passage.exterior (a : Passage K σ x S y T) : T \ K = S \ K := by
  have b : S ⊆ T ∧ T \ S ⊆ K := by
    rcases a with a|⟨_,_,l,e⟩
    · exact ⟨a.grows,a.inside⟩
    exact ⟨l,e.le⟩
  exact Set.ext fun _ => ⟨fun h => ⟨by_contra fun m => h.2 (b.2 ⟨h.1,m⟩),h.2⟩,
    fun h => ⟨b.1 h.1,h.2⟩⟩

variable [Finite I]

private theorem reaches (h : σ.IsCycleOn K) (a : x ∈ K) (b : y ∈ K) :
    ∃ n : ℕ, σ^[n] x = y := by
  let s := Set.toFinite K
  have k : σ.IsCycleOn (s.toFinset : Set I) := by rw [s.coe_toFinset]; exact h
  obtain ⟨n,_,e⟩ := k.exists_pow_eq (s.mem_toFinset.mpr a) (s.mem_toFinset.mpr b)
  exact ⟨n,by rw [← Equiv.Perm.coe_pow]; exact e⟩

/-- Any excess of one open arc over another with the same end would
be forward invariant and would have to include the marked endpoint. -/
private theorem Arc.subset (a : Arc K σ x S y T) (b : Arc K σ z U y T)
    (h : σ.IsCycleOn K) : U ⊆ S := by
  intro i u
  by_contra n
  let D := (T \ S) ∩ U
  have step : ∀ j ∈ D, σ j ∈ D := by
    rintro j ⟨p,q⟩
    have v : σ j ∉ insert y (T \ U) := by
      rw [b.step]
      exact fun r => r.elim (fun e => b.blank (e ▸ p.1)) (fun m => m.2 q)
    have w : σ j ∈ T \ S := ((a.step j).mpr (Or.inr p)).resolve_left
      (fun e => v (Or.inl e))
    exact ⟨w,by_contra fun r => v (Or.inr ⟨w.1,r⟩)⟩
  have p : i ∈ T \ S := ⟨b.grows u,n⟩
  obtain ⟨k,e⟩ := reaches h (a.inside p) a.stop
  have all (m : ℕ) : σ^[m] i ∈ D := by
    induction m with
    | zero => exact ⟨p,u⟩
    | succ m ih => rw [Function.iterate_succ_apply']; exact step _ ih
  exact (show y ∈ D by rw [← e]; exact all k).1.2 a.marked

theorem Arc.unique (a : Arc K σ x S y T) (b : Arc K σ z U y T) (h : σ.IsCycleOn K) :
    x = z ∧ S = U := by
  have e := Set.Subset.antisymm (b.subset a h) (a.subset b h)
  subst U
  have q := (b.step x).mp ((a.step x).mpr (Or.inl rfl))
  exact ⟨q.resolve_right (fun m => a.blank m.1),rfl⟩

theorem Passage.unique (a : Passage K σ x S y T) (b : Passage K σ z U y T)
    (h : σ.IsCycleOn K) : x = z ∧ S = U := by
  rcases a with a|⟨p,rfl,l,e⟩ <;> rcases b with b|⟨q,rfl,m,d⟩
  · exact a.unique b h
  · exact (a.blank (show x ∈ T \ U by rw [d]; exact a.start).1).elim
  · exact (b.blank (show z ∈ T \ S by rw [e]; exact b.start).1).elim
  refine ⟨rfl,Set.ext fun i => ⟨fun s => ?_,fun u => ?_⟩⟩
  · exact by_contra fun n => (show i ∈ T \ S by rw [e,← d]; exact ⟨l s,n⟩).2 s
  exact by_contra fun n => (show i ∈ T \ U by rw [d,← e]; exact ⟨m u,n⟩).2 u

theorem Passage.determined (a : Passage K σ x S y T) (b : Passage K σ x S z U)
    (h : σ.IsCycleOn K) : y = z ∧ T = U := by
  obtain ⟨p,q⟩ := a.reverse.unique b.reverse h.inv
  exact ⟨p,compl_injective q⟩

/-- The permitted elementary changes are 001 to 011 and filling a blank circle. -/
def Growth (C : Set (Set I)) (K : Set I) (σ : Equiv.Perm I) :=
  ∀ S ∈ C, (Disjoint K S → S ∪ K ∈ C) ∧
    ∀ x ∈ K, x ∉ S → σ x ∉ S → σ (σ x) ∈ S → insert (σ x) S ∈ C

omit [Finite I] in
private theorem growArc (h : σ.IsCycleOn K) (g : Growth C K σ) (s : S ∈ C)
    (p : x ∈ K) (n : x ∉ S) {k : ℕ} (t : σ^[k] x ∈ S) :
    ∃ y T, T ∈ C ∧ Arc K σ x S y T := by
  induction k generalizing x with
  | zero => exact (n t).elim
  | succ k ih =>
    have q := h.apply_mem_iff.mpr p
    by_cases v : σ x ∈ S
    · refine ⟨_,_,s,p,q,n,v,Set.Subset.rfl,?_,fun i => ?_⟩
      · rw [Set.sdiff_self]; exact Set.empty_subset _
      simp only [Set.sdiff_self,Set.mem_insert_iff,Set.notMem_empty,or_false,σ.apply_eq_iff_eq]
    rw [Function.iterate_succ_apply] at t
    obtain ⟨y,U,u,a⟩ := ih q v t
    have w : x ∉ U := fun l => a.blank (by
      rcases (a.step x).mpr (Or.inr ⟨l,n⟩) with e|e
      · exact a.grows ((show σ x = y from e).symm ▸ a.marked)
      exact e.1)
    have d : x ≠ σ x := fun e => a.blank (by rw [e]; exact a.next)
    refine ⟨_,_,(g _ u).2 x p w a.blank a.next,p,a.stop,?_,a.marked,
      a.grows.trans (Set.subset_insert _ _),?_,fun i => ?_⟩
    · exact fun m => m.elim d w
    · rw [Set.insert_sdiff_of_notMem _ v]
      exact Set.insert_subset_iff.mpr ⟨q,a.inside⟩
    rw [Set.insert_sdiff_of_notMem _ v,Set.insert_comm y,Set.mem_insert_iff,
      a.step,σ.apply_eq_iff_eq,Set.mem_insert_iff (x := i) (a := x)]

theorem Growth.exists_passage (g : Growth C K σ) (h : σ.IsCycleOn K) (s : S ∈ C)
    (p : x ∈ K) (n : x ∉ S) : ∃ y T, T ∈ C ∧ Passage K σ x S y T := by
  by_cases v : Disjoint K S
  · refine ⟨x,_,(g _ s).1 v,Or.inr ⟨p,rfl,Set.subset_union_left,?_⟩⟩
    exact Set.ext fun i => ⟨fun m => m.1.resolve_left m.2,
      fun m => ⟨Or.inr m,Set.disjoint_left.mp v m⟩⟩
  obtain ⟨y,q,r⟩ := Set.not_disjoint_iff.mp v
  obtain ⟨k,e⟩ := reaches h p q
  obtain ⟨z,T,t,a⟩ := growArc h g s p n (k := k) (by rw [e]; exact r)
  exact ⟨_,_,t,Or.inl a⟩

theorem Passage.exists_end (h : σ.IsCycleOn K) (p : x ∈ K) (n : x ∉ S) :
    ∃ y T, Passage K σ x S y T := by
  have g : Growth Set.univ K σ := fun _ _ => ⟨fun _ => trivial,fun _ _ _ _ _ => trivial⟩
  obtain ⟨y,T,_,a⟩ := g.exists_passage h (Set.mem_univ S) p n
  exact ⟨_,_,a⟩

theorem Passage.exists_start (h : σ.IsCycleOn K) (q : y ∈ K) (r : y ∈ T) :
    ∃ x S, Passage K σ x S y T := by
  obtain ⟨x,S,a⟩ := Passage.exists_end h.inv q (show y ∉ Tᶜ from fun n => n r)
  exact ⟨_,_,by simpa only [inv_inv,compl_compl] using a.reverse⟩

omit [Finite I] in
/-- A single elementary insertion is itself a passage. -/
theorem Passage.insert_one (h : σ.IsCycleOn K) (p : x ∈ K) (n : x ∉ S)
    (v : σ x ∉ S) (w : σ (σ x) ∈ S) :
    Passage K σ x S (σ (σ x)) (insert (σ x) S) := by
  have u := h.apply_mem_iff.mpr p
  have e : x ≠ σ x := fun q => v (by rw [q]; exact w)
  refine Or.inl ⟨p,h.apply_mem_iff.mpr u,fun m => m.elim e n,w,Set.subset_insert _ _,
    ?_,fun i => ?_⟩
  · exact fun i m => (m.1.resolve_right m.2).symm ▸ u
  rw [Set.insert_sdiff_of_notMem _ v,Set.sdiff_self]
  simp only [Set.mem_insert_iff,Set.notMem_empty,or_false,σ.apply_eq_iff_eq]
  exact or_comm

/-- Global preservation of the pairing is detected by the two local rules. -/
theorem growth_iff (h : σ.IsCycleOn K) (p : K.Nonempty) :
    Growth C K σ ↔ ∀ x S y T, Passage K σ x S y T → S ∈ C → T ∈ C := by
  constructor
  · intro g x S y T a s
    obtain ⟨_,_,u,b⟩ := g.exists_passage h s a.ends.1 a.ends.2.1
    exact (b.determined a h).2 ▸ u
  intro f S s
  refine ⟨fun d => ?_,fun x q n v w => f _ _ _ _ (Passage.insert_one h q n v w) s⟩
  obtain ⟨x,q⟩ := p
  exact f x S x _ (Or.inr ⟨q,rfl,Set.subset_union_left,Set.ext fun _ =>
    ⟨fun m => m.1.resolve_left m.2,fun m => ⟨Or.inr m,Set.disjoint_left.mp d m⟩⟩⟩) s

#print axioms Arc.next
#print axioms Arc.reverse
#print axioms Arc.unique
#print axioms Passage.reverse
#print axioms Passage.ends
#print axioms Passage.exterior
#print axioms Passage.unique
#print axioms Passage.determined
#print axioms Growth.exists_passage
#print axioms Passage.exists_end
#print axioms Passage.exists_start
#print axioms Passage.insert_one
#print axioms growth_iff

end GaloisForLFunctions.HTGeometry.Distinctions.Families
