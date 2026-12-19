import GaloisForLFunctions.HTGeometry.Distinctions.Families.Peeling

/-!
# Two obstructions on a single circle

A proper surviving set of columns comes with one failed insertion at
each column. Any removed column can start a path carrying two failures.
Otherwise the surviving columns would form a symmetric graph where
each vertex has degree one and two different vertices share a neighbour.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions.Families

variable {I : Type*} [Finite I] {K R : Set I} {C : Set (Set I)}
  {a b c d e f z : I} {σ : Equiv.Perm I}

/-- A simple path extends to a circle by appending all unused members. -/
private theorem extend_path (l : List I) (n : l.Nodup) (p : ∀ x ∈ l, x ∈ K) :
    ∃ σ : Equiv.Perm I, σ.IsCycleOn K ∧
      ∀ j : ℕ, ∀ h : j + 1 < l.length, σ (l[j]'(by omega)) = l[j+1] := by
  let s := Set.toFinite (K \ {x | x ∈ l})
  let r := s.toFinset.toList
  have m (x : I) : x ∈ r ↔ x ∈ K ∧ x ∉ l :=
    Finset.mem_toList.trans s.mem_toFinset
  have u : (l ++ r).Nodup := List.nodup_append'.mpr
    ⟨n,Finset.nodup_toList _,List.disjoint_left.mpr fun x v w => ((m x).mp w).2 v⟩
  have h : {x | x ∈ l ++ r} = K := by
    refine Set.ext fun x => ?_
    rw [Set.mem_setOf,List.mem_append,m]
    exact ⟨fun w => w.elim (p x) (fun q => q.1),fun q =>
      or_iff_not_imp_left.mpr fun v => ⟨q,v⟩⟩
  refine ⟨_,h ▸ u.isCycleOn_formPerm,fun j t => ?_⟩
  have w : j + 1 < (l ++ r).length := by rw [List.length_append]; omega
  have k := List.formPerm_apply_getElem _ u j (by omega)
  simp only [Nat.mod_eq_of_lt w] at k
  rw [List.getElem_append_left (show j < l.length by omega),List.getElem_append_left t] at k
  exact k

omit [Finite I] in
private theorem occurs (h : σ.IsCycleOn K) (p : a ∈ K) (v : σ a = b) (w : σ b = c)
    (o : Obstructs C a b c) :
    ∃ t ∈ blocked C K, σ ∈ around t ∧ (t 0).val = a := by
  have q : b ∈ K := v ▸ h.apply_mem_iff.mpr p
  have r : c ∈ K := w ▸ h.apply_mem_iff.mpr q
  have ac : a ≠ c := fun e => o.choose_spec.2.1 (Or.inl e.symm)
  have bc : b ≠ c := fun e => o.choose_spec.2.1 (Or.inr (Or.inl e.symm))
  have ab : a ≠ b := fun e => bc (v.symm.trans ((congrArg σ e).trans w))
  let t := triple (K := K) ⟨a,p⟩ ⟨b,q⟩ ⟨c,r⟩ (fun e => ab (congrArg Subtype.val e))
    (fun e => ac (congrArg Subtype.val e)) (fun e => bc (congrArg Subtype.val e))
  exact ⟨t,o,⟨h,v,w⟩,rfl⟩

/-- Two blocked triples on one circle, one starting at z. -/
def Overlap (C : Set (Set I)) (K : Set I) (z : I) :=
  ∃ σ, ∃ s ∈ blocked C K, ∃ t ∈ blocked C K,
    σ ∈ around s ∧ σ ∈ around t ∧ (s 0).val = z ∧ s ≠ t

omit [Finite I] in
private theorem overlap_of_path (h : σ.IsCycleOn K) (p : a ∈ K) (q : d ∈ K) (n : a ≠ d)
    (v : σ a = b) (w : σ b = c) (r : σ d = e) (s : σ e = f)
    (o : Obstructs C a b c) (t : Obstructs C d e f) : Overlap C K a := by
  obtain ⟨i,u,x,l⟩ := occurs h p v w o
  obtain ⟨j,k,y,m⟩ := occurs h q r s t
  exact ⟨σ,i,u,j,k,x,y,l,fun g => n (l.symm.trans ((congrArg
    (fun e : Triple K => (e 0).val) g).trans m))⟩

/-- If no circle carries two failures, adjacency of refusal witnesses
is symmetric. The four positions z,j,i,y certify any violation. -/
private theorem forced_symmetry (u : UnionClosed C) (l : R ⊆ K) (p : z ∈ K) (v : z ∉ R)
    {W : I → Set I} (r : ∀ i ∈ R, Refuses C K R i (W i)) (n : ¬ Overlap C K z)
    {i j : I} (a : i ∈ R) (b : j ∈ R) (q : i ∈ W j) : j ∈ W i := by
  by_contra w
  obtain ⟨y,m,t⟩ := (r _ a).active
  have ij : j ≠ i := fun h => (r _ b).missing (l b) (h.symm ▸ q)
  have jy : j ≠ y := fun h => w (h.symm ▸ t)
  have iy : i ≠ y := fun h => (r _ a).missing (l a) (h.symm ▸ t)
  have neq (j) (g : j ∈ R) : z ≠ j := fun h => v (h.symm ▸ g)
  have d : [z,j,i,y].Nodup := by simp [neq j b,neq i a,neq y m,ij,jy,iy]
  have k : ∀ x ∈ [z,j,i,y], x ∈ K := by
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact p
    · exact l b
    · exact l a
    exact l m
  obtain ⟨σ,h,g⟩ := extend_path _ d k
  have o := (obstructs_iff u).mpr
    ⟨_,(r _ b).1.1,(r _ b).outside p v,(r _ b).missing (l b),q,(r _ b).2⟩
  have f := (obstructs_iff u).mpr ⟨_,(r _ a).1.1,w,(r _ a).missing (l a),t,(r _ a).2⟩
  exact n (overlap_of_path h p (l b) (neq j b) (g 0 (by simp)) (g 1 (by simp))
    (g 1 (by simp)) (g 2 (by simp)) o f)

/-- For nonadjacent x and y, neighbours j and k must coincide.
Otherwise the five positions z,j,x,y,k give two blocked triples. -/
private theorem shared_neighbour (u : UnionClosed C) (l : R ⊆ K) (p : z ∈ K) (v : z ∉ R)
    {W : I → Set I} (r : ∀ i ∈ R, Refuses C K R i (W i)) (n : ¬ Overlap C K z)
    {x y j k : I} (a : x ∈ R) (b : y ∈ R) (c : j ∈ R) (d : k ∈ R)
    (xy : x ≠ y) (absent : x ∉ W y) (q : j ∈ W x) (t : k ∈ W y) : j = k := by
  by_contra jk
  have adj := forced_symmetry u l p v r n c a q
  have jx : j ≠ x := fun h => (r _ a).missing (l a) (h ▸ q)
  have jy : j ≠ y := fun h => absent (h ▸ adj)
  have xk : x ≠ k := fun h => absent (h.symm ▸ t)
  have yk : y ≠ k := fun h => (r _ b).missing (l b) (h.symm ▸ t)
  have neq (j) (g : j ∈ R) : z ≠ j := fun h => v (h.symm ▸ g)
  have path : [z,j,x,y,k].Nodup := by
    simp [neq j c,neq x a,neq y b,neq k d,jx,jy,jk,xy,xk,yk]
  have all : ∀ i ∈ [z,j,x,y,k], i ∈ K := by
    intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact p
    · exact l c
    · exact l a
    · exact l b
    exact l d
  obtain ⟨σ,h,g⟩ := extend_path _ path all
  have o := (obstructs_iff u).mpr
    ⟨_,(r _ c).1.1,(r _ c).outside p v,(r _ c).missing (l c),adj,(r _ c).2⟩
  have f := (obstructs_iff u).mpr ⟨_,(r _ b).1.1,absent,(r _ b).missing (l b),t,(r _ b).2⟩
  exact n (overlap_of_path h p (l a) (neq x a) (g 0 (by simp)) (g 1 (by simp))
    (g 2 (by simp)) (g 3 (by simp)) o f)

/-- Every position outside a surviving proper set starts a blocked triple
on some circle already obstructed at a second position. -/
theorem overlap_outside (u : UnionClosed C) (l : R ⊆ K) (m : R.Nonempty)
    (p : z ∈ K) (v : z ∉ R)
    (h : ∀ i ∈ R, ∃ S, Refuses C K R i S) : Overlap C K z := by
  choose! W r using h
  by_contra n
  have adj := fun {i j : I} => forced_symmetry u l p v r n (i := i) (j := j)
  have one {x j k : I} (a : x ∈ R) (b : j ∈ R) (c : k ∈ R)
      (q : j ∈ W x) (t : k ∈ W x) : j = k := by
    obtain ⟨y,d,e,f⟩ := (r _ a).inactive
    obtain ⟨i,b',w⟩ := (r _ d).active
    exact (shared_neighbour u l p v r n d a b' b e f w q).symm.trans
      (shared_neighbour u l p v r n d a b' c e f w t)
  obtain ⟨y,b⟩ := m
  obtain ⟨x,a,e,f⟩ := (r _ b).inactive
  obtain ⟨j,c,q⟩ := (r _ a).active
  obtain ⟨k,d,t⟩ := (r _ b).active
  have w := shared_neighbour u l p v r n a b c d e f q t
  subst k
  exact e (one c a b (adj c a q) (adj c b t))

#print axioms overlap_outside

end GaloisForLFunctions.HTGeometry.Distinctions.Families
