import GaloisForLFunctions.HTGeometry.Distinctions.ComplementParity

/-!
# The full list of anonymous laws

On infinitely many first inputs, symmetry permits the ordinary
reading, its antipodal quotient, the silent law, the even finite
differences with an optional choice of parity at the other end,
and the cardinal cutoffs with optional identification of complements.
This classifies all resolutions of the result.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

open Cardinal
variable {I : Type u} {K : Set (Set I)} {S : Set I}

theorem core_side (l : Linear K) (w : Invariant K) (m : Singles K)
    (i : S ∈ K) : S ∈ core K ∨ Sᶜ ∈ core K := by
  have h (T : Set I) (p : #T ≤ #↥Tᶜ) (t : T ∈ K ∨ Tᶜ ∈ K) : T ∈ core K := by
    rcases lt_or_ge #T ℵ₀ with z|z
    · have k := Set.finite_coe_iff.mp (Cardinal.mk_lt_aleph0_iff.mp z)
      exact fun _ u => l.of_finite m (k.subset u)
    exact infinite_side l w z p t
  rcases le_total #S #↥Sᶜ with k|k
  · exact .inl (h S k (.inl i))
  exact .inr (h Sᶜ (by rw [compl_compl]; exact k) (.inr (by rw [compl_compl]; exact i)))

theorem core_forms (l : Linear K) (w : Invariant K) (m : Singles K) :
    K = core K ∨ K = extended (core K) := by
  by_cases j : Set.univ ∈ K
  · exact .inr (Set.ext fun S => ⟨core_side l w m,fun k =>
      k.elim (fun a => core_subset a) (fun a => (l.complement j _).mp (core_subset a))⟩)
  left
  refine Set.Subset.antisymm ?_ core_subset
  intro S i
  refine (core_side l w m i).resolve_right fun a => j ?_
  have t := l.2 i (core_subset a)
  rwa [toggle_compl,toggle_same,Set.compl_empty] at t

def Forms (K : Set (Set I)) : Prop :=
  K = {∅} ∨ K = {∅,Set.univ} ∨ K = Set.univ ∨ K = evenFinite I ∨
    (∃ p : Prop, K = withParity I p) ∨
    ∃ c : Cardinal.{u}, ℵ₀ ≤ c ∧ c ≤ #I ∧ (K = below I c ∨ K = extended (below I c))

theorem core_singles (m : Singles K) (l : Linear K) : Singles (core K) := by
  intro i T s
  exact l.of_finite m ((Set.finite_singleton i).subset s)

theorem full_list [Infinite I] : Linear K ∧ Invariant K ↔ Forms K := by
  constructor
  · rintro ⟨l,w⟩
    by_cases g : Interior K
    · right; right
      by_cases m : Singles K
      · have v := core_forms l w m
        rcases ideal_cutoff.mp ⟨l.ideal,w.core_law⟩ with j|j|⟨c,h,a,t⟩
        · obtain ⟨i⟩ := (inferInstance : Nonempty I)
          have b := core_singles m l i
          rw [j,Set.mem_singleton_iff] at b
          exact ((Set.nonempty_iff_ne_empty.mp (Set.singleton_nonempty i)) b).elim
        · left
          exact Set.eq_univ_of_forall fun _ => core_subset (by rw [j]; exact Set.mem_univ _)
        right; right; right
        exact ⟨_,h,a,by rw [← t]; exact v⟩
      exact Or.inr ((parity_extensions l w m g).imp_right Or.inl)
    exact (no_interior l g).imp_right Or.inl
  rintro (rfl|rfl|rfl|rfl|⟨p,rfl⟩|⟨c,h,_,v⟩)
  · exact zero_law _
  · exact antipode_law _
  · exact total_law _
  · exact ⟨evenLinear _,evenInvariant _⟩
  · exact ⟨withParity_linear _ _,withParity_invariant _ _⟩
  have a := below_ideal I h
  have b := (ideal_iff.mp a.1).1
  rcases v with rfl|rfl
  · exact ⟨b,a.2⟩
  exact ⟨extended_linear b,extended_invariant a.2⟩

/-- The classification is an equivalence of the actual families of laws. -/
def anonymousLaws (I : Type u) [Infinite I] :
    {F : Operation (Set.univ : Set I) // Natural F ∧ Anonymous F} ≃
      {K : Set (Set I) // Forms K} where
  toFun F := ⟨kernel F.val,full_list.mp ⟨(Natural.valid F.property.1).1,
    (anonymous_iff F.property.1).mp F.property.2⟩⟩
  invFun K := by
    have p := full_list.mpr K.property
    let k := linear_iff.mpr p.1
    exact ⟨k.law,k.natural,(anonymous_iff k.natural).mpr (by rw [k.exact_kernel]; exact p.2)⟩
  left_inv F := Subtype.ext (Natural.ext (Natural.valid F.property.1).natural F.property.1
    (Natural.valid F.property.1).exact_kernel)
  right_inv K := Subtype.ext (linear_iff.mpr (full_list.mpr K.property).1).exact_kernel

/-- An ignored difference with two sides the size of the whole set
forces complete loss of information. -/
theorem balanced_full [Infinite I] (l : Linear K) (w : Invariant K)
    (a : #S = #I) (b : #↥Sᶜ = #I) (i : S ∈ K) : K = Set.univ := by
  have g := Cardinal.aleph0_le_mk I
  have j := infinite_side l w (g.trans_eq a.symm) (a.trans b.symm).le (.inl i)
  have k := infinite_side (S := Sᶜ) l w (g.trans_eq b.symm)
    (by rw [compl_compl]; exact (b.trans a.symm).le) (.inr (by rw [compl_compl]; exact i))
  have t := l.ideal.2.2 j k
  rw [Set.union_compl_self] at t
  exact Set.eq_univ_of_forall fun _ => t _ (Set.subset_univ _)

#print axioms core_side
#print axioms core_forms
#print axioms full_list
#print axioms anonymousLaws
#print axioms balanced_full

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
