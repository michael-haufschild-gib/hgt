import GaloisForLFunctions.HTGeometry.Distinctions.InfiniteLaws

/-!
# There is no infinite anonymous parity with small output

A single coding of subsets by disjoint blocks defeats every nontrivial
anonymous law simultaneously. On the space of all yes-or-no profiles
every such law has exactly as many outputs as the full powerset. This
prevents any extension of finite anonymous parity to all profiles with
only two possible answers.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

open Cardinal
variable {I : Type u}

def cube (I : Type u) : Family (Set.univ : Set I) (Set I) := bits Set.univ id

def spread (e : (I × I) ⊕ I ≃ I) (S : Set I) : Set I :=
  {x | ∃ i ∈ S, ∃ j, e (.inl (i,j)) = x}

theorem spread_at (e : (I × I) ⊕ I ≃ I) (S : Set I) (i j : I) :
    e (.inl (i,j)) ∈ spread e S ↔ i ∈ S := by
  refine ⟨?_,fun u => ⟨i,u,j,rfl⟩⟩
  rintro ⟨x,p,y,t⟩
  exact (show x = i from congrArg Prod.fst (Sum.inl.inj (e.injective t))) ▸ p

theorem spread_off (e : (I × I) ⊕ I ≃ I) (S : Set I) (i : I) :
    e (.inr i) ∉ spread e S := by
  rintro ⟨_,_,_,w⟩
  cases e.injective w

theorem large_range {S : Set I} (f : I → I) (h : Function.Injective f) (k : ∀ i, f i ∈ S) :
    #S = #I :=
  le_antisymm (Cardinal.mk_set_le _) (Cardinal.mk_le_of_injective
    (f := fun i => (⟨f i,k i⟩ : S)) fun _ _ e => h (congrArg Subtype.val e))

theorem spread_separates (e : (I × I) ⊕ I ≃ I) {S T : Set I} (k : S ≠ T) :
    #(toggle (spread e S) (spread e T)) = #I ∧
      #↥(toggle (spread e S) (spread e T))ᶜ = #I := by
  obtain ⟨i,g⟩ := not_forall.mp (mt Set.ext k)
  constructor
  · refine large_range (fun j => e (.inl (i,j))) (fun _ _ w =>
      congrArg Prod.snd (Sum.inl.inj (e.injective w))) ?_
    intro j
    rw [mem_toggle,spread_at,spread_at]; exact g
  refine large_range (fun j => e (.inr j)) (fun _ _ w => Sum.inr.inj (e.injective w)) ?_
  intro j v
  exact v (iff_of_false (spread_off e S j) (spread_off e T j))

theorem spread_exists (I : Type u) [Infinite I] : Nonempty ((I × I) ⊕ I ≃ I) := by
  have a := Cardinal.aleph0_le_mk I
  apply Cardinal.eq.mp
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id,
    Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mul_eq_self a,
    Cardinal.add_eq_left a le_rfl]

theorem universal_copy (I : Type u) [Infinite I] :
    ∃ J : Set I → Set I, ∀ F : Operation (Set.univ : Set I),
      Natural F → Anonymous F → Visible F → ∀ S T, (F _ (cube I)) (J S) (J T) ↔ S = T := by
  obtain ⟨e⟩ := spread_exists I
  refine ⟨spread e,fun F h a v S T => ?_⟩
  refine ⟨fun t => by_contra fun n => ?_,by rintro rfl; exact (F _ _).refl _⟩
  obtain ⟨p,q⟩ := spread_separates e n
  have j := (h.formula _ _ _).mp t
  rw [cube,diff_bits] at j
  exact (visible_iff h).mp v (balanced_full h.valid.1 ((anonymous_iff h).mp a) p q j)

theorem full_output [Infinite I] {F : Operation (Set.univ : Set I)}
    (h : Natural F) (a : Anonymous F) (v : Visible F) :
    #(Quotient (F _ (cube I))) = 2 ^ #I := by
  obtain ⟨J,m⟩ := universal_copy I
  let k := Quotient.mk (F _ (cube I)) ∘ J
  have i : Function.Injective k := fun _ _ t => (m F h a v _ _).mp (Quotient.exact t)
  rw [← Cardinal.mk_set]
  exact le_antisymm Cardinal.mk_quotient_le (Cardinal.mk_le_of_injective i)

theorem no_infinite_parity [Infinite I] {F : Operation (Set.univ : Set I)}
    (h : Natural F) (a : Anonymous F) (v : Visible F) : ¬Small F := by
  obtain ⟨J,m⟩ := universal_copy I
  obtain ⟨x,y,n⟩ := (inferInstance : Nontrivial I)
  have b : (∅ : Set I) ≠ {x} := fun k => (Set.singleton_nonempty _).ne_empty k.symm
  have c : ({x} : Set I) ≠ {y} := fun k => n (Set.mem_singleton_iff.mp (show x ∈ ({y} : Set I) by rw [← k]; exact rfl))
  have d : (∅ : Set I) ≠ {y} := fun k => (Set.singleton_nonempty _).ne_empty k.symm
  intro s
  have k := s _ (cube I) (J ∅) (J {x}) (J {y})
  rw [m F h a v,m F h a v,m F h a v] at k
  exact k.elim b (fun z => z.elim c d)

#print axioms spread_separates
#print axioms universal_copy
#print axioms full_output
#print axioms no_infinite_parity

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
