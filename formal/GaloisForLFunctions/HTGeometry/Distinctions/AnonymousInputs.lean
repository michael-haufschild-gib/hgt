import GaloisForLFunctions.HTGeometry.Distinctions.FiniteLaws

/-!
# Permuting all input observations

No ordering or independent realization of the inputs is required.
If any proper nonempty disagreement can be ignored, exchanging an
accepted and a rejected index forces cancellation of every two
distinct singleton differences.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Laws

open Records
universe u

variable {I X : Type u} {K : Set (Set I)} {S : Set I}

def Invariant (K : Set (Set I)) : Prop :=
  ∀ (e : Equiv.Perm I) (S : Set I), e ⁻¹' S ∈ K ↔ S ∈ K

def reindex (e : Equiv.Perm I) (a : Family (Set.univ : Set I) X) :
    Family (Set.univ : Set I) X :=
  ⟨a.val ∘ e,fun i _ => a.property (e i) (Set.mem_univ _)⟩

def Anonymous (F : Operation (Set.univ : Set I)) : Prop :=
  ∀ (X : Type u) (a : Family Set.univ X) (e : Equiv.Perm I), F X (reindex e a) = F X a

theorem diff_reindex (e : Equiv.Perm I) (a : Family Set.univ X) (x y : X) :
    diff (reindex e a) x y = e ⁻¹' diff a x y := rfl

theorem anonymous_iff {F : Operation (Set.univ : Set I)} (h : Natural F) :
    Anonymous F ↔ Invariant (kernel F) := by
  constructor
  · intro w e S
    let a := test (Set.univ : Set I) S
    have g := h.formula (reindex e a) ⟨false⟩ ⟨true⟩
    rw [w,diff_reindex,diff_test,h.formula,diff_test] at g
    exact g.symm
  intro k X a e
  apply Setoid.ext
  intro x y
  rw [h.formula,h.formula,diff_reindex]
  exact k e _

theorem Invariant.image (w : Invariant K) (e : Equiv.Perm I) (S : Set I) :
    e '' S ∈ K ↔ S ∈ K := by rw [e.image_eq_preimage_symm]; exact w e.symm _

theorem Invariant.singleton (w : Invariant K) (a b : I) : {a} ∈ K ↔ {b} ∈ K := by
  have k := w.image (Equiv.swap a b) {a}
  rw [Set.image_singleton,Equiv.swap_apply_left] at k
  exact k.symm

theorem Invariant.focus (w : Invariant K) : kept K = ∅ ∨ kept K = Set.univ := by
  by_cases k : kept K = ∅
  · exact .inl k
  obtain ⟨i,u⟩ := Set.nonempty_iff_ne_empty.mpr k
  exact .inr (Set.eq_univ_of_forall fun j p => u ((w.singleton i j).mpr p))

theorem swapped {x y : I} (a : x ∈ S) (b : y ∉ S) :
    toggle S (Equiv.swap x y ⁻¹' S) = {x,y} := by
  ext p
  rw [mem_toggle,Set.mem_preimage,Set.mem_insert_iff,Set.mem_singleton_iff]
  by_cases u : p = x
  · subst p; rw [Equiv.swap_apply_left]; tauto
  by_cases v : p = y
  · subst p; rw [Equiv.swap_apply_right]; tauto
  rw [Equiv.swap_apply_of_ne_of_ne u v]
  tauto

theorem permute_two {a b x y : I} (n : a ≠ b) (k : x ≠ y) :
    ∃ e : Equiv.Perm I, e a = x ∧ e b = y := by
  let e := Equiv.swap a x
  have u : e a = x := Equiv.swap_apply_left _ _
  have v : x ≠ e b := fun t => n (e.injective (u.trans t))
  refine ⟨e.trans (Equiv.swap (e b) y),?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap _ _ (e a) = _
  rw [u,Equiv.swap_apply_of_ne_of_ne v k]

def Interior (K : Set (Set I)) : Prop := ∃ S ∈ K, S ≠ ∅ ∧ S ≠ Set.univ

theorem pairs (l : Linear K) (w : Invariant K) (h : Interior K)
    {x y : I} (n : x ≠ y) : {x,y} ∈ K := by
  obtain ⟨S,i,m,p⟩ := h
  obtain ⟨a,u⟩ := Set.nonempty_iff_ne_empty.mpr m
  obtain ⟨b,v⟩ := Set.nonempty_compl.mpr p
  have z := l.2 i ((w (Equiv.swap a b) S).mpr i)
  rw [swapped u v] at z
  obtain ⟨e,f,g⟩ := permute_two (show a ≠ b from fun j => v (j ▸ u)) n
  have k := (w.image e _).mpr z
  rwa [Set.image_pair,f,g] at k

theorem two_singletons (l : Linear K) (w : Invariant K) (h : Interior K)
    (x y : I) : toggle {x} {y} ∈ K := by
  by_cases n : x = y
  · rw [n,toggle_same]; exact l.1
  rw [← insert_toggle (show x ∉ ({y} : Set I) from n)]
  exact pairs l w h n

theorem no_interior (l : Linear K) (ho : ¬Interior K) :
    K = {∅} ∨ K = {∅,Set.univ} := by
  have q (S : Set I) (i : S ∈ K) : S = ∅ ∨ S = Set.univ :=
    or_iff_not_imp_left.mpr fun h => by_contra fun k => ho ⟨_,i,h,k⟩
  by_cases t : Set.univ ∈ K
  · right
    ext S
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    exact ⟨q S,by rintro (rfl|rfl); exact l.1; exact t⟩
  left
  ext S
  rw [Set.mem_singleton_iff]
  exact ⟨fun i => (q S i).resolve_right fun r => t (r ▸ i),by rintro rfl; exact l.1⟩

#print axioms anonymous_iff
#print axioms Invariant.focus
#print axioms pairs
#print axioms two_singletons
#print axioms no_interior

end Laws

end GaloisForLFunctions.HTGeometry.Distinctions
