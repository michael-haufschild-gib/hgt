import GaloisForLFunctions.HTGeometry.Distinctions.AllLocalOrders

/-!
# The two-answer obstruction on arbitrary closed families

If one interchange fails, opposite rows in that face must
have different witnesses. Its projection is exactly a
diagonal. This yields the obstruction with no finiteness
assumption on the ambient set of questions.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Cubes

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable {U V W o : Set I} {j : I}

variable {E F L M N P Q : Set I}

theorem equal_elsewhere (s : S ∈ face C ({i} ∪ {j})ᶜ o)
    (t : T ∈ face C ({i} ∪ {j})ᶜ o) (k : j ∈ S ↔ j ∈ T) :
    T ∈ block entry ({i} : Set I)ᶜ S := by
  apply match_iff.mpr
  intro l n
  by_cases m : l = j
  · subst l; exact k.symm
  have a : l ∈ ({i} ∪ {j} : Set I)ᶜ := fun h => h.elim n m
  exact (match_iff.mp t.2 _ a).trans (match_iff.mp s.2 _ a).symm

theorem no_common_row (s : S ∈ face C ({i} ∪ {j})ᶜ o)
    (t : T ∈ face C ({i} ∪ {j})ᶜ o) (a : i ∈ toggle T S)
    (n : {i} ∉ fixedOutside (face C ({i} ∪ {j})ᶜ o)) :
    j ∈ toggle T S := by
  intro k
  have r := equal_elsewhere s t k.symm
  apply n
  refine ⟨S,fun U e => ?_⟩
  by_cases m : i ∈ U ↔ i ∈ S
  · have eq : U = S := Set.ext fun l => by
      by_cases d : l = i
      · subst l; exact m
      exact match_iff.mp e _ d
    exact eq.symm ▸ s
  have eq : U = T := Set.ext fun l => by
    by_cases d : l = i
    · subst l
      rw [mem_toggle] at a
      tauto
    exact (match_iff.mp e _ d).trans (match_iff.mp r _ d).symm
  exact eq.symm ▸ t

theorem row_unique (s : S ∈ face C ({i} ∪ {j})ᶜ o)
    (t : T ∈ face C ({i} ∪ {j})ᶜ o)
    (n : {i} ∉ fixedOutside (face C ({i} ∪ {j})ᶜ o))
    (u : U ∈ face C ({i} ∪ {j})ᶜ o) (a : i ∈ toggle U S) (k : i ∈ T ↔ i ∈ S) :
    S = T := by
  have b : i ∈ toggle U T := fun h => a (h.trans k)
  have v := no_common_row s u a n
  have w := no_common_row t u b n
  rw [mem_toggle] at v w
  have r := equal_elsewhere s t (by tauto)
  ext l
  by_cases d : l = i
  · subst l; exact k.symm
  exact (match_iff.mp r _ d).symm

theorem two_rows (h : {i} ∈ shattered (face C ({i} ∪ {j})ᶜ o))
    (n : {i} ∉ fixedOutside (face C ({i} ∪ {j})ᶜ o)) :
    ∃ S T, i ∈ toggle T S ∧ j ∈ toggle T S ∧ face C ({i} ∪ {j})ᶜ o = {S,T} := by
  obtain ⟨S,s,e⟩ := h ∅
  obtain ⟨T,t,k⟩ := h {i}
  have a : i ∉ S := fun y => (match_iff.mp e i rfl).mp y
  have b : i ∈ T := (match_iff.mp k i rfl).mpr rfl
  have r : i ∈ toggle T S := fun v => a (v.mp b)
  refine ⟨S,T,r,no_common_row s t r n,Set.Subset.antisymm ?_ (Set.pair_subset_iff.mpr ⟨s,t⟩)⟩
  intro V v
  by_cases d : i ∈ V
  · exact .inr (row_unique t v n s (fun f => r f.symm) (iff_of_true d b)).symm
  exact .inl (row_unique s v n t r (iff_of_false d a)).symm

theorem diagonal_local :
    ¬LocalOrders C ↔
      ∃ S T, ∃ i ∈ toggle T S, ∃ j ∈ toggle T S, i ≠ j ∧ Minor C (diagonal i j S T) := by
  constructor
  · intro w
    unfold LocalOrders at w
    push Not at w
    obtain ⟨H,m,i,j,n,k⟩ := w
    have d : Disjoint ({i} : Set I) {j} := Set.disjoint_left.mpr (by rintro _ rfl a; exact n a)
    rw [Ne,order_at d] at k
    push Not at k
    obtain ⟨o,h,q⟩ := k
    obtain ⟨S,T,a,b,t⟩ := two_rows h q
    refine ⟨S,T,i,a,j,b,n,?_⟩
    rw [← project_two,← t]
    exact (m.fix _ _).some _
  rintro ⟨S,T,i,a,j,b,n,m⟩ p
  have eq := p _ m _ _ n
  have d := detects_diagonal a b n
  rw [d.1,d.2] at eq
  exact (show (∅ : Set I) ∈ (∅ : Set (Set I)) from eq.le (Set.mem_univ _)).elim

theorem complete_diagonal (c : completion C = C) :
    ¬Independent C ↔
      ∃ S T, ∃ i ∈ toggle T S, ∃ j ∈ toggle T S, i ≠ j ∧ Minor C (diagonal i j S T) := by
  rw [← closed_orders c,local_complete c,diagonal_local]

#print axioms equal_elsewhere
#print axioms no_common_row
#print axioms row_unique
#print axioms two_rows
#print axioms diagonal_local
#print axioms complete_diagonal

end Cubes

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
