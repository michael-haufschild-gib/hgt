import GaloisForLFunctions.HTGeometry.Distinctions.PriorityOrder

/-!
# All choices of interactions occur

For a fixed order of first appearances there is one independent
binary choice for each earlier letter at each new letter and one
final choice per letter. To set each choice, append only letters
already in use before introducing the next new one.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Synthesis

universe u

variable {I X Y : Type u} {F : I → X → X} {G : I → Y → Y}
  {f g : X → X} {q : X → Y} {x : X} {v w : List I} {i j : I}
variable {P : Scope I} {T : Rule P}

variable {D : Set I} {b : I → Set I}

theorem enumerate (p : D.Finite) : ∃ w : List I, w.Nodup ∧ letters w = D := by
  induction D,p using Set.Finite.induction_on with
  | empty => exact ⟨[],List.nodup_nil,letters_nil⟩
  | @insert i D n _ h =>
    obtain ⟨w,t,rfl⟩ := h
    exact ⟨i :: w,List.nodup_cons.mpr ⟨n,t⟩,letters_cons i w⟩

theorem adjust (p : D ⊆ letters w) :
    ∃ v, SameOrder v w ∧ parity v = D ∧ ∀ i ∈ letters w, signs v i = signs w i := by
  have s : toggle (parity w) D ⊆ letters w :=
    (toggle_subset _ _).trans (Set.union_subset (parity_below w) p)
  obtain ⟨z,h,e⟩ := enumerate (w.finite_toSet.subset s)
  refine ⟨w ++ z,repeat_order (e.le.trans s),?_,fun _ a => signs_old _ a⟩
  rw [parity_join,parity_once h,e,toggle_twice]

theorem assign_prefixes (t : w.Nodup) (k : ∀ i ∈ letters w, b i ⊆ earlier w i) :
    ∃ v, SameOrder v w ∧ ∀ i ∈ letters w, signs v i = b i := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],⟨rfl,rfl⟩,fun _ a => ((List.mem_nil_iff _).mp a).elim⟩
  | append_singleton w i ih =>
    have l : letters (w ++ [i]) = letters w ∪ {i} := by rw [letters_join,letters_single]
    have r := List.nodup_cons.mp (List.nodup_append_comm.mp t)
    have a : i ∉ letters w := r.1
    have s : letters w ⊆ letters (w ++ [i]) := fun _ q => List.mem_append.mpr (Or.inl q)
    obtain ⟨v,d,c⟩ := ih r.2 (fun j h => by rw [← earlier_old [i] h]; exact k _ (s h))
    have p : b i ⊆ letters v := by
      rw [d.1,← earlier_new a]
      exact k _ (l.ge (Or.inr rfl))
    obtain ⟨u,y,q,f⟩ := adjust p
    have z : SameOrder u w := ⟨y.1.trans d.1,y.2.trans d.2⟩
    refine ⟨u ++ [i],z.append _,fun j g => ?_⟩
    rcases l.le g with m|m
    · exact (signs_old _ (z.1.ge m)).trans ((f _ (d.1.ge m)).trans (c _ m))
    have e : j = i := m
    subst j
    exact (signs_new (fun t => a (z.1.le t))).trans q

theorem prescribe (t : w.Nodup) (k : ∀ i ∈ letters w, b i ⊆ earlier w i)
    (p : D ⊆ letters w) :
    ∃ v, SameOrder v w ∧ parity v = D ∧ ∀ i ∈ letters w, signs v i = b i := by
  obtain ⟨z,r,x⟩ := assign_prefixes t k
  obtain ⟨v,g,e,a⟩ := adjust (p.trans r.1.ge)
  exact ⟨v,⟨g.1.trans r.1,g.2.trans r.2⟩,e,fun _ m => (a _ (r.1.ge m)).trans (x _ m)⟩

/-- Values at unused inputs are determined by the final parity. -/
theorem complete_signs (t : w.Nodup) (k : ∀ i, b i ⊆ earlier w i)
    (p : D ⊆ letters w) (s : ∀ i ∉ letters w, b i = D) :
    ∃ v, SameOrder v w ∧ parity v = D ∧ signs v = b := by
  obtain ⟨v,g,e,r⟩ := prescribe t (fun i _ => k i) p
  refine ⟨v,g,e,funext fun i => ?_⟩
  by_cases m : i ∈ letters w
  · exact r i m
  exact (signs_missing (fun u => m (g.1.le u))).trans (e.trans (s i m).symm)

#print axioms enumerate
#print axioms adjust
#print axioms assign_prefixes
#print axioms prescribe
#print axioms complete_signs

end Synthesis

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
