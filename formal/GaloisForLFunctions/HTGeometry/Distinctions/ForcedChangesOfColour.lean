import GaloisForLFunctions.HTGeometry.Distinctions.WhichSpacesHaveOneBit

/-!
# The forced changes of colour in any one-bit representation

If a closed set has a least strict enlargement, its bit must be the opposite of the bit there. This local condition is sufficient whenever every excluded point can be separated by a maximal closed set omitting it.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Pool

variable {X Y : Type*} {M : Set (Set X)} {x y : X} {S T U V : Set X}
  {F G H : Set X → Set X} {A B : Set (Set X)} {p q : X → X}

variable {c d : Set X → Set X} {N H : Set (Set X)}

/-- The next closed set above S exists and is unique as a least element. -/
def Next (c : Set X → Set X) (S T : Set X) :=
  S ∈ Fixed c ∧ T ∈ Fixed c ∧ S ⊂ T ∧ ∀ U ∈ Fixed c, S ⊂ U → T ⊆ U

def Alternates (c : Set X → Set X) (M : Set (Set X)) :=
  ∀ S T, Next c S T → (S ∈ M ↔ T ∉ M)

theorem Next.unique (s : Next c S T) (t : Next c S U) : T = U :=
  Set.Subset.antisymm (s.2.2.2 _ t.2.1 t.2.2.1) (t.2.2.2 _ s.2.1 s.2.2.1)

theorem Next.add (h : Closure c) (s : Next c S T) (p : x ∈ T) (n : x ∉ S) :
    c (insert x S) = T := by
  refine Set.Subset.antisymm ((h.2.1 (Set.insert_subset_iff.mpr ⟨p,s.2.2.1.1⟩)).trans
    (show c T = T from s.2.1).le) (s.2.2.2 _ (h.2.2 _) ?_)
  exact ⟨(Set.subset_insert _ _).trans (h.1 _),fun t => n (t (h.1 _ (.inl rfl)))⟩

theorem Encodes.alternates (h : Encodes c M) : Alternates c M := by
  intro S T l
  obtain ⟨x,p,n⟩ := Set.not_subset.mp l.2.2.1.2
  obtain ⟨V,b,q⟩ := h.separates S x (by rw [show c S = S from l.1]; exact n)
  have g := h.laws
  have w : c V = S := by
    have t := b.trans (g.1 V)
    by_contra k
    have y := l.2.2.2 _ (g.2.2 V) ⟨t,fun e => k (Set.Subset.antisymm e t)⟩
    have e : c (insert x V) = c V :=
      Set.Subset.antisymm ((g.2.1 (Set.insert_subset_iff.mpr ⟨y p,g.1 _⟩)).trans
        (g.2.2 _).le) (g.2.1 (Set.subset_insert _ _))
    exact q (same_mark (h.exact.mpr e))
  have r : profile M V = profile M S :=
    h.exact.mpr (w.trans (show c S = S from l.1).symm)
  have z : insert x V ∈ M ↔ T ∈ M :=
    (same_mark (insert_context r x)).trans
      ((h.saturated _).symm.trans (by rw [l.add g p n]))
  rw [z,same_mark r] at q
  exact ⟨fun s t => q (iff_of_true t s),fun t =>
    Classical.byContradiction fun s => q (iff_of_false t s)⟩

/-- Every excluded point can be separated by one forced step. -/
def EnoughSteps (c : Set X → Set X) :=
  ∀ S x, x ∉ c S → ∃ A B, S ⊆ A ∧ x ∉ A ∧ x ∈ B ∧ Next c A B

theorem step_at_maximum (h : Closure c) (s : S ∈ Fixed c) (b : x ∉ S)
    (m : ∀ U ∈ Fixed c, S ⊂ U → x ∈ U) :
    Next c S (c (insert x S)) := by
  refine ⟨s,h.2.2 _,⟨(Set.subset_insert _ _).trans (h.1 _),
    fun l => b (l (h.1 _ (.inl rfl)))⟩,fun U t l => ?_⟩
  exact (h.2.1 (Set.insert_subset_iff.mpr ⟨m U t l,l.1⟩)).trans (show c U = U from t).le

theorem finite_steps (h : Closure c) (f : (Fixed c).Finite) : EnoughSteps c := by
  intro S x b
  let Q := {U ∈ Fixed c | S ⊆ U ∧ x ∉ U}
  have l : Q.Finite := f.subset (fun _ t => t.1)
  obtain ⟨A,⟨w,a,n⟩,t⟩ := l.exists_maximal ⟨c S,h.2.2 _,h.1 _,b⟩
  refine ⟨A,_,a,n,h.1 (insert x A) (.inl rfl),step_at_maximum h w n ?_⟩
  intro U m p
  by_contra v
  exact p.2 (t ⟨m,a.trans p.1,v⟩ p.1)

theorem step_test (q : EnoughSteps c) :
    Encodes c M ↔ Closure c ∧ Saturated c M ∧ Alternates c M := by
  refine ⟨fun t => ⟨t.laws,t.saturated,t.alternates⟩,?_⟩
  rintro ⟨h,t,r⟩
  refine encodes_iff.mpr ⟨h,t,?_⟩
  intro S x n
  obtain ⟨A,B,u,b,p,e⟩ := q S x n
  refine ⟨A,u,fun l => ?_⟩
  rw [← t,e.add h p b,r _ _ e] at l
  have k : B ∉ M := fun b => l.mp b b
  exact k (l.mpr k)

theorem finite_step_test (f : (Fixed c).Finite) :
    Encodes c M ↔ Closure c ∧ Saturated c M ∧ Alternates c M := by
  refine ⟨fun t => ⟨t.laws,t.saturated,t.alternates⟩,fun t => ?_⟩
  exact (step_test (finite_steps t.1 f)).mpr t

#print axioms Next.unique
#print axioms Next.add
#print axioms Encodes.alternates
#print axioms step_at_maximum
#print axioms finite_steps
#print axioms step_test
#print axioms finite_step_test

end Pool

end GaloisForLFunctions.HTGeometry.Distinctions
