import GaloisForLFunctions.HTGeometry.Distinctions.CommonRefinement

/-!
# Aligning an erasure with earlier choices

Compose on the left with the finitely many earlier resets that
retain at least the requested information. This never changes
the requested kernel. The aligned representative commutes with
every earlier choice whose common refinement is earlier.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

variable {X : Type*} {H : Set (Setoid X)} {K L J : Setoid X} {f g : X → X} {x y z : X}

variable {S U V : Set (Setoid X)} {F : Setoid X → X → X}

theorem Family.align (p : Family H S F) (u : Splits H K) (t : U.Finite)
    (l : U ⊆ S) (d : ∀ L ∈ U, L ≤ K) :
    ∃ f, Lift H K f ∧ ∀ L ∈ U, ∀ x, F L (f x) = f x := by
  induction U,t using Set.Finite.induction_on with
  | empty =>
    obtain ⟨f,h,e⟩ := u
    exact ⟨f,⟨h,e⟩,fun _ a => a.elim⟩
  | @insert L U _ _ ih =>
    obtain ⟨f,r,g⟩ := ih (fun _ a => l (.inr a)) (fun _ a => d _ (.inr a))
    have b := l (Or.inl rfl : L ∈ insert L U)
    have s := p.1 _ b
    have h := s.comp r
    rw [sup_eq_right.mpr (d L (.inl rfl))] at h
    refine ⟨_,h,?_⟩
    rintro J (rfl|m) x
    · exact s.1.2.2 _
    exact (p.2 J (l (.inr m)) L b (f x)).trans (congrArg (F L) (g J m x))

theorem Family.choose_next (p : Family H S F) (s : S.Finite)
    (u : Splits H K) (m : ∀ L ∈ S, K ⊓ L ∈ S) :
    ∃ f, Lift H K f ∧ ∀ L ∈ S, Commute f (F L) := by
  let U := {L ∈ S | L ≤ K}
  have l : U ⊆ S := fun _ h => h.1
  obtain ⟨f,r,a⟩ := p.align u (s.subset l) l (fun _ h => h.2)
  refine ⟨f,r,fun L k => r.overlap (p.1 _ k) (p.1 _ (m L k)) ?_ ?_⟩
  · exact a _ ⟨m L k,inf_le_left⟩
  exact p.nested k (m L k) inf_le_right

theorem Family.extend (p : Family H S F) (s : S.Finite)
    (u : Splits H K) (m : ∀ L ∈ S, K ⊓ L ∈ S) (n : K ∉ S) :
    ∃ G, Family H (insert K S) G ∧ ∀ L ∈ S, G L = F L := by
  obtain ⟨f,r,a⟩ := p.choose_next s u m
  let G := fun L => if L = K then f else F L
  have b : G K = f := if_pos rfl
  have e (L) (k : L ∈ S) : G L = F L := if_neg (fun t : L = K => n (t ▸ k))
  refine ⟨G,⟨?_,?_⟩,e⟩
  · rintro L (t|h)
    · subst L; rw [b]; exact r
    rw [e L h]
    exact p.1 L h
  rintro L (t|h) J (v|k)
  · rw [t,v]; exact fun _ => rfl
  · rw [t,b,e _ k]; exact a _ k
  · rw [v,b,e _ h]; exact (a _ h).rev
  rw [e _ h,e _ k]
  exact p.2 _ h _ k

#print axioms Family.align
#print axioms Family.choose_next
#print axioms Family.extend

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
