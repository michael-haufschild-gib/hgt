import GaloisForLFunctions.HTGeometry.Distinctions.SimultaneousResets
import GaloisForLFunctions.HTGeometry.Distinctions.FiniteObstructions

/-!
# Passing simultaneous erasures to a limit

If each requested value stabilizes along an ultrafilter, all
erasure and commutation equations pass to the limiting maps.
Finite local sets of potential representatives suffice.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Dynamics

open Records Laws Contrast Observations

namespace Retractions

variable {X : Type*} {H : Set (Setoid X)} {K L J : Setoid X} {f g : X → X} {x y z : X}

variable {S U V : Set (Setoid X)} {F : Setoid X → X → X}

open Filter

variable {D : Type*} {u : Ultrafilter D} {a b : D → X → X}

def Tracks (u : Ultrafilter D) (a : D → X → X) (f : X → X) :=
  ∀ x, ∀ᶠ i in u.toFilter, a i x = f x

theorem eventually_one {T : Set X} (s : T.Finite) (v : D → X)
    (h : ∀ᶠ i in u.toFilter, v i ∈ T) :
    ∃ x ∈ T, ∀ᶠ i in u.toFilter, v i = x := by
  induction T,s using Set.Finite.induction_on with
  | empty => obtain ⟨_,r⟩ := h.exists; exact r.elim
  | @insert x T _ _ ih =>
    by_cases t : ∀ᶠ i in u.toFilter, v i = x
    · exact ⟨_,Or.inl rfl,t⟩
    have n : ∀ᶠ i in u.toFilter, v i ≠ x := Ultrafilter.compl_mem_iff_notMem.mpr
      (show {i | v i = x} ∉ u from t)
    obtain ⟨y,m,g⟩ := ih ((h.and n).mono fun _ k => k.1.resolve_left k.2)
    exact ⟨_,Or.inr m,g⟩

theorem Tracks.lift (t : Tracks u a f) (s : ∀ᶠ i in u.toFilter, Lift H K (a i)) :
    Lift H K f := by
  have k : Setoid.ker f = K := by
    apply Setoid.ext
    intro x y
    obtain ⟨i,⟨l,p⟩,q⟩ := ((s.and (t x)).and (t y)).exists
    rw [← l.2,Setoid.ker_def,Setoid.ker_def,p,q]
  refine ⟨⟨?_,?_,?_⟩,k⟩
  · intro L m x y v
    obtain ⟨i,⟨l,p⟩,q⟩ := ((s.and (t x)).and (t y)).exists
    rw [← p,← q]
    exact l.1.1 _ m v
  · obtain ⟨i,l⟩ := s.exists
    rw [k,← l.2]
    exact l.1.2.1
  intro x
  obtain ⟨i,⟨l,p⟩,q⟩ := ((s.and (t x)).and (t (f x))).exists
  rw [← q,← p,l.1.2.2]

theorem Tracks.commute (t : Tracks u a f) (r : Tracks u b g)
    (s : ∀ᶠ i in u.toFilter, Commute (a i) (b i)) : Commute f g := by
  intro x
  obtain ⟨i,⟨⟨l,p⟩,q⟩,h,k⟩ :=
    (((s.and (t x)).and (r x)).and ((t (g x)).and (r (f x)))).exists
  rw [← h,← k,← p,← q,l]

#print axioms eventually_one
#print axioms Tracks.lift
#print axioms Tracks.commute

end Retractions

end Dynamics

end GaloisForLFunctions.HTGeometry.Distinctions
