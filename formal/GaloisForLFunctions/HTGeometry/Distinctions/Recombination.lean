import GaloisForLFunctions.HTGeometry.Distinctions.PositivePieces

/-!
# Compatibility of observations from recombination of individual records

Two observations accept every pair of nonnegative populations with
the same overlap exactly when every two individual records matching
on their overlap can be recombined. No division of weights is needed.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

variable [LinearOrder R] [IsOrderedAddMonoid R] {r : R}

def Recombine (C : Set (Set I)) (A B : Set I) :=
  ∀ S ∈ C, ∀ T ∈ C, T ∈ block entry (A ∩ B) S →
    ∃ U ∈ C, U ∈ block entry A S ∧ U ∈ block entry B T

omit [Fintype I] in
theorem matched_patch (k : T ∈ block entry (A ∩ B) S) :
    patch A T S ∈ block entry B T := by
  intro i b
  by_cases a : i ∈ A
  · exact (entry _).trans ((entry _).symm (k i ⟨a,b⟩)) (patch_in A T S i a)
  exact patch_out A T S i a

omit [Fintype I] in
theorem full_recombine (A B : Set I) : Recombine Set.univ A B :=
  fun _ _ _ _ k => ⟨_,Set.mem_univ _,patch_in _ _ _,matched_patch k⟩

theorem Recombine.couple (h : Recombine C A B) (s : Supported C w) (t : Supported C v)
    (p : Positive w) (q : Positive v) (k : Agree w v (A ∩ B)) :
    ∃ u, Supported C u ∧ Positive u ∧ Agree u w A ∧ Agree u v B := by
  suffices aux : ∀ n : ℕ, ∀ w v : Set I → R,
      (occupied w).ncard + (occupied v).ncard < n →
      Supported C w → Supported C v → Positive w → Positive v → Agree w v (A ∩ B) →
      ∃ u, Supported C u ∧ Positive u ∧ Agree u w A ∧ Agree u v B from
    aux _ w v (Nat.lt_succ_self _) s t p q k
  intro n
  induction n with
  | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro x y m sx sy px py e
    by_cases d : ∃ S, x S ≠ 0
    · obtain ⟨S,f⟩ := d
      obtain ⟨T,g,u⟩ := px.partner e f
      have a : S ∈ C := by_contra fun j => f (sx _ j)
      have b : T ∈ C := by_contra fun j => g (sy _ j)
      obtain ⟨U,l,i,j⟩ := h S a T b u
      obtain ⟨r,z,x',y',c⟩ := px.remove_both py f g
      obtain ⟨w',sw,pw,ew,fw⟩ := ih _ _ (lt_of_lt_of_le c (Nat.le_of_lt_succ m))
        (sx.sub (point_supported a r)) (sy.sub (point_supported b r))
        x' y' (e.sub (point_agree r u))
      refine ⟨_,sw.add (point_supported l r),pw.add (point_positive U z),?_,?_⟩
      · simpa only [sub_add_cancel] using ew.add (point_agree r i).symm
      simpa only [sub_add_cancel] using fw.add (point_agree r j).symm
    have f : x = 0 := funext fun S => by_contra fun u => d ⟨S,u⟩
    have g : y = 0 := by
      funext T
      by_contra u
      obtain ⟨S,l,_⟩ := py.partner e.symm u
      exact d ⟨S,l⟩
    exact ⟨_,sx,px,Agree.refl _ _,by rw [f,g]; exact Agree.refl _ _⟩

theorem positive_pair [Nontrivial R] : PositiveGlue C {A,B} R ↔ Recombine C A B := by
  constructor
  · intro g S s T t l
    have e := g.extends_records ⟨A,Or.inl rfl⟩
    have u : patch A T S ∈ block entry A S := patch_in _ _ _
    have v : patch A T S ∈ block entry B T := matched_patch l
    have atEach (D) (d : D ∈ ({A,B} : Set (Set I))) :
        ∃ U ∈ C, U ∈ block entry D (patch A T S) := by
      rcases d with rfl|rfl
      · exact ⟨_,s,fun i a => (entry _).symm (u i a)⟩
      exact ⟨_,t,fun i b => (entry _).symm (v i b)⟩
    obtain ⟨U,h,k⟩ := e _ atEach
    exact ⟨U,h,fun i a => (entry i).trans (u i a) (k A (Or.inl rfl) i a),
      fun i b => (entry i).trans (v i b) (k B (Or.inr rfl) i b)⟩
  intro h z k p
  have a : A ∈ ({A,B} : Set (Set I)) := Or.inl rfl
  have b : B ∈ ({A,B} : Set (Set I)) := Or.inr rfl
  obtain ⟨u,s,t,m,l⟩ := h.couple (k.1 _ a) (k.1 _ b) (p _ a) (p _ b) (k.2 _ a _ b)
  refine ⟨u,⟨s,?_⟩,t⟩
  rintro _ (rfl|rfl)
  · exact m
  exact l

#print axioms matched_patch
#print axioms full_recombine
#print axioms Recombine.couple
#print axioms positive_pair

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
