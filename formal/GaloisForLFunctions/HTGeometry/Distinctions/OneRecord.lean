import GaloisForLFunctions.HTGeometry.Distinctions.OccupiedSets

/-!
# A single common record in every nonzero family

A necessary condition for universal gluing is that each nonempty
pattern of occupied answers permits even one common record.
Removing a smallest amount along that record produces a strictly
smaller occupied set, so the condition is also sufficient.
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

variable {z : Set I → Set I → R} {E F : Set (Set I × Set I)}

def footprint (H : Set (Set I)) (z : Set I → Set I → R) :=
  {p : Set I × Set I | p.1 ∈ H ∧ z p.1 p.2 ≠ 0}

def CommonPoint (C H : Set (Set I)) (E : Set (Set I × Set I)) :=
  ∃ S ∈ C, ∀ A ∈ H, ∃ T, (A,T) ∈ E ∧ T ∈ block entry A S

omit [Fintype I] in
theorem CommonPoint.mono (e : CommonPoint C H E) (l : E ⊆ F) : CommonPoint C H F := by
  obtain ⟨S,s,p⟩ := e
  refine ⟨S,s,fun A a => ?_⟩
  obtain ⟨T,t,k⟩ := p A a
  exact ⟨T,l t,k⟩

theorem Joint.point (j : Joint C H z w) (p : Positive w) (q : ∀ A ∈ H, Positive (z A))
    (u : (footprint H z).Nonempty) : CommonPoint C H (footprint H z) := by
  obtain ⟨⟨A,T⟩,a,b⟩ := u
  obtain ⟨S,s,_⟩ := (q _ a).partner (j.2 _ a).symm b
  refine ⟨S,by_contra fun n => s (j.1 _ n),fun B d => ?_⟩
  obtain ⟨U,t,k⟩ := p.partner (j.2 _ d) s
  exact ⟨U,⟨d,t⟩,k⟩

theorem CommonPoint.reduce (e : CommonPoint C H (footprint H z)) (k : Compatible C H z)
    (p : ∀ A ∈ H, Positive (z A)) (u : (footprint H z).Nonempty) :
    ∃ y : Set I → Set I → R, Compatible C H y ∧ (∀ A ∈ H, Positive (y A)) ∧
      footprint H y ⊂ footprint H z ∧
      ∀ w, Joint C H y w → Positive w → ∃ v, Joint C H z v ∧ Positive v := by
  obtain ⟨S,s,t⟩ := e
  have each (A : Set I) : ∃ T, A ∈ H → z A T ≠ 0 ∧ T ∈ block entry A S := by
    by_cases a : A ∈ H
    · obtain ⟨T,b,c⟩ := t A a
      exact ⟨T,fun _ => ⟨b.2,c⟩⟩
    exact ⟨S,fun b => (a b).elim⟩
  choose f q using each
  have h : H.toFinset.Nonempty := ⟨u.choose.1,Set.mem_toFinset.mpr u.choose_spec.1⟩
  obtain ⟨B,b,m⟩ := H.toFinset.exists_min_image (fun A => z A (f A)) h
  have b' := Set.mem_toFinset.mp b
  let r := z B (f B)
  let y := fun A => z A - pointMass (f A) r
  have points (A) (a : A ∈ H) := point_agree r (q A a).2
  have sy (A) (a : A ∈ H) : Supported C (y A) :=
    (k.1 _ a).sub (point_supported (by_contra fun n => (q _ a).1 (k.1 _ a _ n)) _)
  have ky : Compatible C H y := ⟨sy,fun _ a _ d => (k.2 _ a _ d).sub
    (((points _ a).mono Set.inter_subset_left).symm.trans
      ((points _ d).mono Set.inter_subset_right))⟩
  refine ⟨y,ky,fun _ a => (p _ a).remove (m _ (Set.mem_toFinset.mpr a)),?_,?_⟩
  · constructor
    · rintro ⟨A,T⟩ ⟨a,d⟩
      exact ⟨a,reduced (q A a).1 r d⟩
    intro l
    have j := (l (show (B,f B) ∈ footprint H z from ⟨b',(q B b').1⟩)).2
    apply j
    change z B (f B) - pointMass (f B) r (f B) = 0
    rw [pointMass,if_pos rfl]
    exact sub_self _
  intro w j l
  refine ⟨_,⟨j.1.add (point_supported s r),fun A a => ?_⟩,l.add (point_positive _ (p B b' _))⟩
  simpa only [y,sub_add_cancel] using (j.2 _ a).add (points _ a)

def Meets (C H : Set (Set I)) (R : Type*) [AddCommGroup R] [LinearOrder R] :=
  ∀ z : Set I → Set I → R, Compatible C H z → (∀ A ∈ H, Positive (z A)) →
    (footprint H z).Nonempty → CommonPoint C H (footprint H z)

theorem meets_iff : PositiveGlue C H R ↔ Meets C H R := by
  constructor
  · intro g z k p u
    obtain ⟨w,j,t⟩ := g z k p
    exact j.point t p u
  intro g z k p
  suffices aux : ∀ n : ℕ, ∀ y : Set I → Set I → R, (footprint H y).ncard < n →
      Compatible C H y → (∀ A ∈ H, Positive (y A)) → ∃ w, Joint C H y w ∧ Positive w from
    aux _ z (Nat.lt_succ_self _) k p
  intro n
  induction n with
  | zero => exact fun _ t => (Nat.not_lt_zero _ t).elim
  | succ n ih =>
    intro y m t q
    by_cases u : (footprint H y).Nonempty
    · obtain ⟨x,a,b,r,l⟩ := (g y t q u).reduce t q u
      obtain ⟨w,j,o⟩ := ih _ (lt_of_lt_of_le (Set.ncard_lt_ncard r) (Nat.le_of_lt_succ m)) a b
      exact l w j o
    refine ⟨0,⟨fun _ _ => rfl,fun A h => ?_⟩,fun _ => le_rfl⟩
    have e : y A = 0 := funext fun T => by_contra fun d => u ⟨(A,T),h,d⟩
    rw [e]
    exact Agree.refl _ _

#print axioms CommonPoint.mono
#print axioms Joint.point
#print axioms CommonPoint.reduce
#print axioms meets_iff

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
