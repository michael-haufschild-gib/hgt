import GaloisForLFunctions.HTGeometry.Distinctions.ProductAnswers

/-!
# Every free rate and no others

For any fixed center, all positive stable erasure systems
are parametrized by one arbitrary number in the unit interval
per flexible place. At every remaining place the default is
deterministic. The parameters are read from one output.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

namespace Erasures

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

variable [Fintype I] [CommRing R] {w v μ ν : Set I → R}
  {p q : (Set I → R) → Set I → R} {F : Set I → (Set I → R) → Set I → R}

variable [LinearOrder R] [IsStrictOrderedRing R]

variable {q' : I → R} {o : Set I}

def Permitted (C : Set (Set I)) (o : Set I) (q : I → R) :=
  Rates q ∧ ∀ i ∉ flexible C, q i = if i ∈ o then 1 else 0

omit [IsStrictOrderedRing R] in
theorem Prior.fixed_rate (p : Prior C μ) (a : Center C o)
    (n : i ∉ flexible C) : rate μ i = if i ∈ o then 1 else 0 := by
  have zero (T : Set I) (e : ¬(i ∈ T ↔ i ∈ o)) : mass μ {i} T = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    split
    · next v =>
        exact by_contra fun k => n ((centers a).mp (p.2.2.1 S k) (show i ∈ toggle S o from
          fun h => e ((match_iff.mp v _ rfl).symm.trans h)))
    rfl
  split
  · next h =>
      have t : moment μ {i} = 0 := zero ∅ (fun m => (m.mpr h).elim)
      rw [rate,t,sub_zero]
  next h =>
    have t := zero {i} (fun m => h (m.mp rfl))
    rw [at_one p.2.1,factorAt,if_pos (Set.mem_singleton i)] at t
    exact t

theorem Prior.permitted (p : Prior C μ) (a : Center C o) : Permitted C o (rate μ) :=
  ⟨valid_rates p.1 p.2.1,fun _ n => p.fixed_rate a n⟩

theorem Permitted.prior (p : Permitted C o q') (a : Center C o) : Prior C (coins q') := by
  refine ⟨coins_positive p.1,coin_unit _,fun S t => (centers a).mpr ?_,coins_factor _⟩
  intro i d
  by_contra n
  apply occupied_iff.mp t i
  rw [mem_toggle] at d
  by_cases b : i ∈ o
  · have h : i ∉ S := fun s => d (iff_of_true s b)
    simp [factorAt,h,p.2 _ n,b]
  have h : i ∈ S := by_contra fun s => d (iff_of_false s b)
  simp [factorAt,h,p.2 _ n,b]

theorem random_parameters (s : C.Nonempty) (a : Center C o) :
    Random C F ↔ ∃! q : I → R, Permitted C o q ∧ Same C F (mix (coins q)) := by
  constructor
  · intro p
    obtain ⟨μ,⟨r,k⟩,u⟩ := (random_iff s).mp p
    refine ⟨rate μ,⟨r.permitted a,?_⟩,?_⟩
    · rw [← r.2.2.2.unique r.2.1]; exact k
    rintro q ⟨t,d⟩
    exact (coin_rate q).symm.trans (congrArg rate (u _ ⟨t.prior a,d⟩))
  rintro ⟨q,⟨t,k⟩,_⟩
  have r := t.prior a
  exact ⟨r.random.1.transport (fun A w b => (k A w b).symm),fun A =>
    (matrix_iff s).mpr ⟨_,r.noise A,k A⟩⟩

theorem Random.point (p : Random C F) (s : S ∈ C) (T : Set I) :
    F ∅ (pointMass S 1) T = ∏ i, factorAt (rate (F ∅ (pointMass S 1))) T i := by
  have m := (p.prior s).1
  exact (congrFun (m.2.2.2.unique m.2.1) T).trans (coin_value _ T)

#print axioms Prior.fixed_rate
#print axioms Prior.permitted
#print axioms Permitted.prior
#print axioms random_parameters
#print axioms Random.point

end Erasures

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
