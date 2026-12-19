import GaloisForLFunctions.HTGeometry.Distinctions.CommonDetector

/-!
# A single sign change turns all erasure kernels into constant functions

Multiplying each record by its parity sign simultaneously untwists
every set of necessary readings. The corrected weights depend
only on the complementary readings. A nonzero value needs an
entire cube with that exterior. This remains valid with torsion.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Contrast

open Records Laws

namespace Margins

open Observations

variable {I R : Type*} {C H : Set (Set I)} {A B S T D : Set I} {i : I}

def sign [Neg R] (S : Set I) (r : R) := if Even S.ncard then r else -r

variable [Fintype I] [AddCommGroup R] {w v : Set I → R}

omit [Fintype I] in
theorem twice (S : Set I) (r : R) : sign S (sign S r) = r := by
  unfold sign; split
  · rfl
  exact neg_neg _

omit [Fintype I] in
theorem sign_zero (S : Set I) : sign S (0 : R) = 0 := by
  simp [sign]

omit [Fintype I] in
theorem sign_ne (S : Set I) {r : R} (n : r ≠ 0) : sign S r ≠ 0 :=
  fun k => n ((twice S r).symm.trans ((congrArg (sign S) k).trans (sign_zero S)))

omit [Fintype I] in
theorem sign_add (S : Set I) (r s : R) : sign S (r+s) = sign S r + sign S s := by
  unfold sign; split
  · rfl
  exact neg_add _ _

theorem single_sign (S : Set I) (i : I) (r : R) :
    sign (toggle {i} S) r = -sign S r := by
  have v : Even (toggle {i} S).ncard ↔ ¬Even S.ncard := completion_iff.mp (even_completes _) i S
  by_cases k : Even S.ncard <;> simp [sign,v,k]

omit [Fintype I] in
theorem exterior : T ∈ block entry Aᶜ S ↔ T \ A = S \ A := by
  rw [match_iff]
  constructor
  · intro k
    ext i
    rw [Set.mem_sdiff,Set.mem_sdiff]
    exact and_congr_left fun n => k i n
  intro e i n
  exact ⟨fun t => (show i ∈ S \ A by rw [← e]; exact ⟨t,n⟩).1,
    fun t => (show i ∈ T \ A by rw [e]; exact ⟨t,n⟩).1⟩

omit [Fintype I] in
theorem change_exterior (d : D ⊆ A) (S : Set I) : toggle D S \ A = S \ A :=
  exterior.mp (match_toggle.mpr (by rw [return_diff]; exact d))

theorem fixed_sign (h : Requires w A) (d : D ⊆ A) (S : Set I) :
    sign (toggle D S) (w (toggle D S)) = sign S (w S) := by
  have t := Set.toFinite D
  induction D,t using Set.Finite.induction_on with
  | empty => rw [zero_toggle]
  | @insert i D n _ ih =>
    rw [insert_toggle n,toggle_assoc,single_sign,(alternation.mp h) _ (d (.inl rfl))]
    have f (T : Set I) (r : R) : -sign T (-r) = sign T r := by
      unfold sign; split <;> rw [neg_neg]
    rw [f]
    exact ih (fun _ g => d (.inr g))

theorem factor : Requires w A ↔
    ∀ S T, T \ A = S \ A → sign T (w T) = sign S (w S) := by
  constructor
  · intro h S T e
    have t := fixed_sign h (match_toggle.mp (exterior.mpr e)) S
    rwa [return_diff] at t
  intro h
  apply alternation.mpr
  intro i k S
  have e := h S _ (change_exterior (Set.singleton_subset_iff.mpr k) S)
  rw [← twice (toggle {i} S) (w _),e,single_sign,twice]

def contexts (C : Set (Set I)) (A : Set I) :=
  {S | S \ A = S ∧ ∀ T, T \ A = S → T ∈ C}

omit [Fintype I] in
theorem base (S A : Set I) : (S \ A) \ A = S \ A := by
  ext x; simp only [Set.mem_sdiff]; tauto

omit [Fintype I] in
theorem contexts_iff : (contexts C A).Nonempty ↔ A ∈ fixedOutside C := by
  constructor
  · rintro ⟨S,v,h⟩
    exact ⟨S,fun T k => h T ((exterior.mp k).trans v)⟩
  rintro ⟨S,k⟩
  exact ⟨S \ A,base _ _,fun T t => k (exterior.mpr t)⟩

theorem supported_context (h : Requires w A) (s : Supported C w) (t : w S ≠ 0) :
    S \ A ∈ contexts C A := by
  refine ⟨base _ _,fun T k => by_contra fun n => ?_⟩
  have e := factor.mp h S T k
  rw [s _ n,sign_zero] at e
  exact sign_ne _ t e.symm

theorem join_required : Requires w (A ∪ B) ↔ Requires w A ∧ Requires w B :=
  ⟨fun g => ⟨fun _ d _ p => g _ d (.inl p),fun _ d _ p => g _ d (.inr p)⟩,
    fun g _ d _ p => p.elim (fun v => g.1 _ d v) (fun v => g.2 _ d v)⟩

#print axioms single_sign
#print axioms change_exterior
#print axioms fixed_sign
#print axioms factor
#print axioms contexts_iff
#print axioms supported_context
#print axioms join_required

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
