import GaloisForLFunctions.HTGeometry.Distinctions.MarginalSamples

/-!
# Free specification of marginal measurements

A measurement can be adjusted while retaining every measurement
on sets not containing it exactly when the family has a full cube
with those directions. Correct minimal missing measurements first.
This solves simultaneous interpolation over every abelian group.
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

theorem moment_diagonal (c : S ∈ contexts C A) (r : R) :
    moment (sheet A S (sign S r)) A = r := by
  have g : S ∈ block entry A ∅ := by
    apply match_iff.mpr
    intro i t
    have n : i ∉ S := fun u => (show i ∈ S \ A by rw [c.1]; exact u).2 t
    exact iff_of_false n (fun z => z.elim)
  rw [moment,← block_eq.mpr g,value_sheet c.1,twice]

theorem moment_off (A S : Set I) (r : R) (n : ¬ A ⊆ B) :
    moment (sheet A S r) B = 0 := by
  exact by_contra fun p => n (requires_sheet _ _ _ _ (detects_moment p))

def Independent (C : Set (Set I)) := shattered C ⊆ fixedOutside C

def LowerWithin (U H : Set (Set I)) := ∀ A ∈ U, ∀ B ∈ H, B ⊆ A → B ∈ U

theorem correct (s : Supported C w) (t : A ∈ fixedOutside C) (r : R) :
    ∃ v, Supported C v ∧ moment v A = r ∧
      ∀ B, ¬A ⊆ B → moment v B = moment w B := by
  obtain ⟨S,c⟩ := contexts_iff.mpr t
  refine ⟨w + sheet A S (sign S (r - moment w A)),
    s.add (supports_sheet c _),?_,fun B n => ?_⟩
  · rw [moment_sum,moment_diagonal c,add_sub_cancel]
  rw [moment_sum,moment_off _ _ _ n,add_zero]

theorem interpolate_on (k : H ⊆ fixedOutside C) (g : Set I → R) :
    ∃ w, Supported C w ∧ ∀ A ∈ H, moment w A = g A := by
  let Good := {U : Set (Set I) | U ⊆ H ∧ LowerWithin U H ∧
    ∃ w, Supported C w ∧ ∀ A ∈ U, moment w A = g A}
  have z : ∅ ∈ Good := ⟨Set.empty_subset _,fun _ a => a.elim,
    0,fun _ _ => rfl,fun _ a => a.elim⟩
  obtain ⟨U,⟨u,l,w,s,d⟩,m⟩ := (Set.toFinite Good).exists_maximal ⟨_,z⟩
  by_cases t : H ⊆ U
  · exact ⟨w,s,fun _ a => d _ (t a)⟩
  obtain ⟨A,⟨a,n⟩,r⟩ := (Set.toFinite (H \ U)).exists_minimal (Set.not_subset.mp t)
  obtain ⟨v,p,i,q⟩ := correct s (k a) (g A)
  have j : insert A U ∈ Good := by
    refine ⟨Set.insert_subset a u,?_,v,p,?_⟩
    · rintro T (e|b) B h z
      · subst T
        by_cases g : B ∈ U
        · exact .inr g
        exact .inl (Set.Subset.antisymm z (r ⟨h,g⟩ z))
      exact .inr (l T b B h z)
    rintro T (e|b)
    · subst T; exact i
    exact (q T (fun v => n (l T b A a v))).trans (d T b)
  exact (n (m j (Set.subset_insert _ _) (.inl rfl))).elim

theorem interpolate (h : Independent C) (g : Set I → R) :
    ∃! w, Supported C w ∧ ∀ A ∈ shattered C, moment w A = g A := by
  obtain ⟨w,s,t⟩ := interpolate_on h g
  exact ⟨w,⟨s,t⟩,fun _ v => moment_ext v.1 s fun _ p => (v.2 _ p).trans (t _ p).symm⟩

theorem free_samples (h : Independent C) : Function.Bijective (samples (C := C) (R := R)) := by
  refine ⟨samples_injective,fun g => ?_⟩
  obtain ⟨w,⟨s,t⟩,_⟩ := interpolate h (expand g)
  refine ⟨fun S => w S.val,funext fun T => ?_⟩
  rw [samples,from_supported s,t _ T.property,expand_apply]

theorem single_sample (a : A ∈ shattered C) (s : Supported C w)
    (k : moment w A ≠ 0) (t : ∀ B ∈ shattered C, moment w B ≠ 0 → B = A) :
    Isolated w A := by
  rw [isolated_iff]
  intro B
  rw [moment_test s]
  exact ⟨fun ⟨_,p,l,d⟩ => (t _ p d) ▸ l,fun l => ⟨_,a,l,k⟩⟩

theorem free_iff_independent [Nontrivial R] :
    Function.Surjective (samples (C := C) (R := R)) ↔ Independent C := by
  refine ⟨fun h A a => ?_,fun s => (free_samples s).2⟩
  obtain ⟨r,k⟩ := exists_ne (0 : R)
  obtain ⟨z,t⟩ := h (fun S => if S.val = A then r else 0)
  have v (B) (p : B ∈ shattered C) :
      moment (expand z) B = if B = A then r else 0 :=
    congrFun t ⟨B,p⟩
  have i := single_sample a (expand_supported z)
    (by rw [v _ a,if_pos rfl]; exact k) (fun B p n =>
      by_contra fun b => n ((v B p).trans (if_neg b)))
  obtain ⟨g,S,u⟩ := principal.mpr (isolated_iff.mp i)
  exact necessity (expand_supported z) g (fun e => u (by rw [e]; simp [total]))

#print axioms moment_diagonal
#print axioms moment_off
#print axioms correct
#print axioms interpolate_on
#print axioms interpolate
#print axioms free_samples
#print axioms single_sample
#print axioms free_iff_independent

end Margins

end Contrast

end GaloisForLFunctions.HTGeometry.Distinctions
