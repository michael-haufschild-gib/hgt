import GaloisForLFunctions.HTGeometry.Distinctions.ComparisonSupport
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Finite unions recover two generalized places

A nonconstant binary character unchanged by taking complements
and with a kernel closed under binary unions compares two unique
ultrafilters. The two ultrafilters are constructed by choosing a
rejected subset and restricting the test to its two sides.
-/

open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.Distinctions

namespace Observations

open Records Laws

namespace Bit

namespace Boundary

variable {Y : Type*} {K : Set (Set Y)} {S T B : Set Y} {p q : Ultrafilter Y}

def FiniteJoins (K : Set (Set Y)) : Prop :=
  ∀ ⦃S T⦄, S ∈ K → T ∈ K → S ∪ T ∈ K

def agreement (p q : Ultrafilter Y) := {S | S ∈ p ↔ S ∈ q}

theorem agree (S : Set Y) : S ∈ agreement p q ↔ (S ∈ p ↔ S ∈ q) := Iff.rfl

theorem agreement_finite (p q : Ultrafilter Y) : FiniteJoins (agreement p q) := by
  intro S T i j
  rw [agree,Ultrafilter.union_mem_iff,Ultrafilter.union_mem_iff]
  exact or_congr i j

theorem intersection_mem {p : Ultrafilter Y} {S T : Set Y} :
    S ∩ T ∈ p ↔ S ∈ p ∧ T ∈ p :=
  Filter.inter_mem_iff (f := p.toFilter)

theorem side {K : Set (Set Y)} (e : K = agreement p q) (i : B ∈ p) (j : B ∉ q)
    (S : Set Y) : S ∩ B ∉ K ↔ S ∈ p := by
  rw [e,agree,intersection_mem,intersection_mem]
  tauto

theorem uniqueness {u v : Ultrafilter Y} (n : p ≠ q) (e : agreement p q = agreement u v) :
    p = u ∧ q = v ∨ p = v ∧ q = u := by
  have m : ∃ B : Set Y, B ∈ p ∧ B ∉ q := by
    by_contra k
    have d (S : Set Y) (i : S ∈ p) : S ∈ q := by_contra fun j => k ⟨_,i,j⟩
    apply n
    apply Ultrafilter.ext
    intro S
    exact ⟨d S,fun j => by_contra fun l => Ultrafilter.compl_mem_iff_notMem.mp
      (d _ (Ultrafilter.compl_mem_iff_notMem.mpr l)) j⟩
  obtain ⟨B,i,j⟩ := m
  have l : ¬(B ∈ u ↔ B ∈ v) := fun h =>
    j (((agree _).mp (e.symm ▸ (show B ∈ agreement u v from h))).mp i)
  have f {a b : Ultrafilter Y} (w : agreement p q = agreement a b)
      (m : B ∈ a) (r : B ∉ b) : p = a ∧ q = b := by
    have a' := Ultrafilter.ext fun S => (side (K := agreement p q) rfl i j S).symm.trans
      (side w m r S)
    exact ⟨a',Ultrafilter.ext fun S => by
      have k := Set.ext_iff.mp w S
      rw [agree,agree,a'] at k
      tauto⟩
  by_cases t : B ∈ u
  · exact .inl (f e t fun h => l (iff_of_true t h))
  have s : B ∈ v := by_contra fun h => l (iff_of_false t h)
  exact .inr (f (e.trans (Set.ext fun _ => iff_comm)) s t)

variable (c : Character K) (m : Set.univ ∈ K) (w : FiniteJoins K)

include c m w in
theorem inter (i : S ∈ K) (j : T ∈ K) : S ∩ T ∈ K := by
  have h := w ((unmarked c.linear m _).mpr i) ((unmarked c.linear m _).mpr j)
  rw [← Set.compl_inter,unmarked c.linear m] at h
  exact h

include c m w in
/-- A rejected B turns the accepted subsets inside it into an ideal. -/
theorem smaller (b : B ∉ K) (i : S ∈ K) (k : T ⊆ S) (u : S ⊆ B) : T ∈ K := by
  by_contra j
  have v : Bᶜ ∉ K := fun g => b ((unmarked c.linear m B).mp g)
  have l := inter c m w i ((c _ _).mpr (iff_of_false j v))
  have z : S ∩ toggle T Bᶜ = T := by
    ext x
    rw [Set.mem_inter_iff,mem_toggle,Set.mem_compl_iff]
    have h (r : x ∈ T) := k r
    have g (r : x ∈ S) := u r
    tauto
  exact j (z ▸ l)

include c in
theorem half (b : B ∉ K) (S : Set Y) : Sᶜ ∩ B ∈ K ↔ S ∩ B ∉ K := by
  have h : toggle (Sᶜ ∩ B) (S ∩ B) = B := by
    ext x; simp only [Set.mem_inter_iff,Set.mem_compl_iff,mem_toggle]; tauto
  have l := c (Sᶜ ∩ B) (S ∩ B)
  rw [h] at l
  tauto

def focus (c : Character K) (m : Set.univ ∈ K) (w : FiniteJoins K) (b : B ∉ K) : Ultrafilter Y :=
  let F : Filter Y := {
    sets := {S | S ∩ B ∉ K}
    univ_sets := by change Set.univ ∩ B ∉ K; rwa [Set.univ_inter]
    sets_of_superset := fun h l k => h (smaller c m w b k (fun _ i => ⟨l i.1,i.2⟩)
      Set.inter_subset_right)
    inter_sets := by
      intro S T i j
      change (S ∩ T) ∩ B ∉ K
      have g := w ((half c b S).mpr i) ((half c b T).mpr j)
      apply (half c b _).mp
      rw [Set.compl_inter,Set.union_inter_distrib_right]
      exact g }
  Ultrafilter.ofComplNotMemIff F fun S => by
    change ¬(Sᶜ ∩ B ∉ K) ↔ S ∩ B ∉ K
    rw [not_not,half c b S]

theorem focus_mem (b : B ∉ K) (S : Set Y) :
    S ∈ focus c m w b ↔ S ∩ B ∉ K := Iff.rfl

include c m in
theorem finite_iff :
    FiniteJoins K ↔ K = Set.univ ∨ ∃ p q : Ultrafilter Y, p ≠ q ∧ K = agreement p q := by
  constructor
  · intro t
    by_cases k : K = Set.univ
    · exact .inl k
    obtain ⟨D,n⟩ := Set.nonempty_compl.mpr k
    have r : Dᶜ ∉ K := fun j => n ((unmarked c.linear m D).mp j)
    let p := focus c m t (B := D) n
    let q := focus c m t r
    have l : D ∈ p := by rw [focus_mem,Set.inter_self]; exact n
    have j : D ∉ q := by rw [focus_mem,Set.inter_compl_self]; exact not_not.mpr c.linear.1
    refine .inr ⟨p,q,fun v => j (v ▸ l),Set.ext ?_⟩
    intro S
    rw [agree,focus_mem,focus_mem]
    have g : toggle (S ∩ D) (S ∩ Dᶜ) = S := by
      ext x; simp only [Set.mem_inter_iff,Set.mem_compl_iff,mem_toggle]; tauto
    have a := c (S ∩ D) (S ∩ Dᶜ)
    rw [g] at a
    tauto
  rintro (rfl|⟨p,q,_,rfl⟩)
  · exact fun _ _ _ _ => Set.mem_univ _
  exact agreement_finite _ _

#print axioms agreement_finite
#print axioms uniqueness
#print axioms smaller
#print axioms focus
#print axioms finite_iff

end Boundary

end Bit

end Observations

end GaloisForLFunctions.HTGeometry.Distinctions
