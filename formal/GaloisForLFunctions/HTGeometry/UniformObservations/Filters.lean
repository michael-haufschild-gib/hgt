import GaloisForLFunctions.HTGeometry.UniformObservations.Polarization

/-!
# Elementary filters of an unknown ordered product

A filter at one site may be applied on the result or on the outer
input at that end. This condition involves only filters of the form
T(e,e,–) or T(–,e,e). Together with the sampled diagonal it forces
every such filter to keep or kill each site. The sites kept by a
filter are an equivalence class.
-/

open Matrix
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order

universe u
variable {X Y : Type u} {T : Law X Y}

def left (T : Law X Y) (a : X × Y) (A : Space X Y) := T (site a) (site a) A
def right (T : Law X Y) (a : X × Y) (A : Space X Y) := T A (site a) (site a)

def Local (T : Law X Y) : Prop :=
  ∀ a A B C, left T a (T A B C) = T (left T a A) B C ∧
    right T a (T A B C) = T A B (right T a C)

theorem Local.reversed (p : Local T) : Local (rev T) :=
  fun a A B C => ⟨(p a C B A).2, (p a C B A).1⟩

variable [Fintype X] [Fintype Y]

/-- The three tests imposed on an arbitrary ordered law. -/
def Fits (T : Law X Y) : Prop := Superposes T ∧ Local T ∧ Samples T

theorem Fits.reversed (h : Fits T) : Fits (rev T) :=
  ⟨h.1.reversed, h.2.1.reversed, h.2.2⟩

theorem fits_triple : Fits (triple (X := X) (Y := Y)) := by
  refine ⟨standard, ?_, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  intro a A B C
  simp only [left, right, triple, Matrix.mul_assoc, and_self]

theorem left_entry (a : X × Y) (A : Space X Y) (i : X) (j : Y) :
    left triple a A i j = if a.1 = i then A i j else 0 := by
  rw [left, site, atom, triple, conjTranspose_single, star_one, single_mul_single_same, one_mul]
  by_cases h : a.1 = i
  · subst i
    rw [single_mul_apply_same, one_mul, if_pos rfl]
  rw [single_mul_apply_of_ne _ _ _ _ _ (Ne.symm h), if_neg h]

theorem right_entry (a : X × Y) (A : Space X Y) (i : X) (j : Y) :
    right triple a A i j = if a.2 = j then A i j else 0 := by
  rw [right, site, atom, triple, Matrix.mul_assoc, conjTranspose_single, star_one,
    single_mul_single_same, one_mul]
  by_cases h : a.2 = j
  · subst j
    rw [mul_single_apply_same, mul_one, if_pos rfl]
  rw [mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h), if_neg h]

theorem left_site (a b : X × Y) :
    left triple a (site b) = if a.1 = b.1 then site b else 0 := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  by_cases e : i = k
  · subst k
    exact (fill i i l j).trans (if_pos rfl).symm
  simp only [left, site, triple_atom, true_and, if_neg e]

theorem right_site (a b : X × Y) :
    right triple a (site b) = if a.2 = b.2 then site b else 0 := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  by_cases e : j = l
  · subst l
    exact (fill k i j j).trans (if_pos rfl).symm
  simp only [right, site, triple_atom, and_true, if_neg e, if_neg (Ne.symm e)]

/-- The double eigenspace of one symmetric filter is the corresponding line. -/
theorem isolates (a : X × Y) (A : Space X Y)
    (h : left triple a A + right triple a A = A + A) : A = A a.1 a.2 • site a := by
  apply Matrix.ext
  intro i j
  have v := congrArg (fun M : Space X Y => M i j) h
  simp only [Matrix.add_apply, left_entry, right_entry] at v
  rw [Matrix.smul_apply, site, atom, single_apply, smul_eq_mul]
  by_cases x : a.1 = i
  · subst i
    by_cases y : a.2 = j
    · subst j
      rw [if_pos ⟨rfl,rfl⟩, mul_one]
    rw [if_neg (fun p => y p.2), mul_zero]
    rw [if_pos rfl, if_neg y, add_zero] at v
    exact add_left_cancel ((add_zero _).trans v).symm
  rw [if_neg (fun p => x p.1), mul_zero]
  rw [if_neg x, zero_add] at v
  by_cases y : a.2 = j
  · rw [if_pos y] at v
    exact add_left_cancel ((add_zero _).trans v).symm
  rw [if_neg y] at v
  exact add_self_eq_zero.mp v.symm

namespace Fits

variable (h : Fits T) (a b c : X × Y)

include h

theorem sum (A : Space X Y) :
    left T a A + right T a A = left triple a A + right triple a A :=
  congrFun (congrFun (congrFun (h.2.2.symmetric_part h.1) (site a)) (site a)) A

theorem fix : left T a (site a) = site a := (h.2.2.all h.1 (site a)).trans (cube_atom _ _)

theorem idem (A : Space X Y) : left T a (left T a A) = left T a A := by
  exact ((h.2.1 a (site a) (site a) A).1).trans (by rw [h.fix]; rfl)

theorem commute (A : Space X Y) : left T a (right T b A) = right T b (left T a A) :=
  (h.2.1 a A (site b) (site b)).1

/-- If u and v are the two responses of a to b then their sum is a multiple
of b. The right b-filter fixes u, the left b-filter fixes v. Hence both fix u. -/
theorem line :
    left T a (site b) = left T a (site b) b.1 b.2 • site b := by
  let u := left T a (site b)
  let v := right T a (site b)
  have ru : right T b u = u := by
    unfold u
    rw [← h.commute, show right T b (site b) = site b from h.fix b]
  have lv : left T b v = v := by
    unfold v
    rw [h.commute, h.fix]
  have total : left T b (u+v) = u+v := by
    unfold u v
    rw [h.sum, left_site, right_site]
    have add (M N : Space X Y) : left T b (M+N) = left T b M + left T b N :=
      h.1.addR _ _ _ _
    have zero : left T b 0 = 0 := h.1.zeroR _ _
    rw [add]
    split <;> split <;> simp only [h.fix, zero]
  have lu : left T b u = u := by
    rw [show left T b (u+v) = left T b u + left T b v from h.1.addR _ _ _ _, lv] at total
    exact add_right_cancel total
  exact isolates b u (by rw [← h.sum, lu, ru])

theorem select : left T a (site b) = site b ∨ left T a (site b) = 0 := by
  by_cases z : left T a (site b) = 0
  · exact .inr z
  let t := left T a (site b) b.1 b.2
  have factor : left T a (site b) = t • site b := h.line a b
  have e : t • left T a (site b) = (1 : ℂ) • left T a (site b) := by
    rw [one_smul, show t • left T a (site b) = left T a (t • site b) from
      (h.1.scaleR t _ _ _).symm, ← factor, h.idem]
  exact .inl (factor.trans (by rw [smul_left_injective ℂ z e, one_smul]))

theorem reciprocal (k : left T a (site b) = site b) : left T b (site a) = site a := by
  rcases h.select b a with r|r
  · exact r
  have e := (h.2.1 b (site a) (site a) (site b)).1
  change left T b (left T a (site b)) = T (left T b (site a)) (site a) (site b) at e
  rw [k, h.fix, r, h.1.zeroL] at e
  exact (site_ne b e).elim

theorem transfer (k : left T a (site b) = site b)
    (p : left T b (site c) = site c) : left T a (site c) = site c := by
  have e := (h.2.1 a (site b) (site b) (site c)).1
  change left T a (left T b (site c)) = T (left T a (site b)) (site b) (site c) at e
  rw [p, k] at e
  exact e.trans p

end Fits

#print axioms fits_triple
#print axioms Fits.line
#print axioms Fits.select
#print axioms Fits.reciprocal
#print axioms Fits.transfer

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order
