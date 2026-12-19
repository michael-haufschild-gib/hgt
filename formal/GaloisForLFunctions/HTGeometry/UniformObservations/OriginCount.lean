import GaloisForLFunctions.HTGeometry.UniformObservations.PairReading
import GaloisForLFunctions.HTGeometry.UniformObservations.FactorSizes

/-!
# The two sizes from tests involving one alternative

Only the number of rejections matters. Adding two counts the reference
once in each of its two lines. The sum and product determine the sizes
up to exchange. The tests use no order on the other alternatives.
-/

open Finset
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading

open Mixture Intrinsic

variable {E I J : Type*} [Fintype E] {N : Set (Set E)} {m : E → E → E}

def rejected (B : Set (E → ℂ)) (o : E) : Finset E :=
  univ.filter fun x => o ≠ x ∧ probe o x ∉ B

theorem mem_rejected (N : Set (Set E)) (o x : E) :
    x ∈ rejected (accepted (returned N)) o ↔ o ≠ x ∧ Touch N o x := by
  rw [rejected,mem_filter,and_iff_right (mem_univ x)]
  exact and_congr_right fun d => by rw [read N d,not_not]

private def line (e : E ≃ I × J) (o : E) : Finset E :=
  univ.filter fun x => (e o).1 = (e x).1

private theorem on_line (e : E ≃ I × J) (o x : E) :
    x ∈ line e o ↔ (e o).1 = (e x).1 := by
  rw [line,mem_filter,and_iff_right (mem_univ x)]

private theorem line_count [Fintype J] (e : E ≃ I × J) (o : E) :
    (line e o).card = Fintype.card J := by
  rw [← card_univ]
  refine card_bij (fun x _ => (e x).2) (fun _ _ => mem_univ _) ?_ ?_
  · intro x u y v eq
    exact e.injective (Prod.ext (((on_line _ _ _).mp u).symm.trans ((on_line _ _ _).mp v)) eq)
  intro j _
  refine ⟨e.symm ((e o).1,j),?_,?_⟩
  · rw [on_line,e.apply_symm_apply]
  rw [e.apply_symm_apply]

theorem cross_count [Fintype I] [Fintype J] (e : E ≃ I × J) (o : E)
    (c : ∀ x, Touch N o x ↔ (e o).1 = (e x).1 ∨ (e o).2 = (e x).2) :
    (rejected (accepted (returned N)) o).card + 2 = Fintype.card I + Fintype.card J := by
  let f := e.trans (Equiv.prodComm I J)
  let s := rejected (accepted (returned N)) o
  have other (x : E) : x ∈ line f o ↔ (e o).2 = (e x).2 := on_line f o x
  have u : line e o ∪ line f o = insert o s := by
    ext x
    rw [mem_union,on_line,other,← c,mem_insert,mem_rejected]
    by_cases h : o = x
    · subst x
      exact iff_of_true (.inl rfl) (.inl rfl)
    rw [or_iff_right (show x ≠ o from fun p => h p.symm),and_iff_right h]
  have v : line e o ∩ line f o = {o} := by
    ext x
    rw [mem_inter,on_line,other,mem_singleton]
    exact ⟨fun h => (e.injective (Prod.ext h.1 h.2)).symm,by rintro rfl; exact ⟨rfl,rfl⟩⟩
  have p : o ∉ s := fun t => ((mem_rejected N o o).mp t).1 rfl
  have a := card_union_add_card_inter (line e o) (line f o)
  rw [u,v,card_insert_of_notMem p,card_singleton,line_count,line_count,add_comm (Fintype.card J)] at a
  exact a

theorem count (h : Binary.Responds N m) (o : E) :
    (rejected (accepted (returned N)) o).card + 2 =
      Fintype.card h.roles.L + Fintype.card h.roles.R :=
  cross_count h.chart o (h.roles.touch o)

def Shape (B : Set (E → ℂ)) (o : E) (a b : ℕ) : Prop :=
  a + b = (rejected B o).card + 2 ∧ a * b = Fintype.card E

private theorem roots (a b c d : ℕ) :
    (a+b = c+d ∧ a*b = c*d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · rintro ⟨s,p⟩
    have t : (a : ℤ)+b = c+d := by exact_mod_cast s
    have u : (a : ℤ)*b = c*d := by exact_mod_cast p
    have eq : ((a : ℤ)-c)*(a-d) = 0 := by linear_combination a * t - u
    rw [mul_eq_zero,sub_eq_zero,sub_eq_zero] at eq
    omega
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨rfl,rfl⟩
  exact ⟨add_comm _ _,mul_comm _ _⟩

theorem shape_iff (h : Binary.Responds N m) (o : E) (a b : ℕ) :
    Shape (accepted (returned N)) o a b ↔
      (a = Fintype.card h.roles.L ∧ b = Fintype.card h.roles.R) ∨
      (a = Fintype.card h.roles.R ∧ b = Fintype.card h.roles.L) := by
  rw [Shape,count h,← sizes_product h,roots]

/-- The first test says every pair involving the reference was rejected.
The second says the quadratic equation for the two sizes has a double root. -/
def Predicts (B : Set (E → ℂ)) (o : E) : Prop :=
  (rejected B o).card + 1 = Fintype.card E ∨
    ((rejected B o).card + 2)^2 = 4 * Fintype.card E

private theorem special (a b : ℕ) :
    (a+b = a*b+1 ∨ (a+b)^2 = 4*(a*b)) ↔ a = 1 ∨ b = 1 ∨ a = b := by
  constructor
  · rintro (e|e)
    · have t : (a : ℤ)+b = a*b+1 := by exact_mod_cast e
      have p : ((a : ℤ)-1)*(b-1) = 0 := by linear_combination -t
      rw [mul_eq_zero,sub_eq_zero,sub_eq_zero] at p
      omega
    have t : ((a : ℤ)+b)^2 = 4*(a*b) := by exact_mod_cast e
    have p : ((a : ℤ)-b)^2 = 0 := by linear_combination t
    rw [sq_eq_zero_iff,sub_eq_zero] at p
    omega
  rintro (rfl|rfl|rfl)
  · left; ring
  · left; ring
  right; ring

theorem predicts_iff (h : Binary.Responds N m) (o : E) :
    Predicts (accepted (returned N)) o ↔
      Fintype.card h.roles.L = 1 ∨ Fintype.card h.roles.R = 1 ∨
        Fintype.card h.roles.L = Fintype.card h.roles.R := by
  rw [Predicts,← special,← count h o,← sizes_product h]
  exact or_congr (by omega) Iff.rfl

#print axioms cross_count
#print axioms count
#print axioms shape_iff
#print axioms predicts_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Reading
