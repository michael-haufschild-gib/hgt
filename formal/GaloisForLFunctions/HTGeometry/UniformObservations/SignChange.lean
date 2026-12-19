import GaloisForLFunctions.HTGeometry.UniformObservations.ExclusionResponse

/-!
# Sign changes invisible on two sites

Changing the sign convention independently at each site and transporting
the standard ordered product preserves superposition, both associativity
laws and endpoint filters. All experiments on two sites are identical,
even when the coefficients are arbitrary complex numbers.
-/

open Matrix Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order.Sign

universe u
variable {X Y : Type u} (S : Set (X × Y))

def sign (a : X × Y) : ℂ := if a ∈ S then -1 else 1

def changeSigns (A : Space X Y) : Space X Y := of fun i j => sign S (i,j) * A i j

theorem cancel (a : X × Y) : sign S a * sign S a = 1 := by
  unfold sign
  split <;> simp

theorem real (a : X × Y) : conj (sign S a) = sign S a := by
  unfold sign
  split <;> simp

theorem twice (A : Space X Y) : changeSigns S (changeSigns S A) = A := by
  apply Matrix.ext
  intro i j
  simp only [changeSigns,of_apply,← mul_assoc,cancel,one_mul]

theorem add (A B : Space X Y) :
    changeSigns S (A+B) = changeSigns S A + changeSigns S B := by
  apply Matrix.ext
  intro i j
  simp only [changeSigns,of_apply,Matrix.add_apply,mul_add]

theorem scale (c : ℂ) (A : Space X Y) :
    changeSigns S (c • A) = c • changeSigns S A := by
  apply Matrix.ext
  intro i j
  simp only [changeSigns,of_apply,Matrix.smul_apply,smul_eq_mul]
  exact mul_left_comm _ _ _

theorem zero : changeSigns S 0 = 0 := by
  apply Matrix.ext
  intro i j
  simp only [changeSigns,of_apply,Matrix.zero_apply,mul_zero]

theorem unit (a : X × Y) : changeSigns S (site a) = sign S a • site a := by
  obtain ⟨k,l⟩ := a
  apply Matrix.ext
  intro i j
  simp only [changeSigns,of_apply,Matrix.smul_apply,smul_eq_mul,site,atom,single_apply]
  split
  · next e => rw [e.1,e.2]
  simp only [mul_zero]

variable [Fintype X] [Fintype Y]

def twisted : Law X Y := fun A B C =>
  changeSigns S (triple (changeSigns S A) (changeSigns S B) (changeSigns S C))

theorem superposes : Superposes (twisted S) := by
  constructor
  · intro A B C D
    rw [twisted,add,standard.addL,add]
    rfl
  · intro A B C D
    rw [twisted,add,standard.addM,add]
    rfl
  · intro A B C D
    rw [twisted,add,standard.addR,add]
    rfl
  · intro c A B C
    rw [twisted,scale,standard.scaleL,scale]
    rfl
  · intro c A B C
    rw [twisted,scale,standard.scaleM,scale]
    rfl
  · intro c A B C
    rw [twisted,scale,standard.scaleR,scale]
    rfl

theorem associative (A B C D F : Space X Y) :
    twisted S (twisted S A B C) D F = twisted S A B (twisted S C D F) ∧
    twisted S (twisted S A B C) D F = twisted S A (twisted S D C B) F := by
  simp only [twisted,twice]
  obtain ⟨p,q⟩ := fits_triple.associative (changeSigns S A) (changeSigns S B)
    (changeSigns S C) (changeSigns S D) (changeSigns S F)
  exact ⟨congrArg (changeSigns S) p,congrArg (changeSigns S) q⟩

theorem local_filters : Local (twisted S) := by
  intro a A B C
  exact ⟨(associative S _ _ _ _ _).1.symm,(associative S _ _ _ _ _).1⟩

theorem on_sites (a b c : X × Y) :
    twisted S (site a) (site b) (site c) =
    (sign S a * sign S b * sign S c) • changeSigns S (triple (site a) (site b) (site c)) := by
  rw [twisted,unit,unit,unit,standard.scaleL,standard.scaleM,standard.scaleR,real,
    scale,scale,scale,smul_smul,smul_smul]

theorem same_left (a b : X × Y) :
    twisted S (site a) (site a) (site b) = triple (site a) (site a) (site b) := by
  rw [on_sites,cancel,one_mul]
  change sign S b • changeSigns S (left triple a (site b)) = left triple a (site b)
  rw [left_site]
  split
  · rw [unit,smul_smul,cancel,one_smul]
  rw [zero,smul_zero]

theorem same_right (a b : X × Y) :
    twisted S (site a) (site b) (site b) = triple (site a) (site b) (site b) := by
  rw [on_sites,mul_assoc,cancel,mul_one]
  change sign S a • changeSigns S (right triple b (site a)) = right triple b (site a)
  rw [right_site]
  split
  · rw [unit,smul_smul,cancel,one_smul]
  rw [zero,smul_zero]

theorem same_outer (a b : X × Y) :
    twisted S (site a) (site b) (site a) = triple (site a) (site b) (site a) := by
  by_cases e : a = b
  · subst b
    exact same_left S _ _
  have g : triple (site a) (site b) (site a) = 0 := by
    rw [site,site,triple_atom,if_neg (fun t => e (Prod.ext t.2.symm t.1))]
  rw [on_sites,g,zero,smul_zero]

/-- Two sites with completely unrestricted coefficients. -/
theorem invisible (a b : X × Y) (r s : ℂ) :
    let A := r • site a + s • site b
    twisted S A A A = cube A := by
  have h := superposes S
  simp only [cube,h.addL,h.addM,h.addR,h.scaleL,h.scaleM,h.scaleR,
    standard.addL,standard.addM,standard.addR,standard.scaleL,standard.scaleM,standard.scaleR,
    same_left,same_right,same_outer]

#print axioms superposes
#print axioms associative
#print axioms local_filters
#print axioms on_sites
#print axioms invisible

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Order.Sign
