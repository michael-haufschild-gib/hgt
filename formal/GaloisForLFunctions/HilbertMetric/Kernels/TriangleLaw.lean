import GaloisForLFunctions.HilbertMetric.Kernels.SeparatedPairs

/-!
# Three labels and a scalar coupling

Use v = (−1,0,1) and w = (r/6)(1,−2,1). The resulting law consists of
all triples with pairwise order-two contact satisfying one additional
condition through order three. Every proper pair discards r.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Triangle
open Bend

abbrev Label := Fin 3
def lead : Label → ℝ := ![-1,0,1]
def normal : Label → ℝ := ![1,-2,1]
def turn (r : ℝ) := (r/6) • normal
def system (r : ℝ) := law lead (turn r)
def shape (r : ℝ) := curve (system r)

@[simp] theorem lead0 : lead 0 = -1 := rfl
@[simp] theorem lead1 : lead 1 = 0 := rfl
@[simp] theorem lead2 : lead 2 = 1 := rfl
@[simp] theorem normal0 : normal 0 = 1 := rfl
@[simp] theorem normal1 : normal 1 = -2 := rfl
@[simp] theorem normal2 : normal 2 = 1 := rfl

theorem lead_ne : lead ≠ 0 := by
  intro h
  have he := congrFun h 0
  norm_num [lead] at he

theorem separated : Function.Injective lead := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [lead] at h

theorem lead_norm : lead ⬝ᵥ lead = 2 := by
  norm_num [dotProduct,Fin.sum_univ_three]

theorem normal_norm : normal ⬝ᵥ normal = 6 := by
  norm_num [dotProduct,Fin.sum_univ_three]

theorem normal_lead : normal ⬝ᵥ lead = 0 := by
  norm_num [dotProduct,Fin.sum_univ_three]

theorem normal_turn (r : ℝ) : normal ⬝ᵥ turn r = r := by
  rw [turn,dotProduct_smul,normal_norm,smul_eq_mul]
  ring

theorem orthogonal (r : ℝ) : Normal lead (turn r) := by
  refine ⟨?_,?_,?_⟩
  · norm_num [dotProduct,Fin.sum_univ_three]
  · rw [turn,dotProduct_smul]
    norm_num [dotProduct,Fin.sum_univ_three]
  · rw [turn,dotProduct_smul,dotProduct_comm,normal_lead,smul_zero]

theorem same_pairs {i j : Label} (h : i ≠ j) (r s : ℝ) :
    onSites (liftLaw (system r)) {i,j} = onSites (liftLaw (system s)) {i,j} := by
  rw [system,system,family_law,family_law]
  exact same_pair (separated.ne h) _ _

def error (r : ℝ) (x : VectorPolys Label) :=
  (x 2 - x 0) - (2 + C r * X) * (x 1 - x 0)

theorem condition (r : ℝ) {x : VectorPolys Label} (hx : x ∈ family 2 lead (turn r)) :
    X^4 ∣ error r x := by
  obtain ⟨f,g,y,h⟩ := hx
  have hr : C r = 6*C (r/6) := by
    rw [← show C (6:ℝ) = 6 from map_ofNat _ _,← map_mul]
    exact congrArg C (by ring)
  refine ⟨18*C (r/6)^2*g + (y 2-y 0) - (2 + C r * X)*(y 1-y 0),?_⟩
  rw [error,h,h,h,hr]
  norm_num [turn]
  rw [show C (2:ℝ) = 2 from map_ofNat _ _]
  ring

theorem adjust (r : ℝ) {x y : VectorPolys Label}
    (h0 : y 0 = x 0) (h1 : y 1 = x 1)
    (hx : X^4 ∣ error r x) (hy : X^4 ∣ error r y) :
    ∃ z, x-y = (X:ℝ[X])^4 • z := by
  have he : error r x - error r y = x 2 - y 2 := by
    rw [error,error,h0,h1]
    ring
  have hd := dvd_sub hx hy
  rw [he] at hd
  obtain ⟨p,hp⟩ := hd
  refine ⟨![0,0,p],?_⟩
  funext i
  fin_cases i <;> simp [h0,h1,hp]

theorem member_iff (r : ℝ) (x : VectorPolys Label) :
    cut 4 x ∈ system r ↔ X^2 ∣ x 1 - x 0 ∧ X^4 ∣ error r x := by
  rw [← lifted,system,family_law]
  constructor
  · exact fun h => ⟨two_conditions h _ _,condition r h⟩
  · rintro ⟨hd,he⟩
    obtain ⟨y,hy,h0,h1⟩ :=
      (pair_iff (separated.ne (by decide : (0:Label) ≠ 1)) (turn r) _ _).mpr hd
    obtain ⟨z,hz⟩ := adjust r h0 h1 he (condition r hy)
    exact sub_add_cancel x y ▸ (family 2 lead (turn r)).add_mem
      (show x-y ∈ family 2 lead (turn r) by rw [hz];exact (depth _ _ _).2 z) hy

end Triangle

end
end HilbertMetric.PolynomialFrame
