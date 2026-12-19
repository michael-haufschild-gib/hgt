import GaloisForLFunctions.HTGeometry.UniformObservations.OriginFilters

/-!
# Necessity of the two reference phases

The mark is an elementary input. Along either axis the coefficient
is constant away from it, by permutations fixing the mark. Separability
then fixes all other coefficients. On a square the transposition
through the mark forces the two phases to agree.
-/

open Complex
open scoped Classical
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion

open Mixture

variable {E : Type*} {N : Set (Set E)} {m : E → E → E} (h : Binary.Responds N m)
    {o : E} {w : E → ℂ}

def liftPhase {I : Type*} [DecidableEq I] (i : I) (a : ℂ) (j : I) : ℂ :=
  if j = i then 1 else a

theorem lift_unit {I : Type*} [DecidableEq I] (i : I) {a : ℂ} (u : normSq a = 1) :
    UnitWeights (liftPhase i a) := by
  intro j
  rw [liftPhase]
  split <;> first | exact u | exact normSq_one

/-- If an axis has length one, choose 1 for its unused phase. -/
theorem select {I : Type*} [DecidableEq I] (p : E → I) (o : E) (v : E → ℂ)
    (k : UnitWeights v) (f : v o = 1)
    (g : ∀ x y, (p o = p x ↔ p o = p y) → v x = v y) :
    ∃ a, normSq a = 1 ∧ (∀ x, v x = liftPhase (p o) a (p x)) ∧
      ((∀ x, p x = p o) → a = 1) := by
  have at_o (x : E) (u : p x = p o) : v x = 1 :=
    (g x o (iff_of_true u.symm rfl)).trans f
  by_cases n : ∃ y, p y ≠ p o
  · obtain ⟨y,d⟩ := n
    refine ⟨v y,k y,fun x => ?_,fun b => (d (b y)).elim⟩
    rw [liftPhase]
    split
    · next e => exact at_o x e
    · next e => exact g x y (iff_of_false (Ne.symm e) d.symm)
  push Not at n
  exact ⟨1,normSq_one,fun x => by rw [liftPhase,if_pos (n x),at_o x (n x)],fun _ => rfl⟩

def weightsAt (o : E) (a b : ℂ) (x : E) :=
  liftPhase (h.roles.row o) a (h.roles.row x) *
  liftPhase (h.roles.col o) b (h.roles.col x)

def pivot (o : E) (a b : ℂ) := multiply (weightsAt h o a b)

theorem weight_base (o : E) (a b : ℂ) : weightsAt h o a b o = 1 := by
  simp [weightsAt,liftPhase]

theorem on_row_change {x : E} (a b : ℂ) (n : h.roles.row x ≠ h.roles.row o) :
    weightsAt h o a b (m x o) = a := by
  rw [weightsAt,row_mix h,col_mix h,liftPhase,liftPhase,if_neg n,if_pos rfl,mul_one]

theorem on_col_change {x : E} (a b : ℂ) (n : h.roles.col x ≠ h.roles.col o) :
    weightsAt h o a b (m o x) = b := by
  rw [weightsAt,row_mix h,col_mix h,liftPhase,liftPhase,if_neg n,if_pos rfl,one_mul]

def mirror (e : h.roles.L ≃ h.roles.R) : Equiv.Perm E :=
  h.chart.trans ((Equiv.prodComm _ _).trans ((e.symm.prodCongr e).trans h.chart.symm))

theorem mirror_pair (e : h.roles.L ≃ h.roles.R) (x : E) :
    h.chart (mirror h e x) = (e.symm (h.roles.col x),e (h.roles.row x)) :=
  h.chart.apply_symm_apply _

theorem mirror_product (e : h.roles.L ≃ h.roles.R) (x y : E) :
    mirror h e (m x y) = m (mirror h e y) (mirror h e x) := by
  apply h.chart.injective
  rw [mirror_pair,row_mix h,col_mix h,h.chart_mix]
  exact Prod.ext (congrArg Prod.fst (mirror_pair h e y)).symm
    (congrArg Prod.snd (mirror_pair h e x)).symm

variable [Fintype E]

theorem mirror_at (o : E) (eq : Fintype.card h.roles.L = Fintype.card h.roles.R) :
    ∃ p : Equiv.Perm E, Keeps (accepted (returned N)) (rename p) ∧ p o = o ∧
      ∀ x, (h.roles.row (p x) = h.roles.row o ↔ h.roles.col x = h.roles.col o) ∧
        (h.roles.col (p x) = h.roles.col o ↔ h.roles.row x = h.roles.row o) := by
  let f := Fintype.equivOfCardEq eq
  let e := f.trans (Equiv.swap (f (h.roles.row o)) (h.roles.col o))
  have u : e (h.roles.row o) = h.roles.col o := Equiv.swap_apply_left _ _
  have v : e.symm (h.roles.col o) = h.roles.row o := e.symm_apply_eq.mpr u.symm
  refine ⟨mirror h e,rename_keeps h _ (.inr (mirror_product h e)),?_,fun x => ?_⟩
  · apply h.chart.injective
    rw [mirror_pair,u,v,h.chart_eq]
  have a : h.roles.row (mirror h e x) = e.symm (h.roles.col x) :=
    congrArg Prod.fst (mirror_pair h e x)
  have b : h.roles.col (mirror h e x) = e (h.roles.row x) :=
    congrArg Prod.snd (mirror_pair h e x)
  rw [a,b,e.symm_apply_eq,u,← e.apply_eq_iff_eq (x := h.roles.row x) (y := h.roles.row o),u]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem Step.weights (s : Step (accepted (returned N)) (point o) (multiply w)) :
    ∃ a b, normSq a = 1 ∧ normSq b = 1 ∧ w = weightsAt h o a b ∧
      ((∀ x, h.roles.row x = h.roles.row o) → a = 1) ∧
      ((∀ x, h.roles.col x = h.roles.col o) → b = 1) := by
  obtain ⟨u,t⟩ := (keeps_mult_iff h w).mp s.2.2
  have f := congrFun s.2.1 o
  rw [mult_at,point_self,mul_one] at f
  obtain ⟨a,ua,ca,na⟩ := select h.roles.row o (fun x => w (m x o))
    (fun _ => u _) (by rw [h.self,f]) (fun x y g => Based.same h s.1
      (by rw [row_mix h,row_mix h]; exact g) (by rw [col_mix h,col_mix h]))
  obtain ⟨b,ub,cb,nb⟩ := select h.roles.col o (fun x => w (m o x))
    (fun _ => u _) (by rw [h.self,f]) (fun x y g => Based.same h s.1
      (by rw [row_mix h,row_mix h]) (by rw [col_mix h,col_mix h]; exact g))
  refine ⟨a,b,ua,ub,?_,na,nb⟩
  funext x
  rw [weightsAt,← ca x,← cb x,← h.signal_eq,t,f,mul_one]

theorem Step.form {T : (E → ℂ) →ₗ[ℂ] (E → ℂ)} (s : Step (accepted (returned N)) (point o) T) :
    ∃ a b, normSq a = 1 ∧ normSq b = 1 ∧
      (Fintype.card h.roles.L = Fintype.card h.roles.R → a = b) ∧ T = pivot h o a b := by
  obtain ⟨w,rfl⟩ := Based.diagonal h s.1
  obtain ⟨a,b,ua,ub,rfl,na,nb⟩ := Step.weights h s
  refine ⟨a,b,ua,ub,fun eq => ?_,rfl⟩
  obtain ⟨p,g,k,f⟩ := mirror_at h o eq
  have fixed : rename p (point o) = point o := by rw [rename_point,k]
  by_cases all : ∀ x, h.roles.row x = h.roles.row o
  · exact (na all).trans (nb (fun x => (f x).1.mp (all _))).symm
  push Not at all
  obtain ⟨x,n⟩ := all
  have e := invariant_weight p (s.1 _ g fixed) (m x o)
  have i := (f (m x o)).1.mpr (col_mix h _ _)
  have j : h.roles.col (p (m x o)) ≠ h.roles.col o :=
    fun l => n ((row_mix h x o).symm.trans ((f _).2.mp l))
  rw [on_row_change h a b n,weightsAt,liftPhase,liftPhase,
    if_pos i,if_neg j,one_mul] at e
  exact e.symm

#print axioms mirror_at
#print axioms Step.weights
#print axioms Step.form

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion
