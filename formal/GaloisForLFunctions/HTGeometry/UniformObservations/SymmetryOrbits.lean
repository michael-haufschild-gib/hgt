import GaloisForLFunctions.HTGeometry.UniformObservations.PhaseSymmetries

/-!
# The unmarked commutant is scalar

Signs on a whole row or column separate every two alternatives,
even when one specified probe must remain fixed. Thus the commutant
is diagonal. The independent permutations of both kinds of classes
then force one scalar in the unmarked case. With a marked probe only
the two incidence flags can matter.
-/

open Finset Complex
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion

open Mixture Intrinsic

variable {E : Type*} {N : Set (Set E)} {m : E → E → E} {x y o : E}

theorem distinguish {X : Type*} {i j : X} (u : X) (n : i ≠ j) :
    ∃ r : X → ℂ, UnitWeights r ∧ r u = 1 ∧ r i ≠ r j := by
  by_cases h : u = i
  · subst u
    refine ⟨fun t => if t = j then -1 else 1,fun t => ?_,?_,?_⟩
    · dsimp only
      split <;> simp
    · exact if_neg n
    norm_num [n]
  refine ⟨fun t => if t = i then -1 else 1,fun t => ?_,?_,?_⟩
  · dsimp only
    split <;> simp
  · exact if_neg h
  norm_num [n.symm]

def rename (p : Equiv.Perm E) : (E → ℂ) ≃ₗ[ℂ] (E → ℂ) where
  toFun z i := z (p.symm i)
  invFun z i := z (p i)
  left_inv z := funext fun i => congrArg z (p.symm_apply_apply i)
  right_inv z := funext fun i => congrArg z (p.apply_symm_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rename_at (p : Equiv.Perm E) (z : E → ℂ) (x : E) : rename p z (p x) = z x :=
  congrArg z (p.symm_apply_apply x)

theorem rename_point (p : Equiv.Perm E) (x : E) : rename p (point x) = point (p x) := by
  funext i
  change point x (p.symm i) = point (p x) i
  simp only [point,indicator,Set.mem_singleton_iff,p.symm_apply_eq]

variable (h : Binary.Responds N m)

def shift (l : Equiv.Perm h.roles.L) (r : Equiv.Perm h.roles.R) : Equiv.Perm E :=
  h.chart.trans ((l.prodCongr r).trans h.chart.symm)

theorem shift_pair (l : Equiv.Perm h.roles.L) (r : Equiv.Perm h.roles.R) (x : E) :
    h.chart (shift h l r x) = (l (h.roles.row x),r (h.roles.col x)) :=
  h.chart.apply_symm_apply _

theorem shift_product (l : Equiv.Perm h.roles.L) (r : Equiv.Perm h.roles.R) (x y : E) :
    shift h l r (m x y) = m (shift h l r x) (shift h l r y) := by
  have u := congrArg Prod.fst (shift_pair h l r x)
  have v := congrArg Prod.snd (shift_pair h l r y)
  apply h.chart.injective
  rw [shift_pair,h.chart_mix,row_mix h,col_mix h]
  exact Prod.ext u.symm v.symm

def bring (x y : E) := shift h (Equiv.swap (h.roles.row x) (h.roles.row y))
  (Equiv.swap (h.roles.col x) (h.roles.col y))

theorem bring_to (x y : E) : bring h x y x = y := by
  apply h.chart.injective
  rw [bring,shift_pair,Equiv.swap_apply_left,Equiv.swap_apply_left,h.chart_eq]

theorem swap_fixed {X : Type*} [DecidableEq X] {i j k : X} (u : (k = i ↔ k = j)) :
    Equiv.swap i j k = k := by
  by_cases w : k = i
  · rw [w,Equiv.swap_apply_left]
    exact (u.mp w).symm.trans w
  exact Equiv.swap_apply_of_ne_of_ne w (mt u.mpr w)

theorem bring_fixes (u : h.roles.row o = h.roles.row x ↔ h.roles.row o = h.roles.row y)
    (v : h.roles.col o = h.roles.col x ↔ h.roles.col o = h.roles.col y) :
    bring h x y o = o := by
  apply h.chart.injective
  rw [bring,shift_pair,swap_fixed u,swap_fixed v,h.chart_eq]

variable [Fintype E] {T : (E → ℂ) →ₗ[ℂ] (E → ℂ)} {w : E → ℂ}

include h

theorem rename_keeps (p : Equiv.Perm E) (b :
    (∀ x y, p (m x y) = m (p x) (p y)) ∨
    (∀ x y, p (m x y) = m (p y) (p x))) :
    Keeps (accepted (returned N)) (rename p) := by
  apply ((closed h).preserves_iff (rename p)).mpr
  intro z
  rw [returned_eq,returned_eq]
  symm
  apply Fintype.sum_equiv (p.prodCongr p)
  rintro ⟨x,y⟩
  change signal N z x y * conj (z x * z y) =
    signal N (rename p z) (p x) (p y) * conj (rename p z (p x) * rename p z (p y))
  rw [h.signal_eq,h.signal_eq,rename_at,rename_at]
  rcases b with f|f
  · rw [← f,← f,rename_at,rename_at]
  rw [← f,← f,rename_at,rename_at,mul_comm (z (m y x))]

theorem bring_keeps (x y : E) : Keeps (accepted (returned N)) (rename (bring h x y)) :=
  rename_keeps h _ (.inl (shift_product h _ _))

theorem separate (o : E) (n : x ≠ y) :
    ∃ r : E → ℂ, UnitWeights r ∧ Keeps (accepted (returned N)) (multiply r) ∧
      r o = 1 ∧ r x ≠ r y := by
  by_cases d : h.roles.row x = h.roles.row y
  · have f : h.roles.col x ≠ h.roles.col y :=
      fun a => n (h.roles.separates (Prod.ext d a))
    obtain ⟨r,g,k,t⟩ := distinguish (h.roles.col o) f
    have b := phases h (fun _ => 1) r (fun _ => normSq_one) g
    simp only [one_mul] at b
    exact ⟨_,fun _ => g _,b,k,t⟩
  obtain ⟨r,g,k,t⟩ := distinguish (h.roles.row o) d
  have b := phases h r (fun _ => 1) g (fun _ => normSq_one)
  simp only [mul_one] at b
  exact ⟨_,fun _ => g _,b,k,t⟩

theorem Based.diagonal (b : Based (accepted (returned N)) (point o) T) :
    ∃ w, T = multiply w := by
  have zero {i j : E} (u : i ≠ j) : T (point i) j = 0 := by
    obtain ⟨r,g,k,f,t⟩ := separate h o u
    have at_o : diagonalEquiv r g (point o) = point o := by
      change multiply r (point o) = _
      rw [mult_point,f,one_smul]
    have v := b (diagonalEquiv r g) k at_o (point i)
    change T (multiply r (point i)) = multiply r (T (point i)) at v
    rw [mult_point,T.map_smul] at v
    exact by_contra fun ne => t (mul_right_cancel₀ ne (congrFun v j))
  let w := fun i => T (point i) i
  have on_point (x : E) : T (point x) = multiply w (point x) := by
    funext i
    rw [mult_at]
    by_cases d : x = i
    · subst i
      rw [point_self,mul_one]
    rw [zero d,show point x i = 0 from if_neg (show i ∉ ({x} : Set E) from Ne.symm d),mul_zero]
  refine ⟨w,LinearMap.ext fun z => ?_⟩
  rw [← probe_sum z,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [T.map_smul,LinearMap.map_smul]
    exact congrArg (z i • ·) (on_point i)

omit h [Fintype E] in
theorem invariant_weight (p : Equiv.Perm E)
    (g : ∀ z, multiply w (rename p z) = rename p (multiply w z)) (x : E) :
    w (p x) = w x := by
  have t := congrFun (g (point x)) (p x)
  rwa [mult_at,rename_at,rename_at,mult_at,point_self,mul_one,mul_one] at t

theorem Based.same (b : Based (accepted (returned N)) (point o) (multiply w))
    (u : h.roles.row o = h.roles.row x ↔ h.roles.row o = h.roles.row y)
    (v : h.roles.col o = h.roles.col x ↔ h.roles.col o = h.roles.col y) :
    w x = w y := by
  have f : rename (bring h x y) (point o) = point o := by
    rw [rename_point,bring_fixes h u v]
  have e := invariant_weight _ (b _ (bring_keeps h x y) f) x
  rwa [bring_to,eq_comm] at e

/-- No preferred relative linear motion of an unmarked system.
No invertibility, continuity or group law for T is assumed. -/
theorem central_iff [Nonempty E] :
    Central (accepted (returned N)) T ↔ ∃ a : ℂ, ∀ z, T z = a • z := by
  constructor
  · intro g
    let o := Classical.arbitrary E
    obtain ⟨w,rfl⟩ := Based.diagonal h (o := o) (fun e k _ => g e k)
    refine ⟨w o,fun z => ?_⟩
    funext x
    have d := invariant_weight _ (g _ (bring_keeps h o x)) o
    rw [bring_to] at d
    rw [mult_at,d,Pi.smul_apply,smul_eq_mul]
  rintro ⟨a,u⟩ e _ z
  rw [u,u,e.map_smul]

#print axioms rename_keeps
#print axioms separate
#print axioms Based.diagonal
#print axioms Based.same
#print axioms central_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Motion
