import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.SpanningDensity.FixedHorizon.CutMoments
import GaloisForLFunctions.HTGeometry.HilbertSchmidtOperatorBound
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Opposite filters for normalized trace overlap

Replacing two vectors by opposite linear tilts of a common
involution multiplies their pairing by a fixed scalar. Products
therefore give exponential tests, provided both tilted norms
can be controlled. -/

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
noncomputable section
open GaloisForLFunctions.RHTower
open SpanningDensity.FixedHorizon
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]

abbrev Mat (I : Type) := Matrix I I ℂ

def size (U : Mat I) := ‖choiVector U‖

def vector : Mat I →L[ℂ] EuclideanSpace ℂ (I × I) :=
  let f : Mat I →ₗ[ℂ] EuclideanSpace ℂ (I × I) :=
    { toFun := choiVector
      map_add' := by intro U V; ext i; simp [choiVector,add_div]
      map_smul' := by intro z U; ext i; simp [choiVector,mul_div_assoc] }
  f.toContinuousLinearMap

omit [Nonempty I] in
private theorem vector_eq (U : Mat I) : vector U = choiVector U := rfl

omit [Nonempty I] in
theorem size_hs (U : Mat I) :
    size U=(Real.sqrt (Fintype.card I))⁻¹ * hsNorm U := by
  have h : choiVector U=((Real.sqrt (Fintype.card I):ℂ)⁻¹) • matVec U := by
    ext i
    simp [choiVector,matVec,div_eq_mul_inv,mul_comm]
  rw [size,h,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),hsNorm]

omit [DecidableEq I] [Nonempty I] in
theorem size_nonneg (U : Mat I) : 0 ≤ size U := norm_nonneg _

omit [Nonempty I] in
theorem size_add (A B : Mat I) : size (A+B) ≤ size A+size B := by
  change ‖vector (A+B)‖ ≤ ‖vector A‖ + ‖vector B‖
  rw [map_add]
  exact norm_add_le _ _

omit [Nonempty I] in
theorem size_smul (z : ℂ) (A : Mat I) : size (z • A) = ‖z‖ * size A := by
  change ‖vector (z • A)‖ = ‖z‖ * ‖vector A‖
  rw [map_smul,norm_smul]

omit [Nonempty I] in
theorem size_mul (P A B : Mat I) :
    size (P*A*B) ≤ ‖P‖*size A*‖B‖ := by
  have h := (hsNorm_mul_le' (P*A) B).trans
    (mul_le_mul_of_nonneg_right (hsNorm_mul_le P A) (norm_nonneg B))
  rw [size_hs,size_hs]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Real.sqrt (Fintype.card I))⁻¹)).trans_eq
    (by ring)

theorem size_left {U : Mat I} (hU : U ∈ unitary _) (A : Mat I) :
    size (U*A)=size A := by
  have h : (U*A)ᴴ*(U*A)=Aᴴ*A := by
    rw [Matrix.conjTranspose_mul,mul_assoc,←mul_assoc Uᴴ U,
      show Uᴴ*U=1 from hU.1,one_mul]
  have hu : inner ℂ (choiVector (U*A)) (choiVector (U*A))=inner ℂ (choiVector A) (choiVector A) := by
    rw [inner_choiVector Fintype.card_pos,inner_choiVector Fintype.card_pos,h]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hu
  have he : size (U*A)^2 = size A^2 := by unfold size; exact_mod_cast hu
  nlinarith only [he,size_nonneg (U*A),size_nonneg A]

def Spin (P : Mat I) := P.IsHermitian ∧ P*P=1

theorem Spin.unitary {P : Mat I} (hP : Spin P) : P ∈ unitary (Mat I) :=
  ⟨by rw [Matrix.star_eq_conjTranspose,hP.1.eq,hP.2],
    by rw [Matrix.star_eq_conjTranspose,hP.1.eq,hP.2]⟩

theorem Spin.contract {P : Mat I} (hP : Spin P) : ‖P‖ ≤ 1 := by
  have h := CStarRing.norm_mem_unitary_mul (1 : Mat I) hP.unitary
  rw [mul_one,norm_one] at h
  exact h.le

def tilt (a : ℝ) (P B A : Mat I) := A+(a:ℂ) • (P*A*B)

def stack (a : ℝ) (P B : J → Mat I) : List J → Mat I → Mat I
  | [], A => A
  | i::l, A => stack a P B l (tilt a (P i) (B i) A)

variable (a : ℝ) (P B : J → Mat I)

omit [Nonempty I] in
theorem stack_add (l : List J) (U V : Mat I) :
    stack a P B l (U+V)=stack a P B l U+stack a P B l V := by
  induction l generalizing U V with
  | nil => rfl
  | cons i l ih =>
    rw [stack,stack,stack,←ih]
    congr 1
    simp only [tilt,mul_add,add_mul,smul_add]
    abel

omit [Nonempty I] in
theorem stack_smul (l : List J) (z : ℂ) (A : Mat I) :
    stack a P B l (z • A)=z • stack a P B l A := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    rw [stack,stack,←ih]
    congr 1
    rw [tilt,tilt,smul_add,mul_smul_comm,smul_mul_assoc,smul_comm (a:ℂ)]

omit [Nonempty I] in
theorem stack_slide (l : List J) (X Y A : Mat I)
    (hx : ∀ i ∈ l, Commute X (P i)) (hy : ∀ i ∈ l, Commute Y (B i)) :
    stack a P B l (X*A*Y)=X*stack a P B l A*Y := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    rw [stack,stack,←ih _ (fun j hj => hx j (List.mem_cons_of_mem _ hj))
      (fun j hj => hy j (List.mem_cons_of_mem _ hj))]
    congr 1
    rw [tilt,tilt,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
    have hh := (hx i (by simp)).eq
    have hg := (hy i (by simp)).eq
    rw [←mul_assoc (P i) (X*A) Y,←mul_assoc (P i) X A,←hh]
    simp only [mul_assoc,hg]

omit [Nonempty I] in
theorem commute_head (i : J) (l : List J) (A : Mat I)
    (hp : ∀ j ∈ l, Commute (P i) (P j)) (hb : ∀ j ∈ l, Commute (B i) (B j)) :
    stack a P B (i::l) A=tilt a (P i) (B i) (stack a P B l A) := by
  rw [stack,tilt,stack_add,stack_smul,stack_slide _ _ _ _ _ _ _ hp hb]
  rfl

theorem inner_pair {X Y : Mat I} (hx : Spin X) (hy : Spin Y) (U V : Mat I) :
    inner ℂ (choiVector (tilt (-a) X Y U)) (choiVector (tilt a X Y V)) =
      ((1-a^2:ℝ):ℂ) * inner ℂ (choiVector U) (choiVector V) := by
  have h : inner ℂ (choiVector (X*U*Y)) (choiVector (X*V*Y)) =
      inner ℂ (choiVector U) (choiVector V) := by
    rw [choi_test_transfer _ _ _ _ hx.1 hy.1,
      ←mul_assoc X (X*V) Y,←mul_assoc X X V,hx.2,one_mul,mul_assoc V Y Y,hy.2,mul_one]
  have hv (b : ℝ) (A : Mat I) :
      choiVector (tilt b X Y A)=choiVector A+(b:ℂ) • choiVector (X*A*Y) := by
    simp only [←vector_eq,tilt,map_add,map_smul]
  rw [hv,hv,inner_add_left,inner_add_right,inner_smul_left,inner_add_right,inner_smul_right,
    inner_smul_right,h,choi_test_transfer _ _ _ _ hx.1 hy.1]
  simp only [Complex.conj_ofReal,Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow]
  ring

theorem pairing (l : List J) (hp : ∀ i ∈ l, Spin (P i)) (hb : ∀ i ∈ l, Spin (B i))
    (U V : Mat I) :
    (1-a^2)^l.length * ‖inner ℂ (choiVector U) (choiVector V)‖ ≤
      size (stack (-a) P B l U) * size (stack a P B l V) := by
  have h (l : List J) (hp : ∀ i ∈ l, Spin (P i)) (hb : ∀ i ∈ l, Spin (B i)) (U V : Mat I) :
      inner ℂ (choiVector (stack (-a) P B l U)) (choiVector (stack a P B l V)) =
        ((1-a^2:ℝ):ℂ)^l.length*inner ℂ (choiVector U) (choiVector V) := by
    induction l generalizing U V with
    | nil => rw [stack,stack,List.length_nil,pow_zero,one_mul]
    | cons i l ih =>
      rw [stack,stack,ih (fun j hj => hp _ (List.mem_cons_of_mem i hj))
        (fun j hj => hb _ (List.mem_cons_of_mem i hj)),inner_pair a (hp _ (by simp)) (hb _ (by simp)),
        List.length_cons,pow_succ,mul_assoc]
  apply le_trans _ (norm_inner_le_norm (𝕜:=ℂ) (choiVector (stack (-a) P B l U))
    (choiVector (stack a P B l V)))
  rw [h l hp hb, norm_mul,←Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

theorem tilt_sq {X Y : Mat I} (hx : Spin X) (hy : Spin Y) (U : Mat I) :
    size (tilt a X Y U)^2=(1+a^2)*size U^2+
      2*a*(inner ℂ (choiVector U) (choiVector (X*U*Y))).re := by
  let v := choiVector U
  let w := choiVector (X*U*Y)
  have hw : inner ℂ w w = inner ℂ v v := by
    rw [show w=choiVector (X*U*Y) from rfl,choi_test_transfer _ _ _ _ hx.1 hy.1,
      ←mul_assoc X (X*U) Y,←mul_assoc X X U,hx.2,one_mul,mul_assoc U Y Y,hy.2,mul_one]
  have he : inner ℂ w v = inner ℂ v w := choi_test_transfer _ _ _ _ hx.1 hy.1
  have hv : choiVector (tilt a X Y U)=v+(a:ℂ) • w := by
    simp only [v,w,←vector_eq,tilt,map_add,map_smul]
  have h : inner ℂ (choiVector (tilt a X Y U)) (choiVector (tilt a X Y U)) =
      ((1+a^2:ℝ):ℂ)*inner ℂ v v + 2*(a:ℂ)*inner ℂ v w := by
    rw [hv,inner_add_left,inner_add_right,inner_smul_left,inner_add_right,inner_smul_right,
      inner_smul_right,hw,he]
    simp only [Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
    ring
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    ←Complex.ofReal_pow,←Complex.ofReal_pow,←Complex.ofReal_mul,
    show 2*(a:ℂ)=((2*a:ℝ):ℂ) by push_cast; rfl] at h
  simpa only [Complex.ofReal_re,Complex.add_re,Complex.ofReal_mul_re,size,v,w] using
    congrArg Complex.re h

theorem pull (l : List J) {U : Mat I} (hU : U ∈ unitary _) (A : Mat I) :
    stack a P B l (U*A)=U*stack a (fun i => star U*P i*U) B l A := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    rw [stack,stack,←ih]
    congr 1
    rw [tilt,tilt,mul_add,mul_smul_comm]
    simp only [mul_assoc,←mul_assoc U (star U),show U*star U=1 from hU.2,one_mul]

theorem pulled_size (l : List J) {U : Mat I} (hU : U ∈ unitary _) :
    size (stack a P B l U)=size (stack a (fun i => star U*P i*U) B l 1) := by
  simpa only [mul_one,size_left hU] using congrArg size (pull a P B l hU 1)

theorem Spin.pull {U X : Mat I} (hx : Spin X) (hu : U ∈ unitary _) :
    Spin (star U*X*U) := by
  constructor
  · change (star U*X*U)ᴴ=_
    simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hx.1.eq,mul_assoc]
  have h₁ : star U*U=1 := hu.1
  have h₂ : U*star U=1 := hu.2
  simp only [mul_assoc,←mul_assoc U (star U),h₂,one_mul,←mul_assoc X X,hx.2,h₁]

theorem pull_commute {U X Y : Mat I} (hu : U ∈ unitary _) (h : Commute X Y) :
    Commute (star U*X*U) (star U*Y*U) := by
  show star U*X*U*(star U*Y*U)=star U*Y*U*(star U*X*U)
  simp only [mul_assoc,←mul_assoc U (star U),show U*star U=1 from hu.2,one_mul]
  rw [←mul_assoc X Y,←mul_assoc Y X,h.eq]

/-- A flip commuting with all measured outputs and all but one
input probe makes that one tilt orthogonal to its unfiltered term. -/
theorem flip_zero {Q X Y A : Mat I} (hq : Spin Q) (hx : Commute Q X)
    (hy : Q*Y=-(Y*Q)) (ha : Commute Q A) :
    inner ℂ (choiVector A) (choiVector (X*A*Y))=0 := by
  have ha' : Commute Q Aᴴ := by
    have hh := congrArg Matrix.conjTranspose ha.eq
    simp only [Matrix.conjTranspose_mul,hq.1.eq] at hh
    exact hh.symm
  rw [inner_choiVector Fintype.card_pos]
  let W := Aᴴ*(X*A*Y)
  have hw : Q*W=-(W*Q) := by
    unfold W
    rw [←mul_assoc,ha'.eq,mul_assoc,←mul_assoc Q (X*A),←mul_assoc Q X,hx.eq,
      mul_assoc X Q A,ha.eq,←mul_assoc X A Q,mul_assoc (X*A) Q Y,hy]
    simp only [mul_neg,mul_assoc]
  have ht : (Q*W*Q).trace=W.trace := by
    rw [Matrix.trace_mul_comm (Q*W) Q,←mul_assoc,hq.2,one_mul]
  rw [hw,neg_mul,mul_assoc,hq.2,mul_one,Matrix.trace_neg] at ht
  have hz : W.trace=0 := by linear_combination -ht / 2
  exact div_eq_zero_iff.mpr (Or.inl hz)

omit [Nonempty I] in
theorem commutes_stack (l : List J) {Q : Mat I}
    (hp : ∀ i ∈ l, Commute Q (P i)) (hb : ∀ i ∈ l, Commute Q (B i)) :
    Commute Q (stack a P B l 1) := by
  have h₁ := stack_slide a P B l Q 1 1 hp (fun _ _ => Commute.one_left _)
  have h₂ := stack_slide a P B l 1 Q 1 (fun _ _ => Commute.one_left _) hb
  rw [mul_one,mul_one,mul_one] at h₁
  rw [one_mul,one_mul,one_mul] at h₂
  exact h₁.symm.trans h₂

/-- Triangular absence makes the output of every binary test
a fair bit even after conditioning on the later tests. -/
theorem fair (Q : J → Mat I) (l : List J)
    (hi : ∀ i ∈ l, Spin (P i) ∧ Spin (B i) ∧ Spin (Q i) ∧
      Commute (Q i) (P i) ∧ Q i*B i=-(B i*Q i))
    (hj : l.Pairwise fun i j => Commute (P i) (P j) ∧ Commute (B i) (B j) ∧
      Commute (Q i) (P j) ∧ Commute (Q i) (B j)) :
    size (stack a P B l 1)^2=(1+a^2)^l.length := by
  induction l with
  | nil =>
    rw [stack,List.length_nil,pow_zero,size,
      norm_choiVector_eq_one Fintype.card_pos (by rw [Matrix.conjTranspose_one,one_mul]),one_pow]
  | cons i l ih =>
    obtain ⟨hx,hy,hq,hc,ha⟩ := hi i (by simp)
    obtain ⟨hf,hl⟩ := List.pairwise_cons.mp hj
    have hb := commutes_stack a P B l (Q:=Q i) (fun j h => (hf j h).2.2.1)
      (fun j h => (hf j h).2.2.2)
    rw [commute_head a P B i l _ (fun j h => (hf j h).1) (fun j h => (hf j h).2.1),
      tilt_sq a hx hy,flip_zero hq hc ha hb,Complex.zero_re,mul_zero,add_zero,
      ih (fun j h => hi j (List.mem_cons_of_mem i h)) hl,List.length_cons,pow_succ,mul_comm]

#print axioms pairing
#print axioms fair

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers.Products

/-! ## Relative change of a moving product of tests

The derivative of each output probe commutes with all other
outputs. Slide this differentiated probe out of the product.
Removing its original tilt loses at most a factor of two. -/
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
noncomputable section
open GaloisForLFunctions.RHTower
open SpanningDensity.FixedHorizon
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]

variable {a b s : ℝ} {P R : J → ℝ → Mat I} {B : J → Mat I}

omit [Nonempty I] in
theorem remove {U X Y : Mat I} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (ha : |a| ≤ 1/2) :
    size U ≤ 2 * size (tilt a X Y U) := by
  let D := (a:ℂ) • (X*U*Y)
  have he : U=tilt a X Y U+(-D) := by unfold D tilt; abel
  have hd : size (-D) ≤ (1/2:ℝ) * size U := by
    rw [show -D=(-↑a:ℂ) • (X*U*Y) by rw [neg_smul],size_smul,norm_neg,Complex.norm_real,
      Real.norm_eq_abs]
    refine mul_le_mul ha ((size_mul ..).trans ?_) (size_nonneg _) (by norm_num)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hx (size_nonneg U)) hy (norm_nonneg _)
      (by rw [one_mul];exact size_nonneg _)).trans_eq (by rw [one_mul,mul_one])
  have h := size_add (tilt a X Y U) (-D)
  rw [←he] at h
  linarith only [hd,h]

omit [Nonempty I] in
private theorem extra {U D X Y : Mat I} (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (ha : |a| ≤ 1/2)
    (hd : ‖D‖ ≤ b) :
    size ((a:ℂ) • (D*U*Y)) ≤ 2*b*size (tilt a X Y U) := by
  have hb := (norm_nonneg D).trans hd
  have hh : size (D*U*Y) ≤ b*size U := by
    apply (size_mul ..).trans
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hd (size_nonneg U)) hy (norm_nonneg _)
      (mul_nonneg hb (size_nonneg U))).trans_eq (mul_one _)
  rw [size_smul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ 1*(b*size U) := mul_le_mul (ha.trans (by norm_num)) hh (size_nonneg _) zero_le_one
    _ = b*size U := one_mul _
    _ ≤ b*(2*size (tilt a X Y U)) := mul_le_mul_of_nonneg_left (remove hx hy ha) hb
    _ = _ := by ring

def changeAlong (a : ℝ) (P : J → ℝ → Mat I) (B : J → Mat I)
    (l : List J) (A : ℝ → Mat I) (t : ℝ) :=
  stack a (fun i => P i t) B l (A t)

omit [Nonempty I] in
/-- Separate the derivative of the incident matrix from the
derivative of the tests. Only the latter incurs a relative cost. -/
theorem moving (ha : |a| ≤ 1/2) (l : List J)
    (hi : ∀ i ∈ l, HasDerivAt (P i) (R i s) s ∧ ‖P i s‖ ≤ 1 ∧ ‖B i‖ ≤ 1 ∧ ‖R i s‖ ≤ b)
    (hj : l.Pairwise fun i j => Commute (P i s) (P j s) ∧ Commute (R i s) (P j s) ∧
      Commute (B i) (B j))
    {A : ℝ → Mat I} {D : Mat I} (hA : HasDerivAt A D s) :
    ∃ E, HasDerivAt (changeAlong a P B l A) (E+stack a (fun i => P i s) B l D) s ∧
      size E ≤ l.length*(2*b)*size (changeAlong a P B l A s) := by
  induction l generalizing A D with
  | nil =>
    refine ⟨0,by simpa only [changeAlong,stack,zero_add] using hA,?_⟩
    simp only [List.length_nil,Nat.cast_zero,zero_mul,size,←vector_eq,map_zero,norm_zero,le_refl]
  | cons i l ih =>
    let X := fun j => P j s
    let Y := B i
    let V (t : ℝ) := tilt a (P i t) Y (A t)
    let D' := (a:ℂ) • (R i s*A s*Y)
    obtain ⟨hp,hx,hy,hb⟩ := hi i (by simp)
    obtain ⟨hf,hl⟩ := List.pairwise_cons.mp hj
    have hd : HasDerivAt V (D'+tilt a (X i) Y D) s := by
      have h := hA.fun_add (((hp.fun_mul hA).mul_const Y).const_smul (a:ℂ))
      change HasDerivAt V (D+(a:ℂ) • ((R i s*A s+X i*D)*Y)) s at h
      rw [show D'+tilt a (X i) Y D=D+(a:ℂ) • ((R i s*A s+X i*D)*Y) by
        rw [add_mul,smul_add];unfold D' tilt;abel]
      exact h
    obtain ⟨E,hE,hc⟩ := ih (fun j h => hi j (List.mem_cons_of_mem i h)) hl hd
    let T := stack a X B l
    let F := T D'
    refine ⟨E+F,?_,?_⟩
    · rw [stack_add,←add_assoc] at hE
      exact hE
    have hu : F=(a:ℂ) • (R i s*T (A s)*Y) := by
      unfold F T D'
      rw [stack_smul,stack_slide _ _ _ _ _ _ _ (fun j h => (hf j h).2.1)
        (fun j h => (hf j h).2.2)]
    have hq : size F ≤ 2*b*size (changeAlong a P B (i::l) A s) := by
      rw [hu,changeAlong,commute_head _ _ _ _ _ _ (fun j h => (hf j h).1)
        (fun j h => (hf j h).2.2)]
      exact extra hx hy ha hb
    apply (size_add E F).trans
    change size E ≤ l.length*(2*b)*size (changeAlong a P B (i::l) A s) at hc
    apply (add_le_add hc hq).trans_eq
    rw [List.length_cons,Nat.cast_succ]
    ring

omit [Nonempty I] in
theorem transport {t : ℝ} (ht : 0 ≤ t) (ha : |a| ≤ 1/2) (l : List J)
    (hi : ∀ u, ∀ i ∈ l, HasDerivAt (P i) (R i u) u ∧ ‖P i u‖ ≤ 1 ∧ ‖B i‖ ≤ 1 ∧ ‖R i u‖ ≤ b)
    (hj : ∀ u, l.Pairwise fun i j => Commute (P i u) (P j u) ∧ Commute (R i u) (P j u) ∧
      Commute (B i) (B j)) :
    size (stack a (fun i => P i t) B l 1) ≤
      size (stack a (fun i => P i 0) B l 1) * Real.exp (l.length*(2*b)*t) := by
  let f (s : ℝ) := changeAlong a P B l (fun _ => 1) s
  have hz (s : ℝ) : stack a (fun i => P i s) B l 0=0 := by
    simpa only [zero_smul] using stack_smul a (fun i => P i s) B l 0 0
  have h (s : ℝ) : ∃ E, HasDerivAt f E s ∧ size E ≤ l.length*(2*b)*size (f s) := by
    obtain ⟨E,hE,hn⟩ := moving ha l (hi s) (hj s) (hasDerivAt_const s (1:Mat I))
    rw [hz,add_zero] at hE
    exact ⟨E,hE,hn⟩
  choose E hE hn using h
  have hv (s : ℝ) : HasDerivAt (fun s => choiVector (f s)) (choiVector (E s)) s :=
    ((vector (I:=I)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hE s)
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le (a:=0) (b:=t)
    (f:=fun u => choiVector (f u)) (f':=fun u => choiVector (E u))
    (ε:=0) (K:=l.length*(2*b))
    (fun u _ => (hv u).continuousAt.continuousWithinAt)
    (fun u _ => (hv u).hasDerivWithinAt) le_rfl
    (fun u _ => (hn u).trans_eq (add_zero _).symm) t ⟨ht,le_rfl⟩
  rw [gronwallBound_ε0,sub_zero] at hh
  exact hh

#print axioms transport

end
end GaloisForLFunctions.HTGeometry.OrderedTransfers.Products
