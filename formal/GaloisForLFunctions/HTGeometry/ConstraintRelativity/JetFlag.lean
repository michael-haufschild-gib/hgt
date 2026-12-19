import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetCoefficients

/-!
# The first nonconstant row of a calibrated law

Let ℓ be a linear functional such that multiplication followed by ℓ
pairs the coefficient algebra nondegenerately with itself. Exactly
the scalars preserve its kernel. Thus when the last two rows of an
algebra are both this kernel, having the first power of the parameter
as a control leaves no room there for other independent coefficients.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

/-- Nondegeneracy of the bilinear form ℓ(ab). -/
def Pairs (ℓ : Dual k D) : Prop := ∀ a : D, a ≠ 0 → ∃ b : D, ℓ (a*b) ≠ 0

variable {ℓ : Dual k D} {p : D}

theorem stabilizer (hℓ : Pairs ℓ) (hp : ℓ p = 1) (a : D) :
    (∀ b, ℓ b = 0 → ℓ (a*b) = 0) ↔ a ∈ (1 : Submodule k D) := by
  rw [Submodule.one_eq_span,Submodule.mem_span_singleton]
  constructor
  · intro ha
    refine ⟨ℓ (a*p),?_⟩
    by_contra h
    obtain ⟨b,hb⟩ := hℓ _ (sub_ne_zero.mpr h)
    have he := ha (b - ℓ b • p) (by rw [map_sub,map_smul,hp,smul_eq_mul,mul_one,sub_self])
    rw [mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
    apply hb
    rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul,he,mul_comm,sub_self]
  · rintro ⟨c,rfl⟩ b hb
    rw [smul_mul_assoc,one_mul,map_smul,hb,smul_zero]

theorem near_top {u : Jet D (N+2)} (h0 : row k (N+2) 0 u = 0) (b c : D) :
    u * (mon (N+2) N b + mon (N+2) (N+1) c) =
      mon (N+2) (N+1) (row k (N+2) 1 u * b) := by
  rw [mul_add,mul_last k,h0,zero_mul,mon_zero,add_zero]
  conv_lhs => rw [← decompose k u,Finset.sum_mul]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)),mon_mul,Nat.one_add]
  intro i _ hi
  by_cases h : i = 0
  · rw [h,h0,mon_zero,zero_mul]
  · rw [mon_mul,mon_last (by omega)]

/-- Rigidity at the next-to-last coefficient allows arbitrary tilts
into the last coefficient. No splitting of the algebra is used. -/
theorem first_scalar (hℓ : Pairs ℓ) (hp : ℓ p = 1) {A : Subalgebra k (Jet D (N+2))}
    (hl : ∀ b, ℓ b = 0 → ∃ c, mon (N+2) N b + mon (N+2) (N+1) c ∈ A)
    (ht : ∀ b, mon (N+2) (N+1) b ∈ A → ℓ b = 0)
    {u : Jet D (N+2)} (hu : u ∈ A) (h0 : row k (N+2) 0 u = 0) :
    row k (N+2) 1 u ∈ (1 : Submodule k D) := by
  apply (stabilizer hℓ hp _).mp
  intro b hb
  obtain ⟨c,hc⟩ := hl b hb
  apply ht
  rw [← near_top h0 b c]
  exact A.mul_mem hu hc

variable {V : Submodule k D}

theorem powers (hV : (1 : D) ∈ V) (h : i ≤ j) : V^i ≤ V^j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    intro a ha
    rw [pow_succ V j]
    have hm := Submodule.mul_mem_mul (ih ha) hV
    rwa [mul_one] at hm

theorem under (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ) (h : i ≤ d) :
    V^i ≤ LinearMap.ker ℓ := (powers hV h).trans hW

/-- Duplicate every level, including the last hyperplane. -/
def flag (V : Submodule k D) (ℓ : Dual k D) (d i : ℕ) : Submodule k D :=
  if i < 2*d then V^(i/2) else LinearMap.ker ℓ

theorem in_flag (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ) (hi : i/2 ≤ d) :
    V^(i/2) ≤ flag V ℓ d i := by
  unfold flag
  split
  · exact le_rfl
  · exact under hV hW hi

theorem flag_zero (V : Submodule k D) (ℓ : Dual k D) (hd : 0 < d) :
    flag V ℓ d 0 = 1 := by
  rw [flag,if_pos (by omega),Nat.zero_div,pow_zero]

theorem flag_one (V : Submodule k D) (ℓ : Dual k D) (hd : 0 < d) :
    flag V ℓ d 1 = 1 := by
  rw [flag,if_pos (by omega),show 1/2 = 0 from rfl,pow_zero]

theorem flag_top (V : Submodule k D) (ℓ : Dual k D) (h : 2*d ≤ i) :
    flag V ℓ d i = LinearMap.ker ℓ := if_neg (not_lt.mpr h)

theorem flag_low (V : Submodule k D) (ℓ : Dual k D) (h : i < 2*d) :
    flag V ℓ d i = V^(i/2) := if_pos h

theorem scalar_mul {a b : D} {P : Submodule k D} (ha : a ∈ (1 : Submodule k D))
    (hb : b ∈ P) : a*b ∈ P := by
  rw [Submodule.one_eq_span] at ha
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
  rw [smul_mul_assoc,one_mul]
  exact P.smul_mem c hb

theorem flag_mul (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ)
    (h : i+j < 2*d+2) {a b : D} (ha : a ∈ flag V ℓ d i) (hb : b ∈ flag V ℓ d j) :
    a*b ∈ flag V ℓ d (i+j) := by
  by_cases hi : 2*d ≤ i
  · rw [flag_top V ℓ hi] at ha
    rw [flag_top V ℓ (by omega),mul_comm]
    have he : j = 0 ∨ j = 1 := by omega
    rcases he with rfl|rfl
    · rw [flag_zero V ℓ hd] at hb; exact scalar_mul hb ha
    · rw [flag_one V ℓ hd] at hb; exact scalar_mul hb ha
  by_cases hj : 2*d ≤ j
  · rw [flag_top V ℓ hj] at hb
    rw [flag_top V ℓ (by omega)]
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl|rfl
    · rw [flag_zero V ℓ hd] at ha; exact scalar_mul ha hb
    · rw [flag_one V ℓ hd] at ha; exact scalar_mul ha hb
  rw [flag_low V ℓ (by omega)] at ha hb
  apply in_flag hV hW (by omega)
  apply powers hV (by omega : i/2+j/2 ≤ (i+j)/2)
  rw [pow_add V]
  exact Submodule.mul_mem_mul ha hb

variable (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ)

include hd hV hW in
theorem closed {a b : Jet D (2*d+2)} (ha : a ∈ space (2*d+2) (flag V ℓ d))
    (hb : b ∈ space (2*d+2) (flag V ℓ d)) : a*b ∈ space (2*d+2) (flag V ℓ d) := by
  intro i hi
  rw [row_mul k hi]
  apply Submodule.sum_mem
  intro e he
  have h := Finset.mem_antidiagonal.mp he
  rw [← h]
  exact flag_mul hd hV hW (by omega) (ha e.1 (by omega)) (hb e.2 (by omega))

include hd in
theorem unit (V : Submodule k D) (ℓ : Dual k D) :
    1 ∈ space (2*d+2) (flag V ℓ d) := by
  rw [← mon_unit]
  apply mon_mem
  rw [flag_zero V ℓ hd]
  exact Submodule.one_le.mp le_rfl

/-- The joint law with a specified finite filtration and a last hyperplane. -/
def law : Subalgebra k (Jet D (2*d+2)) where
  carrier := space (2*d+2) (flag V ℓ d)
  mul_mem' := fun ha hb => closed hd hV hW ha hb
  one_mem' := unit hd V ℓ
  add_mem' := fun ha hb => (space (2*d+2) (flag V ℓ d)).add_mem ha hb
  zero_mem' := (space (2*d+2) (flag V ℓ d)).zero_mem
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (space (2*d+2) (flag V ℓ d)).smul_mem c (unit hd V ℓ)

theorem member (a : law hd hV hW) (i : ℕ) (hi : i < 2*d+2) :
    row k (2*d+2) i a.val ∈ flag V ℓ d i := a.property i hi

theorem low (a : law hd hV hW) (i : ℕ) (hi : i < 2*d) :
    row k (2*d+2) i a.val ∈ V^(i/2) := by
  rw [← flag_low V ℓ hi];exact member hd hV hW a _ (by omega)

theorem high {i : ℕ} (hi : 2*d ≤ i) (ht : i < 2*d+2) (u : D) :
    mon (2*d+2) i u ∈ law hd hV hW ↔ ℓ u = 0 := by
  constructor
  · intro h
    have he : row k (2*d+2) i (mon (2*d+2) i u) ∈ flag V ℓ d i := h i ht
    rw [row_mon k ht,if_pos rfl,flag_top V ℓ hi] at he
    exact he
  · intro h
    apply mon_mem (F := flag V ℓ d)
    rw [flag_top V ℓ hi];exact h

def shift : law hd hV hW :=
  ⟨truncatedRoot D (2*d+2),by
    rw [← mon_shift]
    apply mon_mem (F := flag V ℓ d)
    rw [flag_one V ℓ hd]
    exact Submodule.one_le.mp le_rfl⟩

end
end HTGeometry.ConstraintRelativity.Detector.Jets
