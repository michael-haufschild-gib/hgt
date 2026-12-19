import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetPairing

/-!
# Successive detections on a filtered polynomial law

For coefficient spaces given by repeated powers of a unital
subspace, two consecutive forbidden coefficients have exact minimum
costs. The difference is the size of the terminal hyperplane.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}
variable {ℓ : Dual k D} {p : D} {V : Submodule k D}
variable (hd : 0 < d) (hV : (1 : D) ∈ V) (hW : V^d ≤ LinearMap.ker ℓ) (hp : ℓ p = 1)

/-- Read the scalar constant coefficient using a fixed normalization. -/
def base (a : law hd hV hW) (p : D) := ℓ (row k (2*d+2) 0 a.val * p)

include hp in
theorem scalar_zero (a : law hd hV hW) :
    row k (2*d+2) 0 a.val = base hd hV hW a p • (1 : D) := by
  have h := member hd hV hW a 0 (by omega)
  rw [flag_zero V ℓ hd,Submodule.one_eq_span] at h
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  rw [base,← hc,smul_mul_assoc,one_mul,map_smul,hp,smul_eq_mul,mul_one]

include hp in
theorem base_one : base hd hV hW 1 p = 1 := by
  rw [base,Subalgebra.coe_one,← mon_unit,row_mon k (by omega),if_pos rfl,one_mul,hp]

def residue : law hd hV hW →ₐ[k] k where
  toFun a := base hd hV hW a p
  map_one' := base_one hd hV hW hp
  map_mul' a b := by
    change ℓ (row k (2*d+2) 0 (a.val*b.val) * p) = _
    rw [row_mul_zero k (by omega),scalar_zero hd hV hW hp a,smul_mul_assoc,
      one_mul,smul_mul_assoc,map_smul,smul_eq_mul]
    rfl
  map_zero' := by rw [base,Subalgebra.coe_zero,map_zero,zero_mul,map_zero]
  map_add' a b := by rw [base,Subalgebra.coe_add,map_add,add_mul,map_add];rfl
  commutes' c := by
    change ℓ (row k (2*d+2) 0 ((algebraMap k (law hd hV hW)) c).val * p) = c
    rw [Algebra.algebraMap_eq_smul_one,Subalgebra.coe_smul,map_smul,smul_mul_assoc,
      map_smul,smul_eq_mul]
    change c * base hd hV hW 1 p = c
    rw [base_one hd hV hW hp,mul_one]

theorem residue_iff (a : law hd hV hW) :
    residue hd hV hW hp a = 0 ↔ row k (2*d+2) 0 a.val = 0 := by
  change base hd hV hW a p = 0 ↔ _
  constructor
  · intro h
    rw [scalar_zero hd hV hW hp,h,zero_smul]
  · intro h
    rw [base,h,zero_mul,map_zero]

theorem no_residue : residue hd hV hW hp (shift hd hV hW) = 0 := by
  rw [residue_iff]
  change row k (2*d+2) 0 (truncatedRoot D (2*d+2)) = 0
  rw [← mon_shift,row_mon k (by omega),if_neg (by decide)]

def topMark (d : ℕ) (p : D) := mon (2*d+2) (2*d+1) p
def prior (d : ℕ) (p : D) := mon (2*d+2) (2*d) p

theorem next_order (p : D) : (shift hd hV hW).val * prior d p = topMark d p :=
  shift_mon p _ _

include hp in
theorem excluded : topMark d p ∉ law hd hV hW := by
  rw [topMark,high hd hV hW (by omega) (by omega),hp]
  exact one_ne_zero

theorem acts (a : law hd hV hW) :
    a.val * topMark d p = residue hd hV hW hp a • topMark d p := by
  rw [topMark,mul_last k,scalar_zero hd hV hW hp,smul_mul_assoc,one_mul,mon_smul]
  rfl

def previous : Subalgebra k (Jet D (2*d+2)) :=
  coarse (nil (no_residue hd hV hW hp) (acts hd hV hW hp) (next_order hd hV hW p))
    (acts hd hV hW hp)

theorem boundary (a : Jet D (2*d+2)) (h : (shift hd hV hW).val * a = 0) :
    a ∈ previous hd hV hW hp := by
  rw [final_row k (show truncatedRoot D (2*d+2) * a = 0 from h)]
  exact layer_last hp (A := law hd hV hW) (fun u =>
    (high hd hV hW (i := 2*d+1) (by omega) (by omega) u).mpr) _

theorem reaches (hℓ : Pairs ℓ) :
    Reaches (residue hd hV hW hp) (shift hd hV hW) (topMark d p) := by
  intro I hi hn
  obtain ⟨u,hu,he⟩ := hits hℓ hi hn
  let a : law hd hV hW := ⟨prior d (u-ℓ u • p),
    (high hd hV hW (i := 2*d) le_rfl (by omega) _).mpr (remainder hp u)⟩
  refine ⟨a,ℓ u,?_,hu,?_⟩
  · rw [residue_iff]
    change row k (2*d+2) 0 (mon (2*d+2) (2*d) (u-ℓ u • p)) = 0
    rw [row_mon k (by omega),if_neg (by omega)]
  · change (shift hd hV hW).val * prior d (u-ℓ u • p) + ℓ u • topMark d p ∈ I
    rw [next_order,topMark,topMark,split_last]
    exact he

/-- Total dimension before the two terminal rows. -/
def volume (V : Submodule k D) (d : ℕ) : ℕ :=
  2 * ∑ j ∈ Finset.range d, finrank k ↥(V^j : Submodule k D)

theorem volume_succ (V : Submodule k D) (d : ℕ) :
    volume V (d+1) = volume V d + 2 * finrank k ↥(V^d : Submodule k D) := by
  rw [volume,volume,Finset.sum_range_succ,mul_add]

theorem sum_pairs (f : ℕ → ℕ) (d : ℕ) :
    ∑ i ∈ Finset.range (2*d), f (i/2) = 2 * ∑ i ∈ Finset.range d, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      show (2*d)/2 = d by omega,show (2*d+1)/2 = d by omega,Finset.sum_range_succ f d]
    omega

variable [FiniteDimensional k D]

theorem law_size :
    finrank k (law hd hV hW) = volume V d + 2 * finrank k (LinearMap.ker ℓ) := by
  change finrank k (space (2*d+2) (flag V ℓ d)) = _
  have he : ∑ i ∈ Finset.range (2*d), finrank k (flag V ℓ d i) = volume V d := by
    rw [volume,← sum_pairs (fun j => finrank k ↥(V^j : Submodule k D))]
    exact Finset.sum_congr rfl fun i hi => by rw [flag_low V ℓ (Finset.mem_range.mp hi)]
  rw [space_size,Finset.sum_range_succ,Finset.sum_range_succ,he,
    flag_top V ℓ le_rfl,flag_top V ℓ (by omega)]
  omega

include hp in
theorem hyperplane : finrank k (LinearMap.ker ℓ) + 1 = finrank k D := by
  have hs : Function.Surjective ℓ := by
    exact fun c => ⟨c • p,by rw [map_smul,hp,smul_eq_mul,mul_one]⟩
  have he := ℓ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,add_comm] at he
  exact he

def last : LinearMap.ker (LinearMap.mul k (law hd hV hW) (shift hd hV hW)) ≃ₗ[k]
    LinearMap.ker ℓ where
  toFun a := ⟨row k (2*d+2) (2*d+1) a.val.val,by
    have h := member hd hV hW a.val (2*d+1) (by omega)
    rwa [flag_top V ℓ (by omega)] at h⟩
  invFun u := ⟨⟨topMark d u.val,
    (high hd hV hW (i := 2*d+1) (by omega) (by omega) _).mpr u.property⟩,by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change truncatedRoot D (2*d+2) * mon (2*d+2) (2*d+1) u.val = 0
    rw [shift_mon,mon_last le_rfl]⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    have h : truncatedRoot D (2*d+2) * a.val.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp a.property)
    exact (final_row k h).symm
  right_inv a := by
    apply Subtype.ext
    change row k (2*d+2) (2*d+1) (topMark d a.val) = a.val
    rw [topMark,row_mon k (by omega),if_pos rfl]
  map_add' a b := Subtype.ext (map_add (row k (2*d+2) (2*d+1)) a.val.val b.val.val)
  map_smul' c a := Subtype.ext (map_smul (row k (2*d+2) (2*d+1)) c a.val.val)

theorem shift_rank :
    finrank k (LinearMap.range (LinearMap.mul k (law hd hV hW) (shift hd hV hW))) =
      volume V d + finrank k (LinearMap.ker ℓ) := by
  haveI := finite_jet (D := D) k (2*d+2)
  have h := (LinearMap.mul k (law hd hV hW) (shift hd hV hW)).finrank_range_add_finrank_ker
  rw [(last hd hV hW).finrank_eq,law_size] at h
  omega

theorem costs (hℓ : Pairs ℓ) :
    (∀ n, retains (action (previous hd hV hW hp)) (previous hd hV hW hp).toSubmodule
      (prior d p) n ↔ volume V d + finrank k (LinearMap.ker ℓ) ≤ n) ∧
    (∀ L : Refinements (law hd hV hW) (topMark d p), ∀ n,
      retains (action L.val) L.val.toSubmodule (topMark d p) n ↔
      volume V d + 2 * finrank k (LinearMap.ker ℓ) ≤ n) := by
  haveI := finite_jet (D := D) k (2*d+2)
  have hx := no_residue hd hV hW hp
  have ha := acts hd hV hW hp
  have hb := next_order hd hV hW p
  have hr := reaches hd hV hW hp hℓ
  have hδ := excluded hd hV hW hp
  constructor
  · intro n
    rw [earlier hδ (Y := previous hd hV hW hp) rfl (killed hx ha) hb
      (boundary hd hV hW hp) hr.drop,shift_rank]
  · intro L n
    rw [full_refinement hδ hx (nil hx ha hb) ha hr L n,
      (same_size hδ (nil hx ha hb) ha L).2,law_size]

end
end HTGeometry.ConstraintRelativity.Detector.Jets
