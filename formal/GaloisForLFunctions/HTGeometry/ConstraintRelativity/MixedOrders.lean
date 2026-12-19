import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ThreeSiteFamily

/-!
# Pure orders, leading terms and mixed orders

The three sites at 0, 1 and 2 + r t have identical leading spaces
for every r. For all nonzero r their pure levels also agree. A
single admissibility test using two orders recovers r exactly.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

namespace ThreeSites
open Configuration Configuration.Pairs Filtration


variable {r s : ℚ} {b : Tuple} {a : Index → ℚ}

def diff (b : Tuple) (i : Index) (j : ℕ) := row ℚ 4 j (b i - b 0)

def Conditions (b : Tuple) (r : ℚ) :=
  diff b 1 0 = 0 ∧ diff b 1 1 = 0 ∧ diff b 2 0 = 0 ∧ diff b 2 1 = 0 ∧
  diff b 2 2 = diff b 1 2 + diff b 1 2 ∧
  diff b 2 3 = diff b 1 3 + diff b 1 3 + r * diff b 1 2

theorem expand {x y : R} (h : x ∈ J) :
    y = rPoint r * x ↔ row ℚ 4 0 y = 0 ∧ row ℚ 4 1 y = 0 ∧
      row ℚ 4 2 y = row ℚ 4 2 x + row ℚ 4 2 x ∧
      row ℚ 4 3 y = row ℚ 4 3 x + row ℚ 4 3 x + r * row ℚ 4 2 x := by
  have h0 := mem_J.mp h 0 (by decide) (by decide)
  have h1 := mem_J.mp h 1 (by decide) (by decide)
  have he0 : row ℚ 4 0 (rPoint r * x) = 0 := by
    rw [formula,map_add,map_add,map_smul,t,row_shift_zero ℚ (by decide),h0,smul_zero,
      add_zero,add_zero]
  have hp (j : ℕ) (hj : j+1 < 4) :
      row ℚ 4 (j+1) (rPoint r * x) =
        row ℚ 4 (j+1) x + row ℚ 4 (j+1) x + r * row ℚ 4 j x := by
    rw [formula,map_add,map_add,map_smul,t,row_shift ℚ hj,smul_eq_mul]
  have he1 := hp 0 (by decide)
  have he2 := hp 1 (by decide)
  rw [h0,h1,mul_zero,add_zero,add_zero] at he1
  rw [h1,mul_zero,add_zero] at he2
  constructor
  · rintro rfl
    exact ⟨he0,he1,he2,hp 2 (by decide)⟩
  · rintro ⟨hy0,hy1,hy2,hy3⟩
    apply equal ℚ
    intro j hj
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj' with rfl|rfl|rfl|rfl
    · exact hy0.trans he0.symm
    · exact hy1.trans he1.symm
    · exact hy2.trans he2.symm
    · exact hy3.trans (hp 2 (by decide)).symm

theorem belongs : b ∈ modelQ r ↔ Conditions b r := by
  rw [three]
  constructor
  · rintro ⟨h,he⟩
    exact ⟨mem_J.mp h _ (by decide) (by decide),mem_J.mp h _ (by decide) (by decide),
      (expand h).mp he⟩
  · rintro ⟨h0,h1,h⟩
    have hm : b 1-b 0 ∈ J := by
      apply mem_J.mpr
      intro j hj _
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact h0
      · exact h1
    exact ⟨hm,(expand hm).mpr h⟩

theorem independent_pure (hr : r ≠ 0) (hs : s ≠ 0) (a : Index → ℚ) (j : ℕ) :
    mono 4 j a ∈ modelQ r ↔ mono 4 j a ∈ modelQ s := by
  rw [belongs,belongs]
  by_cases hj : j = 2
  · subst j
    have he (i : Index) : diff (mono 4 2 a) i 3 = 0 := by
      rw [diff,map_sub,mono,mono,row_mon ℚ (by decide),row_mon ℚ (by decide),
        if_neg (by decide),if_neg (by decide),sub_zero]
    simp only [Conditions,he,zero_add,zero_eq_mul,hr,hs,false_or]
  · have he : diff (mono 4 j a) 1 2 = 0 := by
      rw [diff,map_sub,mono,mono,row_mon ℚ (by decide),row_mon ℚ (by decide),
        if_neg (Ne.symm hj),if_neg (Ne.symm hj),sub_zero]
    simp only [Conditions,he,mul_zero]

def target (r : ℚ) : Tuple := ![0,t^2,rPoint r * t^2]

theorem identifies (r s : ℚ) : target r ∈ modelQ s ↔ r = s := by
  rw [three]
  change t^2-0 ∈ J ∧ rPoint r * t^2-0 = rPoint s * (t^2-0) ↔ _
  rw [sub_zero,sub_zero]
  have hj : t^2 ∈ J := mem_J.mpr ((order_shift ℚ 4).pow 2)
  rw [and_iff_right hj]
  constructor
  · intro he
    have h := congrArg (row ℚ 4 3) he
    rw [formula,formula s,t,← pow_succ',variable_power 3,map_add,map_add _ _ (s • _),
      map_smul,map_smul,row_mon ℚ (by decide),if_pos rfl,smul_eq_mul,smul_eq_mul,
      mul_one,mul_one] at h
    exact add_left_cancel h
  · rintro rfl
    rfl

/-- Transport a reading without changing any coefficient through
its first nonzero order. -/
theorem same_leading {m : ℕ} (hr : b ∈ modelQ r) (hb : ∀ i, Order ℚ m (b i)) (s : ℚ) :
    ∃ a ∈ modelQ s, ∀ i, Order ℚ (m+1) (a i - b i) := by
  obtain ⟨hJ,he⟩ := three.mp hr
  let d : J := ⟨_,hJ⟩
  refine ⟨value (vector s) (b 0) d,⟨b 0,d,rfl⟩,?_⟩
  have h := normal s
  have he0 := first h.1 (b 0) d
  have he1 : value (vector s) (b 0) d 1 = b 1 := by
    rw [second h.2.1];exact add_sub_cancel _ _
  have he2 : value (vector s) (b 0) d 2 - b 2 = (s-r) • (t*(b 1-b 0)) := by
    rw [at_two,show d.val = b 1-b 0 from rfl,
      show ∀ a : R, b 0 + a - b 2 = a - (b 2-b 0) from fun a => by abel,he,
      formula,formula r,add_sub_add_left_eq_sub,sub_smul]
  have h0 : Order ℚ (m+1) (0 : R) := fun _ _ _ => map_zero _
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl|rfl|rfl
  · rw [he0,sub_self];exact h0
  · rw [he1,sub_self];exact h0
  · rw [he2]
    rw [Nat.add_comm m]
    exact ((order_shift ℚ 4).mul ((hb 1).sub (hb 0))).smul _

theorem ring_size : finrank ℚ R = 4 := by
  let E : R →ₗ[ℚ] (Fin 4 → ℚ) := LinearMap.pi fun i => row ℚ 4 i.val
  have h : Function.Bijective E := by
    constructor
    · intro a b he
      exact equal ℚ fun i hi => congrFun he ⟨i,hi⟩
    · intro f
      let g := fun i => if hi : i < 4 then f ⟨i,hi⟩ else 0
      refine ⟨assemble 4 g,funext fun i => ?_⟩
      exact (row_assemble ℚ i.isLt g).trans (dif_pos i.isLt)
  rw [(LinearEquiv.ofBijective E h).finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem ideal_size : finrank ℚ J = 2 := by
  let E : J →ₗ[ℚ] ℚ × ℚ := {
    toFun a := (row ℚ 4 2 a.val,row ℚ 4 3 a.val)
    map_add' a b := Prod.ext (map_add _ a.val b.val) (map_add _ a.val b.val)
    map_smul' c a := Prod.ext (map_smul _ c a.val) (map_smul _ c a.val) }
  have h : Function.Bijective E := by
    constructor
    · intro a b he
      apply Subtype.ext
      apply equal ℚ
      intro i hi
      by_cases h2 : i < 2
      · exact (mem_J.mp a.property i h2 hi).trans (mem_J.mp b.property i h2 hi).symm
      rcases (show i = 2 ∨ i = 3 by omega) with rfl|rfl
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
    · rintro ⟨x,y⟩
      have hj : mon 4 2 x + mon 4 3 y ∈ J := by
        apply mem_J.mpr
        exact (order_mon ℚ 4 2 x).add fun j hj h => order_mon ℚ 4 3 y j (by omega) h
      refine ⟨⟨_,hj⟩,Prod.ext ?_ ?_⟩
      · change row ℚ 4 2 (mon 4 2 x + mon 4 3 y) = x
        rw [map_add,row_mon ℚ (by decide),row_mon ℚ (by decide),if_pos rfl,if_neg (by decide),add_zero]
      · change row ℚ 4 3 (mon 4 2 x + mon 4 3 y) = y
        rw [map_add,row_mon ℚ (by decide),row_mon ℚ (by decide),if_neg (by decide),if_pos rfl,zero_add]
  rw [(LinearEquiv.ofBijective E h).finrank_eq,Module.finrank_prod,Module.finrank_self]

theorem size (r : ℚ) : finrank ℚ (modelQ r) = 6 := by
  haveI : FiniteDimensional ℚ R := finite_jet ℚ 4
  have h := (at_minimum ℚ (pairs r) (show (0 : Index) ≠ 1 by decide)).mpr (two_sites r (by decide))
  rw [ring_size,ideal_size] at h
  exact h

end ThreeSites

end
end HTGeometry.ConstraintRelativity.Detector.Jets
