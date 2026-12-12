import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Two densities on a line of cells

If products on equal and adjacent cells all miss the product of
the means, a pair of cells gains a factor at least 1+1/q. -/

open Finset
namespace GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
noncomputable section
variable {q : ℕ}

def steps (i j : Fin q) := (i.val-j.val)+(j.val-i.val)

private theorem nearer {i j : Fin q} (h : i ≠ j) :
    ∃ l, steps i l ≤ 1 ∧ steps l j < steps i j := by
  by_cases he : i.val < j.val
  · exact ⟨⟨i.val+1,by omega⟩,by dsimp only [steps]; omega,by dsimp only [steps]; omega⟩
  · exact ⟨⟨i.val-1,by omega⟩,by dsimp only [steps]; omega,by dsimp only [steps]; omega⟩

/-- A single nonnegative charge per site bounds the rise between
arbitrary sites if it pays the incoming step from each neighbour. -/
private theorem path (f w : Fin q → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i j, steps i j ≤ 1 → f i-f j < w j) (a b : Fin q) :
    f a - f b ≤ ∑ l, w l := by
  let S (i) := univ.filter fun k => steps k b < steps i b
  let F (i) := f i - ∑ k ∈ S i, w k
  obtain ⟨i,_,hi⟩ := exists_max_image univ F ⟨a,mem_univ _⟩
  have he : i=b := by
    by_contra hn
    obtain ⟨l,hl,hd⟩ := nearer hn
    have hs : insert l (S l) ⊆ S i := by
      intro k hk
      rcases mem_insert.mp hk with rfl|hk
      · exact mem_filter.mpr ⟨mem_univ _,hd⟩
      · exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hk).2 hd⟩
    have ha := sum_le_sum_of_subset_of_nonneg (f:=w) hs (fun k _ _ => hw k)
    rw [sum_insert (by simp [S])] at ha
    have hx := hi l (mem_univ l)
    unfold F at hx
    linarith only [ha,hx,h i l hl]
  have hx := hi a (mem_univ a)
  unfold F at hx
  rw [he] at hx
  have hu := sum_le_sum_of_subset_of_nonneg (f:=w) (subset_univ (S a)) (fun k _ _ => hw k)
  have hb : 0 ≤ ∑ l ∈ S b, w l := sum_nonneg fun l _ => hw l
  linarith only [hx,hb,hu]

private theorem slack {u v h : ℝ} (hh : 0 ≤ h) (hu : u ≤ 1+h) (hv : v ≤ 1+h)
    (hp : u*v < 1) : u+v < 2+h^2 := by
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 1+h)
  have ht := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  nlinarith only [ht,hp,mul_nonneg (sq_nonneg h) hh]

def gain (q : ℕ) : ℝ := 1+1/(q:ℝ)

def charge (i j : Fin q) : ℝ := if 1 < steps i j then gain q else 1

theorem gain_one (q : ℕ) : 1 ≤ gain q :=
  le_add_of_nonneg_right (by positivity)

theorem charge_pos (i j : Fin q) : 0 < charge i j := by
  unfold charge
  split
  · exact one_pos.trans_le (gain_one q)
  · exact one_pos

private theorem extreme [NeZero q] {f : Fin q → ℝ} (h : ∑ i, f i = q) :
    ∃ a b, (∀ i, f i ≤ f a) ∧ 1 ≤ f a ∧ f b ≤ 1 := by
  have hsum : ∑ i, f i = ∑ _ : Fin q, (1:ℝ) := by
    rw [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  obtain ⟨a,_,ha⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_le_of_sum_le univ_nonempty hsum.le
  obtain ⟨c,hc,hc'⟩ := exists_le_of_sum_le univ_nonempty hsum.ge
  exact ⟨a,b,fun i => ha i (mem_univ i),hc'.trans (ha c hc),hb⟩

private theorem normalized [NeZero q] (f g : Fin q → ℝ)
    (hf : ∑ i, f i = q) (hg : ∑ i, g i = q) :
    ∃ i j, charge i j ≤ f i*g j := by
  obtain ⟨a,b,ha,hA,hb⟩ := extreme hf
  obtain ⟨c,d,hc,hC,hd⟩ := extreme hg
  by_contra! hn
  let h := max (f a) (g c)-1
  have hh : 0 ≤ h := sub_nonneg.mpr (le_max_of_le_left hA)
  have hu (i) : f i ≤ 1+h := by
    have hp := (ha i).trans (le_max_left (f a) (g c))
    unfold h
    linarith only [hp]
  have hv (i) : g i ≤ 1+h := by
    have hp := (hc i).trans (le_max_right (f a) (g c))
    unfold h
    linarith only [hp]
  have hs (i j) (hij : steps i j ≤ 1) : f i+g j < 2+h^2 := by
    have he := hn i j
    rw [charge,if_neg (not_lt.mpr hij)] at he
    exact slack hh (hu i) (hv j) he
  let w i := 2+h^2-f i-g i
  have hw (i) : 0 < w i := by
    unfold w
    linarith only [hs i i (by simp [steps])]
  have he : ∑ i, w i = (q:ℝ)*h^2 := by
    simp only [w,sum_sub_distrib,hf,hg,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hp : 0 < h := by
    have hpos := sum_pos (s:=univ) (fun i _ => hw i) univ_nonempty
    rw [he] at hpos
    exact hh.lt_of_ne fun h0 => by simp [←h0] at hpos
  have hx : h ≤ (q:ℝ)*h^2 := by
    rw [←he]
    rcases le_total (g c) (f a) with hle|hle
    · have hu := path f w (fun i => (hw i).le) (fun i j hij => by
        unfold w; linarith only [hs i j hij]) a b
      unfold h
      rw [max_eq_left hle]
      linarith only [hu,hb]
    · have hv := path g w (fun i => (hw i).le) (fun i j hij => by
        have hj : steps j i ≤ 1 := by unfold steps at hij ⊢; omega
        unfold w; linarith only [hs j i hj]) c d
      unfold h
      rw [max_eq_right hle]
      linarith only [hv,hd]
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have ht : h < 1/(q:ℝ) := by
    have hl : charge a c ≤ gain q := by
      unfold charge
      split
      · exact le_rfl
      · exact gain_one q
    have hs' := (hn a c).trans_le hl
    have hm : max (f a) (g c) ≤ f a*g c := max_le
      (by nlinarith only [hA,hC]) (by nlinarith only [hA,hC])
    unfold gain at hs'
    unfold h
    linarith only [hm,hs']
  have hz := mul_lt_mul_of_pos_right ((lt_div_iff₀ hq).mp ht) hp
  linarith only [hx,hz]

def mean (f : Fin q → ℝ) : ℝ := (∑ i, f i)/(q:ℝ)

theorem mean_nonneg {f : Fin q → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg fun i _ => hf i) (by positivity)

private theorem rescale [NeZero q] {f : Fin q → ℝ} (hf : 0 < mean f) :
    ∑ i, f i/mean f = q := by
  rw [←sum_div,div_eq_iff hf.ne']
  exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))).symm

/-- Select two slices retaining the product of their average weights.
When the slices are separated by more than one step, gain a factor. -/
theorem select [NeZero q] {f g : Fin q → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∃ i j, charge i j*(mean f*mean g) ≤ f i*g j := by
  have hb : 0 ≤ mean f*mean g := mul_nonneg (mean_nonneg hf) (mean_nonneg hg)
  rcases hb.eq_or_lt with hz|hp
  · exact ⟨0,0,by rw [←hz,mul_zero]; exact mul_nonneg (hf 0) (hg 0)⟩
  have hs : 0 < mean f := lt_of_mul_lt_mul_right (by rw [zero_mul]; exact hp)
    (mean_nonneg hg)
  have ht : 0 < mean g := lt_of_mul_lt_mul_left (by rw [mul_zero]; exact hp)
    (mean_nonneg hf)
  obtain ⟨i,j,h⟩ := normalized _ _ (rescale hs) (rescale ht)
  rw [div_mul_div_comm] at h
  exact ⟨i,j,(le_div_iff₀ hp).mp h⟩

#print axioms select

end
end GaloisForLFunctions.HTGeometry.PlateauConcentration.MixedDistance
