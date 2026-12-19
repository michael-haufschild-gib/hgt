import GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-!
# What all tensor powers of a family of Gibbs spectra determine

One spectrum is used on every factor. The resulting vanishing orders
are exactly the support function of the convex hull of the spectra and
zero, modulo addition of constants. Every strict separation of two such
hulls is witnessed by one pair of finite basis words.

The proof separates a point from the hull, perturbs the finitely many
coefficients to rationals, and realizes the cleared integer functional
as a difference of total energies of two words.
-/

open Filter Topology
namespace GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
noncomputable section

variable {ι κ τ : Type*}

/-- Total energy, using the same spectrum on every copy. -/
def together (r : κ → ι → ℕ) (n : ℕ) (a : κ) (u : Fin n → ι) : ℕ :=
  ∑ j, r a (u j)

def collective [Fintype κ] (r : κ → ι → ℕ) {n : ℕ} (u v : Fin n → ι) : ℕ :=
  distance (together r n) u v

/-- The energy of the direct channel is identically zero. -/
def level (r : κ → ι → ℕ) : Option κ → ι → ℕ
  | none => fun _ => 0
  | some a => r a

/-- Fix a reference state to remove the freedom to add constants to energy. -/
def centered (o : ι) (r : κ → ι → ℕ) (p : Option κ) (i : ι) : ℝ :=
  (level r p i : ℝ) - level r p o

def body (o : ι) (r : κ → ι → ℕ) := convexHull ℝ (Set.range (centered o r))

/-- The linear form measured by a pair of tensor basis words. -/
def gap {n : ℕ} (u v : Fin n → ι) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, (x (u j) - x (v j))
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
  map_smul' c x := by
    change _ = c * _
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_sub]

theorem gap_level (o : ι) (r : κ → ι → ℕ) {n : ℕ} (u v : Fin n → ι) (p : Option κ) :
    gap u v (centered o r p) = (level (together r n) p u : ℝ) - level (together r n) p v := by
  change (∑ j, (centered o r p (u j) - centered o r p (v j))) = _
  cases p with
  | none => simp [centered,level]
  | some a =>
    simp only [centered,level,together,Nat.cast_sum,sub_sub_sub_cancel_right,
      Finset.sum_sub_distrib]

theorem gap_bound [Fintype κ] (o : ι) (r : κ → ι → ℕ) {n : ℕ} (u v : Fin n → ι)
    (p : Option κ) : gap u v (centered o r p) ≤ (collective r u v : ℝ) := by
  rw [gap_level,sub_le_iff_le_add]
  cases p with
  | none => simp [level]
  | some a => exact_mod_cast (presents_distance (together r n) u v).1 a

theorem gap_attained [Fintype κ] (o : ι) (r : κ → ι → ℕ) {n : ℕ} (u v : Fin n → ι) :
    ∃ p, gap u v (centered o r p) = (collective r u v : ℝ) := by
  rcases (presents_distance (together r n) u v).2 with he | ⟨a,ha⟩
  · exact ⟨none,by rw [gap_level,collective,he]; simp [level]⟩
  · refine ⟨some a,?_⟩
    rw [gap_level,sub_eq_iff_eq_add]
    exact_mod_cast ha

/-- A finite experiment evaluates the support function. -/
theorem support [Fintype κ] (o : ι) (r : κ → ι → ℕ) {n : ℕ} (u v : Fin n → ι) :
    IsGreatest (gap u v '' body o r) (collective r u v : ℝ) := by
  constructor
  · obtain ⟨p,hp⟩ := gap_attained o r u v
    exact ⟨_,subset_convexHull ℝ _ (Set.mem_range_self p),hp⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hs : body o r ⊆ {x | gap u v x ≤ (collective r u v : ℝ)} := by
      apply convexHull_min _ (convex_halfSpace_le (gap u v).isLinear _)
      rintro _ ⟨p,rfl⟩
      exact gap_bound o r u v p
    exact hs hx

variable [Fintype ι]

/-- Each integer linear form on the reference hyperplane is a difference
of total energies. Copy i against the reference for each unit of coefficient. -/
theorem realize_gap (o : ι) (w : ι → ℤ) :
    ∃ (n : ℕ) (u v : Fin n → ι), ∀ x : ι → ℝ, x o = 0 →
      gap u v x = ∑ i, (w i : ℝ) * x i := by
  let J := Σ i, Fin (w i).natAbs
  let e := (Fintype.equivFin J).symm
  let u (a : J) := if 0 ≤ w a.1 then a.1 else o
  let v (a : J) := if 0 ≤ w a.1 then o else a.1
  refine ⟨Fintype.card J,u ∘ e,v ∘ e,fun x hx => ?_⟩
  change ∑ k, (x (u (e k)) - x (v (e k))) = _
  rw [Equiv.sum_comp e (fun a => x (u a) - x (v a)),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 ≤ w i
  · simp only [u,v,hi,if_true,hx,sub_zero,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg hi]
  · simp only [u,v,hi,if_false,hx,zero_sub,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hi),Int.cast_neg,neg_mul_neg]

private theorem integral_scale (q : ι → ℚ) :
    ∃ (s : ℝ) (w : ι → ℤ), 0 < s ∧ ∀ i, (w i : ℝ) = s * q i := by
  classical
  let d (i : ι) := (q i).den
  let m := ∏ i, d i
  let w (i : ι) := (q i).num * (∏ j ∈ Finset.univ.erase i, (d j : ℤ))
  have hm : 0 < m := Finset.prod_pos fun i _ => (q i).den_pos
  refine ⟨m,w,by exact_mod_cast hm, fun i => ?_⟩
  have he : m = d i * ∏ j ∈ Finset.univ.erase i, d j :=
    (Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)).symm
  have hd : (d i : ℝ) ≠ 0 := by exact_mod_cast (q i).den_pos.ne'
  rw [he, Nat.cast_mul, Rat.cast_def]
  change _ = _ * ((q i).num / (d i : ℝ))
  unfold w
  rw [Int.cast_mul,Int.cast_prod,Nat.cast_prod]
  simp only [Int.cast_natCast]
  rw [mul_comm (d i : ℝ),mul_assoc,mul_div_cancel₀ _ hd,mul_comm]

private def pairing (p x : ι → ℝ) := ∑ i, p i * x i

private theorem rational_separator {S : Set (ι → ℝ)} (hs : S.Finite)
    {x : ι → ℝ} (hx : x ∉ convexHull ℝ S) :
    ∃ q : ι → ℚ, ∀ y ∈ S, pairing (fun i => q i) y < pairing (fun i => q i) x := by
  classical
  obtain ⟨f,a,ha,hb⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
    (hs.isCompact_convexHull ℝ).isClosed hx
  let p : ι → ℝ := fun i => f (Pi.single i 1)
  have rep (z : ι → ℝ) : pairing p z = f z := by
    conv => rhs; rw [← Finset.univ_sum_single z,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (Pi.single i (z i) : ι → ℝ) = z i • Pi.single i 1 from
      by rw [← Pi.single_smul', smul_eq_mul,mul_one],map_smul,smul_eq_mul,mul_comm]
  have cont (z : ι → ℝ) : Continuous (fun c => pairing c z) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  let U := ⋂ y ∈ S, {c : ι → ℝ | pairing c y < pairing c x}
  have ho : IsOpen U := hs.isOpen_biInter fun y _ => isOpen_lt (cont y) (cont x)
  have hp : p ∈ U := by
    simp only [U,Set.mem_iInter,Set.mem_setOf_eq,rep]
    exact fun y hy => (ha y (subset_convexHull ℝ S hy)).trans hb
  have hd : DenseRange (fun q : ι → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (f := fun _ : ι => (fun q : ℚ => (q : ℝ)))
      (fun _ => Rat.denseRange_cast)
  obtain ⟨q,hq⟩ := hd.exists_mem_open ho ⟨p,hp⟩
  simp only [U,Set.mem_iInter,Set.mem_setOf_eq] at hq
  exact ⟨q,hq⟩

theorem separated_by_words (o : ι) {S : Set (ι → ℝ)} (hs : S.Finite)
    (hz : ∀ y ∈ S, y o = 0) {x : ι → ℝ} (hx : x ∉ convexHull ℝ S) (ho : x o = 0) :
    ∃ (n : ℕ) (u v : Fin n → ι), ∀ y ∈ S, gap u v y < gap u v x := by
  obtain ⟨q,hq⟩ := rational_separator hs hx
  obtain ⟨c,w,hc,hw⟩ := integral_scale q
  obtain ⟨n,u,v,he⟩ := realize_gap o w
  have eq (z : ι → ℝ) (h : z o = 0) :
      gap u v z = c * pairing (fun i => q i) z := by
    rw [he z h,pairing,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hw,mul_assoc]
  refine ⟨n,u,v, fun y hy => ?_⟩
  rw [eq x ho,eq y (hz _ hy)]
  exact mul_lt_mul_of_pos_left (hq _ hy) hc

variable [Fintype κ] [Fintype τ]

/-- An operational order on families of spectra, tested on arbitrary finite
tensor powers, is exactly containment of the corresponding polytopes. -/
theorem collective_le_iff (o : ι) (r : κ → ι → ℕ) (s : τ → ι → ℕ) :
    (∀ (n : ℕ) (u v : Fin n → ι), collective r u v ≤ collective s u v) ↔
      body o r ⊆ body o s := by
  constructor
  · intro h
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨p,rfl⟩
    by_contra hx
    obtain ⟨n,u,v,he⟩ := separated_by_words o (Set.finite_range (centered o s))
      (by rintro _ ⟨a,rfl⟩;simp [centered]) hx (by simp [centered])
    obtain ⟨q,hq⟩ := gap_attained o s u v
    have hh := he _ (Set.mem_range_self q)
    rw [hq] at hh
    exact hh.not_ge ((gap_bound o r u v p).trans (Nat.cast_le.mpr (h n u v)))
  · intro h n u v
    obtain ⟨p,hp⟩ := gap_attained o r u v
    exact (Nat.cast_le (α := ℝ)).mp ((support o s u v).2
      ⟨_,h (subset_convexHull ℝ _ (Set.mem_range_self p)),hp⟩)

/-- The full collection of required orders determines exactly the hull. -/
theorem collective_eq_iff (o : ι) (r : κ → ι → ℕ) (s : τ → ι → ℕ) :
    (∀ (n : ℕ) (u v : Fin n → ι), collective r u v = collective s u v) ↔
      body o r = body o s := by
  rw [Set.Subset.antisymm_iff,← collective_le_iff,← collective_le_iff]
  exact ⟨fun h => ⟨fun n u v => (h n u v).le,fun n u v => (h n u v).ge⟩,
    fun h n u v => le_antisymm (h.1 n u v) (h.2 n u v)⟩

omit [Fintype ι] [Fintype κ] in
/-- The selected channels have exactly the largest directed gap. -/
theorem Presents.exposed {r : κ → ι → ℕ} {d : ι → ι → ℕ}
    (h : Presents r d) (p : Option κ) (i j : ι) :
    weight r d p i j = 0 ↔ (level r p i : ℤ) - level r p j = d i j := by
  cases p with
  | none => simp [weight,level,eq_comm]
  | some a =>
    have := (h i j).1 a
    simp only [level,weight]
    omega

omit [Fintype ι] in
/-- A labelled channel is visible precisely on the exposed face maximizing
the functional corresponding to the pair of words. -/
theorem visible_face (o : ι) (r : κ → ι → ℕ) {n : ℕ} (u v : Fin n → ι) (p : Option κ) :
    weight (together r n) (distance (together r n)) p u v = 0 ↔
      gap u v (centered o r p) = (collective r u v : ℝ) := by
  rw [(presents_distance _).exposed,gap_level,collective, sub_eq_iff_eq_add,
    sub_eq_iff_eq_add]
  norm_cast

end
end GaloisForLFunctions.HTGeometry.Thermofield.MirrorLimit
