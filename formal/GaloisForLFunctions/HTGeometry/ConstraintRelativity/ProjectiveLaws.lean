import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ThreeCopies
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ProjectiveTests

/-!
# The space of joint laws with a two-dimensional discrepancy

For the action from linear forms to degree D, consider all invariant
kernels that kill the prescribed terminal rows, leave a terminal form
visible, and have codimension at most two. Exactly two states are needed.
A kernel consists of a projective common zero c, and a linear functional
on the hyperplane of forms vanishing at c. Rescaling c rescales this
functional with weight D. All these laws are realized on three sites
with a common multiplier, with the same proper restrictions.
-/

namespace HTGeometry.ConstraintRelativity.ProjectiveTests

open GaloisForLFunctions.HTGeometry Module TwoLayers Continuation
noncomputable section
variable {K ι : Type*} [Field K] {d : ℕ}

abbrev Pair (K ι : Type*) [Field K] (d : ℕ) := Form K ι 1 × Form K ι (d+1)

/-- A direction determines the two homogeneous equations. A linear form
on the first layer adds the possible shear to the second equation. -/
def coupling (c : ι → K) (d : ℕ) (u : Dual K (Form K ι 1)) : Submodule K (Pair K ι d) :=
  tilt (LinearMap.ker (atPoint c 1)) (atPoint c (d+1)) u

theorem mem_coupling {c : ι → K} {u : Dual K (Form K ι 1)} {v : Pair K ι d} :
    v ∈ coupling c d u ↔ atPoint c 1 v.1 = 0 ∧ u v.1 + atPoint c (d+1) v.2 = 0 := Iff.rfl

variable [Fintype ι]

/-- Exactly the kernels with a surviving terminal datum b. -/
theorem kernels (M : Submodule K (Form K ι (d+1))) (b : Form K ι (d+1))
    (P : Submodule K (Pair K ι d)) :
    (rows (Form K ι 1) M ≤ P ∧ Stable (step multiply) P ∧ (0,b) ∉ P ∧
      finrank K (Pair K ι d ⧸ P) ≤ 2) ↔
    ∃ (c : ι → K) (u : Dual K (Form K ι 1)), (∃ i, c i ≠ 0) ∧
      M ≤ LinearMap.ker (atPoint c (d+1)) ∧ atPoint c (d+1) b ≠ 0 ∧ P = coupling c d u := by
  haveI := finite_layer K ι 1
  haveI := finite_layer K ι (d+1)
  constructor
  · rintro ⟨hm,hs,hb,hn⟩
    obtain ⟨hfin,hl⟩ := source_bound P hb
    have hlow : finrank K (Form K ι 1 ⧸ source P) ≤ 1 := Nat.le_of_succ_le_succ (hl.trans hn)
    have he := stable_iff.mp hs
    have hne : source P ≠ ⊤ := by
      intro h
      rw [h,onto] at he
      exact hb (he (Submodule.mem_top : b ∈ ⊤))
    obtain ⟨c,hc,hsr⟩ := point_of_kernel _ hlow hne
    rw [hsr,point_kernel hc] at he
    have hz : atPoint c (d+1) b ≠ 0 := fun h => hb (he (LinearMap.mem_ker.mpr h))
    have ht : LinearMap.ker (atPoint c (d+1)) = target P :=
      same_kernel he ((single_codim _ hz).2.le.trans (codim_positive (target P) (x := b) hb))
    have hdim : finrank K (Form K ι 1 ⧸ source P) = 1 := by
      obtain ⟨x,hx⟩ := atPoint_nonzero hc 1
      rw [hsr]
      exact (single_codim _ hx).2
    obtain ⟨u,hu⟩ := tilt_of_sharp P hb (atPoint c (d+1)) ht.ge hz
      (by rw [hdim]; exact hn)
    rw [hsr] at hu
    refine ⟨c,u,hc,?_,hz,hu⟩
    rw [ht]
    intro p hp
    exact hm (show (0,p) ∈ rows (Form K ι 1) M from Submodule.mem_prod.mpr ⟨by simp,hp⟩)
  · rintro ⟨c,u,hc,hm,hb,rfl⟩
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨x,y⟩ h
      obtain ⟨hx,hy⟩ := Submodule.mem_prod.mp h
      have hz : x = 0 := hx
      subst x
      exact mem_coupling.mpr ⟨map_zero _,by
        change u 0 + atPoint c (d+1) y = 0
        rw [map_zero,zero_add,LinearMap.mem_ker.mp (hm hy)]⟩
    · rw [stable_iff,coupling,tilt_source _ _ _ hb,tilt_target,point_kernel hc]
    · simp [mem_coupling,hb]
    · obtain ⟨x,hx⟩ := atPoint_nonzero hc 1
      exact (tilt_bound _ _ _).2.trans (by rw [(single_codim _ hx).2])

theorem coupling_codim {c : ι → K} (hc : ∃ i, c i ≠ 0) (d : ℕ)
    (u : Dual K (Form K ι 1)) :
    finrank K (Pair K ι d ⧸ coupling c d u) = 2 := by
  obtain ⟨b,hb⟩ := atPoint_nonzero hc (d+1)
  obtain ⟨hm,hs,hv,hn⟩ := (kernels ⊥ b (coupling c d u)).mpr ⟨c,u,hc,bot_le,hb,rfl⟩
  haveI := finite_layer K ι 1
  haveI := finite_layer K ι (d+1)
  apply le_antisymm hn
  by_contra hlt
  have hne := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
  exact no_single_state ⊥ b ⟨_,hm,hs,hv,inferInstance,hne⟩

theorem scale (c : ι → K) (a : K) (d : ℕ) :
    atPoint (a • c) d = (a ^ d) • atPoint c d := by
  apply on_words
  intro w
  simp only [atPoint_mon,Pi.smul_apply,LinearMap.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [Fintype ι] in
private theorem proportional {c e : ι → K} (hc : ∃ i, c i ≠ 0) (he : ∃ i, e i ≠ 0)
    (h : LinearMap.ker (atPoint c 1) = LinearMap.ker (atPoint e 1)) :
    ∃ a : K, a ≠ 0 ∧ e = a • c := by
  obtain ⟨i,hi⟩ := hc
  let a := e i / c i
  have H : e = a • c := by
    funext j
    have hx : variableForm j - (c j / c i) • variableForm i ∈ LinearMap.ker (atPoint c 1) := by
      rw [LinearMap.mem_ker,map_sub,map_smul,on_variable,on_variable,smul_eq_mul,
        div_mul_cancel₀ _ hi,sub_self]
    rw [h,LinearMap.mem_ker,map_sub,map_smul,on_variable,on_variable,smul_eq_mul,sub_eq_zero] at hx
    rw [hx,Pi.smul_apply,smul_eq_mul]
    unfold a
    ring
  obtain ⟨j,hj⟩ := he
  exact ⟨a, fun h0 => hj (by rw [H,h0,zero_smul]; rfl), H⟩

/-- The first parameter is a projective point. For that point the second
parameter is a functional on its annihilator, with weight d+1. -/
theorem coupling_eq {c e : ι → K} (hc : ∃ i, c i ≠ 0) (he : ∃ i, e i ≠ 0)
    (d : ℕ) (u v : Dual K (Form K ι 1)) :
    coupling c d u = coupling e d v ↔
      ∃ a : K, a ≠ 0 ∧ e = a • c ∧ ∀ x, atPoint c 1 x = 0 → v x = a^(d+1) * u x := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := atPoint_nonzero hc (d+1)
    obtain ⟨b',hb'⟩ := atPoint_nonzero he (d+1)
    have hsrc := congrArg source h
    rw [coupling,coupling,tilt_source _ _ _ hb,tilt_source _ _ _ hb'] at hsrc
    obtain ⟨a,ha,rfl⟩ := proportional hc he hsrc
    refine ⟨a,ha,rfl,?_⟩
    intro x hx
    have hm : x ∈ source (coupling c d u) := by rw [coupling,tilt_source _ _ _ hb]; exact hx
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hm
    have h1 := (mem_coupling.mp hz).2
    rw [h] at hz
    have h2 := (mem_coupling.mp hz).2
    rw [scale, LinearMap.smul_apply,smul_eq_mul] at h2
    change v z.1 = a^(d+1) * u z.1
    exact add_right_cancel (h2.trans (by rw [← mul_add,h1,mul_zero]))
  · rintro ⟨a,ha,rfl,h⟩
    ext z
    rw [mem_coupling,mem_coupling,scale,scale,LinearMap.smul_apply,LinearMap.smul_apply,
      smul_eq_mul,smul_eq_mul,pow_one,mul_eq_zero,or_iff_right ha]
    by_cases hz : atPoint c 1 z.1 = 0
    · rw [h _ hz,← mul_add,mul_eq_zero,or_iff_right (pow_ne_zero _ ha)]
    · simp only [hz,false_and]

/-- Regard multiplication as a bilinear operation. -/
def multipliers (K ι : Type*) [Field K] (d : ℕ) :
    Form K ι d →ₗ[K] Form K ι 1 →ₗ[K] Form K ι (d+1) where
  toFun := multiply
  map_add' p q := LinearMap.ext fun x => (byLinear x).map_add p q
  map_smul' a p := LinearMap.ext fun x => (byLinear x).map_smul a p

open ThreeCopies

abbrev Three (K ι : Type*) [Field K] (d : ℕ) :=
  Data (Form K ι d) (Form K ι 1) (Form K ι (d+1))

/-- Each of the three copies omits a different summand. Every proper
image is fixed, including in the presence of the shared multiplier. -/
theorem joint_kernels (M : Submodule K (Form K ι (d+1))) (b : Form K ι (d+1))
    (A : Submodule K (Three K ι d)) :
    (JointLaw.Law (system (multipliers K ι d) M) A ∧
      put (Form K ι d) 0 (0,b) ∉ A ∧ finrank K (Three K ι d ⧸ A) ≤ 2) ↔
    ∃ (c : ι → K) (u : Dual K (Form K ι 1)), (∃ i, c i ≠ 0) ∧
      M ≤ LinearMap.ker (atPoint c (d+1)) ∧ atPoint c (d+1) b ≠ 0 ∧
      A = shared (Form K ι d) (coupling c d u) := by
  constructor
  · rintro ⟨h,hb,hn⟩
    obtain ⟨P,⟨hm,hs,rfl⟩,_⟩ := (ThreeCopies.classification A).mp h
    rw [(difference _ P).finrank_eq] at hn
    change total (k := K) (put (Form K ι d) 0 (0,b)) ∉ P at hb
    rw [total_put] at hb
    obtain ⟨c,u,hc,he,hg,rfl⟩ := (kernels M b P).mp ⟨hm,hs,hb,hn⟩
    exact ⟨c,u,hc,he,hg,rfl⟩
  · rintro ⟨c,u,hc,he,hg,rfl⟩
    obtain ⟨hm,hs,hb,hn⟩ := (kernels M b (coupling c d u)).mpr ⟨c,u,hc,he,hg,rfl⟩
    refine ⟨closed_sum hm hs, ?_, (difference _ _).finrank_eq.le.trans hn⟩
    change total (k := K) (put (Form K ι d) 0 (0,b)) ∉ coupling c d u
    rwa [total_put]

omit [Fintype ι] in
theorem joint_cost (M : Submodule K (Form K ι (d+1))) (b : Form K ι (d+1)) (n : ℕ) :
    let A := shared (Form K ι d) (rows (Form K ι 1) M)
    retains (JointLaw.control (system (multipliers K ι d) M) A) A
      (put (Form K ι d) 0 (0,b)) n ↔ detects M b n := by
  dsimp only
  rw [ThreeCopies.memory,total_put]
  rfl

end
end HTGeometry.ConstraintRelativity.ProjectiveTests
