import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContinuationRank

/-!
# Memory of a family of maps from one layer to another

A control sends (x,y) to (0,Tₐ x). All twofold composites vanish. To detect
a terminal discrepancy b relative to prescribed rows M, choose a subspace
N in the first layer. In the quotient by all Tₐ(N), b must still be outside
the image of M. The least possible codimension of N plus one is the exact
number of states. This allows detectors that mix the two layers.
-/

namespace HTGeometry.ConstraintRelativity.TwoLayers

noncomputable section
open Module Continuation

variable {k X Y σ : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y]

/-- Install each map as a square-zero endomorphism. -/
def step (T : σ → X →ₗ[k] Y) (a : σ) : End k (X × Y) :=
  (LinearMap.inr k X Y).comp ((T a).comp (LinearMap.fst k X Y))

theorem step_apply (T : σ → X →ₗ[k] Y) (a : σ) (v : X × Y) :
    step T a v = (0,T a v.1) := rfl

theorem step_step (T : σ → X →ₗ[k] Y) (a b : σ) (v : X × Y) :
    step T a (step T b v) = 0 := by
  simp only [step_apply, map_zero]
  rfl

/-- The rows in the terminal layer to be annihilated. -/
def rows (X : Type*) [AddCommGroup X] [Module k X] (M : Submodule k Y) :
    Submodule k (X × Y) := (⊥ : Submodule k X).prod M

/-- The projection of a detector kernel on the initial layer. -/
def source (P : Submodule k (X × Y)) := P.map (LinearMap.fst k X Y)

/-- The part of the terminal layer killed by the detector. -/
def target (P : Submodule k (X × Y)) := P.comap (LinearMap.inr k X Y)

/-- The subspace forced to vanish when the detector forgets N. -/
def changes (T : σ → X →ₗ[k] Y) (N : Submodule k X) : Submodule k Y :=
  ⨆ a, N.map (T a)

theorem mem_changes (T : σ → X →ₗ[k] Y) {N : Submodule k X} (a : σ) {x : X} (hx : x ∈ N) :
    T a x ∈ changes T N :=
  (le_iSup (fun i => N.map (T i)) a : N.map (T a) ≤ changes T N)
    (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

theorem changes_le {T : σ → X →ₗ[k] Y} {N : Submodule k X} {M : Submodule k Y} :
    changes T N ≤ M ↔ ∀ a, ∀ x ∈ N, T a x ∈ M := by
  simp only [changes, iSup_le_iff, Submodule.map_le_iff_le_comap]
  rfl

theorem stable_iff {T : σ → X →ₗ[k] Y} {P : Submodule k (X × Y)} :
    Stable (step T) P ↔ changes T (source P) ≤ target P := by
  rw [changes_le]
  constructor
  · rintro h a _ ⟨v,hv,rfl⟩
    exact h a v hv
  · intro h a v hv
    exact h a v.1 (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)

/-- Projecting to the initial layer forgets at least one state whenever
a terminal discrepancy survives. -/
theorem source_bound (P : Submodule k (X × Y)) [FiniteDimensional k ((X × Y) ⧸ P)]
    {b : Y} (hb : (0,b) ∉ P) :
    FiniteDimensional k (X ⧸ source P) ∧
      finrank k (X ⧸ source P) + 1 ≤ finrank k ((X × Y) ⧸ P) := by
  let p := P.mapQ (source P) (LinearMap.fst k X Y) (Submodule.le_comap_map _ _)
  have hsur : Function.Surjective p := by
    intro y
    obtain ⟨x,rfl⟩ := (source P).mkQ_surjective y
    exact ⟨P.mkQ (x,0),rfl⟩
  have hy : P.mkQ (0,b) ≠ 0 := by
    rw [Ne,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hb
  have hm : P.mkQ (0,b) ∈ LinearMap.ker p :=
    LinearMap.mem_ker.mpr (map_zero (source P).mkQ)
  haveI : Nontrivial (LinearMap.ker p) :=
    ⟨⟨⟨_,hm⟩, 0, fun h => hy (congrArg Subtype.val h)⟩⟩
  haveI := Module.Finite.of_surjective p hsur
  refine ⟨inferInstance, ?_⟩
  rw [← p.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hsur, finrank_top]
  exact Nat.add_le_add_left finrank_pos _

theorem separate (M : Submodule k Y) (b : Y) (hb : b ∉ M) :
    ∃ g : Dual k Y, M ≤ LinearMap.ker g ∧ g b ≠ 0 := by
  have he : b ∉ M.dualAnnihilator.dualCoannihilator := by
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq]
    exact hb
  rw [Submodule.mem_dualCoannihilator] at he
  push Not at he
  obtain ⟨g,hg,h⟩ := he
  exact ⟨g,fun x hx => LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator _).mp hg x hx),h⟩

/-- Vary the lift of a single scalar constraint on the terminal layer. -/
def tilt (N : Submodule k X) (g : Dual k Y) (u : Dual k X) : Submodule k (X × Y) :=
  N.comap (LinearMap.fst k X Y) ⊓ LinearMap.ker (u.coprod g)

theorem mem_tilt {N : Submodule k X} {g : Dual k Y} {u : Dual k X} {v : X × Y} :
    v ∈ tilt N g u ↔ v.1 ∈ N ∧ u v.1 + g v.2 = 0 := Iff.rfl

theorem tilt_source (N : Submodule k X) (g : Dual k Y) (u : Dual k X)
    {y : Y} (hy : g y ≠ 0) : source (tilt N g u) = N := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact (mem_tilt.mp hv).1
  · intro x hx
    refine Submodule.mem_map.mpr ⟨(x,(-u x/g y) • y), mem_tilt.mpr ⟨hx,?_⟩,rfl⟩
    change u x + g ((-u x/g y) • y) = 0
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hy,add_neg_cancel]

theorem tilt_target (N : Submodule k X) (g : Dual k Y) (u : Dual k X) :
    target (tilt N g u) = LinearMap.ker g := by
  ext y
  change (0,y) ∈ tilt N g u ↔ _
  simp only [mem_tilt,N.zero_mem,map_zero,zero_add,true_and,LinearMap.mem_ker]

theorem tilt_bound (N : Submodule k X) [FiniteDimensional k (X ⧸ N)] (g : Dual k Y)
    (u : Dual k X) :
    FiniteDimensional k ((X × Y) ⧸ tilt N g u) ∧
      finrank k ((X × Y) ⧸ tilt N g u) ≤ finrank k (X ⧸ N) + 1 := by
  let p := (N.mkQ.comp (LinearMap.fst k X Y)).prod (u.coprod g)
  have he : tilt N g u = LinearMap.ker p := by
    ext v
    rw [mem_tilt,LinearMap.mem_ker]
    change _ ↔ (N.mkQ v.1, u v.1 + g v.2) = ((0 : X ⧸ N), (0 : k))
    rw [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [he]
  have e := p.quotKerEquivRange
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective, ?_⟩
  rw [e.finrank_eq]
  exact (Submodule.finrank_le _).trans_eq (by rw [finrank_prod,finrank_self])

theorem tilt_zero (N : Submodule k X) (g : Dual k Y) :
    tilt N g 0 = N.prod (LinearMap.ker g) := by
  ext v
  simp only [mem_tilt,LinearMap.zero_apply,zero_add,Submodule.mem_prod,LinearMap.mem_ker]

/-- Two shears define the same lift exactly when they agree on the
kernel in the first layer. -/
theorem tilt_eq_iff (N : Submodule k X) (g : Dual k Y) {y : Y} (hy : g y ≠ 0)
    (u v : Dual k X) :
    tilt N g u = tilt N g v ↔ ∀ x ∈ N, u x = v x := by
  constructor
  · intro e x hx
    have hm : x ∈ source (tilt N g u) := by rw [tilt_source _ _ _ hy]; exact hx
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hm
    have h := (mem_tilt.mp hw).2
    rw [e] at hw
    exact add_right_cancel (h.trans (mem_tilt.mp hw).2.symm)
  · intro h
    ext w
    rw [mem_tilt,mem_tilt]
    exact ⟨fun ⟨hx,he⟩ => ⟨hx,by rw [← h _ hx]; exact he⟩,
      fun ⟨hx,he⟩ => ⟨hx,by rw [h _ hx]; exact he⟩⟩

/-- Projective restriction of the row test. At most n coordinates are
needed in the source and a single scalar in the terminal layer. -/
theorem memory (T : σ → X →ₗ[k] Y) (M : Submodule k Y) (b : Y) (n : ℕ) :
    retains (step T) (rows X M) (0,b) (n+1) ↔
      ∃ N : Submodule k X, FiniteDimensional k (X ⧸ N) ∧
        finrank k (X ⧸ N) ≤ n ∧ b ∉ M ⊔ changes T N := by
  constructor
  · rintro ⟨P,he,hs,hb,hfin,hn⟩
    obtain ⟨hfd,hb'⟩ := source_bound P hb
    refine ⟨source P,hfd,Nat.le_of_succ_le_succ (hb'.trans hn),?_⟩
    have hm : M ≤ target P := fun y hy => he (show (0,y) ∈ rows X M from
      Submodule.mem_prod.mpr ⟨Submodule.zero_mem _,hy⟩)
    exact fun h => hb ((sup_le hm (stable_iff.mp hs)) h)
  · rintro ⟨N,hfin,hn,hb⟩
    obtain ⟨g,hg,hgb⟩ := separate _ b hb
    have h := tilt_bound N g 0
    rw [tilt_zero] at h
    obtain ⟨hfd,hc⟩ := h
    refine ⟨N.prod (LinearMap.ker g),?_,?_,?_,hfd,hc.trans (Nat.add_le_add_right hn 1)⟩
    · intro v hv
      exact Submodule.mem_prod.mpr ⟨(show (⊥ : Submodule k X) ≤ N from bot_le) (Submodule.mem_prod.mp hv).1,
        hg (Submodule.mem_sup_left (Submodule.mem_prod.mp hv).2)⟩
    · intro a v hv
      exact Submodule.mem_prod.mpr ⟨N.zero_mem,hg (Submodule.mem_sup_right
        (mem_changes T a (Submodule.mem_prod.mp hv).1))⟩
    · exact fun h => hgb (LinearMap.mem_ker.mp (Submodule.mem_prod.mp h).2)

/-- Strictly enlarging a kernel of finite codimension loses a state. -/
theorem codim_drop {N P : Submodule k X} [FiniteDimensional k (X ⧸ N)]
    (h : N ≤ P) {x : X} (hx : x ∉ N) (hy : x ∈ P) :
    finrank k (X ⧸ P) + 1 ≤ finrank k (X ⧸ N) := by
  let f := Submodule.factor h
  have hm : N.mkQ x ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, Submodule.factor_mk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hy
  have hn : N.mkQ x ≠ 0 := by
    rw [Ne,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hx
  haveI : Nontrivial (LinearMap.ker f) :=
    ⟨⟨⟨_,hm⟩,0,fun he => hn (congrArg Subtype.val he)⟩⟩
  rw [← f.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr
    (Submodule.factor_surjective h), finrank_top]
  exact Nat.add_le_add_left finrank_pos _

theorem same_kernel {N P : Submodule k X} [FiniteDimensional k (X ⧸ N)]
    (h : N ≤ P) (hn : finrank k (X ⧸ N) ≤ finrank k (X ⧸ P)) : N = P := by
  apply le_antisymm h
  intro x hx
  by_contra he
  exact (Nat.not_succ_le_self _) ((codim_drop h he hx).trans hn)

/-- Any nonzero scalar test has a kernel of codimension one. -/
theorem single_codim (f : Dual k X) {x : X} (h : f x ≠ 0) :
    FiniteDimensional k (X ⧸ LinearMap.ker f) ∧ finrank k (X ⧸ LinearMap.ker f) = 1 := by
  have hs : Function.Surjective f := by
    intro a
    exact ⟨(a / f x) • x, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h]⟩
  let e := f.quotKerEquivOfSurjective hs
  exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    e.finrank_eq.trans (finrank_self k)⟩

theorem codim_positive (N : Submodule k X) [FiniteDimensional k (X ⧸ N)]
    {x : X} (hx : x ∉ N) : 1 ≤ finrank k (X ⧸ N) := by
  have hn : N.mkQ x ≠ 0 := by
    rw [Ne,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hx
  haveI : Nontrivial (X ⧸ N) := ⟨⟨_,_,hn⟩⟩
  exact finrank_pos

/-- A scalar constraint on the target plus the original projection
account for every state when the dimension bound is sharp. -/
theorem tilt_of_sharp (P : Submodule k (X × Y)) [FiniteDimensional k ((X × Y) ⧸ P)]
    {b : Y} (hb : (0,b) ∉ P) (g : Dual k Y) (hg : target P ≤ LinearMap.ker g)
    (hgb : g b ≠ 0)
    (hn : finrank k ((X × Y) ⧸ P) ≤ finrank k (X ⧸ source P) + 1) :
    ∃ u, P = tilt (source P) g u := by
  obtain ⟨f,hf,hfb⟩ := separate P _ hb
  let g' := f.comp (LinearMap.inr k X Y)
  let u' := f.comp (LinearMap.inl k X Y)
  have hy : g' b ≠ 0 := hfb
  have hle : P ≤ tilt (source P) g' u' := by
    intro v hv
    refine mem_tilt.mpr ⟨Submodule.mem_map.mpr ⟨v,hv,rfl⟩, ?_⟩
    change f (v.1,0) + f (0,v.2) = 0
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact LinearMap.mem_ker.mp (hf hv)
  haveI := (source_bound P hb).1
  haveI := (tilt_bound (source P) g' u').1
  have ht : (0,b) ∉ tilt (source P) g' u' := by simp [mem_tilt,hy]
  have e := (source_bound _ ht).2
  rw [tilt_source _ _ _ hy] at e
  have he := same_kernel hle (hn.trans e)
  have hker : LinearMap.ker g' ≤ LinearMap.ker g := by
    rw [he,tilt_target] at hg
    exact hg
  have eq (y : Y) : (g b / g' b) * g' y = g y := by
    have hv : y - (g' y/g' b) • b ∈ LinearMap.ker g' := by
      rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hy,sub_self]
    have hzero := LinearMap.mem_ker.mp (hker hv)
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hzero
    rw [hzero]
    ring
  refine ⟨(g b / g' b) • u', ?_⟩
  rw [he, tilt_source _ _ _ hy]
  ext v
  rw [mem_tilt,mem_tilt,LinearMap.smul_apply,smul_eq_mul,← eq v.2,
    ← mul_add, mul_eq_zero, or_iff_right (div_ne_zero hgb hy)]

end
end HTGeometry.ConstraintRelativity.TwoLayers
