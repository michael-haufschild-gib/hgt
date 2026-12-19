import GaloisForLFunctions.HTGeometry.ConstraintRelativity.SecondOrderSections
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ContinuationRank

/-!
# What a scalar detector misses at second order

Consider a response algebra determined by U,h,β. A scalar readout vanishes
on attainable jets but detects the missing quadratic coefficient. After all
multiplications by attainable jets, the discrepancy space it still misses
is canonically Uᗮ/U, using the diagonal form h(uv). This works for every
such readout, including ones modified on lower order data.
-/

namespace HTGeometry.ConstraintRelativity.SecondOrder
open Module Continuation
noncomputable section
variable {k ι : Type*} [Field k]

/-- Constant, linear and quadratic coefficients in the labelled algebra. -/
abbrev Jet (k ι : Type*) := V k ι × V k ι × V k ι

/-- Multiplication modulo t³. -/
def times (a : Jet k ι) : Module.End k (Jet k ι) where
  toFun x := (a.1*x.1, a.1*x.2.1 + a.2.1*x.1,
    a.1*x.2.2 + (a.2.2*x.1 + a.2.1*x.2.1))
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,mul_add]
    congr 1
    congr 1 <;> abel
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,mul_smul_comm,smul_add,RingHom.id_apply]

variable (U : Submodule k (V k ι)) (h β : V k ι →ₗ[k] k)

/-- The algebra of attainable jets with their common constant restored. -/
def jets : Submodule k (Jet k ι) where
  carrier := {x | (∃ a : k, x.1 = a • (1 : V k ι)) ∧ x.2.1 ∈ U ∧ h x.2.2 = β x.2.1}
  zero_mem' := ⟨⟨0,by simp⟩,U.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨⟨a,ha⟩,hx,he⟩ ⟨⟨b,hb⟩,hy,hf⟩
    exact ⟨⟨a+b,by simp [ha,hb,add_smul]⟩,U.add_mem hx hy,by simp [he,hf]⟩
  smul_mem' := by
    rintro a x ⟨⟨c,hc⟩,hu,hv⟩
    exact ⟨⟨a*c,by simp [hc,mul_smul]⟩,U.smul_mem a hu,by simp [hv]⟩

/-- Orthogonal complement for the diagonal form, which may be degenerate. -/
def orthogonal : Submodule k (V k ι) where
  carrier := {x | ∀ u ∈ U, h (u*x) = 0}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy u hu => by rw [mul_add,map_add,hx u hu,hy u hu,zero_add]
  smul_mem' := fun c _ hx u hu => by rw [mul_smul_comm,map_smul,hx u hu,smul_zero]

/-- All continuations are multiplications by attainable jets. -/
def multiply (a : jets U h β) : Module.End k (Jet k ι) := times a.val

/-- Pure quadratic datum. -/
def spike (d : V k ι) : Jet k ι := (0,0,d)

/-- Canonical scalar readout of the missing quadratic coefficient. -/
def residue : Jet k ι →ₗ[k] k where
  toFun x := h x.2.2 - β x.2.1
  map_add' x y := by simp; abel
  map_smul' a x := by simp [mul_sub]

theorem residue_kills : jets U h β ≤ LinearMap.ker (residue h β) :=
  fun _ hx => LinearMap.mem_ker.mpr (sub_eq_zero.mpr hx.2.2)

theorem residue_spike (d : V k ι) : residue h β (spike d) = h d := by
  simp [residue,spike]

variable {U h β}
variable {f : Jet k ι →ₗ[k] k} {d : V k ι}

private theorem vanishes_iff (hd : h d = 1) (hf : jets U h β ≤ LinearMap.ker f)
    (hn : f (spike d) ≠ 0) {x : Jet k ι}
    (hx : ∃ a : k, x.1 = a • (1 : V k ι)) (hu : x.2.1 ∈ U) :
    f x = 0 ↔ h x.2.2 = β x.2.1 := by
  refine ⟨fun he => ?_,fun hv => LinearMap.mem_ker.mp (hf ⟨hx,hu,hv⟩)⟩
  let c := h x.2.2 - β x.2.1
  have hm : x - c • spike d ∈ jets U h β := by
    obtain ⟨a,ha⟩ := hx
    refine ⟨⟨a,by simp [spike,ha]⟩,by simpa [spike] using hu,?_⟩
    simp [spike,c,hd]
  have hy := LinearMap.mem_ker.mp (hf hm)
  rw [map_sub,he,map_smul,smul_eq_mul,sub_eq_zero] at hy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hy.symm).resolve_right hn)

private theorem zero_linear (x : Jet k ι) (c : k) (hx : x.1 = c • (1 : V k ι))
    (u v : V k ι) :
    times (0,u,v) x = (0,c • u,c • v + u*x.2.1) := by
  simp [times,hx]

private theorem split (x : Jet k ι) (a : k) (u v : V k ι) :
    times (a • (1 : V k ι),u,v) x = a • x + times (0,u,v) x := by
  obtain ⟨_,_,_⟩ := x
  simp [times]

private theorem lower_mem {x : Jet k ι} (hx : ∃ c : k, x.1 = c • (1 : V k ι))
    (hq : x.2.1 ∈ orthogonal U h) {u v : V k ι} (hu : u ∈ U) (hv : h v = β u) :
    times (0,u,v) x ∈ jets U h β := by
  obtain ⟨c,hc⟩ := hx
  rw [zero_linear x c hc]
  refine ⟨⟨0,by simp⟩,U.smul_mem _ hu,?_⟩
  change h (c • v + u*x.2.1) = β (c • u)
  rw [map_add,map_smul,hv,hq u hu,add_zero,map_smul]

/-- All products are already among the allowed continuations. -/
theorem multiply_stable [DecidableEq ι] (p : Parameters U h β) :
    Stable (multiply U h β) (jets U h β) := by
  rintro ⟨⟨r,u,v⟩,⟨a,ha⟩,hu,hv⟩ x hx
  change r = _ at ha
  subst r
  change times (a • (1 : V k ι),u,v) x ∈ jets U h β
  rw [split]
  exact (jets U h β).add_mem ((jets U h β).smul_mem _ hx)
    (lower_mem hx.1 (fun _ hw => p.2.2.1 _ hw _ hx.2.1) hu hv)

/-- One multiplication suffices to test a vector against every word. -/
private theorem ker_iff [DecidableEq ι] (p : Parameters U h β) (x : Jet k ι) :
    x ∈ LinearMap.ker (responses (multiply U h β) f) ↔
      ∀ a ∈ jets U h β, f (times a x) = 0 := by
  constructor
  · intro hx a ha
    exact congrFun (LinearMap.mem_ker.mp hx) [⟨a,ha⟩]
  · intro hx
    rw [LinearMap.mem_ker]
    funext w
    have e : ∃ a ∈ jets U h β, ∀ y, act (multiply U h β) w y = times a y := by
      induction w with
      | nil =>
        refine ⟨(1,0,0),⟨⟨1,by simp⟩,U.zero_mem,by simp⟩,fun y => ?_⟩
        simp [act,times]
      | cons a w ih =>
        obtain ⟨b,hb,e⟩ := ih
        refine ⟨_,multiply_stable p ⟨b,hb⟩ a.val a.property,fun z => ?_⟩
        rw [act,LinearMap.comp_apply,e]
        simp only [multiply,times,LinearMap.coe_mk,AddHom.coe_mk]
        congr 1
        · ring
        congr 1 <;> ring
    obtain ⟨a,ha,e⟩ := e
    change f (act (multiply U h β) w x) = 0
    rw [e,hx a ha]

/-- The value of the constant coefficient is forced on every branch,
including the ones in the radical of h. -/
private theorem constant_of_hidden [DecidableEq ι] (p : Parameters U h β) (hd : h d = 1)
    (hf : jets U h β ≤ LinearMap.ker f) (hn : f (spike d) ≠ 0) (x : Jet k ι)
    (hk : ∀ a ∈ jets U h β, f (times a x) = 0) :
    ∃ c : k, x.1 = c • (1 : V k ι) := by
  let c := h (d*x.1)
  have scale (v : V k ι) : h (v*x.1) = h v*c := by
    let w := v - h v • d
    have hw : spike w ∈ jets U h β := by
      refine ⟨⟨0,by simp [spike]⟩,U.zero_mem,?_⟩
      simp [spike,w,hd]
    have he := (vanishes_iff hd hf hn (x := times (spike w) x)
      ⟨0,by simp [times,spike]⟩ (by simp [times,spike])).mp (hk _ hw)
    simpa [times,spike,w,sub_mul,smul_mul_assoc,sub_eq_zero,c] using he
  refine ⟨c,?_⟩
  funext i
  have ea : axis k i * x.1 = x.1 i • axis k i := by
    funext j
    by_cases e : j = i
    · subst j
      simp [axis]
    · simp [axis,e]
  change x.1 i = c * 1
  rw [mul_one]
  by_cases e : h (axis k i) = 0
  · obtain ⟨hu,hv⟩ := p.2.2.2 i e
    let y : Jet k ι := (0,axis k i,β (axis k i) • d)
    have hy : y ∈ jets U h β := ⟨⟨0,by simp [y]⟩,hu,by simp [y,hd]⟩
    have he := (vanishes_iff hd hf hn (x := times y x)
      ⟨0,by simp [times,y]⟩ (by simpa [times,y,ea] using U.smul_mem (x.1 i) hu)).mp (hk _ hy)
    have ez : h (axis k i*x.2.1) = 0 := by
      have eq : axis k i*x.2.1 = x.2.1 i • axis k i := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [axis]
        · simp [axis,hj]
      rw [eq,map_smul,e,smul_zero]
    simp [times,y,ea,ez] at he
    apply mul_right_cancel₀ hv
    exact he.symm.trans (mul_comm _ _)
  · have he := scale (axis k i)
    rw [ea,map_smul,smul_eq_mul,mul_comm _ c] at he
    exact mul_right_cancel₀ e he


/-- Tests force the constant to agree, the linear term to be orthogonal,
and one scalar equation. No choice of the other coefficients of the
readout changes the orthogonal complement. -/
theorem hidden_iff [DecidableEq ι] (p : Parameters U h β) (hd : h d = 1)
    (hf : jets U h β ≤ LinearMap.ker f) (hn : f (spike d) ≠ 0) (x : Jet k ι) :
    x ∈ LinearMap.ker (responses (multiply U h β) f) ↔
    (∃ c : k, x.1 = c • (1 : V k ι)) ∧ x.2.1 ∈ orthogonal U h ∧ f x = 0 := by
  constructor
  · intro hx
    have hk := (ker_iff p x).mp hx
    obtain ⟨c,hc⟩ := constant_of_hidden p hd hf hn x hk
    refine ⟨⟨c,hc⟩,?_,congrFun (LinearMap.mem_ker.mp hx) []⟩
    intro u hu
    have hm : (0,u,β u • d) ∈ jets U h β :=
      ⟨⟨0,by simp⟩,hu,by simp [hd]⟩
    have e := hk _ hm
    rw [zero_linear x c hc] at e
    have he := (vanishes_iff hd hf hn (x := (0,c • u,c • (β u • d) + u*x.2.1))
      ⟨0,by simp⟩ (U.smul_mem _ hu)).mp e
    simpa [hd] using he
  · rintro ⟨hc,hq,he⟩
    apply (ker_iff p x).mpr
    rintro ⟨r,u,v⟩ ⟨⟨a,ha⟩,hu,hv⟩
    change r = _ at ha
    subst r
    rw [split,map_add,map_smul,he,smul_zero,zero_add]
    exact LinearMap.mem_ker.mp (hf (lower_mem hc hq hu hv))

/-- For the canonical equation the invisible space is given by the same
equation with its space of slopes enlarged to the orthogonal complement. -/
theorem hidden_residue [DecidableEq ι] (p : Parameters U h β) (hd : h d = 1) :
    LinearMap.ker (responses (multiply U h β) (residue h β)) =
      jets (orthogonal U h) h β := by
  have hn : residue h β (spike d) ≠ 0 := by rw [residue_spike,hd]; exact one_ne_zero
  apply SetLike.ext
  intro x
  rw [hidden_iff p hd (residue_kills U h β) hn]
  simp only [residue,LinearMap.coe_mk,AddHom.coe_mk,sub_eq_zero]
  rfl


/-- The residual discrepancy after a scalar observation is the orthogonal
quotient. The isomorphism takes a triple to its linear coefficient modulo U. -/
theorem hidden_quotient [DecidableEq ι] (p : Parameters U h β) (hd : h d = 1)
    (hf : jets U h β ≤ LinearMap.ker f) (hn : f (spike d) ≠ 0) :
    let K := LinearMap.ker (responses (multiply U h β) f)
    let Q := orthogonal U h
    ∃ e : (K ⧸ (jets U h β).submoduleOf K) ≃ₗ[k] (Q ⧸ U.submoduleOf Q),
      ∀ x : K, ∃ y : Q, y.val = x.val.2.1 ∧
        e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  intro K Q
  let lin : K →ₗ[k] Q :=
    { toFun := fun x => ⟨x.val.2.1, ((hidden_iff p hd hf hn x.val).mp x.property).2.1⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let q := (U.submoduleOf Q).mkQ.comp lin
  have eq : LinearMap.ker q = (jets U h β).submoduleOf K := by
    apply SetLike.ext
    intro x
    rw [LinearMap.mem_ker]
    simp only [q,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    change x.val.2.1 ∈ U ↔ x.val ∈ jets U h β
    obtain ⟨hc,_,he⟩ := (hidden_iff p hd hf hn x.val).mp x.property
    exact ⟨fun hu => ⟨hc,hu,(vanishes_iff hd hf hn hc hu).mp he⟩,fun hx => hx.2.1⟩
  have surj : Function.Surjective lin := by
    intro y
    let z : Jet k ι := (0,y.val,0)
    let x := z - (f z / f (spike d)) • spike d
    have ex : x.2.1 = y.val := by simp [x,z,spike]
    have hx : x ∈ K := by
      apply (hidden_iff p hd hf hn _).mpr
      refine ⟨⟨0,by simp [x,z,spike]⟩,ex ▸ y.property,?_⟩
      unfold x
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
    exact ⟨⟨x,hx⟩,Subtype.ext ex⟩
  have hs : Function.Surjective q := (U.submoduleOf Q).mkQ_surjective.comp surj
  refine ⟨(Submodule.quotEquivOfEq _ _ eq.symm).trans (q.quotKerEquivOfSurjective hs),
    fun x => ⟨lin x,rfl,?_⟩⟩
  rw [LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- The rank shortfall is independent of the extension parameter β and
of the choice of detector that sees the missing coefficient. -/
theorem rank_gap [Fintype ι] [DecidableEq ι] (p : Parameters U h β) (hd : h d = 1)
    (hf : jets U h β ≤ LinearMap.ker f) (hn : f (spike d) ≠ 0) :
    finrank k (LinearMap.range (responses (multiply U h β) f)) +
      finrank k (orthogonal U h ⧸ U.submoduleOf (orthogonal U h)) =
    finrank k (Jet k ι ⧸ jets U h β) := by
  let K := LinearMap.ker (responses (multiply U h β) f)
  have hA : jets U h β ≤ K := stable_ker_maximal (multiply_stable p) hf
  obtain ⟨e,_⟩ := hidden_quotient p hd hf hn
  have hz := ((jets U h β).submoduleOf K).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe hA).finrank_eq,e.finrank_eq] at hz
  have hr := (responses (multiply U h β) f).finrank_range_add_finrank_ker
  have ha := (jets U h β).finrank_quotient_add_finrank
  unfold K at hz
  omega

/-- The exact dimension threshold for retaining the quadratic discrepancy
under multiplication by every attainable jet. -/
theorem memory [Fintype ι] [DecidableEq ι] (p : Parameters U h β) (hd : h d = 1)
    (n : ℕ) :
    retains (multiply U h β) (jets U h β) (spike d) n ↔
    finrank k (Jet k ι ⧸ jets U h β) ≤
      n + finrank k (orthogonal U h ⧸ U.submoduleOf (orthogonal U h)) := by
  rw [retains_iff_rank]
  constructor
  · rintro ⟨f,hg,hn,_,hr⟩
    have hf : jets U h β ≤ LinearMap.ker f :=
      fun _ hx => LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp (hg hx)) [])
    rw [← rank_gap p hd hf hn]
    exact Nat.add_le_add_right hr _
  · intro hr
    have hn : residue h β (spike d) ≠ 0 := by rw [residue_spike,hd]; exact one_ne_zero
    have hf := residue_kills U h β
    rw [← rank_gap p hd hf hn] at hr
    exact ⟨_,stable_ker_maximal (multiply_stable p) hf,hn,inferInstance,
      Nat.le_of_add_le_add_right hr⟩

end
end HTGeometry.ConstraintRelativity.SecondOrder
