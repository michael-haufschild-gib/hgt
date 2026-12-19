import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ProjectiveLaws

/-!
# Three identical sites without prescribed transfers

A reading is a pair (x,y mod M). The known multiplier u acts by x ↦ T(u)x
mod M. Three sites share u and have no other restrictions on pairs. Candidate
joint laws are arbitrary subalgebras with those proper images. In particular
no transfer, diagonal or individual vector is required to be in the law.

At each site the changes preserving such a law form an invariant subspace
upstairs. Its quotient is exactly the whole discrepancy. Every possible
invariant subspace arises. Hence the smallest codimension of a joint law
excluding a reading placed at one site equals the memory needed to detect it
by the original two-layer operations. The projection of the full moduli to
one site is explicit, even when different joint laws have the same kernel.
-/

namespace HTGeometry.ConstraintRelativity.ThreeCopies
open Module Continuation TwoLayers JointLaw
noncomputable section

variable {k U X Y : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- Local terminal measurements take values modulo the given row space. -/
def reduce (X : Type*) [AddCommGroup X] [Module k X] (M : Submodule k Y) :
    X × Y →ₗ[k] X × (Y ⧸ M) :=
  LinearMap.prodMap LinearMap.id M.mkQ

theorem reduce_onto (X : Type*) [AddCommGroup X] [Module k X] (M : Submodule k Y) :
    Function.Surjective (reduce X M) := by
  rintro ⟨x,y⟩
  obtain ⟨z,rfl⟩ := M.mkQ_surjective y
  exact ⟨(x,z),rfl⟩

theorem ker_reduce (X : Type*) [AddCommGroup X] [Module k X] (M : Submodule k Y) :
    LinearMap.ker (reduce X M) = rows X M := by
  rw [reduce,LinearMap.ker_prodMap,LinearMap.ker_id,Submodule.ker_mkQ]
  rfl

/-- The row space enters via the local product. -/
def reduced (T : U →ₗ[k] X →ₗ[k] Y) (M : Submodule k Y) :
    U →ₗ[k] X →ₗ[k] (Y ⧸ M) :=
  (LinearMap.compRight k M.mkQ).comp T

theorem reduce_step (T : U →ₗ[k] X →ₗ[k] Y) (M : Submodule k Y) (u : U) (v : X × Y) :
    reduce X M (step T u v) = step (reduced T M) u (reduce X M v) := rfl

abbrev Triples (U X : Type*) (M : Submodule k Y) := Data U X (Y ⧸ M)

def site (U X : Type*) [AddCommGroup U] [Module k U] [AddCommGroup X] [Module k X]
    (M : Submodule k Y) (i : Fin 3) : X × Y →ₗ[k] Triples U X M :=
  (LinearMap.inr k U (Fin 3 → X × (Y ⧸ M))).comp
    ((LinearMap.single k (fun _ : Fin 3 => X × (Y ⧸ M)) i).comp (reduce X M))

/-- Only the proper images and closure under the local product are imposed. -/
def Admissible (T : U →ₗ[k] X →ₗ[k] Y) (M : Submodule k Y)
    (A : Submodule k (Triples U X M)) : Prop :=
  Full (system (reduced T M) ⊥) A ∧ ∀ v ∈ A, ∀ w ∈ A, product (reduced T M) v w ∈ A

variable {T : U →ₗ[k] X →ₗ[k] Y} {M : Submodule k Y}
  {A : Submodule k (Triples U X M)}

theorem Admissible.represent (h : Admissible T M A) (i : Fin 3) (v : Triples U X M) :
    ∃ x, v - site U X M i x ∈ A := by
  obtain ⟨w,hw,ha⟩ := h.1 i v
  obtain ⟨x,hx⟩ := reduce_onto X M (w.2 i)
  have e : site U X M i x = w := by
    change put U i (reduce X M x) = w
    rw [hx]
    refine Prod.ext hw.1.symm ?_
    funext j
    by_cases he : j = i
    · subst j; simp [put]
    · simp [put,he,hw.2 j he]
  exact ⟨x,by rwa [e]⟩

/-- One site supplies the full discrepancy, including its dimension. -/
def Admissible.discrepancy (h : Admissible T M A) (i : Fin 3) :
    ((X × Y) ⧸ A.comap (site U X M i)) ≃ₗ[k] (Triples U X M ⧸ A) := by
  let F := A.mkQ.comp (site U X M i)
  have hk : A.comap (site U X M i) = LinearMap.ker F := by
    unfold F
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨v,rfl⟩ := A.mkQ_surjective y
    obtain ⟨x,hx⟩ := h.represent i v
    exact ⟨x,(Submodule.Quotient.eq A).mpr (by simpa only [neg_sub] using A.neg_mem hx)⟩
  exact (Submodule.quotEquivOfEq _ _ hk).trans (F.quotKerEquivOfSurjective hs)

private theorem product_site (T : U →ₗ[k] X →ₗ[k] Y) (M : Submodule k Y)
    (i : Fin 3) (v : Triples U X M) (x : X × Y) :
    product (reduced T M) v (site U X M i x) = site U X M i (step T v.1 x) := by
  change product (reduced T M) v (put U i (reduce X M x)) = put U i (reduce X M (step T v.1 x))
  rw [reduce_step]
  refine Prod.ext rfl ?_
  funext j
  by_cases hj : j = i
  · subst j; simp [product,put,step_apply]
  · simp [product,put,hj,step_apply]

theorem Admissible.lift (h : Admissible T M A) (u : U) :
    ∃ v ∈ A, v.1 = u := by
  obtain ⟨w,hw,ha⟩ := h.1 0 (u,0)
  exact ⟨_,ha,show u - w.1 = u by rw [hw.1,sub_zero]⟩

theorem Admissible.kernel (h : Admissible T M A) (i : Fin 3) :
    rows X M ≤ A.comap (site U X M i) ∧ Stable (step T) (A.comap (site U X M i)) := by
  constructor
  · intro x hx
    have eq := LinearMap.mem_ker.mp (show x ∈ LinearMap.ker (reduce X M) by rwa [ker_reduce])
    change put U i (reduce X M x) ∈ A
    rw [eq]
    rw [put,Pi.single_zero]
    exact A.zero_mem
  · intro u x hx
    obtain ⟨v,hv,rfl⟩ := h.lift u
    change site U X M i (step T v.1 x) ∈ A
    rw [← product_site]
    exact h.2 _ hv _ hx

/-- Every possible single-site kernel occurs, and its codimension is exact. -/
theorem site_kernels (T : U →ₗ[k] X →ₗ[k] Y) (M : Submodule k Y)
    (i : Fin 3) (P : Submodule k (X × Y)) :
    (∃ A, Admissible T M A ∧ A.comap (site U X M i) = P) ↔
      rows X M ≤ P ∧ Stable (step T) P := by
  constructor
  · rintro ⟨A,h,rfl⟩
    exact h.kernel i
  · rintro ⟨hm,hs⟩
    let Q := P.map (reduce X M)
    have he : Q.comap (reduce X M) = P := by
      rw [show Q = P.map _ from rfl,Submodule.comap_map_eq,ker_reduce,sup_eq_left.mpr hm]
    have hq : Stable (step (reduced T M)) Q := by
      rintro u _ ⟨x,hx,rfl⟩
      rw [← reduce_step]
      exact Submodule.mem_map_of_mem (hs u x hx)
    refine ⟨shared U Q, ⟨full _ _ _, ?_⟩, ?_⟩
    · intro v hv w hw
      change total (k := k) (product (reduced T M) v w) ∈ Q
      rw [total_product]
      exact Q.add_mem (hq _ _ hw) (hq _ _ hv)
    · ext x
      change total (k := k) (put U i (reduce X M x)) ∈ Q ↔ x ∈ P
      rw [total_put]
      exact (SetLike.ext_iff.mp he x)

/-- Minimum codimension of an unmarked joint law excluding a single-site
reading. This equality puts the rows into the local algebra itself. -/
theorem intrinsic_cost (T : U →ₗ[k] X →ₗ[k] Y) (M : Submodule k Y)
    (i : Fin 3) (x : X × Y) (n : ℕ) :
    (∃ A, Admissible T M A ∧ site U X M i x ∉ A ∧
      FiniteDimensional k (Triples U X M ⧸ A) ∧ finrank k (Triples U X M ⧸ A) ≤ n) ↔
    retains (step T) (rows X M) x n := by
  constructor
  · rintro ⟨A,ha,hx,hf,hn⟩
    let e := ha.discrepancy i
    exact ⟨_,(ha.kernel i).1,(ha.kernel i).2,hx,
      Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,e.finrank_eq.le.trans hn⟩
  · rintro ⟨P,hm,hs,hx,hf,hn⟩
    obtain ⟨A,ha,rfl⟩ := (site_kernels T M i P).mpr ⟨hm,hs⟩
    let e := ha.discrepancy i
    exact ⟨A,ha,hx,Module.Finite.of_surjective e.toLinearMap e.surjective,e.finrank_eq.ge.trans hn⟩

/-- A multiplier kills the discrepancy at one site if and only if it
kills it at every other site. This needs no equivariance of the law. -/
theorem Admissible.common (h : Admissible T M A) (i j : Fin 3) (u : U) :
    (∀ x, site U X M i (step T u x) ∈ A) → ∀ x, site U X M j (step T u x) ∈ A := by
  intro he x
  obtain ⟨y,hy⟩ := h.represent i (site U X M j x)
  obtain ⟨v,hv,rfl⟩ := h.lift u
  have hs := h.2 v hv _ hy
  change bilinear (reduced T M) v (site U X M j x - site U X M i y) ∈ A at hs
  rw [map_sub] at hs
  change product (reduced T M) v (site U X M j x) - product (reduced T M) v (site U X M i y) ∈ A at hs
  rw [product_site,product_site] at hs
  simpa only [sub_add_cancel] using A.add_mem hs (he y)

open ProjectiveTests

variable {K ι : Type*} [Field K] [Fintype ι] {d : ℕ}

abbrev LocalData (M : Submodule K (Form K ι (d+1))) :=
  Triples (Form K ι d) (Form K ι 1) M

abbrev place (M : Submodule K (Form K ι (d+1))) (i : Fin 3) :=
  site (Form K ι d) (Form K ι 1) M i

/-- The possible two-dimensional discrepancy kernels on any site of any
admissible law are exactly the projective evaluations with their shears. -/
theorem local_coupling (M : Submodule K (Form K ι (d+1))) (i : Fin 3)
    (b : Form K ι (d+1)) (P : Submodule K (Pair K ι d)) :
    (∃ A : Submodule K (LocalData M), Admissible (multipliers K ι d) M A ∧
      A.comap (place M i) = P ∧ place M i (0,b) ∉ A ∧
      finrank K (LocalData M ⧸ A) ≤ 2) ↔
    ∃ (c : ι → K) (u : Dual K (Form K ι 1)), (∃ j, c j ≠ 0) ∧
      M ≤ LinearMap.ker (atPoint c (d+1)) ∧ atPoint c (d+1) b ≠ 0 ∧ P = coupling c d u := by
  rw [← kernels]
  constructor
  · rintro ⟨A,ha,rfl,hb,hn⟩
    exact ⟨(ha.kernel i).1,(ha.kernel i).2,hb,(ha.discrepancy i).finrank_eq.le.trans hn⟩
  · rintro ⟨hm,hs,hb,hn⟩
    obtain ⟨A,ha,rfl⟩ := (site_kernels (multipliers K ι d) M i P).mpr ⟨hm,hs⟩
    exact ⟨A,ha,rfl,hb,(ha.discrepancy i).finrank_eq.ge.trans hn⟩

omit [Fintype ι] in
private theorem read_action {M : Submodule K (Form K ι (d+1))}
    {A : Submodule K (LocalData M)} (ha : Admissible (multipliers K ι d) M A)
    {c : ι → K} (hc : ∃ j, c j ≠ 0) {u : Dual K (Form K ι 1)} {i : Fin 3}
    (eq : A.comap (place M i) = coupling c d u) (j : Fin 3) (p : Form K ι d) :
    (∀ x, place M j (step multiply p x) ∈ A) ↔ atPoint c d p = 0 := by
  have hi (x : Pair K ι d) :
      place M i (step multiply p x) ∈ A ↔ atPoint c d p * atPoint c 1 x.1 = 0 := by
    change step multiply p x ∈ A.comap (place M i) ↔ _
    rw [eq,step_apply,mem_coupling]
    simp only [map_zero,true_and,zero_add,atPoint_mul]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := atPoint_nonzero hc 1
    exact (mul_eq_zero.mp ((hi (x,0)).mp (ha.common j i p h (x,0)))).resolve_right hx
  · intro h
    exact ha.common i j p fun x => (hi x).mpr (by rw [h,zero_mul])

/-- A law of codimension at most two excluding b on one site determines a
projective point. Its action kernel is the same at every site. -/
theorem intrinsic_direction {M : Submodule K (Form K ι (d+1))}
    {A : Submodule K (LocalData M)} (ha : Admissible (multipliers K ι d) M A)
    {i : Fin 3} {b : Form K ι (d+1)} (hb : place M i (0,b) ∉ A)
    (hn : finrank K (LocalData M ⧸ A) ≤ 2) :
    ∃ c : ι → K, (∃ j, c j ≠ 0) ∧ M ≤ LinearMap.ker (atPoint c (d+1)) ∧
      atPoint c (d+1) b ≠ 0 ∧ ∀ (j : Fin 3) (p : Form K ι d),
      (∀ x, place M j (step multiply p x) ∈ A) ↔ atPoint c d p = 0 := by
  obtain ⟨c,u,hc,hm,he,eq⟩ :=
    (local_coupling M i b (A.comap (place M i))).mp ⟨A,ha,rfl,hb,hn⟩
  exact ⟨c,hc,hm,he,read_action ha hc eq⟩

/-- Recover the full set of projective directions where b is visible, as
kernels of the multiplier action. Both inclusions concern the same local
algebra and impose no marked elements on a candidate joint subalgebra. -/
theorem directions (M : Submodule K (Form K ι (d+1))) (b : Form K ι (d+1))
    (i : Fin 3) (N : Submodule K (Form K ι d)) :
    (∃ A : Submodule K (LocalData M), Admissible (multipliers K ι d) M A ∧
      place M i (0,b) ∉ A ∧ finrank K (LocalData M ⧸ A) = 2 ∧
      ∀ (j : Fin 3) (p : Form K ι d),
        (∀ x, place M j (step multiply p x) ∈ A) ↔ p ∈ N) ↔
    ∃ c : ι → K, (∃ j, c j ≠ 0) ∧ M ≤ LinearMap.ker (atPoint c (d+1)) ∧
      atPoint c (d+1) b ≠ 0 ∧ N = LinearMap.ker (atPoint c d) := by
  constructor
  · rintro ⟨A,ha,hb,hn,he⟩
    obtain ⟨c,hc,hm,hy,hh⟩ := intrinsic_direction ha hb hn.le
    exact ⟨c,hc,hm,hy,SetLike.ext fun p => (he i p).symm.trans (hh i p)⟩
  · rintro ⟨c,hc,hm,hy,rfl⟩
    obtain ⟨A,ha,he,hb,_⟩ := (local_coupling M i b (coupling c d 0)).mpr
      ⟨c,0,hc,hm,hy,rfl⟩
    have hn : finrank K (LocalData M ⧸ A) = 2 := by
      rw [← (ha.discrepancy i).finrank_eq]
      change finrank K (Pair K ι d ⧸ A.comap (place M i)) = 2
      rw [he,coupling_codim hc]
    exact ⟨A,ha,hb,hn,read_action ha hc he⟩

omit [Fintype ι] in
private theorem point_of_action {c : ι → K} (hc : ∃ i, c i ≠ 0) (x : Form K ι 1) (d : ℕ) :
    atPoint c 1 x = 0 ↔ ∀ p : Form K ι d, multiply p x ∈ LinearMap.ker (atPoint c (d+1)) := by
  constructor
  · intro h p
    rw [LinearMap.mem_ker,atPoint_mul,h,mul_zero]
  · intro h
    obtain ⟨p,hp⟩ := atPoint_nonzero hc d
    have he := LinearMap.mem_ker.mp (h p)
    rw [atPoint_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hp

/-- For positive multiplier degree, the action kernel is a faithful
coordinate on the set of projective directions, in all characteristics. -/
theorem projective_kernel {c e : ι → K} (hc : ∃ i, c i ≠ 0) (he : ∃ i, e i ≠ 0) (d : ℕ) :
    LinearMap.ker (atPoint c (d+1)) = LinearMap.ker (atPoint e (d+1)) ↔
      ∃ a : K, a ≠ 0 ∧ e = a • c := by
  constructor
  · intro h
    have h1 (x : Form K ι 1) : atPoint c 1 x = 0 ↔ atPoint e 1 x = 0 := by
      rw [point_of_action hc x d,point_of_action he x d,h]
    have heq : coupling c 0 0 = coupling e 0 0 := by
      ext x
      simp only [mem_coupling, LinearMap.zero_apply,zero_add,h1]
    obtain ⟨a,ha,hc',_⟩ := (coupling_eq hc he 0 0 0).mp heq
    exact ⟨a,ha,hc'⟩
  · rintro ⟨a,ha,rfl⟩
    ext p
    rw [LinearMap.mem_ker, LinearMap.mem_ker,scale,LinearMap.smul_apply,smul_eq_mul,
      mul_eq_zero,or_iff_right (pow_ne_zero _ ha)]

end
end HTGeometry.ConstraintRelativity.ThreeCopies
