import GaloisForLFunctions.HTGeometry.ConstraintRelativity.TwoLayers
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JointMemory

/-!
# Three copies with a common multiplier

One copy has two layers X and Y. A multiplier from U sends X into Y.
Three copies share their multiplier and can exchange equal and opposite
data freely. On deleting any one copy no constraints remain except the
common multiplier. The joint laws above these transfers, and all detector
dimensions, are those of the original family X → Y. The product is
commutative and all triple products vanish.
-/

namespace HTGeometry.ConstraintRelativity.ThreeCopies
open Module Continuation TwoLayers JointLaw
noncomputable section

variable {k U X Y : Type*} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

abbrev Data (U X Y : Type*) := U × (Fin 3 → X × Y)

/-- Independent local changes on one copy. -/
def changesAt (k U X Y : Type*) [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (i : Fin 3) : Submodule k (Data U X Y) where
  carrier := {v | v.1 = 0 ∧ ∀ j, j ≠ i → v.2 j = 0}
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  add_mem' := fun {v w} hv hw => ⟨by simp [hv.1,hw.1],
    fun j hj => by simp [hv.2 j hj,hw.2 j hj]⟩
  smul_mem' := fun a v hv => ⟨by simp [hv.1],fun j hj => by simp [hv.2 j hj]⟩

/-- The kernel consists of the common multipliers and opposite transfers. -/
def total : Data U X Y →ₗ[k] X × Y where
  toFun v := ∑ i, v.2 i
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum]

def put (U : Type*) [Zero U] (i : Fin 3) (x : X × Y) : Data U X Y :=
  (0, Pi.single i x)

theorem total_put (U : Type*) [AddCommGroup U] [Module k U] (i : Fin 3) (v : X × Y) :
    total (k := k) (put U i v) = v := by
  simp [total,put,Pi.single_apply]

theorem total_onto : Function.Surjective (total (k := k) (U := U) (X := X) (Y := Y)) :=
  fun v => ⟨put U 0 v,total_put U 0 v⟩

/-- The joint constraint on the sum of the three readings. -/
def shared (U : Type*) [AddCommGroup U] [Module k U] (P : Submodule k (X × Y)) :=
  P.comap (total (U := U))

def product (T : U →ₗ[k] X →ₗ[k] Y) (v w : Data U X Y) : Data U X Y :=
  (0, fun i => step T v.1 (w.2 i) + step T w.1 (v.2 i))

theorem product_comm (T : U →ₗ[k] X →ₗ[k] Y) (v w : Data U X Y) :
    product T v w = product T w v := by
  unfold product
  congr 1
  funext i
  exact add_comm _ _

theorem triple (T : U →ₗ[k] X →ₗ[k] Y) (u v w : Data U X Y) :
    product T u (product T v w) = 0 := by
  refine Prod.ext rfl ?_
  funext i
  simp [product,step_apply]

theorem product_assoc (T : U →ₗ[k] X →ₗ[k] Y) (u v w : Data U X Y) :
    product T (product T u v) w = product T u (product T v w) := by
  rw [product_comm T (product T u v), triple, triple]

private theorem product_add (T : U →ₗ[k] X →ₗ[k] Y) (u v w : Data U X Y) :
    product T u (v+w) = product T u v + product T u w := by
  apply Prod.ext
  · exact (zero_add _).symm
  · funext i
    simp only [product, Prod.snd_add, Pi.add_apply, Prod.fst_add, step_apply,
      map_add, LinearMap.add_apply,Prod.mk_add_mk]
    exact Prod.ext (by simp) (add_add_add_comm _ _ _ _)

private theorem product_smul (T : U →ₗ[k] X →ₗ[k] Y) (a : k) (v w : Data U X Y) :
    product T v (a • w) = a • product T v w := by
  apply Prod.ext
  · exact (smul_zero a).symm
  · funext i
    simp [product,step_apply,smul_add]

def bilinear (T : U →ₗ[k] X →ₗ[k] Y) : Data U X Y →ₗ[k] Data U X Y →ₗ[k] Data U X Y where
  toFun v :=
    { toFun := product T v
      map_add' := product_add T v
      map_smul' := fun a w => product_smul T a v w }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change product T (u+v) w = product T u w + product T v w
    rw [product_comm T (u+v), product_add, product_comm T w u, product_comm T w v]
  map_smul' a v := by
    apply LinearMap.ext
    intro w
    change product T (a • v) w = a • product T v w
    rw [product_comm T (a • v), product_smul, product_comm T w v]

theorem total_product (T : U →ₗ[k] X →ₗ[k] Y) (v w : Data U X Y) :
    total (k := k) (product T v w) = step T v.1 (total (k := k) w) + step T w.1 (total (k := k) v) := by
  change (∑ i, (step T v.1 (w.2 i) + step T w.1 (v.2 i))) =
    step T v.1 (∑ i, w.2 i) + step T w.1 (∑ i, v.2 i)
  rw [map_sum,map_sum,Finset.sum_add_distrib]

/-- The only marked elements are the transfers, multipliers and prescribed rows. -/
def system (T : U →ₗ[k] X →ₗ[k] Y) (M : Submodule k Y) :
    System k (Data U X Y) (Fin 3) Empty Unit where
  required := shared U (rows X M)
  op := Empty.elim
  prod _ := bilinear T
  omitted := changesAt k U X Y

theorem local_action (T : U →ₗ[k] X →ₗ[k] Y) (M : Submodule k Y) :
    Local (system T M) := by
  have h (i : Fin 3) (v w : Data U X Y) (hw : w ∈ changesAt k U X Y i) :
      product T v w ∈ changesAt k U X Y i := by
    refine ⟨rfl,fun j hj => ?_⟩
    simp [product,hw.1,hw.2 j hj,step_apply]
  intro i a w hw
  cases a with
  | unary a => exact a.elim
  | left b v => exact h i v w hw
  | right b v =>
    change product T w v ∈ changesAt k U X Y i
    rw [product_comm]
    exact h i v w hw

theorem separate_sites (T : U →ₗ[k] X →ₗ[k] Y) (M : Submodule k Y) :
    Separate (system T M) := by
  intro i j _ _ v hv w hw
  change product T v w = 0
  refine Prod.ext rfl ?_
  funext p
  simp [product,step_apply,hv.1,hw.1]

theorem full (T : U →ₗ[k] X →ₗ[k] Y) (M : Submodule k Y) (P : Submodule k (X × Y)) :
    Full (system T M) (shared U P) := by
  intro i x
  refine ⟨put U i (total (k := k) x), ⟨rfl,?_⟩, ?_⟩
  · intro j hj
    simp [put,hj]
  · change total (k := k) (x - put U i (total (k := k) x)) ∈ P
    rw [map_sub,total_put,sub_self]
    exact P.zero_mem

variable {T : U →ₗ[k] X →ₗ[k] Y} {M : Submodule k Y}

/-- Subspaces containing the transfers descend without loss. -/
theorem descent {A : Submodule k (Data U X Y)} (he : shared U (rows X M) ≤ A) :
    shared U (A.map total) = A := by
  rw [shared, Submodule.comap_map_eq]
  apply sup_eq_left.mpr
  intro x hx
  apply he
  change total (k := k) x ∈ rows X M
  rw [LinearMap.mem_ker.mp hx]
  exact Submodule.zero_mem _

theorem total_shared (U : Type*) [AddCommGroup U] [Module k U] (P : Submodule k (X × Y)) :
    (shared U P).map total = P := Submodule.map_comap_eq_of_surjective total_onto _

theorem le_shared_iff {P Q : Submodule k (X × Y)} :
    shared U P ≤ shared U Q ↔ P ≤ Q := by
  constructor
  · intro h
    have e := Submodule.map_mono (f := total) h
    rw [total_shared,total_shared] at e
    exact e
  · exact fun h _ hx => h hx

theorem closed_sum {P : Submodule k (X × Y)} (hm : rows X M ≤ P)
    (hs : Stable (step T) P) : Law (system T M) (shared U P) := by
  refine ⟨fun _ hx => (le_shared_iff.mpr hm) hx,fun a => a.elim,?_⟩
  intro b v hv w hw
  change total (k := k) (product T v w) ∈ P
  rw [total_product]
  exact P.add_mem (hs _ _ hw) (hs _ _ hv)

theorem base_law (T : U →ₗ[k] X →ₗ[k] Y) (M : Submodule k Y) :
    Law (system T M) (shared U (rows X M)) := by
  apply closed_sum le_rfl
  intro a v hv
  have hx : v.1 = 0 := (Submodule.mem_prod.mp hv).1
  rw [step_apply,hx,map_zero]
  exact Submodule.zero_mem _

private theorem shared_control {P : Submodule k (X × Y)}
    (hs : Stable (control (system T M) (shared U (rows X M))) (shared U P)) :
    Stable (step T) P := by
  intro u v hv
  have hm : (u,0) ∈ shared U (rows X M) := by
    change total (k := k) (u,(0 : Fin 3 → X × Y)) ∈ rows X M
    simp [total]
  have ht : put U 0 v ∈ shared U P := by
    change total (k := k) (put U 0 v) ∈ P
    rwa [total_put]
  have h := hs (.left () ⟨(u,0),hm⟩) _ ht
  change total (k := k) (product T (u,0) (put U 0 v)) ∈ P at h
  rw [total_product,total_put] at h
  have hz : total (k := k) (u,(0 : Fin 3 → X × Y)) = 0 := by simp [total]
  rw [hz,map_zero,add_zero] at h
  exact h

/-- All competing laws above the prescribed transfers have this form,
and they all give exactly the same proper images. -/
theorem classification (A : Submodule k (Data U X Y)) :
    Law (system T M) A ↔
      ∃! P : Submodule k (X × Y), rows X M ≤ P ∧ Stable (step T) P ∧ A = shared U P := by
  constructor
  · intro h
    have he : shared U (rows X M) ≤ A := fun x hx => h.marked x hx
    have hp := descent he
    have hs := h.stable he
    refine ⟨A.map total, ⟨(le_shared_iff (U := U)).mp (by rw [hp]; exact he), shared_control (T := T) (M := M) ?_,
      hp.symm⟩, ?_⟩
    · rwa [hp]
    · rintro Q ⟨_,_,hq⟩
      rw [hq, total_shared]
  · rintro ⟨P,⟨hm,hs,rfl⟩,_⟩
    exact closed_sum hm hs

/-- Removing the transfer kernel preserves the entire discrepancy quotient. -/
def difference (U : Type*) [AddCommGroup U] [Module k U] (P : Submodule k (X × Y)) :
    (Data U X Y ⧸ shared U P) ≃ₗ[k] ((X × Y) ⧸ P) := by
  let q := P.mkQ.comp (total (U := U))
  have he : shared U P = LinearMap.ker q := by
    unfold q
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
    rfl
  exact (Submodule.quotEquivOfEq _ _ he).trans
    (q.quotKerEquivOfSurjective (P.mkQ_surjective.comp total_onto))

/-- The operator model with three freely exchangeable sites has exactly
the original detector dimensions on every marked input. -/
theorem memory (T : U →ₗ[k] X →ₗ[k] Y) (M : Submodule k Y) (v : Data U X Y) (n : ℕ) :
    retains (control (system T M) (shared U (rows X M))) (shared U (rows X M)) v n ↔
      retains (step T) (rows X M) (total (k := k) v) n := by
  constructor
  · rintro ⟨A,he,hs,hv,hfin,hn⟩
    have ha := law_of_stable (separate_sites T M) (base_law T M) (full _ _ _)
      (show (0 : Fin 3) ≠ 1 by decide) he hs
    obtain ⟨P,⟨hm,hp,rfl⟩,_⟩ := (classification A).mp ha
    have e := difference U P
    exact ⟨P,hm,hp,hv,Module.Finite.of_surjective e.toLinearMap e.surjective,
      e.finrank_eq.ge.trans hn⟩
  · rintro ⟨P,hm,hp,hv,hfin,hn⟩
    have he := (le_shared_iff (U := U)).mpr hm
    have e := difference U P
    exact ⟨shared U P, he, (closed_sum hm hp).stable he, hv,
      Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
      e.finrank_eq.le.trans hn⟩

end
end HTGeometry.ConstraintRelativity.ThreeCopies
