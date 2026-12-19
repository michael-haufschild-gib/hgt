import GaloisForLFunctions.HTGeometry.ConstraintRelativity.StateInclusion

/-!
# Recognition of a diagram of local questions

Feed the dual of each site algebra into one vector space M.
Read a covector on M as a tuple of local values; let W be the
subspace of all such tuples. Assume the sites span M. A tuple b
acts by one linear operator on all the sites precisely when bW
is contained in W. Thus the compatible controls form the multiplier
algebra of W. If the constant tuple is among the observations,
the diagram is itself the dual of a joint law precisely when W is
closed under multiplication.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Configuration
open Module RelativeDuality Continuation
noncomputable section
variable {k B ι : Type*} [Field k] [CommRing B] [Algebra k B]
  {D : ι → Type*} [∀ i, CommRing (D i)] [∀ i, Algebra k (D i)]
  {A L H : Subalgebra k B} {π : (i : ι) → B →ₐ[k] D i}

namespace Diagram
variable {M : Type*} [AddCommGroup M] [Module k M] [∀ i, FiniteDimensional k (D i)]
    {r : (i : ι) → Dual k (D i) →ₗ[k] M}

abbrev Data (D : ι → Type*) := (i : ι) → D i

def observe (r : (i : ι) → Dual k (D i) →ₗ[k] M) :
    Dual k M →ₗ[k] Data D where
  toFun z i := (evalEquiv k (D i)).symm (z.comp (r i))
  map_add' z w := by
    funext i
    change (evalEquiv k (D i)).symm ((z+w).comp (r i)) =
      (evalEquiv k (D i)).symm (z.comp (r i)) + (evalEquiv k (D i)).symm (w.comp (r i))
    rw [← map_add];rfl
  map_smul' c z := by
    funext i
    change (evalEquiv k (D i)).symm ((c • z).comp (r i)) =
      c • (evalEquiv k (D i)).symm (z.comp (r i))
    rw [← map_smul];rfl

theorem local_pair (z : Dual k M) (i : ι) (f : Dual k (D i)) :
    f (observe r z i) = z (r i f) :=
  LinearMap.congr_fun ((evalEquiv k (D i)).apply_symm_apply (z.comp (r i))) f

def readings (r : (i : ι) → Dual k (D i) →ₗ[k] M) := LinearMap.range (observe r)

def Fits (r : (i : ι) → Dual k (D i) →ₗ[k] M) (b : Data D) (T : End k M) :=
  ∀ i f, T (r i f) = r i (times (b i) f)

theorem fits_iff (b : Data D) (T : End k M) :
    Fits r b T ↔ ∀ z, observe r (z.comp T) = b * observe r z := by
  constructor
  · intro h z
    funext i
    apply dual_ext (k := k)
    intro f
    rw [local_pair,LinearMap.comp_apply,h,← local_pair,times_apply]
    rfl
  · intro h i f
    apply dual_ext (k := k)
    intro z
    change z.comp T (r i f) = _
    rw [← local_pair,← local_pair,h,times_apply]
    rfl

/-- The subalgebra of multipliers preserving a linear space. -/
def stabilizer (W : Submodule k B) : Subalgebra k B where
  carrier := {b | ∀ x ∈ W, b*x ∈ W}
  one_mem' x hx := by rwa [one_mul]
  zero_mem' x _ := by rw [zero_mul];exact W.zero_mem
  add_mem' h g x hx := by rw [add_mul];exact W.add_mem (h x hx) (g x hx)
  mul_mem' h g x hx := by rw [mul_assoc];exact h _ (g x hx)
  algebraMap_mem' c x hx := by rw [← Algebra.smul_def];exact W.smul_mem _ hx

theorem inside {W : Submodule k B} (h : (1 : B) ∈ W) : (stabilizer W).toSubmodule ≤ W := by
  intro a ha
  simpa only [mul_one] using ha 1 h

theorem idempotent (A : Subalgebra k B) : stabilizer A.toSubmodule = A := by
  apply le_antisymm
  · exact inside (W := A.toSubmodule) A.one_mem
  · exact fun _ ha _ hx => A.mul_mem ha hx

def controls (r : (i : ι) → Dual k (D i) →ₗ[k] M) := stabilizer (readings r)

variable [FiniteDimensional k M]

theorem realizable (ht : Function.Injective (observe r)) (b : Data D) :
    b ∈ controls r ↔ ∃! T : End k M, Fits r b T := by
  constructor
  · intro hb
    let E := LinearEquiv.ofInjective (observe r) ht
    let F : Dual k M →ₗ[k] readings r :=
      ((LinearMap.mul k (Data D) b).comp (observe r)).codRestrict _
        (fun z => hb _ (show observe r z ∈ readings r from ⟨z,rfl⟩))
    let G := E.symm.toLinearMap.comp F
    let T := (evalEquiv k M).symm.toLinearMap.comp
      (G.dualMap.comp (evalEquiv k M).toLinearMap)
    have he (z : Dual k M) : z.comp T = G z := by
      ext u
      exact LinearMap.congr_fun ((evalEquiv k M).apply_symm_apply
        (G.dualMap (evalEquiv k M u))) z
    have hT : Fits r b T := by
      apply (fits_iff b T).mpr
      intro z
      rw [he]
      exact congrArg Subtype.val (E.apply_symm_apply (F z))
    refine ⟨T,hT,?_⟩
    intro S hS
    ext u
    apply dual_ext (k := k)
    intro z
    have hx := ht (((fits_iff b S).mp hS z).trans ((fits_iff b T).mp hT z).symm)
    exact LinearMap.congr_fun hx u
  · rintro ⟨T,hT,_⟩ _ ⟨z,rfl⟩
    exact ⟨_,(fits_iff b T).mp hT z⟩

variable {W : Submodule k B}

theorem closed_iff (h : (1 : B) ∈ W) :
    (stabilizer W).toSubmodule = W ↔ ∀ a ∈ W, ∀ b ∈ W, a*b ∈ W :=
  ⟨fun he a ha => (show a ∈ stabilizer W from (show a ∈ (stabilizer W).toSubmodule by rw [he]; exact ha)),
    fun hm => le_antisymm (inside h) hm⟩

/-- Evaluation at a single site. -/
def coordinates (k : Type*) [Field k] (D : ι → Type*) [∀ i, CommRing (D i)]
    [∀ i, Algebra k (D i)] (i : ι) : Data D →ₐ[k] D i := Pi.evalAlgHom k D i

omit [∀ i, FiniteDimensional k (D i)] in
theorem coordinate_sep : Separates (coordinates k D) := fun _ _ h => funext h

section
variable [Fintype ι]

theorem standard (A : Subalgebra k (Data D)) (a : A) :
    observe (view (coordinates k D) A) (evalEquiv k A a) = a.val := by
  funext i
  apply dual_ext (k := k)
  intro f
  rw [local_pair,evalEquiv_apply,Dual.eval_apply,at_view]
  rfl

theorem law_diagram (A : Subalgebra k (Data D)) :
    readings (view (coordinates k D) A) = A.toSubmodule := by
  ext a
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := (evalEquiv k A).surjective z
    rw [standard]
    exact x.property
  · intro ha
    exact ⟨_,standard A ⟨a,ha⟩⟩

theorem standard_total (A : Subalgebra k (Data D)) :
    Function.Injective (observe (view (coordinates k D) A)) := by
  intro z w
  obtain ⟨a,rfl⟩ := (evalEquiv k A).surjective z
  obtain ⟨b,rfl⟩ := (evalEquiv k A).surjective w
  rw [standard,standard]
  exact fun h => congrArg (evalEquiv k A) (Subtype.ext h)
end

/-- All joint observations are translates of a single normalized one. -/
def Cyclic (r : (i : ι) → Dual k (D i) →ₗ[k] M) (z : Dual k M) :=
  ∀ v : Dual k M, ∃ b T, Fits r b T ∧ v = z.comp T

theorem cyclic_iff (ht : Function.Injective (observe r)) {z : Dual k M}
    (hz : observe r z = 1) :
    Cyclic r z ↔ (controls r).toSubmodule = readings r := by
  have hone : (1 : Data D) ∈ readings r := ⟨z,hz⟩
  constructor
  · intro h
    refine le_antisymm (inside hone) ?_
    rintro _ ⟨v,rfl⟩
    obtain ⟨b,T,hT,rfl⟩ := h v
    rw [(fits_iff _ _).mp hT,hz,mul_one]
    intro a ha
    obtain ⟨w,rfl⟩ := ha
    exact ⟨_,(fits_iff _ _).mp hT w⟩
  · intro h v
    have hb : observe r v ∈ (controls r).toSubmodule := by rw [h];exact ⟨v,rfl⟩
    obtain ⟨T,hT,_⟩ := (realizable ht _).mp hb
    refine ⟨_,T,hT,ht ?_⟩
    rw [(fits_iff _ _).mp hT,hz,mul_one]

variable {N : Type*} [AddCommGroup N] [Module k N] [FiniteDimensional k N]
  {s : (i : ι) → Dual k (D i) →ₗ[k] N}

def Sends (r : (i : ι) → Dual k (D i) →ₗ[k] M)
    (s : (i : ι) → Dual k (D i) →ₗ[k] N) (F : M →ₗ[k] N) :=
  ∀ i f, F (r i f) = s i f

omit [FiniteDimensional k M] [FiniteDimensional k N] in
theorem sends_iff (F : M →ₗ[k] N) :
    Sends r s F ↔ ∀ z, observe r (z.comp F) = observe s z := by
  constructor
  · intro h z
    funext i
    apply dual_ext (k := k)
    intro f
    rw [local_pair,LinearMap.comp_apply,h,local_pair]
  · intro h i f
    apply dual_ext (k := k)
    intro z
    change z.comp F (r i f) = _
    rw [← local_pair,← local_pair,h]

omit [FiniteDimensional k M] [FiniteDimensional k N] in
theorem unique (ht : Function.Injective (observe r)) {F G : M →ₗ[k] N}
    (hF : Sends r s F) (hG : Sends r s G) : F = G := by
  ext u
  apply dual_ext (k := k)
  intro z
  exact LinearMap.congr_fun (ht (((sends_iff F).mp hF z).trans
    ((sends_iff G).mp hG z).symm)) u

/-- A quotient matching each individual question exists exactly for
an inclusion of reading spaces in the opposite direction. -/
theorem quotient_iff (hr : Function.Injective (observe r)) (hs : Function.Injective (observe s)) :
    readings s ≤ readings r ↔ ∃! F : M →ₗ[k] N, Sends r s F ∧ Function.Surjective F := by
  constructor
  · intro h
    let E := LinearEquiv.ofInjective (observe r) hr
    let L := E.symm.toLinearMap.comp ((observe s).codRestrict (readings r)
      (fun z => h (show observe s z ∈ readings s from ⟨z,rfl⟩)))
    have hL (z : Dual k N) : observe r (L z) = observe s z :=
      congrArg Subtype.val (E.apply_symm_apply _)
    let F := (evalEquiv k N).symm.toLinearMap.comp
      (L.dualMap.comp (evalEquiv k M).toLinearMap)
    have ht (z : Dual k N) : F.dualMap z = L z := by
      ext u
      exact LinearMap.congr_fun ((evalEquiv k N).apply_symm_apply
        (L.dualMap (evalEquiv k M u))) z
    have hF : Sends r s F := by
      apply (sends_iff F).mpr
      intro z
      change observe r (F.dualMap z) = _
      rw [ht,hL]
    refine ⟨F,⟨hF,LinearMap.dualMap_injective_iff.mp ?_⟩,fun G hG => unique hr hG.1 hF⟩
    intro z y he
    apply hs
    rw [← hL,← hL y,← ht,← ht y,he]
  · rintro ⟨F,⟨hF,_⟩,_⟩ _ ⟨z,rfl⟩
    exact ⟨_,(sends_iff F).mp hF z⟩

theorem isomorphism_iff (hr : Function.Injective (observe r)) (hs : Function.Injective (observe s)) :
    readings r = readings s ↔ ∃ F : M ≃ₗ[k] N, Sends r s F.toLinearMap := by
  constructor
  · intro h
    obtain ⟨F,⟨hF,hf⟩,_⟩ := (quotient_iff hr hs).mp h.ge
    obtain ⟨G,⟨hG,_⟩,_⟩ := (quotient_iff hs hr).mp h.le
    have hgf : G.comp F = LinearMap.id := by
      apply unique (s := r) hr _ (fun _ _ => rfl)
      intro i f
      rw [LinearMap.comp_apply,hF,hG]
    have hi : Function.Injective F := by
      intro x y he
      have hxy : G.comp F x = G.comp F y := congrArg G he
      rwa [hgf] at hxy
    exact ⟨LinearEquiv.ofBijective F ⟨hi,hf⟩,hF⟩
  · rintro ⟨F,hF⟩
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      refine ⟨z.comp F.symm.toLinearMap,?_⟩
      rw [← (sends_iff _).mp hF]
      apply congrArg (observe r)
      ext x
      exact congrArg z (F.symm_apply_apply x)
    · rintro _ ⟨z,rfl⟩
      exact ⟨_,(sends_iff _).mp hF z⟩

variable [Fintype ι]

theorem matches_law (hr : Function.Injective (observe r)) (A : Subalgebra k (Data D)) :
    readings r = A.toSubmodule ↔ ∃ F : M ≃ₗ[k] Dual k A,
        Sends r (view (coordinates k D) A) F.toLinearMap := by
  rw [← isomorphism_iff hr (standard_total A),law_diagram]

/-- Matching every local question with the dual of the multiplier
algebra gives a canonical quotient, possibly proper. -/
theorem canonical (hr : Function.Injective (observe r)) (h : (1 : Data D) ∈ readings r) :
    ∃! F : M →ₗ[k] Dual k (controls r),
      Sends r (view (coordinates k D) (controls r)) F ∧ Function.Surjective F := by
  rw [← quotient_iff hr (standard_total _),law_diagram]
  exact inside h

/-- A spanning family is the dual of a joint law precisely when
its readings contain the unit and are multiplicatively closed. -/
theorem recognition (hr : Function.Injective (observe r)) :
    (∃! A : Subalgebra k (Data D), ∃ F : M ≃ₗ[k] Dual k A,
      Sends r (view (coordinates k D) A) F.toLinearMap) ↔
    (1 : Data D) ∈ readings r ∧
      ∀ a ∈ readings r, ∀ b ∈ readings r, a*b ∈ readings r := by
  constructor
  · rintro ⟨A,hA,_⟩
    rw [(matches_law hr A).mpr hA]
    exact ⟨A.one_mem,fun _ ha _ hb => A.mul_mem ha hb⟩
  · rintro ⟨hone,hm⟩
    have he : (controls r).toSubmodule = readings r := (closed_iff hone).mpr hm
    refine ⟨controls r,(matches_law hr _).mp he.symm,?_⟩
    intro L hL
    rw [controls,(matches_law hr _).mpr hL,idempotent]

theorem cyclic_model (hr : Function.Injective (observe r)) {z : Dual k M}
    (hz : observe r z = 1) :
    Cyclic r z ↔ ∃ F : M ≃ₗ[k] Dual k (controls r),
      Sends r (view (coordinates k D) (controls r)) F.toLinearMap := by
  rw [cyclic_iff hr hz,← matches_law hr]
  exact eq_comm

end Diagram

end
end HTGeometry.ConstraintRelativity.Detector.Configuration
