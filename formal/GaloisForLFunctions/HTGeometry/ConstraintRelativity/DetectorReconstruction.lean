import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorSections

/-!
# Which refinements have the prescribed proper images?

Suppose each omitted direction spans an ideal, and every nonzero
ambient ideal contains one of those directions. Across a square-zero
refinement step, preserving all the proper images is equivalent to
attaining the largest possible detector dimension. The entire locus
is recovered inside any smallest detector for one such refinement.
Its equations are a family of affine exclusions on actual states.
-/

namespace HTGeometry.ConstraintRelativity.Detector
open Module Continuation RelativeDuality
noncomputable section
variable {k B R M : Type*} [Field k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]

variable {A L : Subalgebra k B} {δ : B} {ε : A →ₐ[k] k} {ι : Type*}

/-- A detector of the largest possible minimum dimension. -/
def FullCost (A : Subalgebra k B) (δ : B) : Prop :=
  ∀ n, retains (action A) A.toSubmodule δ n ↔ finrank k A ≤ n

theorem full_iff [FiniteDimensional k A] (hδ : δ ∉ A) :
    FullCost A δ ↔ ∀ I, RightIdeal I → δ ∉ A.toSubmodule ⊔ I → cut A I = ⊥ := by
  constructor
  · intro h I hI hi
    have he := (h _).mp ((memory_iff_image A δ (finrank k (A ⧸ cut A I))).mpr
      ⟨I,hI,hi,inferInstance,le_rfl⟩)
    have e := (cut A I).finrank_quotient_add_finrank
    rw [← Submodule.finrank_eq_zero]
    omega
  · intro h n
    rw [memory_iff_image]
    constructor
    · rintro ⟨I,hI,hi,_,he⟩
      have e := (cut A I).finrank_quotient_add_finrank
      rw [Submodule.finrank_eq_zero.mpr (h I hI hi),add_zero] at e
      exact e.ge.trans he
    · intro hle
      refine ⟨⊥,?_,by rw [sup_bot_eq];exact hδ,inferInstance,
        (Submodule.finrank_quotient_le _).trans hle⟩
      intro x hx y
      rw [Submodule.mem_bot] at hx
      rw [hx,zero_mul]
      exact Submodule.zero_mem _

/-- The one-dimensional ideals being forgotten. -/
def Sites (k : Type*) [Field k] [Algebra k B] (s : ι → B) :=
  (∀ i, s i ≠ 0 ∧ RightIdeal (Submodule.span k {s i})) ∧
    ∀ I : Submodule k B, RightIdeal I → I ≠ ⊥ → ∃ i, s i ∈ I

theorem cost_iff_images [FiniteDimensional k A] (hδ : δ ∉ A)
    {s : ι → B} (hs : Sites k s) (hl : ∀ i, s i ∈ layer A δ) :
    FullCost A δ ↔ ∀ i, layer A (s i) = layer A δ := by
  rw [full_iff hδ]
  constructor
  · intro h i
    apply (layer_point hδ (hl i)).mpr
    intro hi
    have e := h _ (hs.1 i).2 (by
      rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hi)]
      exact hδ)
    have h' : (⟨s i,hi⟩ : A) ∈ cut A (Submodule.span k {s i}) :=
      Submodule.mem_span_singleton.mpr ⟨1,one_smul k _⟩
    apply (hs.1 i).1
    exact congrArg Subtype.val ((Submodule.eq_bot_iff _).mp e _ h')
  · intro h I hI he
    have hb : I = ⊥ := by
      by_contra hi
      obtain ⟨i,hx⟩ := hs.2 I hI hi
      have ht : layer A (s i) ≤ A.toSubmodule ⊔ I :=
        sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) _
      rw [h i] at ht
      exact he (ht (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr
        ⟨1,one_smul k _⟩)))
    rw [Submodule.eq_bot_iff]
    intro a ha
    apply Subtype.ext
    exact (Submodule.eq_bot_iff _).mp hb _ ha

variable {a : ι → A} {c : ι → k}

/-- The minimum cost is maximal on exactly the admissible locus.
Requiring all proper images is the same as requiring this one number. -/
theorem cost_iff [FiniteDimensional k A] (hδ : δ ∉ A) (hn : δ*δ = 0)
    (he : ∀ x : A, x.val*δ = ε x • δ)
    (hs : Sites k (fun i => point δ (a i) (c i))) (d : tangent ε) :
    FullCost (graph hn he d) δ ↔ ∀ i, d.val (a i) ≠ c i := by
  haveI := (presentation hn he hδ d).toLinearEquiv.finiteDimensional
  rw [cost_iff_images (excludes hδ hn he d) hs (fun i => by
    rw [common_layer]; exact in_layer.mpr ⟨_,_,rfl⟩)]
  apply forall_congr'
  intro i
  rw [common_layer,proper_iff hδ]

theorem initial [FiniteDimensional k A] (hδ : δ ∉ A)
    (hs : Sites k (fun i => point δ (a i) (c i))) (hc : ∀ i, c i ≠ 0) :
    FullCost A δ := by
  apply (cost_iff_images hδ hs (fun _ => in_layer.mpr ⟨_,_,rfl⟩)).mpr
  intro i
  apply (layer_point hδ (in_layer.mpr ⟨a i,c i,rfl⟩)).mpr
  intro h
  apply hc i
  apply drop hδ
  simpa only [point,add_sub_cancel_left] using A.sub_mem h (a i).property

variable {τ : A →ₐ[k] End k M} {q : B →ₗ[k] M} {z : Dual k M}

theorem Detects.eigen (hq : Detects τ q δ) (he : ∀ a : A, a.val*δ = ε a • δ) (a : A) :
    τ a (q δ) = ε a • q δ := by rw [← hq.2.2.2,he,map_smul]

theorem Detects.absent (hq : Detects τ q δ) : δ ∉ A :=
  fun h => hq.2.2.1 (hq.2.1 ⟨δ,h⟩)

theorem separates [FiniteDimensional k M] (hq : Detects τ q δ) (hz : z (q δ) = 1)
    (hf : FullCost A δ) (hm : finrank k M ≤ finrank k A) :
    Function.Injective (record τ z) :=
  minimal hq (fun n h => hm.trans ((hf n).mp h)) (by rw [hz]; exact one_ne_zero)

theorem injective [FiniteDimensional k M] [FiniteDimensional k A]
    (hq : Detects τ q δ) (hz : z (q δ) = 1) (hf : FullCost A δ)
    (hm : finrank k M = finrank k A) : Function.Injective τ :=
  faithful (separates hq hz hf hm.le) hm.symm

/-- Start with any one smallest detector at full cost.
Its intrinsic linear directions parametrize all transverse laws. -/
def recover [FiniteDimensional k M] [FiniteDimensional k A]
    (hn : δ*δ = 0) (he : ∀ x : A, x.val*δ = ε x • δ)
    (hq : Detects τ q δ) (hz : z (q δ) = 1) (hf : FullCost A δ)
    (hm : finrank k M = finrank k A) :
    directions τ ε (q δ) z ≃ Refinements A δ :=
  (identify (separates hq hz hf hm.le) (hq.eigen he) hz
    (injective hq hz hf hm)).toEquiv.trans (sections hn he hq.absent)

theorem recover_point [FiniteDimensional k M] [FiniteDimensional k A]
    (hn : δ*δ = 0) (he : ∀ x : A, x.val*δ = ε x • δ)
    (hq : Detects τ q δ) (hz : z (q δ) = 1) (hf : FullCost A δ)
    (hm : finrank k M = finrank k A) (w : directions τ ε (q δ) z) (x : A) (b : k) :
    point δ x b ∈ (recover hn he hq hz hf hm w).val ↔ z (τ x w.val) = b :=
  graph_point hq.absent hn he
    (identify (separates hq hz hf hm.le) (hq.eigen he) hz (injective hq hz hf hm) w) x b

/-- The arrangement of excluded equations can be read using only
the transition operators of a minimum detector and the marked sites. -/
def reconstruct [FiniteDimensional k M] [FiniteDimensional k A]
    (hn : δ*δ = 0) (he : ∀ x : A, x.val*δ = ε x • δ)
    (hq : Detects τ q δ) (hz : z (q δ) = 1)
    (hs : Sites k (fun i => point δ (a i) (c i))) (hc : ∀ i, c i ≠ 0)
    (hm : finrank k M = finrank k A) :
    {w : directions τ ε (q δ) z // ∀ i, z (τ (a i) w.val) ≠ c i} ≃
    {L : Refinements A δ // FullCost L.val δ} := by
  have hf := initial hq.absent hs hc
  refine Equiv.subtypeEquiv (recover hn he hq hz hf hm) fun w => ?_
  exact (cost_iff hq.absent hn he hs (identify (separates hq hz hf hm.le)
    (hq.eigen he) hz (injective hq hz hf hm) w)).symm

theorem always_reconstruct [FiniteDimensional k A] (hδ : δ ∉ A)
    (hn : δ*δ = 0) (he : ∀ x : A, x.val*δ = ε x • δ)
    (hs : Sites k (fun i => point δ (a i) (c i))) (hc : ∀ i, c i ≠ 0) :
    ∃ N : Submodule k B, ∃ τ : A →ₐ[k] End k (B ⧸ N), ∃ z : Dual k (B ⧸ N),
      Detects τ N.mkQ δ ∧ z (N.mkQ δ) = 1 ∧ FiniteDimensional k (B ⧸ N) ∧
      finrank k (B ⧸ N) = finrank k A ∧
      Nonempty ({w : directions τ ε (N.mkQ δ) z // ∀ i, z (τ (a i) w.val) ≠ c i} ≃
        {L : Refinements A δ // FullCost L.val δ}) := by
  obtain ⟨N,τ,z,hf,hm,hq,hz,_⟩ := exists_minimum (initial hδ hs hc)
  exact ⟨N,τ,z,hq,hz,hf,hm,⟨reconstruct hn he hq hz hs hc hm⟩⟩


end
end HTGeometry.ConstraintRelativity.Detector
