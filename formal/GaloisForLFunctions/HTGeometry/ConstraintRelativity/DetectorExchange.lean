import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorBalance

/-!
# Counting refinements and measuring the change in detector size

For a common parameter x, a discarded change δ = xb, and a finite
embedded algebra A, suppose every nonzero ideal contains a change
xa+cδ with a of residue zero and c nonzero. Suppose all vectors killed
by x lie in A + kδ. All transverse refinements have the full cost.
The change in minimum dimension is the sum of the number of free
coordinates of the refinements and the dimension of m²/xm. In a single
smallest detector the earlier detector is the image of x, and the two
summands measure precisely the difference between using all multipliers
and using x alone.
-/

namespace HTGeometry.ConstraintRelativity.Detector
open Module Continuation RelativeDuality
noncomputable section
variable {k B R M : Type*} [Field k] [CommRing B] [Algebra k B]
  [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]

variable {A L Y : Subalgebra k B} {δ b : B} {ε : A →ₐ[k] k} {x : A}
  {τ : A →ₐ[k] End k M} {q : B →ₗ[k] M} {z : Dual k M}

def Reaches (ε : A →ₐ[k] k) (x : A) (δ : B) :=
  ∀ I : Submodule k B, RightIdeal I → I ≠ ⊥ →
    ∃ a : A, ∃ c : k, ε a = 0 ∧ c ≠ 0 ∧ point δ (x*a) c ∈ I

theorem Reaches.drop (h : Reaches ε x δ) :
    ∀ I : Submodule k B, RightIdeal I → I ≠ ⊥ →
      ∃ a : A, ∃ c : k, c ≠ 0 ∧ point δ (x*a) c ∈ I := by
  intro I hi hn
  obtain ⟨a,c,_,hc,hp⟩ := h I hi hn
  exact ⟨a,c,hc,hp⟩

theorem killed (hx : ε x = 0) (he : ∀ a : A, a.val*δ = ε a • δ) :
    x.val*δ = 0 := by rw [he,hx,zero_smul]

theorem nil (hx : ε x = 0) (he : ∀ a : A, a.val*δ = ε a • δ) (hb : x.val*b = δ) :
    δ*δ = 0 := by
  calc
    _ = x.val*b*δ := congrArg (· * δ) hb.symm
    _ = 0 := by rw [mul_right_comm,killed hx he,zero_mul]

theorem transversal (hδ : δ ∉ A) (he : ∀ a : A, a.val*δ = ε a • δ)
    (hb : x.val*b = δ) : LinearMap.ker (LinearMap.mul k A x) ≤ ideal ε := by
  intro a ha
  have hz : x.val*a.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp ha)
  have h0 : a.val * δ = 0 := by rw [← hb,← mul_assoc,mul_comm a.val,hz,zero_mul]
  apply drop hδ
  rw [AlgHom.toLinearMap_apply,← he,h0]
  exact A.zero_mem

/-- The changes reached in the ideals stay outside every refinement. -/
theorem fixed_points (hδ : δ ∉ A) (hx : ε x = 0) (hn : δ*δ = 0)
    (he : ∀ a : A, a.val*δ = ε a • δ) (l : Refinements A δ)
    (a : A) (ha : ε a = 0) (c : k) :
    point δ (x*a) c ∈ l.val ↔ c = 0 := by
  obtain ⟨d,rfl⟩ := (sections hn he hδ).surjective l
  change point δ (x*a) c ∈ graph hn he d ↔ _
  rw [graph_point hδ hn he,d.property x a,hx,ha,zero_mul,zero_mul,add_zero,eq_comm]

variable [FiniteDimensional k A]

theorem same_size (hδ : δ ∉ A) (hn : δ*δ = 0)
    (he : ∀ a : A, a.val*δ = ε a • δ) (l : Refinements A δ) :
    FiniteDimensional k l.val ∧ finrank k l.val = finrank k A := by
  obtain ⟨d,rfl⟩ := (sections hn he hδ).surjective l
  have e := (presentation hn he hδ d).toLinearEquiv
  exact ⟨e.finiteDimensional,e.finrank_eq.symm⟩

theorem full_refinement (hδ : δ ∉ A) (hx : ε x = 0) (hn : δ*δ = 0)
    (he : ∀ a : A, a.val*δ = ε a • δ) (hr : Reaches ε x δ) (l : Refinements A δ) :
    FullCost l.val δ := by
  haveI := (same_size hδ hn he l).1
  apply (full_iff l.property.1).mpr
  intro I hI hb
  have hi : I = ⊥ := by
    by_contra h
    obtain ⟨a,c,ha,hc,hp⟩ := hr I hI h
    have hmem : point δ (x*a) c ∈ layer l.val δ := by
      rw [l.property.2];exact in_layer.mpr ⟨_,_,rfl⟩
    have hne := mt (fixed_points hδ hx hn he l a ha c).mp hc
    have hle : layer l.val (point δ (x*a) c) ≤ l.val.toSubmodule ⊔ I :=
      sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hp) _
    rw [(layer_point l.property.1 hmem).mpr hne] at hle
    exact hb (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨1,one_smul k _⟩)))
  rw [Submodule.eq_bot_iff]
  intro a ha
  apply Subtype.ext
  exact (Submodule.eq_bot_iff _).mp hi _ ha

private def coordinates (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] : V ≃ (Fin (finrank k V) → k) :=
  (Module.finBasis k V).equivFun.toEquiv

/-- One field coordinate per state of the increase, after subtracting
the precise product correction. -/
theorem exchange (hδ : δ ∉ A) (hx : ε x = 0) (he : ∀ a : A, a.val*δ = ε a • δ)
    (hb : x.val*b = δ) (hY : Y.toSubmodule = layer A δ)
    (hk : ∀ u : B, x.val*u = 0 → u ∈ Y) (hr : Reaches ε x δ) :
    ∃ n r : ℕ, (∀ m, retains (action Y) Y.toSubmodule b m ↔ n ≤ m) ∧
      (∀ l : Refinements A δ, ∀ m, retains (action l.val) l.val.toSubmodule δ m ↔
        n + r + finrank k (Residual ε x) ≤ m) ∧
      Nonempty ((Fin r → k) ≃ Refinements A δ) := by
  refine ⟨_,finrank k (tangent ε),earlier hδ hY (killed hx he) hb hk hr.drop,?_,?_⟩
  · intro l m
    rw [full_refinement hδ hx (nil hx he hb) he hr l m,
      (same_size hδ (nil hx he hb) he l).2,← balance hx (transversal hδ he hb)]
  · exact ⟨(coordinates k (tangent ε)).symm.trans
      (sections (nil hx he hb) he hδ)⟩

theorem count [Finite k] (hδ : δ ∉ A) (hx : ε x = 0)
    (he : ∀ a : A, a.val*δ = ε a • δ) (hb : x.val*b = δ) :
    Nat.card (Refinements A δ) * Nat.card (Residual ε x) =
      (Nat.card k)^(finrank k A - finrank k (LinearMap.range (LinearMap.mul k A x))) := by
  have e := (coordinates k (tangent ε)).symm.trans
    (sections (nil hx he hb) he hδ)
  have h := balance hx (transversal hδ he hb)
  have heq : finrank k A - finrank k (LinearMap.range (LinearMap.mul k A x)) =
      finrank k (tangent ε) + finrank k (Residual ε x) := by omega
  rw [← Nat.card_congr e,Nat.card_congr (coordinates k (Residual ε x)),
    Nat.card_fun,Nat.card_fin,Nat.card_fun,Nat.card_fin,← pow_add,heq]

/-- Both dimensions and the whole fibre are recovered on one smallest
detector. The marked line is read from the image of the earlier datum. -/
theorem on_detector [FiniteDimensional k M]
    (hx : ε x = 0) (he : ∀ a : A, a.val*δ = ε a • δ)
    (hb : x.val*b = δ) (hY : Y.toSubmodule = layer A δ)
    (hk : ∀ u : B, x.val*u = 0 → u ∈ Y) (hr : Reaches ε x δ)
    (hq : Detects τ q δ) (hz : z (q δ) = 1) (hm : finrank k M = finrank k A) :
    (∀ n, retains (action A) A.toSubmodule δ n ↔ finrank k M ≤ n) ∧
    (∀ n, retains (action Y) Y.toSubmodule b n ↔ finrank k (LinearMap.range (τ x)) ≤ n) ∧
    Nonempty (directions τ ε (q δ) z ≃ Refinements A δ) ∧
    finrank k (single τ ε x z) + finrank k (LinearMap.range (τ x)) = finrank k M ∧
    finrank k (single τ ε x z) = finrank k (directions τ ε (q δ) z) +
      finrank k (Residual ε x) := by
  have hn := nil hx he hb
  have hf : FullCost A δ := full_refinement hq.absent hx hn he hr ⟨A,hq.absent,rfl⟩
  have hi := separates hq hz hf hm.le
  have ht := transversal hq.absent he hb
  exact ⟨fun n => (hf n).trans (by rw [hm]),nested hY (killed hx he) hb hk hr.drop hq hf hm,
    ⟨recover hn he hq hz hf hm⟩,single_size hi hm hx ht,excess hi hm hx ht (hq.eigen he) hz⟩

end
end HTGeometry.ConstraintRelativity.Detector
