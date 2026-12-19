import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetFlag

/-!
# A measurement of nondegeneracy

For any subalgebra with a hyperplane on its last row, the minimum
cost of detecting a forbidden last coefficient is full precisely when
the defining functional pairs the coefficient algebra nondegenerately.
Consequently a full-cost law with that same hyperplane one row earlier
must start with a scalar first-order response.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}
variable {ℓ : Dual k D} {p : D} {V : Submodule k D}

theorem hits (hℓ : Pairs ℓ) {I : Submodule k (Jet D (N+1))}
    (hi : RightIdeal I) (hn : I ≠ ⊥) :
    ∃ u : D, ℓ u ≠ 0 ∧ mon (N+1) N u ∈ I := by
  obtain ⟨a,ha,h⟩ := ideal_last hi hn
  obtain ⟨b,hb⟩ := hℓ a ha
  refine ⟨a*b,hb,?_⟩
  simpa only [mon_mul,add_zero] using hi _ h (mon (N+1) 0 b)

theorem remainder (hp : ℓ p = 1) (u : D) : ℓ (u-ℓ u • p) = 0 := by
  rw [map_sub,map_smul,hp,smul_eq_mul,mul_one,sub_self]

theorem split_last (p u : D) (ℓ : Dual k D) (N i : ℕ) :
    mon N i (u-ℓ u • p) + ℓ u • mon N i p = mon N i u := by
  rw [← mon_smul,← mon_add,sub_add_cancel]

theorem layer_last {A : Subalgebra k (Jet D (N+1))} (hp : ℓ p = 1)
    (ht : ∀ u, ℓ u = 0 → mon (N+1) N u ∈ A) (a : D) :
    mon (N+1) N a ∈ layer A (mon (N+1) N p) :=
  in_layer.mpr ⟨⟨_,ht _ (remainder hp a)⟩,ℓ a,split_last p a ℓ _ _⟩

theorem no_conductor {B : Type*} [CommRing B] [Algebra k B] {A : Subalgebra k B}
    [FiniteDimensional k A] {δ : B} (hδ : δ ∉ A) (hf : FullCost A δ) :
    conductor A = ⊥ := by
  have h := (full_iff hδ).mp hf _ (conductor_right A)
    (by rw [sup_eq_left.mpr (conductor_le A)];exact hδ)
  rw [Submodule.eq_bot_iff]
  intro u hu
  exact congrArg Subtype.val ((Submodule.eq_bot_iff _).mp h ⟨u,conductor_le A hu⟩ hu)

theorem full_pairing {A : Subalgebra k (Jet D (N+1))} [FiniteDimensional k A]
    (hp : ℓ p = 1) (ht : ∀ u, mon (N+1) N u ∈ A ↔ ℓ u = 0) :
    FullCost A (mon (N+1) N p) ↔ Pairs ℓ := by
  have hδ : mon (N+1) N p ∉ A := by rw [ht,hp];exact one_ne_zero
  constructor
  · intro hf a ha
    by_contra! h
    have hu : mon (N+1) N a ∈ conductor A := by
      intro y
      rw [mul_comm,mul_last k,ht,mul_comm]
      exact h _
    rw [no_conductor hδ hf,Submodule.mem_bot] at hu
    have he := congrArg (row k (N+1) N) hu
    rw [row_mon k (by omega),if_pos rfl,map_zero] at he
    exact ha he
  · intro hℓ
    apply (full_iff hδ).mpr
    intro I hi he
    have h : I = ⊥ := by
      by_contra hn
      obtain ⟨a,ha,hu⟩ := hits hℓ hi hn
      have hl := layer_last hp (A := A) (fun u => (ht u).mpr) a
      have hle : layer A (mon (N+1) N a) ≤ A.toSubmodule ⊔ I :=
        sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hu) _
      rw [(layer_point hδ hl).mpr (mt (ht a).mp ha)] at hle
      exact he (hle (Submodule.mem_sup_right
        (Submodule.mem_span_singleton.mpr ⟨1,one_smul k _⟩)))
    rw [Submodule.eq_bot_iff]
    intro u hu
    exact Subtype.ext ((Submodule.eq_bot_iff _).mp h u.val hu)

theorem cost_forces_scalar {A : Subalgebra k (Jet D (N+2))} [FiniteDimensional k A]
    (hp : ℓ p = 1) (ht : ∀ u, mon (N+2) (N+1) u ∈ A ↔ ℓ u = 0)
    (hl : ∀ b, ℓ b = 0 → ∃ c, mon (N+2) N b + mon (N+2) (N+1) c ∈ A)
    (hf : FullCost A (mon (N+2) (N+1) p))
    {u : Jet D (N+2)} (hu : u ∈ A) (h0 : row k (N+2) 0 u = 0) :
    row k (N+2) 1 u ∈ (1 : Submodule k D) :=
  first_scalar ((full_pairing hp ht).mp hf) hp hl (fun b => (ht b).mp) hu h0

end
end HTGeometry.ConstraintRelativity.Detector.Jets
