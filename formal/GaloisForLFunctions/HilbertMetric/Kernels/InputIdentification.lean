import GaloisForLFunctions.HilbertMetric.Kernels.PulseExperiments

/-!
# Determining an entire update from finite controls

At N+1 distinct feedback settings the incoming pairs span both
the memory and the input space. The extra setting accounts for
the current sample which bypasses the state.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι}

def incoming (h : Depth N L) (S : Finset ℝ) : Set (State L × (ι → ℝ)) :=
  {p | ∃ t ∈ S, ∃ a, (t • response h t a,a) = p}

theorem probe_degree (n : ℕ) (f : Dual ℝ (VectorPolys ι)) (a : ι → ℝ) (c : ℝ) :
    (X*samplePoly n f a + C c).natDegree ≤ n := by
  cases n with
  | zero => rw [samplePoly,mul_zero,zero_add,natDegree_C]
  | succ n =>
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      rw [natDegree_X,add_comm]
      exact Nat.add_le_add_right (sample_degree _ _ _) _
    rw [natDegree_C]
    exact Nat.zero_le _

theorem incoming_span (h : Depth N L) (S : Finset ℝ) (hn : N < S.card) :
    Submodule.span ℝ (incoming h S) = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff,Submodule.eq_bot_iff]
  intro φ hφ
  let f := (φ.comp (LinearMap.inl ℝ (State L) (ι → ℝ))).comp L.mkQ
  have he (a : ι → ℝ) : X * samplePoly N f a + C (φ (0,a)) = 0 := by
    apply Bottcher.eq_zero_of_card_roots_gt_natDegree _ S _ (lt_of_le_of_lt
      (probe_degree _ _ _ _) hn)
    intro t ht
    rw [eval_add,eval_C,eval_mul,eval_X,sampled]
    change t * φ (response h t a,0) + φ (0,a) = 0
    rw [← smul_eq_mul,← map_smul,← map_add]
    have hz : t • (response h t a,(0:ι → ℝ)) + (0,a) = (t • response h t a,a) := by
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        smul_zero,add_zero,zero_add]
    rw [hz]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _
      (Submodule.subset_span ⟨t,ht,a,rfl⟩)
  have ha (a : ι → ℝ) : φ (0,a) = 0 := by
    have e := congrArg (eval 0) (he a)
    rwa [eval_add,eval_C,eval_mul,eval_X,zero_mul,zero_add,eval_zero] at e
  have hp (a : ι → ℝ) : samplePoly N f a = 0 := by
    have e := he a
    rw [ha,map_zero,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left X_ne_zero
  have hd (v : VectorPolys ι) : f ((X:ℝ[X])^N • v) = 0 := by
    have hz : L.mkQ ((X:ℝ[X])^N • v) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (h.2 v)
    dsimp only [f,LinearMap.comp_apply]
    rw [hz,map_zero,map_zero]
  apply LinearMap.ext
  rintro ⟨x,a⟩
  obtain ⟨v,rfl⟩ := L.mkQ_surjective x
  have hv : φ (L.mkQ v,0) = 0 := sample_zero N f hd hp v
  have ew : (L.mkQ v,a) = (L.mkQ v,(0:ι → ℝ)) + (0,a) := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,add_zero,zero_add]
  rw [ew,map_add,hv,ha,zero_add,LinearMap.zero_apply]

end Memory

end
end HilbertMetric.PolynomialFrame
