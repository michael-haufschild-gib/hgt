import GaloisForLFunctions.HilbertMetric.Kernels.FeedbackSpan

/-!
# The controllability index of the quotient

Any state is a history of n letters followed by a remainder delayed n
times. Thus reachability holds by the precision of the law. The first
length giving the whole state space is also the sharp number of
distinct control settings that span it.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι}

theorem history_remainder (h : Depth N L) (n : ℕ) (x : VectorPolys ι) :
    ∃ y ∈ reach h n, ∃ v : VectorPolys ι,
      L.mkQ x = y + L.mkQ ((X:ℝ[X])^n • v) := by
  induction n generalizing x with
  | zero =>
    exact ⟨0,Submodule.zero_mem _,x,by rw [pow_zero,one_smul,zero_add]⟩
  | succ n ih =>
    let a := readAt 0 x
    have he : readAt 0 (x-letter a) = 0 := by rw [map_sub,read_letter];exact sub_self _
    obtain ⟨w,hw⟩ := (read_zero _).mp he
    obtain ⟨y,hy,v,hv⟩ := ih w
    refine ⟨input L a+advance h y,Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,_,⟨_,hy,rfl⟩,rfl⟩,v,?_⟩
    rw [sub_eq_iff_eq_add.mp hw,map_add,← advance_mk h,hv,map_add,advance_mk h,
      input_mk,← mul_smul,pow_succ',add_comm _ (L.mkQ (letter a)),add_assoc]

theorem reach_depth (h : Depth N L) : reach h N = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := L.mkQ_surjective z
  obtain ⟨y,hy,v,hv⟩ := history_remainder h N x
  have hz : L.mkQ ((X:ℝ[X])^N • v) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (h.2 v)
  rwa [hv,hz,add_zero]

def horizon (h : Depth N L) := sInf {n | reach h n = ⊤}

theorem reach_mono (h : Depth N L) : Monotone (reach h) :=
  monotone_nat_of_le_succ (grow h)

theorem horizon_iff (h : Depth N L) (n : ℕ) : horizon h ≤ n ↔ reach h n = ⊤ := by
  have hu : reach h (horizon h) = ⊤ :=
    Nat.sInf_mem (s := {k | reach h k = ⊤}) ⟨N,reach_depth h⟩
  exact ⟨fun e => top_unique (hu ▸ reach_mono h e),fun e => Nat.sInf_le
    (s := {k | reach h k = ⊤}) e⟩

theorem horizon_bound (h : Depth N L) : horizon h ≤ N :=
  (horizon_iff h _).mpr (reach_depth h)

theorem stable_iff (h : Depth N L) (n : ℕ) :
    reach h n = reach h (n+1) ↔ horizon h ≤ n := by
  refine ⟨fun e => ?_,fun hle => ?_⟩
  · have hs (k : ℕ) : reach h k ≤ reach h n := by
      induction k with
      | zero => rw [reach];exact bot_le
      | succ k ih =>
        conv => rhs; rw [e]
        exact sup_le_sup le_rfl (Submodule.map_mono ih)
    apply (horizon_iff _ _).mpr
    exact top_unique (by rw [← reach_depth h];exact hs N)
  · rw [(horizon_iff h _).mp hle,(horizon_iff h _).mp (Nat.le_succ_of_le hle)]

theorem seen_iff [Fintype ι] [DecidableEq ι] (h : Depth N L) (S : Finset ℝ) :
    seen h S = ⊤ ↔ horizon h ≤ S.card := by
  letI := h.finite
  rw [horizon_iff,Submodule.eq_top_iff_finrank_eq,size_seen,Submodule.eq_top_iff_finrank_eq]

end Memory

end
end HilbertMetric.PolynomialFrame
