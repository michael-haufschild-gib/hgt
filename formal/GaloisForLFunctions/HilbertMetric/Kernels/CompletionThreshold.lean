import GaloisForLFunctions.HilbertMetric.Kernels.LastRankIncrease

/-!
# The sharp threshold for a unique completion

Until the last rank increment vanishes, reflect in an unseen input
direction. Every such reflection gives another valid update on the
same minimal states. At the plateau the whole update is forced.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable [Fintype ι] [DecidableEq ι] {L : Family ι} {S : Finset ℝ}

theorem second_update (h : Depth N L) {U : End ℝ (seen h S × (ι → ℝ))} (hu : Fits h S U)
    (hp : finrank ℝ (freePorts h S) ≠ 0) : ∃ V, Fits h S V ∧ V ≠ U := by
  letI := h.finite
  have he : ∃ v ∈ freePorts h S, v ≠ 0 := by
    by_contra! hab
    exact hp (Submodule.finrank_eq_zero.mpr ((Submodule.eq_bot_iff _).mpr hab))
  obtain ⟨v,hv,hn⟩ := he
  have nz : finiteForm h S v v ≠ 0 := fun e => hn (port_definite h S v e)
  refine ⟨U.comp (reflectIn (finiteForm h S) v),(hu.compare _).mpr ⟨?_,?_⟩,?_⟩
  · exact fun x y => (hu.1 _ _).trans (reflect_keeps (port_symm h S) nz x y)
  · intro x hx
    have hz : finiteForm h S v x = 0 := (port_symm h S _ _).trans (hv x hx)
    rw [LinearMap.comp_apply,reflect_fix hz]
  · intro e
    exact reflect_moves nz (hu.bijective.1 (LinearMap.congr_fun e v))

theorem unique_iff (h : Depth N L) (hs : S.Nonempty) :
    (∃! U, Fits h S U) ↔ horizon h < S.card := by
  constructor
  · rintro ⟨U,hu,hn⟩
    by_contra hh
    obtain ⟨V,hv,hne⟩ := second_update h hu (mt (free_zero h hs).mp hh)
    exact hne (hn _ hv)
  intro he
  obtain ⟨U,hu⟩ := interpolate h S
  refine ⟨U,hu,fun V hv => LinearMap.ext fun x => ((hu.compare V).mp hv).2 x ?_⟩
  rw [(specified_full h hs).mpr he]
  exact Submodule.mem_top

theorem plateau_iff_unique (h : Depth N L) {t : ℝ} (ht : t ∉ S)
    (hs : Admissible (insert t S)) :
    (samples N L S).rank = (samples N L (insert t S)).rank ↔
      ∃! U, Fits h (insert t S) U := by
  rw [plateau h ht hs,unique_iff h (Finset.insert_nonempty _ _),
    Finset.card_insert_of_notMem ht,Nat.lt_succ_iff]

end Memory

end
end HilbertMetric.PolynomialFrame
