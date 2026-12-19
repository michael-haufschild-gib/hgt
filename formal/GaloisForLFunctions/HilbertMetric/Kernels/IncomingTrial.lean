import GaloisForLFunctions.HilbertMetric.Kernels.ControlIndex
import GaloisForLFunctions.HilbertMetric.Kernels.InputIdentification

/-!
# The space of inputs to the reversible update

An invertible shear on the ports sends an incoming trial at s to
the response at s multiplied by s − t, paired with its unchanged
external input. One trial thus supplies all external ports, and the
others supply exactly the state span with that trial removed.
-/

namespace HilbertMetric.PolynomialFrame
open Polynomial Matrix Module
noncomputable section
variable {ι κ : Type*} {N : ℕ}

namespace Memory

variable {L : Family ι}

def removeTrial (h : Depth N L) (t : ℝ) : End ℝ (State L × (ι → ℝ)) where
  toFun p := (cancelAt h t p.1 - t • input L p.2,p.2)
  map_add' x y := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add,add_sub_add_comm]
    · rfl
  map_smul' r x := by
    apply Prod.ext
    · simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_sub,smul_comm t r]
    · rfl

theorem remove_inj (h : Depth N L) (t : ℝ) : Function.Injective (removeTrial h t) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  have he : a = b := congrArg Prod.snd e
  subst b
  have hm : cancelAt h t x - t • input L a = cancelAt h t y - t • input L a :=
    congrArg Prod.fst e
  rw [sub_eq_iff_eq_add,sub_add_cancel] at hm
  exact Prod.ext (cancel_injective h t hm) rfl

theorem remove_value (h : Depth N L) (t s : ℝ) (a : ι → ℝ) :
    removeTrial h t (s • response h s a,a) = ((s-t) • response h s a,a) := by
  refine Prod.ext ?_ rfl
  change cancelAt h t (s • response h s a)-t • input L a = _
  rw [← cancel_response h s a,cancel_value,cancel_value,map_smul,
    smul_sub,smul_comm t s,sub_sub_sub_comm,sub_self,sub_zero,sub_smul]

def trials (h : Depth N L) (S : Finset ℝ) := Submodule.span ℝ (incoming h S)

theorem remove_span (h : Depth N L) {S : Finset ℝ} {t : ℝ} (ht : t ∉ S) :
    (trials h (insert t S)).map (removeTrial h t) =
      (seen h S).prod (⊤ : Submodule ℝ (ι → ℝ)) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,trials,Submodule.span_le]
    rintro _ ⟨s,hs,a,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,remove_value]
    refine ⟨?_,Submodule.mem_top⟩
    change (s-t) • response h s a ∈ seen h S
    rcases Finset.mem_insert.mp hs with rfl|hs
    · rw [sub_self,zero_smul];exact Submodule.zero_mem _
    exact (seen h S).smul_mem _ (visible h hs _)
  let P := (trials h (insert t S)).map (removeTrial h t)
  have hi (s : ℝ) (hs : s ∈ insert t S) (a : ι → ℝ) :
      ((s-t) • response h s a,a) ∈ P :=
    ⟨_,Submodule.subset_span ⟨_,hs,a,rfl⟩,remove_value h _ _ _⟩
  have hz (a : ι → ℝ) : (0,a) ∈ P := by
    simpa only [sub_self,zero_smul] using hi t (Finset.mem_insert_self _ _) a
  have hs : seen h S ≤ P.comap (LinearMap.inl ℝ (State L) (ι → ℝ)) := by
    rw [seen_le]
    intro s hs a
    have hn : s-t ≠ 0 := sub_ne_zero.mpr (by rintro rfl;exact ht hs)
    apply (P.smul_mem_iff hn).mp
    change (s-t) • (response h s a,(0:ι → ℝ)) ∈ P
    have e := P.sub_mem (hi s (Finset.mem_insert_of_mem hs) a) (hz a)
    simpa only [Prod.mk_sub_mk,sub_zero,sub_self,Prod.smul_mk,smul_zero] using e
  rintro ⟨x,a⟩ hx
  have he := P.add_mem (show (x,(0:ι → ℝ)) ∈ P from hs hx.1) (hz a)
  simpa only [Prod.mk_add_mk,add_zero,zero_add] using he

end Memory

end
end HilbertMetric.PolynomialFrame
