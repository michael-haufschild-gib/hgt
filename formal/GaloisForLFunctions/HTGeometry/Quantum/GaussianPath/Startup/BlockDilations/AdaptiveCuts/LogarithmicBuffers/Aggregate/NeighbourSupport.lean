import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.BufferedOwners
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.BlockDilations.AdaptiveCuts.WeakBoundary

/-! # The neighbours of selected seams avoid all inspected candidate bonds -/

open Finset
namespace GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
noncomputable section
variable {n N : ℕ}

/-- The selector inspects only bonds on the sublattice of spacing three. -/
def candidateSite : PathLabel n→Prop
  | .inl _ => False
  | .inr (e,_) => e.val%3=0

theorem bondLabels_candidate (hN : 0<N) (b : fullBuffers n N) (j : Fin N) (k : Fin 9) :
    candidateSite (bondLabels (n:=n) hN b j k) := by
  change (b.val*(3*N)+3*j.val)%3=0
  simp [Nat.mul_mod,Nat.add_mod]

private theorem endpoints {e : Fin (n+1)} {ab : Fin 3×Fin 3} {v : Fin (n+2)}
    (hv : v∈labelSupport (pathWord (Sum.inr (e,ab)))) : e.castSucc=v ∨ e.succ=v := by
  by_contra hn
  exact (mem_labelSupport.mp hv) (pathWord_none_of_not_incidentSite v _ hn)

/-- Apart from couplings on the selected seam itself, every overlapping
term belongs to the independent complementary coordinate set. -/
theorem neighbour_outside_candidates (hN : 0<N) (p : fullBuffers n N→Fin N)
    {l : PathLabel n} (hl : l∈seamNeighbourhood (cutLabels (bufferedOwner (n:=n) hN p))\
      cutLabels (bufferedOwner (n:=n) hN p)) : ¬candidateSite l := by
  intro hc
  obtain ⟨hm,hout⟩ := mem_sdiff.mp hl
  obtain ⟨q,hq,ho⟩ := mem_biUnion.mp hm
  rcases mem_insert.mp ho with he|ho
  · exact hout (he.symm ▸ hq)
  rw [bufferedOwner_cut] at hq
  obtain ⟨⟨b,k⟩,_,rfl⟩ := mem_image.mp hq
  rcases l with ⟨v,a⟩|⟨e,ab⟩
  · exact hc
  obtain ⟨v,h₁,h₂⟩ := not_disjoint_iff.mp (mem_pathOverlaps.mp ho)
  obtain h₃ := endpoints h₁
  obtain h₄ := endpoints h₂
  have hadd (i : Fin (n+1)) (h : i.castSucc=v ∨ i.succ=v) :
      i.val=v.val ∨ i.val+1=v.val := h.imp (congrArg Fin.val) (congrArg Fin.val)
  have hx := hadd _ h₃
  have hy := hadd _ h₄
  change (b.val*(3*N)+3*(p b).val=v.val ∨ b.val*(3*N)+3*(p b).val+1=v.val) at hx
  change e.val%3=0 at hc
  have hpos : (b.val*(3*N)+3*(p b).val)%3=0 := by simp [Nat.mul_mod,Nat.add_mod]
  have he : b.val*(3*N)+3*(p b).val=e.val := by omega
  apply hout
  rw [bufferedOwner_cut]
  refine mem_image.mpr ⟨(b,finProdFinEquiv ab),mem_univ _,?_⟩
  simp only [bondLabels,Equiv.symm_apply_apply]
  exact congrArg (fun f => (Sum.inr (f,ab) : PathLabel n)) (Fin.ext he)

#print axioms neighbour_outside_candidates
end
end GaloisForLFunctions.HTGeometry.BlockDilations.AdaptiveCuts
