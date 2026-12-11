import GaloisForLFunctions.HTGeometry.SortedSpectrumContinuity
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.PairClocks.ShortArc

/-! # One centre ordering controls every edge despite reordering of nearly tied levels -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests
noncomputable section
open Finset Set Real EmptyVisitFlux
open scoped Classical
open private lifts_at_visit from GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.FaceGeometry

/-- At a scalar fit the unwrapped anchored energies have integer parts with
remainders in a common interval of width r containing zero. -/
theorem common_lift {I : Type*} [Fintype I] (E : I→ℝ) (a : I) {r t : ℝ} (hr : 0 ≤ r)
    (hf : flow (fun i => -E i/(2*π)) t∈enclosingUnitArc r) :
    ∃ c : ℝ, -r ≤ c ∧ c ≤ 0 ∧ ∃ q : I→ℤ, ∀ j, t/(2*π)*(E a-E j)-q j∈Icc c (c+r) := by
  let w := fun i => -E i/(2*π)
  obtain ⟨b,hb⟩ := lifts_at_visit hr hf
  choose v hvr hphase using hb
  have hz (j) : ∃ n : ℤ, t/(2*π)*(E a-E j)-(v j-v a)=(n:ℝ) := by
    have hdiff : (((t/(2*π)*(E a-E j):ℝ):UnitAddCircle))=flow w t j-flow w t a := by
      rw [show t/(2*π)*(E a-E j)=t*w j-t*w a by dsimp only [w]; ring,AddCircle.coe_sub]; rfl
    have hh : (((t/(2*π)*(E a-E j)-(v j-v a):ℝ):UnitAddCircle))=0 := by
      rw [AddCircle.coe_sub,hdiff,AddCircle.coe_sub,hphase,hphase,sub_sub_sub_cancel_right,sub_self]
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 1).mp hh
    exact ⟨n,by simpa only [zsmul_eq_mul,mul_one] using hn.symm⟩
  choose q hq using hz
  refine ⟨-v a,neg_le_neg (hvr a).2,neg_nonpos.mpr (hvr a).1,q,fun j => ?_⟩
  constructor <;> linarith only [hq j,(hvr j).1,(hvr j).2]

def residual (x : ℝ) := x-⌊x+1/2⌋

private theorem stable {x z r η c : ℝ} {q : ℤ} (h₀ : -r ≤ c) (h₁ : c ≤ 0)
    (hq : x-q∈Icc c (c+r)) (hnear : |x-z| ≤ η) (ht : r+η<1/2) : ⌊z+1/2⌋=q := by
  rw [Int.floor_eq_iff]
  have hz := abs_le.mp hnear
  constructor <;> linarith only [h₀,h₁,hq.1,hq.2,hz.1,hz.2,ht]

/-- A fixed permutation and radius vector for each centre, independent of the
unknown sample within the cell. The endpoint can be deleted before choosing the order. -/
def centreOrder {I J : Type*} {m : ℕ} (ι : J→I) (e₀ : Fin (m+1) ≃ J) (z : I→ℝ) :
    Fin (m+1) ≃ J := (Tuple.sort (fun i => residual (z (ι (e₀ i))))).trans e₀

def edgeRadius {m : ℕ} (v : Fin (m+1)→ℝ) (η : ℝ) (i : Fin m) :=
  v i.succ-v i.castSucc+2*η

/-- The centre path retains every one of its m edges. Their radii sum to at most
r+2(m+1)η even if the true level ordering changes inside the cell. -/
theorem stable_path {I J : Type*} {m : ℕ} (ι : J→I) (e₀ : Fin (m+1) ≃ J)
    (x z : I→ℝ) (q : I→ℤ) {c r η : ℝ} (hc : -r ≤ c) (hc' : c ≤ 0) (hη : 0 ≤ η)
    (hband : ∀ j, x j-q j∈Icc c (c+r)) (hnear : ∀ j, |x j-z j| ≤ η) (hsmall : r+η<1/2) :
    let e := centreOrder ι e₀ z
    let j := fun i => ι (e i)
    let v := fun i => residual (z (j i))
    (∀ i, ⌊z i+1/2⌋=q i) ∧ (∀ l : Fin m, 0 ≤ edgeRadius v η l ∧
      |(x (j l.succ)-x (j l.castSucc))-((q (j l.succ):ℝ)-q (j l.castSucc))| ≤ edgeRadius v η l) ∧
      (∑ l, edgeRadius v η l) ≤ r+2*((m:ℝ)+1)*η := by
  intro e j v
  have hq (i) := stable hc hc' (hband i) (hnear i) hsmall
  have hmono : Monotone v := Tuple.monotone_sort (fun i => residual (z (ι (e₀ i))))
  have hd (i) : |(x (j i)-q (j i))-v i| ≤ η := by
    change |(x (j i)-q (j i))-(z (j i)-⌊z (j i)+1/2⌋)| ≤ η
    rw [hq,sub_sub_sub_cancel_right]; exact hnear _
  refine ⟨hq,fun l => ?_,?_⟩
  · have hinc := hmono (Fin.castSucc_le_succ l)
    have h₁ := abs_le.mp (hd l.succ)
    have h₂ := abs_le.mp (hd l.castSucc)
    dsimp only [edgeRadius]
    refine ⟨by linarith only [hinc,hη],abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hinc]
  · have hsum : (∑ l : Fin m, (v l.succ-v l.castSucc))=v (Fin.last m)-v 0 := by
      rw [sum_sub_distrib]
      linarith only [Fin.sum_univ_succ v,Fin.sum_univ_castSucc v]
    simp only [edgeRadius,sum_add_distrib,hsum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hlast := abs_le.mp (hd (Fin.last m))
    have hfirst := abs_le.mp (hd 0)
    linarith only [hlast.1,hfirst.2,(hband (j (Fin.last m))).2,(hband (j 0)).1]

#print axioms stable_path
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.SortedForests
