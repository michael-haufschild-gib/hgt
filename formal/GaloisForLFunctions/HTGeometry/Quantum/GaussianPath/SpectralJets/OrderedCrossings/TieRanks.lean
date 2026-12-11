import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.SimpleSwitch
import Mathlib.Data.Fintype.BigOperators

/-! # The rank of each coordinate in the finite difference at a tie -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
noncomputable section

/-- The two exceptional entries occupy the ranks immediately following the
strict sublevel set. Every other sorted entry has zero second difference. -/
theorem tie_ranks {I : Type*} [Fintype I] {N : ℕ} (e₀ : Fin N ≃ I)
    (v d : I→ℝ) {a b : I} {h : ℝ} (hab : a≠b) (hh : 0<h)
    (hzero : v a=0) (htie : v b=0) (ha : d a=0) (hb : d b=h)
    (hd : ∀ i, 0≤d i ∧ d i≤h)
    (hgap : ∀ i j, i≠j → (i=a ∧ j=b) ∨ (i=b ∧ j=a) ∨ 2*h≤|v i-v j|) :
    let l := (univ.filter (fun i => v i<0)).card
    ∃ e : Fin N ≃ I, Monotone (v ∘ e) ∧ ∀ i,
      let plus := fun k => v (e k)+d (e k)
      let minus := fun k => v (e k)-d (e k)
      (plus ∘ Tuple.sort plus) i+(minus ∘ Tuple.sort minus) i-2*v (e i)=
        (if i.val=l+1 then h else 0)-(if i.val=l then h else 0) := by
  classical
  intro l
  let e := (Tuple.sort (fun k => v (e₀ k)+d (e₀ k))).trans e₀
  let A := e.symm a
  let B := e.symm b
  have hmono : Monotone (fun k => v (e k)+d (e k)) :=
    Tuple.monotone_sort (fun k => v (e₀ k)+d (e₀ k))
  have hA : e A=a := e.apply_symm_apply _
  have hB : e B=b := e.apply_symm_apply _
  have hAB : A<B := by
    apply lt_of_le_of_ne _ (fun he => hab (hA.symm.trans ((congrArg e he).trans hB)))
    by_contra! hn
    have he := hmono hn.le
    dsimp only at he
    rw [hB,hA,ha,hb,htie,hzero] at he
    linarith only [he,hh]
  have ho {j k : Fin N} (hjk : j<k) :
      (j=A ∧ k=B) ∨ v (e j)+h≤v (e k) := by
    rcases hgap _ _ (e.injective.ne hjk.ne) with ⟨hj,hk⟩|⟨hj,hk⟩|hg
    · exact Or.inl ⟨e.injective (hj.trans hA.symm),e.injective (hk.trans hB.symm)⟩
    · have hj' := e.injective (hj.trans hB.symm)
      have hk' := e.injective (hk.trans hA.symm)
      exact (hAB.asymm (hj' ▸ hk' ▸ hjk)).elim
    · have hm := hmono hjk.le
      dsimp only at hm
      rcases le_abs.mp hg with hg|hg
      · linarith only [hg,hm,(hd (e j)).1,(hd (e k)).2,hh]
      · exact Or.inr (by linarith only [hg,hh])
  have hv : Monotone (v ∘ e) := monotone_iff_forall_lt.mpr fun j k hjk => by
    change v (e j)≤v (e k)
    rcases ho hjk with ⟨rfl,rfl⟩|hg
    · rw [hA,hB,hzero,htie]
    · linarith only [hg,hh]
  have hpre (k : Fin N) : v (e k)<0 ↔ k<A := by
    constructor
    · intro h
      by_contra! hn
      have he := hv hn
      change v (e A)≤v (e k) at he
      rw [hA,hzero] at he
      exact h.not_ge he
    · intro h
      rcases ho h with ⟨_,hbad⟩|hg
      · exact (hAB.ne hbad).elim
      · rw [hA,hzero] at hg
        linarith only [hg,hh]
  have hmap : (Iio A).map e.toEmbedding=univ.filter (fun i => v i<0) := by
    ext i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [mem_map,Equiv.toEmbedding_apply,Equiv.apply_eq_iff_eq,exists_eq_right,mem_Iio,
      mem_filter,mem_univ,true_and,hpre]
  have hAc : A.val=l := by simpa only [card_map,Fin.card_Iio,l] using congrArg Finset.card hmap
  have hBc : B.val=l+1 := by
    by_contra hn
    have hlt : A.val<B.val := hAB
    have hnext : A.val+1<B.val := by omega
    let k : Fin N := ⟨A.val+1,hnext.trans B.isLt⟩
    have hak : A<k := Nat.lt_succ_self _
    have hkb : k<B := hnext
    have hg₁ : v (e A)+h≤v (e k) := (ho hak).resolve_left fun h => hkb.ne h.2
    have hg₂ : v (e k)+h≤v (e B) := (ho hkb).resolve_left fun h => hak.ne h.1.symm
    rw [hA,hzero] at hg₁
    rw [hB,htie] at hg₂
    linarith only [hg₁,hg₂,hh]
  refine ⟨e,hv,fun i => ?_⟩
  have he := sorted_switch (v ∘ e) (d ∘ e) hAB hh (by simp only [Function.comp_apply,hA,hB,hzero,htie])
    (fun j k hjk => ho hjk) (fun k => hd (e k))
    (by simp only [Function.comp_apply,hA,ha]) (by simp only [Function.comp_apply,hB,hb]) i
  have hiA : i=A ↔ i.val=l := ⟨fun he => he ▸ hAc, fun he => Fin.ext (he.trans hAc.symm)⟩
  have hiB : i=B ↔ i.val=l+1 := ⟨fun he => he ▸ hBc, fun he => Fin.ext (he.trans hBc.symm)⟩
  simpa only [Function.comp_apply,hiA,hiB] using he

#print axioms tie_ranks
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
