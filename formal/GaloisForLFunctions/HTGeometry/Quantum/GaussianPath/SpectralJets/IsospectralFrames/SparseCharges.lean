import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.IsospectralFrames.Witness
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.SparseWalsh

/-! # Few charged levels require only low derivatives and short prefixes -/

open Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
open OrderedCrossings.SparseWalsh
noncomputable section
open scoped Classical
variable {K : ℕ}

/-- A charge on fewer than 2^(r+1) levels has a nonzero derivative of
order at most r+1. Its innermost onsite field is among the first r sites. -/
theorem sparse_separation (r : ℕ) (m : Fin (2^K) → ℝ)
    (hm : m ≠ 0) (hz : ∑ j, m j = 0) (hs : (univ.filter fun j => m j ≠ 0).card < 2^(r+1)) :
    ∃ (i : Fin K) (u : List (Coordinates K)), i.val < r ∧ u.length ≤ i.val+1 ∧
      ∑ j, m j * realMixed (u ++ [onsiteZ i]) (fun θ => levels K θ j) (witness K) ≠ 0 := by
  let d := dyadic K
  let e := label d
  let c := m ∘ e
  have hc : c ≠ 0 := fun h => hm (funext fun j => by
    simpa only [c,Function.comp_apply,Equiv.apply_symm_apply,Pi.zero_apply] using congrFun h (e.symm j))
  have hsub : (support c).card ≤ (univ.filter fun j => m j ≠ 0).card := by
    apply card_le_card_of_injOn e _ (e.injective.injOn)
    exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have hnon : ¬ ∀ S : Finset (Fin K), S.card ≤ r → moment c S = 0 := by
    exact fun h => (hsub.trans_lt hs).not_ge (support_lower r c hc h)
  push Not at hnon
  obtain ⟨S,hS,hn⟩ := hnon
  unfold moment at hn
  have hinst : (fun a b : Fin K => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (Fin K)) :=
    Subsingleton.elim _ _
  rw [hinst] at hn
  have hsum : ∑ x, c x = 0 := (e.sum_comp m).trans hz
  have hpos : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr
    fun h => hn (by simpa [h,character] using hsum))
  have hn' : ∑ x, c x * zSetSign S x ≠ 0 := by
    simpa only [character_real] using hn
  have hp : response S.card d S c ≠ 0 := by
    intro h
    apply mul_ne_zero (weight_pos dyadic_pos (dyadic_squares K) S).ne' hn'
    rw [←coeff_response,h,Polynomial.coeff_zero]
  have hK : S.card ≤ K := by simpa using card_le_univ S
  let i : Fin K := ⟨S.card-1,by omega⟩
  have he : i.val+1 = S.card := Nat.sub_add_cancel hpos
  have hp' : response (i.val+1) d S c ≠ 0 := he.symm ▸ hp
  obtain ⟨u,hu,hv⟩ := from_response i S m hp'
  exact ⟨i,u,by omega,hu.trans_eq he.symm,hv⟩

#print axioms sparse_separation
end
end GaloisForLFunctions.HTGeometry.SpectralJets.IsospectralFrames
