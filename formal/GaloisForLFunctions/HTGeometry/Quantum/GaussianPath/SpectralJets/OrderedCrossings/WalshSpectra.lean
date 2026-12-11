import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.SpectralDifferences
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.BinaryCarriers

/-! # All Walsh directions in the ordered physical spectrum -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
open SpectralSorting
noncomputable section

/-- Each nonconstant Walsh direction is a physical line segment through the
same ordered spectrum. At height one half adjacent ranks may coincide. -/
theorem ordered_character_spectra (n : ℕ) (S : Finset (Fin (n+2))) (hS : S.Nonempty) :
    ∃ p : Equiv.Perm (Fin (n+2)), ∃ q : Fin (n+2), ∀ s : ℝ, |s|≤1/2 → ∀ j : Fin (2^(n+2)),
      orderedLevels (binaryShell n p q s) j=(j.val:ℝ)-(∑ i : Fin (n+2),(2:ℝ)^i.val)/2 +
        s*zSetSign S ((binaryIndex (n+2)).symm j) := by
  obtain ⟨p,q,hu⟩ := binary_character_generators n S hS
  refine ⟨p,q,fun s hs j => ?_⟩
  let f := (binaryIndex (n+2)).symm.trans (codeEquiv p).symm
  have hf (i) : codeEquiv p (f i)=(binaryIndex (n+2)).symm i :=
    (codeEquiv p).apply_symm_apply _
  let x (i : Fin (2^(n+2))) : ℝ := (i.val:ℝ)-(∑ k : Fin (n+2),(2:ℝ)^k.val)/2+
      s*zSetSign S ((binaryIndex (n+2)).symm i)
  have hval (i) : Nat.ofBits ((binaryIndex (n+2)).symm i)=i.val :=
    congrArg Fin.val ((binaryIndex (n+2)).apply_symm_apply i)
  have he (i) : (Nat.ofBits (codeEquiv p (f i)):ℝ)-(∑ k : Fin (n+2),(2:ℝ)^k.val)/2+
      s*zSetSign S (codeEquiv p (f i))=x i := by rw [hf,hval]
  have hp (i) : |s*zSetSign S ((binaryIndex (n+2)).symm i)|≤1/2 := by rwa [abs_mul,abs_zSetSign,mul_one]
  have hm : Monotone x := monotone_iff_forall_lt.mpr fun i k hik => by
    have h : (i.val:ℝ)+1≤k.val := by exact_mod_cast (show i.val+1≤k.val from hik)
    dsimp only [x]
    linarith only [h,(abs_le.mp (hp i)).2,(abs_le.mp (hp k)).1]
  have hx : sortedTuple x=x := ((Tuple.comp_sort_eq_comp_iff_monotone (f:=x) (σ:=Equiv.refl _)).mpr hm).symm
  rw [ordered_diagonal _ _ (hu s) f,show
    ((fun a => (Nat.ofBits (codeEquiv p a):ℝ)-(∑ k : Fin (n+2),(2:ℝ)^k.val)/2+s*zSetSign S (codeEquiv p a)) ∘ f)=x from funext he,hx]

#print axioms ordered_character_spectra
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
