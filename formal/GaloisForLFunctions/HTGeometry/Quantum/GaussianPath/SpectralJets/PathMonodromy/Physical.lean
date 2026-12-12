import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Symmetry
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.LinearPencil
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.BoundaryField.NumberedWitness

/-! # Full permutation monodromy of a nearest-neighbour Pauli chain -/

open Matrix
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
open SpectralJets SpectralJets.BoundaryField

abbrev Coeff (n : ℕ) := Fin (Fintype.card (ChainLabel n))
abbrev chain (n : ℕ) := pencil (chainPauliFin n)
private abbrev Reg (n : ℕ) := Matrix (Fin n → Bool) (Fin n → Bool) ℂ

private def leaf {n : ℕ} (H B : Reg n) (z g : ℂ) : Reg (n+1) :=
  reindex (snocConfig n) (snocConfig n)
    (physicalLeafHamiltonian H B (boolShift z) (g • layerExchange))

private theorem leaf_charpoly {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (U : Matrix (Fin n → Bool) J ℂ) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1)
    (E : J → ℝ) (B : Reg n) (z g : ℂ) :
    (leaf (U*diagonal (fun i => (E i : ℂ))*Uᴴ) B z g).charpoly =
      (splitMatrix E (Uᴴ*B*U) z g).charpoly := by
  rw [leaf,Matrix.charpoly_reindex,charpoly_physicalLeafHamiltonian U hl hr]
  rw [layerExchange,localExtensionMatrix_selectedLayer,layeredEnergy_boolShift,selectedLayerCoupling_bool]
  rfl

private theorem leaf_affine {n : ℕ} (H B : Reg n) (z g : ℂ) :
    leaf H B z g = leaf H B 0 0 + z • (leaf H B 1 0-leaf H B 0 0)
      + g • (leaf H B 0 1-leaf H B 0 0) := by
  ext i j
  simp only [leaf,physicalLeafHamiltonian,reindex_apply,submatrix_apply,Matrix.add_apply,
    Matrix.sub_apply,layerMatrixCoupling,diagonal_boolShift_eq,Matrix.smul_apply,smul_eq_mul]
  ring

theorem chain_atPoint (n : ℕ) (x : Coeff n → ℂ) :
    atPoint (chain n) x = ∑ a, x a • chainPauliFin n a := by
  ext i j
  simp [atPoint,chain,pencil,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply]

private theorem chain_affine {n : ℕ} (x y w : Coeff n → ℂ) (z g : ℂ) :
    atPoint (chain n) (x + z • (y-x) + g • (w-x)) =
      atPoint (chain n) x + z • (atPoint (chain n) y - atPoint (chain n) x)
      + g • (atPoint (chain n) w - atPoint (chain n) x) := by
  simp only [chain_atPoint,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,add_smul,
    smul_assoc,sub_smul,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.smul_sum]

/-- Three real physical specializations realize the entire complex plane,
including the excursions along the uncoupled complex axis. -/
private theorem physical_plane {n : ℕ} {H B : Reg (n+1)}
    (hH : H ∈ pauliChainSpan (n+1)) (hB : B ∈ pauliSiteSpan (n+1) (Fin.last n)) :
    ∃ P : ℂ × ℂ → Coeff (n+2) → ℂ, Continuous P ∧ ∀ z g,
      (atPoint (chain (n+2)) (P (z,g))).charpoly = (leaf H B z g).charpoly := by
  let e := qubitConfigFin (n+2)
  have h (z g : ℝ) : ∃ x, atPoint (chain (n+2)) x = reindex e e (leaf H B z g) := by
    obtain ⟨x,hx⟩ := mem_range_spectralEnsembleMatrix_of_mem_span
      (reindexFin_mem_span_range_chainPauliFin (splitPath_mem hH hB z g))
    exact ⟨fun a => (x a : ℂ),(chain_atPoint _ _).trans hx⟩
  obtain ⟨x,hx⟩ := h 0 0
  obtain ⟨y,hy⟩ := h 1 0
  obtain ⟨w,hw⟩ := h 0 1
  simp only [Complex.ofReal_zero,Complex.ofReal_one] at hx hy hw
  refine ⟨fun p => x + p.1 • (y-x) + p.2 • (w-x),by fun_prop,fun z g => ?_⟩
  rw [chain_affine,hx,hy,hw,leaf_affine H B z g,←Matrix.charpoly_reindex e]
  rfl

/-- For every K≥3 a common simple base of the open-chain coefficient
pencil admits loops realizing every permutation of the 2^K roots. -/
theorem chain_monodromy (k : ℕ) :
    ∃ (p : Coeff (k+3) → ℂ) (f : Fin (2^(k+3)) → ℂ), Function.Injective f ∧
      (∀ i, (atPoint (chain (k+3)) p).charpoly.eval (f i) = 0) ∧
      fullLoops (chain (k+3)) p f := by
  obtain ⟨E,U,B,he,_,hl,hr,hB,hmem,hH,hm⟩ := exists_pauliChainSeed k
  obtain ⟨P,hp,h⟩ := physical_plane hH hmem
  have ha : realizes (chain (k+3)) P E (Uᴴ*B*U) :=
    fun z g => (h z g).trans (leaf_charpoly U hl hr E B z g)
  have hi := MaximallyProjectiveEnergy.injective he
  have hg : distinctGaps E := by
    intro a b i j hab hij hgap
    have ht : (⟨(b,a),hab.symm⟩ : {p : seedIndex k × seedIndex k // p.1≠p.2}) =
        ⟨(j,i),hij.symm⟩ := maximallyProjectiveEnergy_orientedGap_injective E he hgap
    exact congrArg (fun p => (p.val.2,p.val.1)) ht
  obtain ⟨v,hv⟩ := exists_real_admissible_split_shift E
  let q := seedLeafFin k
  have hf : Function.Injective (labels E q v) :=
    (injective_layerSplitEnergy (Complex.ofReal_injective.comp hi) hv).comp q.symm.injective
  have hd : Function.Injective (splitAxis E q v) := by
    intro i j hij
    apply hf
    rw [labels_real,labels_real,hij]
  have hM : (Uᴴ*B*U).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hB.eq,Matrix.mul_assoc]
  exact ⟨P (v,0),labels E q v,hf,axis_root ha q v,
    split_fullLoops (three_le_card_seedIndex k) hp ha hi hg hM hm hd⟩

#print axioms chain_monodromy
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
