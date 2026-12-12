import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Transport.Packet
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Symmetry

/-! # Reaching any prescribed simple labeling from a full monodromy base -/

open Matrix Filter Topology unitInterval
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {θ : Type} {D : ℕ} [NeZero D]
  {A : Pencil θ D} {x y : θ → ℂ} {v w : Fin D → ℂ}

private theorem lifts_injective {H : I → Box D} (hc : Continuous H)
    (hs : ∀ s, (H s).charpoly.Separable) (f : Fin D → I → ℂ) (hf : ∀ i, Continuous (f i))
    (hi : Function.Injective fun i => f i 0)
    (hr : ∀ i s, (H s).charpoly.eval (f i s) = 0) (s : I) :
    Function.Injective fun i => f i s := by
  let g (i : Fin D) (t : I) : SpectralPathRoot H := ⟨(t,f i t),by
    change matrixCharpolyRelation (H t,f i t) = 0
    rw [matrixCharpolyRelation,←Matrix.eval_charpoly]
    exact hr i t⟩
  have hg (i) : Continuous (g i) :=
    (continuous_id.prodMk (hf i)).subtype_mk _
  intro i j hij
  have he : g i s = g j s := Subtype.ext (Prod.ext rfl hij)
  have ht := (isCoveringMap_spectralPathProjection hc hs).eq_of_comp_eq (hg i) (hg j) rfl s he
  exact hi (congrArg (fun u : SpectralPathRoot H => u.val.2) (congrFun ht 0))

/-- Continuation takes all labels along one path avoiding the resultant.
They reach the prescribed packet up to one permutation. -/
theorem connector (hv : packet A x v) (hw : packet A y w) :
    ∃ ρ : Equiv.Perm (Fin D), Nonempty (LabeledPolynomialMatrixPath A x y v (w ∘ ρ)) := by
  obtain ⟨p,hp⟩ := exists_parameterPath_avoiding_matrixCharacteristicResultant A hv.resultant hw.resultant
  choose f hc h0 hr using fun i => exists_continuous_polynomialMatrixRoot_lift A p hp (hv.2 i)
  have hi : Function.Injective fun i => f i 0 := by
    intro i j he
    exact hv.1 ((h0 i).symm.trans (he.trans (h0 j)))
  have hinj := lifts_injective (continuous_eval_polynomialMatrix_path A p)
    (fun s => matrixCharpoly_separable_of_resultant_eval_ne_zero A (p s) (hp s)) f hc hi hr
  have hw' : packet A y (fun i => f i 1) := by
    refine ⟨hinj 1,fun i => ?_⟩
    simpa only [Path.target,atPoint] using hr i 1
  obtain ⟨ρ,hρ⟩ := hw.matching hw'
  exact ⟨ρ,⟨⟨p,fun i => ⟨⟨f i,hc i⟩,h0 i,congrFun hρ i⟩,hr,hinj⟩⟩⟩

theorem reach_all (hv : packet A x v) (hw : packet A y w) (hl : fullLoops A x v)
    (τ : Equiv.Perm (Fin D)) :
    Nonempty (LabeledPolynomialMatrixPath A x y (v ∘ τ) w) := by
  obtain ⟨ρ,⟨C⟩⟩ := connector hv hw
  obtain ⟨L⟩ := hl τ
  obtain ⟨R⟩ := hl ρ.symm
  have hf : (w ∘ ρ) ∘ ρ.symm = w := by funext i; simp
  have h := C.relabel ρ.symm
  rw [hf] at h
  exact ⟨L.symm.trans (R.trans h)⟩

#print axioms reach_all
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
