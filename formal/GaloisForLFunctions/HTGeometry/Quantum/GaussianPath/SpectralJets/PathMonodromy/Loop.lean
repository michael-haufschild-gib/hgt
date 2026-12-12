import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Axis

/-! # An exact transposition at a common parameter of the extension plane -/

open Matrix unitInterval
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section
variable {θ J : Type} {D : ℕ}
  [Fintype J] [DecidableEq J] {E : J → ℝ} {q : J × Bool ≃ Fin D}
  {M : Matrix J J ℂ} {A : Pencil θ D} {P : ℂ × ℂ → θ → ℂ}

private def embedReal (x : ℝ × ℝ) : ℂ × ℂ := (x.1,x.2)

private theorem continuous_embedReal : Continuous embedReal :=
  (Complex.continuous_ofReal.comp continuous_fst).prodMk (Complex.continuous_ofReal.comp continuous_snd)

/-- The detour can be taken arbitrarily near the isolated crossing.
Two excursions along the complex axis preserve the affine labels. -/
theorem swap_loop (hp : Continuous P) (h : realizes A P E M) (he : Function.Injective E)
    (hg : distinctGaps E) (hM : M.IsHermitian) {a b : J} (hab : a ≠ b)
    (hm : M a b ≠ 0) {v : ℝ} (hv : Function.Injective (splitAxis E q v)) :
    Nonempty (LabeledPolynomialMatrixPath A (P (v,0)) (P (v,0)) (labels E q v)
      (labels E q v ∘ Equiv.swap (q (a,false)) (q (b,true)))) := by
  let τ := Equiv.swap (q (a,false)) (q (b,true))
  have hn : exchangeBond M q (q (a,false)) (q (b,true)) ≠ 0 := by
    rwa [exchangeBond_apply]
  obtain ⟨z,w,hz,hw,p,f,hp',h0,h1,hf,hi,hr,hl,ht⟩ :=
    real_exchange (continuous_splitAxis E q) (exchangeBond_hermitian hM q)
      (split_crossing he hg hab q) hn (split_sub E q a b)
  have path : Nonempty (LabeledPolynomialMatrixPath A
      (P (z,0)) (P (w,0)) (labels E q z) (labels E q w ∘ τ)) := by
    have ha (l : Fin D) (s : I) :
        (atPoint A (P (embedReal (p s)))).charpoly.eval (f s l) = 0 := by
      rw [embedReal,h,←plane_charpoly E M q (p s)]
      exact hr s l
    refine ⟨⟨⟨⟨fun s => P (embedReal (p s)),hp.comp (continuous_embedReal.comp hp')⟩,?_,?_⟩,
      fun l => ⟨⟨fun s => f s l,(continuous_apply l).comp hf⟩,?_,?_⟩,ha,hi⟩⟩
    · simp [h0,embedReal]
    · simp [h1,embedReal]
    · simpa only [ContinuousMap.coe_mk,labels_real] using hl l
    · simpa only [ContinuousMap.coe_mk,Function.comp_apply,τ,labels_real] using ht l
  obtain ⟨L⟩ := axis_transport hp h he hv hz
  obtain ⟨R⟩ := axis_transport hp h he hw hv
  obtain ⟨C⟩ := path
  exact ⟨L.trans (C.trans (R.relabel τ))⟩

#print axioms swap_loop
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
