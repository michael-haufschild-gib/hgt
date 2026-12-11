import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.BranchQuotient
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets.DoubleGram
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.ComplexChart
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SpinExtension.DirectedBond.Gaussian.DetectorGerm

/-! # Detecting all anchored reciprocal response matrices from simple eigenvalue germs -/

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open SpectralJets Matrix MvPolynomial Finset Filter Set
open scoped Classical
variable {n D : ℕ} {R : Type*} [CommRing R]


def rows (p : MvPolynomial (Option (Fin n)) R) (K : ℕ) (k : Fin D) (w : Fin D→List (Fin n)) (i : Fin D) :=
  if i=k then (1 : PairPoly (Fin n) R) else padded p K (w i)

def table (k a : Fin D) (w : Fin D→List (Fin n)) (f : Fin D→(Fin n → ℂ)→ℂ) (x : (Fin n → ℂ)) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j => if i=k then 1 else if j=a then 0 else mixed (w i) (fun y => (f a y-f j y)⁻¹) x

/-- A single coefficient polynomial tests full mixed rank at every anchor. The
constant row isolates the omitted anchor column. -/
theorem chart_detector (A : Fin n→Matrix (Fin D) (Fin D) R) (φ : R→+*ℂ)
    {U : Set (Fin n → ℂ)} (ho : IsOpen U) (f : Fin D → (Fin n → ℂ)→ℂ) (hf : ∀ j, AnalyticOnNhd ℂ (f j) U)
    (hi : ∀ z∈U, Function.Injective (fun j => f j z))
    (hroot : ∀ z∈U, ∀ j, matrixCharpolyRelation (∑ a, z a • (A a).map φ,f j z)=0)
    (hs : ∀ z∈U, ∀ j, onRoot (pderiv none (map φ (characteristic A))) (f j) z≠0)
    {x : (Fin n → ℂ)} (hx : x∈U) (K : ℕ) (k : Fin D) (w : Fin D→List (Fin n)) (hw : ∀ i, (w i).length≤K) :
    eval₂Hom φ x (detector (pencil A) (rows (characteristic A) K k w))≠0 ↔ ∀ a, (table k a w f x).det≠0 := by
  let E := fun j => f j x
  let p := map φ (characteristic A)
  have htr (b : ℕ) : eval₂Hom φ x ((pencil A)^b).trace=∑ j, (E j)^b := by
    rw [←trace_mapMatrix,map_pow,eval_pencil]
    exact (sum_pow_rootPacket_eq_trace_pow _ E (hi x hx) (hroot x hx) b).symm
  rw [eval_detector_ne _ φ x E (hi x hx) htr]
  apply forall_congr' fun a => ?_
  let d (j : Fin D) := if j=a then (1:ℂ) else (E a-E j)*(pairAt (divisor p) (E a) (E j) x)^(1+2*K)
  let V (i j : Fin D) := eval₂ φ (fun o : Option (Option (Fin n)) => o.elim (E j) (fun y => y.elim (E a) x))
    (rows (characteristic A) K k w i)
  have hpr (j) (z) (hz : z∈U) : onRoot p (f j) z=0 := by
    rw [onRoot,eval_map]
    change eval₂Hom φ (fun o : Option (Fin n) => o.elim (f j z) z) (characteristic A) = 0
    rw [eval_characteristic]
    exact hroot z hz j
  have hresp (i j : Fin D) (hn : j≠a) := padded_response p (f a) (f j) ho
    (fun z hz => ((hf a z hz).differentiableAt).differentiableWithinAt)
    (fun z hz => ((hf j z hz).differentiableAt).differentiableWithinAt)
    (hpr a) (hpr j) (fun z hz => hs z hz a) (fun z hz => hs z hz j)
    (fun z hz => (hi z hz).ne hn.symm) (w i) (hw i) x hx
  have hd (j) : d j≠0 := by
    by_cases hj : j=a
    · simp [d,hj]
    · simpa only [d,if_neg hj,E] using (hresp k j hj).1
  have hrow (i j) (h : i≠k) : V i j=pairAt (padded p K (w i)) (E a) (E j) x := by
    change eval₂ φ _ (if _ then _ else _) = _
    rw [if_neg h,←eval_map,padded_map]; rfl
  change (Matrix.of V).det≠0 ↔ _
  rw [isolated_pivot k a (Matrix.of V) (table k a w f x) d]
  · exact mul_ne_zero_iff_right (prod_ne_zero_iff.mpr fun j _ => hd j)
  · simp [V,rows,table,d]
  · intro i h
    exact ⟨(hrow i a h).trans (padded_self p K _ _ _),by simp [table,h]⟩
  · intro i j hi'
    by_cases hj : j=a
    · subst j
      rw [Matrix.of_apply,hrow i a hi',padded_self]
      simp [table,hi']
    · rw [Matrix.of_apply,hrow i j hi']
      simpa only [d,if_neg hj,table,Matrix.of_apply,if_neg hi',E] using (hresp i j hj).2

#print axioms chart_detector
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets

namespace GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
noncomputable section
open Matrix MvPolynomial Filter Topology Set SpectralJets SpectralJets.SpinExtension.DirectedBond
open scoped Classical
open private partial_value from GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.SpinExtension.DirectedBond.Gaussian.DetectorGerm
variable {n D : ℕ} {R : Type*} [CommRing R]

/-- The detector equivalence is independent of analytic labeling and choice of chart. -/
theorem germ_detector (A : Fin n → Matrix (Fin D) (Fin D) R) (φ : R→+*ℂ)
    (x : Fin n→ℂ) (f : Fin D → (Fin n→ℂ) → ℂ) (hi : Function.Injective (fun l => f l x))
    (hf : ∀ l, AnalyticAt ℂ (f l) x ∧ ∀ᶠ z in 𝓝 x,
      matrixCharpolyRelation (∑ a, z a • (A a).map φ,f l z)=0)
    (K : ℕ) (k : Fin D) (w : Fin D→List (Fin n)) (hw : ∀ i, (w i).length≤K) :
    eval₂Hom φ x (detector (pencil A) (rows (characteristic A) K k w))≠0 ↔ ∀ a, (table k a w f x).det≠0 := by
  have h₁ (l) := (hf l).1.eventually_analyticAt.and (hf l).2
  have h₂ (i j : Fin D) : ∀ᶠ z in 𝓝 x, f i z=f j z → i=j := by
    by_cases he : i=j
    · exact Eventually.of_forall fun _ _ => he
    · have hn := ((hf i).1.continuousAt.sub (hf j).1.continuousAt).eventually_ne (sub_ne_zero.mpr (hi.ne he))
      exact hn.mono fun _ h e => (sub_ne_zero.mp h e).elim
  have hnear := (eventually_all.mpr h₁).and (eventually_all.mpr fun i => eventually_all.mpr (h₂ i))
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hnear
  apply chart_detector A φ ho f (fun j z hz => ((hU hz).1 j).1)
    (fun z hz _ _ => (hU hz).2 _ _) (fun z hz j => ((hU hz).1 j).2) _ hx K k w hw
  intro z hz j
  rw [onRoot,partial_value]
  exact simple_packet _ (fun i => f i z) (fun _ _ => (hU hz).2 _ _) (fun i => by
    simpa only [matrixCharpolyRelation,←Matrix.eval_charpoly] using ((hU hz).1 i).2) j

#print axioms germ_detector
end
end GaloisForLFunctions.HTGeometry.ReturnExcursions.OriginalWait.ReciprocalGaps.Jets
