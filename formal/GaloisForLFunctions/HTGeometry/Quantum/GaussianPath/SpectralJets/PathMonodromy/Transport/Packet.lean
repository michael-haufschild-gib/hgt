import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.PathMonodromy.Axis
import GaloisForLFunctions.HTGeometry.RootPacketPowerSum
import GaloisForLFunctions.HTGeometry.SpectralDiscriminantPolynomial
import GaloisForLFunctions.HTGeometry.SpectralPathCovering

/-! # Complete root packets on the simple locus of a polynomial pencil -/

open Matrix Filter Topology MvPolynomial
namespace GaloisForLFunctions.HTGeometry.PathMonodromy
noncomputable section

variable {θ : Type} {D : ℕ} {A : Pencil θ D} {x : θ → ℂ} {v w : Fin D → ℂ}

def packet (A : Pencil θ D) (x : θ → ℂ) (v : Fin D → ℂ) : Prop :=
  Function.Injective v ∧ ∀ i, (atPoint A x).charpoly.eval (v i) = 0

theorem packet.relabel (hv : packet A x v) (σ : Equiv.Perm (Fin D)) :
    packet A x (v ∘ σ) := ⟨hv.1.comp σ.injective,fun i => hv.2 (σ i)⟩

theorem packet.resultant (hv : packet A x v) :
    eval x (matrixCharacteristicResultantPolynomial A) ≠ 0 := by
  change (eval₂Hom (RingHom.id ℂ) x) (matrixCharacteristicResultantPolynomial A) ≠ 0
  rw [eval_matrixCharacteristicResultantPolynomial]
  exact matrixCharacteristicResultant_ne_zero_of_complete_injective_roots _ v hv.1 hv.2

theorem packet.trace (hv : packet A x v) (k : ℕ) :
    eval x (A^k).trace = ∑ i, v i ^ k := by
  rw [←trace_mapMatrix,map_pow]
  apply (sum_pow_rootPacket_eq_trace_pow_fin _ v hv.1 ?_ k).symm
  intro i
  rw [matrixCharpolyRelation,←Matrix.eval_charpoly]
  exact hv.2 i

/-- A full set of distinct labels exhausts the roots, even away from
the Hermitian slice. -/
theorem packet.exhaust (hv : packet A x v) {z : ℂ}
    (h : (atPoint A x).charpoly.eval z = 0) : ∃ i, v i = z := by
  let H := atPoint A x
  have he : Finset.univ.val.map v = H.charpoly.roots := by
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_subset (Finset.univ.nodup.map hv.1)]
      intro a ha
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
      exact (Polynomial.mem_roots H.charpoly_monic.ne_zero).mpr (hv.2 i)
    · rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits H.charpoly),
        H.charpoly_natDegree_eq_dim]
      simp
  have hm : z ∈ H.charpoly.roots := (Polynomial.mem_roots H.charpoly_monic.ne_zero).mpr h
  rw [←he] at hm
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hm
  exact ⟨i,hi⟩

theorem packet.matching (hv : packet A x v) (hw : packet A x w) :
    ∃ σ : Equiv.Perm (Fin D), w = v ∘ σ := by
  choose f hf using fun i => hv.exhaust (hw.2 i)
  have hi : Function.Injective f := fun i j hij =>
    hw.1 ((hf i).symm.trans ((congrArg v hij).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),funext fun i => (hf i).symm⟩

/-- A continuous enumeration cannot change its matching near a point
where the limiting values are all different. -/
theorem match_near {T : Type*} [TopologicalSpace T] {t : T}
    {p : T → θ → ℂ} {u f : T → Fin D → ℂ}
    (hu : ∀ᶠ s in 𝓝 t, packet A (p s) (u s)) (hf : ∀ᶠ s in 𝓝 t, packet A (p s) (f s))
    (huc : ∀ i, ContinuousAt (fun s => u s i) t) (hfc : ∀ i, ContinuousAt (fun s => f s i) t)
    (he : u t = f t) : u =ᶠ[𝓝 t] f := by
  have h (i j : Fin D) : ∀ᶠ s in 𝓝 t, u s i = f s j → i = j := by
    by_cases hij : i = j
    · exact .of_forall fun _ _ => hij
    have hn : u t i - f t j ≠ 0 := by
      rw [he]
      exact sub_ne_zero.mpr (hf.self_of_nhds.1.ne hij)
    exact ((huc i).sub (hfc j)).eventually_ne hn |>.mono fun _ hd h' =>
      (hd (sub_eq_zero.mpr h')).elim
  filter_upwards [hu,hf,eventually_all.mpr fun i => eventually_all.mpr (h i)] with s hs ht' hk
  funext i
  obtain ⟨j,hj⟩ := ht'.exhaust (hs.2 i)
  exact hj.symm.trans (congrArg (f s) (hk i j hj.symm).symm)

#print axioms packet.matching
#print axioms match_near
end
end GaloisForLFunctions.HTGeometry.PathMonodromy
