import GaloisForLFunctions.HTGeometry.ConstraintRelativity.JetClassification
import GaloisForLFunctions.HTGeometry.ConstraintRelativity.DetectorConjugacy

/-!
# Source algebras represented by minimum detectors

Fix a unital observation space U in a finite commutative algebra E.
Take the trivial extension by the dual and mark the last discarded
coefficient. We calculate both detector costs and the full fibre over
the preceding law. When U^s = E and d > s, conjugacy of the operator
algebras, with no parameter or labels, is equivalent to isomorphism
of the original pairs.
-/

namespace HTGeometry.ConstraintRelativity.Detector.Jets
open GaloisForLFunctions.RepresentationLifting Polynomial Module RelativeDuality Continuation
noncomputable section
variable {k ι : Type*} [Field k]
variable {D : Type*} [CommRing D] [Algebra k D] {N i j d : ℕ}

variable {E F : Type*} [CommRing E] [Algebra k E] [CommRing F] [Algebra k F]
    {U : Submodule k E} {V : Submodule k F} {s : ℕ}

theorem rank_image (f : E →ₐ[k] D) (hf : Function.Injective f) (U : Submodule k E) :
    finrank k (U.map f.toLinearMap) = finrank k U := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (f := f.toLinearMap.domRestrict U)
    (hf.comp (Submodule.subtype_injective U))

theorem volume_map (f : E →ₐ[k] D) (hf : Function.Injective f) (U : Submodule k E) (d : ℕ) :
    volume (U.map f.toLinearMap) d = volume U d := by
  unfold volume
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Submodule.map_pow,rank_image f hf]

theorem power_transport (e : E ≃ₐ[k] F) (h : ∀ a, a ∈ U ↔ e a ∈ V) (i : ℕ) (a : E) :
    a ∈ U^i ↔ e a ∈ V^i := by
  have he : U.map e.toAlgHom.toLinearMap = V := by
    ext b
    rw [Submodule.mem_map]
    obtain ⟨b,rfl⟩ := e.surjective b
    exact ⟨fun ⟨x,hx,hb⟩ => (h b).mp (e.injective hb ▸ hx),
      fun hb => ⟨b,(h b).mpr hb,rfl⟩⟩
  rw [← he,← Submodule.map_pow,Submodule.mem_map]
  exact ⟨fun ha => ⟨a,ha,rfl⟩,fun ⟨b,hb,hba⟩ => e.injective hba ▸ hb⟩

namespace Double

abbrev obs (U : Submodule k E) := U.map (includeLeft k E).toLinearMap

abbrev response (hd : 0 < d) (hU : (1 : E) ∈ U) := model hd hU (vanishes k E)

/-- It suffices to lift the products through degree d. -/
theorem lift_partial (e : E ≃ₗ[k] F) (h1 : e 1 = 1)
    (h : ∀ i < d, ∀ u, u ∈ U^i ↔ e u ∈ V^i)
    (hm : ∀ i j : ℕ, i < d → j < d → i+j ≤ d → ∀ u ∈ U^i, ∀ v ∈ U^j, e (u*v) = e u * e v) :
    Partial (obs U) (obs V) (evaluate k E) (evaluate k F) d (move e) := by
  refine ⟨?_,move_eval e h1,?_,?_⟩
  · rw [← map_one (includeLeft k E),move_left,h1,map_one]
  · intro i hi a
    unfold obs
    rw [← Submodule.map_pow,← Submodule.map_pow]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨e u,(h _ hi u).mp hu,(move_left e u).symm⟩
    · rintro ⟨b,hb,he⟩
      obtain ⟨u,rfl⟩ := e.surjective b
      refine ⟨u,(h _ hi u).mpr hb,(move e).injective ?_⟩
      rw [AlgHom.toLinearMap_apply,move_left];exact he
  · intro i j hi hj hij a ha b hb
    unfold obs at ha hb
    rw [← Submodule.map_pow] at ha hb
    obtain ⟨u,hu,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hb
    rw [AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,← map_mul,
      move_left,move_left,move_left,hm i j hi hj hij u hu v hv,map_mul]

theorem induced (hd : 0 < d) (hU : (1 : E) ∈ U) (hV : (1 : F) ∈ V)
    (e : E ≃ₐ[k] F) (h : ∀ a, a ∈ U ↔ e a ∈ V) :
    Nonempty (response hd hU ≃ₐ[k] response hd hV) := by
  have he := lift_partial (d := d) (U := U) (V := V) e.toLinearEquiv (map_one e)
    (fun i _ => power_transport e h i) (fun _ _ _ _ _ a _ b _ => map_mul e a b)
  exact ⟨lift hd (unit_image _ hU) (image_under d (vanishes k E))
    (unit_image _ hV) (image_under d (vanishes k F)) he⟩

theorem recovers [Nontrivial E] (hd : 0 < d) (hU : (1 : E) ∈ U) (hV : (1 : F) ∈ V)
    (hs : 0 < s) (ht : s < d) (ha : U^s = ⊤) (hb : V^s = ⊤) :
    Nonempty (response hd hU ≃ₐ[k] response hd hV) ↔
      ∃ e : E ≃ₐ[k] F, ∀ a, a ∈ U ↔ e a ∈ V := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨_,_,_,e,⟨_,he⟩,_⟩ := reflects hd hU hV (vanishes k E) (vanishes k F)
      (faithful k E) (faithful k F) hs ht ha hb φ
    exact ⟨e,he⟩
  · rintro ⟨e,h⟩
    exact induced hd hU hV e h

variable [FiniteDimensional k E] [FiniteDimensional k F] [Nontrivial E] [Nontrivial F]

def marker (k E : Type*) [Field k] [CommRing E] [Algebra k E] [Nontrivial E] :=
  (normalized k E).choose

theorem mark (k E : Type*) [Field k] [CommRing E] [Algebra k E] [Nontrivial E] :
    evaluate k E (marker k E) = 1 := (normalized k E).choose_spec

theorem full (hd : 0 < d) (hU : (1 : E) ∈ U) :
    FullCost (response hd hU) (topMark d (marker k E)) := by
  haveI := finite_jet (D := Double k E) k (2*d+2)
  exact (full_pairing (A := response hd hU) (mark k E)
    (high hd (unit_image _ hU) (image_under d (vanishes k E)) (by omega) (by omega))).mpr
      (pairing k E)

/-- A single minimum detector up to a change of state coordinates
recovers the whole pair once the indicated powers span. -/
theorem detection (hd : 0 < d) (hU : (1 : E) ∈ U) (hV : (1 : F) ∈ V)
    (hs : 0 < s) (ht : s < d) (ha : U^s = ⊤) (hb : V^s = ⊤) :
    Same (response hd hU) (topMark d (marker k E)) (response hd hV) (topMark d (marker k F)) ↔
      ∃ e : E ≃ₐ[k] F, ∀ a, a ∈ U ↔ e a ∈ V := by
  haveI := finite_jet (D := Double k E) k (2*d+2)
  haveI := finite_jet (D := Double k F) k (2*d+2)
  exact (same_iff (full hd hU) (full hd hV)).trans (recovers hd hU hV hs ht ha hb)

theorem kernel_dimension (k E : Type*) [Field k] [CommRing E] [Algebra k E]
    [FiniteDimensional k E] [Nontrivial E] :
    finrank k (LinearMap.ker (evaluate k E)) = 2 * finrank k E - 1 := by
  have he := hyperplane (mark k E)
  rw [size] at he
  omega

abbrev before (hd : 0 < d) (hU : (1 : E) ∈ U) :=
  previous hd (unit_image _ hU) (image_under d (vanishes k E)) (mark k E)

/-- The two costs and all choices at the new precision for any
finite-dimensional commutative algebra and any unital subspace. -/
theorem measurement (hd : 0 < d) (hU : (1 : E) ∈ U) :
    (∀ n, retains (action (before hd hU)) (before hd hU).toSubmodule
      (prior d (marker k E)) n ↔ volume U d + (2 * finrank k E - 1) ≤ n) ∧
    (∀ L : Refinements (response hd hU) (topMark d (marker k E)), ∀ n,
      retains (action L.val) L.val.toSubmodule (topMark d (marker k E)) n ↔
      volume U d + 2 * (2 * finrank k E - 1) ≤ n) ∧
    Nonempty ((Fin (2 * finrank k E - 1 + finrank k U -
      finrank k ↥(U^d : Submodule k E)) → k) ≃
       Refinements (response hd hU) (topMark d (marker k E))) := by
  have hv := unit_image (includeLeft k E) hU
  have hw := image_under (U := U) d (vanishes k E)
  have he := costs hd hv hw (mark k E) (pairing k E)
  rw [volume_map _ (faithful k E),kernel_dimension] at he
  refine ⟨he.1,he.2,?_⟩
  have hc := choices hd hv hw (mark k E)
  rw [kernel_dimension,← Submodule.map_pow,rank_image _ (faithful k E),
    rank_image _ (faithful k E)] at hc
  exact ⟨hc⟩
end Double

end
end HTGeometry.ConstraintRelativity.Detector.Jets
