import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.IncidentPauliTerms

/-! # Splitting a path generator at the neighbours of a circuit support -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
noncomputable section
variable {n : ℕ}

private def sites : PathLabel n→Finset (Fin (n+2))
  | .inl (v,_) => {v}
  | .inr (e,_) => {e.castSucc,e.succ}

private theorem mem_sites (l : PathLabel n) (v : Fin (n+2)) :
    v∈sites l ↔ pathIncident v l := by
  rcases l with ⟨w,q⟩|⟨e,p⟩ <;> simp [sites,pathIncident,eq_comm]

private theorem sites_card (l : PathLabel n) : (sites l).card≤2 := by
  rcases l with ⟨w,q⟩|⟨e,p⟩
  · simp [sites]
  · exact (card_insert_le ..).trans (by simp)

/-- All terms touching S live in an enlarged packet of at most 43|S|
sites. Every remaining term is supported on the complement of S. -/
theorem split_at_support (u : PathShell n) (S : Finset (Fin (n+2))) :
    ∃ R : Finset (Fin (n+2)), S⊆R ∧ R.card≤43*S.card ∧
      ∃ U V : Matrix (Fin (n+2)→Bool) (Fin (n+2)→Bool) ℂ,
        IsSiteSupported R U ∧ IsSiteSupported Sᶜ V ∧ pathHamiltonian u=U+V := by
  classical
  let L := S.biUnion pathIncidentLabels
  let R := S∪L.biUnion sites
  let A (l : PathLabel n) := (u l:ℂ) • finitePauliMatrix (pathWord l)
  have hR : R.card≤43*S.card := calc
    _ ≤ S.card+(L.biUnion sites).card := card_union_le ..
    _ ≤ S.card+∑ l∈L, (sites l).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ S.card+∑ _l∈L, 2 := Nat.add_le_add_left (sum_le_sum fun l _ => sites_card l) _
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      change S.card+L.card*2≤43*S.card
      have hL : L.card≤21*S.card := pathIncident_union_card S
      omega
  refine ⟨R,subset_union_left,hR,∑ l∈L, A l,∑ l∈Lᶜ, A l,?_,?_,?_⟩
  · apply sum_induction _ (IsSiteSupported R) (fun _ _ => IsSiteSupported.add) (IsSiteSupported.zero R)
    intro l hl
    apply IsSiteSupported.complex_smul
    apply finitePauliMatrix_isSiteSupported_of_eq_none
    intro v hv
    exact pathWord_none_of_not_incidentSite v l fun h =>
      hv (mem_union_right _ (mem_biUnion.mpr ⟨l,hl,(mem_sites l v).mpr h⟩))
  · apply sum_induction _ (IsSiteSupported Sᶜ) (fun _ _ => IsSiteSupported.add) (IsSiteSupported.zero _)
    intro l hl
    exact IsSiteSupported.complex_smul _ (finitePauliMatrix_isSiteSupported_of_eq_none _ _
      (path_supported_compl_of_not_incident S l (mem_compl.mp hl)))
  · rw [pathHamiltonian_eq_sum,Finset.sum_add_sum_compl]

end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
