import GaloisForLFunctions.HTGeometry.ConstraintRelativity.ResidueParameter

/-!
# Identification of every law over a maximal first contact

The parameter is intrinsic. If the second contact is multiplied by an
element of the first ideal, the fibre of the three projection maps is
in bijection with the entire residue field.
-/

namespace HTGeometry.ConstraintRelativity.ThreeBranches
noncomputable section

variable {R : Type*} [CommRing R] {a c r s : R}
  {I J : Ideal R} {A : Subalgebra R (Fin 3 → R)}

variable (ha : (Ideal.span {a}).IsMaximal) (hc : Separated a c)

theorem indexed_surjective (hp : Pairs a c A) : ∃ q, indexedLaw ha hc q = A := by
  letI := ha
  letI := Ideal.Quotient.field (Ideal.span {a})
  obtain ⟨I,r,h,rfl⟩ := classification.mp hp
  by_cases he : I = ⊤
  · subst I
    let q : Index a c := ⟨0,by simp⟩
    refine ⟨q,?_⟩
    rw [indexedLaw,dif_pos (show q.val=0 from rfl),law_eq]
    exact ⟨rfl,by trivial⟩
  have hi : Ideal.span {a} = I :=
    ha.eq_of_le he ((Ideal.span_singleton_le_iff_mem I).mpr h.1)
  subst I
  have hq : reduce a r ≠ 0 := (unit_iff.mp h.2.2.1).ne_zero
  have hu := (unit_iff.mp h.2.2.2).ne_zero
  rw [map_add,map_one,map_mul] at hu
  let q : Index a c := ⟨reduce a r,hu⟩
  refine ⟨q,?_⟩
  rw [indexedLaw,dif_neg (show q.val ≠ 0 from hq),law_eq]
  exact ⟨rfl,Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out q.val)⟩

abbrev Fibre (a c : R) := {A : Subalgebra R (Fin 3 → R) // Pairs a c A}

def fibreEquiv : Index a c ≃ Fibre a c :=
  Equiv.ofBijective (fun q => ⟨indexedLaw ha hc q,indexed_pairs ha hc q⟩)
    ⟨fun _ _ e => indexed_injective ha hc (congrArg Subtype.val e),by
      intro A
      obtain ⟨q,he⟩ := indexed_surjective ha hc A.property
      exact ⟨q,Subtype.ext he⟩⟩

include ha in
theorem all_indices (e : a ∣ c) (q : residue a) : 1 + reduce a c * q ≠ 0 := by
  letI := ha
  letI := Ideal.Quotient.field (Ideal.span {a})
  have hz : reduce a c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr e)
  rw [hz,zero_mul,add_zero]
  exact one_ne_zero

def nestedEquiv (e : a ∣ c) : residue a ≃ Fibre a c :=
  Equiv.trans (show residue a ≃ Index a c from
    { toFun := fun q => ⟨q,all_indices ha e q⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (fibreEquiv ha hc)

theorem nested_triple (e : a ∣ c) (q : residue a) (x u v : R) :
    triple a c x u v ∈ (nestedEquiv ha hc e q).val ↔
      q = 0 ∨ reduce a v = q * reduce a u :=
  indexed_triple ha hc ⟨q,all_indices ha e q⟩ x u v

end
end HTGeometry.ConstraintRelativity.ThreeBranches
