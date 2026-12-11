import GaloisForLFunctions.HTGeometry.Quantum.CircuitSynthesis.SpectralSorting.BinaryPhases

/-! # Two binary encodings of a Boolean readout -/

namespace GaloisForLFunctions.HTGeometry.SeparablePhases
noncomputable section

/-- Place the positive labels first and last. Their two indices differ by one full
register on the positive set, after subtracting the common rank shift. -/
theorem predicate_indices {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ∃ f g : α ≃ Fin (Fintype.card α), ∀ x,
      Fintype.card {y // p y} + (g x).val =
        (f x).val + (if p x then Fintype.card α else 0) := by
  let A := {y // p y}
  let B := {y // ¬p y}
  let e := Equiv.sumCompl p
  have h : Fintype.card A + Fintype.card B = Fintype.card α := by
    simpa only [Fintype.card_sum] using Fintype.card_congr e
  let labels := (Fintype.equivFin A).sumCongr (Fintype.equivFin B)
  let f := e.symm.trans (labels.trans (finSumFinEquiv.trans (finCongr h)))
  let g := e.symm.trans (labels.trans ((Equiv.sumComm _ _).trans
    (finSumFinEquiv.trans (finCongr ((Nat.add_comm ..).trans h)))))
  refine ⟨f, g, fun x => ?_⟩
  by_cases hx : p x
  · simp only [f, g, labels, e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_cast,
      finCongr_apply, Fin.val_natAdd, Fin.val_castAdd, if_pos hx]
    dsimp only [A] at h ⊢
    omega
  · simp only [f, g, labels, e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hx,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inr,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_cast,
      finCongr_apply, Fin.val_natAdd, Fin.val_castAdd, if_neg hx, Nat.add_zero]
    rfl

/-- The same Boolean function is a difference of two binary readouts, up to a
constant. Each readout uses all individual wires of one permuted copy of the register. -/
theorem predicate_binary_readouts {m : ℕ} (p : (Fin m → Bool) → Prop) [DecidablePred p] :
    ∃ f g : Equiv.Perm (Fin m → Bool), ∀ x,
      Fintype.card {y // p y} + (∑ i : Fin m, 2^i.val * ((g x) i).toNat) =
        (∑ i : Fin m, 2^i.val * ((f x) i).toNat) + (if p x then 2^m else 0) := by
  obtain ⟨u, v, h⟩ := predicate_indices p
  let b := SpectralSorting.binaryIndex m
  have hc : Fintype.card (Fin m → Bool) = 2^m := by simp
  let dec := (finCongr hc).trans b.symm
  refine ⟨u.trans dec, v.trans dec, fun x => ?_⟩
  rw [← SpectralSorting.binary_sum, ← SpectralSorting.binary_sum]
  have he (j : Fin (Fintype.card (Fin m → Bool))) :
      Nat.ofBits (dec j) = j.val := by
    exact congrArg Fin.val (b.apply_symm_apply (finCongr hc j))
  simp only [Equiv.trans_apply, he]
  exact (h x).trans (congrArg (fun n => (u x).val + if p x then n else 0) hc)

#print axioms predicate_binary_readouts
end
end GaloisForLFunctions.HTGeometry.SeparablePhases
