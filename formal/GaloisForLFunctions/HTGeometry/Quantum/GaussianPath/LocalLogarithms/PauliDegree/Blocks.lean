import GaloisForLFunctions.HTGeometry.QubitSnocPauli

/-! # Reading a last-qubit matrix block lowers Pauli degree

A linear functional on the last qubit that vanishes on the identity
removes at least one nonidentity letter from every surviving word.
-/
open Matrix
namespace GaloisForLFunctions.HTGeometry.LocalLogarithms.PauliDegree
noncomputable section

abbrev Config (n : ℕ) := Fin n → Bool
abbrev Mat (n : ℕ) := Matrix (Config n) (Config n) ℂ

/-- The complex span of Pauli words of weight at most d.
Negative degree gives the zero subspace. -/
def degreeSpan (n : ℕ) (d : ℤ) : Submodule ℂ (Mat n) :=
  Submodule.span ℂ {A | ∃ P : Fin n→Option (Fin 3), (pauliWeight P:ℤ) ≤ d ∧ finitePauliMatrix P=A}

theorem degree_nonneg {n d} {A : Mat n} (h : A∈degreeSpan n d) (hn : A≠0) : 0 ≤ d := by
  by_contra! hd
  have hb : degreeSpan n d≤⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨P,hP,_⟩
    omega
  exact hn (hb h)

/-- The block with specified input and output values on the last qubit. -/
def block {n : ℕ} (b c : Bool) : Mat (n+1) →ₗ[ℂ] Mat n where
  toFun A := A.submatrix (fun x => snocConfig n (x,b)) (fun y => snocConfig n (y,c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem block_word {n : ℕ} (b c : Bool) (Q : Fin n→Option (Fin 3)) (p : Option (Fin 3)) :
    block b c (finitePauliMatrix (Fin.snoc Q p))=(boolPauliOption p b c) • finitePauliMatrix Q := by
  ext x y
  change finitePauliMatrix (Fin.snoc Q p) (snocConfig n (x,b)) (snocConfig n (y,c))=_
  rw [finitePauliMatrix_snoc]
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,layerMatrixCoupling,
    Matrix.smul_apply,smul_eq_mul,mul_comm]

private theorem map_degree {n : ℕ} (B : Mat (n+1)→ₗ[ℂ] Mat n) (f : Option (Fin 3)→ℂ)
    (word : ∀ Q p, B (finitePauliMatrix (Fin.snoc Q p))=f p • finitePauliMatrix Q)
    (loss : ℕ) (hl : loss ≤ 1) (h₀ : loss=0 ∨ f none=0)
    {A : Mat (n+1)} {d : ℤ} (h : A∈degreeSpan (n+1) d) : B A∈degreeSpan n (d-loss) := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _) ?_ ?_ h
  · rintro _ ⟨P,hP,rfl⟩
    let Q := Fin.init P
    let p := P (Fin.last n)
    have he : Fin.snoc Q p=P := Fin.snoc_init_self P
    rw [←he,word]
    by_cases hz : f p=0
    · rw [hz,zero_smul]; exact Submodule.zero_mem _
    apply Submodule.smul_mem
    refine Submodule.subset_span ⟨Q,?_,rfl⟩
    rw [←he] at hP
    cases hp : p with
    | none =>
      rw [hp,pauliWeight_snoc_none] at hP
      have hzero : loss=0 := h₀.resolve_right (hp ▸ hz)
      omega
    | some j => rw [hp,pauliWeight_snoc_some] at hP; omega
  · intro X Y _ _ hX hY
    rw [map_add]; exact Submodule.add_mem _ hX hY
  · intro z X _ hX
    rw [map_smul]; exact Submodule.smul_mem _ z hX

theorem block_mem {n d} {A : Mat (n+1)} (h : A∈degreeSpan (n+1) d) (b c : Bool) :
    block b c A∈degreeSpan n d := by
  simpa only [Nat.cast_zero,sub_zero] using map_degree (block b c)
    (fun p => boolPauliOption p b c) (block_word b c) 0 (by omega) (Or.inl rfl) h

theorem off_block_mem {n d} {A : Mat (n+1)} (h : A∈degreeSpan (n+1) d) {b c : Bool} (hne : b≠c) :
    block b c A∈degreeSpan n (d-1) :=
  map_degree (block b c) (fun p => boolPauliOption p b c) (block_word b c) 1 le_rfl
    (Or.inr (by simp [boolPauliOption,hne])) h

theorem diag_diff_mem {n d} {A : Mat (n+1)} (h : A∈degreeSpan (n+1) d) :
    block false false A-block true true A∈degreeSpan n (d-1) := by
  have hw (Q : Fin n→Option (Fin 3)) (p : Option (Fin 3)) :
      ((block false false-block true true) : Mat (n+1)→ₗ[ℂ] Mat n) (finitePauliMatrix (Fin.snoc Q p)) =
        (boolPauliOption p false false-boolPauliOption p true true) • finitePauliMatrix Q := by
    simp only [LinearMap.sub_apply,block_word,sub_smul]
  simpa only [LinearMap.sub_apply,Nat.cast_one] using
    map_degree (block false false-block true true)
      (fun p => boolPauliOption p false false-boolPauliOption p true true) hw 1 le_rfl
      (Or.inr (by simp [boolPauliOption])) h

#print axioms diag_diff_mem
end
end GaloisForLFunctions.HTGeometry.LocalLogarithms.PauliDegree
