import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Neighbourhood
import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.LocalEnergies

/-! # Frozen configurations shift the compressed generator by a scalar -/

open Matrix Finset
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
noncomputable section
variable {K n : ℕ}
private abbrev Bits (K : ℕ) := Fin K→Bool

/-- Embed the active register into the sheet with exterior configuration b. -/
def fill (S : Finset (Fin K)) (b : Bits K) (p : S→Bool) : Bits K :=
  fun i => if hi : i∈S then p ⟨i,hi⟩ else b i

def compressed (S : Finset (Fin K)) (b : Bits K) (H : Matrix (Bits K) (Bits K) ℂ) :
    Matrix (S→Bool) (S→Bool) ℂ := H.submatrix (fill S b) (fill S b)

private theorem enlarged_eq {S R : Finset (Fin K)} (hSR : S⊆R) {U : Matrix (Bits K) (Bits K) ℂ}
    (hU : IsSiteSupported R U) {b x : Bits K} (hbx : ∀ i∈R, b i=x i) :
    compressed S b U=compressed S x U := by
  have h₁ (p : S→Bool) (i : Fin K) (hi : i∈R) : fill S b p i=fill S x p i := by
    by_cases hs : i∈S <;> simp [fill,hs,hbx i hi]
  have h₂ (z : Bits K) (p q : S→Bool) (i : Fin K) (hi : i∉R) : fill S z p i=fill S z q i := by
    have hs : i∉S := fun h => hi (hSR h)
    simp only [fill,dif_neg hs]
  ext p q
  exact hU.2 _ _ _ _ (h₁ p) (h₁ q) (h₂ b p q) (h₂ x p q)

private theorem exterior_scalar (S : Finset (Fin K)) (b : Bits K) {V : Matrix (Bits K) (Bits K) ℂ}
    (hV : IsSiteSupported Sᶜ V) : compressed S b V=(V b b) • 1 := by
  ext p q
  by_cases he : p=q
  · subst q
    rw [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    have hh (i : Fin K) (hi : i∈Sᶜ) : fill S b p i=b i := by simp [fill,mem_compl.mp hi]
    exact hV.2 _ _ _ _ hh hh (fun _ _ => rfl) (fun _ _ => rfl)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    rw [Matrix.smul_apply,Matrix.one_apply_ne he,smul_zero]
    apply hV.1
    exact ⟨i.val,by simp,by simpa [fill,i.property] using hi⟩

/-- On a single fibre, all the compressed generators have precisely
the same active dynamics up to their classical diagonal energy shifts.
These shifts sample the full free longitudinal interval to mesh 42‖u‖. -/
theorem common_compressed_generator (u : PathShell n) (S : Finset (Fin (n+2))) :
    ∃ R : Finset (Fin (n+2)), S⊆R ∧ R.card≤43*S.card ∧ ∃ x : Bits (n+2),
      ∀ r∈Set.Icc 0 (2*∑ i∈Rᶜ, |u (.inl (i,2))|), ∃ b : Bits (n+2),
        let d := pathDiagEnergy u b-pathDiagEnergy u x
        |d-r|≤42*‖u‖ ∧ compressed S b (pathHamiltonian u)=
          compressed S x (pathHamiltonian u)+(d:ℂ) • 1 := by
  obtain ⟨R,hSR,hR,U,V,hU,hV,hH⟩ := split_at_support u S
  obtain ⟨x,hx⟩ := fibre_energy_mesh u R
  refine ⟨R,hSR,hR,x,fun r hr => ?_⟩
  obtain ⟨b,hbx,hprec⟩ := hx r hr
  refine ⟨b,?_⟩
  intro d
  have he : (d:ℂ)=V b b-V x x := by
    rw [show (d:ℂ)=(pathDiagEnergy u b:ℂ)-(pathDiagEnergy u x:ℂ) from Complex.ofReal_sub ..,
      ←pathHamiltonian_diagonal_entry,←pathHamiltonian_diagonal_entry,hH,Matrix.add_apply,Matrix.add_apply,
      hU.2 b b x x hbx hbx (fun _ _ => rfl) (fun _ _ => rfl),add_sub_add_left_eq_sub]
  constructor
  · simpa only [d,sub_sub] using hprec
  · rw [hH]
    change (compressed S b U+compressed S b V)=compressed S x U+compressed S x V+(d:ℂ) • 1
    rw [enlarged_eq hSR hU hbx,exterior_scalar S b hV,exterior_scalar S x hV,he,sub_smul]
    abel

#print axioms common_compressed_generator
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators
