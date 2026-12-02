import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.FirstAscent.FrozenSpectators.Compressions

/-! # Exact trace separation of opposite frozen spin configurations -/

open Finset Matrix
namespace GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
open SpanningDensity ReturnSpacing.PhysicalComponents
noncomputable section
variable {n : ℕ}
private abbrev Bits (K : ℕ) := Fin K → Bool

private def flip (J : Type*) : (J→Bool) ≃ (J→Bool) where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem fill_flip {K : ℕ} (S : Finset (Fin K)) (b : Bits K) (x : S→Bool) :
    fill S (flip _ b) (flip _ x)=flip _ (fill S b x) := by
  funext i
  by_cases hi : i∈S <;> simp [fill,flip,hi]

private theorem compressed_trace (u : PathShell n) (S : Finset (Fin (n+2))) (b : Bits (n+2)) :
    (compressed S b (pathHamiltonian u)).trace.re=∑ x, pathDiagEnergy u (fill S b x) := by
  simp only [Matrix.trace,Matrix.diag,compressed,Matrix.submatrix_apply,pathHamiltonian_diagonal_entry,
    Complex.re_sum,Complex.ofReal_re]

/-- Simultaneous reversal of all frozen spins changes the mean energy
by twice their longitudinal field mass. All diagonal bonds cancel,
even when the selected spins share a bond. -/
theorem opposite_trace_width (u : PathShell n) (S : Finset (Fin (n+2))) :
    ∃ b : Bits (n+2),
      (compressed S b (pathHamiltonian u)).trace.re-
        (compressed S (fun i => !(b i)) (pathHamiltonian u)).trace.re=
        Fintype.card (S→Bool)*(2*∑ i∈Sᶜ, |u (.inl (i,2))|) := by
  classical
  let b (i : Fin (n+2)) := decide (u (.inl (i,2))<0)
  let E (c : Bits (n+2)) (x : S→Bool) := pathDiagEnergy u (fill S c x)
  let d (x : S→Bool) := E b x-E (flip _ b) (flip _ x)
  let h (i : Fin (n+2)) := u (.inl (i,2))
  have hd (x) : d x=2*∑ i, h i*spin (fill S b x i) := by
    change pathDiagEnergy u (fill S b x)-pathDiagEnergy u (fill S (flip _ b) (flip _ x))=_
    rw [fill_flip]
    exact opposite_energy u (fill S b x)
  have hp (x : S→Bool) : d x+d (flip _ x)=4*∑ i∈Sᶜ, |h i| := by
    rw [hd,hd,←mul_add,←sum_add_distrib]
    have he : (∑ i, (h i*spin (fill S b x i)+h i*spin (fill S b (flip _ x) i)))=
        ∑ i∈Sᶜ, 2*|h i| := by
      rw [show Sᶜ=univ.filter (fun i => i∉S) by ext; simp,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i∈S
      · cases hh : x ⟨i,hi⟩ <;> simp [fill,hi,flip,hh,spin]
      · by_cases hn : h i<0
        · simp [fill,hi,b,←show h i=u (.inl (i,2)) from rfl,hn,spin,abs_of_neg hn,two_mul]
        · simp [fill,hi,b,←show h i=u (.inl (i,2)) from rfl,hn,spin,abs_of_nonneg (le_of_not_gt hn),two_mul]
    rw [he,←mul_sum]
    ring
  have H := Finset.sum_congr (s₁:=univ) rfl (fun x _ => hp x)
  rw [sum_add_distrib,(flip S).sum_comp d,sum_const,nsmul_eq_mul,card_univ] at H
  have hs : (∑ x, d x)=(∑ x, E b x)-(∑ x, E (flip _ b) x) := by
    simp only [d,sum_sub_distrib,(flip S).sum_comp]
  refine ⟨b,?_⟩
  rw [compressed_trace,compressed_trace]
  change (∑ x, E b x)-(∑ x, E (flip _ b) x)=_
  rw [←hs]
  change (∑ x, d x)=(Fintype.card (S→Bool):ℝ)*(2*∑ i∈Sᶜ, |h i|)
  linarith only [H]

#print axioms opposite_trace_width
end
end GaloisForLFunctions.HTGeometry.FirstAscent.FrozenSpectators.PassiveWires
