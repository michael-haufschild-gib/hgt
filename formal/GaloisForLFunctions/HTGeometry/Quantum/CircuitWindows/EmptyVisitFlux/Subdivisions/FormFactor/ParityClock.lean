import GaloisForLFunctions.HTGeometry.Quantum.CircuitWindows.EmptyVisitFlux.PhysicalClock

/-! # Even and odd progressions of a physical clock -/
open scoped Classical
namespace GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
noncomputable section

/-- Splitting off the parity of a clock index gives exact truncated
physical sums even when the horizon falls inside a tick. -/
theorem tick_odd_even_sum (w : ℕ→ℝ) (a τ T : ℝ) (hτ : 0<τ) :
    (∑ k∈tickIndices a τ T, w k)=
      ∑ b : Fin 2, ∑ k∈tickIndices (a+(b:ℕ)*τ) (2*τ) T, w (2*k+b) := by
  classical
  let F (b : Fin 2) := tickIndices (a+(b:ℕ)*τ) (2*τ) T
  let σ (k : ℕ) : (b : Fin 2) × ℕ := ⟨⟨k%2,Nat.mod_lt _ (by decide)⟩,k/2⟩
  let f (p : (b : Fin 2) × ℕ) := 2*p.2+p.1.val
  have hF (k : ℕ) (b : Fin 2) : k∈F b ↔ 2*k+b.val∈tickIndices a τ T := by
    rw [mem_tickIndices hτ,show F b=tickIndices (a+(b:ℕ)*τ) (2*τ) T from rfl,
      mem_tickIndices (mul_pos (by norm_num) hτ)]
    push_cast
    ring_nf
  have hinv (k : ℕ) : f (σ k)=k := Nat.div_add_mod k 2
  have hinv' (p : (b : Fin 2) × ℕ) : σ (f p)=p := by
    obtain ⟨b,k⟩ := p
    apply Sigma.ext
    · apply Fin.ext
      dsimp only [σ,f]
      omega
    · apply heq_of_eq
      dsimp only [σ,f]
      omega
  change _=∑ b : Fin 2, ∑ k∈F b, w (f ⟨b,k⟩)
  rw [Finset.sum_sigma']
  apply Finset.sum_bij' (fun k _ => σ k) (fun p _ => f p)
  · intro k hk
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _,(hF _ _).mpr ?_⟩
    change f (σ k)∈tickIndices a τ T
    rwa [hinv k]
  · intro p hp
    exact (hF _ _).mp (Finset.mem_sigma.mp hp).2
  · exact fun k _ => hinv k
  · exact fun p _ => hinv' p
  · exact fun k _ => (congrArg w (hinv k)).symm

#print axioms tick_odd_even_sum
end
end GaloisForLFunctions.HTGeometry.EmptyVisitFlux.Subdivisions.FormFactor
