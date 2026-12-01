import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.Startup.RepeatedGates.PhysicalBlocks.CollectiveSignals.FixedWidth.QuadraticPrecision.OrderedSignals.ResolvedAngles

/-! # Bounding an ordered family with arbitrary local phase directions -/

open Real Set
open scoped Matrix.Norms.L2Operator
namespace GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
open Temporal
noncomputable section
variable {N : ℕ} {J : Type*}

private theorem split_length (L : List J) (p : J → Bool) :
    (L.filter p).length+(L.filter (fun j => !(p j))).length=L.length := by
  induction L with
  | nil => rfl
  | cons j L ih => cases h : p j <;> simp [List.filter,h] <;> omega

/-- At fixed error, disjoint ordered transfers with arbitrary signed
angles cost at most two half-turns in the lower angle budget. -/
theorem unsigned_ordered_angles (U : unitary (Register N)) (C : TwoQubitCircuit N) (z : ℂ) (hz : ‖z‖=1)
    (hfit : ‖U.val-z • C.eval.val‖≤1/4) (L : List J) (w : J → WireTest N) (a : J → LocalReading N)
    (hd : L.Pairwise fun i j => Disjoint (a i).sites (a j).sites)
    (hflip : ∀ i∈L, (a i).inFlip=(w i).flip)
    (hm : ∀ i∈L, (w i).output∉inputs (circuitWord C) (w i).input)
    (hp : L.Pairwise fun i j => (w j).output∉inputs (circuitWord C) (w i).input ∧ (w i).input≠(w j).input)
    {t : ℝ} (ht : t∈Ioc (0:ℝ) (1/1024)) (θ : J → ℝ)
    (hangle : ∀ i∈L, t^2/20≤|θ i| ∧ |θ i|≤2*t ∧ (a i).root=rootPhase (θ i))
    (herr : ∀ i∈L, ‖star U.val*(w i).probe.val*U.val-(a i).outProbe.val‖≤t^2/128) :
    (L.length:ℝ)*t^2<40*π := by
  classical
  let pos (j : J) := decide (0≤θ j)
  have bound (q : J → Bool) (v : ℝ) (hv : v=1 ∨ v= -1)
      (hs : ∀ j, q j=true → v*|θ j|=θ j) : ((L.filter q).length:ℝ)*t^2<20*π := by
    have sub := List.filter_sublist (p:=q) (l:=L)
    apply resolved_ordered_angles U C z hz hfit (L.filter q) w a (hd.sublist sub)
      (fun i hi => hflip i (sub.subset hi)) (fun i hi => hm i (sub.subset hi)) (hp.sublist sub)
      ht (fun i => |θ i|) v hv _ (fun i hi => herr i (sub.subset hi))
    intro i hi
    have ha := hangle i (sub.subset hi)
    exact ⟨ha.1,ha.2.1,by rw [hs i (List.mem_filter.mp hi).2]; exact ha.2.2⟩
  have h₁ := bound pos 1 (Or.inl rfl) (fun j h => by rw [one_mul,abs_of_nonneg (of_decide_eq_true h)])
  have h₂ := bound (fun j => !(pos j)) (-1) (Or.inr rfl) (fun j h => by
    have hn : ¬0≤θ j := by simpa [pos] using h
    rw [neg_one_mul,abs_of_neg (lt_of_not_ge hn),neg_neg])
  have he := congrArg (fun k : ℕ => (k:ℝ)) (split_length L pos)
  push_cast only [Nat.cast_add] at he
  linarith only [h₁,h₂,congrArg (· * t^2) he]

#print axioms unsigned_ordered_angles
end
end GaloisForLFunctions.HTGeometry.RepeatedGates.OrderedSignals
