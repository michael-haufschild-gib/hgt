import GaloisForLFunctions.HTGeometry.UniformObservations.UnitGram
import GaloisForLFunctions.HTGeometry.UniformObservations.Crossing

/-!
# Five unit probes witness a geometric obstruction

An exchange square gives a null vector for the overlap matrix.
A fifth point touching exactly one end makes the quadratic form
negative, with the same integral coefficients in every case.
This witnesses failure at any chosen origin. Only the scalar kernel
on five samples at a time is required, including repeated samples.
-/

open Finset Complex Matrix
open scoped Classical ComplexConjugate
noncomputable section

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar

open GaloisForLFunctions.HTGeometry
open Activation

section Positivity

variable {V : Type*} {K : V → V → ℂ}

def Five (K : V → V → ℂ) : Prop :=
  ∀ w : Fin 5 → V, IsPSDKernel (fun i j => K (w i) (w j))

theorem five_of_positive (h : IsPSDKernel K) : Five K := fun w => h.comp w

theorem Five.real (h : Five K) (z : V) : conj (K z z) = K z z :=
  (h (fun _ => z)).conj_symm 0 0

theorem Five.energy (h : Five K) (c : Fin 5 → ℂ) (w : Fin 5 → V) :
    0 ≤ (kernelEnergy K c w).re :=
  (isPSDKernel_iff_forall_energy_nonneg (h w).conj_symm).mp (h w) 5 c id

end Positivity

variable {E : Type*} {N : Set (Set E)} {o x y a b : E}

theorem gram_symm (N : Set (Set E)) (x y : E) : gram N y x = gram N x y := by
  rw [gram,gram,distance,distance,eq_comm (a := y),touch_symm N y x]

theorem gram_self (N : Set (Set E)) (x : E) : gram N x x = 2 := by
  rw [gram,distance_zero.mpr rfl]
  norm_num

theorem gram_far (u : ¬ Touch N x y) : gram N x y = 0 := by
  rw [gram,distance_two.mpr u]
  norm_num

theorem gram_near (n : x ≠ y) (t : Touch N x y) : gram N x y = 1 := by
  rw [gram,distance_one.mpr ⟨n,t⟩]
  norm_num

def witness : Fin 5 → ℂ := ![-2,-2,2,2,1]

/-- A square with a single extra edge to its first vertex. -/
theorem negative (q : Opposite N x y a b) (d : ¬ Touch N a b) (t : Crossing N o x y) :
    kernelEnergy (gram N) witness ![x,y,a,b,o] = -2 := by
  obtain ⟨r,s,u,v⟩ := (crossing_iff q).mp t
  have xa := gram_near (show x ≠ a from fun e => q.1 (e.symm ▸ q.left.2)) q.left.1
  have xb := gram_near (show x ≠ b from fun e => q.1 (e.symm ▸ q.right.2)) q.right.1
  have ya := gram_near (show y ≠ a from fun e => q.1 (e.symm ▸ q.left.1)) q.left.2.flip
  have yb := gram_near (show y ≠ b from fun e => q.1 (e.symm ▸ q.right.1)) q.right.2.flip
  have ox := gram_near (distance_one.mp r).1 t.1
  have oy := gram_far (distance_two.mp s)
  have oa := gram_far (distance_two.mp u)
  have ob := gram_far (distance_two.mp v)
  have entries (l m n p q : E) :
      ![l,m,n,p,q] 0 = l ∧ ![l,m,n,p,q] 1 = m ∧ ![l,m,n,p,q] 2 = n ∧
      ![l,m,n,p,q] 3 = p ∧ ![l,m,n,p,q] 4 = q := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨v0,v1,v2,v3,v4⟩ := entries x y a b o
  have c0 : witness 0 = -2 := rfl
  have c1 : witness 1 = -2 := rfl
  have c2 : witness 2 = 2 := rfl
  have c3 : witness 3 = 2 := rfl
  have c4 : witness 4 = 1 := rfl
  simp only [kernelEnergy,Fin.sum_univ_five,c0,c1,c2,c3,c4,v0,v1,v2,v3,v4]
  rw [gram_symm N x y,gram_symm N x a,gram_symm N x b,gram_symm N y a,gram_symm N y b,
    gram_symm N a b,gram_symm N o x,gram_symm N o y,gram_symm N o a,gram_symm N o b]
  simp only [gram_self,gram_far q.1,gram_far d,xa,xb,ya,yb,ox,oy,oa,ob,
    map_neg,conj_ofNat,map_one,mul_zero,mul_one,one_mul,add_zero,zero_add]
  norm_num

theorem obstruction (p : Pairs N) (h : Claw N o x a b) :
    ∃ y u v, kernelEnergy (gram N) witness ![x,y,u,v,o] = -2 := by
  obtain ⟨y,q⟩ := p.second h.2.2.2.1 h.2.1.flip h.2.2.1
  have t := (crossing_iff_claw q h.2.2.2.1).mpr h
  obtain ⟨u,v,r⟩ := p.partner t.misses
  exact ⟨y,u,v,negative (p.reciprocal t.misses r) r.1 t⟩

theorem from_five_units (p : Pairs N) (h : Five (gram N)) : ∃ m, Binary.Responds N m := by
  apply (Binary.exists_iff _).mpr
  refine ⟨p.connected,?_,p.noDiamond,p.squares⟩
  intro o x a b l r s
  by_contra n
  obtain ⟨y,u,v,eq⟩ := obstruction p (show Claw N o x a b from
    ⟨l,r,s,fun f => n (.inr (.inl f)),fun f => n (.inl f),fun f => n (.inr (.inr f))⟩)
  have k := h.energy witness ![x,y,u,v,o]
  rw [eq] at k
  norm_num at k

variable [Fintype E]

theorem from_five (h : Five (kernel (returned N))) : ∃ m, Binary.Responds N m := by
  have p := (Reality.reality_iff N).mp (real_of_diagonal h.real)
  apply from_five_units p
  intro w
  have f := h (fun i => unitAt (w i))
  simp only [gram_eq p] at f
  exact f

#print axioms negative
#print axioms obstruction
#print axioms from_five_units
#print axioms from_five

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.Polar
