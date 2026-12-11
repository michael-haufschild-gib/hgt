import GaloisForLFunctions.HTGeometry.Quantum.GaussianPath.SpectralJets.OrderedCrossings.Configurations

/-! # A two-parameter physical family sweeping the position of an isolated doublet -/

open Finset Matrix
namespace GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
open Doublets
noncomputable section

def bit (p : Bool) : ℝ := if p then 1 else 0

/-- The terminal field makes the total field u. Every wall has energy cost t. -/
def pencil (n : ℕ) (h : Fin (n+1)→ℝ) (t u : ℝ) : PathShell n := WithLp.toLp 2 fun l => match l with
  | .inl (i,a) => if a=2 then -(Fin.snoc (α:=fun _ => ℝ) h (u-∑ j,h j) i)/2 else 0
  | .inr (_,ab) => if ab=(2,2) then -t/2 else 0

/-- Up to the common scalar, every other configuration is an integer line in t
when the fields are integral. The two constant configurations have energies 0,u. -/
def level {n : ℕ} (h : Fin n→ℝ) (t u : ℝ) (S : Finset (Fin n)) (p : Bool) : ℝ :=
  (if p then -(∑ i∈S,h i) else ∑ i∈S,h i)+t*wallCount S+u*bit p

private theorem site_sum {n : ℕ} (h : Fin n→ℝ) (u : ℝ) (S : Finset (Fin n)) (p : Bool) :
    ∑ i, (-(Fin.snoc (α:=fun _ => ℝ) h (u-∑ j,h j) i)/2)*zSetSign {i} (spins S p) =
      (if p then -(∑ i∈S,h i) else ∑ i∈S,h i)+u*bit p-u/2 := by
  have hr (i : Fin n) : (-(h i)/2)*zSetSign {i.castSucc} (spins S p)=
      (if i∈S then (if p then -(h i) else h i) else 0)+(bit p-1/2)*h i := by
    by_cases hi : i∈S <;> cases p <;> simp [spins,zSetSign,hi,bit] <;> ring
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,hr,sum_add_distrib,←mul_sum,univ_inter,sum_ite_mem]
  cases p <;> simp [spins,zSetSign,bit] <;> ring

private theorem wall_sum {n : ℕ} (t : ℝ) (S : Finset (Fin n)) (p : Bool) :
    ∑ e : Fin n, (-t/2)*zSetSign {e.castSucc,e.succ} (spins S p)=t*wallCount S-n*t/2 := by
  have hrepr (e : Fin n) : (-t/2)*zSetSign {e.castSucc,e.succ} (spins S p)=
      (if walls (spins S false) e then t else 0)-t/2 := by
    rw [←same_walls S p]
    have hn : e.castSucc ≠ e.succ := Fin.castSucc_lt_succ.ne
    simp only [zSetSign,prod_insert (notMem_singleton.mpr hn),prod_singleton,walls]
    have hx (a b : Bool) : (-t/2)*((if a then (-1:ℝ) else 1)*(if b then -1 else 1))=
        (if xor a b then t else 0)-t/2 := by cases a <;> cases b <;> simp <;> ring
    exact hx _ _
  simp_rw [hrepr]
  rw [sum_sub_distrib]
  simp only [←sum_filter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,wallCount]
  ring

/-- All the levels of the crossing construction are energies of a single
onsite-Z and nearest-neighbour-ZZ plane in the physical parameter space. -/
theorem diagonal_pencil (n : ℕ) (h : Fin (n+1)→ℝ) (t u : ℝ) :
    pathHamiltonian (pencil n h t u) = Matrix.diagonal (fun x =>
      ((level h t u (mask x) (x (Fin.last (n+1)))-(u+(n+1:ℕ)*t)/2:ℝ):ℂ)) := by
  rw [pathHamiltonian_eq_diagonal _ (by
    rintro (⟨i,a⟩|⟨i,ab⟩) hh
    · change a≠2 at hh
      simp [pencil,hh]
    · change ab≠(2,2) at hh
      simp [pencil,hh])]
  apply congrArg Matrix.diagonal
  funext x
  apply congrArg Complex.ofReal
  have he : spins (mask x) (x (Fin.last (n+1)))=x := (spinEquiv (n+1)).apply_symm_apply x
  have hs (i : Fin (n+2)) : pencil n h t u (.inl (i,2))= -(Fin.snoc (α:=fun _ => ℝ) h (u-∑ j,h j) i)/2 := by simp [pencil]
  have hb (i : Fin (n+1)) : pencil n h t u (.inr (i,2,2))= -t/2 := by simp [pencil]
  simp only [pathDiagEnergy,hs,hb]
  have h₁ := site_sum h u (mask x) (x (Fin.last (n+1)))
  have h₂ := wall_sum t (mask x) (x (Fin.last (n+1)))
  rw [he] at h₁ h₂
  rw [h₁,h₂,level]; ring

#print axioms diagonal_pencil
end
end GaloisForLFunctions.HTGeometry.SpectralJets.OrderedCrossings
