import GaloisForLFunctions.HTGeometry.UniformObservations.LocalTests

/-!
# Associativity from one repeated experiment

Compare only (a b c) c b with a b (c c b) when the latter returns a.
If the former can also return a, the entire ternary rule is maximal and
obeys both associative identities. This works on the original source
exactly when each open two-edge path of exclusions lies in a square,
in addition to the parity test. Missing corners explain the obstruction.
-/

namespace GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.LocalTests

variable {E : Type*} {N : Set (Set E)} {T : Rule E}

/-- The only requested reversal of an experiment. -/
def Returns (T : Rule E) : Prop :=
  ∀ a b c, T c c b b → T a b b a → ∃ d, T a b c d ∧ T d c b a

def Associative (T : Rule E) : Prop :=
  ∀ a b c d e f,
    ((∃ x, T a b c x ∧ T x d e f) ↔ ∃ y, T c d e y ∧ T a b y f) ∧
    ((∃ x, T a b c x ∧ T x d e f) ↔ ∃ y, T d c b y ∧ T a y e f)

/-- An intrinsic condition on just the excluded pairs. -/
def Squares (N : Set (Set E)) : Prop :=
  ∀ a b c, Touch N a b → Touch N b c → ¬ Touch N a c →
    ∃ d, d ≠ b ∧ Touch N a d ∧ Touch N d c

def Fills (s : Roles N) : Prop :=
  ∀ ⦃a b c⦄, s.right a b → s.left b c → ∃ d, s.left a d ∧ s.right c d

theorem fills_iff_closed (s : Roles N) : Fills s ↔ Closed s.observed := by
  constructor
  · intro h x y q
    obtain ⟨i,j,⟨a, rfl, ca⟩, ⟨b, rfl, rfl⟩, ⟨c, rc, rfl⟩⟩ :=
      (corner_iff _ _ _ _ _).mp q
    obtain ⟨d,l,r⟩ := h (a := a) (b := b) (c := c)
      (Quotient.exact ca) (Quotient.exact rc.symm)
    exact ⟨d, (Quotient.sound l).symm, (Quotient.sound r).symm⟩
  · intro cl a b c ab bc
    have q : s.observed (s.row a) (s.col c) :=
      cl ((corner_iff _ _ _ _ _).mpr ⟨s.row b, s.col b, ⟨a, rfl, Quotient.sound ab⟩,
        s.observed_at b, ⟨c, (Quotient.sound bc).symm, rfl⟩⟩)
    obtain ⟨d,l,r⟩ := q
    exact ⟨d, Quotient.exact l.symm, Quotient.exact r.symm⟩

theorem fills_iff_squares (s : Roles N) : Fills s ↔ Squares N := by
  constructor
  · intro h a b c ab bc ne
    rcases (s.cover a b).mp ab with l|r <;> rcases (s.cover b c).mp bc with p|q
    · exact (ne ((s.cover _ _).mpr (.inl (s.left.iseqv.trans l p)))).elim
    · obtain ⟨d,u,v⟩ := h (s.right.iseqv.symm q) (s.left.iseqv.symm l)
      refine ⟨d, ?_, (s.cover _ _).mpr (.inr v), (s.cover _ _).mpr (.inl (s.left.iseqv.symm u))⟩
      rintro rfl
      exact ne ((s.separate l v).symm ▸ bc)
    · obtain ⟨d,u,v⟩ := h r p
      refine ⟨d, ?_, (s.cover _ _).mpr (.inl u), (s.cover _ _).mpr (.inr (s.right.iseqv.symm v))⟩
      rintro rfl
      exact ne ((s.separate u r).symm ▸ bc)
    · exact (ne ((s.cover _ _).mpr (.inr (s.right.iseqv.trans r q)))).elim
  · intro h a b c ab bc
    by_cases eq : Touch N a c
    · rcases (s.cover a c).mp eq with l|r
      · exact ⟨c,l,s.right.iseqv.refl _⟩
      · exact ⟨a,s.left.iseqv.refl _,s.right.iseqv.symm r⟩
    obtain ⟨d,ne,ad,dc⟩ := h a b c ((s.cover _ _).mpr (.inr ab))
      ((s.cover _ _).mpr (.inl bc)) eq
    rcases (s.cover _ _).mp ad with l|r <;> rcases (s.cover _ _).mp dc with p|q
    · exact (eq ((s.cover _ _).mpr (.inl (s.left.iseqv.trans l p)))).elim
    · exact ⟨d,l,s.right.iseqv.symm q⟩
    · exact (ne (s.separate (s.left.iseqv.trans p (s.left.iseqv.symm bc))
        (s.right.iseqv.trans (s.right.iseqv.symm r) ab))).elim
    · exact (eq ((s.cover _ _).mpr (.inr (s.right.iseqv.trans r q)))).elim

theorem Associative.returns (h : Associative T) : Returns T :=
  fun a b c p q => (h a b c c b a).1.mpr ⟨b, p, q⟩

/-- A return forces an output on every matching pair of tests. Its value
is already unique by preservation of the probes. -/
theorem Admissible.complete (h : Admissible N T) (r : Returns T) :
    T = table h.roles ∧ Fills h.roles := by
  have fill (a b c) (ab : h.roles.right a b) (bc : h.roles.left b c) :
      ∃ d, T a b c d := by
    obtain ⟨d,p,_⟩ := r a b c (h.roles.left.iseqv.symm bc) (h.roles.right.iseqv.symm ab)
    exact ⟨d,p⟩
  constructor
  · refine le_antisymm h.contained ?_
    rintro a b c f ⟨ab,bc,af,cf⟩
    obtain ⟨d,p⟩ := fill a b c ab bc
    have eq := (table_admissible h.roles).single (h.contained a b c d p) ⟨ab,bc,af,cf⟩
    exact eq ▸ p
  · intro a b c ab bc
    obtain ⟨d,p⟩ := fill a b c ab bc
    exact ⟨d,(h.contained _ _ _ _ p).2.2⟩

private def chain (s : Roles N) (a b c d e f : E) : Prop :=
  s.right a b ∧ s.left b c ∧ s.right c d ∧ s.left d e ∧ s.left a f ∧ s.right e f

/-- Each bracketing tests exactly the same six contacts. -/
theorem Fills.associative {s : Roles N} (h : Fills s) : Associative (table s) := by
  intro a b c d e f
  have l : (∃ x, table s a b c x ∧ table s x d e f) ↔ chain s a b c d e f := by
    constructor
    · rintro ⟨x,⟨ab,bc,ax,cx⟩,xd,de,xf,ef⟩
      exact ⟨ab,bc,s.right.iseqv.trans cx xd,de,s.left.iseqv.trans ax xf,ef⟩
    · rintro ⟨ab,bc,cd,de,af,ef⟩
      obtain ⟨x,ax,cx⟩ := h ab bc
      exact ⟨x,⟨ab,bc,ax,cx⟩,s.right.iseqv.trans (s.right.iseqv.symm cx) cd,
        de,s.left.iseqv.trans (s.left.iseqv.symm ax) af,ef⟩
  rw [l]
  constructor
  · constructor
    · rintro ⟨ab,bc,cd,de,af,ef⟩
      obtain ⟨y,cy,ey⟩ := h cd de
      exact ⟨y,⟨cd,de,cy,ey⟩,ab,s.left.iseqv.trans bc cy,af,
        s.right.iseqv.trans (s.right.iseqv.symm ey) ef⟩
    · rintro ⟨y,⟨cd,de,cy,ey⟩,ab,by',af,yf⟩
      exact ⟨ab,s.left.iseqv.trans by' (s.left.iseqv.symm cy),cd,de,af,
        s.right.iseqv.trans ey yf⟩
  · constructor
    · rintro ⟨ab,bc,cd,de,af,ef⟩
      obtain ⟨y,dy,by'⟩ := h (s.right.iseqv.symm cd) (s.left.iseqv.symm bc)
      exact ⟨y,⟨s.right.iseqv.symm cd,s.left.iseqv.symm bc,dy,by'⟩,
        s.right.iseqv.trans ab by',s.left.iseqv.trans (s.left.iseqv.symm dy) de,af,ef⟩
    · rintro ⟨y,⟨dc,cb,dy,by'⟩,ay,ye,af,ef⟩
      exact ⟨s.right.iseqv.trans ay (s.right.iseqv.symm by'),s.left.iseqv.symm cb,
        s.right.iseqv.symm dc,s.left.iseqv.trans dy ye,af,ef⟩

theorem return_iff (h : Admissible N T) : Returns T ↔ Associative T := by
  refine ⟨fun r => ?_, Associative.returns⟩
  have q := h.complete r
  exact q.1.symm ▸ q.2.associative

theorem maximal_iff_squares (h : Maximal N T) : Associative T ↔ Squares N := by
  refine ⟨fun a => (fills_iff_squares h.1.roles).mp (h.1.complete a.returns).2, fun p => ?_⟩
  rw [h.eq]
  exact ((fills_iff_squares _).mpr p).associative

/-- Both criteria on the right can be checked before choosing either role. -/
theorem associative_exists_iff (N : Set (Set E)) :
    (∃ T, Admissible N T ∧ Associative T) ↔ Consistent N ∧ Squares N := by
  constructor
  · rintro ⟨T,h,a⟩
    exact ⟨(roles_iff N).mp ⟨h.roles⟩,(fills_iff_squares _).mp (h.complete a.returns).2⟩
  · rintro ⟨c,p⟩
    obtain ⟨T,h⟩ := (exists_iff _).mpr c
    exact ⟨T,h.1,(maximal_iff_squares h).mpr p⟩

#print axioms fills_iff_closed
#print axioms fills_iff_squares
#print axioms Admissible.complete
#print axioms return_iff
#print axioms maximal_iff_squares
#print axioms associative_exists_iff

end GaloisForLFunctions.HTGeometry.UniformObservations.Exclusion.LocalTests
