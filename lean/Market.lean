import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Ring

/-!
A perfect matching is a bijection from a copy of Person (men) to a second
copy (women). Rank zero denotes an unacceptable partner, and larger ranks
are better. The two type alphabets exclude all option names.
-/
noncomputable section
open scoped Classical
namespace Bottom

structure Layout (I C P : Type) where
  special : P
  owner : C → Bool → I
  count : C → Bool → P → ℕ

variable {I C P : Type}
namespace Layout

variable (g : Layout I C P)
abbrev Test (c : C) := (z : Bool × P) × Fin (g.count c z.1 z.2)
abbrev Person := (I × P) ⊕ ((c : C) × g.Test c)
abbrev Low := (c : C) → g.Test c → Bool

abbrev MT (I C : Type) := I ⊕ (C × Bool)
abbrev WT (I C : Type) := (I × Bool) ⊕ (C × Bool)

def man (l : g.Low) : g.Person → MT I C
  | .inl (i,_) => .inl i
  | .inr ⟨c,t⟩ => .inr (c,l c t)

def woman : g.Person → WT I C
  | .inl (i,q) => .inl (i, decide (q = g.special))
  | .inr ⟨c,t⟩ => .inr (c,t.1.1)

def named : g.Person → Option g.Person
  | .inl _ => none
  | .inr ⟨c,t⟩ => some (.inl (g.owner c t.1.1,t.1.2))

def mBase : MT I C → WT I C → ℕ
  | .inl i, .inl (j,b) => if i = j then if b then 1 else 3 else 0
  | .inl i, .inr (c,s) => if i = g.owner c s then 2 else 0
  | .inr _, .inl _ => 0
  | .inr (c,_), .inr (d,_) => if c = d then 1 else 0

def wBase : MT I C → WT I C → ℕ
  | .inl i, .inl (j,_) => if i = j then 2 else 0
  | .inl i, .inr (c,s) => if i = g.owner c s then 3 else 0
  | .inr _, .inl _ => 0
  | .inr (c,b), .inr (d,_) => if c = d then if b then 2 else 4 else 0

variable (l : g.Low)
def mr (x y : g.Person) := g.mBase (g.man l x) (g.woman y)
def wr (x y : g.Person) :=
  if g.named y = some x then 1 else g.wBase (g.man l x) (g.woman y)

/-- Every exception demotes a previously acceptable man from rank 3. -/
theorem previous (x y : g.Person) (h : g.named y = some x) :
    g.wBase (g.man l x) (g.woman y) = 3 := by
  rcases y with ⟨i,q⟩ | ⟨c,t⟩
  · contradiction
  · simp only [named,Option.some.injEq] at h
    subst x
    simp [wBase,man,woman]

theorem reciprocalBase (x : MT I C) (y : WT I C) :
    0 < g.mBase x y ↔ 0 < g.wBase x y := by
  rcases x with i | ⟨c,b⟩ <;> rcases y with ⟨j,d⟩ | ⟨e,s⟩ <;>
    simp [mBase,wBase] <;> split_ifs <;> simp

theorem reciprocal (x y : g.Person) :
    0 < g.mr l x y ↔ 0 < g.wr l x y := by
  rw [mr,reciprocalBase,wr]
  by_cases h : g.named y = some x
  · simp [h,g.previous l x y h]
  · simp [h]

theorem strict_last (x y z : g.Person) (h : g.named y = some x)
    (hz : x ≠ z) (hacc : 0 < g.wr l z y) :
    g.wr l x y = 1 ∧ g.wr l x y < g.wr l z y := by
  have hne : g.named y ≠ some z := by simpa [h] using hz
  simp only [wr, if_pos h, if_neg hne] at hacc ⊢
  refine ⟨trivial,?_⟩
  generalize g.man l z = a, g.woman y = b at hacc ⊢
  rcases a with i | ⟨c,r⟩ <;> rcases b with ⟨j,d⟩ | ⟨e,s⟩ <;>
    simp only [wBase] at hacc ⊢ <;> (try split_ifs at hacc ⊢) <;> omega

/-- The second variable is the man currently holding the proposed woman.
Since f is onto, this checks every possible man-woman pair. -/
def Stable (f : g.Person ≃ g.Person) : Prop :=
  (∀ x, 0 < g.mr l x (f x) ∧ 0 < g.wr l x (f x)) ∧
  ∀ x z, g.mr l x (f x) < g.mr l x (f z) →
    g.wr l x (f z) ≤ g.wr l z (f z)

def HasPerfect : Prop := ∃ f, g.Stable l f

theorem all_pairs (f : g.Person ≃ g.Person) :
    g.Stable l f ↔
    (∀ x, 0 < g.mr l x (f x) ∧ 0 < g.wr l x (f x)) ∧
    ¬∃ x y, g.mr l x (f x) < g.mr l x y ∧ g.wr l (f.symm y) y < g.wr l x y := by
  constructor
  · rintro ⟨h,b⟩
    refine ⟨h,?_⟩
    rintro ⟨x,y,hx,hy⟩
    have k := b x (f.symm y)
    rw [f.apply_symm_apply] at k
    exact (not_lt_of_ge (k hx)) hy
  · rintro ⟨h,b⟩
    refine ⟨h,fun x z hx => le_of_not_gt fun hz => ?_⟩
    apply b
    exact ⟨x,f z,hx,by simpa using hz⟩
end Layout
end Bottom
