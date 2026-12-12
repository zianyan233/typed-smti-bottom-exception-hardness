import Capacities
import Tallies

/-! Each equation is represented by two signed comparison channels. -/
noncomputable section
open scoped Classical
namespace Bottom

structure System (I E P : Type) (M : ℕ) where
  special : P
  owner : E → Bool → I
  label : E → Bool → P → Fin M

variable {I E P : Type} {M : ℕ}
namespace System
variable (s : System I E P M)
def market : Layout I (E × Bool) P where
  special := s.special
  owner c := s.owner c.1
  count c r p :=
    if c.2 = r then M + (s.label c.1 r p).val
    else 2*M - (s.label c.1 r p).val

def holds (a : I → P) : Prop :=
  ∀ e, s.label e false (a (s.owner e false)) = s.label e true (a (s.owner e true))

theorem weight_bounds (c : E × Bool) (r : Bool) (p : P) :
    M ≤ s.market.count c r p ∧ s.market.count c r p ≤ 2*M := by
  have h := (s.label c.1 r p).isLt
  simp only [market]
  split <;> omega

theorem holds_of_both (a : I → P) (h : ∀ c, 3*M ≤ s.market.receives a c) :
    s.holds a := by
  intro e
  have h₁ := h (e,false)
  have h₂ := h (e,true)
  simp [Layout.receives,market] at h₁ h₂
  apply Fin.ext
  omega

theorem tight (a : I → P) (h : s.holds a) (c : E × Bool) :
    s.market.receives a c = 3*M := by
  rcases c with ⟨e,b⟩
  cases b <;> simp [Layout.receives,market,h e] <;> omega

variable [Fintype P]
def quota (l : s.market.Low) : Prop :=
  ∀ c, Fintype.card {t : s.market.Test c // l c t = true} = 3*M

theorem test_bounds (many : 2 ≤ Fintype.card P) (c : E × Bool) :
    4*M ≤ Fintype.card (s.market.Test c) ∧
      Fintype.card (s.market.Test c) ≤ 2 * Fintype.card P * (2*M) := by
  obtain ⟨h,h'⟩ := s.market.card_test_bounds c (s.weight_bounds c)
  exact ⟨le_trans (Nat.mul_le_mul_right M (by omega : 4 ≤ 2 * Fintype.card P)) h,h'⟩

theorem quotas_exist (many : 2 ≤ Fintype.card P) :
    ∃ l, s.quota l := by
  apply s.market.choose_lows
  intro c
  have h := (s.test_bounds many c).1
  omega

theorem comparison_iff (l : s.market.Low) (hl : s.quota l) :
    s.market.HasPerfect l ↔ ∃ a, s.holds a := by
  constructor
  · intro hf
    obtain ⟨a,ha⟩ := s.market.capacity_necessary l hf
    refine ⟨a,s.holds_of_both a (fun c => ?_)⟩
    rw [← hl c,← s.market.count_eligible]
    exact ha c
  · rintro ⟨a,ha⟩
    apply s.market.capacity_sufficient l a
    intro c
    rw [hl c,← s.tight a ha c]
    exact (s.market.count_eligible a c).symm
end System
end Bottom
