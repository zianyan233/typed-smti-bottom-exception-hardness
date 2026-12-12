import Market
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
open scoped Classical
namespace Bottom.Layout
variable {I C P : Type} (g : Layout I C P) 

def receives (a : I → P) (c : C) :=
  g.count c true (a (g.owner c true)) + g.count c false (a (g.owner c false))

def select_equiv (a : I → P) (c : C) :
    {t : g.Test c // t.1.2 = a (g.owner c t.1.1)} ≃
      ((b : Bool) × Fin (g.count c b (a (g.owner c b)))) where
  toFun := fun t => ⟨t.val.1.1,Fin.cast (congrArg (g.count c t.val.1.1) t.property) t.val.2⟩
  invFun := fun t => ⟨⟨(t.1,a (g.owner c t.1)),t.2⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨⟨b,p⟩,z⟩,h⟩
    change p = a (g.owner c b) at h
    subst p
    rfl
  right_inv := by
    rintro ⟨b,z⟩
    rfl

theorem count_eligible [Fintype P] (a : I → P) (c : C) :
    Fintype.card {t : g.Test c // t.1.2 = a (g.owner c t.1.1)} =
    g.receives a c := by
  rw [Fintype.card_congr (g.select_equiv a c),Fintype.card_sigma,Fintype.sum_bool]
  simp [receives]

theorem card_test_bounds [Fintype P] (c : C) {A B : ℕ}
    (h : ∀ b p, A ≤ g.count c b p ∧ g.count c b p ≤ B) :
    (2 * Fintype.card P) * A ≤ Fintype.card (g.Test c) ∧
    Fintype.card (g.Test c) ≤ (2 * Fintype.card P) * B := by
  have hh : (∑ _ : Bool × P, A) ≤ (∑ z : Bool × P, g.count c z.1 z.2) :=
    Finset.sum_le_sum (fun z _ => (h z.1 z.2).1)
  have h' : (∑ z : Bool × P, g.count c z.1 z.2) ≤ (∑ _ : Bool × P, B) :=
    Finset.sum_le_sum (fun z _ => (h z.1 z.2).2)
  unfold Test
  rw [Fintype.card_sigma]
  simpa [Fintype.card_prod] using And.intro hh h'

theorem choose_lows [Fintype P] (m : ℕ) (h : ∀ c, m ≤ Fintype.card (g.Test c)) :
    ∃ l : g.Low, ∀ c, Fintype.card {t : g.Test c // l c t = true} = m := by
  have h' (c : C) : m ≤ (Finset.univ : Finset (g.Test c)).card := by simpa using h c
  choose S _ hs using fun c => Finset.exists_subset_card_eq (h' c)
  refine ⟨fun c t => decide (t ∈ S c),fun c => ?_⟩
  simp [hs]

theorem card_people [Fintype I] [Fintype C] [Fintype P] {B : ℕ}
    (h : ∀ c, Fintype.card (g.Test c) ≤ B) :
    Fintype.card g.Person ≤ Fintype.card I * Fintype.card P + Fintype.card C * B := by
  have h' : (∑ c : C, Fintype.card (g.Test c)) ≤ ∑ _ : C, B :=
    Finset.sum_le_sum (fun c _ => h c)
  unfold Person
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma]
  exact Nat.add_le_add_left (by simpa using h') _
end Bottom.Layout
