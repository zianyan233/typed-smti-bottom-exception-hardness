import Clique

noncomputable section
namespace Bottom
/-- The Clique source, with no edge assumed. -/
structure Graph (n : ℕ) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {x y}, adj x y → adj y x
  irrefl : ∀ x, ¬adj x x

namespace Graph
variable {n k : ℕ} (G : Graph n)

def Clique (k : ℕ) : Prop :=
  ∃ v : Fin k → Fin n, Function.Injective v ∧ ∀ i j, i ≠ j → G.adj (v i) (v j)

def original (i : Fin n) : Fin (n+2) := ⟨i.val,by omega⟩

def padded : Source (n+2) where
  edge i j := (∃ u v, i = original u ∧ j = original v ∧ G.adj u v) ∨
              (n ≤ i.val ∧ n ≤ j.val ∧ i ≠ j)
  symm := by
    rintro i j (⟨u,v,hu,hv,h⟩ | ⟨hi,hj,h⟩)
    · exact Or.inl ⟨v,u,hv,hu,G.symm h⟩
    · exact Or.inr ⟨hj,hi,Ne.symm h⟩
  irrefl := by
    rintro i (⟨u,v,hu,hv,h⟩ | ⟨_,_,h⟩)
    · have he : u = v := Fin.ext (congrArg (@Fin.val (n+2)) (hu.symm.trans hv))
      exact G.irrefl v (he ▸ h)
    · exact h rfl
  left := ⟨n,by omega⟩
  right := ⟨n+1,by omega⟩
  witness := Or.inr ⟨le_rfl,Nat.le_succ n,by simp⟩

theorem padded_iff (hk : 3 ≤ k) : G.padded.Clique k ↔ G.Clique k := by
  constructor
  · rintro ⟨v,hv,he⟩
    have h (i : Fin k) : (v i).val < n := by
      by_contra hn
      have ht (j : Fin k) : n ≤ (v j).val := by
        by_cases hij : i = j
        · subst j; omega
        rcases he i j hij with ⟨u,w,hu,_,_⟩ | ⟨_,hj,_⟩
        · exfalso
          rw [hu] at hn
          exact hn u.isLt
        · exact hj
      let r (j : Fin k) : Fin 2 := ⟨(v j).val - n,by omega⟩
      have hr : Function.Injective r := by
        intro x y hxy
        have h' : (v x).val - n = (v y).val - n := congrArg (@Fin.val 2) hxy
        exact hv (Fin.ext (by have := ht x; have := ht y; omega))
      have hm := Fintype.card_le_of_injective r hr
      simp only [Fintype.card_fin] at hm
      omega
    let u (i : Fin k) : Fin n := ⟨(v i).val,h i⟩
    refine ⟨u,fun _ _ h' => hv (Fin.ext (congrArg (@Fin.val n) h')),?_⟩
    intro i j hne
    rcases he i j hne with ⟨a,b,ha,hb,hab⟩ | ⟨hi,_,_⟩
    · have ea : u i = a := Fin.ext (congrArg (@Fin.val (n+2)) ha)
      have eb : u j = b := Fin.ext (congrArg (@Fin.val (n+2)) hb)
      rwa [ea,eb]
    · exact (Nat.not_le.mpr (h i) hi).elim
  · rintro ⟨v,hv,he⟩
    exact ⟨fun i => original (v i),fun i j h => hv (Fin.ext (congrArg (@Fin.val (n+2)) h)),
      fun i j h => Or.inl ⟨_,_,rfl,rfl,he i j h⟩⟩
end Graph
end Bottom
