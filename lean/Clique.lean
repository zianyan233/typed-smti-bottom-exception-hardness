import Compare

/-! Parameterized Clique on a simple undirected graph supplied with one
distinguished edge. The written proof gives the harmless preprocessing
to make such an edge available. -/
noncomputable section
open scoped Classical
namespace Bottom
structure Source (M : ℕ) where
  edge : Fin M → Fin M → Prop
  symm : ∀ {x y}, edge x y → edge y x
  irrefl : ∀ x, ¬ edge x x
  left : Fin M
  right : Fin M
  witness : edge left right

namespace Source
variable {M k : ℕ} (G : Source M)
abbrev Idx (k : ℕ) := Fin k × Fin k
abbrev Eqn (k : ℕ) := Idx k × Bool
abbrev Channel (k : ℕ) := Eqn k × Bool
abbrev Opts (M : ℕ) := Fin M × Fin M × Bool

def Clique (k : ℕ) : Prop :=
  ∃ v : Fin k → Fin M, Function.Injective v ∧
    ∀ i j, i ≠ j → G.edge (v i) (v j)

def decode (i : Idx k) (p : Opts M) : Fin M × Fin M :=
  if i.1 = i.2 then (p.1,p.1)
  else if G.edge p.1 p.2.1 then (p.1,p.2.1)
  else (G.left,G.right)

def vertex (e : Eqn k) := if e.2 then e.1.2 else e.1.1

def system (k : ℕ) : System (Idx k) (Eqn k) (Opts M) M where
  special := (G.left,G.right,false)
  owner e r := if r then (vertex e,vertex e) else e.1
  label e r p := if r then p.1 else if e.2 then (G.decode e.1 p).2 else (G.decode e.1 p).1

theorem off_edge (i j : Fin k) (h : i ≠ j) (p : Opts M) :
    G.edge (G.decode (i,j) p).1 (G.decode (i,j) p).2 := by
  by_cases hp : G.edge p.1 p.2.1
  · simp [decode,h,hp]
  · simpa [decode,h,hp] using G.witness

theorem holds_from (a : Idx k → Opts M) (h : (G.system k).holds a) :
    G.Clique k := by
  let v (i : Fin k) := (a (i,i)).1
  have hadj (i j : Fin k) (hne : i ≠ j) : G.edge (v i) (v j) := by
    have hl : (G.decode (i,j) (a (i,j))).1 = v i := h ((i,j),false)
    have hr : (G.decode (i,j) (a (i,j))).2 = v j := h ((i,j),true)
    rw [← hl,← hr]
    exact G.off_edge i j hne _
  refine ⟨v,?_,hadj⟩
  intro i j he
  by_contra hn
  have he' := hadj i j hn
  rw [he] at he'
  exact G.irrefl (v j) he'

theorem holds_to (h : G.Clique k) : ∃ a, (G.system k).holds a := by
  obtain ⟨v,_,hv⟩ := h
  let a (i : Idx k) : Opts M := (v i.1,v i.2,false)
  refine ⟨a,?_⟩
  have hdec (i j : Fin k) : G.decode (i,j) (a (i,j)) = (v i,v j) := by
    by_cases he : i = j
    · subst j; simp [decode,a]
    · simp [decode,a,he,hv i j he]
  rintro ⟨⟨i,j⟩,b⟩
  cases b
  · exact congrArg Prod.fst (hdec i j)
  · exact congrArg Prod.snd (hdec i j)

theorem has_choices (k : ℕ) : (∃ a, (G.system k).holds a) ↔ G.Clique k :=
  ⟨fun ⟨a,h⟩ => G.holds_from a h,G.holds_to⟩

theorem type_count (k : ℕ) :
    Fintype.card (Layout.MT (Idx k) (Channel k)) +
    Fintype.card (Layout.WT (Idx k) (Channel k)) = 19*k^2 := by
  simp [Layout.MT,Layout.WT,Idx,Channel,Eqn,Fintype.card_prod,Fintype.card_sum]
  ring

theorem options_card (M : ℕ) : Fintype.card (Opts M) = 2*M^2 := by
  simp [Opts,Fintype.card_prod]
  ring

theorem many (u : Source M) : 2 ≤ Fintype.card (Opts M) := by
  have h : 1 ≤ M := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) u.left.isLt)
  have hm : 1 ≤ M^2 := Nat.one_le_pow 2 M h
  rw [options_card]
  omega

theorem size_bound (k : ℕ) :
    Fintype.card (G.system k).market.Person ≤ (2*M^2 + 32*M^3)*k^2 := by
  have hc (c : Channel k) := ((G.system k).test_bounds (many G) c).2
  apply le_trans ((G.system k).market.card_people hc)
  rw [options_card]
  simp [Eqn,Idx,Fintype.card_prod]
  exact le_of_eq (by ring)

theorem reduction (k : ℕ) (l : (G.system k).market.Low) (hl : (G.system k).quota l) :
    (G.system k).market.HasPerfect l ↔ G.Clique k :=
  ((G.system k).comparison_iff l hl).trans (G.has_choices k)

theorem certified_market (k : ℕ) :
    (∃ l, (G.system k).quota l) ∧
    (∀ l, (G.system k).quota l →
      ((G.system k).market.HasPerfect l ↔ G.Clique k)) ∧
    Fintype.card (Layout.MT (Idx k) (Channel k)) +
      Fintype.card (Layout.WT (Idx k) (Channel k)) = 19*k^2 ∧
    Fintype.card (G.system k).market.Person ≤ (2*M^2 + 32*M^3)*k^2 :=
  ⟨(G.system k).quotas_exist (many G),G.reduction k,type_count k,G.size_bound k⟩
end Source
end Bottom
